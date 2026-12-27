module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Split.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Act.Invariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Mass


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

open Subobject

variable {m ν : Mass C}

lemma meet_le_proj {p : X ⟶ X} (e : p ≫ p = p) (U : Subobject X) :
    U ⊓ imageSubobject p ≤ U.push p := by
  have h := push_mono p (push_pull_le p U)
  rw [← push_comp, e, push_pull] at h
  rwa [inf_comm]

lemma Mass.Finite.add_proj (hx : m.Finite X) {U : Subobject X} {a b : X ⟶ X}
    (ha : MapsTo a U U) (hb : MapsTo b U U)
    (ea : a ≫ a = a) (eb : b ≫ b = b)
    (e : a ≫ b = 0) (e' : b ≫ a = 0) :
    m.size (U.push (a+b)) = m.size (U.push a) + m.size (U.push b) := by
  have sup : U.push (a+b) = U.push a ⊔ U.push b := by
    refine le_antisymm (push_add_le ..) (sup_le ?_ ?_)
    · simpa [← push_comp, Preadditive.comp_add, ea, e] using push_mono (a+b) ha.push_le
    · simpa [← push_comp, Preadditive.comp_add, eb, e'] using push_mono (a+b) hb.push_le
  have inf : U.push a ⊓ U.push b = ⊥ := by
    apply le_bot_iff.mp
    exact (inf_le_inf le_rfl (push_le_image ..)).trans
      ((meet_le_proj eb _).trans_eq (by rw [← push_comp, e, push_zero]))
  rw [sup, ← hx.size_modular, inf, Mass.size_bot, zero_add]

namespace Split

local instance : Ring (X ⟶ X) := inferInstanceAs (Ring (End X))

lemma mul_def (x y : X ⟶ X) : x * y = y ≫ x := rfl
lemma one_def : (1 : X ⟶ X) = 𝟙 X := rfl

variable {S : Type*} [CommRing S]

def observe (hx : m.Finite X) (U : Subobject X) (r : S →+* (X ⟶ X))
    (hr : ∀ s, MapsTo (r s) U U) : Trace S where
  mass a := m.size (U.push (r a))
  nonneg _ := m.size_nonneg _
  zero := by rw [map_zero, push_zero, Mass.size_bot]
  add {a b} ha hb e := by
    rw [map_add]
    apply hx.add_proj (hr a) (hr b) <;> rw [← mul_def, ← map_mul]
    · rw [ha]
    · rw [hb]
    · rw [mul_comm, e, map_zero]
    · rw [e, map_zero]

lemma observe_one (hx : m.Finite X) (U : Subobject X) (r : S →+* (X ⟶ X)) (hr) :
    observe hx U r hr 1 = m.size U := by
  change m.size (U.push (r 1)) = _
  rw [map_one]
  rw [one_def, push_id]

variable {U : Subobject Y} {f : X ⟶ Y}

def pairs (A : Act σ X) (f : X ⟶ Y) (U : Subobject Y) :
    Subring ((X ⟶ X) × (Y ⟶ Y)) where
  carrier := {r | A.Eqv A ∅ r.1 ∧ MapsTo r.2 U U ∧ r.1 ≫ f = f ≫ r.2}
  zero_mem' := ⟨.zero, .zero .., by simp⟩
  one_mem' := ⟨A.eqv_id _, .id _, by simp [one_def]⟩
  add_mem' := by
    rintro a b ⟨ha,ka,p⟩ ⟨hb,kb,q⟩
    exact ⟨ha.add hb, ka.add kb, by simp [Preadditive.comp_add, Preadditive.add_comp, p, q]⟩
  neg_mem' := by
    rintro a ⟨ha,ka,p⟩
    exact ⟨ha.neg, ka.neg, by simp [p]⟩
  mul_mem' := by
    rintro a b ⟨ha,ka,p⟩ ⟨hb,kb,q⟩
    exact ⟨hb.comp ha, kb.comp ka, by
      rw [Prod.mul_def]
      dsimp only
      rw [mul_def, mul_def, Category.assoc, p, ← Category.assoc, q, Category.assoc]⟩

lemma pairs_ext [Epi f] {a b} (ha : a ∈ pairs A f U) (hb : b ∈ pairs A f U) (e : a.1 = b.1) :
    a = b := Prod.ext e (by
  rw [← cancel_epi f, ← ha.2.2, ← hb.2.2, e])

open scoped IsMulCommutative in
/-- Compare the masses on the simultaneous eigenspaces, on X itself and on the cut
U on Y. -/
lemma compare (hx : m.Finite X) (hy : ν.Finite Y) (f : X ⟶ Y) [Epi f]
    {k ε K : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (ac : ∀ V, A.Inv ∅ V → ν.size (V.push f) ≤ ε * m X + K * m.size V)
    {n : ℕ} (hn : (n : ℝ) = k^4)
    (r : Fin n → (X ⟶ X) × (Y ⟶ Y))
    (good : ∀ i, A.Eqv A ∅ (r i).1 ∧ MapsTo (r i).2 U U ∧
      (r i).1 ≫ f = f ≫ (r i).2)
    (idem : ∀ i, (r i).1 ≫ (r i).1 = (r i).1)
    (comm : ∀ i j, (r i).1 ≫ (r j).1 = (r j).1 ≫ (r i).1)
    (p : Fin n → ℝ) (pl : ∀ i, 0 ≤ p i) (ph : ∀ i, p i ≤ 1)
    (hm : ∀ i, m.size (imageSubobject (r i).1) = m X * p i)
    (hp : Pairwise fun i j =>
      m.size (imageSubobject ((r j).1 ≫ (r i).1)) = m X * p i * p j) :
    |∑ i, (ν.size (U.push (r i).2) - ν.size U * p i)| ≤
      ν.size U * k^3 + ε * m X * k^4 + K * (m X / 4) * k^2 := by
  let S := Subring.closure (Set.range r)
  have hr (i) : r i ∈ pairs A f U := good i
  have mult (i j) : r i * r j ∈ pairs A f U := (pairs A f U).mul_mem (hr i) (hr j)
  let : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact pairs_ext (mult i j) (mult j i) (comm j i))
  let u : Lights S n :=
    ⟨fun i => ⟨r i, Subring.subset_closure ⟨i,rfl⟩⟩,
      fun i => Subtype.ext (pairs_ext (mult ..) (hr i) (idem i))⟩
  have incl : S ≤ pairs A f U := Subring.closure_le.mpr (Set.range_subset_iff.mpr hr)
  let t := observe hx ⊤ ((RingHom.fst ..).comp S.subtype) (fun _ => .top ..)
  let z := observe hy U ((RingHom.snd ..).comp S.subtype) (fun s => (incl s.prop).2.1)
  have tx (s : S) : t s = m.size (imageSubobject s.val.1) :=
    congrArg m.size (push_top _)
  have t1 : t 1 = m X := (observe_one ..).trans m.size_top
  rw [← show z 1 = ν.size U from observe_one .., ← t1]
  refine u.bias t z hk hn hK ?_ p pl ph ?_ ?_
  · intro s
    rw [t1, tx]
    obtain ⟨eqv,-,sq⟩ := incl s.prop
    refine (hy.size_mono ?_).trans (ac _ eqv.image)
    rw [← image_comp, sq, image_comp, image_eq_top_iff.mpr inferInstance]
    exact push_mono _ le_top
  · intro i
    rw [tx, t1]; exact hm i
  · intro i j h
    rw [tx, t1]; exact hp h

end Split
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
