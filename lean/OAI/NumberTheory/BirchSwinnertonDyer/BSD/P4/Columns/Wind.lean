module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Light

/-!
# Calculus of flying
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Proxy Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped _root_.Matrix


variable {R : Realization} [R.World] {t : Trial} {y : PlaceOver arch}
variable {k l : Pole} {a b : Notes R t}

namespace Hush

lemma mono (h : Hush y k a) (le : k ≤ l) : Hush y l a := by
  obtain ⟨U,hU,s⟩ := h
  exact ⟨U,hU,s.mono le⟩

lemma zero : Hush y k (0 : Notes R t) :=
  ⟨⊤, trivial, by rw [mul_zero]; exact .zero⟩

lemma add (h : Hush y k a) (g : Hush y k b) : Hush y k (a+b) := by
  obtain ⟨U,hU,s⟩ := h
  obtain ⟨V,hV,u⟩ := g
  refine ⟨U ⊓ V,⟨hU,hV⟩,?_⟩
  rw [mul_add]
  exact (s.flag_le inf_le_left).add (u.flag_le inf_le_right)

lemma mul (h : Hush y k a) (g : Paid l b) : Hush y (k+l) (a*b) := by
  obtain ⟨U,hU,s⟩ := h
  refine ⟨U,hU,?_⟩
  rw [← mul_assoc]
  exact s.mul g

lemma mul_left (h : Paid k a) (g : Hush y l b) : Hush y (k+l) (a*b) := by
  obtain ⟨U,hU,s⟩ := g
  refine ⟨U,hU,?_⟩
  rw [← mul_assoc, scalar_central, mul_assoc]
  exact s.mul_left h

lemma int (h : Hush y k a) (n : ℤ) : Hush y k (a * (n : Notes R t)) := by
  have p : Paid 0 (n : Notes R t) := by simpa using (Paid.one (v := arch) (W := R.sWire t.x)).zsmul n
  simpa using h.mul p

lemma neg (h : Hush y k a) : Hush y k (-a) := by simpa using h.int (-1)

lemma sub (h : Hush y k a) (g : Hush y k b) : Hush y k (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Notes R t}
    (h : ∀ i ∈ s, Hush y k (f i)) : Hush y k (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

end Hush

namespace Files

private lemma addfun {ι R S : Type*} [Add R] [Add S] (f : R → S)
    (hf : ∀ x y, f (x+y) = f x + f y) (a b : ι → R) :
    (fun i => f ((a+b) i)) = (fun i => f (a i)) + fun i => f (b i) :=
  funext fun _ => hf _ _

variable {ι σ : Type} [Fintype ι] [Fintype σ] {m : ℕ}
variable {G : ArchSector → Matrix ι ι (ZMod m)} {u v : ι → Notes R t}

lemma mono (h : Files k m G u) (le : k ≤ l) : Files l m G u := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,fun i => (hw i).mono le,e⟩

private def eye (m : ℕ) (y : PlaceOver arch) : Notes R t →+* Dots (Op (R.sWire t.x)) m :=
  (drip m).comp (LocallyConstant.evalRingHom y)

lemma zero : Files k m G (0 : ι → Notes R t) := by
  refine ⟨0,fun _ => .zero,fun y => ?_⟩
  funext i
  simp [Matrix.vecMul,dotProduct]

lemma add (h : Files k m G u) (g : Files k m G v) : Files k m G (u+v) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  refine ⟨a+b,fun i => (ha i).add (hb i), fun y => ?_⟩
  rw [addfun (drip m) (map_add _), Matrix.add_vecMul, ← ea, ← eb]
  exact addfun (eye m y) (map_add _) u v

lemma neg (h : Files k m G u) : Files k m G (-u) := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨-a,fun i => (ha i).neg,fun y => ?_⟩
  rw [show (fun i => drip m ((-a) i)) = -(fun i => drip m (a i)) from funext fun _ => map_neg ..,
    Matrix.neg_vecMul, ← e]
  exact funext fun i => map_neg (eye m y) (u i)

private lemma castmap {S T ι σ : Type*} [Ring S] [Ring T] (f : S →+* T) (M : Matrix ι σ ℤ) :
    (M.castInt S).map f = M.castInt T := Matrix.ext fun i j => map_intCast f (M i j)

private lemma veccast {S T ι σ : Type*} [Fintype ι] [Ring S] [Ring T]
    (f : S →+* T) (a : ι → S) (M : Matrix ι σ ℤ) :
    (fun i => f ((a ᵥ* M.castInt S) i)) = (fun i => f (a i)) ᵥ* M.castInt T := by
  funext i
  rw [f.map_vecMul, castmap]; rfl

lemma map (h : Files k m G u) (M : Matrix ι σ ℤ)
    {G' : ArchSector → Matrix σ σ (ZMod m)}
    (hm : ∀ γ, G γ * M.castInt (ZMod m) = M.castInt (ZMod m) * G' γ) :
    Files k m G' (u ᵥ* M.castInt _) := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨a ᵥ* M.castInt _,?_,fun y => ?_⟩
  · intro j
    refine .sum fun i _ => ?_
    dsimp only
    rw [Matrix.castInt_apply, ← (Int.cast_commute _ (a i)).eq, ← zsmul_eq_mul]
    exact (ha i).zsmul _
  · refine (veccast (eye m y) u M).trans ?_
    change (fun i => drip m (u i y)) ᵥ* _ = _
    have hM := congrArg (fun g => g.map (dye (Op (R.sWire t.x)) m)) (hm (sector y))
    rw [Matrix.map_mul, Matrix.map_mul, castmap] at hM
    rw [e, veccast, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hM]

end Files

variable {P Q : SectorRep} {v v' : P.ι → ℤ} {A : Set (P.ι → ℤ)} {A' : Set (Q.ι → ℤ)}
variable {c d : ℝ} {B B' : Pole} {u u' : ∀ t, PlaceOver arch → P.ι → Notes R t}

namespace Flying

lemma paid (h : Flying R P v A c B u) (t : Trial) (y i) : Paid (t.α c) (u t y i) :=
  h.light.paid (t := t) ⟨y,i,rfl⟩

lemma mono (h : Flying R P v A c B u) (le : c ≤ d) (b : B ≤ B') :
    Flying R P v A d B' u where
  light := h.light.mono le
  echo t y i := (h.echo t y i).mono (t.α_mono le)
  aug := h.aug
  files t y p n hn := (h.files t y p n hn).mono (t.β_mono le b _)

lemma zero : Flying R P 0 A c B 0 where
  light := Light.zero.subset (by rintro t _ ⟨y,i,rfl⟩; rfl)
  echo t y i := by simp; exact .zero
  aug := by simp
  files _ _ _ _ _ := .zero

lemma add (h : Flying R P v A c B u) (g : Flying R P v' A c B u') :
    Flying R P (v+v') A c B (u+u') where
  light := (h.light.add g.light).subset (by
    rintro t _ ⟨y,i,rfl⟩
    exact ⟨_,⟨y,i,rfl⟩,_,⟨y,i,rfl⟩,rfl⟩)
  echo t y i := by
    simp only [Pi.add_apply, Int.cast_add, add_sub_add_comm]
    exact (h.echo ..).add (g.echo ..)
  aug t y a ha := by simp only [Pi.add_apply, add_dotProduct, Int.cast_add, h.aug t y a ha, g.aug t y a ha]
  files t y p n hn := (h.files t y p n hn).add (g.files t y p n hn)

lemma neg (h : Flying R P v A c B u) : Flying R P (-v) A c B (-u) where
  light := h.light.neg.subset (by
    rintro t _ ⟨y,i,rfl⟩
    exact ⟨y,i,(neg_neg _).symm⟩)
  echo t y i := by
    simpa [sub_eq_add_neg,add_comm] using (h.echo t y i).neg
  aug t y a ha := by simp only [Pi.neg_apply, neg_dotProduct, Int.cast_neg, h.aug t y a ha]
  files t y p n hn := (h.files t y p n hn).neg

lemma map (h : Flying R P v A c B u) (M : Matrix P.ι Q.ι ℤ)
    (hm : ∀ p n γ, P.G p n γ * M.castInt (ZMod (p.val ^ n)) =
      M.castInt (ZMod (p.val ^ n)) * Q.G p n γ)
    (ha : ∀ a ∈ A', M *ᵥ a ∈ A) :
    Flying R Q (v ᵥ* M) A' c B (fun t y => u t y ᵥ* M.castInt _) where
  light := by
    refine (((h.light.mul (Light.iUnion _ (fun p : P.ι × Q.ι => Light.cast (M p.1 p.2)))).mono
      (add_zero _).le).sums_const P.ι).subset ?_
    rintro t _ ⟨y,j,rfl⟩
    exact ⟨fun i => (u t y i)*(M i j : Notes R t),
      fun i => ⟨_,⟨y,i,rfl⟩,_,Set.mem_iUnion.mpr ⟨(i,j),rfl⟩,rfl⟩,rfl⟩
  echo t y j := by
    simp only [Matrix.vecMul,dotProduct,Matrix.castInt_apply, Int.cast_sum, Int.cast_mul,
      ← Finset.sum_sub_distrib, ← sub_mul]
    exact .sum fun i _ => (h.echo t y i).int _
  aug t y a hh := by
    have e : M.castInt (Notes R t) *ᵥ (fun i => (a i : Notes R t)) =
        fun i => ((M *ᵥ a) i : Notes R t) :=
      funext fun i => ((Int.castRingHom _).map_mulVec M a i).symm
    rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, e, h.aug t y _ (ha a hh)]
  files t y p n hn := (h.files t y p n hn).map M (hm p n)

end Flying

namespace Fly

lemma subset {A' : Set (P.ι → ℤ)} (h : Fly R P v A) (sub : A' ⊆ A) : Fly R P v A' := by
  obtain ⟨c,hc,B,hB,u,h⟩ := h
  exact ⟨c,hc,B,hB,u,{h with aug := fun t y a ha => h.aug t y a (sub ha)}⟩

lemma zero : Fly R P 0 A := ⟨0,le_rfl,0,le_rfl,0,.zero⟩

lemma add (h : Fly R P v A) (g : Fly R P v' A) : Fly R P (v+v') A := by
  obtain ⟨c,hc,B,hB,u,h⟩ := h
  obtain ⟨d,-,D,-,z,g⟩ := g
  exact ⟨c ⊔ d,hc.trans le_sup_left,B ⊔ D,hB.trans le_sup_left,u+z,
    (h.mono le_sup_left le_sup_left).add (g.mono le_sup_right le_sup_right)⟩

lemma neg (h : Fly R P v A) : Fly R P (-v) A := by
  obtain ⟨c,hc,B,hB,u,h⟩ := h
  exact ⟨c,hc,B,hB,-u,h.neg⟩

lemma map (h : Fly R P v A) (M : Matrix P.ι Q.ι ℤ)
    (hm : ∀ p n γ, P.G p n γ * M.castInt (ZMod (p.val ^ n)) =
      M.castInt (ZMod (p.val ^ n)) * Q.G p n γ)
    (ha : ∀ a ∈ A', M *ᵥ a ∈ A) : Fly R Q (v ᵥ* M) A' := by
  obtain ⟨c,hc,B,hB,u,h⟩ := h
  exact ⟨c,hc,B,hB,_,h.map M hm ha⟩

end Fly

variable (R P A)

/-- Lattice of vectors satisfying Fly with the given augmentations. -/
def air : Submodule ℤ (P.ι → ℤ) :=
  AddSubgroup.toIntSubmodule {
    carrier := {v | Fly R P v A}
    zero_mem' := Fly.zero
    add_mem' := Fly.add
    neg_mem' := Fly.neg
  }

lemma mem_air : v ∈ air R P A ↔ Fly R P v A := Iff.rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
