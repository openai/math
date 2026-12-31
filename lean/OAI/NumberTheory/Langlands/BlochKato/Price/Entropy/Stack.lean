module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Cash
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.BiproData

/-!
# Rank of a stack of rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

section Supplied

open bipro
variable {C : Ac.{0}} {X Y Z W : C}

/-- Can read f from g. -/
def Supplied (f : Mor X Y) (g : Mor X Z) : Prop :=
  ∃ t, f = g ≫ₐ t

lemma Supplied.refl (f : Mor X Y) : Supplied f f := ⟨aid _, by simp⟩

lemma Supplied.trans {f : Mor X Y} {g : Mor X Z} {h : Mor X W} :
    Supplied f g → Supplied g h → Supplied f h := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨b ≫ₐ a, by simp⟩

lemma Supplied.le [Tensor C] {f : Mor X Y} {g : Mor X Z}
    (h : Supplied f g) (r : Rank C) : cost r f ≤ cost r g := by
  obtain ⟨t, rfl⟩ := h
  exact r.seq_left ..

lemma supplied_zero (g : Mor X Z) : Supplied (0 : Mor X Y) g := ⟨0, by simp⟩

lemma supplied_fst (f : Mor X Y) (g : Mor X Z) : Supplied f (bip.lift f g) :=
  ⟨bip.fst, by simp⟩
lemma supplied_snd (f : Mor X Y) (g : Mor X Z) : Supplied g (bip.lift f g) :=
  ⟨bip.snd, by simp⟩

lemma Supplied.lift {f : Mor X Y} {g : Mor X Z} {k : Mor X W}
    (h : Supplied f k) (h' : Supplied g k) : Supplied (bip.lift f g) k := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨bip.lift a b, by apply bip.ext_in <;> simp⟩

lemma supplied_scalar [Tensor C] (s : Scalars C) (f : Mor X Y) :
    Supplied (byScalar s f) f := ⟨_, tScalar_nat ..⟩

variable {I : Type} [Finite I] {V : I → C}

lemma supplied_row (A : Rows X V) (i) : Supplied (A i) (lift A) :=
  ⟨proj _ i, by simp⟩

lemma supplied_stack {A : Rows X V} {g : Mor X Z} (h : ∀ i, Supplied (A i) g) :
    Supplied (lift A) g := by
  choose k e using h
  exact ⟨lift k, ext_in fun i => by simpa using e i⟩

end Supplied

open bipro

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {I J : Type} {X U : C} {Y : I → C} {V : J → C}
variable [Finite I] [Finite J] (r : Rank C)

lemma height_nn (A : Rows X Y) : 0 ≤ height r A := cost_nonneg ..

lemma height_row (A : Rows X Y) (i) : cost r (A i) ≤ height r A :=
  (supplied_row ..).le r

lemma height_le_cost {A : Rows X Y} {f : Mor X U}
    (h : ∀ i, Supplied (A i) f) : height r A ≤ cost r f :=
  (supplied_stack h).le r

lemma height_le {A : Rows X Y} {B : Rows U V} (t : Mor X U)
    (h : ∀ i, A i = 0 ∨ ∃ j, Supplied (A i) (t ≫ₐ B j)) :
    height r A ≤ height r B := by
  have z : height r A ≤ cost r (t ≫ₐ lift B) := by
    apply height_le_cost
    intro i
    rcases h i with e|⟨j, h⟩
    · rw [e]; exact supplied_zero _
    · exact h.trans ⟨proj _ j, by simp⟩
  exact z.trans (r.seq_right ..)

lemma height_same {A : Rows X Y} {B : Rows U V}
    (e : I ≃ J) (t : IsoA X U) (p : ∀ i, IsoA (Y i) (V (e i)))
    (h : ∀ i, A i ≫ₐ (p i).hom = t.hom ≫ₐ B (e i)) :
    height r A = height r B := by
  apply le_antisymm
  · exact height_le r t.hom (fun i => Or.inr ⟨e i, (p i).inv, by rw [←h]; simp⟩)
  · refine height_le r t.inv (fun j => ?_)
    obtain ⟨i, rfl⟩ := e.surjective j
    exact Or.inr ⟨i, (p i).hom, by simp [h]⟩

lemma height_scalar (A : Rows X Y) (s : Scalars C) :
    height r (color A (fun _ => s)) = cost r s * height r A := by
  have h : lift (color A (fun _ => s)) = byScalar s (lift A) :=
    ext_in fun i => by rw [lift_proj, scalar_seq, lift_proj]; rfl
  unfold height
  rw [h]
  exact cost_scalar ..

lemma height_zero : height r (0 : Rows X Y) = 0 := by
  apply le_antisymm _ (height_nn ..)
  rw [← cost_zero r X X]
  exact height_le_cost r (fun _ => supplied_zero _)

lemma height_add (A B : Rows X Y) :
    height r (A + B) ≤ height r A + height r B := by
  have h : lift (A + B) = lift A + lift B :=
    ext_in fun i => by simp [Mor.add_seq]
  unfold height
  rw [h]
  exact (diamond r).add ..

lemma height_sum {K : Type} (s : Finset K) (A : K → Rows X Y) :
    height r (∑ k ∈ s, A k) ≤ ∑ k ∈ s, height r (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero]
  | @insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (height_add ..).trans (add_le_add le_rfl ih)

lemma height_travel {q : Rank D} {F : TFun C D}
    (h : r.Keeps q F) (A : Rows X Y) : height q (travel F A) = height r A := by
  symm
  refine (cost_map h _).symm.trans ?_
  apply cost_same q (.refl _) (F.biproIso Y)
  rw [AF.biproIso_lift]
  exact (Mor.aid_seq _).symm

lemma height_data (P : BiproData Y) (f : Mor X P.obj) {A : Rows X Y}
    (h : ∀ i, f ≫ₐ P.proj i = A i) :
    cost r f = height r A := by
  apply cost_same r (.refl _) P.iso
  exact ext_in fun _ => by simp [IsoA.refl, h]

lemma height_joint (A : Rows X Y) (B : Rows U V) :
    height r (joint A B) = height r A * height r B := by
  refine (height_data r ((biproData Y).tensor (biproData V)) (lift A ⊗ₐ lift B)
    (fun p => ?_)).symm.trans (cost_tensor ..)
  change lift A ⊗ₐ lift B ≫ₐ proj _ p.1 ⊗ₐ proj _ p.2 = _
  rw [tMap_seq_tMap, lift_proj, lift_proj]
  rfl

lemma colored_joint (q : Rank D) (F : TFun C D) (A : Rows X Y) (B : Rows U V)
    (s : I → Scalars D) (t : J → Scalars D) :
    height q (color (travel F (joint A B)) (fun p => s p.1 * t p.2)) =
      height q (color (travel F A) s) * height q (color (travel F B) t) := by
  rw [←height_joint]
  symm
  apply height_same q (.refl _) (F.mul X U) (fun p => F.mul _ _)
  rintro ⟨i, j⟩
  dsimp [joint, color, travel]
  rw [scalar_product, scalar_seq, seq_scalar, F.mul_nat]

/-- A stack submodularity template. -/
lemma height_split (A B C' D' : Rows X Y)
    (ac : ∀ i, Supplied (C' i) (A i)) (bc : ∀ i, Supplied (C' i) (B i))
    (d : ∀ i, Supplied (D' i) (A i) ∨ Supplied (D' i) (B i)) :
    height r C' + height r D' ≤ height r A + height r B := by
  obtain ⟨k, hk⟩ := supplied_stack (fun i => (ac i).trans (supplied_row A i))
  obtain ⟨l, hl⟩ := supplied_stack (fun i => (bc i).trans (supplied_row B i))
  have h := (diamond r).common _ _ k l (hk.symm.trans hl)
  rw [←hl, add_comm] at h
  refine le_trans (add_le_add le_rfl ?_) h
  apply height_le_cost
  intro i
  rcases d i with da|db
  · exact da.trans ((supplied_row A i).trans (supplied_fst ..))
  · exact db.trans ((supplied_row B i).trans (supplied_snd ..))

lemma height_pair {W : Bool → C} (A : Rows X W) :
    height r A = cost r (bip.lift (A false) (A true)) := by
  apply le_antisymm
  · apply height_le_cost
    rintro (_|_)
    · exact supplied_fst ..
    · exact supplied_snd ..
  · exact ((supplied_row A false).lift (supplied_row A true)).le r

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
