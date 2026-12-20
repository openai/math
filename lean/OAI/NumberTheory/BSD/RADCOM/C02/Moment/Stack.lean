module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal
import OAI.NumberTheory.BSD.RADCOM.C02.PP.TileBasic

/-!
# Decomposing a tile stack into a binary sum

Used in PP realization and paired-desk reduction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.G

/-! ## Slot induction -/

theorem slots_induction {P : Slots → Prop}
    (base : ∀ I : Slots, (Unit ≃ I) → P I)
    (step : ∀ I J : Slots, (J ⊕ Unit ≃ I) → P J → P I)
    (I : Slots) : P I := by
  induction h : Fintype.card I generalizing I with
  | zero => exact (Fintype.card_pos (α := I) |>.ne' <| h).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact base I (Fintype.equivOfCardEq (by simp [h]))
    have : NeZero n := ⟨hn⟩
    let J : Slots := .of (Fin n)
    have hJ : Fintype.card J = n := Fintype.card_fin _
    exact step I J (Fintype.equivOfCardEq (by simp [hJ, h])) (ih J hJ)

section
variable {M : Type*} [AddCommMonoid M] (I J : Slots)

lemma slots_base (e : Unit ≃ I) (f : I → M) : ∑ i, f i = f (e ()) := by
  rw [← e.sum_comp]
  simp

lemma slots_step (e : J ⊕ Unit ≃ I) (f : I → M) :
    ∑ i, f i = (∑ j, f (e (.inl j))) + f (e (.inr ())) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp
end

/-! ## Array decomposition -/

variable {ι : Type 1} {τ : Type} (I J : Slots) (A : Rows ι)

lemma mass_array [Nonempty ι] :
    mass (arrayRows I A) = Fintype.card I * mass A := by
  rw [mass_prod]
  rfl

lemma bal_array [Nonempty ι] : Bal (arrayRows I A) A := by
  intro i
  rw [mass_array]
  change (Fintype.card (I × A i) : ℝ) * _ = _
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card I : ℝ) _, mul_assoc]

def arrayBase (e : Unit ≃ I) : A.Gate (arrayRows I A) :=
  fun _ => (Equiv.punitProd _).symm.trans (e.prodCongr (.refl _))

def arrayStep (e : J ⊕ Unit ≃ I) :
    ((arrayRows J A).sum A).Gate (arrayRows I A) :=
  fun _ =>
    (Equiv.sumCongr (.refl _) (Equiv.punitProd _).symm).trans <|
    (Equiv.sumProdDistrib _ _ _).symm.trans <| e.prodCongr (.refl _)

lemma gate_arrayBase (e : Unit ≃ I) :
    Mat.gate (arrayBase I A e) = Mat.slot I (e ()) := rfl

lemma gate_arrayStep_inl (e : J ⊕ Unit ≃ I) (j : J) :
    (Mat.gate (arrayStep I J A e) ⋄ .inl) ⋄ Mat.slot J j = Mat.slot I (e (.inl j)) := by
  ext i b a
  rw [Mat.slot, Mat.comp_send_apply, Mat.inl, Mat.comp_send_apply]
  classical
  rw [Mat.gate, Mat.slot, Mat.send_apply, Mat.send_apply]
  rfl

lemma gate_arrayStep_inr (e : J ⊕ Unit ≃ I) :
    Mat.gate (arrayStep I J A e) ⋄ .inr = Mat.slot I (e (.inr ())) := by
  ext i b a
  rw [Mat.inr, Mat.comp_send_apply]
  classical
  rw [Mat.gate, Mat.slot, Mat.send_apply, Mat.send_apply]
  rfl

/-! ## Stack -/

namespace Tile

variable {A} (X : Tile ι τ) {L : Layout τ} (x : I → X A L)

lemma stack_le {z} :
    X.stack I x ≤ z ↔ ∀ i, X.push (.slot I i) (x i) ≤ z := by
  simp [stack, Finset.sup'_le_iff]

lemma push_stack {B} (f : Mat (arrayRows I A) B) :
    X.push f (X.stack I x) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => X.push (f ⋄ .slot I i) (x i)) := by
  simp_rw [stack, X.push_comp]
  exact Finset.apply_sup'_eq_sup'_comp _ _ (X.push_sup f)

lemma push_stack_le {B} (f : Mat (arrayRows I A) B) {z} :
    X.push f (X.stack I x) ≤ z ↔ ∀ i, X.push (f ⋄ .slot I i) (x i) ≤ z := by
  simp [push_stack, Finset.sup'_le_iff]

lemma stack_base (e : Unit ≃ I) :
    X.stack I x = X.push (.gate (arrayBase I A e)) (x (e ())) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [stack_le, ← e.forall_congr_right, gate_arrayBase]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma stack_step (e : J ⊕ Unit ≃ I) :
    X.stack I x =
      X.push (.gate (arrayStep I J A e))
        (X.sum (X.stack J fun j => x (e (.inl j))) (x (e (.inr ())))) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [stack_le, push_sum, sup_le_iff, push_stack_le, ← e.forall_congr_right]
  simp only [gate_arrayStep_inl, gate_arrayStep_inr, Sum.forall]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

lemma stack_mono : Monotone (X.stack I (A := A) (L := L)) := by
  intro x y h
  rw [stack_le]
  intro i
  exact (X.push_mono _ (h i)).trans ((X.stack_le I y).mp le_rfl i)

lemma stack_sup (y : I → X A L) :
    X.stack I (fun i => x i ⊔ y i) = X.stack I x ⊔ X.stack I y := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [stack_le, sup_le_iff, push_sup, forall_and]

lemma stack_lift (t : ℝ) :
    X.stack I (fun i => (X A L).lift (x i) t) = (X _ _).lift (X.stack I x) t := by
  simp_rw [stack, X.push_lift]
  exact (Finset.apply_sup'_eq_sup'_comp _ (fun z => (X _ _).lift z t)
    (fun u v => (X _ _).lift_sup u v t)).symm

lemma stack_rel {M} (r : Layout.Hom L M) :
    X.stack I (fun i => X.rel r (x i)) = X.rel r (X.stack I x) := by
  simp_rw [stack, ← X.rel_push]
  exact (Finset.apply_sup'_eq_sup'_comp _ _ (X.rel_sup r)).symm

private lemma gate_o {B} (g : A.Gate B) :
    X.push (.gate g) (X A L).o = (X B L).o :=
  X.push_o_eq _ _ (Iso.gate g).hom_inv _

lemma stack_o (A : Rows ι) (L : Layout τ) :
    X.stack I (fun _ => (X A L).o) = (X _ _).o := by
  induction I using slots_induction with
  | base I e => rw [X.stack_base I _ e, gate_o]
  | step I J e ih => rw [X.stack_step I J _ e, ih, X.sum_o, gate_o]

end Tile

variable {A} [Nonempty ι] {L : Layout τ} {X : Tile ι τ}

lemma Env.gen_stack (E : Env X) [E.Laws] (x : I → X A L) (hx : ∀ i, E.Gen (x i)) :
    E.Gen (X.stack I x) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e]
    exact (hx _).gate _
  | step I J e ih =>
    rw [X.stack_step I J _ e]
    exact ((ih _ (fun _ => hx _)).sum (hx _) (bal_array J A)).gate _

private lemma IsRank.gate_eq {r : Rank X} {t : ℝ} (hr : IsRank X t r)
    {B} (g : A.Gate B) (x : X A L) :
    r (X.push (.gate g) x) = r x :=
  hr.iso (.gate g) x

lemma IsRank.stack {r : Rank X} {t : ℝ} (hr : IsRank X t r) (x : I → X A L) :
    r (X.stack I x) = ∑ i, r (x i) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e, hr.gate_eq, slots_base I e]
  | step I J e ih =>
    rw [slots_step I J e, X.stack_step I J _ e, hr.gate_eq, hr.sum (bal_array J A), ih]

end OAI.NumberTheory.BSD.RADCOM.PP
