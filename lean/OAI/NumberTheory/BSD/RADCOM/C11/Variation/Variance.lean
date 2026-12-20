module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Display
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Moment2
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope

/-! Horizontal slope second moments on words. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Quat.Display
open Variation OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
variable {σ : Type} [Finite σ]
variable {W : C.Ob} {w : Quat W σ} {d : w.Display} {β : Beta}
variable {I J K : Type}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype K] [DecidableEq K] [Nonempty K]

abbrev law (d : w.Display) (x : QCol (I × σ)) := ((d.one I).h x).slope

abbrev letterLaw (d : w.Display) (x : QCol σ) := d.law (combine (fun _ : Unit => x))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma slot_mul (x : QCol (I × σ)) (i) :
    QMat.slot σ i * x = separate x i := by ext1; simp [QMat.slot]

omit [DecidableEq I] [Nonempty I] in
lemma sum_norm_sq (x : QCol (I × σ)) :
    ∑ i, ‖separate x i‖^2 = ‖x‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq, ← slot_mul, QMat.inner_mul_left,
    ← QMat.mul_assoc, ← inner_sum, ← QMat.sum_mul, QMat.sum_slot_sq, QMat.one_mul]

lemma letter_norm_sq (x : QCol σ) :
    ‖combine (fun _ : Unit => x)‖^2 = ‖x‖^2 := by rw [← sum_norm_sq]; simp

omit [Finite σ] in
lemma Fit.mass_one (h : d.Fit β) : total (W.word I).Lat = 1 :=
  (h.mass (W.word I).oneCol).trans (by simp [Sheet.Ob.oneCol])

namespace Base
variable (hb : d.Base) (hf : d.Fit β)
include hb hf

lemma cyl (e : J ⊕ K ≃ I) :
    d.HasCylinder e (W.word J).oneCol (W.word I).oneCol ∧
      ∀ A, ∃ B, d.HasCylinder e A B ∧ Nat.card B.I = Nat.card A.I := by
  obtain ⟨h₁,h₂⟩ := hb.cylinder e hf.mass_one (hf.fit _).top
  exact ⟨h₁, fun A => (h₂ A).imp fun _ => And.symm⟩

lemma law_mass (x : QCol (I × σ)) : (d.law x).mass = 1 :=
  ((hb.base _).full x).mass.trans hf.mass_one

lemma law_moment (x : QCol (I × σ)) : (d.law x).moment = 0 :=
  ((hb.base _).full x).moment.trans ((hb.base _).htop (hf.fit _) x)

omit hb [Finite σ] in
lemma law_square (x : QCol (I × σ)) : (d.law x).Square :=
  SLaw.square_of_bounds ((hf.fit _).lower x) ((hf.fit _).upper x)

lemma ms_le (x : QCol (I × σ)) :
    (d.law x).ms ≤ β.val⁻¹ ^ 2 * ‖x‖^4 := by
  refine (SLaw.ms_of_bounds ((hf.fit _).lower x) ((hf.fit _).upper x)).trans ?_
  change (d.law x).mass * _ ≤ _
  rw [hb.law_mass hf]; apply le_of_eq; ring

lemma letter_ms_le (x : QCol σ) :
    (d.letterLaw x).ms ≤ β.val⁻¹ ^ 2 * ‖x‖^4 := by
  simpa only [show 4 = 2 * 2 by rfl, pow_mul, letter_norm_sq] using
    hb.ms_le hf (combine (fun _ : Unit => x))

lemma law_split (e : J ⊕ K ≃ I) (x : I → QCol σ) :
    d.law (combine x) =
      d.law (combine fun j => x (e (.inl j))) * d.law (combine fun k => x (e (.inr k))) := by
  obtain ⟨f, hf⟩ := (hb.cyl hf e).1
  have h := hf.horizontal (p := Pens.empty) (fun i => i.elim) (fun i => i.elim) (combine x)
  rw [Pens.map_empty, Deg.penalize_empty, Deg.penalize_empty] at h
  rw [law, h]
  unfold law
  congr 3 <;> ext1 <;> simp

lemma ms_split (e : J ⊕ K ≃ I) (x : I → QCol σ) :
    (d.law (combine x)).ms =
      (d.law (combine fun j => x (e (.inl j)))).ms +
      (d.law (combine fun k => x (e (.inr k)))).ms := by
  rw [hb.law_split hf e, SLaw.ms_mul (law_square hf _) (law_square hf _)]
  simp [hb.law_mass hf, hb.law_moment hf]

lemma ms_reindex (e : J ≃ I) (x : I → QCol σ) :
    (d.law (combine x)).ms = (d.law (combine fun j => x (e j))).ms :=
  add_right_cancel (b := (d.law (combine (0 : Unit → QCol σ))).ms)
    ((hb.ms_split hf (Equiv.refl _) (Sum.elim x (0 : Unit → QCol σ))).symm.trans
      (hb.ms_split hf (e.sumCongr (Equiv.refl _)) _))

lemma ms_sum_aux (x : I → QCol σ) :
    (d.law (combine x)).ms = ∑ i, (d.letterLaw (x i)).ms := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases subsingleton_or_nontrivial I with
    | inl h =>
      let : Unique I := { default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim _ _ }
      let e : Unit ≃ I := Equiv.ofUnique _ _
      rw [hb.ms_reindex hf e, ← e.sum_comp, Fintype.sum_unique]
    | inr h =>
      obtain ⟨i, j, hi⟩ := exists_pair_ne I
      have : Nonempty {k // k = i} := ⟨⟨_,rfl⟩⟩
      have : Nonempty {k // k ≠ i} := ⟨⟨_,hi.symm⟩⟩
      let e := Equiv.sumCompl (· = i)
      rw [hb.ms_split hf e, ← e.sum_comp, Fintype.sum_sum_type]
      exact congrArg₂ _ (ih _ ((Fintype.card_subtype_lt (p := (· = i)) hi.symm).trans_eq hn) _ rfl)
        (ih _ ((Fintype.card_subtype_lt (p := fun k => ¬ k = i) (not_not.mpr rfl)).trans_eq hn) _ rfl)

lemma ms_sum (x : QCol (I × σ)) :
    (d.law x).ms = ∑ i, (d.letterLaw (separate x i)).ms :=
  hb.ms_sum_aux hf (separate x)

lemma ms_bound {a} (ha : 0 ≤ a) (hu : ∀ x, (d.letterLaw x).ms ≤ a * ‖x‖ ^ 4)
    (x : QCol (I × σ)) : (d.law x).ms ≤ a * ‖x‖ ^ 4 := by
  rw [hb.ms_sum hf, show 4 = 2 * 2 by rfl, pow_mul, sq (‖x‖^2),
    ← sum_norm_sq x, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => (hu _).trans ?_
  rw [show 4 = 2 + 2 by rfl, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖separate x i‖) hi) ha) (sq_nonneg _)

end Base
end OAI.NumberTheory.BSD.RADCOM.C11.Quat.Display
