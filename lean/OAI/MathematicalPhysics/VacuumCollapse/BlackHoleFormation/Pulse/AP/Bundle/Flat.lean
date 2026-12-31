module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Exterior
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# The AP equations as ordinary exterior equations

Rewrite vanishing AP curvature residual for equivariant fields. Angular scale 1.
Pointwise, on a pair of real tangents (`flat_iff`) and as tensors (`flat_all_iff`).
This applies `extD_form` componentwise and uses `extD_omega` for the round term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped CR

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {l : Pt → ℝ} {s : Pt → State} {p : Pt}

def SpinRow (k : ℤ) (f : Pt → Row) (p : Pt) : Prop :=
  ∀ c : ℂ, c ≠ 0 → f (p.turn c) = turn k c (f p)

lemma spin_a (hs : EquivAt s p) : SpinRow 0 (fun q => (s q).a) p :=
  fun c hc => by dsimp only; rw [hs c hc]; exact funext (State.turn_a c _)

lemma spin_b (hs : EquivAt s p) : SpinRow 1 (fun q => (s q).b) p :=
  fun c hc => by dsimp only; rw [hs c hc]; exact funext (State.turn_b c _)

lemma spin_c (hs : EquivAt s p) : SpinRow (-1) (fun q => (s q).c) p :=
  fun c hc => by dsimp only; rw [hs c hc]; exact funext (State.turn_c c _)

lemma spin_t (hs : EquivAt s p) : SpinRow 1 (fun q => (s q).t) p :=
  fun c hc => by dsimp only; rw [hs c hc]; exact funext (State.turn_t c _)

lemma spin_q (hs : EquivAt s p) : SpinRow 0 (fun q => (s q).q) p :=
  fun c hc => by dsimp only; rw [hs c hc]; exact funext (State.turn_q c _)

lemma spin_y (hl : InvAt l p) : SpinRow 0 (fun q => y (l q)) p := by
  intro c hc
  dsimp only
  rw [hl c hc]
  funext i
  fin_cases i <;> simp [turn, y]

lemma diff_a (ds : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (fun q => (s q).a) p := State.aL.differentiableAt.comp p ds
lemma diff_b (ds : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (fun q => (s q).b) p := State.bL.differentiableAt.comp p ds
lemma diff_c (ds : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (fun q => (s q).c) p := State.cL.differentiableAt.comp p ds
lemma diff_t (ds : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (fun q => (s q).t) p := State.tL.differentiableAt.comp p ds
lemma diff_q (ds : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (fun q => (s q).q) p := State.qL.differentiableAt.comp p ds
lemma diff_y (dl : DifferentiableAt ℝ l p) :
    DifferentiableAt ℝ (fun q => y (l q)) p := yL.differentiableAt.comp p dl

lemma pair₂_chi (j : ℕ) (d e : Pt) :
    pair₂ ((s p).chi p.w (l p) j) (line p d) (line p e) =
      chi l s p j d e := by
  unfold State.chi
  dsimp only
  rw [pair₂_add, pair₂_add, pair₂_const_mul, pair₂_const_mul, pair₂_const_mul,
    pair₂_sub, pair₂_wed_line, pair₂_wed_line, pair₂_wed_line, pair₂_wed_line, form_rc]
  rfl

attribute [mk_iff flat_mk_iff] Flat

lemma form_sub (p : Pt) (r s : Row) : form p (r - s) = form p r - form p s := by
  exact eq_sub_iff_add_eq.mpr (by rw [← form_add, sub_add_cancel])

lemma form_basis_one (p : Pt) : form p (basis 1) = ζ p := by
  apply ContinuousLinearMap.ext
  intro d
  rw [form_apply, pair_basis_left]
  rfl

lemma form_basis_two (p : Pt) : form p (basis 2) = cc (ζ p) := by
  apply ContinuousLinearMap.ext
  intro d
  rw [form_apply, pair_basis_left]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ww_add (a b c : E →L[ℝ] ℂ) (d e : E) :
    ww (a + b) c d e = ww a c d e + ww b c d e := by
  simp only [ww, add_apply]
  ring

lemma ww_sub (a b c : E →L[ℝ] ℂ) (d e : E) :
    ww (a - b) c d e = ww a c d e - ww b c d e := by
  simp only [ww, sub_apply]
  ring

lemma ww_neg (a b : E →L[ℝ] ℂ) (d e : E) :
    ww (-a) b d e = -ww a b d e := by
  simp only [ww, neg_apply]
  ring

lemma cc_add (a b : E →L[ℝ] ℂ) : cc (a + b) = cc a + cc b := by
  exact ContinuousLinearMap.ext (fun _ => map_add (starRingEnd ℂ) _ _)

private lemma pair₂_neg (f : Fin 4 → Fin 4 → ℂ) (d e : Row) :
    pair₂ (fun i j => -f i j) d e = -pair₂ f d e := by apring

private lemma eqn {x y z : ℂ} (h : z = x - y) : x = y ↔ z = 0 := by
  rw [h, sub_eq_zero]

private lemma all6 (P : Fin 6 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 5 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨_, _, _, _, _, _⟩ i
    fin_cases i <;> assumption

lemma flat_iff (hp : p.u ≠ 0) (dl : DifferentiableAt ℝ l p) (il : InvAt l p)
    (ds : DifferentiableAt ℝ s p) (es : EquivAt s p) (d e : Pt) :
    Flat l s p d e ↔
      ∀ k, pair₂ (fun i j => F 1 l s p i j k) (line p d) (line p e) = 0 := by
  rw [flat_mk_iff, all6]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))) <;>
    apply eqn
  · change pair₂ (Fa 1 l s p) _ _ = _
    unfold Fa State.fa af bf cf
    rw [pair₂_add, extD_form hp 0 (diff_a ds) (spin_a es),
      extD_add (diff_form hp (diff_a ds)) (diff_omega hp), extD_omega hp,
      pair₂_add, pair₂_add, pair₂_const_mul, pair₂_const_mul, pair₂_chi,
      pair₂_wed_line, pair₂_wed_line, form_basis_one, form_basis_two]
    rw [Complex.ofReal_one, Int.cast_zero]
    ring
  · change pair₂ (Fb 1 l s p) _ _ = _
    unfold Fb State.fb bf af
    rw [pair₂_add, extD_form hp 1 (diff_b ds) (spin_b es),
      pair₂_add, pair₂_const_mul, pair₂_const_mul, pair₂_chi, pair₂_wed_line, ww_add,
      Int.cast_one]
    ring
  · change pair₂ (Fc 1 l s p) _ _ = _
    unfold Fc State.fc cf af
    rw [pair₂_add, extD_form hp (-1) (diff_c ds) (spin_c es),
      pair₂_sub, pair₂_const_mul, pair₂_chi, pair₂_wed_line, ww_add, Int.cast_neg, Int.cast_one]
    ring
  · change pair₂ (Fy 1 l s p) _ _ = _
    unfold Fy State.fy yf af bf tf
    rw [pair₂_add, extD_form hp 0 (diff_y dl) (spin_y il),
      pair₂_add, pair₂_add, pair₂_wed_line, pair₂_wed_line, pair₂_wed_line]
    simp only [form_add, form_rc, cc_add, cc_omega, ww_add, ww_neg, Int.cast_zero]
    ring
  · change pair₂ (Ft 1 l s p) _ _ = _
    unfold Ft State.ft tf af bf qf cf yf
    rw [pair₂_add, extD_form hp 1 (diff_t ds) (spin_t es),
      pair₂_add, pair₂_add, pair₂_add, pair₂_const_mul, pair₂_chi,
      pair₂_wed_line, pair₂_wed_line, pair₂_wed_line]
    simp only [form_sub, form_rc, cc_add, cc_omega, ww_add, ww_sub, ww_neg, Int.cast_one]
    ring
  · change pair₂ (Fq 1 l s p) _ _ = _
    unfold Fq State.fq qf af cf tf
    rw [pair₂_add, extD_form hp 0 (diff_q ds) (spin_q es),
      pair₂_sub, pair₂_flip, pair₂_sub, pair₂_chi,
      pair₂_add, pair₂_add, pair₂_neg,
      pair₂_wed_line, pair₂_wed_line, pair₂_wed_line]
    simp only [form_add, form_rc, cc_add, cc_omega, ww_add, ww_neg, Int.cast_zero]
    ring

lemma flat_all_iff (hp : p.u ≠ 0) (dl : DifferentiableAt ℝ l p) (il : InvAt l p)
    (ds : DifferentiableAt ℝ s p) (es : EquivAt s p) :
    (∀ d e, Flat l s p d e) ↔ (∀ i j, F 1 l s p i j = 0) := by
  simp only [flat_iff hp dl il ds es]
  constructor
  · intro h i j
    funext k
    have h0 : (fun i j => F 1 l s p i j k) = 0 :=
      row₂_ext hp (fun d e => (h d e k).trans (pair₂_zero ..).symm)
    exact congrFun (congrFun h0 i) j
  · intro h d e k
    simp_rw [h]
    exact pair₂_zero ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
