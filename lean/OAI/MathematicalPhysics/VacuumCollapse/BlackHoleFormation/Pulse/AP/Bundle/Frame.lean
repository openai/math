module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinForm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import all Mathlib.Basic.Complex.Basic

/-!
# Frame/row conversions

`line` represents an actual tangent. These suffice to detect all components
of a row or two-index array. `readRow` evaluates a form in the horizontal frame;
see `form_readRow`, `readRow_form`. `scalar_rule` converts AP scalar derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped CR

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {p : Pt}

lemma form_apply (p : Pt) (r : Row) (d : Pt) :
    form p r d = pair r (line p d) := rfl

lemma omega_apply (p d : Pt) : omega p d = aForm p.u d.u := rfl
lemma ζ_apply (p d : Pt) : ζ p d = zForm p.u d.u := rfl

lemma cc_omega (p : Pt) : cc (omega p) = -omega p := by
  apply ContinuousLinearMap.ext
  intro d
  exact conj_aForm p.u d.u

lemma rc_line (p d : Pt) : rc (line p d) = line p d := by
  unfold line
  generalize ζ p d = z
  apring

lemma line_dv (p : Pt) : line p dv = basis 0 := by
  have : ζ p dv = 0 := map_zero (zForm p.u)
  unfold line
  rw [this]
  apring

lemma line_dw (p : Pt) : line p dw = basis 3 := by
  have : ζ p dw = 0 := map_zero (zForm p.u)
  unfold line
  rw [this]
  apring

lemma line_vertical (p : Pt) (c : ℂ) : line p (vertical p c) = 0 := by
  have : ζ p (vertical p c) = 0 := zForm_vertical ..
  unfold line
  rw [this]
  apring

lemma line_turn {c : ℂ} (hc : c ≠ 0) (p d : Pt) :
    line (p.turn c) (d.turn c) =
      quad (d.v : ℂ) (rot c * ζ p d) (conj (rot c * ζ p d)) d.w := by
  have : ζ (p.turn c) (d.turn c) = rot c * ζ p d := zForm_smul hc ..
  rw [line, this]
  rfl

lemma omega_vertical (hp : p.u ≠ 0) (c : ℂ) :
    omega p (vertical p c) = -I * c.im := by
  change aForm p.u (c • p.u) = _
  rw [aForm_eq, vertForm_vertical hp]

lemma omega_turn {c : ℂ} (hc : c ≠ 0) (p d : Pt) :
    omega (p.turn c) (d.turn c) = omega p d :=
  aForm_smul hc ..

/-! ## Form of a row -/

lemma form_vertical (p : Pt) (r : Row) (c : ℂ) : form p r (vertical p c) = 0 := by
  rw [form_apply, line_vertical, pair_zero_right]

lemma form_dv (p : Pt) (r : Row) : form p r dv = r 0 := by
  rw [form_apply, line_dv, pair_basis_right]

lemma form_dw (p : Pt) (r : Row) : form p r dw = r 3 := by
  rw [form_apply, line_dw, pair_basis_right]

lemma form_rc (p : Pt) (r : Row) : form p (rc r) = cc (form p r) := by
  apply ContinuousLinearMap.ext
  intro d
  rw [cc_apply, form_apply, form_apply]
  simpa only [rc_line] using pair_rc_rc r (line p d)

lemma form_add (p : Pt) (r s : Row) : form p (r + s) = form p r + form p s := by
  apply ContinuousLinearMap.ext
  intro d
  simp only [add_apply, form_apply, pair_add_left]

lemma form_smul (p : Pt) (r : Row) (z : ℂ) : form p (z • r) = z • form p r := by
  apply ContinuousLinearMap.ext
  intro d
  simp only [smul_apply, form_apply, pair_smul_left, smul_eq_mul]

lemma half_root (z : ℂ) : z / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) * z / 2 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [div_eq_iff]
  · linear_combination -z / 2 * h
  · exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne'

lemma form_horiz (hp : p.u ≠ 0) (r : Row) (z : ℂ) :
    form p r (0, z • horiz p.u) = (z * r 1 + conj z * r 2) / (Real.sqrt 2 : ℂ) := by
  rw [form_apply, line, ζ_apply]
  rw [show Pt.u (0, z • horiz p.u) = z • horiz p.u from rfl, zForm_horiz hp,
    half_root, half_root]
  apring

lemma readRow_form (hp : p.u ≠ 0) (r : Row) : readRow p (form p r) = r := by
  have h := form_horiz hp r 1
  rw [one_smul] at h
  unfold readRow
  rw [form_dv, form_dw, h, form_horiz hp]
  dsimp only
  simp only [half_root]
  apring [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma form_injective (hp : p.u ≠ 0) : Function.Injective (form p) :=
  Function.LeftInverse.injective (readRow_form hp)

lemma decompose (hp : p.u ≠ 0) (d : Pt) :
    d.v • dv + d.w • dw + vertical p (vertForm p.u d.u) +
      (Real.sqrt 2 * (ζ p d).re) • (0, horiz p.u) +
      (Real.sqrt 2 * (ζ p d).im) • (0, I • horiz p.u) = d := by
  rw [ζ_apply]
  have h := vert_z_decomp hp d.u
  unfold vertical
  generalize vertForm p.u d.u = c, zForm p.u d.u = z, horiz p.u = q at *
  apply Prod.ext
  · apring
  · exact Eq.trans (by apring) h

lemma form_readRow (hp : p.u ≠ 0) {A : Form} (h : ∀ c, A (vertical p c) = 0) :
    form p (readRow p A) = A := by
  apply ContinuousLinearMap.ext
  intro d
  rw [form_apply]
  conv_rhs => rw [← decompose hp d]
  simp only [map_add, map_smul, h]
  unfold readRow line
  dsimp only
  simp only [half_root]
  generalize ζ p d = z, A dv = v, A dw = w,
    A (0, horiz p.u) = a, A (0, I • horiz p.u) = b
  apring

/-! ## Extensionality; two-forms -/

lemma row_ext (hp : p.u ≠ 0) {r s : Row} (h : ∀ d, pair r (line p d) = pair s (line p d)) :
    r = s :=
  form_injective hp (ContinuousLinearMap.ext h)

lemma row₂_ext (hp : p.u ≠ 0) {f g : Fin 4 → Fin 4 → ℂ}
    (h : ∀ d e, pair₂ f (line p d) (line p e) = pair₂ g (line p d) (line p e)) :
    f = g := by
  funext i
  apply row_ext hp
  intro e
  exact congrFun (row_ext hp fun d => h d e) i

lemma row_zero (hp : p.u ≠ 0) {r : Row} (h : ∀ d, pair r (line p d) = 0) : r = 0 :=
  row_ext hp (fun d => by rw [h, pair_zero_left])

lemma pair₂_zero (r t : Row) : pair₂ 0 r t = 0 := by apring

lemma pair₂_wed (r t x y : Row) :
    pair₂ (wed r t) x y = pair r x * pair t y - pair r y * pair t x := by apring

lemma pair₂_wed_line (p : Pt) (r t : Row) (d e : Pt) :
    pair₂ (wed r t) (line p d) (line p e) = ww (form p r) (form p t) d e :=
  pair₂_wed ..

lemma pair₂_flip (p : Pt) (f : Fin 4 → Fin 4 → ℂ) (d e : Pt) :
    pair₂ (fun i j => conj (f (flip i) (flip j))) (line p d) (line p e) =
      conj (pair₂ f (line p d) (line p e)) := by
  unfold line
  generalize ζ p d = z, ζ p e = w
  apring

lemma pair₂_add (f g : Fin 4 → Fin 4 → ℂ) (x y : Row) :
    pair₂ (fun i j => f i j + g i j) x y = pair₂ f x y + pair₂ g x y := by apring

lemma pair₂_sub (f g : Fin 4 → Fin 4 → ℂ) (x y : Row) :
    pair₂ (fun i j => f i j - g i j) x y = pair₂ f x y - pair₂ g x y := by apring

lemma pair₂_const_mul (z : ℂ) (f : Fin 4 → Fin 4 → ℂ) (x y : Row) :
    pair₂ (fun i j => z * f i j) x y = z * pair₂ f x y := by apring

/-! ## Equivariance -/

lemma form_turn (k : ℤ) {c : ℂ} (hc : c ≠ 0) (p : Pt) (r : Row) (d : Pt) :
    form (p.turn c) (turn k c r) (d.turn c) = rot c ^ k * form p r d := by
  rw [form_apply, line_turn hc, form_apply, line]
  unfold pair turn
  simp only [wt, quad_0, quad_1, quad_2, quad_3, add_zero, map_mul,
    zpow_add₀ (rot_ne_zero hc), zpow_neg, zpow_one, ← conj_rot]
  have h := rot_unit hc
  generalize ζ p d = z, rot c ^ k = g, rot c = w at *
  apring [h]

lemma turn_of_form (hp : p.u ≠ 0) (k : ℤ) {c : ℂ} (hc : c ≠ 0) {r r' : Row}
    (h : ∀ d, form (p.turn c) r' (d.turn c) = rot c ^ k * form p r d) :
    r' = turn k c r := by
  apply form_injective (p := p.turn c) (smul_ne_zero hc hp)
  apply ContinuousLinearMap.ext
  intro d
  have hd : (d.turn c⁻¹).turn c = d :=
    Prod.ext rfl (smul_inv_smul₀ hc d.u)
  rw [← hd, h, form_turn k hc]

lemma D_readRow (f : Pt → ℂ) (p : Pt) :
    D 1 f p = readRow p (fderiv ℝ f p) := by
  simp only [D, readRow, Complex.ofReal_one, one_mul]

lemma vertical_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pt → E} {g : ℂ → E} {v : E} {z : ℂ}
    (hf : DifferentiableAt ℝ f p) (he : ∀ c : ℂ, c ≠ 0 → f (p.turn c) = g c)
    (hd : HasDerivAt (fun t : ℝ => g (1 + t • z)) v 0) :
    fderiv ℝ f p (vertical p z) = v :=
  vertical_eq (hf.hasFDerivAt.comp (f := fun u => (p.1, u)) p.u
    (hasFDerivAt_prodMk_right ..)) he hd

/-- The vertical spin rule lets one convert AP horizontal scalar
derivatives into ordinary derivatives along arbitrary tangents. -/
lemma scalar_rule (hp : p.u ≠ 0) (k : ℤ) {f : Pt → ℂ}
    (hd : DifferentiableAt ℝ f p)
    (hs : ∀ c : ℂ, c ≠ 0 → f (p.turn c) = rot c ^ k * f p)
    (d : Pt) :
    fderiv ℝ f p d + 2 * k * omega p d * f p =
      pair (D 1 f p) (line p d) := by
  let ι (u : Q) : Pt := (p.1, u)
  have hf := hd.hasFDerivAt.comp p.u (f := ι) (hasFDerivAt_prodMk_right ..)
  have h := fderiv_spin (k := k) (f := f ∘ ι) hp hs hf.differentiableAt d.u
  unfold eth ethBar at h
  rw [hf.fderiv] at h
  have h' :
      fderiv ℝ f p (0, d.u) + 2 * k * omega p d * f p =
        ζ p d * readRow p (fderiv ℝ f p) 1 +
        conj (ζ p d) * readRow p (fderiv ℝ f p) 2 := h
  have hd' : d = d.v • dv + d.w • dw + (0, d.u) := by apring
  rw [D_readRow]
  conv_lhs => lhs; rw [hd', map_add, map_add, map_smul, map_smul]
  rw [add_assoc, h']
  unfold pair line
  rw [quad_0, quad_1, quad_2, quad_3]
  generalize readRow p (fderiv ℝ f p) 1 = a, readRow p (fderiv ℝ f p) 2 = b, ζ p d = z
  apring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
