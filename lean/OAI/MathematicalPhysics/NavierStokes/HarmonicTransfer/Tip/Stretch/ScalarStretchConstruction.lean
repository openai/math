module

public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.ScalarLine
public import OAI.Analysis.AsymptoticField.JetTactic
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.StandardScale.Elem

/-!
# Scalar stretch construction

## Windows for stretching

Construct a smooth transition from zero to one on an interval,
using an average rather than just a single raw step in order to
get a near-optimal explicit bound on the derivative. Use these to
make the even and odd cutoffs `pane` and `tail`, with their first two
derivatives controlled.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Stretch
open Analysis.AsymptoticField ScalarLine Set
open scoped FastCol
variable [Scale]

theorem jet_aff {a b c : ℝ} {x t k : 𝓡} {f : 𝓡 → 𝓡}
    (h : JetBound (dirs b) f (t + k * x) c) (m : ‖k‖ * a ≤ b) :
    JetBound (dirs a) (fun x => f (t + k * x)) x c :=
  h.comp_affine_one t k (fun _ hv => show ‖_‖ ≤ b by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg k)).trans m)

theorem jet_reflect {a c : ℝ} {x : 𝓡} {f : 𝓡 → 𝓡}
    (h : JetBound (dirs a) f (-x) c) :
    JetBound (dirs a) (fun x => f (-x)) x c := by
  simpa using jet_aff (x := x) (t := 0) (k := -1) (f := f) (a := a)
    (b := a) (c := c) (by simpa) (by simp)

namespace Window

/-!
A one-sided ramp, then its two-sided odd/even combinations.
`a` nonnegative core radius; `b` positive flank width.
The ramp is an average of the smooth step `cstep` over moving
intervals. This exposes a useful derivative bound and provides our
unit-mass pulses following each end of the core.
-/

def mark (a b c x : 𝓡) := c - 8 / b * a + 8 / b * x

def ramp (a b x : 𝓡) :=
  (prim cstep (mark a b 0 x) - prim cstep (mark a b (-7) x)) / 7

def dr (a b x : 𝓡) :=
  8 / 7 / b * (cstep (mark a b 0 x) - cstep (mark a b (-7) x))

theorem mark_le (a b x) : mark a b (-7) x ≤ mark a b 0 x :=
  add_le_add_left (sub_le_sub_right (by norm_num) _) _

theorem value (a b x) :
    ∃ z ∈ Icc (mark a b (-7) x) (mark a b 0 x), ramp a b x = cstep z := by
  obtain ⟨z, hz, e⟩ := (prim_line regular_cstep).mvt (mark_le a b x)
  exact ⟨z, hz, by rw [ramp, e]; unfold mark; ring⟩

theorem mark_deriv (a b c x) : HasDerivAt (mark a b c) (8 / b) x :=
  (((hasDerivAt_id' x).const_mul _).const_add _).congr_deriv (mul_one _)

theorem ramp_line (a b) : Line (ramp a b) (dr a b) := by
  have m (c) : Regular (mark a b c) :=
    (RegularOn.const _).add ((RegularOn.const _).mul .id)
  have h := prim_line regular_cstep
  refine ⟨((h.reg.after (m _)).sub (h.reg.after (m _))).div (.const 7) (by intros; norm_num),
    fun x => ?_⟩
  exact ((((h.hd _).comp x (mark_deriv ..)).sub
    ((h.hd _).comp x (mark_deriv ..))).div_const _).congr_deriv (by unfold dr; ring)

theorem jet_ramp (a b x) : JetBound (dirs ‖b‖) (ramp a b) x 1 := by
  have j (c) : JetBound (dirs ‖b‖) (fun x => cstep (mark a b c x)) x 1 :=
    jet_aff (cjet_cstep _) (by trop)
  obtain ⟨z, -, e⟩ := value a b x
  exact (ramp_line a b).jetNorm ((JetBound.const _).mul ((j _).sub (j _)))
    (by rw [e]; exact (cjet_cstep _).norm) (by trop)

theorem dr_arch (a b x) : deriv (dr a b) x ≼ₐ b⁻¹ ^ 2 := by
  have d (y) : stepDot y ≼ₐ 1 := by
    obtain ⟨B, h⟩ := cstep_fee 1
    have l : |stepDot y| ≤ fixed B := by simpa [stepDot, cds_singleton] using h y [1] rfl
    ctrop [l]
  have e := ((((hasDerivAt_cstep _).comp x (mark_deriv a b 0 x)).sub
    ((hasDerivAt_cstep _).comp x (mark_deriv a b (-7) x))).const_mul (8 / 7 / b)).deriv
  change deriv (dr a b) x = _ at e
  rw [e]
  ctrop [d (mark a b 0 x), d (mark a b (-7) x)]

def tail (a b x : 𝓡) := ramp a b x - ramp a b (-x)
def bell (a b x : 𝓡) := dr a b x + dr a b (-x)
def pane (a b x : 𝓡) := 1 - ramp a b x - ramp a b (-x)
def edge (a b x : 𝓡) := -dr a b x + dr a b (-x)

theorem tail_line (a b) : Line (tail a b) (bell a b) := by
  let h := ramp_line a b
  refine ⟨h.reg.sub (h.reg.after RegularOn.id.neg), fun x => ?_⟩
  exact ((h.hd x).sub ((h.hd _).comp x (hasDerivAt_id' x).neg)).congr_deriv (by simp [bell])

theorem pane_line (a b) : Line (pane a b) (edge a b) := by
  let h := ramp_line a b
  refine ⟨((RegularOn.const _).sub h.reg).sub (h.reg.after RegularOn.id.neg), fun x => ?_⟩
  exact (((h.hd x).const_sub 1).sub
    ((h.hd _).comp x (hasDerivAt_id' x).neg)).congr_deriv (by simp [edge])

theorem bell'_arch (a b x) : deriv (bell a b) x ≼ₐ b⁻¹ ^ 2 := by
  have h := (mk_line (ramp_line a b).regular_d).hd
  have e := ((h x).add ((h (-x)).comp x (hasDerivAt_id' x).neg)).deriv
  change deriv (bell a b) x = _ at e
  rw [e]
  ctrop [dr_arch a b x, dr_arch a b (-x)]

theorem jet_tail (a b x) : JetBound (dirs ‖b‖) (tail a b) x 1 :=
  ((jet_ramp ..).sub (jet_reflect (jet_ramp ..))).mono (le_of_eq (max_self ..))

theorem jet_pane (a b x) : JetBound (dirs ‖b‖) (pane a b) x 1 :=
  (((JetBound.const _).sub (jet_ramp ..)).sub (jet_reflect (jet_ramp ..))).mono (by simp)

@[simp] theorem bell_neg (a b x) : bell a b (-x) = bell a b x := by simp [bell, add_comm]
@[simp] theorem pane_neg (a b x) : pane a b (-x) = pane a b x := by simp [pane]; ring

structure OK (a b : 𝓡) : Prop where
  start : 0 ≤ a
  pos : 0 < b

namespace OK
variable {a b x : 𝓡}

theorem left (h : OK a b) (hx : x ≤ a) : ramp a b x = 0 ∧ dr a b x = 0 := by
  have l : mark a b 0 x ≤ 0 := by have := h.pos; unfold mark; field_simp; linarith
  obtain ⟨z, hz, e⟩ := value a b x
  simp [e, dr, cstep_zero_of_nonpos (hz.2.trans l), cstep_zero_of_nonpos l,
    cstep_zero_of_nonpos ((mark_le ..).trans l)]

theorem right (h : OK a b) (hx : a + b ≤ x) : ramp a b x = 1 ∧ dr a b x = 0 := by
  have l : 1 ≤ mark a b (-7) x := by have := h.pos; unfold mark; field_simp; linarith
  obtain ⟨z, hz, e⟩ := value a b x
  simp [e, dr, cstep_one_of_one_le (l.trans hz.1), cstep_one_of_one_le l,
    cstep_one_of_one_le (l.trans (mark_le ..))]

theorem zero (h : OK a b) (hx : 0 ≤ x) : ramp a b (-x) = 0 ∧ dr a b (-x) = 0 :=
  h.left ((neg_nonpos.mpr hx).trans h.start)

theorem sides (h : OK a b) (x) :
    pane a b x = 1 - ramp a b |x| ∧ bell a b x = dr a b |x| ∧
    edge a b x * x = -bell a b x * |x| := by
  rcases le_total 0 x with hx | hx
  · simp [pane, bell, edge, abs_of_nonneg hx, h.zero hx]
  · simp [pane, bell, edge, abs_of_nonpos hx, h.left (hx.trans h.start)]

theorem pane_mem (h : OK a b) (x) : pane a b x ∈ Icc 0 1 := by
  obtain ⟨_, _, e⟩ := value a b |x|
  rw [(h.sides x).1, e]
  exact ⟨sub_nonneg.mpr (cstep_le_one _), sub_le_self _ (cstep_nonneg _)⟩

theorem bell_mem (h : OK a b) (x) : bell a b x ∈ Icc 0 (8 / 7 / b) := by
  rw [(h.sides x).2.1]
  have p : 0 ≤ 8 / 7 / b := div_nonneg (by norm_num) h.pos.le
  exact ⟨mul_nonneg p (sub_nonneg.mpr (monotone_cstep (mark_le ..))),
    mul_le_of_le_one_right p ((sub_le_self _ (cstep_nonneg _)).trans (cstep_le_one _))⟩

theorem inner (h : OK a b) (hx : |x| ≤ a) :
    tail a b x = 0 ∧ bell a b x = 0 ∧ pane a b x = 1 ∧ edge a b x = 0 := by
  simp [tail, bell, pane, edge, h.left ((le_abs_self x).trans hx),
    h.left ((neg_le_abs x).trans hx)]

theorem tail_one (h : OK a b) (hx : a + b ≤ x) : tail a b x = 1 := by
  rw [tail, (h.right hx).1, (h.zero (by linarith [h.pos, h.start] : 0 ≤ x)).1, sub_zero]

theorem bell_zero (h : OK a b) (hx : a + b ≤ |x|) : bell a b x = 0 := by
  rw [(h.sides x).2.1, (h.right hx).2]

theorem pane_zero (h : OK a b) (hx : a + b ≤ |x|) : pane a b x = 0 := by
  rw [(h.sides x).1, (h.right hx).1, sub_self]

theorem jet_bell (h : OK a b) (x) : JetBound (dirs ‖b‖) (bell a b) x (1 / ‖b‖) :=
  (tail_line a b).jetNorm_d (jet_tail a b x) (norm_pos_iff.mpr h.pos.ne')

theorem bell_at_zero (h : OK a b) : bell a b 0 = 0 :=
  (h.inner (by simpa using h.start)).2.1

end OK
end Window

/-!
## Scalar stretching profiles

Like Paper II A5.5 we use a variant of asinh. We prescribe the
derivative with a spike in the middle and small taper farther out.
In the vertical segment we also need a definite macroscopic expansion
of each end: a jump in the scalar profile, smoothed on that same fine
spatial scale.

`Recipe` gives the stretch design parameters, `E` the stage in the
stretch segment. `Recipe.f E` is one such scalar map. In this file we
show the maps have strictly positive derivative, and give order bounds across stages.
-/

structure Recipe where
  W : 𝓡 -- support radius
  μ : 𝓡 -- spike scale (rounding scaled down by expansion factor)
  A : 𝓡 -- final expansion factor
  J : 𝓡 -- jump

namespace Recipe
open Window

structure Good (r : Recipe) : Prop where
  wp : 0 < r.W
  wn : ‖r.W‖ = 1
  w_le : r.W ≤ 1
  μp : 0 < r.μ
  μn : ‖r.μ‖ = 1
  tiny : r.μ * clogN ≺ₐ r.W ^ 2
  big : 1 ≤ r.A
  large : 1 < ‖r.A‖
  j_nn : 0 ≤ r.J
  j_le : r.J ≤ 2 * r.W ^ 2 / 9

variable (r : Recipe)
def core := r.W / 8
def broad := 7 * r.W / 8
def jL := 16 / r.A

def chi := pane r.core r.broad

def u (E : 𝓡) := r.μ / E
def coeff (E : 𝓡) := r.μ - r.u E
def root (E x : 𝓡) := csqrt (x ^ 2 + r.u E ^ 2)

def spike (E x : 𝓡) := r.coeff E * r.chi x / r.root E x
def bulge (E : 𝓡) := prim (r.spike E)
def jump (E : 𝓡) := r.J * cstep (2 * E / r.A - 1)
def mass (E : 𝓡) := r.bulge E r.W + r.jump E

/-- A scalar stretch. -/
def f (E x : 𝓡) :=
  x + r.bulge E x + r.jump E * tail r.jL r.jL x - r.mass E * tail r.core r.broad x

def jumpRate (E x : 𝓡) := r.jump E * bell r.jL r.jL x
def taper (E x : 𝓡) := r.mass E * bell r.core r.broad x
def d (E x : 𝓡) := 1 + r.spike E x + r.jumpRate E x - r.taper E x

@[simp] theorem d_neg (E x) : r.d E (-x) = r.d E x := by
  simp [d, spike, root, chi, jumpRate, taper]
@[simp] theorem bulge_zero (E) : r.bulge E 0 = 0 := prim_zero _
@[simp] theorem f_zero (E) : r.f E 0 = 0 := by simp [f, tail]
@[simp] theorem spike_one (x) : r.spike 1 x = 0 := by simp [spike, coeff, u]

namespace Good
variable {r : Recipe} {E F x : 𝓡}

variable (h : Good r)
include h

theorem ap : 0 < r.A := zero_lt_one.trans_le h.big
theorem a2 : 2 < r.A := by ctrop (mode := fine) [h.ap, h.large]
theorem oμ : r.μ ≺ₐ r.W := by ctrop [h.tiny, h.wp, h.w_le]
theorem core_pos : 0 < r.core := div_pos h.wp (by norm_num)
theorem broad_pos : 0 < r.broad := div_pos (mul_pos (by norm_num) h.wp) (by norm_num)
theorem core_n : ‖r.core‖ = 1 := by unfold core; trop [h.wn]
theorem broad_n : ‖r.broad‖ = 1 := by unfold broad; trop [h.wn]
theorem jl_pos : 0 < r.jL := div_pos (by norm_num) h.ap
theorem jl_n : ‖r.jL‖ = ‖r.A‖⁻¹ := by unfold jL; trop [h.large]
theorem jl_core : r.jL + r.jL < r.core := by
  ctrop (mode := fine) [h.jl_n, h.core_n, h.core_pos, h.large, h.jl_pos]

omit h in
theorem ends (r : Recipe) : r.core + r.broad = r.W := by unfold core broad; ring

theorem jl_w : r.jL + r.jL ≤ r.W := by linarith [h.jl_core, h.broad_pos, ends r]
theorem μ_core : r.μ < r.core := by unfold core; ctrop [h.oμ, h.wp]

theorem band : OK r.core r.broad := ⟨h.core_pos.le, h.broad_pos⟩
theorem launch : OK r.jL r.jL := ⟨h.jl_pos.le, h.jl_pos⟩

theorem chi_nn (x) : 0 ≤ r.chi x := (h.band.pane_mem _).1
theorem chi_le (x) : r.chi x ≤ 1 := (h.band.pane_mem _).2
theorem chi_core (hx : |x| ≤ r.core) : r.chi x = 1 := (h.band.inner hx).2.2.1
theorem chi_out (hx : r.W ≤ |x|) : r.chi x = 0 := h.band.pane_zero ((ends r).trans_le hx)

/-! ### Jump and jump bell -/

theorem jump_nn (E) : 0 ≤ r.jump E := mul_nonneg h.j_nn (cstep_nonneg _)

theorem jump_le (E) : r.jump E ≤ 2 * r.W ^ 2 / 9 :=
  (mul_le_of_le_one_right h.j_nn (cstep_le_one _)).trans h.j_le

theorem jump_mono : Monotone r.jump := by
  intro x y hxy
  unfold jump
  apply mul_le_mul_of_nonneg_left _ h.j_nn
  apply monotone_cstep
  have := h.ap
  gcongr

theorem jump_off (lo : 2 * E ≤ r.A) : r.jump E = 0 := by
  rw [jump, cstep_zero_of_nonpos (sub_nonpos.mpr ((div_le_one h.ap).mpr lo)), mul_zero]

theorem jump_final : r.jump r.A = r.J := by
  rw [jump, mul_div_cancel_right₀ _ h.ap.ne', cstep_one_of_one_le (by norm_num), mul_one]

theorem rate_nn (E x) : 0 ≤ r.jumpRate E x :=
  mul_nonneg (h.jump_nn E) (h.launch.bell_mem x).1

theorem rate_mono (le : E ≤ F) (x) : r.jumpRate E x ≤ r.jumpRate F x :=
  mul_le_mul_of_nonneg_right (h.jump_mono le) (h.launch.bell_mem x).1

omit h in
theorem jump_dry (dry : r.J = 0) (E) : r.jump E = 0 := by simp [jump, dry]

theorem d_out (E) (hx : r.W ≤ |x|) : r.d E x = 1 := by
  simp [d, spike, h.chi_out hx, jumpRate, h.launch.bell_zero (h.jl_w.trans hx), taper,
    h.band.bell_zero ((ends r).trans_le hx)]

/-! ### The spike and its primitive; the log estimate -/

variable (hE : 1 ≤ E)
include hE

theorem up : 0 < r.u E := div_pos h.μp (zero_lt_one.trans_le hE)
theorem u_le : r.u E ≤ r.μ := div_le_self h.μp.le hE
theorem coeff_nn : 0 ≤ r.coeff E := sub_nonneg.mpr (h.u_le hE)
theorem coeff_le : r.coeff E ≤ r.μ := sub_le_self _ (h.up hE).le

theorem base_pos (x) : 0 < x ^ 2 + (r.u E) ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos (h.up hE) _)
theorem root_pos (x) : 0 < r.root E x := csqrt_pos.mpr (h.base_pos hE _)
theorem root_sq (x) : r.root E x ^ 2 = x ^ 2 + (r.u E) ^ 2 := sq_csqrt (h.base_pos hE _).le

theorem root_ge (x) : r.u E ≤ r.root E x := by
  rw [← sq_le_sq₀ (h.up hE).le (h.root_pos hE x).le, h.root_sq hE]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem root_ge_abs (x) : |x| ≤ r.root E x := by
  rw [← sq_le_sq₀ (abs_nonneg x) (h.root_pos hE x).le, h.root_sq hE, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem root_le (x) : r.root E x ≤ |x| + r.u E := by
  rw [← sq_le_sq₀ (h.root_pos hE x).le (add_nonneg (abs_nonneg _) (h.up hE).le),
    h.root_sq hE, add_sq, sq_abs]
  gcongr
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (h.up hE).le)

theorem root_zero : r.root E 0 = r.u E :=
  le_antisymm (by simpa using h.root_le hE 0) (h.root_ge hE _)

theorem spike_nn (x) : 0 ≤ r.spike E x :=
  div_nonneg (mul_nonneg (h.coeff_nn hE) (h.chi_nn x)) (h.root_pos hE x).le

theorem spike_zero : r.spike E 0 = E - 1 := by
  rw [spike, h.root_zero hE, h.chi_core (by simpa using h.core_pos.le), mul_one, coeff, u]
  field_simp [zero_lt_one.trans_le hE]
  exact mul_div_cancel_left₀ _ h.μp.ne'

theorem spike_mono (hF : E ≤ F) (x) : r.spike E x ≤ r.spike F x := by
  have u : r.u F ≤ r.u E := div_le_div_of_nonneg_left h.μp.le (zero_lt_one.trans_le hE) hF
  have p := h.up (hE.trans hF)
  exact div_le_div₀ (mul_nonneg (h.coeff_nn (hE.trans hF)) (h.chi_nn x))
    (mul_le_mul_of_nonneg_right (sub_le_sub_left u _) (h.chi_nn x)) (h.root_pos (hE.trans hF) x)
    (csqrt_le_csqrt (by gcongr))

omit hE

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {e g : X → 𝓡}

theorem regular_spike (re : Regular e) (rg : Regular g) (ge : ∀ x, 1 ≤ e x) :
    Regular fun x => r.spike (e x) (g x) := by
  have ru : Regular fun x => r.u (e x) :=
    (RegularOn.const _).div re (fun x _ => (zero_lt_one.trans_le (ge x)).ne')
  have rt : Regular fun x => r.root (e x) (g x) :=
    ((rg.pow 2).add (ru.pow 2)).csqrt (fun x _ => h.base_pos (ge x) _)
  have rc : Regular fun x => r.chi (g x) := (pane_line ..).reg.after rg
  exact (((RegularOn.const _).sub ru).mul rc).div rt (fun x _ => (h.root_pos (ge x) _).ne')

omit h in
theorem regular_jump (re : Regular e) (r : Recipe) : Regular fun x => r.jump (e x) := by
  unfold jump
  simp only [div_eq_mul_inv]
  fun_prop

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem regular_bulge (re : Regular e) (rg : Regular g) (ge : ∀ x, 1 ≤ e x) :
    Regular fun x => r.bulge (e x) (g x) :=
  prim_regular (f := fun x => r.spike (e x))
    (h.regular_spike (re.after RegularOn.id.fst) RegularOn.id.snd (fun x => ge x.1)) rg

theorem regular_mass (re : Regular e) (ge : ∀ x, 1 ≤ e x) :
    Regular fun x => r.mass (e x) :=
  (h.regular_bulge re (.const _) ge).add (regular_jump re r)

theorem regular_f (re : Regular e) (rg : Regular g) (ge : ∀ x, 1 ≤ e x) :
    Regular fun x => r.f (e x) (g x) :=
  ((rg.add (h.regular_bulge re rg ge)).add
      ((regular_jump re r).mul ((tail_line ..).reg.after rg))).sub
    ((h.regular_mass re ge).mul ((tail_line ..).reg.after rg))

end

include hE

theorem bulge_line : Line (r.bulge E) (r.spike E) :=
  prim_line (h.regular_spike (.const E) .id (fun _ => hE))

theorem line : Line (r.f E) (r.d E) :=
  ⟨h.regular_f (.const E) .id (fun _ => hE),
   fun x => (((hasDerivAt_id' x).add ((h.bulge_line hE).hd x)).add
     (((tail_line ..).hd x).const_mul _)).sub (((tail_line ..).hd x).const_mul _)⟩

theorem f_neg (x) : r.f E (-x) = -r.f E x :=
  (h.line hE).odd (r.f_zero E) (r.d_neg E) x

theorem bulge_mono : Monotone (r.bulge E) :=
  (h.bulge_line hE).mono (h.spike_nn hE)

theorem bulge_nn (hx : 0 ≤ x) : 0 ≤ r.bulge E x := by simpa using h.bulge_mono hE hx

theorem bulge_stop (hx : r.W ≤ x) : r.bulge E x = r.bulge E r.W := by
  obtain ⟨z, hz, e⟩ := (h.bulge_line hE).mvt hx
  rw [spike, h.chi_out (hz.1.trans (le_abs_self z)), mul_zero, zero_div, zero_mul] at e
  exact sub_eq_zero.mp e

private theorem spike_log (hx : 0 ≤ x) :
    r.spike E x ≤ 2 * r.μ * (x + r.u E)⁻¹ := by
  have xp := add_pos_of_nonneg_of_pos hx (h.up hE)
  rw [← div_eq_mul_inv, spike, div_le_div_iff₀ (h.root_pos hE x) xp,
    mul_comm 2, mul_assoc r.μ]
  apply mul_le_mul _ _ xp.le h.μp.le
  · exact (mul_le_of_le_one_right (h.coeff_nn hE) (h.chi_le x)).trans (h.coeff_le hE)
  · linarith [(le_abs_self x).trans (h.root_ge_abs hE x), h.root_ge hE x]

private theorem bulge_log (hx : 0 < x) :
    r.bulge E x ≤ 2 * r.μ * clog ((x + r.u E) / r.u E) := by
  let g y := r.bulge E y - 2 * r.μ * clog (y + r.u E)
  have pos y (hy : 0 ≤ y) := add_pos_of_nonneg_of_pos hy (h.up hE)
  let b := h.bulge_line hE
  have hg : NearlyInternalOn g (Icc 0 x) :=
    (b.reg.ni.mono (subset_univ _)).sub ((NearlyInternalOn.const _).mul
      ((NearlyInternalOn.id.add (.const _)).clog (fun y hy => (pos y hy.1).ne')))
  have hd (y) (hy : y ∈ Ioo 0 x) :
      HasDerivAt g (r.spike E y - 2 * r.μ * (y + r.u E)⁻¹) y :=
    (b.hd y).sub ((((hasDerivAt_clog (pos y hy.1.le).ne').comp y
      ((hasDerivAt_id' y).add_const _)).congr_deriv (mul_one _)).const_mul _)
  have l := hg.le_of_deriv_nonpos hx.le fun y hy =>
    ⟨_, hd y hy, sub_nonpos.mpr (h.spike_log hE hy.1.le)⟩
  dsimp [g] at l
  rw [bulge_zero, zero_add] at l
  rw [clog_div (pos x hx.le).ne' (h.up hE).ne']
  linarith only [l]

theorem bulge_small : r.bulge E r.W ≺ₐ r.W ^ 2 := by
  ctrop [h.bulge_log hE h.wp, h.bulge_nn hE h.wp.le,
    av_clog_arch ((r.W + r.u E) / r.u E), h.tiny]

/-! ### Stretch map and dilation. Unit lower bound, support,
cheap ratios across stages; initial and final geometry. -/

theorem f_stop (hx : r.W ≤ x) : r.f E x = x := by
  rw [f, mass, h.bulge_stop hE hx, h.launch.tail_one (h.jl_w.trans hx),
    h.band.tail_one ((ends r).trans_le hx)]
  ring

theorem f_out (hx : r.W ≤ |x|) : r.f E x = x := by
  rcases abs_choice x with hx' | hx'
  · exact h.f_stop hE (hx.trans_eq hx')
  exact neg_inj.mp ((h.f_neg hE x).symm.trans (h.f_stop hE (hx.trans_eq hx')))

theorem d_zero : r.d E 0 = E := by
  rw [d, h.spike_zero hE, jumpRate, h.launch.bell_at_zero, taper, h.band.bell_at_zero]
  ring

theorem mass_dry (dry : r.J = 0) : r.mass E ≺ₐ r.W ^ 2 := by
  simpa [mass, jump_dry dry] using h.bulge_small hE

theorem mass_nn : 0 ≤ r.mass E :=
  add_nonneg (h.bulge_nn hE h.wp.le) (h.jump_nn E)

theorem mass_le : r.mass E ≤ r.W ^ 2 / 4 := by
  have : r.bulge E r.W ≤ r.W ^ 2 / 36 := by ctrop [h.bulge_small hE, h.wp]
  unfold mass
  linarith [h.jump_le E]

theorem taper_nn (x) : 0 ≤ r.taper E x :=
  mul_nonneg (h.mass_nn hE) (h.band.bell_mem _).1

theorem taper_le (x) : r.taper E x ≤ r.W / 3 := by
  refine (mul_le_mul (h.mass_le hE) (h.band.bell_mem x).2 (h.band.bell_mem _).1
    ((h.mass_nn hE).trans (h.mass_le hE))).trans ?_
  unfold broad
  have := h.wp
  field_simp
  norm_num

theorem d_large (x) : 2 / 3 + r.spike E x ≤ r.d E x := by
  unfold d
  linarith only [h.rate_nn E x, h.taper_le hE x, h.w_le]

theorem d_ge (x) : 2 / 3 ≤ r.d E x :=
  (le_add_of_nonneg_right (h.spike_nn hE x)).trans (h.d_large hE x)
theorem d_pos (x) : 0 < r.d E x :=
  (show (0 : 𝓡) < 2 / 3 from by norm_num).trans_le (h.d_ge hE x)

theorem d_one_le (x) : 1 ≤ ‖r.d E x‖ := by ctrop (mode := fine) [h.d_ge hE x]

theorem d_stage (hF : E ≤ F) (x) : r.d E x ≤ r.d F x + r.taper F x := by
  unfold d
  linarith [h.spike_mono hE hF x, h.rate_mono hF x, h.taper_nn hE x]

theorem ratio (hF : E ≤ F) (x) : r.d E x / r.d F x ≤ 1 + r.W / 2 := by
  have g := hE.trans hF
  rw [div_le_iff₀ (h.d_pos g x), add_mul, one_mul]
  apply (h.d_stage hE hF x).trans
  apply add_le_add_right
  refine (h.taper_le g x).trans ?_
  calc
    r.W / 3 = r.W / 2 * (2 / 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.d_ge g x) (half_pos h.wp).le

theorem strict : StrictMono (r.f E) := (h.line hE).strict (h.d_pos hE)
theorem f_nn (hx : 0 ≤ x) : 0 ≤ r.f E x := by simpa using (h.strict hE).monotone hx

theorem f_abs (x) : r.f E |x| = |r.f E x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (h.f_nn hE hx)]
  rw [abs_of_nonpos hx, h.f_neg hE, abs_of_nonpos (by simpa using (h.strict hE).monotone hx)]

theorem f_mem {a} (ha : r.W ≤ a) (x) : |r.f E x| ≤ a ↔ |x| ≤ a := by
  rw [← h.f_abs hE x]
  exact Iff.trans (by rw [h.f_stop hE ha]) (h.strict hE).le_iff_le

omit hE

theorem bulge_one (x) : r.bulge 1 x = 0 := by
  obtain ⟨_, _, e⟩ := (h.bulge_line le_rfl).mvt' 0 x
  simpa using e

theorem jump_one : r.jump 1 = 0 := h.jump_off (by simpa using h.a2.le)

theorem f_one (x) : r.f 1 x = x := by simp [f, mass, h.bulge_one, h.jump_one]

theorem d_one (x) : r.d 1 x = 1 := by
  simp [d, jumpRate, taper, mass, h.bulge_one, h.jump_one]

/-- In the final stretch, the jump begins at infinitesimal image. -/
theorem f_jump_start : r.f r.A r.jL ≺ₐ 1 := by
  have jc : r.jL ≤ r.core := by linarith [h.jl_core, h.jl_pos]
  have abs := abs_of_pos h.jl_pos
  rw [f, (h.launch.inner abs.le).1, (h.band.inner (abs.trans_le jc)).1]
  have jm := h.bulge_mono h.big
    (show r.jL ≤ r.W by linarith [h.jl_pos, h.jl_w])
  have js : r.jL ≺ₐ 1 := by ctrop (mode := fine) [h.jl_n, h.large]
  ctrop [js, jm, h.bulge_nn h.big h.jl_pos.le, h.bulge_small h.big, h.wp, h.w_le]

theorem f_jump_end : r.J ≤ r.f r.A (r.jL + r.jL) := by
  have p := add_nonneg h.jl_pos.le h.jl_pos.le
  rw [f, h.launch.tail_one le_rfl, h.jump_final,
    (h.band.inner ((abs_of_nonneg p).trans_le h.jl_core.le)).1]
  linarith [h.bulge_nn h.big p]

end Good
end Recipe
end HarmonicTransfer.Tip.Stretch

end

end OAI.MathematicalPhysics.NavierStokes
