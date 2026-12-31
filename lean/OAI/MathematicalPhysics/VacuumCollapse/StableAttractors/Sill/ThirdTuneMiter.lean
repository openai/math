module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGateResults -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-!
# Constructing the normal charts

Jet chart for the would-be flat physical metric, postcomposed with
a special conformal transform to give cylinder-scale normality to first order.
First we do the finite-dimensional calculus,
then (after "API") specialize the jet order for our setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped Accelerate -- internal

-- begin internal

namespace Chart
open Extensions

/-! ### Special conformal map -/

local notation "V" => X 4
local notation "M" => Mat 4
local notation "η" => mink 3
local notation "B" => Mat.bil (mink 3)

def denom (c y : V) : ℝ := 1 - 2 * B c y + B c c * B y y

/-- Special conformal map. We need its first-order jet at zero (identity) and the
first derivative of its conformal factor, besides exact conformality on a neighborhood.
We calculate on lines. In particular, no Hessian calculation needed: the desired Hessian
identity will follow from pullback on Christoffel symbols. -/
def sk (c y : V) : V := (denom c y)⁻¹ • (y - B y y • c)

lemma denom_zero (c : V) : denom c 0 = 1 := by simp [denom]
lemma sk_zero (c : V) : sk c 0 = 0 := by simp [sk]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma smoothDen {c y : E → V} (hc : CAt ⊤ c x) (hy : CAt ⊤ y x) :
    CAt ⊤ (fun x => denom (c x) (y x)) x :=
  ((CAt.const (1 : ℝ)).sub ((CAt.const (2 : ℝ)).mul ((CAt.const η).bil hc hy))).add
    (((CAt.const η).bil hc hc).mul ((CAt.const η).bil hy hy))

lemma smoothSK {c y : E → V} (hc : CAt ⊤ c x) (hy : CAt ⊤ y x) (h : denom (c x) (y x) ≠ 0) :
    CAt ⊤ (fun x => sk (c x) (y x)) x :=
  ((smoothDen hc hy).inv h).smul (hy.sub (((CAt.const η).bil hy hy).smul hc))

lemma smoothFix {c y : V} (h : denom c y ≠ 0) : CAt ⊤ (sk c) y :=
  smoothSK (CAt.const c) (y := id) contDiffAt_id h

lemma flip (x y : V) : B x y = B y x := (temporal_mink 3).isMetric.symm.bil _ _

lemma quad_line (y u : V) :
    HasDerivAt (fun t : ℝ => B (y + t • u) (y + t • u)) (2 * B y u) 0 := by
  rw [flip y u]
  simpa using (hasDerivAt_affine y u 0).matQuad (temporal_mink 3).isMetric.symm

def slope (c y u : V) : ℝ := 0 - 2 * B c u + B c c * (2 * B y u)

lemma denom_line (c y u : V) :
    HasDerivAt (fun t : ℝ => denom c (y + t • u)) (slope c y u) 0 := by
  have h : HasDerivAt (fun t : ℝ => B c (y + t • u)) (B c u) 0 := by
    simp only [Mat.bil_add_right, Mat.bil_smul_right]
    exact hasDerivAt_affine (B c y) (B c u) 0
  exact ((hasDerivAt_const _ (1 : ℝ)).sub (h.const_mul 2)).add
    ((quad_line y u).const_mul (B c c))

lemma sk_jac {c y : V} (h : denom c y ≠ 0) (u : V) :
    denom c y • (jac (sk c) y).mv u =
      u - (2 * B y u) • c - slope c y u • sk c y := by
  have d := denom_line c y u
  have v := d.smul (((smoothFix h).diff le_top).along_line u)
  simp only [zero_smul, add_zero] at v
  rw [jac_mv, eq_sub_iff_add_eq]
  apply v.unique
  apply ((hasDerivAt_affine y u 0).sub ((quad_line y u).smul_const c)).congr_of_eventuallyEq
  exact (d.continuousAt.eventually_ne (by simpa using h)).mono fun _ h => smul_inv_smul₀ h _

lemma conformal {c y : V} (h : denom c y ≠ 0) :
    denom c y ^ 2 • (η).pull (jac (sk c) y) = η := by
  apply Mat.ext_bil
  intro u v
  rw [Mat.smul_bil, Mat.pull_bil, sq, mul_smul, ← Mat.bil_smul_left, ← Mat.bil_smul_right,
    sk_jac h, sk_jac h]
  simp only [sk, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right,
    slope, smul_eq_mul]
  rw [flip u c, flip u y, flip y c]
  field_simp
  unfold denom
  ring

lemma sk_jac_zero (c : V) : jac (sk c) 0 = Mat.one 4 := by
  apply Mat.ext_mv
  intro u
  simpa [denom_zero, sk_zero] using sk_jac (c := c) (y := 0) (by simp [denom_zero]) u

lemma denom_deriv (c u : V) : fderiv ℝ (denom c) 0 u = -2 * B c u := by
  have h : CAt ⊤ (denom c) 0 := smoothDen (CAt.const c) (y := id) contDiffAt_id
  simpa [slope] using ((h.diff le_top).along_line u).unique (denom_line c 0 u)

/-! ### Data-to-chart map -/

/-- Parameter chosen so `denom ∘ Gate.chart` has first derivative −dt at
the center, cancelling the derivative of the exponential in the final conformal factor. -/
def vec (C : M) :=
  (1 / 2 : ℝ) • (η).inv.mv (C.inv.tp.mv dtCov)

lemma vec_spec {C : M} (h : C.det ≠ 0) (v : V) :
    -2 * B (vec C) (C.mv v) = -(v 0) := by
  rw [vec, Mat.bil_smul_left, (temporal_mink 3).isMetric.bil_inv_mv_left, dotProduct_comm,
    Mat.dot_tp_mv, Mat.inv_mv_mv h, dtCov_dot, smul_eq_mul]
  ring

abbrev Params (n : ℕ) := Gate.Data n × M × V

/-- Inputs: metric tape, desired coframe, spacetime displacement. -/
def design {n : ℕ} (p : Params n) : V × ℝ :=
  let C := p.1.value.coframe
  let y := Gate.chartTape n p.1 p.2.2
  ((p.2.1.mm C.inv).mv (sk (vec C) y),
   Real.exp (p.2.2 0) * denom (vec C) y)

variable {n : ℕ}

lemma smooth_design {p : Params n} (h : Temporal p.1.value)
    (hy : Gate.chartTape n p.1 p.2.2 = 0) : CAt ⊤ design p := by
  have t : CAt ⊤ Prod.fst p := contDiffAt_fst
  have a : CAt ⊤ (fun z => z.2.1) p := contDiffAt_snd.fst
  have v : CAt ⊤ (fun z => z.2.2) p := contDiffAt_snd.snd
  have C : CAt ⊤ (fun z => z.1.value.coframe) p :=
    h.coframe_reg.comp (g := Mat.coframe) (f := fun z : Params n => z.1.value) p
      ((Tape.cAt_value _).comp p t)
  have time : CAt ⊤ (fun z => z.2.2 0) p := contDiffAt_pi.mp v 0
  have i := C.matInv (Coframe.canonical h).det_ne
  have c : CAt ⊤ (fun z => vec z.1.value.coframe) p :=
    (CAt.const (1 / 2 : ℝ)).smul ((CAt.const (η).inv).mv (i.tp.mv (CAt.const _)))
  have y : CAt ⊤ (fun z => Gate.chartTape n z.1 z.2.2) p :=
    (Gate.cAt_chartTape h _).comp (f := fun z : Params n => (z.1, z.2.2)) p (t.prodMk v)
  have d := smoothDen c y
  have sk' := smoothSK c y (by simp [hy, denom_zero])
  exact ((a.mm i).mv sk').prodMk (time.exp.mul d)

section

variable (n) (g : V → M) (x : V) (A : M)

def input (z : V) : Params n := (tape n g x, A, z - x)

def chart : Sill := ⟨x, fun z => (design (input n g x A z)).1,
  fun z => (design (input n g x A z)).2⟩

local notation "C" => Mat.coframe (g x)
local notation "c" => vec (Mat.coframe (g x))
local notation "L" => Mat.mm A (Mat.inv C)
local notation "Y" => Gate.chart n g x
local notation "S" => chart n g x A

lemma coords_eq : (S).coords = (L).mv ∘ sk c ∘ Y := by
  funext
  simp only [chart, design, input, value_tape]
  rfl

lemma omega_eq (z : V) : (S).omega z = Real.exp ((z - x) 0) * denom c (Y z) := by
  simp only [chart, design, input, value_tape]
  rfl

lemma coords_cAt : CAt ⊤ (S).coords x := by
  rw [coords_eq]
  exact (CAt.const L).mv (smoothSK (.const c) (Gate.cAt_chart n g x x)
    (by rw [Gate.chart_self, denom_zero]; norm_num))

lemma coords_jac {z : V} (hd : denom c (Y z) ≠ 0) :
    jac (S).coords z = (L).mm ((jac (sk c) (Y z)).mm (jac Y z)) := by
  have hy := (Gate.cAt_chart n g x z).diff le_top
  have hq := (smoothFix hd).diff le_top
  rw [coords_eq, jac_comp _ (hq.comp z hy), jac_mat, jac_comp hq hy]
  exact (L).clm.differentiableAt

lemma coframe (h : Temporal (g x)) : (S).coframe = A := by
  change jac (S).coords x = A
  rw [coords_jac, Gate.jac_chart, Gate.chart_self, sk_jac_zero, Mat.one_mm, Mat.mm_assoc,
    Mat.inv_mm_self (Coframe.canonical h).det_ne, Mat.mm_one]
  rw [Gate.chart_self, denom_zero]; norm_num

lemma denom_reg : CAt ⊤ (denom c ∘ Y) x :=
  smoothDen (CAt.const c) (Gate.cAt_chart n g x x)

/-- The coframe-matching postcomposition is Lorentz; we didn't disturb the conformal factor. -/
lemma pull_germ (h : Coframe (g x) A) :
    pullMetric Y (fun _ => η) =ᶠ[𝓝 x]
      fun z => denom c (Y z) ^ 2 • pullMetric (S).coords (fun _ => η) z := by
  have hc := Coframe.canonical h.temporal
  have hL : (η).pull L = η := by
    rw [Mat.pull_mm, h.pull]
    exact (congrArg (fun u => u.pull (C).inv) hc.pull.symm).trans
      (Mat.pull_inv_cancel _ hc.det_ne)
  have hn : denom c (Y x) ≠ 0 := by rw [Gate.chart_self, denom_zero]; norm_num
  filter_upwards [(denom_reg n g x).continuousAt.eventually_ne hn] with z hd
  change (η).pull (jac Y z) = _ • (η).pull (jac (S).coords z)
  rw [coords_jac _ _ _ _ hd, Mat.pull_mm, hL, Mat.pull_mm, ← Mat.smul_pull, conformal hd]

lemma model_germ (h : Coframe (g x) A) :
    (fun z => (S).omega z ^ 2 • pullMetric (S).coords (fun _ => η) z) =ᶠ[𝓝 x]
      fun z => Real.exp (2 * (z 0 - x 0)) • pullMetric Y (fun _ => η) z := by
  filter_upwards [pull_germ n g x A h] with z hz
  rw [hz, omega_eq, Pi.sub_apply, two_mul, Real.exp_add, ← sq, mul_pow, mul_smul]

lemma denom_pd (h : Temporal (g x)) (i : Fin 4) :
    pd i (fun z => denom c (Y z)) x = -(axis V i 0) := by
  have dy := (Gate.cAt_chart n g x x).diff le_top
  have d : CAt ⊤ (denom c) (Y x) := smoothDen (.const c) (y := id) contDiffAt_id
  rw [pd_chain i (d.diff le_top) dy, Gate.chart_self, denom_deriv]
  unfold pd
  rw [← jac_mv, Gate.jac_chart, vec_spec (Coframe.canonical h).det_ne]

def factor (z : V) := Real.exp (x 0 - z 0)

lemma factor_diff : DifferentiableAt ℝ (factor x) x := by unfold factor; fun_prop

lemma factor_pd (i : Fin 4) : pd i (factor x) x = -(axis V i 0) := by
  unfold pd
  apply ((factor_diff x).along_line _).unique
  simpa [factor] using
    ((hasDerivAt_affine (x 0) (axis V i 0) 0).const_sub (x 0)).exp

local notation "F" => pullMetric (coords S) (fun _ => η)

lemma pull_self (h : Coframe (g x) A) : F x = g x := by
  change (η).pull (S).coframe = _
  rw [coframe _ _ _ _ h.temporal, h.pull]

/-- For cylinder normality, use the 1-jet isometry for `Gate.chart`. The two
squared factors have the same first jet, so we cancel. -/
lemma pull_pd (hn : 1 ≤ n) (hg : TemporalAt 1 g x) (h : Coframe (g x) A) (i : Fin 4) :
    pd i F x = pd i g x := by
  have tap := (Gate.tape_one_chart hn hg).trans (tape_congr (pull_germ n g x A h))
  have p : Gate.physical g x = (fun z => (factor x z * factor x z) • g z) := by
    funext; rw [Gate.physical, two_mul, Real.exp_add]; rfl
  rw [p] at tap
  simp only [sq] at tap
  have e := tape_eq_iff.mp tap [i] le_rfl
  simp only [pds_cons, pds_nil] at e
  have df : CAt 1 F x := pullMetric_reg ((coords_cAt n g x A).lower le_top) (.const _)
  have dd : DifferentiableAt ℝ (fun z => denom c (Y z)) x := (denom_reg n g x).diff le_top
  have dp := factor_diff x
  have self : factor x x = 1 := by simp [factor]
  rw [pd_smul i (dp.fun_mul dp) (hg.smooth.diff le_rfl), pd_smul i (dd.fun_mul dd) (df.diff le_rfl),
    pd_mul i dp dp, pd_mul i dd dd, factor_pd, denom_pd _ _ _ h.temporal,
    pull_self _ _ _ _ h, self, Gate.chart_self, denom_zero] at e
  simpa using e.symm

lemma normal (hn : 1 ≤ n) (hg : TemporalAt 1 g x) (h : Coframe (g x) A) :
    Normal S g := by
  have dc : CAt 2 (S).coords x := (coords_cAt n g x A).lower le_top
  have cf := coframe n g x A h.temporal
  refine ⟨hg, dc, ?_, ?_, ?_, ?_⟩
  · change (S).coords x = _
    simp [coords_eq, Gate.chart_self, sk_zero]
  · change (S).omega x = _
    simp [omega_eq, Gate.chart_self, denom_zero]
  · rw [cf]; exact h
  intro a i j
  have ne : (jac (S).coords x).det ≠ 0 := by
    change (S).coframe.det ≠ 0; rw [cf]; exact h.det_ne
  have p : christ g x = christ F x := by
    funext
    simp only [christ, pull_self n g x A h, pull_pd n g x A hn hg h]
  have eta := christ_pull (MetricAt.const (temporal_mink 3).isMetric) dc ne
  have zero : christ (fun _ => η) ((S).coords x) = 0 := by
    funext
    simp [christ, pd_const]
  change pd i (jac (S).coords) x a j = ∑ b, jac (S).coords x a b * christ g x b i j
  rw [p, eta, zero, jac_pullChrist _ ne, pd_jac_apply dc]
  simp [pds_cons]

lemma shift_of_tape {g' : V → M} {d : ℝ}
    (h : tape n g' (x + X.cons d 0) = tape n g x) :
    (S).shift d = chart n g' (x + X.cons d 0) A := by
  unfold Sill.shift chart input
  rw [h]
  simp only [sub_sub, add_comm (X.cons d 0)]

end

/-! ### Uniform regularity and stability -/

variable {g g' : ℋ (V → M)} {x x' z : ℋ V} {A A' : ℋ M}

/- Data converging to data from a temporal metric at some `x₀` (need not be
near `x`; only the displacement from `x` enters in `input`). -/

variable {g₀ : V → M} {x₀ : V} {A₀ : M}

lemma smooth_design_at (ht : Temporal (g₀ x₀)) :
    CAt ⊤ design (tape n g₀ x₀, A₀, 0) :=
  smooth_design (by simpa only [value_tape])
    (by simpa [Gate.chart] using Gate.chart_self n g₀ x₀)

lemma input_cv (hc : Cv (tape n g x) (tape n g₀ x₀)) (ha : Cv A A₀)
    (hz : Cv (z - x) 0) :
    Cv (input n g x A z) (tape n g₀ x₀, A₀, 0) :=
  hc.prodMk_nhds (ha.prodMk_nhds hz)

lemma input_drift : ordinary.Drift ⊤ (input n g x A) z 1 1 := by
  unfold input
  exact .prodMk (.const _) (.prodMk (.const _) (.sub .id (.const _)))

variable (ht : Temporal (g₀ x₀)) (hc : Cv (tape n g x) (tape n g₀ x₀)) (ha : Cv A A₀)
include ht hc ha

lemma sym (hz : Cv (z - x) 0) :
    ordinary.Sym ⊤ (fun z => design (input n g x A z)) z 1 1 := by
  let := Axes.ofBasis (Module.finBasis ℝ (Params n))
  exact (CvJet.fixed (smooth_design_at ht) (input_cv hc ha hz)).sym.comp input_drift.fits_one

lemma sub {r : ℋ ℝ} (hr : Cv r 0)
    (hx : ordinary.Dom (x - x') r) (hA : ordinary.Dom (A - A') r)
    (hg : ordinary.Dom (tape n g x - tape n g' x') r)
    (hz : Cv (z - x) 0) :
    ordinary.Sym ⊤ ((chart n g x A).coords - (chart n g' x' A').coords) z 1 r := by
  have w : ordinary.Sym ⊤ (input n g x A - input n g' x' A') z 1 r := by
    change ordinary.Sym ⊤ (fun v => (tape n g x - tape n g' x', A - A',
      v - x - (v - x'))) z 1 r
    simp only [sub_sub_sub_cancel_left]
    exact .prodMk (.const hg) (.prodMk (.const hA) (.const (by simpa using hx.neg)))
  -- On the whole segment between inputs we have convergence to the same smooth point.
  have c := input_cv hc ha hz
  have c' : Cv (input n g' x' A' z) (tape n g₀ x₀, A₀, 0) := by
    simpa using c.sub (w.val.cv_zero hr)
  let := Axes.ofBasis (Module.finBasis ℝ (Params n))
  exact (w.comp_sub_one input_drift input_drift fun _ hy =>
    (CvJet.fixed (smooth_design_at ht) (cv_segment c' c hy)).sym.drift).fst

end Chart

-- end internal

/-! ### API -/

public section

open Ep (gateD)

/-- Turn metric data at `x` plus a coframe into the corresponding gate chart. -/
def make [Epoch] (g : X 4 → Mat 4) (x : X 4) (A : Mat 4) : Sill := /-impl-/
  Chart.chart gateD g x A

variable [Epoch]

theorem make_x (g : X 4 → Mat 4) (x : X 4) (A : Mat 4) : (make g x A).x = x := /-impl-/
  id (by rfl) -- `make` itself isn't exposed; avoid marking as definitional

theorem make_model {g : X 4 → Mat 4} {x : X 4} {A : Mat 4} (h : Coframe (g x) A) :
    (fun z => (make g x A).omega z ^ 2 •
      pullMetric (make g x A).coords (fun _ => mink 3) z) =ᶠ[𝓝 x]
      fun z => Real.exp (2 * (z 0 - x 0)) •
        pullMetric (Gate.chart gateD g x) (fun _ => mink 3) z := /-impl-/
  Chart.model_germ _ _ _ _ h

/-- Regular data for building a chart. Metric tape converges to
a metric tape with temporal value; x itself needn't converge. -/
structure GoodData (g : ℋ (X 4 → Mat 4)) (x : ℋ (X 4)) (A : ℋ (Mat 4)) : Prop where
  temporal : Ev (TemporalAt 1 g x)
  coframe : Ev (Coframe (g x) A)
  limit : ∃ g₀ : X 4 → Mat 4, ∃ x₀ A₀, Coframe (g₀ x₀) A₀ ∧
    Cv (tape gateD g x) (tape gateD g₀ x₀) ∧ Cv A A₀

namespace GoodData
open scoped EvRW

variable {g g' : ℋ (X 4 → Mat 4)} {x x' : ℋ (X 4)} {A A' : ℋ (Mat 4)}
variable (h : GoodData g x A)
include h

theorem make_coframe : Ev ((make g x A).coframe = A) := /-impl-/
  h.temporal.mono fun t => Chart.coframe _ _ _ _ t.temporal

theorem solid : Solid (make g x A) g := /-impl-/ by
  obtain ⟨g₀, x₀, A₀, fr, hc, ha⟩ := h.limit
  have ht := fr.temporal
  have n : 1 ≤ gateD := Nat.mul_pos (by decide) (Epoch.num_pos _)
  refine ⟨?_, ?_, fun hz => (Chart.sym ht hc ha hz).fst, fun hz => (Chart.sym ht hc ha hz).snd⟩
  · exact (h.temporal.and h.coframe).mono fun t => Chart.normal _ _ _ _ n t.1 t.2
  · have cv : Cv (g x) (g₀ x₀) := by
      simpa only [value_tape] using hc.post (Tape.cAt_value (k := ⊤) _).continuousAt
    exact ⟨_, _, fr, cv, ha.congr_ev (h.make_coframe.mono Eq.symm)⟩

/-- Stability with respect to perturbing the data. -/
theorem close {d : ℋ ℝ}
    (hd : Cv d 0) (ht : Ev (x 0 = x' 0))
    (hx : ordinary.Dom (x - x') d) (hA : ordinary.Dom (A - A') d)
    (hg : ordinary.Dom (tape gateD g x - tape gateD g' x') d) :
    Close (make g x A) (make g' x' A') d := /-impl-/ by
  obtain ⟨_, _, _, t, c, a⟩ := h.limit
  exact ⟨hd, ht, hx, fun hz => Chart.sub t.temporal c a hd hx hA hg hz⟩

attribute [local ev_congr] cv_congr_ev -- internal

/-- Reuse a chart at a time translate with the same tape. -/
theorem shifted (d : ℋ ℝ) :
    let s : ℋ Sill := (make g x A).shift d
    Ev (TemporalAt 1 g' s.x) →
    Ev (tape gateD g' s.x = tape gateD g (make g x A).x) →
    Solid s g' ∧ Ev (make g' s.x s.coframe = s) := /-impl-/ by
  intro s ht he
  change Ev (tape gateD g' s.x = tape gateD g x) at he
  have h' : GoodData g' s.x A := by
    obtain ⟨_, _, _, t, c, a⟩ := h.limit
    refine ⟨ht, ?_, ⟨_, _, _, t, c.congr_ev (he.mono Eq.symm), a⟩⟩
    evt [he, h.coframe] with e cf
    have v := congrArg Tape.value e
    rw [value_tape, value_tape] at v
    rwa [v]
  have eq : Ev (s = make g' s.x A) :=
    he.mono fun e => Chart.shift_of_tape (d := d) _ _ _ _ e
  evrw [eq]
  refine ⟨h'.solid, ?_⟩
  evt [h'.make_coframe] with e
  rw [e, make_x]

end GoodData

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill
