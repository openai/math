module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Ultra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.RowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorRem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

/-!
# Taylor-jet estimates

Two units for jets: physical (Taylor entries already contain local radius powers)
and normalised to the hard-wave scale `freq`. We use the second for compositions:
for the blends used at each step all scaled jet increments are small,
and the Taylor maps obey ordinary symbol bounds *at those scaled jets*.

* `pulse`: normalised two-jet (relevant radial factors included).
* `gap g h`: difference of linearization coefficients between jets `g+h` and `g`.
* `gaps_eq`: D10 symbol differences (principal and lower-order)
  recovered by applying `rowTwo` and `tail` to the pulse gap.
* Macro metric symbols (no rapid dependence): symbol estimates,
  reality and periodicity. Also using `rowTwo`, now on a different
  coefficient (for full principal symbol rather than gap).
* Conversions for the nonlinear Einstein increment.

See `Close.Slide` for gap estimates and their use in the fundamental theorem
of calculus. Local macro operator results: `Close.LocalOp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance Est

attribute [local instance] Run.curr

open Tay Gauge
open Filter Topology
open scoped Matrix.Norms.Elementwise EstAuto

/-! ## Physical and scaled jets -/

@[expose] def zip [Trial] : Jt ℝ → Jt ℝ := scale freq⁻¹
@[expose] def pulse [Trial] (v : Met) (x : X 4) := zip (atx v x)

section

variable [Trial] {v : Met}

theorem zip_linear : Linear ℝ zip := scale_linear _

theorem Echo.atx (h : Echo v) : Echo (atx v) := by
  constructor
  · rw [atx_origin, h.1, base_linear.map_zero]
  · intro x
    rw [← atx_dilate' (by positivity), funext h.2]

theorem Echo.pulse (h : Echo v) : Echo (pulse v) :=
  h.atx.post _ zip_linear.map_zero

theorem pulse_add {w : Met} (hv : COn 2 v {0}ᶜ) (hw : COn 2 w {0}ᶜ) :
    pulse (v+w) = pulse v + pulse w := by
  funext x
  simp only [pulse, Pi.add_apply]
  rw [atx_add (hv x) (hw x), zip_linear.map_add]

theorem pulse_smul (hv : COn 2 v {0}ᶜ) (c : ℝ) :
    pulse (c • v) = c • pulse v := by
  funext x
  simp only [pulse, Pi.smul_apply]
  rw [atx_smul (hv x), zip_linear.map_smul]

end

variable [Run]

section
variable {n : ℕ∞} {p q r : ℋ ℝ} {v : ℋ Met}

theorem Jet.zip (hp : Ev (1 ≤ p)) (h : Jet (n+2) p v r) :
    Jet n p (fun x => Tay.scale (p⁻¹) (atx v x)) r := by
  apply Jet.pi
  intro i x hx
  have h₂ := (h x hx).pds (l := n) i.1.word
    (add_le_add le_rfl (len_word _))
  simp only [List.map_const', List.prod_replicate] at h₂
  dsimp only [Tay.scale, atx, Tay.jet, deg]
  est_core [len_sym (k := n) hp hx]
  · exact le_rfl
  · exact le_rfl
  · exact fun _ => .refl
  · dominance only [hp, len_fact hx]

theorem ge_freq : Ev (1 ≤ freq) := by dominance only [N_facts]

theorem Full.atx (h : Full 1 v r) : Full 1 (atx v) r := by
  refine ⟨h.echo.mono Echo.atx, ?_⟩
  simpa only [inv_one, scale_one] using
    Jet.zip (n := ⊤) (.all le_rfl) (by simpa using h.jet)

theorem Full.pulse (h : Full freq v r) : Full freq (pulse v) r :=
  ⟨h.echo.mono Echo.pulse, Jet.zip ge_freq (by simpa using h.jet)⟩

theorem full_pulse (he : Ev (Echo v))
    (h : ∀ n : ℕ, Jet (n+2) freq v (r * (q/freq)^n)) :
    Full q (pulse v) r :=
  ⟨he.mono Echo.pulse, Jet.retune (fun n _ => Jet.zip ge_freq (h n))⟩

end

/-! ## Temporal stability near the macro jet -/

section
open scoped EvRW
variable [Cut] {u x : ℋ (X 4)}

theorem Here.temp (hu : Here u) (hx : Ev (x ≠ 0)) :
    Ev (Temporal (bg u x) ∧ temporalSize (bg u x) ≤ bank) :=
  (hu.temporal_bank.and hx).mono fun h => h.1 _ h.2

theorem Here.sound_bg (hu : Here u) (hx : Ev (x ≠ 0)) : InBank (bg u x) :=
  ⟨(hu.temp hx).mono And.left, id, (hu.temp hx).mono And.right⟩

theorem Here.bg_met (hu : Here u) (hx : Ev (x ≠ 0)) :
    Ev (met (atx (bg u) x) = bg u x) :=
  (hu.sound_bg hx).temporal.mono fun h => atx_met h.lorentz.symm

theorem Here.sound_pulse (hu : Here u) (hx : Ev (x ≠ 0)) {a : ℋ (Jt ℝ)}
    (ha : N.g.Dom a (powN (-1))) :
    InBank (met (pulse (bg u) x + a)) := by
  refine (hu.sound_bg hx).perturb (e := -1) (.all (met_symm _)) priced ?_
  have hd : N.g.Dom (met a) (powN (-1)) :=
    ha.clm (met_linear.mk' _).toContinuousLinearMap
  have he : Ev (met (pulse (bg u) x + a) - bg u x = met a) := by
    evt [hu.bg_met hx] with h
    rw [met_linear.map_add, pulse, zip, met_scale, h, add_sub_cancel_left]
  evrw [he]
  dominance only [N_facts, hd]

theorem Here.pulse_bg (hu : Here u) {q : ℋ ℝ} (hq : N.g.Dom freq q) :
    Full q (pulse (bg u)) 1 :=
  (hu.background.scale (by dominance only [N_facts])).pulse.scale hq

theorem Here.bg_metric (hu : Here u) :
    Ev (∀ x, x ≠ 0 → MetricAt 2 (bg u) x) :=
  hu.seat.mono fun hs _ => hs.metricAt (by decide)

private theorem Here.bg_det (hu : Here u) (hx : Ev (x ≠ 0)) :
    N.g.Dom (fun [Cur] => (1:ℝ)) (met (atx (bg u) x)).det := by
  evrw [hu.bg_met hx]
  exact (hu.sound_bg hx).det

theorem Here.bg_G (hu : Here u) : Full 1 (Red.G (wheel u)) 1 := by
  have bw := hu.background.atx
  have he : Full 1 (fun x => E (atx (bg u) x)) 1 := by
    have he0 : E 0 = 0 := by simpa only [base_linear.map_zero] using E_base 0
    refine ⟨bw.echo.mono fun h => h.post E he0, fun x hx => ?_⟩
    have s := bw.jet x hx
    exact (E_est s.val (hu.bg_det hx)).comp s.drift.fits_one
  apply (he.sub hu.stress_full).congr
  evt [hu.bg_metric, hu.seat] with h seat
  have e := funext fun x => Red.E_atx (h x)
  rw [← e, seat.ein, add_sub_cancel_right]

end

/-! ## Taylor rows and gap symbols -/

open Solve
open Torus (br)

namespace Pulse

/-- One output matrix per input jet entry. `row` extracts a derivative
row, returning the matrix of the operation on matrices, in complex scalars. -/
abbrev Rows := Slot → Mat 4

@[expose] def jump (g h : Jt ℝ) : Mat 4 :=
  E (g+h) - E g - dE g h

@[expose] def gap (g h : Jt ℝ) : Rows :=
  d (g+h) - d g

/-- Lower-order symbol, converting normalised units back to physical. -/
@[expose] def tail [Trial] (a : Rows) (ξ : X 4) : Staff :=
  Complex.I • freq • rowOne a ξ + freq^2 • row a .val

section
omit [Run]

theorem row_sub (a b : Rows) (w : Dr) :
    row (a-b) w = row a w - row b w := map_sub (rowCLM w) a b

theorem row_smul (s : ℝ) (a : Rows) (w : Dr) :
    row (s • a) w = s • row a w := map_smul (rowCLM w) s a

theorem top_sub (a b : Rows) (ξ) :
    rowTwo (a-b) ξ = rowTwo a ξ - rowTwo b ξ := by
  simp only [rowTwo, row_sub, smul_sub, Finset.sum_sub_distrib]
  abel

theorem one_sub (a b : Rows) (ξ) :
    rowOne (a-b) ξ = rowOne a ξ - rowOne b ξ := by
  simp only [rowOne, row_sub, smul_sub, Finset.sum_sub_distrib]

theorem run_row (s) (i) (a : Bool → Rows) (w : Dr) :
    run s i (fun k => row (a k) w) = row (run s i a) w :=
  run_map s i a (rowCLM w).toLinearMap

theorem run_top (s i) (a : Bool → Rows) (ξ) :
    run s i (fun k => rowTwo (a k) ξ) = rowTwo (run s i a) ξ := by
  simp only [rowTwo, run_neg, run_sum, run_smul, run_row]

theorem run_tail [Trial] (s i) (a : Bool → Rows) (ξ) :
    run s i (fun k => tail (a k) ξ) = tail (run s i a) ξ := by
  simp only [tail, rowOne, run_add, run_smul, run_sum, run_row]

theorem row_commutes (a : Jt ℝ) (w : Dr) : Commutes (row (d a) w) := by
  let e := fun j : IX => axis (Jt ℝ) (w, j)
  have he (j : IX) : dE a (e j) = d a (w, j) := by simp [dE, e, cx_real]
  have hswap (j : IX) : symj (e j.swap) = symj (e j) := by
    funext ⟨w', i, l⟩
    rcases j with ⟨j, k⟩
    simp [symj, e, mat, sym, add_comm, and_comm]
  intro i j
  have hsym : sym (d a (w, j)) = d a (w, j) := by rw [← he, sym_dE]
  have h : d a (w, j.swap) = d a (w, j) := by
    rw [← he, ← he, ← dE_symj, hswap, dE_symj]
  dsimp only [row, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
  rw [h, ← hsym]
  simp only [sym, add_comm]

open Para

theorem lower_coeff (g h : Met) (x : X 4) (ξ : X 4) :
    lowerGap g h (x, ξ) =
      Complex.I • (rowOne (d (atx (g+h) x)) ξ - rowOne (d (atx g x)) ξ) +
      (row (d (atx (g+h) x)) .val - row (d (atx g x)) .val) := by
  unfold lowerGap
  let a := atx g x
  let b := atx (g+h) x
  have e : l a b - l a a = d b - d a := by
    funext j
    simp only [l, Pi.sub_apply, add_sub_add_right_eq_sub]
  rw [← one_sub, ← row_sub, ← e, one_sub, row_sub, smul_sub]
  exact add_sub_add_comm ..

theorem lower_commutes (g h : Met) (x : X 4) (ξ : X 4) :
    Commutes (lowerGap g h (x, ξ)) := by
  have hsw (a : Jt ℝ) w i j : row (d a) w i.swap j = row (d a) w i j.swap :=
    row_commutes a w i j
  intro i j
  simp only [lower_coeff, rowOne, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, hsw]

variable [Trial]

theorem row_zip {a : Jt ℝ} (ha : (met a).det ≠ 0) (w : Dr) :
    freq^(2-w.word.length) • row (d (zip a)) w = row (d a) w := by
  have hf : freq ≠ 0 := Real.exp_ne_zero _
  rw [← row_smul]
  ext i j
  simp only [row, Matrix.of_apply, zip, Pi.smul_apply]
  rw [d_scale ha, Pi.smul_apply, Pi.smul_apply, smul_smul]
  simp [deg, hf]

theorem one_zip {a : Jt ℝ} (ha : (met a).det ≠ 0) (ξ) :
    freq • rowOne (d (zip a)) ξ = rowOne (d a) ξ := by
  unfold rowOne
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]
  have h : freq • row (d (zip a)) (.one i) = row (d a) (.one i) := by
    simpa [Dr.word] using row_zip ha (.one i)
  rw [h]

/-- Both upper symbols are polynomials on the rows controlled by the FTC analysis. -/
theorem gaps_eq {g h : Met} {x : X 4}
    (hg : CAt 2 g x) (hh : CAt 2 h x)
    (ta : Temporal (g x)) (tb : Temporal ((g+h) x)) (ξ : X 4) :
    let rows := gap (pulse g x) (pulse h x)
    principalGap g h (x, ξ) = rowTwo rows ξ ∧
    lowerGap g h (x, ξ) = tail rows ξ := by
  have ma := atx_met ta.lorentz.symm
  have mb := atx_met tb.lorentz.symm
  have ha := atx_nondeg ta.lorentz.isMetric
  have hb := atx_nondeg tb.lorentz.isMetric
  dsimp only [pulse, gap]
  rw [← zip_linear.map_add, ← atx_add (fun _ => hg) (fun _ => hh)]
  constructor
  · have htop (a : Jt ℝ) (h : (met a).det ≠ 0) :
        Solve.principal (met a) ξ = rowTwo (l 0 (zip a)) ξ := by
      have hz : met (zip a) = met a := met_scale ..
      rw [← hz]
      exact principal_row _ _ (by rwa [hz]) _
    dsimp only [principalGap]
    rw [← mb, ← ma, htop _ hb, htop _ ha, ← top_sub]
    congr 1
    funext j
    simp only [Pi.sub_apply, l, add_sub_add_right_eq_sub]
  · have hl (a : Jt ℝ) (h : (met a).det ≠ 0) :
        freq^2 • row (d (zip a)) .val = row (d a) .val := row_zip h .val
    rw [lower_coeff, tail, one_sub, smul_sub freq, one_zip ha, one_zip hb,
      row_sub, smul_sub (freq^2), hl _ ha, hl _ hb]

end

section
variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y ι]
  {y : ℋ Y} {c : ℋ (ι → ℝ)} {p : ℋ ℝ}
  {a : ℋ (Y → Rows)} {k : ℋ (Y → X 4)}

theorem sym_row {r : ℋ ℝ} (ha : N.g.Sym ⊤ a y c r) (w : Dr) :
    N.g.Sym ⊤ (fun z => row (a z) w) y c r :=
  ha.clm (rowCLM w)

theorem sym_top {r : ℋ ℝ} (ha : N.g.Sym ⊤ a y c r) (hk : N.g.Sym ⊤ k y c p) :
    N.g.Sym ⊤ (fun z => rowTwo (a z) (k z)) y c (r * p^2) := by
  unfold rowTwo
  est [sym_row ha]

theorem sym_one {r : ℋ ℝ} (ha : N.g.Sym ⊤ a y c r) (hk : N.g.Sym ⊤ k y c p) :
    N.g.Sym ⊤ (fun z => rowOne (a z) (k z)) y c (r*p) := by
  unfold rowOne
  est [sym_row ha]

theorem sym_tail (ha : N.g.Sym ⊤ a y c (powN (-1))) (hk : N.g.Sym ⊤ k y c p)
    (hp : N.g.Dom freq p) :
    N.g.Sym ⊤ (fun z => tail (a z) (k z)) y c p := by
  unfold tail
  est [sym_one ha hk, sym_row ha, N_facts, (show N.g.Dom freq freq from .refl)]

end

end Pulse

/-! ## Coefficients and macro symbols -/

section
omit [Run]
variable [Trial] {g v : Met}

theorem Echo.principal (hg : Echo g) :
    Reality per (fun w => Solve.principal (g w.1) w.2) :=
  piField_reality hg.2

theorem Echo.leftSub (hg : Echo g) (hv : Echo v) : Reality per (leftSub g v) :=
  leftSub_reality hg.atx.2 hv.atx.2

theorem Echo.leftZero (hg : Echo g) (hv : Echo v) : Reality per (leftZero g v) :=
  leftZero_reality hg.atx.2 hv.atx.2

end

namespace Here
variable [Cut] {u : ℋ (X 4)}
local notation "std" => DSS.standard N.g

private theorem rows_S (hu : Here u) {z : ℋ Loc} (hz : Ev (z.1 ≠ 0)) :
    (std).g.Sym ⊤ (fun y => l (atx (bg u) y.1) (atx (bg u) y.1)) z ((std).cap z) 1 := by
  have h : N.g.Sym ⊤ (fun y => atx (bg u) y.1) z ((std).cap z) 1 :=
    (std).lift_x_slow (by simpa only [one_div] using! hu.background.atx.jet _ hz)
  have d := hu.bg_det hz
  exact (l_est h.val d h.val d).comp
    (f := fun y : Loc => (atx (bg u) y.1, atx (bg u) y.1)) (h.prodMk h).drift.fits_one

theorem unc_S (hu : Here u) : (std).S 2 1 (unc u) := by
  intro z hz
  simp only [Real.rpow_two]
  apply (Pulse.sym_top (hu.rows_S hz) ((std).sym_k z)).congr
  evt [hz, hu.temporal_bank] with hx ht
  filter_upwards [continuousAt_fst.eventually_ne hx] with y hy
  have m := (ht _ hy).1.lorentz.isMetric
  rw [← principal_row _ _ (atx_nondeg m), atx_met m.symm]

theorem sub_S (hu : Here u) : (std).S 1 1 (leftSub (bg u) (bg u)) := by
  intro z hz
  simp only [Real.rpow_one]
  exact (Gauge.Sym.fixed Complex.I |>.smul
    (Pulse.sym_one (hu.rows_S hz) ((std).sym_k z))).mono (by dominance only)

theorem zero_S (hu : Here u) : (std).S 0 1 (leftZero (bg u) (bg u)) := by
  intro z hz
  simpa only [Real.rpow_zero, mul_one] using! Pulse.sym_row (hu.rows_S hz) .val

end Here

/-! ## Back to physical units -/

namespace Pulse

abbrev Field := X 4 → Jt ℝ

section
variable [Cut] [Trial]

@[expose] def gapF (u : X 4) (h : Field) (x : X 4) : Rows :=
  gap (pulse (bg u) x) (h x)

@[expose] def remF (u : X 4) (h : Field) (x : X 4) : Mat 4 :=
  remainder (pulse (bg u) x) (h x)

end

omit [Run]

theorem atx_det {g : Met} {x : X 4} (h : MetricAt 2 g x) : (met (atx g x)).det ≠ 0 :=
  atx_nondeg ⟨h.symm.self_of_nhds, h.det⟩

variable [Cut] [Trial]

/-- Einstein nonlinear increment about macro; output in physical
units, input still a normalised jet field. -/
@[expose] def nonlinear (u : X 4) (a : Field) : Met :=
  fun x => freq^2 • jump (pulse (bg u) x) (a x)

variable {u : X 4} {v : Met} (hg : ∀ x, x ≠ 0 → MetricAt 2 (bg u) x)
    (hv : v 0 = 0)

include hg hv

private theorem zip_dE (x : X 4) :
    dE (pulse (bg u) x) (pulse v x) =
      (freq⁻¹)^2 • dE (atx (bg u) x) (atx v x) := by
  by_cases hx : x = 0
  · rw [pulse, pulse, hx, atx_origin v, hv, base_linear.map_zero, zip_linear.map_zero,
      (dE_linear _).map_zero, (dE_linear _).map_zero, smul_zero]
  exact dE_scale (atx_det (hg x hx)) _ _

theorem nonlinear_red
    (hc : COn 2 v {0}ᶜ) (hs : v.Symm)
    (ht : ∀ x, x ≠ 0 → MetricAt 2 (bg u + v) x) :
    nonlinear u (pulse v) =
      Red.E (bg u + v) - Red.E (bg u) - Red.dE (bg u) v := by
  have hf : freq ≠ 0 := Real.exp_ne_zero _
  funext x
  simp only [Pi.sub_apply, nonlinear, jump]
  rw [zip_dE hg hv, Red.E_atx (ht x), Red.E_atx (hg x),
    Red.dE_atx (hg x) (hc x) (fun _ => Eventually.of_forall hs),
    pulse, pulse, ← zip_linear.map_add, zip, E_scale, E_scale,
    ← smul_sub, ← smul_sub, smul_smul,
    atx_add (fun hx => (hg x hx).reg) (hc x)]
  simp [hf]

theorem nonlinear_cubic :
    nonlinear u (pulse v) =
      (Tay.Q (bg u) v v + Tay.T (bg u) v v v) + freq^2 • remF u (pulse v) := by
  funext x
  have s : quad (pulse (bg u) x) (pulse v x) (pulse v x) +
      cub (pulse (bg u) x) (pulse v x) (pulse v x) (pulse v x) =
      (freq⁻¹)^2 • (Tay.Q (bg u) v v x + Tay.T (bg u) v v v x) := by
    by_cases hx : x = 0
    · rw [pulse, pulse, Q, T, hx, atx_origin v, hv, base_linear.map_zero, zip_linear.map_zero]
      simp [quad, cub]
    have hd := atx_det (hg x hx)
    rw [pulse, pulse, Q, T, zip, quad_scale hd, cub_scale hd, smul_add]
  have hf : freq ≠ 0 := Real.exp_ne_zero _
  simp only [nonlinear, jump, Pi.add_apply, Pi.smul_apply, remF, remainder]
  rw [sub_sub _ (quad _ _ _), s, smul_sub _ _ (_ • _), smul_smul]
  simp [hf]

end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
