module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.MilieuFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

/-!
# Shaping the tail fronts

Geometry and ordinary-price estimates in the construction of
optical charts for EOpt.2. On the patch where `MilieuFlow` constructs
the rays we show

* shape estimates (low orders, at most one label derivative,
  no ledger losses);
* quantitative injectivity;
* exact contact geometry.

The estimates first work in full comoving units. Indeed we need a
secant estimate (`secant`) even for displacements far outside a single
comoving *box*; also, this gives strong control of low derivatives
including screen columns. For estimating the normalized basis, we
then look at the scaled map; here even the tilt term contributes a
gain, and we get smallness of the residual (`residual_low`).

The next module `MilieuBase` provides
high-order estimates and the basis normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section
open scoped Dominance Est VDom

open Function Set Filter Topology Gauge
open Opt.Frame (oneU)
open Ep (K rates)
open scoped Accelerate

/-! ## Optical derivatives -/

private theorem pd_scale (i j : Fin 4) (x : X 4) (a : ℝ) :
    pd j (fun y => a * y i) x = if i = j then a else 0 :=
  pd_comp_proj j (f := fun t => a * t) (by simpa using (hasDerivAt_id' _).const_mul a)

theorem scale_coord {g : Gauge} {x : ℋ (X 4)} {a s : ℋ ℝ} {k : ℕ∞}
    {c : ℋ (Fin 4 → ℝ)} {m : Mask (Fin 4)}
    (i : Fin 4) (h : g.Dom a (s * c i)) :
    g.Drift k (fun y => a * y i) x c s m := by
  refine Drift.of_linear (a • Axes.coord i) fun j => ?_
  simp only [smul_apply, smul_eq_mul, Axes.coord_axis]
  split
  · subst j; simpa
  · simp only [mul_zero]; exact .zero

theorem single (i : Fin 4) : [i] ∈ oneU :=
  Frame.oneU.afterTang i [] (by simp)

theorem four {P : Fin 4 → Prop} (zero : P 0) (one : P 1)
    (angle : ∀ i : Fin 2, P i.succ.succ) (i) : P i :=
  Fin.cases zero (Fin.cases one angle) i

open Clamp

variable [Epoch]

section
variable [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ)

abbrev draw := writer.draw j v S m

/-- Cost of optical derivatives relative to full comoving variables. -/
def diag := X.cons j.N (X.cons 1 (j.χ v.a S))

theorem rise :
    errZ j v S m = fun x => offset j v S m x + (gap j v.a m (initial j v S m x)).1 0 := by
  ext x
  simp only [gap, initial, Prod.fst_sub, Pi.sub_apply, seed, X.cons_zero]
  change q j v S m x 1 - _ = _ + (q j v S m x 1 - _)
  abel

theorem slide :
    errY j v S m = fun x => driftY v m (v.ν * x 0) + X.tail (gap j v.a m (initial j v S m x)).1 := by
  funext x
  simp only [errY, q, Ray.event, X.tail_cons, gap, initial, Prod.fst_sub, seed, X.tail_sub]
  change X.tail (line j v S m x).1 - _ = _ + (X.tail (line j v S m x).1 - _)
  abel

end

variable {j : Task} {o : Office .interior j} {v : ℋ Site} {V : ℋ (Set (X 4))}
  {S : ℋ Shape} {I : ℋ (Set ℝ)} {m e w : ℋ ℝ}
  {x : ℋ (X 4)}

/-! ## The low estimates -/

namespace Lane

variable (h : Lane o v V S I m e w)
include h

private theorem root_reg (u : ℋ ℝ) : Ev (CAt ⊤ (root v m) u) := by
  evt [h.smooth, h.toI h.launch] with hs hm
  exact (hs _ _ (clamp_range _) hm).comp u ((clamp_cat u).prodMk contDiffAt_const)

/-- Insert functions of the label. Only one derivative needs a bound. -/
private theorem thrust {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (ℝ → F)} {s : ℋ ℝ}
    (hc : Ev (CAt ⊤ f (v.ν * x 0))) (h1 : ordinary.Drift 1 f (v.ν * x 0) 1 s) :
    ordinary.Drift 64 (fun y => f (v.ν * y 0)) x (diag j v S) s oneU := by
  refine Drift.comp_mask (b := some) (g := f) (f := fun y : X 4 => v.ν * y 0)
    ⟨(UCAt.of_ev hc).lower le_top, fun l hn _ hm => h1.bound l hn ?_⟩
    (scale_coord 0 ?_).fits_one ?_
  · simp only [Mask.mem_via, List.filterMap_some, Mask.mem_limit] at hm
    exact_mod_cast hm
  · simpa [diag] using h.ratio.1
  · intro i k _ hne
    have hi : 0 ≠ i := by rintro rfl; contradiction
    evt []
    refine .of_forall fun y => ?_
    rw [pd_scale, ite_eq_right hi, map_zero]

private theorem root_low (x : ℋ (X 4)) :
    ordinary.Sym 64 (fun y => root v m (v.ν * y 0)) x (diag j v S) 1 oneU := by
  refine (h.thrust (h.root_reg _) ?_).sym (h.root_bound _)
  exact (h.axis_low (.all (clamp_range (v.ν * x 0))) h.launch).drift.comp
    (clamp_drift _).fits_one

theorem slope_low (x : ℋ (X 4)) :
    ordinary.Sym 64 (fun y => slope v m (v.ν * y 0)) x (diag j v S) 1 oneU := by
  have hp := (h.root_low x).snd
  have hd := h.root_dive (v.ν * x 0)
  simpa only [inv_one, mul_one] using!
    ((hp.apply 0).inv (by dominance only [hd.lower]) (hd.sign.mono fun h => h.ne)).smul
      (hp.clm (X.tailL 2))

private theorem driftY_low (x : ℋ (X 4)) :
    ordinary.Drift 64 (fun y => driftY v m (v.ν * y 0)) x (diag j v S)
      (j.d v.a m ^ (0.67 : ℝ)) oneU := by
  refine h.thrust ?_ ((h.angular _ _ (.all (clamp_range _)) (h.toI h.launch)).1.drift.comp
    (clamp_drift _).fits_one)
  evt [h.root_reg (v.ν * x 0)] with hs
  exact (X.contDiff_tail.contDiffAt.comp _ hs.fst).sub contDiffAt_const

private theorem intercept_low (x : ℋ (X 4)) :
    ∃ ε : ℋ ℝ, Tiny ε ∧
      ordinary.Drift 64 (fun y => intercept j v m (v.ν * y 0)) x (diag j v S) ε oneU := by
  obtain ⟨ε, he, hl⟩ := h.intercept _ _ (.all (clamp_range (v.ν * x 0))) (h.toI h.launch)
  refine ⟨ε, by dominance only [he],
    h.thrust ?_ (hl.comp (f := clamp) (clamp_drift _).fits_one)⟩
  evt [h.root_reg (v.ν * x 0)] with hs
  exact (contDiffAt_pi.mp hs.fst 0).sub (contDiffAt_const.mul (clamp_cat _))

omit h in
theorem side_drift {P : Gauge} {k : ℕ∞} {c : ℋ (Fin 4 → ℝ)} {a : ℋ ℝ}
    {mask : Mask (Fin 4)} (i : Fin 2) (hi : P.Dom (j.χ v.a S i) (a * c i.succ.succ)) :
    P.Drift k (fun y => side j v S y i) x c a mask := by
  simp only [side, Pi.mul_apply, Pi.sub_apply, mul_sub]
  exact (scale_coord _ hi).sub (.const _)

omit h in
theorem side_low (x : ℋ (X 4)) :
    ordinary.Drift 64 (side j v S) x (diag j v S) 1 oneU :=
  .pi fun i => side_drift i (by simp only [diag, X.cons_succ, one_mul]; exact .refl)

/-- The tilt responds well to increasing the angular costs,
since the value of the angular offset is small. -/
private theorem tilt {c : ℋ (Fin 4 → ℝ)} {a : ℋ ℝ}
    (hc : ∀ i, ordinary.Dom (diag j v S i) (c i))
    (ha : ∀ i : Fin 2, ordinary.Dom (j.χ v.a S i) (a * c i.succ.succ))
    (hy : ordinary.Dom (side j v S x) a) :
    ordinary.Drift 64 (fun y => slope v m (v.ν * y 0) ⬝ᵥ side j v S y) x c a oneU := by
  refine (Sym.sum _ fun i _ => ?_).drift
  simpa only [one_mul] using!
    (((h.slope_low x).apply i).cost hc).mul
      ((side_drift i (ha i)).sym (hy.clm (.proj i)))

omit h in
private theorem clock_low (x : ℋ (X 4)) :
    ordinary.Drift 64 (fun y => S.lag + y 1) x (diag j v S) 1 oneU :=
  .add (.const _) (.coord_self 1 (by simp only [one_mul]; exact .refl))

omit h in
/-- Positions with prescribed errors. -/
private theorem pos_low {f : ℋ (X 4 → ℝ)} {g : ℋ (X 4 → X 2)}
    (hf : ordinary.Drift 64 f x (diag j v S) 1 oneU)
    (hg : ordinary.Drift 64 g x (diag j v S) 1 oneU) :
    ordinary.Drift 64
      (fun y => X.cons (j.N * y 0 + f y) (v.y + side j v S y + g y))
      x (diag j v S) 1 oneU :=
  .xcons ((scale_coord 0 (by simp only [one_mul]; exact .refl)).add hf)
    (((Drift.const v.y).add (side_low x)).add hg)

section
variable (hx : Ev (x ∈ patch j v S m e w))
include hx

private theorem offset_unit :
    ordinary.Drift 64 (offset j v S m) x (diag j v S) 1 oneU := by
  obtain ⟨ε, hε, hi⟩ := h.intercept_low x
  exact (hi.mono (by dominance only [hε])).sub (h.tilt (fun _ => .refl)
    (fun _ => by simp only [diag, X.cons_succ, one_mul]; exact .refl)
    (by dominance only [h.small_side hx]))

variable [Climate]

private theorem seed_fit : ordinary.Fits 64 (initial j v S m) x (diag j v S) 1 oneU :=
  (((pos_low (h.offset_unit hx) ((h.driftY_low x).mono
    (by dominance only [(h.dusk h.launch).small]))).prodMk
    (h.root_low x).snd.drift).prodMk (clock_low x)).fits_one

theorem low_z :
    ordinary.Sym 64 (errZ j v S m) x (diag j v S) 1 oneU := by
  simp only [rise]
  have hc := h.course hx
  exact ((h.offset_unit hx).sym (h.offset_val hx)).add
    ((hc.long.1.comp (f := initial j v S m) (x := x) (h.seed_fit hx)).mono hc.gain_bound)

theorem low_y :
    ordinary.Sym 64 (errY j v S m) x (diag j v S)
      (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ)) oneU := by
  have hc := h.course hx
  simp only [slide]
  exact (((h.driftY_low x).sym (h.driftY_val _)).mono hc.gain_order).add
    (hc.transverse.1.comp (f := initial j v S m) (x := x) (h.seed_fit hx))

private theorem y_tiny : Tiny (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ)) := by
  dominance only [(h.course hx).dusk.small]

theorem drift_q :
    ordinary.Drift 64 (q j v S m) x (diag j v S) 1 oneU := by
  refine (Drift.xcons (clock_low x) (pos_low (h.low_z hx).drift
    ((h.low_y hx).drift.mono (by dominance only [h.y_tiny hx])))).congr ?_
  evt []
  refine .of_forall fun y => ?_
  simp only [errZ, errY, add_sub_cancel]
  change _ = X.cons (q j v S m y 0)
    (X.cons (X.tail (q j v S m y) 0) _)
  rw [X.cons_tail, X.cons_tail]

end
end Lane

variable [Climate]

/-! ## Box scales

`diag` accounts for costs of passing to full comoving units.
It is (N,1,χ). But the basis uses comoving *box* coordinates
(unit widths `Task.V`) from optical box coordinates (unit widths
`Task.scales`). Their exact relation is:
`diag * scales ≍ (V permuted)` (`chi_scale` on angular components).

Thus a unit cost from full comoving variables, passed to the box,
allows a price `uc` (= inverse scales) with an extra N in the label:
indeed `V` has tiny angle widths. Even for the seed's tilt, where
we don't get a tiny contribution in full units, we can now exploit
these tiny widths.
-/

theorem chi_pos (j : Task) (a : ℋ ℝ) (S : ℋ Shape) (i) :
    Ev (0 < j.χ a S i) := by
  unfold Task.χ
  split
  · exact ti_pos ..
  · exact .all zero_lt_one

theorem T_pos (j : Task) (a : ℋ ℝ) (S : ℋ Shape) (t : ℋ ℝ) (i) :
    Ev (0 < j.T a S t i) := by
  unfold Task.T
  split
  · exact .all zero_lt_one
  · exact ti_pos ..

omit [Climate] in
theorem in_time (hx : Ev (x ∈ patch j v S m e w)) :
    Ev (S.lag + x 1 ∈ Icc m e) :=
  hx.mono fun hx => hx.1

namespace Lane
variable (h : Lane o v V S I m e w)
include h

variable {t : ℋ ℝ}

/-- The portion needed for the venue. -/
theorem map_hem :
    Ev (MapsTo (writer.draw j v S m).q (hem .interior j v S) V) := by
  refine Ev.forall_imp.mpr fun x hz => ?_
  have hx := h.enter hz
  change Ev (q j v S m x ∈ V)
  rcases h.route with hn|⟨c, hw⟩
  · exact (h.thin hn hx).2
  have ht := hx.mono fun hx => hx.1
  have h1 := slab hw _ _ (nominal_bound hw hx (width_ge j)) (h.low_z hx).val
  have hy := h.small_y hw ht (h.low_y hx).val
  unfold errY at hy
  have ha : Ev (dist (v.y + side j v S x) c ≤ 1.9*w) := by
    evt [hw.reach, hz] with hr hz
    exact (hr x hz).2
  have h2 : Ev (dist (X.tail (X.tail (q j v S m x))) c ≤ 2*w) := by vdom [ha, hy]
  evt [hw.room, ht, h1, h2] with hr ht h1 h2
  exact hr _ ht h1 h2

omit [Climate] in
theorem d_lag (ht : Ev (t ∈ Icc m e)) (hj : j.quick) :
    ordinary.Dom (j.d v.a t) (j.d v.a S.lag) ∧ ordinary.Dom (j.d v.a S.lag) (j.d v.a t) :=
  ⟨d_comparable _ _ (h.quick _ ht hj), d_comparable _ _ (by vdom [h.quick _ ht hj])⟩

theorem chi_short (ht : Ev (t ∈ Icc m e)) (hj : j.quick) (i) :
    ordinary.Dom (j.χ v.a S i) (j.ti v.a t i) ∧
    ordinary.Dom (j.ti v.a t i) (j.χ v.a S i) := by
  simp only [Task.χ, ite_eq_left hj]
  exact ⟨ti_order i (h.d_lag ht hj).2, ti_order i (h.d_lag ht hj).1⟩

theorem ti_bound (ht : Ev (t ∈ Icc m e)) (i) :
    ordinary.Dom (j.ti v.a t i) 1 :=
  ((h.dusk ht).ti i).1.trans (by dominance only [(h.dusk ht).small])

theorem chi_bound (i) : ordinary.Dom (j.χ v.a S i) 1 := by
  by_cases hj : j.quick
  · exact (h.chi_short h.launch hj i).1.trans (h.ti_bound h.launch i)
  · simp only [Task.χ, ite_eq_right hj]; exact .refl

theorem ti_chi (ht : Ev (t ∈ Icc m e)) (i) :
    ordinary.Dom (j.ti v.a t i) (j.χ v.a S i) := by
  by_cases hj : j.quick
  · exact (h.chi_short ht hj i).2
  · simp only [Task.χ, ite_eq_right hj]; exact h.ti_bound ht i

theorem chi_scale (hx : Ev (x ∈ patch j v S m e w)) (i) :
    ordinary.Dom (j.χ v.a S i * j.T v.a S (x 1) i) (j.ti v.a (S.lag + x 1) i) ∧
    ordinary.Dom (j.ti v.a (S.lag + x 1) i) (j.χ v.a S i * j.T v.a S (x 1) i) := by
  unfold Task.T
  split
  · rename_i hj
    simpa using h.chi_short (in_time hx) hj i
  · rename_i hj
    simp only [Task.χ, ite_eq_right hj, Pi.one_apply, one_mul]
    exact ⟨.refl, .refl⟩

theorem T_bound (hx : Ev (x ∈ patch j v S m e w)) (i) :
    ordinary.Dom (j.T v.a S (x 1) i) 1 := by
  unfold Task.T
  split
  · exact .refl
  · exact h.ti_bound (in_time hx) i

theorem diag_bd (i) : K.g.Dom (diag j v S i) 1 := by
  cases i using four with
  | zero =>
    change K.g.Dom j.N 1
    dominance only [width_mag j]
  | one => exact .refl
  | angle i => simpa [diag] using ((h.chi_bound i).of_ordinary (G := K.g))

end Lane

/-! ## The leading map and error -/

section
omit [Climate]

abbrev swap := Equiv.swap (0 : Fin 4) 1

omit [Epoch] in
theorem swap_angle (i : Fin 2) : swap i.succ.succ = i.succ.succ := by
  fin_cases i <;> rfl

variable [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ)

/-- Residual map by rows. -/
def residue (i) (x) := q j v S m x i - diag j v S (swap i) * x (swap i)

theorem res_time : residue j v S m 0 = fun _ => S.lag := by
  funext x
  change S.lag + x 1 - 1 * x 1 = _
  ring

theorem res_angle (i : Fin 2) :
    residue j v S m i.succ.succ = fun x =>
      errY j v S m x i + (v.y i - j.χ v.a S i * S.mid i) := by
  funext x
  simp only [residue, swap_angle, diag, X.cons_succ, errY, side, X.tail,
    Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

end

/-! ### Currency conversion

The pre-box cost `fee` allows width-N cost at the label,
but since our mask only has one label derivative we can remove
this cost paying just a global factor N (`slow`).
-/

private def fee (j : Task) [Cur] (a : ℝ) (S : Shape) (x : X 4) (i) :=
  (if i = 0 then j.N else 1) * j.uc a S x i

omit [Epoch] [Climate] in
private theorem list_rate (b : ℝ) (c : Fin 4 → ℝ) (l : List (Fin 4)) :
    (l.map (fun i => (if i = 0 then b else 1) * c i)).prod =
      b ^ l.count 0 * (l.map c).prod := by
  rw [List.prod_map_mul, List.prod_map_eq_pow_single 0 _ (fun _ h _ => ite_eq_right h), ite_eq_left rfl]

omit [Epoch] [Climate] in
private theorem slow {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {s b : ℋ ℝ} {c : ℋ (Fin 4 → ℝ)}
    (h : ordinary.Drift 64 f x (fun i => (if i = 0 then b else 1) * c i) s oneU)
    (hb : Ev (1 ≤ b)) :
    ordinary.Drift 64 f x c (s*b) oneU := by
  refine ⟨h.uc, fun l hn hl hm => (h.bound l hn hl hm).trans ?_⟩
  simp only [list_rate, ← mul_assoc]
  apply Dom.mul_right
  apply Dom.mul_left
  rw [Frame.oneU.word_count] at hm
  dominance only [hm, hb]

namespace Lane
variable (h : Lane o v V S I m e w)
include h

variable (hx : Ev (x ∈ patch j v S m e w))
include hx

private theorem to_fee (i) :
    ordinary.Dom (diag j v S i) (fee j v.a S x i) := by
  simp only [diag, fee, Task.uc, Task.scales, Pi.inv_apply]
  cases i using four with
  | zero =>
    change ordinary.Dom j.N (j.N * 1⁻¹)
    dominance only
  | one =>
    change ordinary.Dom (1 : ℋ ℝ) (1 * 1⁻¹)
    dominance only
  | angle i =>
    simp only [X.cons_succ, ite_eq_right (Fin.succ_ne_zero _)]
    dominance +defeq only [h.T_bound hx i, T_pos j v.a S (x 1) i, h.chi_bound i]

private theorem longitudinal_low :
    ∃ ε : ℋ ℝ, Tiny ε ∧ ordinary.Drift 64 (errZ j v S m) x
      (j.uc v.a S x) (ε * j.N) oneU := by
  obtain ⟨b, hb, hi⟩ := h.intercept_low x
  let ε : ℋ ℝ := max (max |b| ‖side j v S x‖) (j.d v.a (S.lag + x 1) ^ gain)
  have hc := h.course hx
  have hp := d_pos j v.a (S.lag + x 1)
  refine ⟨ε, ?_, slow ?_ (width_ge j)⟩
  · unfold ε gain
    dominance only [hb, h.small_side hx, hc.dusk.small, weak_range]
  simp only [rise]
  refine Drift.add ?_ (((hc.long.1.drift.comp
    (f := initial j v S m) (x := x) (h.seed_fit hx)).cost (h.to_fee hx)).mono
    (by unfold ε; dominance only [hp]))
  refine ((hi.cost (h.to_fee hx)).mono (by unfold ε; dominance only)).sub
    (h.tilt (h.to_fee hx) ?_ (by unfold ε; dominance only))
  intro i
  simp only [fee, Task.uc, Task.scales, Pi.inv_apply, ite_eq_right (Fin.succ_ne_zero _), X.cons_succ]
  change ordinary.Dom _ (ε * (1 * (j.T v.a S (x 1) i)⁻¹))
  unfold ε gain
  dominance only [weak_range, hc.dusk.small, hc.dusk.ti i, h.chi_scale hx i, T_pos j v.a S (x 1) i]

theorem transverse_low (i : Fin 2) :
    ordinary.Drift 64 (residue j v S m i.succ.succ) x (j.uc v.a S x)
      (j.d v.a (S.lag + x 1) ^ (0.1 : ℝ) * j.V v.a (S.lag + x 1) i.succ.succ) oneU := by
  have hd := h.dusk (in_time hx)
  have hp := d_pos j v.a (S.lag + x 1)
  simp only [res_angle, Task.V, X.cons_succ]
  refine (((slow ((h.low_y hx).drift.cost (h.to_fee hx)) (width_ge j)).apply i).mono
    ?_).add (.const _)
  dominance only [hd.small, hd.ti i,
    deep_pow hd.deep hp (u := 0.07) (by norm_num)]

theorem residual_low :
    ∃ ε : ℋ ℝ, Tiny ε ∧ ∀ i, ordinary.Drift 64 (residue j v S m i) x
      (j.uc v.a S x) (ε * j.V v.a (S.lag + x 1) i) oneU := by
  have hd := h.dusk (in_time hx)
  have hp := d_pos j v.a (S.lag + x 1)
  obtain ⟨b, hb, hz⟩ := h.longitudinal_low hx
  refine ⟨max |b| (j.d v.a (S.lag + x 1) ^ (0.1 : ℝ)),
    by dominance only [hb, hd.small], four ?_ ?_ ?_⟩
  · simp only [res_time]; exact .const _
  · exact hz.mono (Dom.mul_right (by dominance only) _)
  · intro i; exact (h.transverse_low hx i).mono (Dom.mul_right (by dominance only [hp]) _)

end Lane

/-! ## Secants -/

section
omit [Epoch] [Climate]

private theorem biggest (f : ℋ (X 4)) : ∃ i, ∀ k, ordinary.Dom (f k) (f i) := by
  have he : Ev (∃ i, ∀ k, ‖f k‖ ≤ ‖f i‖) := .all (by
    intro
    simpa using Finset.exists_max_image Finset.univ (fun k => ‖f k‖) Finset.univ_nonempty)
  obtain ⟨i, hi⟩ := Ev.exists_finite.mp he
  exact ⟨i, fun k => .of_le (hi.mono fun h => h k)⟩

private theorem mvt {f : ℋ (X 4 → ℝ)} {y : ℋ (X 4)}
    (hf : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ x y) → Ev (DifferentiableAt ℝ f z)) :
    ∃ z : ℋ (X 4), Ev (z ∈ segment ℝ x y) ∧
      ∃ k, ordinary.Dom (f y - f x) ((y k - x k) * pd k f z) := by
  obtain ⟨z, hz, hs⟩ := mvt_segment hf
  obtain ⟨k, hk⟩ := biggest (fun i => (y i - x i) * pd i f z)
  have hd : ordinary.Dom (f y - f x) (fderiv ℝ f z (y - x)) := .of_le hs
  refine ⟨z, hz, k, hd.trans ?_⟩
  simp only [fderiv_eq_sum]; exact Dom.sum _ fun i _ => hk i

private def big (r : ℋ (X 4)) (i) := ∀ k, ordinary.Dom (r k) (r i)

/-- Inverse bound by near-triangularity. Columns at costs c, rows unweighted;
error functions f beyond an expected diagonal of those costs.
If maximal scaled displacement isn't paid by output displacement d,
then (mvt on a maximizing row) an error partial must achieve full strength,
in a column also maximizing. By shape of this matrix that can only be
row 0 and a *different* column, impossible. -/
private theorem triangular {y : ℋ (X 4)}
    (c : ℋ (X 4)) (f : ℋ (Fin 4 → X 4 → ℝ)) (d : ℋ ℝ)
    (shape : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ x y) → ∀ i,
      Ev (DifferentiableAt ℝ (f i) z) ∧
      ∀ k, ordinary.Dom (pd k (f i) z) (c k) ∧
        (ordinary.Dom (c k) (pd k (f i) z) → i = 0 ∧ k ≠ 0))
    (hd : ∀ i, ordinary.Dom (c i * (y i - x i) + (f i y - f i x)) d) :
    ∀ i, ordinary.Dom (c i * (y i - x i)) d := by
  intro l
  by_contra h
  let r : ℋ (X 4) := fun i => c i * (y i - x i)
  have edge (i) (hi : big r i) : i = 0 ∧ ∃ k, k ≠ 0 ∧ big r k := by
    have hbad : ¬ordinary.Dom (r i) d := fun he => h ((hi l).trans he)
    obtain ⟨z, hz, k, hm⟩ := mvt fun z hz => (shape z hz i).1
    obtain ⟨hs, hs'⟩ := (shape z hz i).2 k
    have hki := hi k
    unfold r at hbad hki
    have hc : ordinary.Dom (c i * (y i - x i)) ((y k - x k) * pd k (f i) z) := by
      dominance only [hbad, hd i, hm]
    obtain ⟨h0, hne⟩ := hs' (by dominance only [hki, hbad, hc])
    refine ⟨h0, k, hne, fun j => (hi j).trans ?_⟩
    unfold r
    dominance only [hc, hs]
  obtain ⟨i, hi⟩ := biggest r
  obtain ⟨k, hk, hb⟩ := (edge i hi).2
  exact hk (edge k hb).1

private theorem first {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {c : ℋ (Fin 4 → ℝ)} {a : ℋ ℝ}
    (h : ordinary.Drift 64 f x c a oneU) (i) :
    ordinary.Dom (pd i f x) (a * c i) := by
  simpa using! h.bound [i] (by simp) (by simp) (single i)

end

omit [Climate] in
private theorem convex_patch [Cur] (j : Task) (v : Site) (S : Shape) (m e w : ℝ) :
    Convex ℝ (patch j v S m e w) := by
  have hy (b : ℝ) : Convex ℝ {y : X 2 | ‖y‖ ≤ b} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : X 2) b
  simp only [patch, side, sub_eq_add_neg, abs_le]
  exact (((convex_Icc m e).translate_preimage_right S.lag).linear_preimage (LinearMap.proj 1)).inter
    (((convex_Icc _ _).linear_preimage (LinearMap.proj 0)).inter
    ((((hy _).linear_preimage (LinearMap.mulLeft ℝ (j.χ v.a S))).translate_preimage_left
      (-S.mid)).linear_preimage ((X.tailL 2).comp (X.tailL 3)).toLinearMap))

private theorem diag_pos (j : Task) (v : ℋ Site) (S : ℋ Shape) (i) :
    Ev (0 < diag j v S i) := by
  cases i using four with
  | zero => exact (width_ge j).mono fun h => zero_lt_one.trans_le h
  | one => exact .all zero_lt_one
  | angle i =>
    simp only [diag, X.cons_succ]
    exact chi_pos ..

namespace Lane
variable (h : Lane o v V S I m e w)
include h

private theorem shape (hx : Ev (x ∈ patch j v S m e w)) (i) :
    Ev (DifferentiableAt ℝ (residue j v S m (swap i)) x) ∧
    ∀ k, ordinary.Dom (pd k (residue j v S m (swap i)) x) (diag j v S k) ∧
      (ordinary.Dom (diag j v S k) (pd k (residue j v S m (swap i)) x) → i = 0 ∧ k ≠ 0) := by
  by_cases hi : i = 0
  · subst i
    refine ⟨(h.low_z hx).uc.diff (by decide), fun k => ⟨?_, fun hb => ⟨rfl, ?_⟩⟩⟩
    · simpa only [one_mul] using! first (h.low_z hx).drift k
    · rintro rfl
      obtain ⟨ε, he, hr⟩ := h.longitudinal_low hx
      have hc := hb.trans (first hr 0)
      change ordinary.Dom j.N (ε * j.N * 1⁻¹) at hc
      dominance only [hc, he, width_ge j]
  have hy : ordinary.Drift 64 (residue j v S m (swap i)) x (diag j v S)
      (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ)) oneU := by
    cases i using four with
    | zero => contradiction
    | one =>
      simp only [show swap 1 = 0 from rfl, res_time]
      exact .const _
    | angle i =>
      simp only [swap_angle, res_angle]
      exact ((h.low_y hx).drift.apply i).add (.const _)
  refine ⟨hy.uc.diff (by decide), fun k => ⟨(first hy k).trans ?_, fun hb => False.elim ?_⟩⟩
  · dominance only [h.y_tiny hx]
  · dominance only [hb.trans (first hy k), h.y_tiny hx, diag_pos j v S k]

/-- Uniform lower bound in full units on the whole patch. -/
theorem secant {y : ℋ (X 4)} (hx : Ev (x ∈ patch j v S m e w))
    (hy : Ev (y ∈ patch j v S m e w)) (i) :
    ordinary.Dom (diag j v S i * (y i - x i)) ‖q j v S m y - q j v S m x‖ := by
  refine triangular _ (fun i => residue j v S m (swap i)) _ (fun z hz => h.shape ?_) ?_ i
  · evt [hx, hy, hz]
    exact (convex_patch ..).segment_subset hx hy hz
  · intro i
    refine (Dom.self_norm.clm (.proj (swap i))).congr ?_
    evt []
    simp only [residue, swap, Equiv.swap_apply_self, ContinuousLinearMap.proj_apply, Pi.sub_apply]
    ring

theorem injective : Ev (InjOn (q j v S m) (patch j v S m e w)) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun he => ?_
  have e : Ev (∀ i, x i = y i) := by
    refine Ev.forall_finite.mpr fun i => ?_
    vdom [diag_pos j v S i, he, h.secant hy hx i]
  exact e.mono fun e => funext e

omit [Climate] in
private theorem waist_mod : Ev (0 < v.ℓ) ∧ ¬K.Negl v.ℓ := by
  rcases Ev.or_iff.mp h.scale with h|h <;> constructor <;> dominance only [h]

theorem compare (ha : Ev (v.active = true)) (hx : Ev (x ∈ patch j v S m e w))
    {u : ℋ ℝ} (hu : Ev (innerRange u)) :
    K.g.Dom (X.cons (v.ν * x 0 - u) (side j v S x))
        (dist (X.tail (q j v S m x)) (v.ray u (S.lag + x 1)).1 + v.ℓ ^ 3) := by
  let y : ℋ (X 4) := X.cons (u / v.ν) (X.cons (x 1) S.mid)
  have hy := h.axis_mem (hu.mono fun hu => Clamp.outer hu) (in_time hx)
  let a : ℋ State := v.ray u (S.lag + x 1)
  let b : ℋ State := line j v S m y
  let r : ℋ ℝ := ‖q j v S m x - q j v S m y‖
  have hz : ordinary.Dom (X.cons (v.ν * x 0 - u) (side j v S x)) r := by
    refine .cons (((h.ratio.1.mul_right _).trans (h.secant hy hx 0)).congr ?_) (.pi fun i => ?_)
    · evt [h.label.2] with hp
      rw [mul_sub, X.cons_zero, mul_div_cancel₀ _ hp.ne']
    · simpa only [diag, X.cons_succ] using! h.secant hy hx i.succ.succ
  have he : K.Negl (b-a) := h.match_axis ha (in_time hy) hu (by
    evt [h.label.2] with hp
    simp [side, y, mul_div_cancel₀ _ hp.ne'])
  let p : ℋ (X 3) := X.tail (q j v S m x)
  have er : Ev (r = ‖p - b.1‖) := .all (by
    intro; simp [r, p, b, q, Ray.event, show y 1 = x 1 from rfl, ← X.cons_sub, X.norm_cons])
  refine hz.of_ordinary.trans ?_
  change K.g.Dom r (dist p a.1 + v.ℓ ^ 3)
  have hb : K.Negl (b.1 - a.1) := by vdom [he]
  have ht : Ev (‖p - b.1‖ ≤ ‖p - a.1‖ + ‖b.1 - a.1‖) :=
    .all (by intro; simpa only [← dist_eq_norm] using dist_triangle_right p b.1 a.1)
  simp only [dist_eq_norm]
  dominance only [er, hb, ht, h.waist_mod]

end Lane

/-! ## Contact geometry -/

omit [Climate] in
theorem pd_residue [Cur] {v : Site} {S : Shape} {m : ℝ} {x : X 4}
    (hd : DifferentiableAt ℝ (q j v S m) x) (i k) :
    pd k (residue j v S m i) x =
      pd k (q j v S m) x i - if swap i = k then diag j v S k else 0 := by
  unfold residue
  rw [pd_sub _ (differentiableAt_pi.mp hd i) ((differentiableAt_apply _ _).const_mul _),
    pd_apply _ hd, pd_scale]
  split
  · subst k; rfl
  · rfl

/-- In the label column errors are lower order. Thus negative spatial
momentum pairing by the momentum regime at final time. -/
private theorem Lane.negative (h : Lane o v V S I m e w) (hx : Ev (x ∈ patch j v S m e w)) :
    Ev ((line j v S m x).2 ⬝ᵥ X.tail (pd 0 (q j v S m) x) < 0) := by
  let p : ℋ (X 3) := (line j v S m x).2
  let r : ℋ (X 4) := fun i => pd 0 (residue j v S m i) x
  have hd : Diving p := (h.course hx).diving
  have he : Ev (p ⬝ᵥ X.tail (pd 0 (q j v S m) x) = p 0 * j.N + p ⬝ᵥ X.tail r) := by
    evt [(h.drift_q hx).uc.diff (by decide)] with hq
    have hr : X.tail r = X.tail (pd 0 (q j v S m) x) - Pi.single 0 j.N := by
      ext k
      have hi : swap k.succ = 0 ↔ k = 0 := swap.eq_symm_apply.symm.trans
        (show k.succ = (0 : Fin 3).succ ↔ k = 0 from Fin.succ_inj)
      simp [r, X.tail, pd_residue hq, hi, diag, Pi.single_apply]
    rw [hr, dotProduct_sub, dotProduct_single, add_sub_cancel]
  obtain ⟨i, hi⟩ := biggest r
  have hz : ¬ordinary.Dom j.N (r i) := fun hi => by
    have h0 := (h.shape hx (swap i)).2 0
    simp only [swap, Equiv.swap_apply_self] at h0
    exact (h0.2 hi).2 rfl
  have hr := hd.bound.dot (Dom.pi hi).tail
  change Ev (p ⬝ᵥ _ < 0)
  have hb : ¬ordinary.Dom (p 0 * j.N) (p ⬝ᵥ X.tail r) := by
    have hl : ordinary.Dom j.N (p 0 * j.N) := by simpa using hd.lower.mul_right j.N
    simp only [one_mul] at hr
    exact fun he => hz ((hl.trans he).trans hr)
  have hn : Ev (p 0 * j.N < 0) := by
    evt [hd.sign, width_ge j] with hs hp
    exact mul_neg_of_neg_of_pos hs (zero_lt_one.trans_le hp)
  vdom [he, hn, hb]

section
omit [Climate]
variable [Cur] {v : Site} {S : Shape} {m : ℝ} {x : X 4}
    (hd : DifferentiableAt ℝ (seed j v S m) x)
include hd

omit hd [Epoch] [Cur] in
private theorem fixed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → F} {i} (hf : DifferentiableAt ℝ f x)
    (h : ∀ t : ℝ, f (x + t • axis _ i) = f x) : pd i f x = 0 := by
  rw [pd, ← hf.lineDeriv_eq_fderiv, lineDeriv]
  simp [h]

private theorem seed_time : pd 1 (seed j v S m) x = 0 := by
  have he : X.tail (X.tail (axis (X 4) 1)) = 0 := by ext i; fin_cases i <;> rfl
  exact fixed hd (by simp [seed, offset, side, he])

/-- The tilt kills the tautological form on every seed variation
at fixed label. Indeed even the finite differences at fixed label
pair to zero with this momentum. -/
private theorem seed_ortho (hp : (root v m (v.ν * x 0)).2 0 ≠ 0)
    (i : Fin 4) (hi : i ≠ 0) :
    Ray.taut (seed j v S m x) (pd i (seed j v S m) x) = 0 := by
  let p := (root v m (v.ν * x 0)).2
  let L := (dotCLM _ p).comp (ContinuousLinearMap.fst ℝ (X 3) (X 3))
  refine (pd_clm i L hd).symm.trans (fixed (L.differentiableAt.comp x hd) fun t => ?_)
  change p ⬝ᵥ (seed _ _ _ _ _).1 = p ⬝ᵥ (seed _ _ _ _ _).1
  rw [X.dot_tail, X.dot_tail p (seed j v S m x).1]
  have ha : (x + t • axis (X 4) i) 0 = x 0 := by simp [Ne.symm hi]
  simp only [p, seed, offset, slope, ha, X.cons_zero, X.tail_cons,
    smul_dotProduct, smul_eq_mul, mul_add, mul_sub, dotProduct_add, mul_inv_cancel_left₀ hp]
  abel

end

/-- At a point in the patch. -/
structure Geometry [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ) (x : X 4) : Prop where
  reg : CAt ⊤ (q j v S m) x
  time (i) : pd i (q j v S m) x 0 = if i = 1 then 1 else 0
  sign : (j.metric v.a .interior (q j v S m x)).bil
    (pd 0 (q j v S m) x) (pd 1 (q j v S m) x) < 0
  flat (i) : i ≠ 0 → (j.metric v.a .interior (q j v S m x)).bil
    (pd 1 (q j v S m) x) (pd i (q j v S m) x) = 0
  screen (i) : i ≠ 0 → i ≠ 1 →
    (line j v S m x).2 ⬝ᵥ X.tail (pd i (q j v S m) x) = 0

omit [Epoch] [Climate] in
private theorem pair {G : X 4 → Mat 4} {t : ℝ} {z : State}
    (hg : Ray.Good G 0 t z) (s : ℝ) (w : State) :
    (G (Ray.event t z)).bil (Ray.event s w) (Ray.event 1 (Ray.rhs G 0 t z)) =
      Ray.tick G 0 t z * Ray.theta G 0 t z (s, w) := by
  rw [hg.base, Mat.bil_smul_right, Mat.bil_eq_dot, hg.mv_velocity, dotProduct_comm]
  rw [Ray.theta_cov]; rfl

omit [Climate] in
private theorem geometry [Cur] {j : Task} {v : Site} {S : Shape} {m : ℝ} {x : X 4}
    (hs : CAt ⊤ (seed j v S m) x)
    (hf : Ray.Flows (j.metric v.a .interior) 0 m (S.lag + x 1) (seed j v S m x))
    (hg : COn ⊤ (j.metric v.a .interior) Set.univ)
    (hp : (root v m (v.ν * x 0)).2 0 ≠ 0)
    (hn : (line j v S m x).2 ⬝ᵥ X.tail (pd 0 (q j v S m) x) < 0) :
    Geometry j v S m x := by
  let G := j.metric v.a .interior
  let F := fun p : ℝ × ℝ × State => Ray.flow G 0 p.1 p.2.1 p.2.2
  let π : X 4 →L[ℝ] ℝ := Axes.coord 1
  let t (y : X 4) := S.lag + π y
  let P := fun y => (m, t y, seed j v S m y)
  have hF : CAt ⊤ F (P x) :=
    hf.reg_of (fun _ _ => (hg _ trivial).lower le_top) (fun _ _ => contDiffAt_const)
  have hd := hs.diff le_top
  let τ (i : Fin 4) : ℝ := if i = 1 then 1 else 0
  have hτ (i) : τ i = π (axis (X 4) i) := by simp [τ, π, Axes.coord_axis, eq_comm]
  have ht : HasFDerivAt t π x := π.hasFDerivAt.const_add _
  -- The variations of time and phase-space position are τ and w:
  let w (i : Fin 4) := fderiv ℝ F (P x) (0, τ i, pd i (seed j v S m) x)
  let z := line j v S m x
  let L := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have eq (i) : pd i (q j v S m) x = Ray.event (τ i) (w i) := by
    unfold w
    rw [hτ]
    exact pd_of i (L.hasFDerivAt.comp x (ht.prodMk
      (((hF.diff le_top).hasFDerivAt.comp x ((hasFDerivAt_const m x).prodMk
        (ht.prodMk hd.hasFDerivAt))).fst)))
  have hv : w 1 = Ray.rhs G 0 (t x) z :=
    (hf.fderiv_all ..).trans (by rw [seed_time hd]; simp [τ]; rfl)
  let θ := Ray.theta G 0 (t x) z
  have screen (i) (hi : i ≠ 0) : θ (τ i, w i) = 0 :=
    (hf.ext_contact ..).trans (by
      rw [Ray.theta]
      dsimp only
      rw [mul_zero, sub_zero, seed_ortho hd hp i hi])
  have hh : Ray.Good G 0 (t x) z := hf.good
  have hb (i) : (G (q j v S m x)).bil (pd i (q j v S m) x) (pd 1 (q j v S m) x) =
      Ray.tick G 0 (t x) z * θ (τ i, w i) := by
    rw [eq, eq, hv]
    exact pair hh _ _
  have spatial (i) (hi : i ≠ 1) :
      z.2 ⬝ᵥ X.tail (pd i (q j v S m) x) = θ (τ i, w i) := by
    simp [eq, Ray.event, θ, Ray.theta, Ray.taut, τ, hi]
  constructor
  · change CAt ⊤ (fun y => X.cons (t y) (F (m, t y, seed j v S m y)).1) x
    unfold t
    est_core
  · intro i; rw [eq]; rfl
  · exact (hb 0).trans_lt (mul_neg_of_pos_of_neg hh.tick_pos
      ((spatial 0 zero_ne_one).symm.trans_lt hn))
  · intro i hi
    have hs : (G (q j v S m x)).Symm :=
      hh.metric.eventually_temporal.self_of_nhds.lorentz.symm
    exact (hs.bil ..).trans ((hb i).trans (by rw [screen i hi, mul_zero]))
  · exact fun i hi hi' => (spatial i hi').trans (screen i hi)

namespace Lane
variable (h : Lane o v V S I m e w)
include h

omit [Climate] in
private theorem seed_reg (x : ℋ (X 4)) : Ev (CAt ⊤ (seed j v S m) x) := by
  evt [h.root_reg (v.ν * x 0), (h.root_dive (v.ν * x 0)).sign] with hs hp
  unfold seed offset intercept slope driftY side
  est_core [clamp_cat (v.ν * x 0)]
  exact hp.ne

theorem rule (hx : Ev (x ∈ patch j v S m e w)) : Ev (Geometry j v S m x) := by
  evt [h.seed_reg x, (h.course hx).flows, h.valid.ambient.smooth,
    (h.root_dive (v.ν * x 0)).sign, h.negative hx] with hs hf hg hp hn
  exact geometry hs hf (hg v.a).1 hp.ne hn

end Lane

/-! ## Outputs -/

omit [Climate] in
theorem hem_dom (j : Task) [Cur] (v : Site) (S : Shape) :
    S.dom ⊆ hem .interior j v S := by
  intro x hx
  refine ⟨x, hx, ?_⟩
  have hp : 0 ≤ (Real.sqrt (light .interior))⁻¹ := by positivity
  simp only [dist_self, hp, and_self]

namespace Lane
variable (h : Lane o v V S I m e w)
include h

theorem future (hx : Ev (x ∈ patch j v S m e w)) :
    Ev (jac (q j v S m) x 0 1 = 1) :=
  (h.rule hx).mono fun g => g.time 1

theorem straight : Ev (Straight .interior j v.a (draw j v S m)) := by
  have hp : Ev (S.dom ⊆ patch j v S m e w) :=
    Ev.forall_imp.mpr fun _ hx => h.enter (hx.mono fun hx => hem_dom _ _ _ hx)
  have hg : Ev (∀ x ∈ patch j v S m e w, Geometry j v S m x) :=
    Ev.forall_imp.mpr fun _ => h.rule
  evt [hp, hg, h.open_dom, h.injective] with hp hg ho hi
  exact ⟨ho, fun x hx => (hg x (hp hx)).reg, hi.mono hp, fun _ _ _ => rfl,
    fun x hx => zero_lt_one.trans_eq ((hg x (hp hx)).time 1).symm, fun x hx => by
      dsimp only
      simp only [pullMetric_apply]
      have g := hg x (hp hx)
      exact ⟨g.sign, fun i => g.flat _ (Fin.succ_ne_zero i)⟩⟩

omit h [Climate] in
theorem error_eq [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ) :
    error j v (draw j v S m) = fun x => v.y + errY j v S m x := by
  funext x
  change X.tail (X.tail (q j v S m x)) - side j v S x = _
  unfold errY
  abel

variable (hx : Ev (x ∈ patch j v S m e w))
include hx

theorem pd_bd (i) :
    K.g.Dom (pd i (q j v S m) x) (diag j v S i) := by
  simpa only [one_mul] using! (first (h.drift_q hx) i).of_ordinary

theorem jac_bd :
    K.g.Dom (jac (q j v S m) x) 1 :=
  .pi fun i => .pi fun l => ((h.pd_bd hx l).trans (h.diag_bd l)).clm (.proj i)

theorem first_bd (i) :
    K.g.Dom (pd (screen i) (q j v S m) x) (j.χ v.a S i) := by
  simpa [screen.eq_succ, diag] using h.pd_bd hx (screen i)

theorem second_bd (i k) :
    K.g.Dom (pd (screen i) (pd (screen k) (q j v S m)) x)
      (o.B.loss .sharp 500 * j.χ v.a S i * j.χ v.a S k) := by
  have hm : [screen i, screen k] ∈ oneU :=
    Frame.oneU.afterNe (screen.ne_zero k) _ (single (screen i))
  refine ((h.drift_q hx).bound _ (by simp) (by change (2 : ℕ∞) ≤ 64; decide) hm).of_ordinary.trans ?_
  simp [diag, screen.eq_succ]
  have hf : K.g.Dom (1 : ℋ ℝ) (o.B.loss .sharp 500) := o.B.paid .sharp 500
  simpa only [one_mul] using!
    (hf.mul_right (j.χ v.a S i)).mul_right (j.χ v.a S k)

theorem tail_first (i) :
    K.g.Dom (pd (screen i) (error j v (draw j v S m)) x)
      (o.B.loss .sharp 500 * j.d v.a (S.lag + x 1) ^ (0.6 : ℝ) * j.χ v.a S i) := by
  have he : ordinary.Drift 64 (error j v (draw j v S m)) x (diag j v S)
      (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ)) oneU := by
    simp only [error_eq]
    exact .add (.const _) (h.low_y hx).drift
  refine (first he (screen i)).of_ordinary.trans ?_
  simp [diag, screen.eq_succ]
  have hf : K.g.Dom (1 : ℋ ℝ) (o.B.loss .sharp 500) := o.B.paid .sharp 500
  have hd : K.g.Dom (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ))
      (j.d v.a (S.lag + x 1) ^ (0.6 : ℝ)) := by
    dominance only [(h.dusk (in_time hx)).small]
  simpa only [one_mul] using! (hf.mul_real hd).mul_right (j.χ v.a S i)

theorem middle (ha : Ev (v.active = true))
    (hy : Ev (X.tail (X.tail x) = S.mid ∧ innerRange (v.ν * x 0))) :
    K.Negl (X.tail (q j v S m x) - (v.ray (v.ν * x 0) (S.lag + x 1)).1) ∧
      ∀ i, K.Negl (contact v (v.ν * x 0) (S.lag + x 1) (pd (screen i) (q j v S m) x)) := by
  let a : ℋ State := v.ray (v.ν * x 0) (S.lag + x 1)
  let b : ℋ State := line j v S m x
  have hab : K.Negl (b-a) :=
    h.match_axis ha (in_time hx) (hy.mono fun hy => hy.2)
      (hy.mono fun hy => ⟨rfl, by rw [side, hy.1, sub_self, mul_zero]⟩)
  constructor
  · simp only [q, Ray.event, X.tail_cons]
    change K.Negl (b.1 - a.1)
    vdom [hab]
  intro i
  have hn : K.Negl (a.2 - b.2) := by vdom [hab]
  let z : ℋ (X 4) := pd (screen i) (q j v S m) x
  have he : Ev (contact v (v.ν * x 0) (S.lag + x 1) z = (a.2 - b.2) ⬝ᵥ X.tail z) := by
    evt [h.rule hx] with g
    unfold z b
    rw [contact, g.time, ite_eq_right (screen.ne_one _), zero_smul, sub_zero,
      sub_dotProduct, g.screen _ (screen.ne_zero _) (screen.ne_one _), sub_zero]
  have hd : K.g.Dom (X.tail z) 1 :=
    ((h.pd_bd hx _).trans (h.diag_bd _)).tail
  have hdot := (Dom.self_norm (x := a.2 - b.2)).dot hd
  change K.Negl (contact _ _ _ z)
  dominance +defeq only [he, hdot, hn]

end Lane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu
