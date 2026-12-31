module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds

/-!
# Into a wide sector (EDrop)

One launched packet (`Embarked`). Choose the frequency-adaptive cutoff
for its continuation; it gives a **defect** to solve away. For this
we'll use transverse sectors.

* Cutoff estimates in original and wide coordinates.
* `WideSector`: a wide chart at suitable depth and position. Normalize
  costs and wave frequency to such a sector. The scaled phase `song`
  on this chart has time (t) frequency near one.
  Other frequencies very small. Also second derivatives of the phase,
  if not pure tt. The pure tt one might be bigger but we have
  a short time width here.
* **Sector interface** (`Sliver`, `Spar`) for
  solving one chip of the defect. Allows one more coordinate change
  (to an optical chart).

`Coast` verifies the operator/geometry interface, `Cleared` implements
the solver, `Driver` partitions the defect and assembles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance VDom

set_option synthInstance.maxSize 512
open scoped Accelerate
open Gauge Win Slab
open Ep (K p root rimWidth)
open Opt.Mild (loss)
open Filter Topology

/-! ## Setup and rates -/

variable [Epoch] {k : Shape}

/-- One gate packet, launched. -/
structure Embarked (k : Shape) extends Voyage k where
  small : ¬ ordinary.Dom (1 : ℋ ℝ) r
  lamp : toVoyage.Lamp

local notation "I" => Region.interior

/-- Soft frequency for slab symbols. -/
def meter [Cur] : ℝ := K.val ^ (I).mesh

lemma loss_sq : K.g.Dom (loss ^ 2) meter := by
  unfold meter loss Region.soft
  dominance only [(I).mesh_pos]

lemma loss_meter : K.g.Dom loss meter := by dominance only [loss_sq, one_loss]
lemma unit_meter : K.g.Dom (1 : ℋ ℝ) meter := one_loss.trans loss_meter
lemma fit_meter [Ladder] : K.g.Dom (Ep.RI^2) meter := loss_cost.trans loss_meter

variable {t : Embarked k} {x y : ℋ (X 4)}

namespace Embarked
open scoped Price

variable (t)

lemma short (h : t.Around x) : Ev (|x 0 - t.a.s| ≤ t.r ^ 5) := by
  evt [h, t.margin.1] with h a
  rw [dist_eq_norm] at h
  refine (norm_le_pi_norm (x-t.a.pt) 0).trans (h.trans ?_)
  exact pow_le_pow_of_le_one a.1.le a.2 (by decide)

lemma closer (h : Ev (dist x t.a.pt ≤ t.r ^ 29)) : t.Around x := by
  evt [h, t.margin.1] with h a
  exact h.trans (pow_le_pow_of_le_one a.1.le a.2 (by decide))

lemma m_lo : 1000 * (I).mesh ≤ t.m := by
  unfold Region.mesh
  price only [t.base, (I).base_pos]

lemma m_pos : 0 < t.m :=
  (mul_pos (by norm_num) (I).mesh_pos).trans_le t.m_lo

/-! ## Adaptive depth cut -/

/-- Cut depth exponent. The cut depth itself is `line`. -/
def gradient : ℝ := min (1.9*p) (20*(t.m+p)/root)
def line [Cur] : ℝ := K.val ^ (-t.gradient)
lemma gradient_hi : t.gradient ≤ 1.9*p := min_le_left ..

section
variable [Ladder]

lemma gradient_lo : Ep.a * Epoch.big 48_000_000 < t.gradient := by
  apply lt_min (by price)
  apply (lt_div_iff₀ (by price : 0 < (root:ℝ))).mpr
  exact lt_of_lt_of_le (by price) (show 20*p ≤ _ by linarith only [t.m_pos])

lemma gradient_pos : 0 < t.gradient :=
  lt_trans (by price) t.gradient_lo

lemma fee : t.gradient * root ≤ 20*(t.m+p) :=
  (le_div_iff₀ (by price)).mp (min_le_right ..)

end

open Real (smoothTransition)

/-- Cut in aligned coordinates. Disable the longitudinal cutoff
at very small depths. -/
def dye [Cur] (q : X 4) : ℝ :=
  1 - smoothTransition (2 * (dep q - t.line) / dep q) *
    smoothTransition (25 * (v q + 0.21 * bar q) / bar q)

/-- Cut in Eulerian coordinates. -/
def wick [Cur] : X 4 → ℝ := t.dye ∘ ψ

lemma line_strict [Cur] : 0 < t.line := Real.rpow_pos_of_pos K.pos _

section

variable {q : X 4}

omit [Epoch] in
lemma axial : CAt ⊤ v q := by
  change CAt ⊤ (fun q : X 4 => q 1 - Cyl.focus 0) q
  exact (contDiff_apply ..).contDiffAt.sub contDiffAt_const

omit [Epoch] in
lemma transverse : CAt ⊤ θ q :=
  contDiffAt_pi.mpr fun _ => (contDiff_apply ..).contDiffAt.sub contDiffAt_const

variable [Ground]

lemma dep_cont : ContinuousAt dep q :=
  wts.rho_reg.continuous.continuousAt.comp transverse.continuousAt

lemma dep_smooth (h : 0 < dep q) : CAt ⊤ dep q :=
  (wts.rho_smooth (wts.rho_pos.mp h)).chain transverse

variable [Cur]

lemma bar_cont (a : ℝ) : ContinuousAt (fun q => a * bar q) q :=
  (dep_cont.const_mul rimWidth).const_mul a

lemma dye_ice (h : dep q < t.line) :
    t.dye =ᶠ[𝓝 q] fun _ => 1 := by
  filter_upwards [dep_cont.eventually (gt_mem_nhds h)] with q h
  rw [dye, Real.smoothTransition.zero_of_nonpos, zero_mul, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (dep_nn q)

variable (hw : 0 < rimWidth)
include hw

lemma dye_frost (h : v q < -0.21 * bar q) :
    t.dye =ᶠ[𝓝 q] fun _ => 1 := by
  filter_upwards [axial.continuousAt.eventually_lt (bar_cont _) h] with q h
  have n : 25 * (v q + 0.21 * bar q) / bar q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (mul_nonneg hw.le (dep_nn q))
  rw [dye, Real.smoothTransition.zero_of_nonpos n, mul_zero, sub_zero]

lemma dye_off (h : 2*t.line < dep q) (a : -0.17 * bar q < v q) :
    t.dye =ᶠ[𝓝 q] 0 := by
  filter_upwards [dep_cont.eventually (lt_mem_nhds h),
    (bar_cont _).eventually_lt axial.continuousAt a] with q h a
  have p : 0 < dep q := by linarith only [h, t.line_strict]
  unfold dye
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul, sub_self, Pi.zero_apply]
  · exact (one_le_div (show 0 < bar q from mul_pos hw p)).mpr (by linarith only [a])
  · exact (one_le_div p).mpr (by linarith only [h])

lemma dye_smooth (q : X 4) : CAt ⊤ t.dye q := by
  by_cases z : dep q < t.line
  · exact (CAt.const _).congr (t.dye_ice z)
  have p := t.line_strict.trans_le (le_of_not_gt z)
  have b : 0 < bar q := mul_pos hw p
  have s := dep_smooth p
  unfold dye
  have r : CAt ⊤ (fun y => (bar y : ℝ)) q := contDiffAt_const.mul s
  exact contDiffAt_const.sub
    ((Real.smoothTransition.contDiffAt.comp q
      ((contDiffAt_const.mul (s.sub contDiffAt_const)).div s p.ne')).mul
     (Real.smoothTransition.contDiffAt.comp q
       ((contDiffAt_const.mul (axial.add (contDiffAt_const.mul r))).div r b.ne')))

end

lemma wick_frozen [Ground]
    (h : Ev (dep (ψ x) < t.line ∨ v (ψ x) < -0.21 * bar (ψ x))) :
    Ev (t.wick =ᶠ[𝓝 x] fun _ => 1) := by
  evt [Ground.books.smooth_chartInv, width_pos, h] with s p h
  exact (h.elim t.dye_ice (t.dye_frost p)).comp_tendsto (s _ trivial).continuousAt

/-! ### Symbol calculation

Both transitions are on ratios f/g. Pay according to the denominator `g`.
-/

section

omit [Epoch] in
lemma button {f g : ℋ (X 4 → ℝ)} {c : ℋ (X 4)}
    (h : K.g.Drift ⊤ f x c (g x)) (j : K.g.Sym ⊤ g x c (g x)) (p : Ev (0 < g x)) :
    K.g.Sym ⊤ (fun y => smoothTransition (f y / g y)) x c 1 := by
  have s : Ev (ContinuousAt (fun y => f y / g y) x) := by
    evt [h.uc 0 le_top, j.uc 0 le_top, p] with u v p
    exact u.continuousAt.div v.continuousAt p.ne'
  by_cases u : Ev (f x / g x < 0)
  · refine Sym.zero.congr ?_
    evt [u, s]
    exact (s.eventually (gt_mem_nhds u)).mono fun _ e => Real.smoothTransition.zero_of_nonpos e.le
  by_cases v : Ev (1 < f x / g x)
  · refine (Sym.const Dom.refl).congr ?_
    evt [v, s]
    exact (s.eventually (lt_mem_nhds v)).mono fun _ e => Real.smoothTransition.one_of_one_le e.le
  rw [← Ev.not_iff] at u v
  have w : Ev (f x / g x ∈ Set.Icc 0 1) :=
    (u.and v).mono fun z => ⟨le_of_not_gt z.1, le_of_not_gt z.2⟩
  have m := (h.sym (by dominance only [u, v, p])).div j Dom.self_norm (p.mono fun a => a.ne')
  exact (m.drift.mono (show K.g.Dom _ (1 : ℋ ℝ) by dominance only)).smooth
    (fun _ _ => Real.smoothTransition.contDiffAt) (Safe.of_compact isCompact_Icc w)

omit [Epoch] in
lemma scale {f : ℋ (X 4 → ℝ)} {c : ℋ (X 4)} {s : ℋ ℝ}
    (h : K.g.Drift ⊤ f x c s) (a : ℝ) :
    K.g.Drift ⊤ (fun y => a * f y) x c s :=
  h.clm (a • ContinuousLinearMap.id ℝ ℝ)

lemma dye_symbol {F : ℋ (X 4 → X 4)} {c : ℋ (X 4)}
    (d : K.g.Sym ⊤ (dep ∘ F) x c (dep (F x)))
    (a : K.g.Drift ⊤ (v ∘ F) x c (bar (F x))) (p : Ev (0 < dep (F x)))
    (q : Ev (0 < bar (F x))) :
    K.g.Sym ⊤ (t.dye ∘ F) x c 1 := by
  have b : K.g.Sym ⊤ (fun y => (bar (F y) : ℝ)) x c (bar (F x)) := (Sym.const Dom.refl).mul d
  have u := button (scale (d.drift.sub (.const t.line)) 2) d p
  have r := button (scale (a.add (scale b.drift 0.21)) 25) b q
  exact (Sym.const Dom.refl).sub ((u.mul r).mono (by dominance only))

end

section

variable [Ground]

lemma wick_smooth : Ev (∀ x, CAt ⊤ t.wick x) := by
  evt [Ground.books.smooth_chartInv, width_pos] with s p
  intro x
  exact (t.dye_smooth p _).chain (s _ (Set.mem_univ _))

/-! ### Eulerian cap -/

variable [Ladder]

omit [Ground] in
lemma gradient_ri : K.g.Dom (Ep.RI^2) (K.val ^ t.gradient) := by
  have b : 2*Ep.σI ≤ t.gradient :=
    (show 2*Ep.σI ≤ _ by unfold Ep.σI; price).trans t.gradient_lo.le
  unfold Ep.RI; dominance only [b]

lemma dep_global {q : ℋ (X 4)} (h : Ev (t.line ≤ dep q)) :
    K.g.Sym ⊤ dep q (fun _ => K.val ^ t.gradient) (dep q) := by
  have z : Ev (θ q ≠ 0) := by
    evt [h]; exact wts.rho_pos.mp (t.line_strict.trans_le h)
  have r := wts.sym_rho K.g 1 z
  simp only [Real.rpow_one] at r
  refine r.comp (f := θ) (Fits.of_coord fun i => ⟨t.line, ?_, ?_⟩)
  · exact (Drift.coord_self i.succ.succ (by unfold line; dominance only)).sub (.const _)
  · obtain ⟨lo, hi⟩ := wts i
    unfold dep line at h
    unfold line
    dominance only [h, t.gradient_pos, lo, hi]

lemma dye_global (q : ℋ (X 4)) :
    K.g.Sym ⊤ t.dye q (fun _ => K.val ^ t.gradient) 1 := by
  by_cases z : Ev (dep q < t.line)
  · exact (Sym.const Dom.refl).congr (z.mono fun e => t.dye_ice e)
  · have h := (Ev.not_iff.mpr z).mono fun a => le_of_not_gt a
    have p : Ev (0 < dep q) := h.mono fun u => t.line_strict.trans_le u
    refine t.dye_symbol (F := id) (t.dep_global h) ((Drift.coord_self 1 ?_).sub (.const _)) p ?_
    · change K.g.Dom _ (bar q * _)
      unfold line at h
      unfold bar
      dominance only [h, large]
    · exact (width_pos.and p).mono fun a => mul_pos a.1 a.2

lemma wick_global : K.Tame x t.gradient 0 t.wick := by
  refine ⟨t.wick_smooth.mono (fun s => s x), ?_⟩
  simp only [Real.rpow_zero]
  exact (t.dye_global _).comp ((pulse_ψ x).fits t.gradient_ri)

end

/-! ## Wave bounds and defect -/

/-- The launched WKB solution. -/
def wave [Cur] := osc t.a.M t.lamp.Φ t.lamp.amp

/-- First attempt at detachment. -/
def start [Cur] : k.Field := fun x => t.wick x • t.wave x

/-- Source to solve away. Indeed the regular operator on `wave`
pays for J, which the cutoff preserves. -/
def defect [Cur] : k.Field := fun x =>
  (t.op .act).act t.start x - t.wick x • (t.op .reg).act t.wave x

lemma agrees [Cur] {x : X 4} (h : t.wick =ᶠ[𝓝 x] fun _ => 1) :
    t.start =ᶠ[𝓝 x] t.wave := by
  filter_upwards [h] with y e
  rw [start, e, one_smul]

lemma silent [Cur] {x : X 4} (h : t.wick =ᶠ[𝓝 x] 0 ∨ t.wave =ᶠ[𝓝 x] 0) :
    t.start x = 0 ∧ t.defect x = 0 := by
  have e : t.start =ᶠ[𝓝 x] 0 := by
    rcases h with h | h <;>
      filter_upwards [h] with y h using by simp [start, h]
  refine ⟨e.eq_of_nhds, ?_⟩
  rw [defect, Twin.act_eq_zero _ e]
  rcases h with h | h
  · simp [h.eq_of_nhds]
  · simp [Twin.act_eq_zero _ h]

lemma empty (h : Ev (t.r ^ 29 < dist x t.a.pt)) :
    Ev (t.wave =ᶠ[𝓝 x] 0) := by
  evt [h, t.lamp.short] with h u
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (eventually_gt_nhds h)] with z hz
  have e : t.lamp.amp z = 0 := by
    by_contra a
    exact not_lt_of_ge (u _ a) hz
  simp [wave, osc, e]

lemma wave_tame : K.Tame x t.m (1000*t.m) t.wave := by
  by_cases h : Ev (t.r ^ 29 < dist x t.a.pt)
  · exact .of_zero (t.empty h)
  have a := t.closer ((Ev.not_iff.mpr h).mono fun u => le_of_not_gt u)
  have lo : (I).mesh ≤ t.m := by price only [t.m_lo, (I).mesh_pos]
  have gm (i) : K.Sym t.m 0 (pd i t.lamp.Φ) x :=
    (((t.lamp.bright.high x a).apply i).cost
      (fun _ => by dominance only [lo])).mono (by dominance only)
  have phase := Scale.Tame.carrier (t.lamp.bright.smooth _ a) gm t.freq.1
  simpa only [mul_assoc, ← Complex.ofReal_mul, zero_add] using!
    phase.smul ((t.lamp.symbol x).cap lo)

lemma start_tame [Ground] [Ladder] : K.Tame x (t.m + t.gradient) (1000*t.m) t.start :=
  (((t.wick_global (x := x)).cap (le_add_of_nonneg_left t.m_pos.le)).smul
    (t.wave_tame.cap (le_add_of_nonneg_right t.gradient_pos.le))).mono (zero_add _).le

end Embarked

/-! ## Wide sector -/

/-- Wide bank somewhat larger than `big`. -/
def bank (r : ℝ) : Set (X 4) :=
  {y | |y 0| ≤ 0.45 ∧ ‖X.tail y‖ ≤ 5 * r ^ 100}

/-- Smaller patch for guaranteed coverage. -/
def hatch (r : ℝ) : Set (X 4) :=
  {y | |y 0| ≤ 0.34 ∧ ‖X.tail y‖ ≤ r ^ 102}

lemma Embarked.bounded (t : Embarked k) (h : Ev (y ∈ bank t.r)) :
    ordinary.Dom y 1 := by
  refine ⟨1, ?_⟩
  have d : Ev (5 * t.r ^ 100 ≤ 1) := by dominance only [t.small]
  evt [d, h]
  rw [← X.cons_tail y, X.norm_cons]
  simpa using! max_le (h.1.trans (show (0.45:ℝ) ≤ 1 by norm_num)) (h.2.trans d)

omit [Epoch] in
lemma bank_zero (r : ℝ) : (0 : X 4) ∈ bank r := by
  refine ⟨by norm_num, ?_⟩
  have p : 0 ≤ 5*r^100 := mul_nonneg (by norm_num) (by positivity)
  exact (show ‖X.tail (0 : X 4)‖ = 0 from norm_zero).trans_le p

omit [Epoch] in
lemma bank_segment {r : ℝ} {y z : X 4}
    (h : y ∈ bank r) (e : z ∈ segment ℝ 0 y) : z ∈ bank r := by
  obtain ⟨a, b, p, q, l, rfl⟩ := e
  rw [smul_zero, zero_add]
  have n : b ≤ 1 := by linarith only [l, p]
  constructor
  · simpa [abs_of_nonneg q] using mul_le_mul n h.1 (abs_nonneg _) zero_le_one
  · change ‖b • X.tail y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg q]
    simpa using mul_le_mul n h.2 (norm_nonneg _) zero_le_one

/-- Wide chart fitted to the launch. -/
structure WideSector (t : Embarked k) where
  w : ℋ Win
  good : Good w
  shallow : Ev (w.z ≤ t.r ^ 15000)
  /-- The bank meets a small ball, e.g. by meeting a point of the defect. -/
  center : ∃ y : ℋ (X 4), Ev (y ∈ bank t.r) ∧ Ev (dist (w.event y) t.a.pt ≤ t.r ^ 29)

/-- A chip of the defect landing in this sector. -/
structure Sliver (c : WideSector t) (χ : ℋ (X 4 → ℝ)) : Prop where
  support : Ev (∀ y ∈ bank t.r, χ (c.w.event y) ≠ 0 → ‖X.tail y‖ ≤ t.r ^ 109)
  high (y : ℋ (X 4)) (h : Ev (y ∈ bank t.r)) :
    Ev (CAt ⊤ (χ ∘ c.w.event) y) ∧ K.g.Sym ⊤ (χ ∘ c.w.event) y (fun _ => meter) 1
  receipt (x : ℋ (X 4)) (hx : Ev (x ∈ Ep.wedge 25))
      (hc : ¬K.Negl (χ x • t.defect x)) :
    Ev (x ∈ c.w.event '' hatch t.r)

namespace WideSector
open scoped EvRW

variable (c : WideSector t) [Ground]

lemma sees (h : Ev (y ∈ bank t.r)) : Sees c.w y (c.w.event y) :=
  c.good.event (t.bounded h)

lemma mem (h : Ev (y ∈ bank t.r)) : Ev (c.w.event y ∈ Ep.wedge 50) :=
  (c.sees h).wedge (by constructor <;> norm_num) (h.mono fun e => (abs_le.mp e.1).2)
    (by norm_num)

lemma thin : ordinary.Dom c.w.d (t.r ^ 15000) := by
  have a := c.shallow
  unfold z at a
  dominance only [a, c.good.pos, width_pos, large]

lemma col_small (i : Fin 4) (n : i ≠ 1) :
    ordinary.Dom (c.w.col i) (t.r ^ 7000) := by
  cases i using Fin.cases with
  | zero =>
    change ordinary.Dom c.w.z _
    dominance only [c.shallow, c.good.zpos, t.small]
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (n rfl).elim
    | succ _ =>
      change ordinary.Dom (Real.sqrt c.w.z) _
      dominance only [c.shallow, c.good.zpos, t.small]

lemma jump (h : Ev (y ∈ bank t.r)) (i : Fin 4) :
    ordinary.Dom (c.w.col i * (Axes.coord i (y-0))) (t.r ^ 100) := by
  simp only [sub_zero]
  by_cases n : i = 1
  · subst i
    change ordinary.Dom (1 * y 1) _
    refine ⟨5, ?_⟩
    evt [h]
    rw [one_mul, abs_of_nonneg (show 0 ≤ t.r ^ 100 by positivity)]
    exact (norm_le_pi_norm (X.tail y) 0).trans h.2
  · dominance! only [((t.bounded h).clm (Axes.coord i)), c.col_small i n, t.small]

/-- The wide bank is small measured in event-column scales. -/
lemma excursion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ}
    (g : ∀ z : ℋ (X 4), Ev (z ∈ bank t.r) → ordinary.Drift 1 f z c.w.col s)
    (h : Ev (y ∈ bank t.r)) :
    ordinary.Dom (f y - f 0) (s * t.r ^ 100) :=
  drift_segment (fun z e => g z (by evt [e, h]; exact bank_segment h e)) (c.jump h)

section

variable [Ladder]

lemma bank_low (h : Ev (y ∈ bank t.r)) :
    ordinary.Drift 2 c.w.event y c.w.col 1 :=
  (c.good.event_low (t.bounded h)).lower (by have := kHost_big; norm_cast; omega)

lemma move (h : Ev (y ∈ bank t.r)) :
    ordinary.Dom (c.w.event y - c.w.event 0) (t.r ^ 100) := by
  simpa only [one_mul] using c.excursion (fun _ a => (c.bank_low a).lower (by decide)) h

lemma around (h : Ev (y ∈ bank t.r)) : t.Around (c.w.event y) := by
  obtain ⟨z, e, u⟩ := c.center
  unfold Voyage.Around
  vdom +npow [u, c.move h, c.move e, t.small, t.margin.pos]

end

/-! ### Depth exponent and cut behavior -/

lemma has_depth : ∃ q : ℝ, K.Mag (-q) c.w.d := by
  have m : K.Modt c.w.d := by dominance only [c.thin, t.small]
  obtain ⟨u, h⟩ := m.mag (by dominance only [c.good.floor])
  exact ⟨-u, by rwa [neg_neg]⟩

def q : ℝ := c.has_depth.choose

lemma depth : K.Mag (-c.q) c.w.d := c.has_depth.choose_spec

lemma mag_z : K.Mag (-c.q) c.w.z := by
  unfold z; dominance only [c.depth, rims.widthMag]

lemma lower : 0 ≤ c.q := by dominance only [c.depth, c.thin, t.small]
lemma upper : c.q ≤ 2*p := by dominance only [c.depth, c.good.floor]

/-- High sector: depth above cut transition by a power. -/
def High := c.q < t.gradient

section

variable (h : Ev (y ∈ bank t.r))
include h

lemma cut_early (a : Ev (y 0 ≤ -0.24)) :
    Ev (t.wick =ᶠ[𝓝 (c.w.event y)] fun _ => 1) := by
  apply t.wick_frozen
  evt [((c.sees h).below a (show _ < -0.22 by norm_num)).1, (c.sees h).bar_pos] with z p
  right
  linarith only [z, p]

lemma cut_tiny (a : t.gradient < c.q) :
    Ev (t.wick =ᶠ[𝓝 (c.w.event y)] fun _ => 1) := by
  have e : Ev (dep (ψ (c.w.event y)) < t.line) := by
    unfold Embarked.line
    dominance only [c.depth, (c.sees h).dep_dom.1, a]
  exact t.wick_frozen (e.mono fun u => .inl u)

lemma cut_off (u : c.High) (a : Ev (-0.15 ≤ y 0)) :
    Ev (t.wick =ᶠ[𝓝 (c.w.event y)] 0) := by
  have s := c.sees h
  have e : Ev (2*t.line < dep (ψ (c.w.event y))) := by
    unfold High at u
    unfold Embarked.line
    dominance only [u, c.depth, s.dep_dom.2, s.dep_pos]
  evt [Ground.books.smooth_chartInv, width_pos, e, s.above a (show -0.17 < _ by norm_num)]
    with b p e z
  exact (t.dye_off p e z).comp_tendsto (b _ trivial).continuousAt

lemma cut_cap : K.g.Sym ⊤ (t.wick ∘ c.w.event) y (fun _ => meter) 1 := by
  have b := t.bounded h
  have s := c.good.aligned b
  have e : Ev (t.wick ∘ c.w.event = t.dye ∘ c.w.align) := by
    evt [left] with p
    exact funext fun _ => congrArg t.dye (p _)
  evrw [e]
  refine t.dye_symbol ?_ ?_ s.dep_pos s.bar_pos
  · exact ((c.good.dep_sym b).mono s.dep_dom.2).of_ordinary.cost fun _ => unit_meter
  · exact (((Good.v_sym b c.w).mono s.bar_dom.2).of_ordinary.cost fun _ => unit_meter).drift

end

/-! ### Phase

The launch makes sufficient angle to the exceptional direction.
On the wide chart this means the time frequency at zero (`pitch`)
is considerable, and we take this as our normalization.
-/

def output [Cur] := t.lamp.Φ ∘ c.w.event
def pitch [Cur] := pd 1 c.output 0
def song [Cur] := c.pitch⁻¹ • c.output

omit [Ground] in
private lemma pitching (P : Gauge) :
    P.Dom (c.pitch⁻¹ • ContinuousLinearMap.id ℝ ℝ) c.pitch⁻¹ := by dominance

variable [Ladder]

lemma song_smooth (h : Ev (y ∈ bank t.r)) : Ev (CAt ⊤ c.song y) := by
  evt [event_smooth c.w, t.lamp.bright.smooth _ (c.around h)] with e a
  exact contDiffAt_const.smul (a.chain (e y))

lemma output_low (h : Ev (y ∈ bank t.r)) :
    ordinary.Drift 2 c.output y c.w.col t.r⁻¹ := by
  apply Drift.comp _ (c.bank_low h).fits_one
  have a := c.around h
  refine .of_pd_succ (k := 1) ((UCAt.of_ev (t.lamp.bright.smooth _ a)).lower le_top) fun i =>
    ((t.lamp.bright.low _ a).apply i).mono (by dominance only)

lemma pitch_min : Ev (t.r ^ 49 ≤ |c.pitch|) := by
  have e : Ev (c.pitch ≤ -(t.r ^ 49)) :=
    t.lamp.bright.tick _ c.good (c.around (Ev.all (bank_zero _)))
  evt [e]
  linarith only [e, neg_le_abs c.pitch]

lemma pitch_mag : K.Mag 0 c.pitch := by
  have low : ordinary.Dom c.pitch (t.r⁻¹ * c.w.col 1) :=
    (c.output_low (Ev.all (bank_zero _))).p1 (by decide) 1
  dominance only [low, c.pitch_min, c.good.col_dom 1, t.margin.mag, t.margin.pos]

lemma pitch_nz : Ev (c.pitch ≠ 0) := by dominance only [c.pitch_mag]

lemma song_low (h : Ev (y ∈ bank t.r)) :
    ordinary.Drift 2 c.song y c.w.col (t.r ^ 50)⁻¹ :=
  ((c.output_low h).map (c.pitching _)).mono (by dominance only [c.pitch_min, t.margin.pos])

lemma beat_zero : Ev (pd 1 c.song 0 = 1) := by
  evt [c.pitch_nz] with p
  rw [song, pd_const_real_smul]
  exact inv_mul_cancel₀ p

lemma beat (h : Ev (y ∈ bank t.r)) :
    ordinary.Dom (pd 1 c.song y - 1) (t.r ^ 40) := by
  have d := c.excursion (fun _ a => ((c.song_low a).pd 1 (by decide)).drift) h
  evrw [c.beat_zero] at d
  dominance only [d, t.margin.pos, t.small, c.good.col_dom 1]

lemma song_high (h : Ev (y ∈ bank t.r)) :
    K.g.Drift ⊤ c.song y (fun _ => meter) meter⁻¹ := by
  have e := c.around h
  have g : K.g.Drift ⊤ t.lamp.Φ (c.w.event y) (fun _ => meter) meter⁻¹ :=
    .of_pd_top (UCAt.of_ev (t.lamp.bright.smooth _ e)) fun i =>
      ((t.lamp.bright.high _ e).apply i).mono (by dominance only [unit_meter])
  have a := g.comp (c.good.event_fits (t.bounded h) fit_meter)
  exact (a.map (c.pitching _)).mono (by dominance only [c.pitch_mag])

/-! ### Slab normalization -/

/-- Mild sectors are high. -/
lemma mild_high (h : MildSide c.w) : c.High := by
  simp only [MildSide, Opt.Mild.threshold, H_eq] at h
  exact lt_of_le_of_lt (by dominance only [c.depth, h]) t.gradient_lo

open Classical in
/-- Cost of longitudinal coefficient derivatives. -/
def speed [Cur] : ℝ := if MildSide c.w then meter ^ 8 else fast

omit [Ground] in
lemma paid : K.Bd funds c.speed := by
  unfold speed
  split_ifs
  · unfold meter
    simp only [Region.mesh, Region.base]
    dominance
  · simp only [fast, Tip.B, H_eq]
    dominance

omit [Ground] in
lemma rate : Ev (meter ^ 8 ≤ c.speed) := by
  unfold speed
  split_ifs
  · exact Ev.all le_rfl
  · simp only [meter, fast, Tip.B, H_eq, Region.mesh, Region.base]
    dominance

private lemma freq' : K.Mag t.m (t.a.M * c.pitch) := by
  dominance only [t.freq, c.pitch_mag]

/-- Scales for transmission, including the phase normalization. -/
def s : Scales where
  K := K
  r := t.r
  β := t.r ^ 410
  R := meter
  S := c.speed
  M := t.a.M * c.pitch
  r_mag := t.margin.mag
  r_small := t.small
  sizes := by
    change Ev (0 < t.r ∧ t.r ^ 500 ≤ t.r ^ 410 ∧ t.r ^ 410 ≤ t.r ^ 200 ∧ _)
    simp only [Ev.and_iff]
    refine ⟨t.margin.pos, ?_, ?_, ?_, c.rate, ?_⟩
    · dominance only [t.margin.pos, t.small]
    · dominance only [t.margin.pos, t.small]
    · unfold meter; dominance only [(I).mesh_pos]
    · unfold meter
      dominance only [c.freq', t.m_lo, (I).mesh_pos]
  R_big := by unfold meter; dominance only [(I).mesh_pos]
  S_mod := by dominance only [c.paid]
  M_mod := by dominance only [c.freq']

lemma freq : K.Mag t.m c.s.M := c.freq'

lemma aperture :
    ordinary.Dom (t.r ^ 1000) c.s.β ∧ ordinary.Dom (t.r ^ 1000) (c.s.β ^ 2) := by
  have h : Ev (t.r ^ 500 ≤ c.s.β) := c.s.sizes.mono (fun e => e.2.1)
  constructor <;> dominance only [h, t.small, t.margin.pos]

end WideSector

/-! ## Slab boxes and rates -/

/-- Coordinate proximity. -/
def CloseTo (r : ℝ) (y Y : X 4) : Prop :=
  |Y 0 - y 0| ≤ 0.0001 ∧ ‖X.tail Y - X.tail y‖ ≤ r ^ 130

namespace Slab.Scales

omit [Epoch]
variable (s : Scales)

lemma rate_compare {b : ℋ ℝ} (h : s.K.g.Dom b s.R)
    (i : Fin 4) : s.K.g.Dom b (s.cap 1 i) := by
  cases i using Fin.cases with
  | zero =>
    change s.K.g.Dom b s.S
    dominance only [s.huge, h]
  | succ _ => simpa only [Scales.cap, X.cons_succ, pow_one] using h

/-! Proximity of the wide and final chart coordinates transfers
between banks/boxes with room. -/

lemma front :
    Ev (∀ y ∈ s.big, ∀ Y, CloseTo s.r y Y → Y ∈ bank s.r) := by
  have d : Ev (s.r ^ 130 < s.w) := by unfold Scales.w; dominance only [s.r_small, s.pos_r]
  evt [d]
  intro y e Y h
  constructor
  · linarith only [e.1, h.1, abs_sub_abs_le_abs_sub (Y 0) (y 0)]
  · change _ ≤ 5*s.w
    linarith only [e.2, h.2, d, norm_sub_norm_le (X.tail Y) (X.tail y)]

lemma back :
    Ev (∀ Y ∈ hatch s.r, ∀ y, CloseTo s.r y Y → y ∈ s.box) := by
  have d : Ev (s.r ^ 102 + s.r ^ 130 < s.w) := by
    unfold w; vdom +npow [s.r_small, s.pos_r]
  evt [d]
  intro Y e y h
  constructor
  · have a := (abs_abs_sub_abs_le_abs_sub ..).trans h.1
    linarith only [e.1, (abs_le.mp a).1]
  · have a := (abs_norm_sub_norm_le ..).trans h.2
    linarith only [e.2, d, (abs_le.mp a).1]

lemma self_close : Ev (∀ y, CloseTo s.r y y) := by
  evt [s.pos_r] with p
  exact fun _ => ⟨by norm_num, by simpa using pow_nonneg p.le 130⟩

lemma branch : Ev (s.big ⊆ bank s.r) := by
  evt [s.front, s.self_close] with h d
  exact fun _ e => h _ e _ (d _)

lemma door : Ev (hatch s.r ⊆ s.box) := by
  evt [s.back, s.self_close] with h d
  exact fun _ e => h _ e _ (d _)

end Slab.Scales

/-! ## The spar for a sector -/

/-- Paired host bounds through the optical deck, as in Mildly. -/
def Plank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (y : ℋ (X 4)) (s : ℋ ℝ) : Prop :=
  ordinary.Sym 4 f y (fun _ => 1) s Opt.tang ∧
    K.g.Sym ⊤ f y (fun _ => loss) 1

/-- A change to wide coordinates. -/
structure Bend (f : ℋ (X 4 → X 4)) (y : ℋ (X 4)) : Prop where
  smooth : Ev (CAt ⊤ f y)
  time : Ev (∀ᶠ z in 𝓝 y, f z 1 = z 1)
  jacobian : Plank (jac f) y 1

namespace Bend

variable {f : ℋ (X 4 → X 4)} (h : Bend f y)
include h

lemma fits {r : ℋ ℝ} (m : K.g.Dom loss r) :
    K.g.Fits ⊤ f y (fun _ => r) (fun _ => r) := by
  apply Drift.fits (s := r⁻¹) _ (fun _ => by dominance)
  refine .of_pd_top (UCAt.of_ev h.smooth) fun i => Sym.pi fun j => ?_
  exact (((h.jacobian.2.apply j).apply i).cost (fun _ => m)).mono
    (by dominance only [one_loss, m])

end Bend

variable [Ground] [Ladder]

/-- Active zone: where we need control of the seed and defect.
In high sectors we stop early. -/
def WideSector.zone (c : WideSector t) [Cur] : Set (X 4) :=
  {y | y ∈ c.s.big ∧ (c.High → y 0 < -0.12)}

/-- Final chart and operator hypotheses for solving in a sector, possibly
via a window (only if high).

`P`: coefficients used to navigate the sector by smooth WKB.
`Q`: actual. `B`: comparison (regular).
On the active zone we have P = Q. P = B near bottom and also for
large depth exponent; generally P - B has a large depth gain.
-/
structure Spar (c : WideSector t) where
  F : ℋ Map
  turn : ℋ (X 4 → X 4)
  P : ℋ (Pair k.Idx)
  Q : ℋ (Pair k.Idx)
  B : ℋ (Pair k.Idx)
  via : Ev (F.event = c.w.event ∘ turn)
  close : Ev (∀ y ∈ c.s.big, CloseTo t.r y (turn y))
  reaches : Ev (∀ y ∈ hatch t.r, c.w.event y ∈ F.event '' c.s.box)
  bend (y : ℋ (X 4)) (h : Ev (y ∈ c.zone)) : Bend turn y
  straight : ¬ c.High → Ev (turn = id)
  inverse (y : ℋ (X 4)) (h : Ev (y ∈ c.s.big)) :
    K.Tame (F.event y) (c.q + funds) 0 F.coord

  host (y : ℋ (X 4)) (h : Ev (y ∈ c.s.big)) : Coeffs c.s P y
  mode : Ev (Q = P) ∨ Nonempty (Bridge c.s P Q t.m funds) ∧ c.High
  presents : Ev (∀ y ∈ c.s.big, Presents Q (.ofTwin (t.op .act)) F c.w.z y)
  lower : Ev (∀ y ∈ c.zone, Q y = P y ∧ Presents B (.ofTwin (t.op .reg)) F c.w.z y)
  cold : Ev (∀ y ∈ c.s.big, y 0 < -0.12 ∨ 1.2*p ≤ c.q → P y = B y)
  difference (y : ℋ (X 4)) (h : Ev (y ∈ c.s.big)) :
    K.g.Sym ⊤ (P - B) y (c.s.cap 1) (c.w.d ^ ((root:ℝ) - 160))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
