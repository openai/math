module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Fitting a door to the final cylinder

We reduce the join to stability of *weak* doors (agreement of Cauchy
data only), at a fixed normalized pattern. See Ak1 and Ak3.

* `Seam`: metric and seam geometry using a given aperture.
* `Ready`: metric works for seating the caps, as it is vacuum far enough.
* From vessels, obtain ready seams, returning to the anchor modulo scaling.
* Assuming `Stability` of weak doors, scale back and recolor. Thus there is an
  actual geometric overlap even in the final units. No uniformity needed in
  the width of this overlap.
* Prove stability, splicing past data, then applying quiet stability
  to both legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
namespace Attach.Door
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Real Coord Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

abbrev Metric4 := V 4 → Mat 4 4

structure Seam (n : ℕ) (g : Metric4) (P : Pattern) (r : Section) (a : ℝ) : Prop where
  order : 100 ≤ n
  good : P.Good
  width : a ∈ Ico 0 0.0001
  band : InBand r
  section_cd (x) : x ≠ 0 → ContDiffAt ℝ n (r ∘ angle) x
  sliced (x) : x ∈ X → Sliced (g x)
  cd (x) : x ∈ X → ContDiffAt ℝ n g x
  up : P.Upright g

/-- Vacuum reaches (a) a cone, comfortably including the past seam,
(b) the desired part of the future seam. -/
structure Ready (n : ℕ) (g : Metric4) (P : Pattern) (r : Section) (a : ℝ) : Prop
    extends Seam n g P r a where
  vac {x} : x 0 < rad (sp x) → rad x < 5 * P.D → ricci g x = 0
  plus {y : V 3} : rad y ≤ 2 * P.D → 0 ≤ P.alpha r a y →
    ∀ᶠ x in 𝓝 (tx (P.plus y) y), ricci g x = 0

/-- Limit of ready seams. Both the geometry and section converge;
we have already put the pattern in fixed units. -/
structure Return (n : ℕ) (g : Metric4) (P : Pattern) (r : Section) (a : ℝ)
    (G : ℕ → Metric4) (R : ℕ → Section) : Prop
    extends Seam n g P r a where
  ready : ∀ᶠ i in atTop, Ready n (G i) P (R i) a
  conv : TendsCOn n atTop G g X
  sections (x) : x ≠ 0 → TendsCAt n atTop (fun i => R i ∘ angle) (r ∘ angle) x

/-- Killing witnesses on balls (all units), as in `Wards`. -/
def Rim (g : Metric4) : Prop :=
  ∀ (c q : ℝ) (y : V 3), 0 < c → |q| ≤ 0.001 → rad y = 0.125 →
    WBall (fun x => g (c • x)) (tx q y) 0.001

/-- Weak doors persist under return. We allow a loss in agreement
radius and differentiability, not in aperture. -/
def Stability : Prop :=
  ∀ {k : ℕ}, 100 ≤ k → ∀ {g P r a G R}, Return (k + 200) g P r a G R →
    P.D = 1 / 12 → Rim g → ∀ {d}, Weak (k + 200 : ℕ) g P d r a (2 * P.D) →
      ∀ᶠ i in atTop, ∃ d, Weak k (G i) P d (R i) a P.D

private lemma nat_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

variable {n k : ℕ} {g : Metric4} {P : Pattern} {r : Section} {a c : ℝ}
variable {x : V 4} {y : V 3}

/-! ## Change of units -/

private lemma scale_cancel (P : Pattern) (hc : 0 < c) : (P.scale c⁻¹).scale c = P := by
  simp [Pattern.scale, hc.ne']

private lemma smul_X (hc : 0 < c) (hx : x ∈ X) : c • x ∈ X := smul_ne_zero hc.ne' hx

lemma Seam.zoom (hc : 0 < c) (h : Seam n g (P.scale c) r a) :
    Seam n (fun x => g (c • x)) P r a :=
  { h with
    good := by
      have he : (P.scale c).scale c⁻¹ = P := by simpa using scale_cancel P (inv_pos.mpr hc)
      exact he ▸ h.good.scale (inv_pos.mpr hc)
    sliced := fun _ hx => h.sliced _ (smul_X hc hx)
    cd := fun x hx =>
      (h.cd _ (smul_X hc hx)).comp x (contDiffAt_id.const_smul c)
    up := (P.scale_upright g hc).mp h.up }

lemma Ready.zoom (hc : 0 < c) (h : Ready n g (P.scale c) r a) :
    Ready n (fun x => g (c • x)) P r a where
  toSeam := h.toSeam.zoom hc
  vac hx hx' := by
    rw [ricci_comp_smul, h.vac, smul_zero]
    · rw [sp_smul, rad_smul, abs_of_pos hc]
      exact mul_lt_mul_of_pos_left hx hc
    · rw [Pattern.scale_D, mul_left_comm, rad_smul, abs_of_pos hc]
      exact mul_lt_mul_of_pos_left hx' hc
  plus {y} hy hα := by
    have hrad : rad (c • y) ≤ 2 * (P.scale c).D := by
      rw [Pattern.scale_D, mul_left_comm, rad_smul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hy hc.le
    have hv := h.plus hrad (by rwa [P.scale_alpha hc])
    rw [P.scale_plus hc, tx_smul] at hv
    filter_upwards [(continuous_const_smul c).continuousAt.eventually hv] with x hx
    rw [ricci_comp_smul, hx, smul_zero]

variable {G : ℕ → Metric4} {R : ℕ → Section}

lemma Return.zoom (hc : 0 < c) (h : Return n g (P.scale c) r a G R) :
    Return n (fun x => g (c • x)) P r a (fun i x => G i (c • x)) R where
  toSeam := h.toSeam.zoom hc
  ready := h.ready.mono fun _ hi => hi.zoom hc
  sections := h.sections
  conv _ hx := (contDiffAt_id.const_smul c).tendsCAt.andThen (h.conv _ (smul_X hc hx))

lemma Rim.zoom (hc : 0 < c) (h : Rim g) : Rim (fun x => g (c • x)) := by
  intro r q y hr hq hy
  simpa only [mul_smul] using h (c * r) q y (mul_pos hc hr) hq hy

def Legs.scale (c : ℝ) (d : Legs) : Legs :=
  ⟨c * d.m, c * d.R, d.plus.zoom c⁻¹, d.minus.zoom c⁻¹⟩

private lemma rad_inv_le (hc : 0 < c) {b : ℝ} : rad (c⁻¹ • y) ≤ b ↔ rad y ≤ c * b := by
  rw [rad_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]

private lemma le_rad_inv (hc : 0 < c) {b : ℝ} : b ≤ rad (c⁻¹ • y) ↔ c * b ≤ rad y := by
  rw [rad_smul, abs_of_pos (inv_pos.mpr hc), le_inv_mul_iff₀ hc]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.flipK_zoom (d : Data) (c : ℝ) :
    (d.zoom c).flipK = d.flipK.zoom c := by
  funext x
  simp only [Data.zoom, Data.flipK, Data.h, Data.k, smul_neg]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.schwarzschild_zoom_of_pos (hc : 0 < c) (m : ℝ) :
    (Data.schwarzschild m).zoom c = Data.schwarzschild (c⁻¹ * m) := by
  funext x
  simp only [Data.zoom, Data.h, Data.k, Data.schwarzschild, rad_smul,
    abs_of_pos hc, smul_zero]
  rw [mul_left_comm 2 c, inv_mul_eq_div, div_div]

private lemma zoom_congr {d d' : Data} (h : d (c • y) = d' (c • y)) :
    d.zoom c y = d'.zoom c y := by
  simp only [Data.zoom, Data.h, Data.k, h]

variable {d : Legs} {D : ℝ}

lemma Common.scale (h : Common P d) (hc : 0 < c) :
    Common (P.scale c) (d.scale c) where
  mass := mul_pos hc h.mass
  room := by
    rw [P.scale_D, mul_left_comm]
    exact mul_lt_mul_of_pos_left h.room hc
  join y hy := by
    rw [P.scale_D, mul_left_comm, ← le_rad_inv hc] at hy
    change d.plus.zoom _ y = (d.minus.zoom _).flipK y
    rw [Data.flipK_zoom]
    exact zoom_congr (h.join _ hy)
  static y hy := by
    change (c * d.R) / 2 ≤ _ at hy
    rw [mul_div_assoc, ← le_rad_inv hc] at hy
    have eq := zoom_congr (h.static _ hy)
    rwa [Data.schwarzschild_zoom_of_pos (inv_pos.mpr hc), inv_inv] at eq

private lemma scale_alpha (hc : 0 < c) :
    (P.scale c).alpha r a = fun y => P.alpha r a (c⁻¹ • y) :=
  funext fun y => by rw [← P.scale_alpha hc, smul_inv_smul₀ hc.ne']

private lemma scale_agree [SecondAPI] {g' : Metric4} {d : Data}
    (hc : 0 < c) (hg : ∀ x, g' (c • x) = g x)
    (h : d =ᶠ[𝓝 (c⁻¹ • y)] sliceData g 0) :
    d.zoom c⁻¹ =ᶠ[𝓝 y] sliceData g' 0 := by
  have eq : g' = fun x => g (c⁻¹ • x) := funext fun x => by rw [← hg, smul_inv_smul₀ hc.ne']
  rw [eq, sliceData_comp_smul, mul_zero]
  exact ((continuous_const_smul c⁻¹).continuousAt.eventually h).mono fun _ hy => zoom_congr hy

lemma Weak.scale [SecondAPI] [Quiet.Zoom] (hn : 3 ≤ n) (hc : 0 < c)
    (w : Weak n (fun x => g (c • x)) P d r a D) :
    Weak n g (P.scale c) (d.scale c) r a (c * D) where
  toCommon := w.toCommon.scale hc
  past := by
    obtain ⟨_, _, _, leg⟩ := w.past
    exact Quiet.Zoom.past leg (by exact_mod_cast hn) (nat_le n) hc
  future := by
    obtain ⟨_, _, _, leg⟩ := w.future
    rw [scale_alpha hc]
    exact Quiet.Zoom.future leg (by exact_mod_cast hn) (nat_le n) hc
  minus _ hy := scale_agree hc (P.scale_minusMetric g hc) (w.minus _ ((rad_inv_le hc).mpr hy))
  plus y hy hα := by
    rw [scale_alpha hc] at hα
    exact scale_agree hc (P.scale_plusMetric g hc) (w.plus _ ((rad_inv_le hc).mpr hy) hα)

lemma Stability.perturb [SecondAPI] [Quiet.Zoom] (stab : Stability)
    (hk : 100 ≤ k) (h : Return (k + 200) g P r a G R) (hw : Rim g)
    (w : Weak (k + 200 : ℕ) g P d r a (2 * P.D)) :
    ∀ᶠ i in atTop, ∃ d, Weak k (G i) P d (R i) a P.D := by
  let c := 12 * P.D
  have hD := h.good.D_pos
  have hc : 0 < c := mul_pos (by norm_num) hD
  let Q := P.scale c⁻¹
  have eq : Q.scale c = P := scale_cancel P hc
  have hQ : Q.D = 1 / 12 := by
    rw [Pattern.scale_D]
    unfold c
    field_simp
  have h' := Return.zoom (P := Q) hc (by rwa [eq] : Return _ g _ r a G R)
  have w' : Weak (k + 200 : ℕ) (fun x => g (c • x)) Q (d.scale c⁻¹) r a (2 * Q.D) := by
    rw [Pattern.scale_D, mul_left_comm]
    apply Weak.scale (by omega) (inv_pos.mpr hc)
    simpa only [smul_inv_smul₀ hc.ne'] using w
  refine (stab hk h' hQ (hw.zoom hc) w').mono fun i ⟨d, hi⟩ => ⟨d.scale c, ?_⟩
  rw [← eq, Q.scale_D]
  exact hi.scale (by omega) hc

/-! ## Slicing -/

/-- Slicewise consequences of the ambient vacuum equation at one point. -/
structure Law (n : ℕ) (g : Metric4) (x : V 4) : Prop where
  metric : IsMetricAt n g x
  sliced : Sliced (g x)
  ricci : Coord.ricci g x = 0

namespace Law

lemma make (cd : ContDiffAt ℝ n g x) (s : ∀ᶠ x in 𝓝 x, Sliced (g x))
    (v : Coord.ricci g x = 0) : Law n g x :=
  ⟨⟨cd, s.mono (fun _ hs => hs.isSymm), s.self_of_nhds.det_ne⟩, s.self_of_nhds, v⟩

lemma vac [SecondAPI] (h : Law n g (tx 0 y)) (hn : 2 ≤ n) :
    (sliceData g 0).VacAt y :=
  vacAt_sliceData (h.metric.of_le (by exact_mod_cast hn)) h.sliced h.ricci

lemma transfer [SecondAPI] (h : Law n g (tx 0 y)) (hn : 2 ≤ n) (hk : k < n)
    {d : Data} (he : d =ᶠ[𝓝 y] sliceData g 0) :
    ContDiffAt ℝ k d y ∧ d.VacAt y :=
  ⟨(contDiffAt_sliceData (k := k) (h.metric.of_le (by exact_mod_cast hk))
      h.sliced).congr_of_eventuallyEq he,
    (h.vac hn).congr he⟩

lemma cap {c : Cartan.Cap} (h : c.Vacuum n x) (hΩ : c.Ω x ≠ 0) :
    Law n c.physical x := by
  refine make (((h.cd_Ω.inv hΩ).pow 2).smul h.cd_g) ?_ (h.ricci.self_of_nhds hΩ)
  filter_upwards [h.sliced, h.cd_Ω.continuousAt.eventually_ne hΩ] with y hs hy
  exact hs.smul (sq_pos_of_ne_zero (inv_ne_zero hy))

lemma iso [Static.API] {m} (hx : |m| / 2 < rad (sp x)) : Law n (Static.iso m) x :=
  let i := Static.API.isoFacts hx
  ⟨i.metric.of_le (nat_le _), i.sliced, i.ricci⟩

lemma move [CurvatureAPI] {f : V 4 → V 4}
    (hf : ContDiff ℝ ∞ f) (hd : (jacmat f x).det ≠ 0)
    (h : Law n g (f x)) (hn : 2 ≤ n)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (pullback f g y)) :
    Law n (pullback f g) x := by
  have le : (n : ℕ∞ω) + 1 ≤ ∞ := by simp
  apply make (contDiffAt_pullback h.metric.contDiffAt (hf.of_le le).contDiffAt) hs
  rw [(h.metric.of_le (by exact_mod_cast hn)).ricci_pullback (hf.of_le (by decide)).contDiffAt hd,
    pullback, h.ricci, zero_pull]

end Law

/-! ### The global datum on the minus leg -/

lemma Weak.minus_info [SecondAPI] [Static.API]
    (w : Weak n g P d r a D) (hn : 2 ≤ n) (hk : k < n) (y) :
    ContDiffAt ℝ k d.minus y ∧ d.minus.VacAt y := by
  obtain ⟨c, K, v, leg⟩ := w.past
  have pos := leg.toLeg.radius_pos
  rcases le_or_gt (rad y) d.R with hy|hy
  · have hm : tx 0 y ∈ K := leg.bottom.mpr (by linarith only [pos, hy])
    have he := leg.inner hm hy
    apply (Law.cap ((leg.vacuum hm).self_of_nhds)
      (by rw [he.self_of_nhds.1]; exact one_ne_zero)).transfer hn hk
    exact he.mono fun _ hz => hz.2.symm
  · have hr {y : V 3} (h : d.R < rad y) : |d.m| / 2 < rad (sp (tx 0 y)) := by
      rw [sp_tx, abs_of_pos w.mass]
      linarith only [w.mass, leg.radius, h]
    apply (Law.iso (hr hy)).transfer hn hk
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    rw [w.static _ ((half_le_self pos.le).trans hz.le)]
    simpa only [tx_zero, sp_tx] using (Static.API.isoFacts (hr hz)).sliceData.symm

namespace Seam
variable (h : Seam n g P r a)
include h

lemma cont (x) (hx : x ∈ X) : ContinuousAt g x := (h.cd x hx).continuousAt

lemma plus_sliced (y) : ∀ᶠ x in 𝓝 (tx 0 y), Sliced (P.plusMetric g x) :=
  h.up.sliced_plus h.good h.sliced h.cont y

lemma minus_sliced (y) : ∀ᶠ x in 𝓝 (tx 0 y), Sliced (P.minusMetric g x) :=
  h.up.sliced_minus h.good h.sliced h.cont y

lemma metric (hx : x ∈ X) : IsMetricAt n g x :=
  ⟨h.cd x hx,
    (isOpen_X.eventually_mem hx).mono fun _ hu => (h.sliced _ hu).isSymm,
    (h.sliced _ hx).det_ne⟩

lemma two : 2 ≤ n := le_trans (by decide) h.order

lemma law_at (hx : x ∈ X) (v : ricci g x = 0) : Law n g x :=
  ⟨h.metric hx, h.sliced x hx, v⟩

lemma law_chart [CurvatureAPI] {f : V 4 → V 4}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, (jacmat f x).det ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, Sliced (pullback f g z)) (hx : f x ∈ X)
    (hv : ∀ᶠ z in 𝓝 (f x), ricci g z = 0) :
    ∀ᶠ z in 𝓝 x, Law n (pullback f g) z := by
  have hc := hf.continuous.continuousAt (x := x)
  filter_upwards [hc.eventually (isOpen_X.eventually_mem hx), hc.eventually hv,
    eventually_eventually_nhds.mpr hs] with z hz hv hs
  exact (h.law_at hz hv).move hf (hd z) h.two hs

end Seam

private lemma minus_lt (gp : P.Good) (y : V 3) : P.minus y < rad y := by
  rcases le_or_gt (rad y) P.B with hy|hy
  · exact (gp.minus_neg hy).trans_le (rad_nonneg _)
  · exact (gp.minus_le_plus y).trans_lt ((gp.plus_le y).trans_lt (gp.Q_lt_B.trans hy))

namespace Ready
variable (h : Ready n g P r a)
include h

lemma minus_law [CurvatureAPI] (hy : rad y ≤ 2 * P.D) :
    ∀ᶠ x in 𝓝 (tx 0 y), Law n (P.minusMetric g) x := by
  apply h.law_chart h.good.cd_minusChart h.good.det_minus (h.minus_sliced y)
  · rw [P.minus_bottom]
    exact h.good.minus_ne y
  rw [P.minus_bottom]
  let p := tx (P.minus y) y
  have ht : p 0 < rad (sp p) := by simpa [p] using minus_lt h.good y
  have hr : rad p < 5 * P.D := (h.good.minus_rad y).trans_lt (by
    unfold Pattern.D at *
    linarith only [h.good.B_pos, hy])
  filter_upwards [(continuous_apply 0).continuousAt.eventually_lt
    (continuous_rad.comp continuous_sp).continuousAt ht,
    continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with x hx hxr
  exact h.vac hx hxr

lemma plus_law [CurvatureAPI] (hy : rad y ≤ 2 * P.D) (hα : 0 ≤ P.alpha r a y) :
    ∀ᶠ x in 𝓝 (tx 0 y), Law n (P.plusMetric g) x := by
  apply h.law_chart h.good.cd_plusChart h.good.det_plus (h.plus_sliced y)
  · rw [P.plus_bottom]
    exact h.good.plus_ne y
  rw [P.plus_bottom]
  exact h.plus hy hα

/-! ### Recoloring from weak doors -/

open Quiet

private lemma room' (hd : Common P d) (hy : rad y ≤ P.D) :
    rad y ≤ 10 * d.R ∧ rad y < d.R := by
  constructor <;> linarith only [hy, h.good.D_pos, hd.room]

private lemma widen_y (hy : rad y ≤ P.D) : rad y ≤ 2 * P.D := by
  linarith only [hy, h.good.D_pos]

lemma past [CurvatureAPI] [Recolor] (w : Weak (k + 10 : ℕ) g P d r a P.D)
    (hk : 2 ≤ k) (hn : k + 10 ≤ n) :
    ∃ c K v, Past k d.m d.R d.minus c K v ∧ Aligned d.m d.R c ∧
      Matches {y | rad y ≤ P.D} (P.minusMetric g) c := by
  obtain ⟨_, _, _, leg⟩ := w.past
  push_cast at leg
  apply Recolor.past (by exact_mod_cast hk) (nat_le k) leg
  apply Chamber.of_le (k := n) _ (by exact_mod_cast hn)
  exact {
    compact := isCompact_rad_le _
    inner := fun hy =>
      let t := h.room' w.toCommon hy
      ⟨leg.bottom.mpr t.1, t.2⟩
    vacuum := fun hy =>
      (h.minus_law (h.widen_y hy)).mono fun _ h => ⟨h.metric.contDiffAt, h.sliced, h.ricci⟩
    data := fun hy => (w.minus _ hy).symm
  }

lemma future [CurvatureAPI] [Recolor] (w : Weak (k + 10 : ℕ) g P d r a P.D)
    (hk : 2 ≤ k) (hn : k + 10 ≤ n) :
    ∃ c K v, Future k d.m d.R d.plus (P.alpha r a) a c K v ∧ Aligned d.m d.R c ∧
      Matches {y | rad y ≤ P.D ∧ 0 ≤ P.alpha r a y} (P.plusMetric g) c := by
  obtain ⟨_, _, _, leg⟩ := w.future
  push_cast at leg
  apply Recolor.future (by exact_mod_cast hk) (nat_le k) leg
  apply Chamber.of_le (k := n) _ (by exact_mod_cast hn)
  exact {
    compact := (isCompact_rad_le _).inter_right (h.good.closed_alpha
      (fun _ hx => (h.section_cd _ hx).continuousAt) h.band a)
    inner := fun hy =>
      let t := h.room' w.toCommon hy.1
      ⟨leg.bottom.mpr ⟨t.1, hy.2⟩, t.2⟩
    vacuum := fun hy =>
      (h.plus_law (h.widen_y hy.1) hy.2).mono fun _ h => ⟨h.metric.contDiffAt, h.sliced, h.ricci⟩
    data := fun hy => (w.plus _ hy.1 hy.2).symm
  }

end Ready

/-! ## Returning vessels -/
section Vessels

variable [Target]

section
variable [Setup] [Front]

/-- Through zero aperture on the horizon in the round case;
through the full band in the crease case. -/
def aperture := if Setup.z.crease then Front.a else 0

def finalP (v : Vessel) := Front.P.scale v.c

def sectionR (v : Vessel) : Section :=
  if Setup.z.crease then Front.r else (finalP v).sectionAt v.H

end

private abbrev N := doorOrder + 10 + 200

private lemma d_lo : 100 ≤ doorOrder := by unfold doorOrder; omega
private lemma n_lo : 100 ≤ N := d_lo.trans (by unfold N; omega)
private lemma n_hi : N ≤ vesselOrder := by
  unfold N doorOrder vesselOrder
  omega

variable [Setup] [ECore] [Front]

private structure Fits (v : Vessel) : Prop where
  scale : 0 < v.c
  high : exp 200 < (finalP v).u
  reach : 10 * (finalP v).D < v.L
  ready : Ready N (met v.g) (finalP v) (sectionR v) aperture

structure Packet (w : ℕ → Vessel) (k : ℕ) : Prop where
  good : Good Setup.anchor.g
  ward : Wards Setup.anchor.g
  order : vesselOrder ≤ k
  front : FrontValid k (met Setup.anchor.g)
  sends : Sends w
  ready : ∀ᶠ i in atTop, (w i).Ready
  horizon : Setup.z.crease = false →
    ∃ H, SendsH w H ∧ ∀ x, rad x = 1 → Front.r x = Front.P.sectionAt H x

namespace Packet

variable {w : ℕ → Vessel} (p : Packet w k)
include p

private lemma aperture_le : aperture ≤ Front.a := by
  unfold aperture
  split
  · exact le_rfl
  exact p.front.anchor.width.1.le

private lemma width : aperture ∈ Ico 0 0.0001 := by
  refine ⟨?_, p.aperture_le.trans_lt p.front.anchor.width.2⟩
  unfold aperture
  split
  · exact p.front.anchor.width.1.le
  exact le_rfl

private lemma initial :
    Seam N (met Setup.anchor.g) Front.P Front.r aperture where
  order := n_lo
  good := p.front.anchor.good
  width := p.width
  band := p.front.inBand
  section_cd x hx := (p.front.cd x hx).of_le (by exact_mod_cast n_hi.trans p.order)
  sliced := p.good
  cd x hx := (p.sends.conv x hx).contDiffAt.of_le (by exact_mod_cast n_hi)
  up := p.front.anchor.upright

private lemma initial_weak :
    ∃ d, Weak N (met Setup.anchor.g) Front.P d Front.r aperture (2 * Front.P.D) := by
  obtain ⟨d, h⟩ := p.front.anchor.legs
  exact ⟨d, (h.narrow p.width.1 p.aperture_le).of_le (by exact_mod_cast n_hi.trans p.order)⟩

private lemma pos : ∀ᶠ i in atTop, 0 < (w i).c :=
  p.sends.scale.eventually (eventually_gt_atTop 0)

private lemma upright : ∀ᶠ i in atTop, (finalP (w i)).Upright (met (w i).g) := by
  have q := p.initial
  have e := q.up.eventually q.good q.sliced ((p.ready.and p.pos).mono fun _ h _ hx =>
    h.1.base.good _ (smul_X h.2 hx)) p.sends.conv
  exact (p.pos.and e).mono fun _ h => (Front.P.scale_upright _ h.1).mpr h.2

private lemma sections (x) (hx : x ≠ 0) :
    TendsCAt N atTop (fun i => sectionR (w i) ∘ angle) (Front.r ∘ angle) x := by
  cases b : Setup.z.crease with
  | true =>
    simp only [sectionR, b, ↓reduceIte]
    exact (p.initial.section_cd _ hx).tendsCAt
  | false =>
    obtain ⟨H, hh, eq⟩ := p.horizon b
    have hc : ContDiffAt ℝ N (fun y => (Front.P.T, angle y)) x :=
      contDiffAt_const.prodMk (contDiffAt_angle hx)
    apply (hc.tendsCAt.andThen
      ((hh _ (rad_angle x)).of_le (by exact_mod_cast n_hi))).congr
    · filter_upwards [tendsto_fst.eventually p.pos] with z hz
      simp [sectionR, b, Pattern.sectionAt, finalP, p.initial.good.scale_T hz, add_comm]
    · exact Eventually.of_forall fun y => by
        simpa [Pattern.sectionAt] using (eq _ (rad_angle y)).symm

variable {v : Vessel}

private lemma band (hv : v.Ready) : InBand (sectionR v) := by
  cases b : Setup.z.crease with
  | true => simpa [sectionR, b] using p.initial.band
  | false =>
    simp [sectionR, b]
    exact fun _ hx => ⟨(hv.bound hx).1, hv.below b _ _ hx⟩

private lemma cd (hv : v.Ready) (x) (hx : x ≠ 0) :
    ContDiffAt ℝ N (sectionR v ∘ angle) x := by
  cases b : Setup.z.crease with
  | true => simpa [sectionR, b] using p.initial.section_cd _ hx
  | false =>
    simp only [sectionR, b, Bool.false_eq_true, ↓reduceIte]
    change ContDiffAt ℝ N (v.H.r ∘ (fun y => ((finalP v).T, angle y))) x
    have hc : ContDiffAt ℝ N (fun y => ((finalP v).T, angle y)) x :=
      contDiffAt_const.prodMk (contDiffAt_angle hx)
    exact ((hv.reg.cd trivial (rad_angle x)).of_le (by exact_mod_cast n_hi)).comp x hc

private lemma cut (hv : v.Ready) (x) (hx : rad x = 1) :
    sectionR v x + aperture / 2 ≤ v.H.r ((finalP v).T, x) := by
  cases b : Setup.z.crease with
  | true =>
    rw [hv.stop b, wide]
    linarith only [(p.band hv _ hx).2, p.width.2]
  | false => simp [sectionR, aperture, b, Pattern.sectionAt]

omit p [Front] in
private lemma point (hv : v.Ready) (hx : x ∈ domI)
    (hg : v.H.gap (toE x) ≤ 0) (hr : rad x ≤ v.L) :
    ∀ᶠ y in 𝓝 x, ricci (met v.g) y = 0 := by
  rw [← ofE_toE hx]
  exact hv.vac hg (by rwa [ofE_toE hx])

omit p [Front] in
private lemma cone (hv : v.Ready) (hx : x 0 < rad (sp x)) (hr : rad x ≤ v.L) :
    ricci (met v.g) x = 0 := by
  have hm : x ∈ domI := by
    by_cases hs : sp x = 0
    · rw [hs, rad_zero] at hx
      exact Or.inr hx
    exact Or.inl hs
  have low : rad (sp (toE x)) < 0.126 := by
    by_contra! high
    have ht : ofE (toE x) 0 = exp (toE x 0) := by rw [Pattern.ofE_eq high, tx_zero]
    have hs := Pattern.rad_sp_ofE high
    rw [ofE_toE hm] at ht hs
    exact hx.asymm (hs.trans_eq ht.symm)
  exact (point hv hm
    (sub_nonpos.mpr ((low.trans (by norm_num)).trans (hv.bound (rad_angle _)).1).le)
    hr).self_of_nhds

private lemma finish_ready (hv : v.Ready) (hc : 0 < v.c)
    (hl : 10 * (finalP v).D < v.L) (up : (finalP v).Upright (met v.g)) :
    Ready N (met v.g) (finalP v) (sectionR v) aperture := by
  have gp : (finalP v).Good := p.initial.good.scale hc
  refine {
    order := n_lo
    good := gp
    width := p.width
    band := p.band hv
    section_cd := p.cd hv
    sliced := hv.base.good
    cd := fun _ hx => (hv.cd hx).of_le (by exact_mod_cast n_hi)
    up := up
    vac := fun hx hr => cone hv hx (by linarith only [hr, hl, gp.D_pos])
    plus := ?_
  }
  intro y hy hα
  apply point hv ((finalP v).plus_mem (Pattern.alpha_ne p.width.2.le hα))
  · exact gp.under p.width.2.le (fun _ _ hx => (hv.bound hx).1) (p.cut hv) hα
  exact (gp.plus_rad y).trans (by
    unfold Pattern.D at *
    linarith only [hy, hl, gp.B_pos])

private lemma fits : ∀ᶠ i in atTop, Fits (w i) := by
  have hh := p.sends.scale.eventually (eventually_gt_atTop (exp 200 / Front.P.u))
  have hm := p.sends.ratio.eventually (eventually_gt_atTop (10 * Front.P.D))
  filter_upwards [p.ready, p.pos, p.upright, hh, hm] with i hv hc up hi hl
  have reach : 10 * (finalP (w i)).D < (w i).L := by
    rw [finalP, Pattern.scale_D, mul_left_comm, ← lt_div_iff₀' hc]
    exact hl
  exact ⟨hc, (div_lt_iff₀ p.initial.good.pos).mp hi, reach, p.finish_ready hv hc reach up⟩

private lemma send :
    Return N (met Setup.anchor.g) Front.P Front.r aperture
      (fun i x => met (w i).g ((w i).c • x)) (sectionR ∘ w) where
  toSeam := p.initial
  ready := p.fits.mono fun _ f => f.ready.zoom f.scale
  conv x hx := (p.sends.conv x hx).of_le (by exact_mod_cast n_hi)
  sections := p.sections

variable [SecondAPI] [Quiet.Zoom]

private lemma final_weak (stab : Stability) :
    ∀ᶠ i in atTop, ∃ d,
      Weak (doorOrder + 10 : ℕ) (met (w i).g) (finalP (w i)) d
        (sectionR (w i)) aperture (finalP (w i)).D := by
  obtain ⟨_, h⟩ := p.initial_weak
  have hn := d_lo
  filter_upwards [p.pos, stab.perturb (by omega) p.send p.ward.rim h] with i hc hw
  obtain ⟨d, hd⟩ := hw
  rw [finalP, Pattern.scale_D]
  exact ⟨_, hd.scale (by omega) hc⟩

variable [CurvatureAPI] [Static.API] [Quiet.Recolor]

private lemma portal (stab : Stability) :
    ∀ᶠ i in atTop,
      letI : Ship := ⟨w i⟩
      ∃ _ : Portal, PortalOK ∧ Portal.P = Front.P.scale (w i).c ∧
        (Setup.z.crease = true → Portal.r = Front.r ∧ Portal.a = Front.a) := by
  filter_upwards [p.fits, p.final_weak stab] with i f hw
  obtain ⟨d, hd⟩ := hw
  have hn : 2 ≤ doorOrder := le_trans (by decide) d_lo
  have hN : doorOrder + 10 ≤ N := Nat.le_add_right ..
  obtain ⟨cm, Km, v, past, am, mm⟩ := f.ready.past hd hn hN
  obtain ⟨cp, Kp, h, future, ap, mp⟩ := f.ready.future hd hn hN
  have info := hd.minus_info (by omega) (k := doorOrder) (by omega)
  let : Ship := ⟨w i⟩
  let port : Portal :=
    ⟨finalP (w i), d, sectionR (w i), aperture, cm, Km, v, cp, Kp, h⟩
  refine ⟨port, ?_, rfl, ?_⟩
  · refine {
      good := f.ready.good
      upright := f.ready.up
      inBand := f.ready.band
      cd := fun x hx => (f.ready.section_cd x hx).of_le
        (by exact_mod_cast (show doorOrder ≤ N by omega))
      width := p.width
      round := ?_
      crease := ?_
      high := f.high
      reach := f.reach
      common := hd.toCommon
      past := past
      future := future
      aligned_m := am
      aligned_p := ap
      matches_m := mm
      matches_p := mp
      minus := hd.minus
      plus := hd.plus
      vac := fun y => (info y).2
      cd_minus := contDiff_iff_contDiffAt.mpr fun y => (info y).1
    }
    · intro b
      change aperture = 0 ∧ sectionR (w i) = _
      simp [aperture, sectionR, RoundCase.branch]
      rfl
    · intro b
      change 0 < aperture
      simpa [aperture, CreaseCase.branch] using p.front.anchor.width.1
  · intro b
    change sectionR (w i) = _ ∧ aperture = _
    simp [sectionR, aperture, b]

end Packet
end Vessels

theorem Stability.api [SecondAPI] [CurvatureAPI] [Quiet.Zoom] [Static.API] [Quiet.Recolor]
    (stab : Stability) : API where
  join g ward _ hk front _ sends ready horizon :=
    (Packet.mk g ward hk front sends ready horizon).portal stab

/-! ## Stability of weak doors

At a fixed normalized pattern we splice the past Cauchy data using
the constraint solver. The witness is horizontal (the seam has returned
to the common time before reaching it). The future data then join this
splice *without* solving again: both seams are the same horizontal slice
in the overlap.
-/

abbrev pastData (P : Pattern) (g : Metric4) := (sliceData (P.minusMetric g) 0).flipK

abbrev futureData (P : Pattern) (g : Metric4) := sliceData (P.plusMetric g) 0

namespace Return
variable (h : Return n g P r a G R)
include h

private lemma chart {f : V 4 → V 4} (hf : ContDiff ℝ ∞ f) (hx : f x ∈ X) :
    TendsCAt n atTop (fun i => pullback f (G i)) (pullback f g) x := by
  have hf' := hf.contDiffAt (x := x)
  have u := (hf'.of_le (nat_le n)).tendsCAt.andThen (h.conv _ hx)
  have hn : (n : ℕ∞ω) + 1 ≤ ∞ := by simp
  exact (u.prodMk (hf'.jacmat hn).tendsCAt).post (contDiffAt_fst.pull contDiffAt_snd)

lemma past_tends (hk : k < n) (y : V 3) :
    TendsCAt k atTop (fun i => pastData P (G i)) (pastData P g) y := by
  have u := h.chart h.good.cd_minusChart (x := tx 0 y)
    (by rw [P.minus_bottom]; exact h.good.minus_ne y)
  exact ((u.of_le (by exact_mod_cast hk)).sliceData tendsto_const_nhds
    (h.minus_sliced y).self_of_nhds).data_flipK

lemma future_tends (hk : k < n) (y : V 3) :
    TendsCAt k atTop (fun i => futureData P (G i)) (futureData P g) y := by
  have u := h.chart h.good.cd_plusChart (x := tx 0 y)
    (by rw [P.plus_bottom]; exact h.good.plus_ne y)
  exact (u.of_le (by exact_mod_cast hk)).sliceData tendsto_const_nhds
    (h.plus_sliced y).self_of_nhds

private lemma marker (hy : y ≠ 0) :
    TendsCAt n atTop (fun i => P.alpha (R i) a) (P.alpha r a) y :=
  (h.good.tends_marker (nat_le n) hy (h.sections _ hy)).add tendsCAt_fixed

lemma band_perturbs (hd : Common P d) (hk : k ≤ n) :
    Quiet.BandPerturbation k d.R (P.alpha r a) a (fun i => P.alpha (R i) a) where
  converges hy _ := by
    have hn := Pattern.alpha_ne h.width.2.le hy
    filter_upwards [eventually_ne_nhds hn] with y hy
    exact (h.marker hy).of_le (by exact_mod_cast hk)
  below {x} hx := by
    by_cases hn : x = 0
    · subst x
      filter_upwards [tendsto_snd.eventually h.good.marker_small, tendsto_fst.eventually h.ready]
        with z hz hr
      unfold Pattern.alpha
      linarith only [hz _ hr.band, h.width.2]
    exact (h.marker hn).tendsto.eventually (gt_mem_nhds hx)
  above hx :=
    (h.marker (Pattern.alpha_ne h.width.2.le (h.width.1.trans hx.le))).tendsto.eventually
      (lt_mem_nhds hx)
  outer := h.ready.mono fun _ hr y hy => by
    have hb : P.B ≤ d.R := le_trans (by unfold Pattern.D; linarith only [h.good.B_pos]) hd.room.le
    unfold Pattern.alpha
    linarith only [h.good.marker_outer hr.band (hb.trans hy), h.width.2]

end Return

/-- A successful splice against the past leg. Use the orientation of the
cylinder: thus `z` is to be flipped for that leg and used directly in the
future leg outside the bend. -/
structure Graft (P : Pattern) (d : Legs) (g : Metric4) (z : Data) : Prop where
  vac (y : V 3) : z.VacAt y
  inner {y : V 3} : rad y < 1.05 * P.D → z y = pastData P g y
  outer {y : V 3} : 2 * P.D ≤ rad y → z y = d.minus.flipK y
  both {y : V 3} : 0.7 * P.D ≤ rad y → rad y < 1.05 * P.D → z y = futureData P g y

def plant (P : Pattern) (d : Legs) (g : Metric4) (z : Data) : Legs :=
  { d with
    plus := fun y => if rad y < 1.05 * P.D then futureData P g y else z y
    minus := z.flipK }

private lemma plant_plus (hy : rad y < 1.05 * P.D) (z) :
    (plant P d g z).plus y = futureData P g y := ite_eq_left hy

private lemma plant_germ (gp : P.Good) (hy : rad y ≤ P.D) (z) :
    (plant P d g z).plus =ᶠ[𝓝 y] futureData P g := by
  have hi : rad y < 1.05 * P.D := by linarith only [gp.D_pos, hy]
  exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hi)).mono fun _ hx => plant_plus hx z

namespace Graft
variable {z : Data} (p : Graft P d g z)
include p

lemma meet (hy : 0.7 * P.D ≤ rad y) : (plant P d g z).plus y = z y := by
  by_cases hi : rad y < 1.05 * P.D
  · exact (plant_plus hi z).trans (p.both hy hi).symm
  exact ite_eq_right hi

lemma shelf (hy : 2 * P.D ≤ rad y) : z.flipK y = d.minus y := by
  simpa only [Data.flipK_flipK] using Data.flipK_congr (p.outer hy)

lemma common (hd : Common P d) : Common P (plant P d g z) where
  mass := hd.mass
  room := hd.room
  join y hy := by
    change _ = z.flipK.flipK y
    rw [p.meet hy, Data.flipK_flipK]
  static y hy := by
    change d.R / 2 ≤ rad y at hy
    exact (p.shelf (by linarith only [hd.room, hy])).trans (hd.static _ hy)

lemma minus (gp : P.Good) (hy : rad y ≤ P.D) :
    z.flipK =ᶠ[𝓝 y] sliceData (P.minusMetric g) 0 := by
  have hi : rad y < 1.05 * P.D := by linarith only [gp.D_pos, hy]
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hi)] with x hx
  simpa only [pastData, Data.flipK_flipK] using Data.flipK_congr (p.inner hx)

lemma constraints [CurvatureAPI] [SecondAPI] (h : Ready n g P r a)
    (hα : 0 ≤ P.alpha r a y) :
    ∀ᶠ x in 𝓝 y, (plant P d g z).plus.VacAt x := by
  rcases le_or_gt (rad y) P.D with hy|hy
  · have hv := h.plus_law (hy.trans (by linarith only [h.good.D_pos])) hα
    have he := plant_germ (g := g) (d := d) h.good hy z
    filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually hv,
      eventually_eventually_nhds.mpr he] with x hv he
    exact (hv.vac h.two).congr he
  · have he : (plant P d g z).plus =ᶠ[𝓝 y] z :=
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hy)).mono fun _ hx =>
        p.meet (le_trans (by linarith only [h.good.D_pos]) hx.le)
    exact (eventually_eventually_nhds.mpr he).mono fun _ hx => (p.vac _).congr hx

end Graft

/-- Grafts whose effect converges on the whole reversed past leg. -/
structure GraftSeries (k : ℕ) (P : Pattern) (d : Legs) (G : ℕ → Metric4) (z : ℕ → Data) :
    Prop where
  graft : ∀ᶠ i in atTop, Graft P d (G i) (z i)
  tends (y : V 3) : TendsCAt k atTop z d.minus.flipK y

namespace GraftSeries
variable {z : ℕ → Data} (p : GraftSeries k P d G z)
include p

private lemma shelf (gp : P.Good) (hd : Common P d) (hy : rad y = d.R) :
    ∀ᶠ b in atTop ×ˢ 𝓝 y,
      (z b.1).flipK b.2 = d.minus b.2 ∧
      (plant P d (G b.1) (z b.1)).plus b.2 = d.plus b.2 := by
  have hl : 2 * P.D < rad y := by linarith only [gp.D_pos, hd.room, hy]
  filter_upwards [tendsto_fst.eventually p.graft, tendsto_snd.eventually
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hl))] with b g hb
  have ho : 0.7 * P.D ≤ rad b.2 := le_trans (by linarith only [gp.D_pos]) hb.le
  exact ⟨g.shelf hb.le, by rw [g.meet ho, g.outer hb.le, hd.join _ ho]⟩

lemma past (gp : P.Good) (hd : Common P d) (K) :
    Quiet.Perturbs k d.R d.minus K (fun i => (z i).flipK) (fun _ _ => True) where
  converges _ _ := Eventually.of_forall fun y => by simpa using (p.tends y).data_flipK
  shelf hy := (p.shelf gp hd hy).mono fun _ h => h.1
  constraints := p.graft.mono fun _ g _ _ _ => Eventually.of_forall fun _ => (g.vac _).flipK

lemma future [SecondAPI] [CurvatureAPI] (h : Return n g P r a G R) (hk : k < n)
    (w : Weak n g P d r a (2 * P.D)) {K} (hb : ∀ x, tx 0 x ∈ K → 0 ≤ P.alpha r a x) :
    Quiet.Perturbs k d.R d.plus K (fun i => (plant P d (G i) (z i)).plus)
      (fun i y => 0 ≤ P.alpha (R i) a y) where
  converges {x} hx _ := by
    by_cases hi : rad x ≤ P.D
    · have hl : rad x < 1.05 * P.D := by linarith only [h.good.D_pos, hi]
      have eq := w.plus x (by linarith only [h.good.D_pos, hi]) (hb x hx)
      filter_upwards [eventually_eventually_nhds.mpr eq,
        eventually_eventually_nhds.mpr (continuous_rad.continuousAt.eventually (gt_mem_nhds hl))]
        with y hey hy
      exact (h.future_tends hk y).congr
        ((tendsto_snd.eventually hy).mono fun _ hz => (plant_plus hz _).symm) (EventuallyEq.symm hey)
    have hl : 0.7 * P.D < rad x := by linarith only [h.good.D_pos, hi]
    filter_upwards [eventually_eventually_nhds.mpr
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hl))] with y hy
    exact (p.tends y).congr
      (((tendsto_fst.eventually p.graft).and (tendsto_snd.eventually hy)).mono fun _ hz =>
        (hz.1.meet hz.2.le).symm)
      (hy.mono fun _ hz => (w.join _ hz.le).symm)
  shelf hy := (p.shelf h.good w.toCommon hy).mono fun _ h => h.2
  constraints := (h.ready.and p.graft).mono fun _ u _ _ => u.2.constraints u.1

end GraftSeries

lemma GraftSeries.perturb [SecondAPI] [CurvatureAPI] [Quiet.Stability]
    {z} (p : GraftSeries (k + 60) P d G z)
    (hk : 100 ≤ k) (hn : k + 60 < n)
    (h : Return n g P r a G R) (w : Weak n g P d r a (2 * P.D)) :
    ∀ᶠ i in atTop, ∃ d, Weak k (G i) P d (R i) a P.D := by
  have wc := w.toCommon
  have hw := w.of_le (j := (k + 60 : ℕ)) (by exact_mod_cast hn.le)
  obtain ⟨_, _, _, hm⟩ := hw.past
  obtain ⟨_, _, _, hp⟩ := hw.future
  have lo : 20 ≤ k := le_trans (by decide) hk
  filter_upwards [p.graft, Quiet.Stability.past lo hm (p.past h.good wc _),
    Quiet.Stability.future lo hp (p.future h hn w (fun _ hx => (hp.bottom.mp hx).2))
      (h.band_perturbs wc hn.le)] with i q m f
  exact ⟨plant P d (G i) (z i), q.common wc, m, f, fun _ => q.minus h.good,
    fun _ hy _ => plant_germ h.good hy _⟩

/-! ## Horizontal overlap -/

namespace Pattern.Good

private lemma jac_aux (x : V 4) :
    DifferentiableAt ℝ sp x ∧
    pd 0 (fun z => z 0) x = 1 ∧ sp (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact differentiableAt_id.sp
  · change pd 0 (fun z => id z 0) x = 1
    rw [pd_apply differentiableAt_id, pd_id, Pi.single_eq_same]
  · ext
    simp [sp]

lemma plus_time_entry (h : P.Good) (x : V 4) : jacmat P.plusChart x 0 0 = 1 := by
  obtain ⟨ds, dt, hs⟩ := jac_aux x
  have dp := h.cd_plus.differentiable (by decide) (sp x)
  rw [jacmat_apply, ← pd_apply (h.cd_plusChart.differentiable (by decide) x)]
  change pd 0 ((P.plus ∘ sp) + (fun z => z 0)) x = _
  rw [pd_add (dp.comp x ds) (by fun_prop), pd_comp dp ds, dt, pd_sp, hs, map_zero, zero_add]

lemma minus_time_entry (h : P.Good) (x : V 4) : jacmat P.minusChart x 0 0 = -1 := by
  obtain ⟨ds, dt, hs⟩ := jac_aux x
  have dp := h.cd_minus.differentiable (by decide) (sp x)
  rw [jacmat_apply, ← pd_apply (h.cd_minusChart.differentiable (by decide) x)]
  change pd 0 ((P.minus ∘ sp) - (fun z => z 0)) x = _
  rw [pd_sub (dp.comp x ds) (by fun_prop), pd_comp dp ds, dt, pd_sp, hs, map_zero, zero_sub]

end Pattern.Good

lemma Seam.overlap [SecondAPI] (h : Seam n g P r a) (hy : 0.7 * P.D ≤ rad y) :
    pastData P g y = sliceData g P.ℓ y ∧ futureData P g y = sliceData g P.ℓ y := by
  have ho : 2 * P.B < rad y := by
    unfold Pattern.D at hy
    linarith only [hy, h.good.B_pos]
  have hx : tx P.ℓ y ∈ X := by
    rw [← h.good.minus_outer ho.le]
    exact h.good.minus_ne y
  have hm := (h.metric hx).of_le (s := 1)
    (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.two))
  have hs := h.sliced _ hx
  have ev := continuous_rad.continuousAt.eventually (lt_mem_nhds ho)
  constructor
  · have he : P.minusChart ∘ tx 0 =ᶠ[𝓝 y] tx P.ℓ ∘ id := ev.mono fun _ hz => by
      rw [Function.comp_apply, P.minus_bottom, h.good.minus_outer hz.le]; rfl
    have eq := sliceData_pullback_neg hm hs
      (h.good.cd_minusChart.of_le (by decide)).contDiffAt he (h.good.det_minus _)
      (by rw [h.good.minus_time_entry]; norm_num)
    rw [Data.pullback_id] at eq
    simpa only [Data.flipK_flipK] using! Data.flipK_congr eq
  · have he : P.plusChart ∘ tx 0 =ᶠ[𝓝 y] tx P.ℓ ∘ id := ev.mono fun _ hz => by
      rw [Function.comp_apply, P.plus_bottom, h.good.plus_outer hz.le]; rfl
    simpa only [Data.pullback_id] using!
      sliceData_pullback' hm hs
        (h.good.cd_plusChart.of_le (by decide)).contDiffAt he (h.good.det_plus _)
        (by rw [h.good.plus_time_entry]; norm_num)

/-! ## The local adjoint witness -/

private lemma band_ball {y z : V 3} (hy : rad y = 0.125)
    (hz : z ∈ Metric.ball y 0.001) : rad z ∈ Ioo 0.10 0.15 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hr := (abs_rad_sub_rad_le z y).trans (rad_le _)
  have hs : √(↑(3 : ℕ)) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h := abs_le.mp (hr.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  constructor <;> linarith only [hy, hz, h.1, h.2]

private lemma ell_small (gp : P.Good) (hD : P.D = 1 / 12) : |P.ℓ| ≤ 0.001 := by
  unfold Pattern.D at hD
  linarith only [gp.small, gp.large, hD]

private lemma cone_ball (gp : P.Good) (hD : P.D = 1 / 12)
    (hy : rad y = 0.125) (hx : x ∈ Metric.ball (tx P.ℓ y) 0.001) :
    x 0 < rad (sp x) ∧ rad x < 5 * P.D := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  constructor
  · have hs := (norm_sp_le _).trans_lt hx
    rw [sp_sub, sp_tx, ← dist_eq_norm] at hs
    apply lt_trans _ (band_ball hy hs).1
    have ht := (norm_le_pi_norm _ 0).trans_lt hx
    rw [Pi.sub_apply, tx_zero, Real.norm_eq_abs] at ht
    linarith only [(abs_lt.mp ht).2, (abs_le.mp (ell_small gp hD)).2]
  · have ht := gp.minus_rad y
    have hb : 2 * P.B ≤ rad y := by unfold Pattern.D at hD; linarith only [hy, hD]
    rw [gp.minus_outer hb] at ht
    have hr := (rad_sub_rad_le x (tx P.ℓ y)).trans (rad_le _)
    rw [show √(↑(4 : ℕ)) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at hr
    unfold Pattern.D at *
    linarith only [hx, hr, ht, hy, hD]

lemma Weak.agree (w : Weak n g P d r a D) (hy : rad y ≤ D) :
    d.minus.flipK =ᶠ[𝓝 y] pastData P g :=
  (w.minus y hy).mono fun _ => Data.flipK_congr

namespace Return
variable (h : Return n g P r a G R)
include h

private lemma cone (hx : x 0 < rad (sp x)) (hr : rad x < 5 * P.D) : Law n g x := by
  have hx' : x ∈ X := by
    intro he
    change x = 0 at he
    simp [he] at hx
  apply h.law_at hx'
  have h₂ : (0 : ℕ∞ω) + 2 ≤ n := by rw [zero_add]; exact_mod_cast h.two
  have e := (h.conv _ hx').ricci_flat h₂ (h.metric hx').det_ne
  apply tendsto_nhds_unique_of_eventuallyEq
    (e.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)) tendsto_const_nhds
  exact h.ready.mono fun _ v => v.vac hx hr

open Constraint Constraint.Repair

variable [SecondAPI] [KID_API] (hD : P.D = 1 / 12) (rim : Rim g)
    (w : Weak n g P d r a (2 * P.D))
include hD rim w

lemma clear : Clear 0.10 0.15 d.minus.flipK := by
  obtain ⟨y, hy⟩ : ∃ y : V 3, rad y = 0.125 :=
    ⟨(0.125 : ℝ) • angle 0, by rw [rad_smul, rad_angle]; norm_num⟩
  have hb : WBall g (tx P.ℓ y) 0.001 := by
    simpa using rim _ _ y one_pos (ell_small h.good hD) hy
  have ball {x} (hx : x ∈ Metric.ball (tx P.ℓ y) 0.001) : Law n g x := by
    obtain ⟨hl, hr⟩ := cone_ball h.good hD hy hx
    exact h.cone hl hr
  refine ⟨Metric.ball y 0.001, ⟨y, Metric.mem_ball_self (by norm_num)⟩,
    Metric.isOpen_ball, fun _ => band_ball hy, fun z hz => ?_⟩
  apply KID_API.witness_of_wBall (Λ := 0) ⟨by norm_num, by norm_num⟩
    (fun _ hx => (ball hx).metric.of_le
      (by exact_mod_cast (le_trans (by decide : 40 ≤ 100) h.order)))
    (fun _ hx => (ball hx).sliced)
    (fun _ hx => ((ball hx).ricci.trans (zero_smul ..).symm)) hb
  refine hz.congr Metric.isOpen_ball (fun x hx => ?_)
  obtain ⟨hl, hr⟩ := band_ball hy hx
  exact (w.agree (by linarith only [hr, hD])).eq_of_nhds.trans
    (h.overlap (by linarith only [hl, hD])).1

/-! ## Splicing

Normalize so that D = 1/12; we use the shell of radii [0.10,0.15].
Then the ball around radius 0.125 is within the original agreement
region (radius 2D); while the radius D required after the splice
is strictly below the shell. Thus indeed this is a local splice
in the common-overlap region, preserving exactly the tails.
-/

lemma graft [Constraint.API] [Adj.API] [Static.API] [CurvatureAPI]
    (hk : k + 50 < n) : ∃ z, GraftSeries k P d G z := by
  have L : Layout 0.10 0.15 0.16 := by constructor <;> norm_num
  have room {y} (hy : y ∈ disk 0.11) : rad y ≤ 2 * P.D :=
    le_trans hy (by rw [hD]; norm_num)
  have info := w.minus_info h.two hk
  have cd : ContDiff ℝ (k + 50 : ℕ) d.minus.flipK := by
    have cd := contDiff_iff_contDiffAt.mpr (fun y => (info y).1)
    exact cd.fst.prodMk cd.snd.neg
  have ht : TendsCOn (k + 8 : ℕ) atTop (fun i => pastData P (G i)) d.minus.flipK (disk 0.11) :=
    fun y hy => (h.past_tends (by omega) y).congr (Eventually.of_forall (fun _ => rfl))
      (w.agree (room hy)).symm
  obtain ⟨z, tends, ext⟩ := extend (t := 0.12) L (by norm_num) (by norm_num) (by norm_num)
    cd (fun y => (info y).2.flipK) (h.clear hD rim w) ht (h.ready.mono fun _ v _ hy =>
      ((v.minus_law (room hy)).self_of_nhds.vac v.two).flipK)
  refine ⟨z, ?_, fun y => tends y trivial⟩
  filter_upwards [ext, h.ready] with i e v
  have iq {y} (hy : rad y < 1.05 * P.D) := (e.inner y (by linarith only [hy, hD])).eq_of_nhds
  refine ⟨e.vac, iq, fun hy => (e.outer _ (by linarith only [hy, hD])).eq_of_nhds, ?_⟩
  intro y hy hi
  rw [iq hi, (v.overlap hy).1, (v.overlap hy).2]

end Return

section
variable [SecondAPI] [CurvatureAPI] [Static.API]
  [Constraint.API] [Constraint.Adj.API] [Constraint.KID_API] [Quiet.Stability]

theorem stability : Stability := by
  intro k hk g P r a G R h hD rim d w
  obtain ⟨z, hz⟩ := h.graft (k := k + 60) hD rim w (by omega)
  exact hz.perturb hk (by omega) h w

theorem join_api [Quiet.Zoom] [Quiet.Recolor] : API :=
  stability.api

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Door.join_api

end Attach.Door

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
