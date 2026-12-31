module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas.Spine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Buffer near the spine (VI §JC2)

We have local control in the affine collar. Here we verify matching
near launch, set up the cuts of the canvas and get some uniform
control. This prepares applying the AP scheme to the collar.

* `Straight.areal`, `Straight.bearing`: collar rays are exactly
  static near the start.
* `tint`: global label agreeing with y in the affine collar.
* `band`: uniform buffer for the small-label rays. We not only
  need them to run up to the horizon (with good control), we also
  want an extra margin δ, and a covering property to see that
  the rays account for all the points with small labels in the box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma uniform {X I : Type} [TopologicalSpace X] [TopologicalSpace I]
    {K : Set X} {i : I} {P : I → X → Prop}
    (hc : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (i, x), P z.1 z.2) :
    ∀ᶠ i in 𝓝 i, ∀ x ∈ K, P i x :=
  hc.eventually_all fun x hx => by rw [← nhds_prod_eq]; exact h x hx

/-!
## Stationary matching in the affine collar

This time compare to the diagonal solution in the stationary region.
In particular the Ω coordinate does not change there. At positive label
we recover explicitly the fixed-angle flight at unit rate of decrease
in r. We make the comparison on an open region (of both depth and
spatial variables), not just for each individual generator.
-/

namespace Canvas
open SmoothBranching
open scoped SmoothBranching.RealArith
variable (a : Canvas) {p : V 4} {x : V 3} {d : ℝ}

open SmoothBranching.ADS SmoothBranching.Coord

def speed0 (x) := rate x * a.R

def localFlow :=
  ode {z : ℝ × V 4 | a.Clear z.2} (fun z => a.J z.2)

/-- Short-depth region: we still live in the stationary patch. -/
structure Straight (d : ℝ) (x : V 3) : Prop where
  launch : a.Launch x
  life : a.localFlow.Lives 0 (a.baseQ x) (a.speed0 x * d)

variable [Static.API]

lemma local_good : a.localFlow.Good := by
  refine ode_good_of_contDiffOn (isOpen_iff_mem_nhds.mpr ?_) ?_
  · exact fun _ h => continuous_snd.continuousAt.eventually (Clear.near h)
  · intro p hp
    change a.Clear _ at hp
    exact ((hp.field.cdJ.of_le a.n_one).comp (f := Prod.snd) p
      contDiffAt_id.snd).contDiffWithinAt

lemma straight_zero (h : a.Launch x) : a.Straight 0 x :=
  ⟨h, by rw [mul_zero]; exact a.local_good.lives_refl h.clear⟩

namespace Straight
variable {a : Canvas} (h : a.Straight d x)
include h

lemma segment {t} (ht : t ∈ uIcc 0 d) : a.Straight t x := by
  refine ⟨h.launch, a.local_good.uIcc_life h.life ?_⟩
  have m : Monotone (fun t => a.speed0 x * t) :=
    fun _ _ k => mul_le_mul_of_nonneg_left k (mul_pos h.launch.rate_pos a.R_pos).le
  simpa using m.mapsTo_uIcc ht

lemma near : ∀ᶠ z in 𝓝 (d, x), a.Straight z.1 z.2 := by
  have hc : ContinuousAt
      (fun z => ((0 : ℝ), a.baseQ z.2, a.speed0 z.2 * z.1)) (d, x) := by
    have s := continuous_snd.continuousAt (x := (d, x))
    have b : ContinuousAt a.speed0 x :=
      (h.launch.rate_cd (n := 1)).continuousAt.mul continuousAt_const
    exact continuousAt_const.prodMk
      ((h.launch.cd.continuousAt.comp_of_eq s rfl).prodMk
        ((b.comp_of_eq s rfl).mul continuousAt_id.fst))
  filter_upwards [continuousAt_id.snd.eventually h.launch.near,
    hc.eventually (a.local_good.isOpen_flowSet.eventually_mem h.life)]
  exact fun _ => Straight.mk

end Straight

lemma straight_near (h : a.Straight (p 0) (sp p)) :
    ∀ᶠ q in 𝓝 p, a.Straight (q 0) (sp q) :=
  ((continuous_apply _).prodMk continuous_sp).continuousAt.eventually h.near

variable [CurvatureAPI] [BianchiAPI]

lemma straight_diag (h : a.Straight d x) :
    a.Runs (tx d x) ∧ a.Clear (a.Q (tx d x)) ∧ a.M (tx d x) = a.R⁻¹ ∧
      a.vel (tx d x) = a.speed0 x • a.J (a.Q (tx d x)) := by
  let b := a.speed0 x
  let q t := a.localFlow.flow 0 (a.baseQ x) (b * t)
  refine (a.diagonal (d := d) h.launch q (fun _ => a.R⁻¹)
    (by simp [q, Evolution.flow_self]) rfl ?_).elim ?_
  · intro t ht
    have l := (h.segment ht).life
    have c : a.Clear (q t) := a.local_good.finish l
    have hv : HasDerivAt q (b • a.J (q t)) t :=
      (a.local_good.hasDerivAt l).scomp t
        (((hasDerivAt_id' _).const_mul b).congr_deriv (mul_one _))
    rw [div_inv_eq_mul]
    refine ⟨c.field, inv_pos.mpr a.R_pos, fun w => by rw [c.schouten, mul_zero], hv, ?_⟩
    rw [c.trace_zero, mul_zero]
    exact hasDerivAt_const _ _
  · rintro hr ⟨e, hv, hh⟩
    rw [div_inv_eq_mul] at hv
    rw [e]
    exact ⟨hr, a.local_good.finish h.life, hh, hv⟩

def place (d) (x) := a.bent (a.Q (tx d x))
def vec (d) (x) := fderiv ℝ a.bent (a.Q (tx d x)) (a.vel (tx d x))

namespace Straight
variable {a : Canvas} (h : a.Straight d x)
include h

lemma runs : a.Runs (tx d x) := (a.straight_diag h).1

lemma clear : a.Clear (a.Q (tx d x)) := (a.straight_diag h).2.1

lemma M_eq : a.M (tx d x) = a.R⁻¹ := (a.straight_diag h).2.2.1

lemma tangent : a.vel (tx d x) = a.speed0 x • a.J (a.Q (tx d x)) := (a.straight_diag h).2.2.2

lemma zone : Static.Zone 1 (a.place d x) := h.clear.zone

lemma place_deriv : HasDerivAt (fun t => a.place t x) (a.vec d x) d :=
  h.clear.bentChart.diff.hasFDerivAt.comp_hasDerivAt d h.runs.Q'

-- The DN velocity pairs proportionally to dy; by the double-null metric
-- formula we get its components and verify the areal rate -1.

lemma pair (w) :
    bil (Static.h 1 (a.place d x)) (a.vec d x) w =
      rate x * fderiv ℝ Far.y (a.place d x) w := by
  obtain ⟨v, rfl⟩ := h.clear.bentChart.invertible.surjective w
  rw [vec, place, ← Ideal.bil_pull]
  apply mul_left_cancel₀ (pow_ne_zero 2 a.R_pos.ne')
  rw [← smul_bil, ← h.clear.metric, h.tangent, bil_smul_left, h.clear.field.grad,
    h.clear.dΩ, speed0]
  ring

lemma label : Far.y (a.place d x) = Y x := by
  have e := h.runs.scale
  rw [h.M_eq, sp_tx, h.clear.Ω_eq, inv_mul_cancel_left₀ a.R_pos.ne'] at e
  exact e

lemma dy : Far.dy (a.place d x) ⬝ᵥ a.vec d x = 0 := by
  rw [← Far.fderiv_y]
  refine (h.clear.dy.hasFDerivAt.comp_hasDerivAt d h.place_deriv).unique ?_
  refine (hasDerivAt_const d (Y x)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually h.near] with t ht
  exact ht.label

lemma nullDir : fderiv ℝ Static.Raw.ang (a.place d x) (a.vec d x) = 0 := by
  have e := h.pair (a.vec d x)
  rw [h.zone.zoneFacts.bil_h, Far.fderiv_y, h.dy, mul_zero, zero_mul, add_zero,
    mul_zero, zero_add, mul_zero] at e
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (pow_ne_zero _ h.zone.L_pos.ne'))

lemma lap :
    Static.lap 1 (a.place d x) * rad (sp (a.place d x)) *
      (Far.dt (a.place d x) ⬝ᵥ a.vec d x) = rate x := by
  have hn : Far.dy (a.place d x) ⬝ᵥ tx 1 0 ≠ 0 := by
    rw [Far.dy_dot h.zone.sp_ne, Far.dt_dot h.zone.sp_ne]
    simp
  have e := h.pair (tx 1 0)
  rw [h.zone.zoneFacts.bil_h, h.nullDir, zero_dotProduct, mul_zero, add_zero,
    h.dy, zero_mul, add_zero, Far.fderiv_y, ← mul_assoc] at e
  exact mul_right_cancel₀ hn e

open SmoothBranching.Static SmoothBranching.Static.Raw

lemma r' (hp : 0 < Y x) : HasDerivAt (fun t => r 1 (a.place t x)) (-1) d := by
  have b := bulk h.zone (h.label.symm ▸ hp)
  have dr := b.r_smooth.cd.differentiableAt (by simp)
  refine (dr.hasFDerivAt.comp_hasDerivAt d h.place_deriv).congr_deriv ?_
  rw [b.d_r, h.dy, mul_zero, sub_zero, (h.zone.outer.da_U _).eq]
  have e := h.lap
  rw [b.lap_eq, H_y, h.label, mul_one, rate] at e
  apply mul_left_cancel₀ (inv_ne_zero h.launch.small.ne')
  rarith [e]

omit [CurvatureAPI] [BianchiAPI] in
lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (hf : ∀ t, a.Straight t x → HasDerivAt f 0 t) : f d = f 0 := by
  exact unique_homogeneous_ode (A := fun _ => 0) (δ := fun _ => f 0)
    isPreconnected_uIcc continuousOn_const
    (fun t ht => (hf t (h.segment ht)).hasDerivWithinAt)
    (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt)
    left_mem_uIcc rfl right_mem_uIcc

lemma areal (hp : 0 < Y x) : r 1 (a.place d x) = rimR a.R (Y x) - d := by
  have e := h.constant (fun t => r 1 (a.place t x) + t)
    (fun t ht => ((ht.r' hp).add (hasDerivAt_id' t)).congr_deriv (neg_add_cancel _))
  have e0 : r 1 (a.place 0 x) = rimR a.R (Y x) := by
    rw [place, a.Q0]; exact h.launch.narrow.r_launch h.launch.unit
  exact eq_sub_iff_add_eq.mpr (e.trans ((add_zero _).trans e0))

lemma bearing : ang (a.place d x) = dir x := by
  have e := h.constant (fun t => ang (a.place t x)) (fun t ht => by
    have da := (ang_cd ht.zone.sp_ne).differentiableAt (by simp)
    rw [← ht.nullDir]; exact da.hasFDerivAt.comp_hasDerivAt t ht.place_deriv)
  rw [e, place, a.Q0, ang, sp_bent, baseQ, Ideal.launch, sp_tx]
  exact angle h.launch.narrow.pos h.launch.unit

end Straight

/-!
## A global label for the cut

Extend the coordinate y in the affine tube, consistently also on
the appended static end at small y, as a positive multiple of Ω.
-/

structure Adapted (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ a.n f
  pos (p : V 4) : 0 < f p
  fixed {p : V 4} : p 0 ≤ 0 → ∀ᶠ q in 𝓝 p, f q = a.R⁻¹
  tuned {p : V 4} : p ∈ a.spine → ∀ᶠ q in 𝓝 p, f (a.Q q) = a.M q

def factor := Classical.epsilon a.Adapted
def tint (p) := a.u.Ω p * a.factor p

variable [Box.NewsAPI]

-- Cut and extend: the factor from M is the constant 1/R on overlap
-- with nonpositive times, by straight matching.

lemma adapted : a.Adapted a.factor := by
  let f := a.M ∘ a.decode
  let S := a.Q '' a.spine
  have hc : IsCompact S :=
    a.spine_compact.image_of_continuousOn (fun _ h => (a.spine_chart h).cont.continuousWithinAt)
  let U := {p | ContDiffAt ℝ a.n f p ∧ 0 < f p ∧
      (0 < p 0 ∨ ∀ᶠ q in 𝓝 p, f q = a.R⁻¹)}
  have him : S ⊆ interior U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have hd := a.decode_chart hp
    have he : a.decode (a.Q p) = p := (a.decode_left hp).eq_of_nhds
    have hr : a.Runs (a.decode (a.Q p)) := he.symm ▸ a.spine_runs hp
    have cd := hr.cdM.comp _ hd.cd
    have ho : ∀ᶠ r in 𝓝 (a.Q p), 0 < r 0 ∨ ∀ᶠ q in 𝓝 r, f q = a.R⁻¹ := by
      rcases hp.2.1.eq_or_lt with hz | hz
      · suffices ∀ᶠ q in 𝓝 (a.Q p), f q = a.R⁻¹ from
          (eventually_eventually_nhds.mpr this).mono fun _ => Or.inr
        have s : a.Straight (a.decode (a.Q p) 0) (sp (a.decode (a.Q p))) := by
          rw [he, ← hz]
          exact a.straight_zero (a.unit_launch hp.1)
        filter_upwards [hd.cont.eventually (a.straight_near s)] with q h
        simpa only [f, Function.comp_apply, tx_sp] using h.M_eq
      · have ht := a.spine_time_pos hp hz
        filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds ht)]
        exact fun _ => Or.inl
    exact (cd.eventually a.n_ne).and
      ((cd.continuousAt.eventually (lt_mem_nhds hr.pos)).and ho)
  obtain ⟨b, bz, be, br⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (V 4)) (n := ⊤) (t := S)
    isOpen_interior.isClosed_compl hc.isClosed (disjoint_compl_left.mono_right him)
  let g p := a.R⁻¹ + b p * (f p - a.R⁻¹)
  have off {p} (hp : p ∉ U) : ∀ᶠ q in 𝓝 p, g q = a.R⁻¹ := by
    have h : p ∈ (interior U)ᶜ := fun h => hp (interior_subset h)
    filter_upwards [bz.filter_mono (nhds_le_nhdsSet h)] with q hq
    simp [g, hq]
  refine Classical.epsilon_spec (p := a.Adapted) ⟨g, ?_, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ U
    · exact contDiffAt_const.add (((b.contMDiff.contDiff.of_le a.n_top).contDiffAt).mul
        (hp.1.sub contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (off hp)
  · intro p
    by_cases hp : p ∈ U
    · rcases (br p).1.eq_or_lt with hz | hz
      · simpa [g, ← hz] using a.R_pos
      · unfold g
        rarith [hz * hp.2.1, (br p).2 * (inv_pos.mpr a.R_pos)]
    · rw [(off hp).self_of_nhds]
      exact inv_pos.mpr a.R_pos
  · intro p h
    by_cases hp : p ∈ U
    · filter_upwards [hp.2.2.resolve_left h.not_gt] with q hq
      simp [g, hq]
    · exact off hp
  · intro p hp
    have m : a.Q p ∈ S := ⟨p, hp, rfl⟩
    filter_upwards [(a.spine_chart hp).cont.eventually
      (be.filter_mono (nhds_le_nhdsSet m)), a.decode_left hp] with q hq he
    change a.decode (a.Q q) = q at he
    dsimp only [g, f, Function.comp_apply]
    rw [hq, he]; ring

lemma factor_pos (p) : 0 < a.factor p := a.adapted.pos p

lemma tint_pos : 0 < a.tint p ↔ 0 < a.u.Ω p := mul_pos_iff_of_pos_right (a.factor_pos _)

lemma tint_zero : a.tint p = 0 ↔ a.u.Ω p = 0 := by
  rw [tint, mul_eq_zero, or_iff_left (a.factor_pos _).ne']

structure GoodTube (p : V 4) : Prop extends a.Tube p where
  high : 0 < a.u.depth (a.Q p)
  tint : a.tint (a.Q p) = Y (sp p)

variable [Quiet.EdgeAPI]

lemma tint_nonneg (hp : p ∈ a.u.K) : 0 ≤ a.tint p :=
  mul_nonneg (a.span.Ω_nonneg hp) (a.factor_pos _).le

lemma tint_cd (hp : p ∈ a.u.K) : ContDiffAt ℝ a.n a.tint p :=
  ((a.reg hp).cd.of_le a.nj).mul a.adapted.cd.contDiffAt

lemma goodTube (hp : p ∈ a.spine) : ∀ᶠ q in 𝓝 p, a.GoodTube q := by
  have hm := a.spine_mem hp
  have hk : a.Q p ∈ a.u.K := Or.inl hm
  have ho := (a.span.seam hm).Ω.eq_of_nhds.trans (a.spine_zero hp)
  have c := (a.spine_chart hp).cont
  have hh := a.span.cd_depth.continuous.continuousAt.eventually (lt_mem_nhds (a.off_base hk ho))
  filter_upwards [a.tube hp, c.eventually hh, a.adapted.tuned hp]
    with q t h e
  exact ⟨t, h, by rw [tint, t.Ω, e, mul_comm, t.runs.scale]⟩

/-!
## Uniform buffer for the affine collar
-/

structure BandAt (δ y : ℝ) : Prop where
  margin : 0 < δ
  far {x : V 3} : rad x = 1 → a.D x + δ < a.limit x
  tube {x : V 3} {d : ℝ} : rad x = 1 → d ∈ Icc 0 (a.D x + δ) →
    ∀ᶠ p in 𝓝 (tx d (lift y x)), a.GoodTube p
  root {x : V 3} : rad x = 1 →
    ContDiffAt ℝ a.n a.root (lift y x) ∧
    a.root (lift y x) ∈ Ioo 0 (a.D x + δ / 4)
  cover {q : V 4} : q ∈ a.boxed → a.tint q = y →
    ∃ p, a.Q p = q ∧ a.GoodTube p

lemma covers :
    ∀ᶠ y in 𝓝 (0 : ℝ), ∀ q ∈ a.boxed, a.tint q = y →
      ∃ p, a.Q p = q ∧ a.GoodTube p := by
  refine uniform a.boxed_compact fun q hq => ?_
  by_cases ho : a.tint q = 0
  · rw [a.tint_zero, (a.span.seam hq).Ω.eq_of_nhds] at ho
    obtain ⟨p, hp, rfl⟩ := a.spine_cover hq ho
    have b : ∀ᶠ q in 𝓝 (a.Q p), ∃ r, a.Q r = q ∧ a.GoodTube r :=
      (a.spine_chart hp).transfer ((a.goodTube hp).mono fun p h => ⟨p, rfl, h⟩)
    filter_upwards [continuousAt_id.snd.eventually b] using fun _ h _ => h
  · have c : ContinuousAt (fun z : ℝ × V 4 => a.tint z.2) (0, q) :=
      (a.tint_cd (Or.inl hq)).continuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), q)) continuousAt_id.snd
    filter_upwards [continuousAt_id.fst.eventually_lt c ((a.tint_nonneg (Or.inl hq)).lt_of_ne' ho)]
    exact fun _ h e => (h.ne' e).elim

-- By compactness, can adjust depths and labels slightly, uniformly
-- along the spine. Set δ accordingly; restricting labels further
-- ensures the actual edge depth stays well within that range.

lemma band : ∃ δ, ∀ᶠ y in 𝓝 (0 : ℝ), a.BandAt δ y := by
  let L (z : ℝ × ℝ) (p : V 4) := tx (p 0 + z.1) (lift z.2 (sp p))
  have b : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), ∀ p ∈ a.spine,
      p 0 + z.1 < a.limit (sp p) ∧ ∀ᶠ q in 𝓝 (L z p), a.GoodTube q := by
    refine uniform a.spine_compact fun p hp => ?_
    let w := (((0 : ℝ), (0 : ℝ)), p)
    have b := continuousAt_id (x := w)
    have t := (continuous_apply 0).continuousAt.comp b.snd
    have s := continuous_sp.continuousAt.comp b.snd
    have c : ContinuousAt (Function.uncurry L) w :=
      (t.add b.fst.fst).tx ((continuousAt_const.add b.fst.snd).smul s)
    have e : Function.uncurry L w = p := by simp [L, w]
    rw [ContinuousAt, e] at c
    refine Eventually.and ?_ (c.eventually (eventually_eventually_nhds.mpr (a.goodTube hp)))
    exact (t.add b.fst.fst).eventually_lt
      ((a.limit_cd (unit_ne hp.1)).continuousAt.comp_of_eq s rfl)
      (by simpa [w] using (a.spine_cal hp).hi)
  obtain ⟨I, hI, J, hV, h⟩ := mem_nhds_prod_iff.mp b
  obtain ⟨δ, hδ, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hI
  have hd : Icc 0 δ ⊆ I := fun u hu => hi (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2)
  have r : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ {x | rad x = 1},
      ContDiffAt ℝ a.n a.root (lift y x) ∧ a.root (lift y x) ∈ Ioo 0 (a.D x + δ / 4) := by
    refine uniform (isCompact_rad_eq 1) fun x hx => ?_
    have c : Tendsto (Function.uncurry lift) (𝓝 (0, x)) (𝓝 x) := by
      have c : Continuous (Function.uncurry lift) :=
        (continuous_const.add continuous_fst).smul continuous_snd
      simpa [ContinuousAt] using c.continuousAt (x := (0, x))
    have m := a.rooted hx
    refine (c.eventually (m.cd.eventually a.n_ne)).and ?_
    have t := m.cd.continuousAt.tendsto.comp c
    have s := (a.D_cd (unit_ne hx)).continuousAt.tendsto.comp
      (continuous_snd.continuousAt (x := ((0 : ℝ), x))).tendsto
    exact (t.eventually (lt_mem_nhds (a.root_pos hx))).and
      (t.eventually_lt (s.add tendsto_const_nhds) (by rw [m.eq]; rarith [hδ]))
  refine ⟨δ, ?_⟩
  filter_upwards [hV, r, a.covers] with y hy r c
  refine ⟨hδ, ?_, ?_, fun hx => r _ hx, fun h => c _ h⟩
  · intro x hx
    simpa [endpt] using (@h (δ, y) ⟨hd ⟨hδ.le, le_rfl⟩, hy⟩ _ (a.spine_end hx)).1
  · intro x d hx hr
    rcases le_total d (a.D x) with l | l
    · simpa [L] using (@h (0, y) ⟨hd ⟨le_rfl, hδ.le⟩, hy⟩ _
        (a.spine_tx.mpr ⟨hx, hr.1, l⟩)).2
    · have b := (@h (d - a.D x, y) ⟨hd ⟨sub_nonneg.mpr l, by dsimp; rarith [hr.2]⟩, hy⟩ _
        (a.spine_end hx)).2
      simpa [L, endpt] using b

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
