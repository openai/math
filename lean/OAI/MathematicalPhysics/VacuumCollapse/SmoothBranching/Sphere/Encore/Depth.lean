module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Depth in the steady shell

The compact set of points with channels in both time directions.
A function temporal locally at any such point can't be extremal over
this set. This gives a barrier argument sensitive only to pointwise
conditions of spacelikeness. It will help force even finite tests,
once a final compact family of steady stations has been fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore

set_option autoImplicit false

open Set Filter Geometry World Ultra
open Bichar (Met)
open Lor (ofSlice PathTheory)
open scoped Topology Matrix Matrix.Norms.Elementwise

@[expose] public section

/-- Through, with extents reaching at least -D and D. -/
def Straddle (g : Met) (p : V 4) (D : ℝ) : Prop :=
  ∃ y z : V 4, y 0 ≤ -D ∧ D ≤ z 0 ∧
    (ofSlice g).Causal (shell rim stop) y p ∧
    (ofSlice g).Causal (shell rim stop) p z

def Deep (g : Met) (p : V 4) : Prop := ∀ D, Straddle g p D

/-- Slice at zero. -/
def basin (g : Met) : Set (V 3) := {x | Deep g (tx 0 x)}

end

/-! ## Basic properties and closure -/

private abbrev Link (g : Met) := (ofSlice g).Causal (shell rim stop)
private abbrev SetUp (g : Met) := Geometry.Setup g rim stop

variable {g : Met} {p q u : V 4} {D : ℝ} {x : V 3}

public lemma Straddle.mem (h : Straddle g p D) : sp p ∈ annulus :=
  let ⟨_, _, _, _, c, _⟩ := h
  c.right_mem

lemma Deep.mem (h : Deep g p) : p ∈ shell rim stop := (h 0).mem

public lemma basin_sub (g : Met) : basin g ⊆ annulus := by
  intro x hx
  simpa only [sp_tx] using (hx 0).mem

lemma Deep.middle (hp : Deep g p) (hq : Deep g q) (l : Link g p u) (r : Link g u q) :
    Deep g u := fun D =>
  let ⟨y, _, a, _, c, _⟩ := hp D
  let ⟨_, z, _, b, _, c'⟩ := hq D
  ⟨y, z, a, b, c.trans l, r.trans c'⟩

lemma Straddle.samples (h : Straddle g p D) {L : ℝ} (hL : |p 0| < L) (hD : L ≤ D) :
    ∃ y z : V 4, y 0 = -L ∧ z 0 = L ∧ Link g y p ∧ Link g p z ∧
      Straddle g y D ∧ Straddle g z D := by
  obtain ⟨u, v, a, b, l, r⟩ := h
  obtain ⟨lo, hi⟩ := abs_lt.mp hL
  have c : ContinuousOn (fun x : V 4 => x 0) (shell rim stop) :=
    (continuous_apply _).continuousOn
  obtain ⟨y, hy, f₁, f₂⟩ := Signal.intermediate_causal l c ⟨a.trans (neg_le_neg hD), lo.le⟩
  obtain ⟨z, hz, f₃, f₄⟩ := Signal.intermediate_causal r c ⟨hi.le, hD.trans b⟩
  exact ⟨y, z, hy, hz, f₂, f₃, ⟨u, v, a, b, f₁, f₂.trans r⟩, u, v, a, b, l.trans f₃, f₄⟩

structure LongView (g : Met) (G : Hy Met) (d : Hy ℝ) : Prop where
  here : SetUp g
  there : Ev (SetUp G)
  lim : TendstoLocallyUniformlyOn (@G) g uf (shell rim stop)
  far : Near atTop d

namespace LongView
open Ultra.Extensions

variable {G : Hy Met} {d : Hy ℝ} {P Q : Hy (V 4)}

lemma const (hg : SetUp g) (hd : Near atTop d) : LongView g g d where
  here := hg
  there := .of_forall hg
  lim :=
    have t : TendstoUniformlyOn (fun _ => g) g uf (shell rim stop) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε he => .of_forall fun _ _ _ => by simpa
    t.tendstoLocallyUniformlyOn
  far := hd

variable [TubeAPI] (v : LongView g G d)
include v

lemma close_link (hp : Near (𝓝 p) P) (hq : Near (𝓝 q) Q) (h : Ev (Link G P Q)) :
    Link g p q := by
  unfold Link at *
  rw [← tube_univ] at h ⊢
  exact v.here.causal_limit isClosed_univ (by rw [tube_univ]; exact v.lim)
    v.there h hp.tendsto hq.tendsto

lemma cut (hp : Near (𝓝 p) P) (h : Ev (Straddle G P d)) {L : ℝ} (hL : |p 0| < L) :
    ∃ y z : V 4, y 0 = -L ∧ z 0 = L ∧ Link g y p ∧ Link g p z ∧
      (∃ Y : Hy (V 4), Near (𝓝 y) Y ∧ Ev (Straddle G Y d)) ∧
      (∃ Z : Hy (V 4), Near (𝓝 z) Z ∧ Ev (Straddle G Z d)) := by
  obtain ⟨Y, hY⟩ := ev_exists.mp (show Ev (∃ y z : V 4, y 0 = -L ∧ z 0 = L ∧
    Link G y P ∧ Link G P z ∧ Straddle G y d ∧ Straddle G z d) from by
      filter_upwards [h, v.far.ev (eventually_ge_atTop L),
        (hp.apply 0).tendsto.abs.eventually (gt_mem_nhds hL)]
        with _ s hd ht using s.samples ht hd)
  obtain ⟨Z, hZ⟩ := ev_exists.mp hY
  have my : Ev (Y ∈ tube rim stop {-L}) := hZ.mono fun a => ⟨a.1, a.2.2.1.left_mem⟩
  have mz : Ev (Z ∈ tube rim stop {L}) := hZ.mono fun a => ⟨a.2.1, a.2.2.2.1.right_mem⟩
  obtain ⟨y, hy, ty⟩ := (isCompact_tube isCompact_singleton).exists_near my
  obtain ⟨z, hz, tz⟩ := (isCompact_tube isCompact_singleton).exists_near mz
  exact ⟨y, z, hy.1, hz.1, v.close_link ty hp (hZ.mono fun a => a.2.2.1),
    v.close_link hp tz (hZ.mono fun a => a.2.2.2.1),
    ⟨Y, ty, hZ.mono fun a => a.2.2.2.2.1⟩, Z, tz, hZ.mono fun a => a.2.2.2.2.2⟩

lemma deep (hp : Near (𝓝 p) P) (h : Ev (Straddle G P d)) : Deep g p := by
  intro D
  obtain ⟨L, hL, hD⟩ := (exists_gt (max (|p 0|) D)).imp fun _ => max_lt_iff.mp
  obtain ⟨y, z, hy, hz, l, r, -⟩ := v.cut hp h hL
  exact ⟨y, z, hy.le.trans (neg_le_neg hD.le), hD.le.trans hz.ge, l, r⟩

end LongView

section
variable [TubeAPI]

/-- Arbitrarily long tests accumulating at x force depth. -/
public lemma deep_limit {G : Hy Met} {d : Hy ℝ} {X : Hy (V 3)}
    (hg : Geometry.Setup g rim stop) (hG : Ev (Geometry.Setup G rim stop))
    (lim : TendstoLocallyUniformlyOn (@G) g uf (shell rim stop))
    (hd : Near atTop d) (hx : Near (𝓝 x) X) (h : Ev (Straddle G (tx 0 X) d)) :
    x ∈ basin g :=
  LongView.deep ⟨hg, hG, lim, hd⟩ (((Near.const 0).prodMk hx).map_nhds
    (txCLE 3).continuous.continuousAt) h

public lemma compact_basin (hg : Geometry.Setup g rim stop) : IsCompact (basin g) := by
  refine isCompact_annulus.of_isClosed_subset ?_ (basin_sub g)
  obtain ⟨d, hd⟩ := exists_near (atTop (α := ℝ))
  have v := LongView.const hg hd
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hn => ?_)
  show ∀ᶠ y in 𝓝 x, y ∉ basin g
  exact eventually_iff_near.mpr fun _ hx => ev_not.mpr fun m =>
    hn (deep_limit hg v.there v.lim hd hx (m.mono fun a => a _))

lemma Deep.links (hp : Deep g p) (hg : SetUp g) :
    ∃ y z, y ≠ p ∧ z ≠ p ∧ Link g y p ∧ Link g p z ∧ Deep g y ∧ Deep g z := by
  obtain ⟨d, hd⟩ := exists_near (atTop (α := ℝ))
  have v := LongView.const hg hd
  obtain ⟨L, hL⟩ := exists_gt (|p 0|)
  obtain ⟨y, z, hy, hz, l, r, ⟨_, ty, sy⟩, _, tz, sz⟩ :=
    v.cut (.const p) (.of_forall (hp _)) hL
  obtain ⟨lo, hi⟩ := abs_lt.mp hL
  exact ⟨y, z, by rintro rfl; exact lo.ne' hy, by rintro rfl; exact hi.ne hz,
    l, r, v.deep ty sy, v.deep tz sz⟩

end

/-! ## No spacelike extremum -/

public lemma tx_zero_dot (ξ : V 3) (v : V 4) : tx 0 ξ ⬝ᵥ v = ξ ⬝ᵥ sp v := by
  simp [dotProduct, Fin.sum_univ_succ, sp_apply]

lemma temporal_covector {F : V 4 → ℝ} (hc : ContDiffAt ℝ 1 F p)
    (ζ : V 4) (hz : ∀ v, fderiv ℝ F p v = ζ ⬝ᵥ v)
    (ht : (Cone.ofSlice (g p)).temporal ζ) : (ofSlice g).TemporalAt F p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc, ?_⟩
  intro v hv hn
  rw [jac_mulVec]
  change 0 < fderiv ℝ F p v
  rw [hz]
  exact ht v hv hn

lemma radial_derivative (hn : 0 < rad (sp p)) (v : V 4) :
    fderiv ℝ (fun y => rad (sp y)) p v = tx 0 (angle (sp p)) ⬝ᵥ v := by
  rw [← grad_dot, radial_grad_dot hn, tx_zero_dot, angle_eq_dir (rad_pos_iff.mp hn)]

variable [PathTheory]

lemma link_shift (hs : SteadyMetric g) (h : Link g p q) (s : ℝ) :
    Link g (p + tx s 0) (q + tx s 0) := by
  unfold Link at h
  rw [← hs s] at h
  exact (Lor.causal_shift_iff (by simp [shell, sp_add])).mp h

lemma Deep.shift (hp : Deep g p) (hs : SteadyMetric g) (s : ℝ) : Deep g (p + tx s 0) := by
  intro D
  obtain ⟨y, z, a, b, l, r⟩ := hp (D + |s|)
  refine ⟨_, _, ?_, ?_, link_shift hs l s, link_shift hs r s⟩
  · rw [Pi.add_apply, tx_zero]
    linarith [le_abs_self s]
  · rw [Pi.add_apply, tx_zero]
    linarith [neg_le_abs s]

lemma Deep.basin_mem (hp : Deep g p) (hs : SteadyMetric g) : sp p ∈ basin g := by
  have e := tx_add (p 0) (-(p 0)) (sp p) 0
  rw [tx_sp, add_neg_cancel, add_zero] at e
  show Deep g _
  rw [e]
  exact hp.shift hs _

variable [TubeAPI]

lemma Deep.stricto (hp : Deep g p) (hg : SetUp g)
    {F : V 4 → ℝ} (ht : (ofSlice g).TemporalAt F p) :
    (∃ u, Deep g u ∧ F u < F p) ∧ (∃ v, Deep g v ∧ F p < F v) := by
  obtain ⟨y, z, ny, nz, l, r, dy, dz⟩ := hp.links hg
  have hgood := hg.good
  rw [tube_univ] at hgood
  obtain ⟨K, nk, ck, hk⟩ := exists_mem_nhds_isClosed_subset
    ((eventually_nhdsWithin_iff.mp (ht.eventually hgood hp.mem)).and
      ((eventually_ne_nhds ny.symm).and (eventually_ne_nhds nz.symm)))
  have pk : p ∈ interior K := mem_interior_iff_mem_nhds.mpr nk
  have temp : (ofSlice g).TemporalOn F (shell rim stop ∩ closure (interior K)) :=
    fun _ hu => (hk (closure_minimal interior_subset ck hu.2)).1 hu.1
  constructor
  · obtain ⟨u, hu, c, d⟩ := l.enter isOpen_interior
      (fun h => (hk (interior_subset h)).2.1 rfl) pk
    rw [isOpen_interior.frontier_eq] at hu
    exact ⟨u, dy.middle hp c (d.mono inter_subset_left),
      d.temporal_lt (hgood.mono inter_subset_left) temp (fun e => hu.2 (e.symm ▸ pk))⟩
  · obtain ⟨u, hu, c, d⟩ := r.exit isOpen_interior pk
      (fun h => (hk (interior_subset h)).2.2 rfl)
    rw [isOpen_interior.frontier_eq] at hu
    exact ⟨u, hp.middle dz (c.mono inter_subset_left) d,
      c.temporal_lt (hgood.mono inter_subset_left) temp (fun e => hu.2 (e ▸ pk))⟩

variable {f : V 3 → ℝ}

lemma not_temporal (hg : SetUp g) (hs : SteadyMetric g) (hx : x ∈ basin g)
    (he : IsExtrOn f (basin g) x) :
    ¬ (ofSlice g).TemporalAt (fun p => f (sp p)) (tx 0 x) := by
  intro ht
  have h := Deep.stricto hx hg ht
  rw [sp_tx] at h
  obtain ⟨⟨_, a, lo⟩, _, b, hi⟩ := h
  exact he.elim (fun e => lo.not_ge (e (a.basin_mem hs))) (fun e => hi.not_ge (e (b.basin_mem hs)))

lemma not_spacelike (hg : SetUp g) (hs : SteadyMetric g) (hx : x ∈ basin g)
    (he : IsExtrOn f (basin g) x)
    (hc : ContDiffAt ℝ 1 (fun p => f (sp p)) (tx 0 x)) (ζ : V 4)
    (hz : ∀ v, fderiv ℝ (fun p => f (sp p)) (tx 0 x) v = ζ ⬝ᵥ v) :
    ¬ SpacelikeKer (g (tx 0 x)) ζ := by
  intro hk
  have hl := (hg.regular _ (Deep.mem hx)).sliced
  rcases hl.good.temporal_or_neg (hl.toLorentz.spacelikeKer_iff.mp hk) with h|h
  · exact not_temporal hg hs hx he (temporal_covector hc ζ hz h)
  · apply not_temporal hg hs hx he.neg
    apply temporal_covector hc.neg (-ζ) _ h
    intro v
    rw [fderiv_fun_neg, neg_apply, hz, neg_dotProduct]

public section

lemma resistance (hg : Geometry.Setup g rim stop) (hs : SteadyMetric g)
    (hx : x ∈ basin g) (he : IsExtrOn rad (basin g) x) :
    ¬ Radial g (rad x) ∧ ¬ SpacelikeKer (g (tx 0 x)) (tx 0 (angle x)) := by
  have hn : 0 < rad (sp (tx 0 x)) :=
    lt_of_lt_of_le (by norm_num [World.rim]) (Deep.mem hx).1
  constructor
  · exact fun h => not_temporal hg hs hx he
      ((radial_temporal_iff hn).mpr (h _ (by rw [sp_tx])))
  · exact not_spacelike hg hs hx he
      ((contDiffAt_rad (rad_pos_iff.mp hn)).comp _ contDiff_sp.contDiffAt) _
      (fun v => (radial_derivative hn v).trans (by rw [sp_tx]))

lemma support (hg : Geometry.Setup g rim stop) (hs : SteadyMetric g)
    (hx : x ∈ basin g) (ξ : V 3) (he : IsMaxOn (ξ ⬝ᵥ ·) (basin g) x) :
    ¬ SpacelikeKer (g (tx 0 x)) (tx 0 ξ) :=
  let a := (dotProductB ξ).comp (spCLM 3)
  not_spacelike (f := (ξ ⬝ᵥ ·)) hg hs hx (Or.inr he) a.contDiff.contDiffAt _ (by
    intro v
    change fderiv ℝ a (tx 0 x) v = _
    rw [tx_zero_dot, a.fderiv]
    rfl)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore
