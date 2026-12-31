module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Piano
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.High
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Port
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreOps
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

/-!
# Setting the stage

Geometry and comparison of the theater actually used.

* `mkCompareAPI`: the approximate station agrees exactly on the wedge
  with the one right after exterior gluing. And on larger regions we
  still have exact agreement from intermediate stages (fill to the cap;
  extend through the west annulus).
* `mkStageAPI`: setting for the spectral test at this station.
  We have (i) the geometry from these agreements (in particular outflow,
  including on the moving domains); (ii) uniform clearance of the wiring
  locus; (iii) estimates and jet bounds (from the piano stage and solar
  convergence, and from high regularity off the red ray at the fill stage).
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Filter Topology Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Uniform persistence of a periodic set in shallow dips -/

section
open SmoothBranching.Extensions

variable {a : ℕ} {R : Ref a} {M : Mold} {U : Set (V 4)}

private lemma compact_coords (h : R.OK)
    (hu : Function.Periodic (fun x => x ∈ U) (tx R.P 0))
    (hc : IsClosed U) (hs : U ⊆ R.chamber) :
    IsCompact (R.view.coord '' U) := by
  have hp : Function.Periodic R.view.coord (tx R.P 0) := by
    intro x; simp [Ref.view, View.slot, h.aligned.periodic _, sp_add]
  have ct : Continuous R.view.coord := continuous_iff_continuousAt.mpr fun x => by
    have w := Frame.diff_unchart (z := x) (h.aligned.hasDerivAt _).differentiableAt
      (h.aligned.good _).ok
    simpa [Frame.unchart, Ref.view, View.slot] using w.continuousAt.sp
  let K := (fun p => tx p.1 p.2) '' (Icc 0 R.P ×ˢ {x : V 3 | SmoothBranching.rad x ≤ R.R}) ∩ U
  have hk : IsCompact K :=
    ((isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)).inter_right hc
  convert hk.image ct using 1
  apply Set.Subset.antisymm _ (image_mono inter_subset_right)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico h.aligned.pos (x 0) 0
  let y := x + n • tx R.P 0
  have hy : y ∈ U := (hu.zsmul n x).mpr hx
  have yt : y 0 ∈ Ico 0 R.P := by simpa [y] using hn
  exact ⟨y, ⟨⟨(y 0, sp y), ⟨Ico_subset_Icc_self yt, (hs hy).2⟩, tx_sp y⟩, hy⟩, hp.zsmul n x⟩

private lemma margin_ev {c : Hy View} (b : M.Built R)
    (hu : Function.Periodic (fun x => x ∈ U) (tx R.P 0))
    (hc : IsClosed U) (hs : U ⊆ R.chamber) (g : Close R c)
    (f : V 3 → ℝ) (ct : Continuous f) (pos : ∀ x ∈ U, 0 < f (R.view.coord x)) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (∀ x ∈ U, ε < f (c.coord x)) := by
  rcases U.eq_empty_or_nonempty with rfl | hu'
  · exact ⟨1, by norm_num, .of_forall fun _ hx => hx.elim⟩
  have k := compact_coords b.ok hu hc hs
  obtain ⟨_, ⟨x,hx,rfl⟩, hm⟩ := k.exists_isMinOn (hu'.image _) ct.continuousOn
  obtain ⟨ε, p, le⟩ := exists_between (pos _ hx)
  refine ⟨ε, p, ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_⟩
  obtain ⟨z, hz, hn⟩ := near_of_isCompact k (x := R.view.coord y)
    (hy.mono fun h => ⟨_, h, rfl⟩)
  have hc' : Near (𝓝 z) (c.coord y) := hn.trans_dist <| by
    rw [near_zero_iff]
    simpa only [dist_comm (R.view.coord _) _, dist_eq_norm] using g.value _ (hy.mono fun h => hs h)
  exact (hc'.map_nhds ct.continuousAt).open isOpen_Ioi (le.trans_le (hm hz))

private lemma retains_bar (b : M.Built R) {l : ℝ} (hl : |l - M.lo| ≤ 2)
    (n : Mold.Shape) {d ε z v : ℝ} (hd : d ≤ ε / (8 * (M.hi - M.lo + 2)))
    (hz : 0 ≤ z) (hv : ε < z * (M.hi + 0 - z ^ M.δ) - v) (hε : 0 < ε) :
    v < M.bar 0 l n d z := by
  rcases le_total (8*d) z with h | h
  · rw [M.bar_large _ _ _ h]
    exact sub_pos.mp (hε.trans hv)
  apply lt_of_lt_of_le _ (Mold.le_bar (b.level_le (by norm_num) hl) _ _ hz)
  have hp : 0 < M.hi - M.lo + 2 := by linarith only [b.lo, b.hi]
  have m : z * (M.hi - l) ≤ ε := calc
    _ ≤ z * (M.hi - M.lo + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hl).1]) hz
    _ ≤ 8 * d * (M.hi - M.lo + 2) := mul_le_mul_of_nonneg_right h hp.le
    _ ≤ ε := by
      have d' := (le_div_iff₀ (by positivity)).mp hd
      linarith only [d']
  linarith only [m, hv]

private lemma retains {c : Hy View} (b : M.Built R)
    (hu : Function.Periodic (fun x => x ∈ U) (tx R.P 0))
    (hc : IsClosed U) (hx : U ⊆ M.D R.view (-2) (-2))
    (g : Close R c) (r : Ev (c.r = R.r)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ M.d₀ ∧
      Ev (∀ l n p, |l - M.lo| ≤ 2 → 0 ≤ p → ∀ x ∈ U,
        p * Real.exp (R.r.κ * x 0) ≤ δ → x ∈ M.moving c (-1) 0 l n p) := by
  have hs : U ⊆ R.chamber := fun x h => ⟨rad_nonneg _,
    (b.inside _ ((le_of_lt (hx h).1).trans (by norm_num))).le⟩
  have w : R.r.Weights := b.core_valid.weights
  let z := fun y : V 3 => R.r.rho (sp y)
  let f := fun y => max (‖y‖ - M.rad)
    (z y * (M.hi + 0 - z y ^ M.δ) - y 0)
  have ct : Continuous f := by
    have cz : Continuous z := w.continuous_rho.comp continuous_sp
    exact (continuous_norm.sub continuous_const).max <|
      (cz.mul (continuous_const.sub
        (cz.rpow_const (fun _ => .inr b.core_valid.δ.1.le)))).sub (continuous_apply _)
  have pos (x) (h : x ∈ U) : 0 < f (R.view.coord x) := by
    rcases le_or_gt ‖R.view.coord x‖ M.rad with le | lt
    · refine lt_max_of_lt_right (sub_pos.mpr <|
        lt_of_lt_of_le (((M.mem_D ..).mp (hx h)).2 le)
          (mul_le_mul_of_nonneg_left ?_ (w.rho_nonneg _)))
      exact sub_le_sub (by linarith only) le_rfl
    · exact lt_max_of_lt_left (sub_pos.mpr lt)
  obtain ⟨ε, he, ok⟩ := margin_ev b hu hc hs g f ct pos
  have hp : 0 < M.hi - M.lo + 2 := by linarith only [b.lo, b.hi]
  refine ⟨min M.d₀ (ε / (8 * (M.hi - M.lo + 2))), lt_min b.pos (by positivity), min_le_left .., ?_⟩
  filter_upwards [ok, r] with i ok r l n p hl _ x h hd
  refine ⟨lt_trans (a:=M.f x) (b:=(-2)) (c:=(-1)) (hx h).1 (by norm_num), fun le => ?_⟩
  rw [Mold.scale, View.ρ, r, Mold.clip_eq_small b.pos (le_min_iff.mp hd).1]
  refine retains_bar b hl n (le_min_iff.mp hd).2 (w.rho_nonneg _) ?_ he
  exact (lt_max_iff.mp (ok x h)).resolve_left (not_lt.mpr ((sub_nonpos.mpr le).trans he.le))

end

/-! ## Taking limits in comparisons -/

section
open Branching.Ha SmoothBranching.Ha Branching.Ground SmoothBranching.Ground

variable {θ : Turf} {s t : Set (V 4)} {j : ℕ}

private lemma iso_cd {u : Ground (Ten ℝ)} (h : (Iso θ.sound univ).mem u)
    (hj : j < θ.sound) : ContDiff ℝ j u.uncurry :=
  let ⟨_, h⟩ := h
  contDiff_iff_contDiffAt.mpr fun _ => (Iso_class (Iso_of_le h hj) isOpen_univ).at trivial

private lemma j2_cont {u : Ground (Ten ℝ)} (h : (Iso θ.sound univ).mem u)
    (hj : 2 < θ.sound) : Continuous u.j2.uncurry := by
  rw [uncurry_j2]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (WJ.j2_cd (m := 0) (iso_cd h hj).contDiffAt (by decide)).continuousAt

private lemma same [Cusp.Engine] {τ : Take θ} (h : τ.Basic) {b c : Band θ}
    (hb : (Iso θ.sound univ).mem b.u)
    (hc : (Iso θ.sound univ).mem c.u)
    (hu : EqOn b.u.uncurry c.u.uncurry s) (hs : IsOpen s)
    (ht : t ⊆ closure s) (hl : τ.setup.locus ⊆ t)
    (slots : b.slots = c.slots) (page : b.page = c.page) :
    Same (b.take τ) c t := by
  have hi : 2 < θ.sound := by unfold Turf.sound; upar at h.valid.tower
  have j : EqOn b.u.j2.uncurry c.u.j2.uncurry t := by
    refine (EqOn.closure ?_ (j2_cont hb hi) (j2_cont hc hi)).mono ht
    rw [uncurry_j2, uncurry_j2]
    exact fun _ hx => WJ.j2_congr (hu.eventuallyEq_of_mem (hs.mem_nhds hx))
  have j₁ : EqOn b.u.j1.uncurry c.u.j1.uncurry (τ.scene.region univ) := by
    have sub : τ.scene.sensors ⊆ t := by
      rw [h.shrink, Setup.shrink_sensors]
      exact union_subset_iff.mp hl |>.1
    exact fun _ hx => congrArg Prod.fst (j (sub hx.1))
  have sh : Shape ⊤ τ.scene :=
    ⟨⟨h.studio.setup.smooth, h.studio.paint⟩, h.studio.timed,
      h.studio.setup.periodic.span_pos⟩
  have e : τ.scene.env b.u = τ.scene.env c.u :=
    funext fun _ => sh.env_congr .univ _ j₁ trivial
  refine ⟨slots, congrArg (Page.long θ) page, ?_, ?_, j, e,
    fun v => funext fun _ => sh.denvξ_congr .univ _ j₁ (fun _ _ => rfl) (fun _ _ => rfl) trivial, ?_⟩
  · exact (hu.closure (iso_cd hb hi).continuous (iso_cd hc hi).continuous).mono ht
  · intro k hk
    refine (EqOn.closure ?_ ((iso_cd hb hk).continuous_iteratedFDeriv le_rfl)
      ((iso_cd hc hk).continuous_iteratedFDeriv le_rfl)).mono ht
    exact fun _ hx => ((hu.eventuallyEq_of_mem (hs.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds
  · intro x hx
    simp only [Ground.uncurry, Scene.lc, Doctrine.lc, Doctrine.state, Band.take]
    change orthodox.form.lin ((τ.scene.env b.u).uncurry x, b.u.j2.uncurry x) =
      orthodox.form.lin ((τ.scene.env c.u).uncurry x, c.u.j2.uncurry x)
    rw [e, j hx]

/-- Monotonicity with respect to ordinary barrier level. -/
public lemma inner_subset {M : Mold} {c : View} {u v u' v' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') (hr : ∀ x, 0 ≤ c.ρ x) : M.D c u v ⊆ M.D c u' v' := by
  intro x hx
  rw [M.mem_D] at hx ⊢
  refine ⟨lt_of_lt_of_le hx.1 hu, fun h => (hx.2 h).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (by gcongr) (hr _)

/-- Transfer the wedge of comparison to a larger mold. -/
public lemma refines_subset {M M₀ : Mold} (h : M.Refines M₀) {c : View}
    (hr : ∀ x, 0 ≤ c.ρ x) : M.D c (-1) 0 ⊆ M₀.D c 1 1 := by
  rw [h.D_eq (u' := 1) c (by norm_num) (by norm_num)]
  exact inter_subset_left.trans (inner_subset le_rfl (by norm_num) hr)

private lemma chamber_iff (s : Show θ) (x) :
    x ∈ s.ref.chamber ↔ sp x ∈ ki :=
  ⟨fun h => h.2, fun h => ⟨rad_nonneg _, h⟩⟩

private lemma compare_point [Cusp.Engine] {s : Show θ} (h : s.Basic)
    {p w f a : Band θ} {M : Mold} {c : View} {ε : ℝ}
    (fit : M.Fit s.ref c ε)
    (loc : s.setup.locus ⊆ M.D c (-2) (-2))
    (pw : Band.Housed p w) (wf : Next.West.Echo M w f)
    (fa : Fill.Same (M.D c 2 0) f a)
    (hp : (Iso θ.sound univ).mem p.u)
    (hw : (Iso θ.sound univ).mem w.u)
    (hf : (Iso θ.sound univ).mem f.u)
    (ha : (Iso θ.sound univ).mem a.u) :
    Same (p.take s.toTake) w s.ref.chamber ∧
    Same (p.take s.toTake) f (closure (M.cap (-1))) ∧
    Same (p.take s.toTake) a (closure (M.D c (-1) 0)) := by
  have cap : M.cap (-1) ⊆ s.ref.chamber := fun x hx =>
    ⟨rad_nonneg _, (fit.built.inside x ((le_of_lt hx).trans (by norm_num))).le⟩
  have hr (x) : 0 ≤ c.ρ x := (fit.valid (w := 0) (by norm_num)).weights.rho_nonneg _
  have lw : s.setup.locus ⊆ M.D c (-1) 0 :=
    loc.trans (inner_subset (by norm_num) (by norm_num) hr)
  have lc : s.setup.locus ⊆ M.cap (-1) := fun _ hx => (lw hx).1
  have w' : Same (p.take s.toTake) w s.ref.chamber :=
    same h hp hw (pw.u.mono interior_subset) isOpen_interior
      (fun _ hx => closure_sp_ki ((chamber_iff s _).mp hx))
      (lc.trans cap) pw.slots pw.page
  have sp := pw.slots.trans wf.slots
  have pp := pw.page.trans wf.page
  have f' : Same (p.take s.toTake) f (closure (M.cap (-1))) := by
    refine same h hp hf (s := M.cap (-1)) (fun x hx => ?_)
      (fit.roomy_cap (by norm_num)).isOpen subset_rfl (lc.trans subset_closure) sp pp
    exact (w'.u (cap hx)).trans (wf.u (show M.f x < 0 from lt_trans (b := -1) hx (by norm_num)))
  refine ⟨w', f', same h hp ha (s := M.D c (-1) 0) (fun x hx => ?_)
    (fit.roomy_D (by norm_num) (by norm_num)).isOpen subset_rfl (lw.trans subset_closure)
    (sp.trans fa.slots) (pp.trans fa.page)⟩
  exact (f'.u (subset_closure hx.1)).trans (fa.u (inner_subset (by norm_num) le_rfl hr hx))

end

open Port.Control.Base (show0)
open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

section
variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Ray.Layout] [Plan] [Ray.Layout.Suit] [Mount]
  [Wrap.Data] [Cusp.Engine]

public theorem mkCompareAPI [Next.West] [Fill.Data] [Fill.Aux] [MoldAPI] [Spot]
    [Wrap.API] [Piano.API] [Next.West.API] [Fill.API] [Aperture.API] :
    CompareAPI where
  compare {e p _ _} h := by
    have ep := Piano.good h.valid
    have ew := Next.West.good h.valid
    have ef := Fill.grown h.valid
    have ea := Aperture.good h.valid
    obtain ⟨_, _, fits⟩ := ef.built.fits
    have fit := fits _ ((Wrap.API.metadata h.valid).pose p h.six).reg.close
    suffices Ev (Same (trial p) ((Next.West.arc e).fn p) (show0 e).ref.chamber ∧
        Same (trial p) ((Fill.arc e).fn p) (closure ((Fill.rim e).cap (-1))) ∧
        Same (trial p) ((Aperture.band e).fn p)
          (closure ((Fill.rim e).D (Aperture.view e p) (-1) 0))) from
      ⟨this.mono And.left, this.mono fun a => a.2.1, this.mono fun a => a.2.2⟩
    filter_upwards [fit, ef.locus_current p h.six, ep.fn p h.wider, ew.echo.fn p h.wider,
      (ef.extension p h.six).same, (ep.house.chair p h.wider).u.mem,
      (ew.round.chair p h.wider).u.mem, (ef.round.chair p h.six).u.mem,
      (ea.round.chair p h.six).u.mem] using
      fun _ => compare_point (Spot.on h.valid).toBasic

end

/-! ## Transferring registration -/

section
open scoped SmoothBranching.Ultra.Grow
variable {a : ℕ} {R : Ref a} {x : Hy (V 4)}

private lemma small_coord (h : R.OK)
    (hx : ‖x - (R.s (x 0)).pt (x 0)‖ ≺ 1) {s : Hy (Frame.Slot a)}
    (hs : ‖s - R.s (x 0)‖ ≺ 1) :
    Near (𝓝 0) (s.inv (sp x)) := by
  have hc : Continuous R.s :=
    continuous_iff_continuousAt.mpr fun t => (h.aligned.hasDerivAt t).continuousAt
  obtain ⟨_, ⟨t, _, rfl⟩, hn⟩ := near_of_isCompact
    ((isCompact_Icc (a := 0) (b := R.P)).image hc) (x := R.s (x 0))
    (.of_forall (by
      intro
      obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico h.aligned.pos (x 0) 0
      rw [zero_add] at hn
      exact ⟨_, Ico_subset_Icc_self hn, h.aligned.periodic.zsmul n _⟩))
  have sn : Near (𝓝 (R.s t)) s :=
    hn.trans_dist (by rw [near_zero_iff]; simpa only [dist_comm (R.s _) _, dist_eq_norm] using hs)
  have yn : Near (𝓝 ((R.s t).X 0)) (sp x) := by
    have hc' : Continuous (fun p : Frame.Slot a => p.X 0) :=
      ((Frame.Slot.lin_X 0).mk' _).continuous_of_finiteDimensional
    have nz := (show Near (𝓝 0) (x - (R.s (x 0)).pt (x 0)) from
      tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr hx)).map_nhds continuous_sp.continuousAt
    refine (hn.map_nhds hc'.continuousAt).trans_dist ?_
    simpa [Frame.Slot.pt, sp_sub, dist_comm ((R.s _).X _) _, dist_eq_norm] using nz.norm
  have ok := (h.aligned.good t).ok
  have n := (sn.prodMk yn).map_nhds
    (Frame.Slot.cd_inv (k := 0) contDiffAt_fst contDiffAt_snd ok).continuousAt
  simpa [ok.inv_X] using n

private lemma slots_congr {r : Hy Frame.Rates}
    {s s' : Hy (ℝ → Frame.Slot a)} (hc : CloseSlots R r s)
    (e : Ev (s = s')) :
    CloseSlots R R.r s' where
  rates := by simp; ugrow []
  diff := (hc.diff.and e).mono fun ⟨d, he⟩ => he ▸ d
  value t := fun le => (hc.value t) (le.congr (.of_forall rfl) (e.mono fun h => by rw [h]))
  derivative t := fun le => (hc.derivative t) (le.congr (.of_forall rfl) (e.mono fun h => by rw [h]))

private lemma honed_congr {c : Hy View} {g g' : Hy Bichar.Met}
    (h : Honed R c g x) (e : Ev (g x = g' x)) :
    Honed R c g' x where
  close := fun le => h.close (le.congr (.of_forall rfl) (e.mono fun h => by rw [h]))
  symm := (h.symm.and e).mono fun ⟨d, he⟩ => he ▸ d
  aligned hx := by
    obtain ⟨s, v, hc, hd, he, hi, hr⟩ := h.aligned hx
    exact ⟨s, v, hc, hd, he, hi.congr (e.mono fun h => by rw [h]) (.of_forall rfl), hr⟩

end

/-! ## Regularity of the LC -/

section

open Branching.Ha SmoothBranching.Ha
open scoped ContDiff

private lemma near_limited {Y : Type} [SeminormedAddCommGroup Y] {p : Y} {y : Hy Y}
    (h : Near (𝓝 p) y) : ‖y‖ ≲ 1 := by
  obtain ⟨C, _, hc⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, by simpa [abs_of_nonneg (norm_nonneg _)] using hc.mono (fun hz => hz.le)⟩

private lemma jet_of_limit {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Budget) (k : ℕ) {f : Hy (V 4 → Y)} {g : V 4 → Y}
    {x : V 4} {y : Hy (V 4)}
    (h : TendsCAt ∞ uf @f g x) (hy : Near (𝓝 x) y) :
    JetAt b k 1 f y := by
  have h := h.of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
  have ha := hy.index_pair.map (h.tendsto_jnorm le_rfl)
  obtain ⟨C, _, hc⟩ := ha.bounded
  exact ⟨h.ev_contDiffAt hy (by simp), b.of_bound (bound_one_iff.mpr ⟨C, hc.mono fun hz => hz.le⟩)⟩

private lemma jet_lc [ClipAPI] {s : Scene} {u : Hy (Ground (Ten ℝ))}
    {x : V 4} {y : Hy (V 4)} (hy : Near (𝓝 x) y)
    {b : Budget} {k : ℕ} {g : V 4 → Reduced.Param} {a : Ten ℝ}
    (hp : TendsCAt ∞ uf (fun _ => (s.env u).uncurry) g x)
    (ha : Reduced.Good a)
    (hn : Near (𝓝 a) (u.uncurry y))
    (hu : JetAt b (k+2) 1 u.uncurry y) :
    JetAt b k 1 (s.lc u).uncurry y := by
  obtain ⟨γ, hγ⟩ := (ClipAPI.eventually_safe (K := {a}) isCompact_singleton
    (by simpa using ha)).exists
  have hsafe := hn.open (ClipAPI.isOpen_safe γ) (hγ a rfl)
  have js : JetAt b k 1 (s.state u).uncurry y :=
    (jet_of_limit b k hp hy).prodMk
      ((jet_j2 hu).congr (.of_forall (.of_forall fun _ =>
        congrFun (Ground.uncurry_j2 _) _)))
  have ja := (ClipAPI.regular γ).jet_lin js.val
    (near_limited ((hp.near hy).prodMk hn))
  refine (js.comp_left (ja k) (.const _)).congr ?_
  filter_upwards [hsafe, hu.cd] with i hyes hcd
  exact (hcd.continuousAt.eventually ((ClipAPI.isOpen_safe γ).mem_nhds hyes)).mono
    (fun z hz => (ClipAPI.lin_eq (z := (s.state u).uncurry z) hz).symm)

end

private lemma off_tip {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
    {x : V 4} (hx : x ∈ M.D R.view (-1) 0) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    ¬dist (sp y) (R.s (y 0)).ray.1 ≺ 1 := by
  have ht := b.ok.aligned
  have hc : Continuous (fun p : Frame.Slot a => p.X 0) :=
    ((Frame.Slot.lin_X 0).mk' _).continuous_of_finiteDimensional
  have hd : Continuous R.s :=
    continuous_iff_continuousAt.mpr fun t => (ht.hasDerivAt t).continuousAt
  intro he
  have n := hy.map_nhds <|
    (continuous_sp.dist (hc.comp (hd.comp (continuous_apply 0)))).continuousAt
  have eq : sp x = (R.s (x 0)).X 0 :=
    dist_eq_zero.mp (tendsto_nhds_unique n (near_zero_iff.mpr he))
  have eq' : R.view.coord x = 0 := by
    change (R.s _).inv (sp x) = _
    rw [eq, (ht.good _).ok.inv_X]
  have hr := ((M.mem_D ..).mp hx).2 (by rw [eq', norm_zero]; exact b.rad_pos.le)
  simp [View.v, View.ρ, eq', Frame.Rates.rho] at hr

private lemma lc_periodic [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.Basic) :
    Function.Periodic (τ.scene.lc τ.u).uncurry (tx τ.P 0) := by
  intro x
  dsimp [Ground.uncurry]
  rw [sp_add, sp_tx, add_zero]
  exact congrFun (h.studio.periodic.lc Ha.orthodox h.periodic.u _) _

/-! ## The actual theater -/

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Ray.Layout] [Plan] [Ray.Layout.Suit] [Mount]
  [Wrap.Data] [Next.West] [Fill.Data] [Fill.Aux] [Cusp.Engine]
variable [Spot] [Wrap.API] [Fill.API] [CompareAPI] [Solar.Morning] [MoldAPI]
  {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop}

local notation "N" => hall p z pin
local notation "base" => show0 e

private lemma lc_reg [Ha.ClipAPI] (h : Active p z pin) :
    Dual.Reg (N).ω (e.θ.S + 2000) (N).real (N).region := by
  have ext := Fill.grown h.valid
  have st := Spot.on h.valid
  have md := ((Wrap.API.metadata h.valid).pose p h.six)
  have sh := h.compare
  rintro y ⟨x, hx, hy⟩
  have inw : Ev (y ∈ (N).wedge) :=
    (ext.built.persists (by norm_num) (by norm_num) md.reg.close
      (k := 0) (by simpa using near_iff.mp hy)).1 hx
  have gx := st.studio.good (x 0) (sp x)
    (ext.built.inside _ ((le_of_lt hx.1).trans (by norm_num))).le
  have hn := (Solar.Morning.piano h.valid p h.wider).raw x trivial
  refine jet_lc hy (g := (Exterior.board e).key.param) ?_ gx (hn.near hy) ?_
  · refine (md.tends_param x).congr ?_ .rfl
    have e : Ev (Wrap.param e (Exterior.board e) p =
        ((N).τ.scene.env (N).τ.u).uncurry) :=
      sh.aperture.mono fun h => congrArg Ground.uncurry h.env.symm
    exact (tendsto_fst.eventually e).mono fun v hv => congrFun hv v.2
  · have hy' : Ev (SmoothBranching.rad (sp y) ≤ 0.134) := by
      filter_upwards [inw] with i hw
      exact ((ext.built.inside _ ((le_of_lt hw.1).trans (by norm_num))).le :
        SmoothBranching.rad _ ≤ 0.133).trans (by norm_num [Show.ref])
    refine ((ext.away p h.six y hy' (off_tip ext.built hx hy)).1.of_le
      (.of_forall (by intro; unfold Fill.order; upar at st.valid.tower))).congr ?_
    obtain ⟨_, _, fit⟩ := ext.built.fit
    filter_upwards [sh.fill, inw] with i hs hw
    exact hs.u.eventuallyEq_of_mem (mem_of_superset
      ((fit.roomy_cap (by norm_num)).isOpen.mem_nhds hw.1) subset_closure)

variable [Ha.ClipAPI] [Tracks] [Piano.PlayAPI] [Piano.ReportAPI] [Plan.API]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [Port.Control.RenderBaseAPI]

private lemma staged (h : Active p z pin) : (N).Stage := by
  have em := Wrap.API.metadata h.valid
  have ext := Fill.grown h.valid
  have md := em.pose p h.six
  have s := (Spot.on h.valid).toBasic
  have sh := h.compare.aperture
  have lit := Solar.Morning.piano h.valid p h.wider
  have slot : Ev (Wrap.frame e p = (N).slot) :=
    sh.mono fun e => funext fun t =>
      congrArg Cusp.Slots.frame (congrFun e.slots.symm t)
  have rr : Ev (∀ x, 0 ≤ (N).view.ρ x) := by
    have w : (N).R.r.Weights := ext.built.core_valid.weights
    have he : Ev ((N).view.r = (N).R.r) := md.reg.rates
    exact he.mono fun e x => by rw [View.ρ, e]; exact w.rho_nonneg _
  have basic : Ev (N).τ.Basic := (Piano.playing h.valid p h.wider).mono fun x => x.toBasic
  have exp : Real.exp (-2 * (base).γ * (base).P) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg ?_ s.aligned.valid.κ_pos.le)) s.aligned.pos.le)
    unfold Turf.α; positivity
  have zl : Ev (‖z‖ ∈ Icc (Real.exp (-2 * (base).γ * (base).P))
      (max 1 (Album.Base.R e))) := by
    by_cases hp : pin
    · obtain ⟨_, hz⟩ := h.pin hp
      exact hz.mono fun u => ⟨u.2.2.1.1, le_max_of_le_right u.2.2.1.2⟩
    · exact (h.control hp).mono fun u => by rw [u]; exact ⟨exp, le_max_left ..⟩
  refine {
    built := ext.built
    radius := rfl
    close := md.reg.close
    closeSlots := slots_congr md.reg.close_slots slot
    periodic := md.reg.coord_periodic
    rates := .of_forall rfl
    rates_view := md.reg.rates
    coord := ?_
    chamber := ?_
    honed := ?_
    rho_nn := rr
    locus_cap := .of_forall fun hx => (ext.locus hx).1
    locus := ?_
    basic := basic
    priced := Piano.priced h.valid p h.wider h.tune
    real_per := basic.mono fun s => lc_periodic s
    reg_real := lc_reg h
    off := .of_forall (Spot.off h.valid)
    wave := .of_forall fun _ => rfl
    venue := add_pos (Plan.API.good h.valid).venue_pos (by norm_num)
    z_lower := zl.mono fun u => u.1
    z_upper := bound_one_iff.mpr ⟨_, zl.mono fun u => by rw [abs_norm]; exact u.2⟩ }
  · intro x hx
    obtain ⟨δ, hp, eq⟩ := em.align
    have zn := small_coord ext.built.ok hx (md.reg.close_slots.value (x 0))
    have small : Ev (‖(Wrap.frame e p (x 0)).inv (sp x)‖ < δ) :=
      zn.open (isOpen_lt continuous_norm continuous_const) (by simpa using hp)
    filter_upwards [md.reg.left, eq p h.six, md.reg.coord, md.reg.frame_ok, slot, small] with
      i left eq ec ok st sm
    rw [← st]
    let v := (Wrap.frame e p (x 0)).inv (sp x)
    have xt : Wrap.X e p (tx (x 0) v) = x := by
      rw [Wrap.X, Frame.chart_tx, (ok _).X_inv, tx_sp]
    have zx : Wrap.Z e p x = Frame.chart (base).ref.s (tx (x 0) v) :=
      (congrArg (Wrap.Z e p) ((eq (tx (x 0) v) (by rwa [sp_tx])).trans xt).symm).trans
        (left _)
    change (Aperture.view e p).coord x = v
    rw [ec, Function.comp_apply, zx, Frame.chart_tx]
    change ((base).ref.s _).inv (sp (tx _ _)) = _
    rw [sp_tx, tx_zero]
    exact (s.aligned.good _).ok.inv_X _
  · intro x hx
    refine ⟨?_, .of_forall (Reduced.decode_sym _)⟩
    have hs := (Port.Control.RenderBaseAPI.rendered h.valid).bare.story
    have ki := hx.mono (fun e => (chamber_iff base _).mp e)
    have eq : Ev ((N).R.g x = Ha.met (base).u x) :=
      ki.mono fun h => hs.mantle.i x h
    intro le
    have hc := lit.metric x ki
    exact hc (pulse.sub.of_bound (le.congr (.of_forall rfl) (eq.mono fun e => by rw [e]; rfl)))
  · intro x hx
    refine honed_congr (md.honed x ?_) ?_
    · filter_upwards [hx, rr] with i hx hr
      exact closure_mono (refines_subset ext.refines hr) hx
    · filter_upwards [hx, sh] with i hx hs
      exact congrArg Reduced.decode (hs.u hx).symm
  · obtain ⟨_, _, ht⟩ := s.studio.setup.timed
    refine retains ext.built ?_ ht.isClosed_locus ext.locus md.reg.close md.reg.rates
    intro x
    simpa only [Int.cast_one, one_mul, Show.ref] using propext (s.studio.setup.periodic.locus (z := x) 1)

public theorem mkStageAPI [Booking] [Roster] : StageAPI where
  stage h := by
    obtain ⟨_, _, _, ha, rfl⟩ := book_iff.mp h
    exact staged ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Dual.mkCompareAPI Stabilization.Branching.Stab.Laser.Dual.mkStageAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
