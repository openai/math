module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLineDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorReference -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Exterior arc geometry for station rulings

These arcs run from below the inlet to safely post, with bounded lengths.
They cross the post level transversally with a uniform positive derivative.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open Cyl Ray Set

-- begin internal

namespace Line

open Filter Topology

def vel (g : GField) (t : ℝ) (z : Phase 3) : X 4 :=
  event 1 (rhs g 0 t z)

/-! ### Transversality at exterior post level

A null segment back to the rim, starting on the horizon, is not a
generator. The strict slope passes to near-crossings against the post
marker, by C¹ convergence to the horizon certificate.
-/

lemma rad_event (t : ℝ) (z : Phase 3) : rad (event t z) = len z.1 := by
  simp [rad, event]

lemma crosses {g : GField} {h : Horizon} {f : X 4 → ℝ} {c : ℝ}
    (hg : GoodSide 2 .outer g) (hh : IsHorizon 2 .outer g univ h)
    (hf : Cert 1 .outer g univ h f c)
    {t u : ℝ} {z : Phase 3} (hz : Segment g t u z (tube 1))
    (rim : len (dflow g t u z).1 = 1) (ht : f (event t z) = 0.25) :
    fderiv ℝ f (event t z) (vel g t z) < 0 := by
  have h0 := (hf.eq _ trivial hz.start).mp ht
  have hm : event u (dflow g t u z) ∈ tube 1 := hz.mem
  have r := (rad_event u _).trans rim
  have h1 := (hf.rim _ trivial hm (r ▸ by norm_num)).trans r
  have hne : t ≠ u := by
    rintro rfl
    rw [dflow_self] at h1
    exact absurd (ht.symm.trans h1) (by norm_num)
  have off : (t, dir z) ∉ horSet .outer h := by
    rw [← hh.barrier_segment hg hz hne h0, ← hf.eq _ trivial hm, h1]
    norm_num
  have le : (1 : ℕ∞) ≤ 2 := by decide
  have neg := (hh.of_le le).barrier_transverse (hg.of_le le)
    hz.flows.start.snd_ne trivial h0 off
  rw [Side.sign, one_mul] at neg
  rw [hf.df (hh.of_le le) h0]
  exact mul_neg_of_pos_of_neg (hf.pos.trans_le (hf.slope _ trivial hz.start h0.ge)) neg

structure FromRim (B : ℝ) (g : GField) (t u : ℝ) (z : Phase 3) : Prop where
  short : u - t ∈ Icc (-B) B
  seg : Segment g t u z (tube 1)
  rim : len (dflow g t u z).1 = 1
  unit : freq z = 1

/-- Uniform positive post slope near post zero on rays coming from the rim,
tested here on one limiting trajectory at a time. -/
lemma positive
    {B : ℝ} {g : ℋ GField} {p : ℋ (X 4 → ℝ)}
    {g₀ : GField} {h : Horizon} {f : X 4 → ℝ} {c : ℝ}
    (hg : Ev (GoodSide 2 .outer g)) (hg₀ : GoodSide 2 .outer g₀)
    (hh : IsHorizon 2 .outer g₀ univ h) (hf : Cert 1 .outer g₀ univ h f c)
    {t u : ℋ ℝ} {z : ℋ (Phase 3)} (hz : Ev (FromRim B g t u z))
    {A : ℋ ℝ} {t₀ : ℝ} (ta : Cv (t-A) t₀)
    (met : MetCmp 1 g A g₀) (cmp : CertCmp 1 p A (fun x => 0.25 - f x))
    {ε : ℋ ℝ} (tiny : Cv ε 0) (hit : Ev (|p (event t z)| ≤ ε)) :
    Ev (ε ≤ fderiv ℝ p (event t z) (vel g t z)) := by
  -- Take limits of normalized momenta after recentering in time.
  have space : Ev (z.1 ∈ ball 1) := by
    evt [hz]
    simpa [tube, ball, event] using hz.seg.start
  obtain ⟨d, _, dc⟩ := exists_cv_mem isCompact_Icc (hz.mono fun h => h.short)
  have uc : Cv (u-A) (d + t₀) := by simpa using dc.add ta
  obtain ⟨y, _, yc⟩ := exists_cv_mem (ball_compact 1) space
  obtain ⟨q, _, qc⟩ := exists_cv_mem (ball_compact 1)
    (x := z.2) (hz.mono fun h => h.unit.le)
  let z₀ := (y, q)
  have zc : Cv z z₀ := yc.prodMk_nhds qc
  have ne : z₀.2 ≠ 0 := by
    have eq : freq z₀ = 1 := tendsto_nhds_unique
      ((qc.post continuous_len.continuousAt).congr_ev (hz.mono fun h => h.unit)) cv_const
    exact freq_pos.mp (eq.symm ▸ one_pos)
  obtain ⟨seg, _, endCv, _⟩ := MetCmp.segment (k := 0) met hg hg₀ ta uc zc ne
    (hz.mono fun h => h.seg)
  have rim : len (dflow g₀ t₀ (d+t₀) z₀).1 = 1 := tendsto_nhds_unique
    ((Cv.post endCv.val.fst_nhds continuous_len.continuousAt).congr_ev
      (hz.mono fun h => h.rim)) cv_const
  have pc := cmp ta yc space
  have level : f (event t₀ z₀) = 0.25 := by
    have h : |0.25 - f (event t₀ z₀)| ≤ 0 := le_of_tendsto_of_tendsto pc.val.abs tiny hit
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

  have rhsC := (cvJet_rhs (k := 0) (hz.mono fun h => h.seg.flows.start) seg.flows.start qc
    (met ta yc space) (CvJet.const cv_const)).val
  have velC : Cv (vel g t z) (vel g₀ t₀ z₀) := tendsto_event cv_const rhsC
  refine (tiny.eventually_lt ((pc.fderiv_cv le_rfl).clm_apply velC) ?_).mono fun _ h => h.le
  rw [fderiv_const_sub, neg_apply, neg_pos]
  exact crosses hg₀ hh hf seg rim level

/-! ### Convergence against flatStation -/

lemma post_cmp [Epoch] {A : ℋ ℝ}
    (h : CertCmp 1 (cert .outer) A (refCert .outer))
    (err : (View.of H (tube 1)).Low 1 (-9 * υX)
      (fun x => postX .outer x - (0.25 - cert .outer x))) :
    CertCmp 1 (postX .outer) A (fun x => 0.25 - refCert .outer x) := by
  intro t u y z ht hy hm
  have mem : Ev (X.cons t y ∈ tube 1) := by simpa [tube, ball] using hm
  have diff : CvJet 1 (fun x => postX .outer x - (0.25 - cert .outer x))
      (X.cons t y) (fun _ => 0) (X.cons u z) := by
    refine ⟨err.uc _ mem, contDiffAt_const, fun w hw => ?_⟩
    rw [pds_zero]
    exact Scale.Bd.cv_of_neg ((err.jet w (by exact_mod_cast hw)).of_val _ mem)
      (mul_neg_of_neg_of_pos (by norm_num) (Epoch.tiny_pos _))
  simpa using diff.add ((CvJet.const (a₀ := 0.25) cv_const).sub (h ht hy hm))

structure Base [Epoch] [Cur] : Prop where
  good : Cyl.Good 3 station.G
  pos : 0 < station.L
  period : ∀ s, Periodic (station.G s) station.L

lemma Base.wide [Epoch] [Cur] (h : Base) : Cyl.Good 3 station.wide :=
  CoreModel.wide_good (k := 3) h.good h.pos h.period

lemma wide_cmp [Epoch] (hb : Ev Base) {s : Side} {A : ℋ ℝ}
    (m : MetCmp 1 (station.G s) A (flatStation.G s)) :
    MetCmp 1 (station.wide s) A (flatStation.G s) := by
  intro t u y z ht hy hm
  have orig := m ht hy hm
  have mem : Ev (X.cons t y ∈ tube 1) := by simpa [tube, ball] using hm
  refine ⟨?_, orig.reg, fun w hw => Cv.congr_ev (orig.cv w hw) ?_⟩
  · intro k hk
    evt [hb, mem]
    exact (hb.wide.good s _ mem).smooth.lower (hk.trans (by decide))
  evt [hb, mem]
  have tapeEq := CoreModel.wide_tape (k := 3) hb.good hb.pos hb.period s _ mem
  exact (tape_eq_iff.mp tapeEq w
    ((by exact_mod_cast hw : w.length ≤ 1).trans (by decide))).symm

def Clearance [Epoch] [Cur] (ε : ℝ) : Prop :=
  ∀ t u z, FromRim (2 * design.B) (station.wide .outer) t u z →
    |postX .outer (event t z)| ≤ ε →
      ε ≤ fderiv ℝ (postX .outer) (event t z) (vel (station.wide .outer) t z)

theorem clearance : Usually (Ev Base ∧ ∃ ε > 0, Ev (Clearance ε)) := by
  generic e =>
    have r := demand% EX.reference
    have large : 100 ≤ cfg.M := r.level
    have order : (3 : ℕ∞) ≤ 4 * (cfg.M : ℕ∞) := by
      exact_mod_cast (by omega : 3 ≤ 4 * cfg.M)
    have base : Ev Base := r.moving.mono fun h =>
      let geo := h.bg.geometry.geo
      ⟨geo.good.of_le order, geo.pos, geo.periodic⟩
    refine ⟨base, Spillover.right ?_⟩
    simp only [Clearance, Ev.forall_iff, Ev.imp_iff]
    intro ε tiny _ t u z fromRim hit
    obtain ⟨n, _, ta⟩ := cv_echo t r.pos
    obtain ⟨_, c, _⟩ := r.ref_spec .outer
    have le : (2 : ℕ∞) ≤ 3 := by decide
    have hor : (2 : ℕ∞) ≤ cfg.M := by exact_mod_cast (by omega : 2 ≤ cfg.M)
    exact positive (base.mono fun b => (b.wide.of_le le).side _)
      ((r.fixed.good.of_le (le.trans order)).side _) ((r.fixed.horizon .outer).of_le hor)
      (c.mono (le_trans (by decide) r.cert_order) subset_rfl) fromRim ta
      (wide_cmp base (MetCmp.of_le (r.met_tile _ n) (by decide)))
      (post_cmp (CertCmp.lower (r.cert_tile _ n) (by decide)) (demand% postX_cert))
      tiny hit

/-! ### Following a ruling -/

section
open scoped Price
open Kit
variable [Epoch] [Cur]

structure Setup (l : Lens) (D : ℝ) : Prop extends Base where
  placed : l.Placed D
  exits : Exits station.wide l.t l.z
  short : l.finish ≤ l.t + design.B

lemma setup (base : Base) {D : ℝ} (atlas : Kit.Atlas D) {l : Lens} (ok : l.Ok) :
    Setup l D := by
  have f := atlas.flight (c := .rule l) ok
  obtain ⟨ex, sh⟩ := f.knot.escape f.unit
    ((X.tail_cons _ _).symm.trans (congrArg X.tail f.launch))
  exact ⟨base, atlas.lens ok, ex, sh⟩

namespace Setup
variable {l : Lens} {D : ℝ} (h : Setup l D)
  (R : Region) {t : ℝ} (ht : t ∈ (l.ruling R).times)
include h

lemma ray (u v : ℝ) :
    dflow (station.wide R.rulingSide) u v ((l.ruling R).x u, (l.ruling R).dir u) =
      ((l.ruling R).x v, (l.ruling R).dir v) := by
  let s := R.rulingSide
  change dflow _ _ _ (dir (l.line s u)) = dir (l.line s v)
  obtain ⟨_, reg⟩ := CoreModel.wide_regular (k := 3) h.good h.pos h.period (by decide) s
  have tr := h.placed.trace s
  exact ((reg.flows _ _ (tr.ne u)).dflow_dir).trans (congrArg dir (tr.flow _ _))

lemma vel_bound {C : ℝ} (one : 1 ≤ C) (le : D ≤ C) (u v : ℝ) :
    dist ((l.ruling R).pt u) ((l.ruling R).pt v) ≤ C * |u - v| := by
  rw [Ruling.pt, Ruling.pt, dist_eq_norm_sub, ← X.cons_sub, X.norm_cons,
    ← dist_eq_norm_sub, ← dist_eq_norm_sub, ← Real.dist_eq]
  refine max_le (le_mul_of_one_le_left dist_nonneg one) ?_
  have lip := (h.placed.trace R.rulingSide).lip v u
  exact (le_max_left _ _).trans (lip.trans (mul_le_mul_of_nonneg_right le dist_nonneg))

lemma lip {C : ℝ} (le : D ≤ C) (u v : ℝ) :
    dist ((l.ruling R).dir u) ((l.ruling R).dir v) ≤ C * |u - v| := by
  rw [← Real.dist_eq]
  have lip := (h.placed.trace R.rulingSide).lip v u
  exact (le_max_right _ _).trans (lip.trans (mul_le_mul_of_nonneg_right le dist_nonneg))

include ht

omit h in
lemma window : Window station.wide R.rulingSide l.t t l.z := by
  cases R
  · exact ht
  · exact ht
  · exact ht.1

lemma cyl : (l.ruling R).pt t ∈ tube 1 :=
  h.exits.mem h.wide (window R ht)

lemma derivPt : HasDerivAt (l.ruling R).pt
    (vel (station.wide R.rulingSide) t (l.line R.rulingSide t)) t := by
  have move := Moves.of_deriv (h.exits.hasDerivAt h.wide (window R ht))
  exact ((Moves.id t 1).cons move.fst).to_deriv

lemma future :
    DifferentiableAt ℝ (l.ruling R).pt t ∧ deriv (l.ruling R).pt t 0 = 1 ∧
    Future (station.G R.rulingSide ((l.ruling R).pt t)) dtCov (deriv (l.ruling R).pt t) := by
  rw [(h.derivPt R ht).deriv,
    ← CoreModel.wide_eq (k := 3) h.good h.pos h.period _ (h.cyl R ht)]
  exact ⟨(h.derivPt R ht).differentiableAt, rfl,
    (h.exits.good h.wide (window R ht)).future_base le_rfl⟩

end Setup

lemma inner_slope {C M : ℝ} (m : MarkerPointX M) (m1 : 1 ≤ M)
    (small : C⁻¹ ≤ 0.01) (less : C⁻¹ ≤ M⁻¹/2) {x v : X 4}
    (speed : SpeedX M .inner x v) (post : |postX .inner x| ≤ C⁻¹) :
    C⁻¹ ≤ fderiv ℝ (postX .inner) x v := by
  have eq : postX .inner = fun y => startX .inner y * rimDelta - 0.7 := by
    funext y
    rw [m.post_annulus, m.start_annulus, div_mul_cancel₀ _ m.delta_pos.ne']
  have high : 0.15 ≤ startX .inner x := by
    by_contra! h
    have := m.apart .inner x (h.trans_le (by norm_num)).le
    price only [this, small, post]
  have size : 1/2 ≤ startX .inner x * rimDelta := by
    rw [eq] at post
    price only [small, post]
  have diff := (m.start_reg .inner x trivial).diff le_top
  rw [eq, fderiv_sub_const, (diff.hasFDerivAt.mul_const rimDelta).fderiv]
  change _ ≤ rimDelta * fderiv ℝ (startX .inner) x v
  price only [m1, size, less, speed.annulus rfl high, m.delta_pos]

namespace Setup
variable {l : Lens} {D C M : ℝ} (h : Setup l D) (m : MarkerPointX M) (m1 : 1 ≤ M)
  (one : 1 ≤ C) (le : D ≤ C)
include h m m1 one le

lemma inner (length : design.B ≤ C) (small : C⁻¹ ≤ 0.01) (less : C⁻¹ ≤ M⁻¹/2) :
    XArc .inner (l.ruling .annulus) l.t l.finish C := by
  let R := Region.annulus
  refine ⟨h.exits.lt.le, (sub_le_iff_le_add'.mpr h.short).trans length, fun t ht => ht.2,
    fun _ ht => ht, ?_, ?_, fun _ => h.cyl R, ?_, fun _ => h.future R,
    h.ray R, h.vel_bound R one le, h.lip R le⟩
  · intro t ht before
    rw [m.start_annulus]
    exact (div_le_iff₀ m.delta_pos).mpr
      (lt_of_not_ge (fun ge => (h.placed.annulus ht ge).not_ge before)).le
  · have r : rad ((l.ruling .annulus).pt l.finish) = 1 :=
      (rad_event _ _).trans h.exits.rim
    rw [(m.post_overlap _ ⟨by rw [r]; norm_num, r.le⟩).1, r]
    exact small.trans (by norm_num)
  intro t ht post
  have cyl := h.cyl R ht
  have temp := (h.good.good .inner _ cyl).eventually_temporal.self_of_nhds
  obtain ⟨_, tick, fut⟩ := h.future R ht
  exact inner_slope m m1 small less (m.speed _ _ _ _ cyl
    (by rw [dist_self]; positivity) temp tick fut) post

lemma outer (length : 2 * design.B ≤ C)
    {ε : ℝ} (clear : Clearance ε) (small : C⁻¹ ≤ ε)
    (pay : C⁻¹ ≤ (design.δ / 4) / M) (cost : widthX^8 ≤ design.δ / 4) :
    XArc .outer (l.ruling .exterior) l.entry l.stop C := by
  let R := Region.exterior
  have ab := h.placed.after.le
  have short : l.stop - l.entry ≤ 2 * design.B := by
    obtain ⟨u, hu, aim⟩ := h.placed.aimed
    price only [(aim.outer l.stop ⟨ab, hu⟩).1, (aim.outer l.entry ⟨le_rfl, ab.trans hu⟩).1]
  have rim : len (l.line .outer l.entry).1 = 1 :=
    (h.exits.birth_iff h.wide le_rfl).mpr rfl
  refine ⟨ab, short.trans length, subset_rfl, fun _ ht => ht.2, ?_, ?_,
    fun _ => h.cyl R, ?_, fun _ => h.future R,
    h.ray R, h.vel_bound R one le, h.lip R le⟩
  · intro t ht before
    have r : rad ((l.ruling .exterior).pt l.entry) = 1 :=
      (rad_event _ _).trans rim
    rw [le_antisymm before ht.1, m.start_overlap _ ⟨by rw [r]; norm_num, r.le⟩, r]
    norm_num
  · let x := (l.ruling .exterior).pt l.stop
    have endgap : gap (station.H .outer) x = -(design.δ / 2) := h.placed.gap
    have lower : design.δ / 4 / M ≤ max (postX .outer x) 0 := by
      have cut := m.post_gap x (h.cyl R ⟨ab, le_rfl⟩)
      rw [endgap] at cut
      exact (div_le_iff₀' (by positivity)).mpr (by price only [cut, cost])
    exact (le_max_iff.mp (pay.trans lower)).resolve_right (not_le.mpr (by positivity))
  intro t ht post
  -- Apply uniform clearance from rim, normalizing frequency at testing point t.
  let z := l.line .outer t
  have back : FromRim (2 * design.B) (station.wide .outer) t l.entry (dir z) := by
    have seg := h.exits.change h.wide (window R ht) (window R
      (show l.entry ∈ (l.ruling R).times from ⟨le_rfl, ab⟩))
    refine ⟨?_, seg.to_dir, ?_, freq_dir seg.flows.start.snd_ne⟩
    · have times : t ∈ Icc l.entry l.stop := ht
      constructor <;> price only [short, times.1, times.2]
    · have eq : dflow (station.wide .outer) t l.entry (dir z) = dir (l.line .outer l.entry) :=
        h.ray R t l.entry
      rw [eq]
      exact rim
  have hi := clear _ _ _ back (post.trans small)
  have ne : z.2 ≠ 0 := (h.placed.trace _).ne t
  have eq : vel (station.wide .outer) t (dir z) = vel (station.wide .outer) t z := by
    rw [vel, dir, rhs_dil _ (inv_pos.mpr (freq_pos.mpr ne))]
    rfl
  rw [eq] at hi
  rw [(h.derivPt .exterior ht).deriv]
  exact small.trans hi

end Setup
end
end Line

open Line Filter

-- end internal

/-- Ruling arcs in both solved exterior regions. -/
public theorem xArc : Usually (∃ C : ℝ, 1 ≤ C ∧ Ev (∀ l : Kit.Lens, l.Ok →
    XArc .inner (l.ruling .annulus) l.t l.finish C ∧
    XArc .outer (l.ruling .exterior) l.entry l.stop C)) := /-impl-/ by
  generic e =>
    obtain ⟨base, ε, εpos, clear⟩ := demand% clearance
    obtain ⟨M, m1, mark⟩ := (demand% markersX).point
    obtain ⟨D, atlas⟩ := (demand% Kit.spacing).atlas
    have δ := (demand% flatStation_roomy).tube.buffer
    have cv : Cv widthX 0 :=
      (H.pow_mag (-υX)).bd.cv_of_neg (neg_neg_of_pos (Epoch.tiny_pos _))
    have width : Ev (widthX^8 ≤ design.δ / 4) :=
      Cv.ev (p := (· ≤ design.δ / 4)) (cv.pow 8) (ge_mem_nhds (by norm_num; positivity))

    have inv (r : ℝ) (hr : 0 < r) : ∀ᶠ x : ℝ in atTop, x⁻¹ ≤ r :=
      tendsto_inv_atTop_zero.eventually (ge_mem_nhds hr)
    refine (show ∀ᶠ C : ℝ in atTop, _ from ?_).exists
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop D,
      eventually_ge_atTop design.B, eventually_ge_atTop (2 * design.B),
      inv 0.01 (by norm_num), inv (M⁻¹/2) (by positivity), inv ε εpos,
      inv (design.δ / 4 / M) (by positivity)] with C one le inner outer i j k w
    refine ⟨one, ?_⟩
    evt [base, mark, clear, atlas, width]
    intro l ok
    have h := setup base atlas ok
    exact ⟨h.inner mark m1 one le inner i j, h.outer mark m1 one le outer clear k w width⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
