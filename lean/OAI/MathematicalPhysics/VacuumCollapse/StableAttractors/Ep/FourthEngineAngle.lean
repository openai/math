module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysScanner -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFineAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstallation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Angular separation

Non-elliptic pairing of two asymptotically null covectors forces
power-close future directions. By compactness and Lorentzian algebra we
normalize each to have unit raised time-component; then their difference
lies in a spacelike hyperplane and must be power-small by coercivity.
This lets an entry ray transfer to another pose by jump and dilation.

For peel pulses this would join bends, contradicting the duration gap.
For a duct we go back along its generator to near birth; by tracking,
direction and position there are power-close to the gate launch. Forward
again from there to a hypothetical entry, we run the coarse scanner.
This identifies the bend as same wire and again contradicts duration.
Thus the transport vector also pairs elliptically with the entry wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic
open Fourth.WTest

-- begin internal

namespace Separation
open scoped Dominance Epoch Price VDom
open Scan ER X

/-! ## Conic algebra -/

/-- Raised time component. -/
def J (g : Mat 4) (v : X 4) := g.inv.mv v 0
def B (g : Mat 4) (v w : X 4) := g.inv.bil v w

structure Background (g : ℋ (Mat 4)) : Prop where
  temporal : Ev (Temporal g)
  cv : ∃ g₀, Cv g g₀ ∧ Temporal g₀

/-- Nonzero asymptotically null covector (power saving). -/
def Light (g : ℋ (Mat 4)) (v : ℋ (X 4)) := ¬ K.g.Dom (‖v‖ * ‖v‖) (B g v v)

/-- The null cone of the limiting metric avoids (away from zero)
both the zero-time hyperplane after raising the index, and the zero-spatial
line (before raising). -/
lemma coercive {g : Mat 4} {v : X 4} (hg : Temporal g)
    (hv : v ≠ 0) (he : B g v v = 0) :
    J g v ≠ 0 ∧ tail v ≠ 0 := by
  have n : J g v ≠ 0 := fun e =>
    (hg.lorentz.inv.pos hg.neg hv (by rw [Mat.bil_eq_dot, dtCov_dot]; exact e)).ne' he
  refine ⟨n, fun h => hv (ext_tail ?_ h)⟩
  rw [B, Mat.bil_eq_dot, dot_tail, h, zero_dotProduct, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_right n

section
variable {g : ℋ (Mat 4)} {v w : ℋ (X 4)}

lemma unit_coercive (bg : Background g)
    (hv : Ev (‖v‖ = 1)) (he : ¬ K.Lo 0 (B g v v)) :
    K.Mag 0 (J g v) ∧ K.Mag 0 (tail v) := by
  obtain ⟨g₀, cg, hg⟩ := bg.cv
  obtain ⟨v₀, n, cv⟩ := exists_cv_mem (x := v) (isCompact_sphere 0 1)
    (hv.mono fun h => mem_sphere_zero_iff_norm.mpr h)
  have c : Cv (g, v) (g₀, v₀) := cg.prodMk_nhds cv
  have i := CAt.matInv (k := 0) (x := (g₀, v₀)) (g := Prod.fst) contDiffAt_fst hg.lorentz.det
  have cb : Cv (B g v v) (B g₀ v₀ v₀) :=
    (c.post (i.bil contDiffAt_snd contDiffAt_snd).continuousAt :)
  have cj : Cv (J g v) (J g₀ v₀) :=
    (c.post (contDiffAt_pi.mp (i.mv contDiffAt_snd) 0).continuousAt :)
  have cl : Cv (tail v) (tail v₀) := cv.post continuous_tail.continuousAt
  have vn : v₀ ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n) ▸ one_ne_zero)
  obtain ⟨h1, h2⟩ := coercive hg vn (by_contra fun h => he (Scale.Mag.of_tendsto cb h).2)
  exact ⟨.of_tendsto cj h1, .of_tendsto cl h2⟩

/-- Cross-section with raised time component 1. -/
def face (g : Mat 4) (v : X 4) := (J g v)⁻¹ • v

structure Strong (g : ℋ (Mat 4)) (v : ℋ (X 4)) : Prop where
  raised : K.Mag 0 (‖v‖⁻¹ * J g v)
  spatial : K.Lo 0 (tail (face g v))

lemma scale {s t : ℋ ℝ}
    (hs : K.Mag 0 (‖v‖⁻¹ * s)) (ht : K.Mag 0 (‖w‖⁻¹ * t))
    (h : ¬ K.g.Dom (‖v‖ * ‖w‖) (B g v w)) :
    ¬ K.Lo 0 (B g (s⁻¹ • v) (t⁻¹ • w)) := by
  have e : Ev (B g (s⁻¹ • v) (t⁻¹ • w) = s⁻¹ * (t⁻¹ * B g v w)) :=
    .all (by intro; rw [B, Mat.bil_smul_left, Mat.bil_smul_right]; rfl)
  dominance only [h, e, hs, ht]

/-- Unit coercivity with the frequency weight restored. -/
lemma Light.strong (hv : Light g v) (bg : Background g) : Strong g v := by
  unfold Light at hv
  let u : ℋ (X 4) := ‖v‖⁻¹ • v
  have n : Ev (0 < ‖v‖) := by vdom [hv]
  have un : Ev (‖u‖ = 1) := by
    evt [n]
    unfold u; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']
  have h : K.Mag 0 (‖v‖⁻¹ * ‖v‖) := by dominance only [n]
  obtain ⟨mj, ml⟩ := unit_coercive bg un (scale h h hv)
  have ju : Ev (J g u = ‖v‖⁻¹ * J g v) := .all (by intro; unfold u; rw [J, Mat.mv_smul]; rfl)
  have raised := mj.congr ju
  refine ⟨raised, ?_⟩
  change K.Mag 0 (‖v‖⁻¹ • tail v) at ml
  change K.Lo 0 ((J g v)⁻¹ • tail v)
  dominance only [raised, ml]

lemma Strong.ne (h : Strong g v) : Ev (J g v ≠ 0) := by dominance only [h.raised]

lemma Strong.one (h : Strong g v) : Ev (J g (face g v) = 1) := by
  evt [h.ne] with n
  rw [face, J, Mat.mv_smul]
  exact inv_mul_cancel₀ n

lemma pair_face (hv : Strong g v) (hw : Strong g w)
    (h : ¬ K.g.Dom (‖v‖ * ‖w‖) (B g v w)) :
    ¬ K.Lo 0 (B g (face g v) (face g w)) :=
  scale hv.raised hw.raised h

lemma face_close (bg : Background g) (hv : Light g v) (hw : Light g w)
    (h : ¬ K.g.Dom (‖v‖ * ‖w‖) (B g v w)) :
    ¬ K.Lo 0 (face g v - face g w) := by
  have sv := hv.strong bg
  have sw := hw.strong bg
  -- d is orthogonal to dt but has power-small squared length.
  -- So d must itself be power-small, else use Light.strong a third time.
  let d : ℋ (X 4) := face g v - face g w
  have e : Ev (J g d = 0) := by
    evt [sv.one, sw.one] with ev ew
    rw [J, show d = face g v - face g w from rfl, Mat.mv_sub]
    exact sub_eq_zero.mpr (ev.trans ew.symm)
  have eq : Ev (B g d d = B g (face g v) (face g v) - B g (face g v) (face g w) -
      (B g (face g v) (face g w) - B g (face g w) (face g w))) := by
    evt [bg.temporal] with t
    unfold B d
    rw [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_sub_right,
      t.lorentz.inv.symm.bil (face g w) (face g v)]
  have s : ¬ K.Lo 0 (B g d d) := by
    vdom [pair_face sv sv hv, pair_face sw sw hw, pair_face sv sw h, eq]
  intro large
  change K.Lo 0 d at large
  have l : Light g d := by unfold Light; vdom [large, s]
  exact Ev.not_iff.mp (l.strong bg).ne e

def Orients (g : ℋ (Mat 4)) (v : ℋ (X 4)) (z : ℋ Node) :=
  Ev (z.p = Real.sign (J g v) • tail v)

variable {r s : ℋ Node}

lemma Orients.rescale (h : Orients g v r) (sv : Strong g v) :
    ∃ a : ℋ ℝ, Ev (0 < a) ∧ Ev ((r.dil a).p = tail (face g v)) := by
  refine ⟨(Real.sign (J g v) * J g v)⁻¹, ?_, ?_⟩
  · exact sv.ne.mono fun n => inv_pos.mpr (Real.sign_mul_pos_of_ne_zero _ n)
  · evt [show Ev _ from h, sv.ne] with hp n
    change _ • r.p = _
    rw [hp, smul_smul, face, tail_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (mt Real.sign_eq_zero_iff.mp n), mul_one]

/-- Failure of transversality forces power-close poses after dilation. -/
lemma alignment (bg : Background g) (hv : Light g v) (hw : Light g w)
    (rv : Orients g v r) (sw : Orients g w s) (pt : Ev (r.pt = s.pt))
    (h : ¬ K.g.Dom (‖v‖ * ‖w‖) (B g v w)) :
    ∃ a c : ℋ ℝ, Ev (0 < a) ∧ Ev (0 < c) ∧ PJump (r.dil a) (s.dil c) := by
  have sv := hv.strong bg
  obtain ⟨a, ha, ra⟩ := rv.rescale sv
  obtain ⟨c, hc, sc⟩ := sw.rescale (hw.strong bg)
  refine ⟨a, c, ha, hc, .of_mom (sv.spatial.congr (ra.mono Eq.symm)).len ?_ ?_⟩
  · change ¬ K.Lo 0 (r.pt - s.pt)
    vdom [pt]
  · have t : Ev (‖tail (face g v) - tail (face g w)‖ ≤ ‖face g v - face g w‖) :=
      .all (norm_tail_le (face g v - face g w))
    vdom [face_close bg hv hw h, t, ra, sc]

end

/-! ## Entry ray transfer -/

section
variable [Epoch]
variable {x : ℋ (X 4)} {φ ψ : ℋ (X 4 → ℝ)} {r z : ℋ Node} {d : ℝ}

lemma transfer [Rates] (e : EntryRay d r) (pt : Ev (r.pt = z.pt))
    {a c : ℋ ℝ} (ha : Ev (0 < a)) (hc : Ev (0 < c))
    (j : PJump (r.dil a) (z.dil c)) :
    EntryRay d z := by
  obtain ⟨bnd, y, rem, turn, move, dur⟩ := e
  -- Dilate the path to meet the jump, concatenate, then dilate back.
  have hi : Ev (0 < c⁻¹) := hc.mono fun h => inv_pos.mpr h
  refine ⟨bnd, _, rem, (turn.dil ha).dil hi, ?_, dur.congr ?_⟩
  · have reg := Rates.reg .interior
    obtain ⟨ε, hε, m⟩ := (j.symm.free.trans (move.dil reg ha)).dil reg hi
    refine ⟨ε, hε, ?_⟩
    evt [m, hc]
    have : (z.dil c).dil c⁻¹ = z :=
      Prod.ext rfl (Prod.ext rfl (inv_smul_smul₀ hc.ne' _))
    rwa [this] at m
  · evt [pt]
    rw [show r.t = z.t from congrFun pt 0]; rfl

lemma bgStar (f : Fill.Nominal) (x : ℋ (X 4)) : Background (tensor gStar x) := by
  obtain ⟨C, h⟩ := f.actual.size
  have t : Ev (Temporal (tensor gStar x)) := f.actual.temporal.mono fun h => h _
  obtain ⟨u, hu, cv⟩ := exists_cv_mem (isCompact_temporal 3 C) (x := tensor gStar x)
    ((t.and h).mono fun h => ⟨h.1, h.2 x⟩)
  exact ⟨t, u, cv, hu.1⟩

lemma posed : Orients (tensor gStar x) (grad φ x) (testPose x φ) := Ev.all rfl

lemma pose_pt : Ev ((testPose x φ).pt = x) := Ev.all (Node.pt_mk _ _)

lemma bpos [Ladder] : 0 < b := by price only

lemma noBoth [Ladder] [Rates] (e : EntryRay 1.04 r) (p : PeelRay 1.025 r) : False := by
  obtain ⟨b₁, y, hi, t, m, _⟩ := e
  obtain ⟨b₂, z, lo, u, n, _⟩ := p
  have eq := (Rates.bends (n.trans m).reach u.mem t.mem u.left_pt t.left_pt).2
  apply Ev.const_iff.mp
  evt [hi, lo, eq]
  price only [hi, lo, eq, Real.log_pos K.one_lt, bpos]

lemma wave_light (e : WKB x (tensor gStar) φ) : Light (tensor gStar x) (grad φ x) := by
  have h : K.Negl (B (tensor gStar x) (grad φ x) (grad φ x)) :=
    fun b => (e.eikonal.bd b).of_val x (spot_self x)
  unfold Light
  vdom [e.lo, h]

lemma must_enter [Rates] (f : Fill.Nominal) (e : EntryWave d x φ)
    (pt : Ev (r.pt = x)) {v : ℋ (X 4)}
    (hv : Light (tensor gStar x) v) (pose : Orients (tensor gStar x) v r)
    (h : ¬ K.g.Dom (‖grad φ x‖ * ‖v‖) (B (tensor gStar x) (grad φ x) v)) :
    EntryRay d r := by
  have eq : Ev ((testPose x φ).pt = r.pt) :=
    (pose_pt.and pt).mono fun ⟨a, b⟩ => a.trans b.symm
  obtain ⟨_, _, ha, hc, j⟩ := alignment (bgStar f x) (wave_light e.1) hv posed pose eq h
  exact transfer e.2 eq ha hc j

lemma entry [Rates] [Ladder] (f : Fill.Nominal) (e : EntryWave 1.04 x φ) (p : PeelWave 1.025 x ψ) :
    K.g.Dom (‖grad φ x‖ * ‖grad ψ x‖) (B (tensor gStar x) (grad φ x) (grad ψ x)) := by
  by_contra h
  exact noBoth (must_enter f e pose_pt (wave_light p.1) posed h) p.2

end

/-! ## Launch of ducts -/

open Kit

epoch_bundle Bench where
  ladder := StableAttractors.ladder
  drift := Scan.rates
  knots := Scan.knots
  scanner := Scan.scanner
  good := goodDucts
  regions := ductRegions
  tracks := ductTracks
  delivery := goodDelivery
  kit := spacing
  rims := Ep.rims
  fill := Fill.nominal

def rider (d : Duct) (x : X 4) : Node := (x 0, d.pose x)

section
attribute [local instance] Bench.ladder Bench.drift Bench.knots Bench.scanner Bench.good
  Bench.regions Bench.tracks Bench.delivery

variable [Epoch] [Bench] {p : ℋ Port} {i : ℋ ℤ}

variable {q r : ℋ (X 4)}
local notation "D" => (duct p i)

lemma over (hp : Ev (board.HasOut p)) (hq : Duct.Here D q) :
    ¬ K.Lo 0 (max (max ((D).birth - q 0) (q 0 - (D).stop)) 0) := by
  change ¬ K.Lo 0 ((D).over (q 0))
  vdom [hq.time, GoodDelivery.thin i hp]

lemma span (hp : Ev (board.HasOut p)) (hq : Duct.Here D q) : K.Bd 0 ((D).cyl q - (D).birth) := by
  vdom [over hp hq, (GoodDelivery.good i hp).length, ((GoodDucts.good i hp).clear.sound hq).clock]

/-- Start at a clock near birth on the given generator. -/
lemma apply_birth (hp : Ev (board.HasOut p)) (hq : Duct.Here D q) :
    ∃ r : ℋ (X 4), Duct.Here D r ∧ Ev (tail r = tail q) ∧
      Ev ((D).cyl r ≤ (D).cyl q) ∧ ¬ K.Lo 0 ((D).cyl r - (D).birth) := by
  have c := (GoodDucts.good i hp).clear
  let r : ℋ (X 4) := cons (D).birth (tail q)
  have hr : Duct.Here D r := c.here (c.stop.mono fun h => ⟨le_rfl, h.le⟩) hq.labels
  have near : ¬ K.Lo 0 ((D).cyl r - (D).birth) := (c.sound hr).clock
  by_cases t : Ev ((D).cyl r ≤ (D).cyl q)
  · exact ⟨r, hr, Ev.all (tail_cons ..), t, near⟩
  · refine ⟨q, hq, Ev.all rfl, Ev.all le_rfl, ?_⟩
    vdom [near, t, over hp hq, (c.sound hq).clock]

/-- The coarse scanner can travel between these two points of the duct,
by following the exact low ray. -/
lemma reach (hp : Ev (board.HasOut p)) (hr : Duct.Here D r) (hq : Duct.Here D q)
    (e : Ev (tail r = tail q)) (t : Ev ((D).cyl r ≤ (D).cyl q)) :
    PReach Region.interior.scene (rider D ((D).emb r)) (rider D ((D).emb q)) := by
  have c := (GoodDucts.good i hp).clear
  refine Scanner.low (ε := 0) ?_ (by vdom) ?_
  · have m := Bench.rims.work_mono (a := 51) (b := 55) (Ev.all (by norm_num))
    have seg := c.segment (U := work 55) hr hq e (fun _ h =>
      (m.and ((DuctRegions.geo i hp).work (c.inside h))).mono fun a => a.1 a.2)
    evt [seg, (c.sound hr).works, (c.sound hq).works, e, t] with s a b e t
    have hf := Fine.flow (x := rider D ((D).emb r)) t s
    have pose : Ray.flow (tensor g0) 0 (rider D ((D).emb r)).t ((D).cyl q)
        (rider D ((D).emb r)).z = (D).pose ((D).emb q) :=
      (a.ray b e).2
    rw [pose] at hf
    exact hf
  · change K.Bd 0 ((D).cyl q - (D).cyl r)
    vdom [span hp hr, span hp hq]

/-- Near birth, the tracking by a stem also gives tracking by the stem's gate. -/
lemma launch_stem (hp : Ev (board.HasOut p)) {x : ℋ (X 4)} (hx : Duct.Inside D x)
    (ht : ¬ K.Lo 0 (x 0 - (D).birth)) :
    (¬ K.Lo 0 ((rider D x).pt - gatePt p.gate i)) ∧
      ¬ K.Lo 0 ((rider D x).dir - (gateZ p).2) := by
  let c : ℋ Cast := Cast.stem p i
  have hc : Ev c.Ok := hp.mono fun h => Or.inr h
  have birth : Ev ((D).birth = c.u) := (DuctRegions.geo i hp).start
  have near : Kit.Close (x 0) c.u := by vdom [birth, ht]
  let v : ℋ (Ray.Phase 3) := Ray.dir ((D).pose x)
  let w : ℋ (Ray.Phase 3) := Ray.dir (c.pose (x 0))
  have tr : ¬ K.Lo 0 (v - w) := (DuctTracks.track i hp).launch hx ht
  have base : Kit.Close (c.pt (x 0)) (gatePt p.gate i) ∧ Kit.Close w.2 (gateZ p).2 :=
    Bench.kit.cast_base hc near
  constructor
  · have e : Ev (dist (rider D x).pt (c.pt (x 0)) = dist v.1 w.1) := by
      evt []
      exact ((consEquiv 3).isometry.dist_eq (x 0, v.1) (x 0, w.1)).trans (by simp)
    vdom [e, tr, base.1]
  · change ¬ K.Lo 0 (v.2 - (gateZ p).2)
    vdom [tr, base.2]

variable {x : ℋ (X 4)}

/-- Go from near birth to here. -/
lemma launch (hp : Ev (board.HasOut p)) (hx : Duct.Inside D x) :
    ∃ y : ℋ Node, (¬ K.Lo 0 (y.pt - gatePt p.gate i)) ∧
      (¬ K.Lo 0 (y.dir - (gateZ p).2)) ∧
      PReach Region.interior.scene y (rider D x) := by
  obtain ⟨r, hr, e, t, dt⟩ := apply_birth hp hx.here
  obtain ⟨a, b⟩ := launch_stem hp ((GoodDucts.good i hp).clear.inside hr) dt
  obtain ⟨ε, hε, m⟩ := reach hp hr hx.here e t
  refine ⟨_, a, b, ε, hε, ?_⟩
  evt [m, hx.eq] with m eq
  rwa [eq] at m

/-! ## Entry incompatible with short remaining duct duration -/

lemma short_duct (hp : Ev (board.HasOut p)) (hx : Duct.Inside D x)
    (stop : Ev ((D).stop - x 0 ≤ 0.8 * b * Real.log K.val)) :
    ¬ EntryRay 1.04 (rider D x) := by
  obtain ⟨y, ap, ad, m⟩ := launch hp hx
  rintro ⟨w, z, long, turn, path, _⟩
  obtain ⟨l, hl⟩ := Ev.exists_iff.mp (turn.mem.mono fun h => mem_bends.mp h)
  have dl : ¬ K.Lo 0 (z.pt - l.pt) := by
    have e : Ev (w.pt = l.pt) := hl.mono fun h => by rw [← h.2]; rfl
    vdom [turn.left_pt, e]
  -- Routing identifies the long bend; its remaining duration would have
  -- to fit in the time up to the stop (up to power-small errors).
  have id := Knots.launch (p := p) (l := l) (m.trans path.reach)
    (hp.mono fun h => Or.inr h) (hl.mono fun h => h.1) ap dl ad
  obtain ⟨c, hc, end_⟩ := (DuctRegions.geo i hp).exit
  have rem : Ev (w.remaining ≤ (D).stop - w.t) := by
    evt [id, hl, end_] with e h exit
    rw [← h.2]
    change gateTime + mark (l.epoch + board.shift l.track) - l.t ≤ _ - l.t
    rw [e.2.1, e.2.2]; price only [exit, hc]
  have t : ¬ K.Lo 0 (z.t - w.t) := by
    change ¬ K.Lo 0 ((z.pt - w.pt) 0)
    vdom [turn.left_pt]
  have fwd : ¬ K.Lo 0 (min 0 (z.t - x 0)) := path.forward
  have gap : Ev (-0.1 * b ≤ w.t - x 0) := by vdom [fwd, t, bpos]
  apply Ev.const_iff.mp
  evt [gap, stop, rem, long, K.large_log 1] with gap stop rem long lg
  price only [gap, stop, rem, long, lg, bpos]

lemma duct_result (hp : Ev (board.HasOut p)) (hr : Ev (board.Regular p))
    (hx : Duct.Inside D x)
    (stop : Ev ((D).stop - x 0 ≤ 0.8 * b * Real.log K.val))
    {φ : ℋ (X 4 → ℝ)} (e : EntryWave 1.04 x φ) :
    K.g.Dom (grad φ x) ((D).k (tensor g0) x ⬝ᵥ grad φ x) := by
  have eqg : Ev (tensor g0 x = tensor gStar x) :=
    ((DuctRegions.geo i hp).regular hx hr).1.low.mono fun h => congrArg unpack h.eq_of_nhds
  let G : ℋ (Mat 4) := tensor gStar x
  let v : ℋ (X 4) := (D).cov x
  have s := (GoodDucts.good i hp).clear.sound hx.here
  have ei : Ev (B G v v = 0) := by
    evt [s.works, hx.eq, eqg] with w u g
    have h := w.eik
    rw [u, g] at h
    exact h
  have ej : Ev ((D).k (tensor g0) ((D).emb ((D).back x)) 0 = J G v) := by
    evt [hx.eq, eqg] with u g
    rw [u, Duct.k, g]; rfl
  have pos : Ev (0 < J G v) := (s.works.and ej).mono fun h => h.2 ▸ h.1.future
  have pose : Orients G v (rider D x) := by
    unfold Orients
    evt [pos]
    rw [Real.sign_of_pos pos, one_smul]; rfl
  have hv : Light G v := by
    have n : Ev (v ≠ 0) := by
      evt [pos]
      intro h
      rw [h, J, Mat.mv_zero] at pos
      exact lt_irrefl _ pos
    unfold Light
    vdom [ei, n]
  -- Thus apply the conic argument against the duct covector.
  have pt : Ev ((rider D x).pt = x) := Ev.all (cons_tail x)
  have m : K.g.Dom (‖grad φ x‖ * ‖v‖) (B G (grad φ x) v) := by
    by_contra h
    exact short_duct hp hx stop (must_enter Bench.fill e pt hv pose h)
  -- Recover the test with the transport vector; its time component is
  -- elliptic, so also have a subpower lower bound on the covector.
  have eq : Ev (B G (grad φ x) v = (D).k (tensor g0) x ⬝ᵥ grad φ x) := by
    evt [eqg]
    rw [B, Mat.bil_eq_dot, dotProduct_comm, Duct.k, eqg]
  have l : K.Lo 0 v := by
    have bg : Background G := bgStar Bench.fill x
    dominance only [s.k, ej, (hv.strong bg).raised]
  vdom [m, l, eq]

end

end Separation

-- end internal

open Separation Scan -- internal

/-- Entry and peel gradients pair elliptically. -/
public theorem entry_angle :
    Usually (∀ {x : ℋ (X 4)} {φ ψ : ℋ (X 4 → ℝ)},
      EntryWave 1.04 x φ → PeelWave 1.025 x ψ →
      K.g.Dom (‖grad φ x‖ * ‖grad ψ x‖)
        ((ER.tensor gStar x).inv.bil (grad φ x) (grad ψ x))) := /-impl-/ by
  generic e =>
    have : Rates := demand% Scan.rates
    have : Ladder := demand% ladder
    have h := demand% Fill.nominal
    intro x φ ψ a b
    exact entry h a b

/-- In a regular duct, when time to stop is short, the transport vector
pairs elliptically with entry gradients. -/
public theorem duct_angle :
    Usually (∀ {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)} {φ : ℋ (X 4 → ℝ)},
      Ev (board.HasOut p) → Ev (board.Regular p) →
      Duct.Inside (duct p i) x →
      Ev ((duct p i).stop - x 0 ≤ 0.8 * b * Real.log K.val) →
      EntryWave 1.04 x φ →
      K.g.Dom (grad φ x) ((duct p i).k (ER.tensor g0) x ⬝ᵥ grad φ x)) := /-impl-/ by
  generic e =>
    have : Bench := demand% Bench.usually
    intro p i x φ hp hr hx stop
    exact duct_result hp hr hx stop

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
