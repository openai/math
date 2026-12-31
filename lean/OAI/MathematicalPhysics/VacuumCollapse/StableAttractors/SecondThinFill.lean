module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Intake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPaste -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.RimAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin.Patch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur

-- internal

/-!
# The inner thin-region fill

The last file in the Thin proof. Assemble high templates (Patch),
nested-drum geometry and thin corrections (Lab via the contraction). The output `fill_collar` is a solution through a
collar, with gain, to feed into the rest of the surgery proof.

`ray` is the marked line (not a family).
`seam` here is our piece of upper graph; `stage` in this file is local
to Thin (a raised region). Typical notation throughout this file:
* `s` base Station, `p` moving Play (sequence), `q` for a single Play;
  `g` the trimmed extension of the play metric on D's wedge.
* `B` the standard tapered field, `G` our template (B plus small),
  `w` the final correction (wave repair). All in lab coordinates.
* `D` original drum, `A` a radially smaller drum, `a` width of our
  fixed prism near the marked line, `η` requested tolerance,
  `σ` data radius in Upper, `ρ` an inward cone constant.
* `K` large scale; "small" typically means K-bounded at exponent `-b`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped ContDiff Topology

-- begin internal

section
namespace Thin
open scoped EO

open scoped Accelerate FastAdditive
open Wedge Surgery Cyl ER Prism

variable {c : Source.Config} {s : Station c} {D A : Drum}
  {K : Scale} {b σ a δ ρ η : ℝ} {p : ℋ (Aug.Play c)}

/-! ### Narrow to a smaller nested drum

After fixing the size of the positive prism, we make the cavity fit
strictly within it. We can fit the rim later, within any positive raise.
-/

section radius

def level (D : Drum) (y : X 4) := D.v y - D.hi (D.θ y)

lemma level_reg (snd : D.Sound) : ContDiff ℝ 1 (level D) :=
  D.v_reg.sub (snd.hi_reg.comp D.θ_reg)

def Forged (s : Station c) (D : Drum) : Prop :=
  ∃ F, s.Engine F ∧ ∃ hi ∈ Icc F.upper (2*F.upper),
    ∃ δ ∈ Ioc 0 F.top, D = F.drum hi δ

lemma Forged.nest (h : Forged s D) : s.Nest D := by
  obtain ⟨_, e, _, a, _, b, rfl⟩ := h
  exact e.nest _ a _ b

lemma wedge_mem {y} : y ∈ D.wedge ↔ y ∈ D.full ∧ (‖D.rel y‖ < D.patch → level D y ≤ 0) := by
  simp [Drum.wedge, Drum.below, level]

lemma cavity_mem {y} (hf : y ∈ D.full) (hy : y ∉ D.wedge) :
    ‖D.rel y‖ < D.patch ∧ D.hi (D.θ y) < D.v y := by
  simpa [Drum.wedge, Drum.below, hf] using hy

lemma raise_mem (d : ℝ) {y} :
    y ∈ D.raise d ↔ y ∈ D.full ∧ (‖D.rel y‖ < D.patch → level D y ≤ d) := by
  simp [Drum.raise, Drum.below, level, add_comm]

lemma wedge_raise {d} (hd : 0 ≤ d) : D.wedge ⊆ D.raise d :=
  fun _ h => (raise_mem d).mpr ⟨h.1, fun e => ((wedge_mem.mp h).2 e).trans hd⟩

lemma raise_echo {L} (h : Periodic D.r L) (d : ℝ) :
    Periodic (fun y => y ∈ D.raise d) L := by
  intro y
  simp [raise_mem, Drum.full, tube, rad, h y, level, Drum.v, Drum.θ, Drum.rel]

structure Narrow (s : Station c) (D A : Drum) (a η : ℝ) : Prop where
  big : s.Nest D
  nest : s.Nest A
  level : level A = level D
  full : A.full ⊆ D.full
  wedge {y} : y ∈ A.full → (y ∈ A.wedge ↔ y ∈ D.wedge)
  above {y} : y ∈ A.full → ∀ᶠ z in 𝓝 y, z ∉ D.wedge →
    z ∈ rise D '' cubeP a a ∧ ‖D.rel z‖ < η

lemma fits_prism (snd : D.Sound) (ha : 0 < a) :
    ∃ r > 0, ∀ y, ‖D.rel y‖ < r → D.hi (D.θ y) < D.v y → y ∈ rise D '' cubeP a a := by
  have ct : Continuous (fun z : X 3 => z 0 - D.hi (X.tail z)) := by
    have := snd.hi_reg.continuous
    fun_prop
  have o : IsOpen {z : X 3 | z 0 - D.hi (X.tail z) < a ∧ ‖X.tail z‖ < a} :=
    (isOpen_lt ct continuous_const).inter
      (isOpen_lt (show Continuous (fun z : X 3 => ‖X.tail z‖) by fun_prop) continuous_const)
  obtain ⟨r, hr, small⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (x := 0) (by simpa))
  refine ⟨r, hr, fun y hy hi => ⟨_, box_mem.mpr ?_, rise_read D y⟩⟩
  obtain ⟨v, t⟩ := small (a := D.rel y) (by simpa)
  exact ⟨⟨sub_nonneg.mpr hi.le, v.le⟩, t.le⟩

lemma Forged.narrow (h : Forged s D) (ha : 0 < a) (hp : 0 < η) :
    ∃ A, Narrow s D A a η := by
  have big := h.nest
  obtain ⟨r, hr, box⟩ := fits_prism big.sound ha
  obtain ⟨F, e, hi, k, ε, w, eq⟩ := h
  subst D
  let D := F.drum hi ε
  -- First get control of the cavity via a slightly larger drum C.
  have small : ∀ᶠ d in 𝓝[>] 0, d ∈ Ioc 0 ε := Ioc_mem_nhdsGT w.1
  obtain ⟨d, p, q⟩ := (small.and (e.cavity (lt_min hr hp))).exists
  let C := F.drum hi d
  let A := F.drum hi (d/2)
  have nest : s.Nest C := e.nest _ k _ ⟨p.1, p.2.trans w.2⟩
  have f : C.full ⊆ D.full :=
    fun _ hx => ⟨hx.1, sub_nonpos.mpr ((sub_nonpos.mp hx.2).trans p.2)⟩
  have g : A.full ⊆ interior C.full := by
    rintro y ⟨t, ry⟩
    have l : C.r y < 0 := sub_neg.mpr ((sub_nonpos.mp ry).trans_lt (half_lt_self p.1))
    exact nest.sound.mem_interior_full ⟨t, l.le⟩ l
  have sub := g.trans (interior_subset.trans f)
  refine ⟨A, big, e.nest _ k _ ⟨half_pos p.1, (half_lt_self p.1).le.trans (p.2.trans w.2)⟩,
    rfl, sub, fun hy => ⟨fun wy => ⟨sub hy, wy.2⟩, fun wy => ⟨hy, wy.2⟩⟩, ?_⟩
  intro y hy
  filter_upwards [mem_interior_iff_mem_nhds.mp (g hy)] with z hz edge
  have angle := (cavity_mem (f hz) edge).2
  have q' : ‖D.rel z‖ < min r η := q hi k z ⟨hz, fun wz => edge ⟨f hz, wz.2⟩⟩
  exact ⟨box _ (lt_min_iff.mp q').1 angle, (lt_min_iff.mp q').2⟩

lemma axis_raised (snd : D.Sound) {y} (hy : y ∉ D.punct) (hd : 0 < δ) :
    y ∈ interior (D.raise δ) := by
  have e : X.tail y = D.o := not_not.mp hy
  rw [show y = D.axis (y 0) from (by rw [Drum.axis, ← e, X.cons_tail])]
  have i := snd.cove_full (snd.axis_cove (y 0))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp i,
    (level_reg snd).continuous.continuousAt.eventually (ge_mem_nhds
      (show level D (D.axis (y 0)) < δ by simpa [level]))] with z hz e
  exact (raise_mem _).mpr ⟨hz, fun _ => e⟩

lemma unshift_interior {S : Set (X 4)} {L} (per : Periodic (fun z => z ∈ S) L) {z}
    (hz : z + X.cons L 0 ∈ interior S) : z ∈ interior S := by
  apply mem_interior_iff_mem_nhds.mpr
  exact ((continuousAt_id.add continuousAt_const).eventually
    (mem_interior_iff_mem_nhds.mp hz)).mono fun _ hy => (per _).mp hy

/-- Fit a rim in any positive raise: limiting geometry covers the horizon
and enclosed region strictly; by compactness that gives room to spare. -/
lemma small_rim [rdy : c.Ready] (h : Base s) (g : Shift s p) (k : s.Nest A)
    (hp : 0 < η) (hd : 0 < δ) :
    ∃ r : Rim, r.Good s.L (s.G .inner) (s.H .inner) ∧ r.Close (s.H .inner) η ∧
      Ev (MapsTo p.psi r.core (interior (A.raise δ))) := by
  have opt := h.good.geometry.geo.toStationOpt
  have sub : ∀ᶠ ε in 𝓝[>] 0, Ev (∀ x ∈ tube 1, Cyl.gap (s.H .inner) x < ε →
      p.psi x ∈ interior (A.raise δ)) := by
    apply Spillover.standard
    intro ε he
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x hx hxg
    obtain ⟨n, _, y, _, cv⟩ := (PeriodCompact.tube h.good.pos _).slip_cv hx
    have hy : Cyl.gap (s.H .inner) y ≤ 0 := by
      refine le_trans (le_max_right (-0.1) _) (le_of_tendsto_of_tendsto
        (cv.post (opt.horizon .inner).continuous_guard.continuousAt)
        (he.mono_right nhdsWithin_le_nhds) ?_)
      change Ev _
      evt [hxg, he.ev eventually_mem_nhdsWithin] with hxg hp
      rw [gap_periodic (opt.horPeriodic .inner) |>.int_mul n x]
      exact max_le (le_trans (by norm_num) (le_of_lt hp)) hxg.le
    have i : s.orbit.psi y ∈ interior (A.raise δ) := by
      by_cases punct : s.orbit.psi y ∈ A.punct
      · exact interior_mono (wedge_raise hd.le) (k.strict _ hy punct)
      · exact axis_raised k.sound punct hd
    evt [(g.psi cv).val.ev (isOpen_interior.mem_nhds i), g.period, g.charts] with hi he ch
    apply unshift_interior ((raise_echo k.echo δ).int_mul n)
    rwa [← he, ← ch.psi_shift, he]
  have pos : ∀ᶠ e in 𝓝[>] 0, e ∈ Ioc 0 η := Ioc_mem_nhdsGT hp
  obtain ⟨e, he, we⟩ := (pos.and sub).exists
  obtain ⟨r, good, cl⟩ := Rim.exists_good opt ((by norm_num : 100 ≤ 10^20).trans rdy.large) he.1
  refine ⟨r, good, fun x hx => (cl x hx).trans_le he.2, ?_⟩
  evt [we]
  exact fun x hx => we x hx.1 (cl x hx)

end radius

def basis (q : Aug.Play c) (ρ : ℝ) (S : Set (X 4)) : Region :=
  ⟨q.phi '' S, min ρ 1⟩

/-- A lab region, on which we'll need robust outflow.
The wedge is the stage with raise zero. -/
def stage (A : Drum) (q : Aug.Play c) (ρ d : ℝ) : Region :=
  basis q ρ (A.raise d)

/-- Corrected template, with geometric and jet conditions at the seam. -/
structure Seat (s : Station c) (D A : Drum) (σ a η ρ : ℝ) (q : Aug.Play c) (g G : TenF) : Prop
    extends Weld s q (face D q a 0) (m c + 5) G g where
  room : Room D a σ
  fits : Fits s D q
  trim : Trim s D q σ g
  reg : COn (m c + 5) G (tube 0.8)
  narrow : Narrow s D A a η
  repeatG : Periodic G s.L
  pos : 0 < ρ
  inward : A.InwardImage q.phi ρ

def Out (A : Drum) (q : Aug.Play c) (ρ : ℝ) (G : TenF) (x : X 4) : Prop :=
  Temporal (tensor G x) ∧
  (q.psi x ∉ A.wedge → IsTime (tensor G x) dtCov (grad4 (level A ∘ q.psi) x)) ∧
  (∀ d, 0 ≤ d → x ∈ frontier (stage A q ρ d).carrier →
    Aug.Barrier (stage A q ρ d).carrier (tensor G x) x)

/-- Outflow condition for all raises, even allowing a small perturbation
flat on the smaller wedge on this slice. -/
def Ward (A : Drum) (q : Aug.Play c) (ρ υ : ℝ) (G : TenF) : Prop :=
  ∀ x, q.psi x ∈ A.full → ∀ w, Alteration c (stage A q ρ 0) υ (x 0) w →
    Out A q ρ (G+w) x

section real

variable {q : Aug.Play c} {d : ℝ}

lemma image_phi {k} (ch : q.Charts k) {S x} :
    x ∈ q.phi '' S ↔ q.psi x ∈ S :=
  Set.ext_iff.mp (ch.homeo.image_eq_preimage_symm _) x

lemma stage_mem {k} (ch : q.Charts k) {x} :
    x ∈ (stage A q ρ d).carrier ↔ q.psi x ∈ A.raise d :=
  image_phi ch

lemma stage_zero : (stage A q ρ 0).carrier = q.phi '' A.wedge := by
  unfold stage basis; rw [Drum.raise_zero]

namespace Seat

variable {g G : TenF} (h : Seat s D A σ a η ρ q g G) {x : X 4}
include h

lemma stage_base :
    x ∈ (stage A q ρ 0).carrier ↔ q.psi x ∈ A.wedge := by
  rw [stage_mem h.fits.solves.charts, Drum.raise_zero]

lemma domain (hx : q.psi x ∈ A.full) :
    x ∈ q.domain ↔ q.psi x ∈ A.wedge := by
  rw [h.fits.solves.charts.mem_domain, h.fits.domain, h.narrow.wedge hx]

lemma mem (hx : q.psi x ∈ A.full) : x ∈ tube 0.4 :=
  (h.fits.solves.charts.psi_tube (by norm_num)).mp (h.narrow.nest.sound.bounded hx)

lemma full (hx : x ∈ (stage A q ρ d).carrier) : q.psi x ∈ A.full :=
  ((stage_mem h.fits.solves.charts).mp hx).1

lemma echo {S} (p : Periodic (fun x => x ∈ S) s.L) :
    Periodic (fun x => x ∈ q.phi '' S) s.L := by
  have ch := h.fits.solves.charts
  intro x
  dsimp only
  rw [image_phi ch, image_phi ch]
  have e := ch.psi_shift 1 x
  rw [h.fits.period, Int.cast_one, one_mul] at e
  rw [e]
  exact p _

lemma domain_echo : Periodic (fun x => x ∈ q.domain) s.L := by
  unfold Aug.Play.domain
  rw [h.fits.domain, ← Drum.raise_zero]
  exact h.echo (raise_echo h.narrow.big.echo _)

lemma full_echo : Periodic (fun x => x ∈ q.phi '' A.full) s.L :=
  h.echo fun x => by simp [Drum.full, tube, rad, h.narrow.nest.echo x]

lemma stage_echo : (stage A q ρ d).Echo s.L :=
  h.echo (raise_echo h.narrow.nest.echo d)

lemma valid {S} (dr : A.DrumSet S) : (basis q ρ S).Valid :=
  let ch := h.fits.solves.charts
  ⟨ch.homeo.isClosedMap _ (h.narrow.nest.sound.closed dr),
    fun _ hx => to_one (small_ball (h.mem (dr.subset_full ((image_phi ch).mp hx)))),
    lt_min h.pos zero_lt_one, min_le_right ..,
    (h.inward.hCones dr).mono (min_le_left ..)⟩

lemma closed : IsClosed q.domain := by
  change IsClosed (h.fits.solves.charts.homeo '' q.D)
  rw [h.fits.domain]
  exact h.fits.solves.charts.homeo.isClosedMap _ h.narrow.big.sound.isClosed_wedge

lemma above_near (hx : q.psi x ∈ A.full) :
    ∀ᶠ y in 𝓝 x, y ∉ q.domain → y ∈ face D q a a ∧ ‖D.rel (q.psi y)‖ < η := by
  have ch := h.fits.solves.charts
  filter_upwards [(ch.psi_reg x).continuousAt.eventually (h.narrow.above hx)] with y near off
  rw [ch.mem_domain, h.fits.domain] at off
  have t := near off
  exact ⟨by rw [face, paint, image_comp, image_phi ch]; exact t.1, t.2⟩

lemma above (hx : q.psi x ∈ A.full) :
    x ∉ q.domain → x ∈ face D q a a ∧ ‖D.rel (q.psi x)‖ < η :=
  (h.above_near hx).self_of_nhds

lemma edge (hx : q.psi x ∈ A.full) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier q.domain → y ∈ face D q a 0 := by
  filter_upwards [(h.above_near hx).eventually_nhds] with y hy front
  refine h.room.seam h.fits ?_ (h.closed.frontier_subset front)
  apply (face_closed h.fits.solves.charts h.room.sound).closure_subset
  rw [frontier_eq_closure_inter_closure] at front
  rw [mem_closure_iff_frequently]
  exact ((mem_closure_iff_frequently.mp front.2).and_eventually hy).mono fun _ a => (a.2 a.1).1

open Classical

lemma paste {x : X 4} (hx : q.psi x ∈ A.full) (hd : x ∈ q.domain)
    {f₁ f₂ : TenF} {n : ℕ} (hf : CAt n f₁ x)
    (seam : ∀ᶠ y in 𝓝 x, y ∈ face D q a 0 → JEq y n f₂ f₁) :
    JEq x n (q.domain.piecewise f₁ f₂) f₁ := by
  by_cases hi : x ∈ interior q.domain
  · refine (JEq.of_eq hf ?_).symm
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact (ite_eq_left hy).symm
  have fr : x ∈ frontier q.domain := ⟨subset_closure hd, hi⟩
  have e := (h.edge hx).and seam
  obtain ⟨a, b⟩ := e.self_of_nhds
  obtain ⟨ct, jets⟩ := paste_frontier (f := q.domain.piecewise f₁ f₂) fr hf (b (a fr)).left
    (.of_forall fun _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩)
    (e.mono fun _ j g w lw => (j.2 (j.1 g)).symm.jets w (by exact_mod_cast lw))
  exact ⟨ct, hf, fun w lw => jets w (by exact_mod_cast lw)⟩

lemma piece_off {f₁ f₂ : TenF} {x} (off : x ∉ q.domain) :
    q.domain.piecewise f₁ f₂ =ᶠ[𝓝 x] f₂ :=
  eventually_of_mem (h.closed.isOpen_compl.mem_nhds off) fun _ hy => ite_eq_right hy

lemma piece_per {f₁ f₂ : TenF} (h₁ : Periodic f₁ s.L) (h₂ : Periodic f₂ s.L) :
    Periodic (q.domain.piecewise f₁ f₂) s.L := by
  intro x
  simp [Set.piecewise, h.domain_echo x, h₁ x, h₂ x]

end Seat
end real

/-! ### Residual supply by extension

On the narrower drum we need minus the residual on the new side,
zero on the old. By agreement with the upper data, residual jets vanish
at the seam so this prescription is regular. It's K-small since on the
new side we're in the positive prism.
-/

open Classical

def raw (s : Station c) (q : Aug.Play c) (G : TenF) :=
  q.domain.piecewise 0 ((nearOp s).F G)

-- We negate this field on the full region.

def Force (s : Station c) (A : Drum) (q : Aug.Play c) (G z : TenF) : Prop :=
  ∀ x, q.psi x ∈ A.full → z x = -(raw s q G x)

section supply

variable [c.Ready] {B : TenF} {g G : ℋ TenF}

lemma raw_tiny (kit : Kit s D K b p σ g)
    (i : Improved s D σ a B K b G)
    (seat : Ev (Seat s D A σ a η ρ p g G)) {x : ℋ (X 4)}
    (hx : Ev (x ∈ p.phi '' A.full)) : KSmall K b (m c) (raw s p G) x := by
  have full : Ev (p.psi x ∈ A.full) := by
    evt [seat, hx]; exact (image_phi seat.fits.solves.charts).mp hx
  by_cases hd : Ev (x ∈ p.domain)
  · have j : Ev (JEq x (m c) (raw s p G) 0) := by
      evt [seat, full, hd]
      exact seat.paste full hd contDiffAt_const (.of_forall seat.solves)
    exact flat_sym j
  · have top : Ev (x ∈ face D p a a ∧ x ∈ tube 0.8) := by
      evt [seat, full, Ev.not_iff.mpr hd] with seat full off
      exact ⟨(seat.above full off).1, small_ball (seat.mem full)⟩
    obtain ⟨_, hy, step⟩ := kit.face_step x (top.mono And.left)
    apply (i.error hy (top.mono And.right) step).congr
    evt [seat, Ev.not_iff.mpr hd] with seat off; exact seat.piece_off off

lemma Kit.supply (kit : Kit s D K b p σ g)
    (i : Improved s D σ a B K b G)
    (seat : Ev (Seat s D A σ a η ρ p g G)) :
    ∃ z : ℋ TenF, Supply s B K b G z ∧ Ev (Force s A p G z) := by
  let δ := min ρ 1
  let dirs := {w : X 4 | w 0 < 0}
  have v := seat.mono fun h => h.valid .full
  have ck : Ev (CKCones (p.phi '' A.full) dirs δ (δ/4)) :=
    v.mono fun v => v.cones.ck v.pos (min_le_right ..)
  refine ⟨-(ckExtend (p.phi '' A.full) dirs δ (δ/4) (raw s p G)),
    ⟨i.base, i.pos, i.cool, i.periodic, ?_, i.reg, fun _ _ hx => i.cv hx, ?_⟩, ?_⟩
  · evt [seat, ck]
    have per : Periodic (raw s p G) s.L :=
      seat.piece_per (fun _ => rfl) (op_periodic i.base seat.repeatG)
    intro x
    rw [Pi.neg_apply, Pi.neg_apply,
      ck.ckExtend_period (fun y => (seat.full_echo y).to_iff), funext per]
  · intro x _ _ _
    refine (Gauge.sym_ckExtend ck (.const _) (.const _) ?_ ?_).neg
    · intro hx k hk
      have t := raw_tiny kit i seat (x := x) (by evt [hx, v]; exact v.closed.closure_subset hx)
      exact (t.uc k hk).mono fun h => h.ckAt _
    exact fun y hy => raw_tiny kit i seat (hy.mono fun h => interior_subset h.1)
  · evt [seat, ck]; intro x hx
    rw [Pi.neg_apply, ck.ckExtend_eqOn _ (subset_closure
      ((image_phi seat.fits.solves.charts).mpr hx))]

end supply

/-! ### Deploying the wave repair

Given an outflow condition on raised regions, get a standard positive
raise supporting a repair solution. Overspill from all infinitesimal
raises; see `Supply.solve`. The rim can be fitted afterward.
-/

lemma Seat.sets {q g G z} (h : Seat s D A σ a η ρ q g G)
    (f : Force s A q G z) {υ d} (ward : Ward A q ρ υ G) (hd : 0 ≤ d) :
    LabSets s G z υ (stage A q ρ 0) (stage A q ρ d) := by
  refine ⟨?_, h.valid (.raise _ le_rfl), h.valid (.raise _ hd), h.stage_echo, h.stage_echo,
    fun x hx => le_trans (show rad x ≤ _ from h.mem (h.full hx)) (by norm_num), ?_, ?_⟩
  · rw [stage_zero]; exact image_mono (wedge_raise hd)
  · intro x hx
    have dom := (h.domain (h.full hx)).mpr (h.stage_base.mp hx)
    rw [f x (h.full hx)]
    simp [raw, dom]
  · intro x hx w hw
    obtain ⟨t, _, b⟩ := ward x (h.full hx) w hw
    exact ⟨t, b 0 le_rfl, b d hd⟩

lemma stage_close (snd : A.Sound) (g : Shift s p) {d : ℋ ℝ} (hd : Cv d 0)
    (ε : ℝ) (he : 0 < ε) :
    Ev (∀ x ∈ (stage A p ρ d).base, ∃ y ∈ (stage A p ρ 0).base, ‖x-y‖ ≤ ε) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨y, hy⟩ := (Ev.exists_iff (r := fun y => y ∈ A.raise d ∧ p.phi y = X.cons 0 x)).mp hx
  have full := hy.mono fun h => show y ∈ A.full from h.1.1
  have time := hy.mono fun h => show y 0 = 0 by rw [← p.phi_time y, h.2]; rfl
  have compact : Ev (y ∈ Cyl.slab {(0:ℝ)}) := by
    evt [time, full]
    exact ⟨full.1, time⟩
  obtain ⟨z, zm, cv⟩ := exists_cv_mem (slab_compact isCompact_singleton) compact
  have zw : z ∈ A.wedge := by
    refine wedge_mem.mpr ⟨cv.mem_closed snd.isClosed_full full, fun hs => ?_⟩
    apply le_of_tendsto_of_tendsto (cv.post (level_reg snd).continuous.continuousAt) hd
    change Ev _
    evt [hy, (cv.post A.rel_reg.continuous.norm.continuousAt).ev (gt_mem_nhds hs)] with hy small
    exact ((raise_mem _).mp hy.1).2 small
  have dist := ((g.phi cv).val.sub (g.phi (show Cv z z from cv_const)).val).norm
  evt [dist.eventually (ge_mem_nhds (a := ε) (by simpa)), hy] with close hy
  refine ⟨X.tail (p.phi z), ?_, ?_⟩
  · change X.cons _ _ ∈ (stage A p ρ 0).carrier
    rw [stage_zero]
    refine ⟨z, zw, ?_⟩
    have c := X.cons_tail (p.phi z)
    rw [p.phi_time, show z 0 = 0 from zm.2] at c
    exact c.symm
  · have t := (X.norm_tail_le (p.phi y - p.phi z)).trans close
    simpa [hy.2] using t

lemma Supply.seated {B : TenF} {g G z : ℋ TenF}
    (h : Supply s B K b G z) (shift : Shift s p)
    (seat : Ev (Seat s D A σ a η ρ p g G)) (f : Ev (Force s A p G z))
    (ward : ∀ υ : ℋ ℝ, Cv υ 0 → Ev (Ward A p ρ υ G)) :
    ∃ d > 0, ∃ (υ : ℋ ℝ) (w : ℋ TenF), K.Bd (-b) υ ∧ Ev (Ward A p ρ υ G) ∧
      Ev (Repair s G z υ (stage A p ρ 0) (stage A p ρ d) w) := by
  obtain ⟨υ, bnd, solve⟩ := h.solve
  have guard := ward υ (bnd.cv_of_neg (neg_lt_zero.mpr h.pos))
  have snd : A.Sound := Ev.const_iff.mp (seat.mono fun r => r.narrow.nest.sound)
  have ex : ∃ d > 0, Ev (∃ w, Repair s G z υ (stage A p ρ 0) (stage A p ρ d) w) := by
    refine Spillover.right fun d hd dp =>
      solve _ _ ⟨?_, ⟨_, Ev.all rfl⟩, stage_close snd shift hd⟩
    evt [seat, f, guard, dp]
    exact seat.sets f guard dp.le
  obtain ⟨d, hd, hx⟩ := ex
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp hx
  exact ⟨d, hd, υ, w, bnd, guard, hw⟩

/-! ### Gluing

Glue on the entire full drum; regularity holds before adding the
wave repair. Its agreement on the old side extends to a neighborhood
(relative to that side) on the interior of the raise.
-/

def glue (q : Aug.Play c) (g G w : TenF) : TenF :=
  q.domain.piecewise g G + w

namespace Seat
open StableAttractors.Extensions

variable {q : Aug.Play c} {g G z w : TenF} {x : X 4} {r : Rim} {d υ : ℝ}
  (h : Seat s D A σ a η ρ q g G)
  (rep : Repair s G z υ (stage A q ρ 0) (stage A q ρ d) w)

include h

lemma ray_closed : IsClosed (range q.ray) := by
  have e : range q.ray = {x | q.ray (x 0) = x} := by
    ext
    exact ⟨by rintro ⟨_, rfl⟩; simp, fun hx => ⟨_, hx⟩⟩
  have ct : Continuous q.ray :=
    continuous_iff_continuousAt.mpr fun _ => (h.fits.solves.charts.ray_reg _).continuousAt
  rw [e]
  exact isClosed_eq (ct.comp (continuous_apply _)) continuous_id

include rep

lemma smooth (hx : x ∈ tube 0.8) : CAt (m c - 3 : ℕ) (G+w) x :=
  ((h.reg x hx).lower (by enat_omega)).add (rep.size x).smooth

lemma bounded (hL : 0 < s.L) :
    ∃ C : ℝ, ∀ x ∈ tube 0.8, ‖tape (m c - 3) (G+w) x‖ ≤ C := by
  have p : Periodic (G+w) s.L := Function.Periodic.add h.repeatG rep.periodic
  have i := (PeriodCompact.tube hL 0.8).image (p.tape_jet (m c - 3)) (fun x hx =>
    ((h.smooth rep hx).tape _ (by rw [zero_add])).continuousAt.continuousWithinAt)
  obtain ⟨C, b⟩ := i.isBounded.exists_norm_le
  exact ⟨C, fun x hx => b _ (mem_image_of_mem _ hx)⟩

lemma added (hx : q.psi x ∈ A.full) (off : x ∉ q.domain) :
    JEq x (m c - 3 : ℕ) (glue q g G w) (G+w) :=
  (JEq.of_eq (h.smooth rep (small_ball (h.mem hx))) <|
    (h.piece_off off).symm.add (EventuallyEq.refl _ w)).symm

lemma glued (hx : q.psi x ∈ A.full) {n : ℕ} (hn : n ≤ m c - 3)
    (hg : x ∈ q.domain → CAt n g x)
    (seam : ∀ᶠ y in 𝓝 x, y ∈ face D q a 0 → JEq y n G g) :
    CAt n (glue q g G w) x := by
  by_cases hd : x ∈ q.domain
  · exact (h.paste hx hd (hg hd) seam).left.add ((rep.size x).smooth.lower (by exact_mod_cast hn))
  · exact (h.added rep hx hd).left.lower (by exact_mod_cast hn)

lemma glue_mem (hx : q.psi x ∈ A.full) (hd : x ∈ q.domain) :
    glue q g G w x = g x := by
  have z := rep.zero (h.stage_base.mpr ((h.domain hx).mp hd))
  simp [glue, hd, z]

lemma temporal_level (ward : Ward A q ρ υ G)
    (hf : q.psi x ∈ A.full) (off : x ∉ q.domain) :
    Temporal (tensor (glue q g G w) x) ∧
    IsTime (tensor (glue q g G w) x) dtCov (grad4 (level D ∘ q.psi) x) := by
  obtain ⟨t, l, _⟩ := ward x hf w
    ⟨fun y _ => rep.size y, fun _ hy _ => rep.zero hy⟩
  unfold tensor
  rw [(h.added rep hf off).value, ← h.narrow.level]
  exact ⟨t, l (mt (h.domain hf).mpr off)⟩

lemma fills [c.Ready] (good : r.Good s.L (s.G .inner) (s.H .inner))
    (room : MapsTo q.psi r.core (interior (A.raise d))) (ward : Ward A q ρ υ G)
    (force : Force s A q G z) (base : Base s) (finish : Finish s q) :
    Filled s D η q r (glue q g G w) := by
  have ch := h.fits.solves.charts
  have full : MapsTo q.psi r.core A.full := fun _ hx => (interior_subset (room hx)).1
  have reg : COn (Aug.mid c) (glue q g G w) r.core := fun _ hx =>
    h.glued rep (full hx) (by thinom c) (h.trim.reg _) (.of_forall h.mid)
  have agree (x) (hx : x ∈ r.core) : ∀ᶠ y in 𝓝 x, y ∈ q.domain → glue q g G w y = q.g y := by
    filter_upwards [(ch.psi_reg x).continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp (room hx))] with y hy hd
    exact (h.glue_mem rep hy.1 hd).trans (h.trim.eq hd)
  refine ⟨?_, reg, ?_, ?_, finish _ good _ reg agree ?_, agree,
    fun _ hx => (h.above (full hx.1) hx.2).2, ?_, fun _ hx => h.narrow.full (full hx),
    fun _ hx => (h.temporal_level rep ward (full hx.1) hx.2).2⟩
  · exact Function.Periodic.add (h.piece_per h.trim.periodic h.repeatG) rep.periodic
  · intro x hx
    refine h.glued rep (full hx.1) (by thinom c)
      (fun hd => (h.trim.high _ ⟨hd, hx.2⟩).lower (by thinom c)) ?_
    filter_upwards [h.ray_closed.isOpen_compl.mem_nhds hx.2] with y hy face
    exact (h.high y ⟨face, hy⟩).lower (by thinom c)
  · intro x hx
    by_cases hd : x ∈ q.domain
    · rw [tensor, h.glue_mem rep (full hx) hd]
      exact trim_temporal h.fits h.trim hd
    · exact (h.temporal_level rep ward (full hx) hd).1
  · intro x hx
    have hf := full hx.1
    rw [(resid_same (k := 0) base (to_one (small_ball (h.mem hf)))
        (h.temporal_level rep ward hf hx.2).1 ((h.added rep hf hx.2).lower (by thinom c))).value,
      rep.solves ((stage_mem ch).mpr (interior_subset (room hx.1))),
      Pi.add_apply, force x hf]
    simp [raw, hx.2]
  · obtain ⟨C, bnd⟩ := h.bounded rep base.good.pos
    refine ⟨C, fun l hl x hx => ?_⟩
    have lw : l.length ≤ m c - 3 := by thinom c
    rw [(h.added rep (full hx.1) hx.2).jets l (by exact_mod_cast lw)]
    exact (norm_le_pi_norm (tape _ (G+w) x) ⟨l, lw⟩).trans
      (bnd x (small_ball (h.mem (full hx.1))))

end Seat

/-- Given an improvement G seated on a narrow drum, with robust
outflow: produce the thin force, solve, glue and check gain. -/
lemma Kit.finish [c.Ready] {B : TenF} {g G : ℋ TenF}
    (kit : Kit s D K b p σ g) (hp : 0 < η)
    (i : Improved s D σ a B K b G)
    (seat : Ev (Seat s D A σ a η ρ p g G))
    (ward : ∀ υ : ℋ ℝ, Cv υ 0 → Ev (Ward A p ρ υ G)) :
    ∃ r f, Collar s D K b η p r f := by
  obtain ⟨z, sp, force⟩ := kit.supply i seat
  obtain ⟨d, hd, υ, w, bnd, guard, repair⟩ := sp.seated kit.shift seat force ward
  have n := Ev.const_iff.mp (seat.mono fun h => h.narrow)
  obtain ⟨r, good, cl, room⟩ := small_rim kit.input.base kit.shift n.nest hp hd
  refine ⟨r, glue p g G w, good, cl, ?_, ?_⟩
  · evt [seat, repair, room, guard, force, kit.input.finish] with seat rep room ward force f
    exact seat.fills rep good room ward force kit.input.base f
  intro l hl x hx
  have hf : Ev (p.psi x ∈ A.full) := by
    evt [room, hx]
    exact (interior_subset (room hx.1)).1
  have top : Ev (x ∈ face D p a a) := by
    evt [seat, hf, hx]; exact (seat.above hf hx.2).1
  have mem : Ev (x ∈ tube 0.8) := by
    evt [seat, hf]; exact small_ball (seat.mem hf)
  obtain ⟨_, hy, step⟩ := kit.face_step x top
  have near := i.close hy mem step l hl
  have tw : KSmall K b ((m c - 3:ℕ):ℕ∞) w x :=
    Gauge.Sym.of_jetBound (repair.mono fun r => r.size x) bnd.dom
  have lw : (l.length : ℕ∞) ≤ ((m c - 3:ℕ):ℕ∞) := by thinom c
  apply (near.add (tw.bd l lw)).congr
  evt [seat, repair, hf, hx, mem]
  have e : pds l (G+w) x = _ := pds_add l
    ((seat.reg _ mem).lower (by thinom c)) ((repair.size x).smooth.lower lw)
  rw [(seat.added repair hf hx.2).jets l lw, e]
  abel

/-! ### Outflow from skew and tape proximity

To obtain barriers we use stability of Guards at small perturbations in
aligned slice tapes, requiring *exact* evolution of the pose by the
slice metric. We have it for the template plus any allowed alteration:
at the marked point the spatial tape equals the given one.
-/

def lined (q : Aug.Play c) (G : TenF) := pullMetric q.phi (tensor G)

/-- Tape of spatial derivatives of the pulled metric. -/
def view (q : Aug.Play c) (G : TenF) (y : X 4) :=
  tape (c.N+1) (lined q G ∘ X.cons (y 0)) (X.tail y)

section real
variable {q : Aug.Play c} {G : TenF} {x : X 4}

lemma lined_echo {k} (ch : q.Charts k) (n : ℤ) (x) (G B : TenF)
    (e : ∀ y, G (y + X.cons (n*q.L) 0) = B y) :
    lined q G (x + X.cons (n*q.L) 0) = lined q B x := by
  unfold lined pullMetric tensor
  rw [ch.phi_shift, e, jac_of_shift (ch.phi_shift n)]

lemma view_echo {k} (ch : q.Charts k) (n : ℤ) (x) (G B : TenF)
    (e : ∀ y, G (y + X.cons (n*q.L) 0) = B y) :
    view q G (x + X.cons (n*q.L) 0) = view q B x := by
  have i : lined q G ∘ X.cons (x 0 + n*q.L) = lined q B ∘ X.cons (x 0) := by
    funext y; rw [Function.comp_apply, X.cons_add_time, lined_echo ch n _ G B e]; rfl
  simp [view, i]

-- Unalign guards to outflow information in the lab. See also
-- the analogous covector calculation in Third.Wedge.Persist.

lemma guards_lab {ε} (ch : q.Charts 1) (snd : A.Sound)
    (hg : A.GuardsAt ε (lined q G (q.psi x)) (q.psi x)) (he : 0 < ε)
    (hx : q.psi x ∈ A.full) (ρ) :
    Out A q ρ G x := by
  have det := (ch.psi_det le_rfl x).ne'
  have dx := (ch.psi_reg x).diff1
  have dt : (jac q.psi x).tp.mv dtCov = dtCov := by
    rw [Mat.tp_mv_dtCov, jac_time_row dx (.of_forall q.psi_time)]
  have met : (lined q G (q.psi x)).pull (jac q.psi x) = tensor G x := by
    change pullMetric q.psi (pullMetric q.phi (tensor G)) x = _
    rw [← pullMetric_comp _ (ch.phi_reg _).diff1 dx,
      show q.phi ∘ q.psi = id from funext ch.phi_psi, pullMetric_id]
  refine ⟨?_, fun hn => ?_, fun d hd hy => ?_⟩
  · have p := Oriented.pull hg.temporal det
    rwa [met, dt] at p
  · have lv : CAt 1 (level A) (q.psi x) :=
      (level_reg snd).contDiffAt
    have grad : grad4 (level A ∘ q.psi) x = (jac q.psi x).tp.mv (grad4 (level A) (q.psi x)) :=
      funext fun i => pd_comp i lv.diff1 dx
    rw [grad, ← met, ← dt, isTime_pull det]
    have v := cavity_mem hx hn
    apply Drum.GuardsAt.time snd hg he v.1.le v.2.le
    intro e
    have eq : q.psi x = A.axis (q.psi x 0) := by rw [Drum.axis, ← e, X.cons_tail]
    apply hn; rw [eq]; exact snd.axis_mem_wedge _
  · have hf : q.psi x ∈ frontier (A.raise d) :=
      Aug.unchart_frontier hy (ch.pose_reg _) (ch.pose_valid _)
    rw [← ch.phi_psi x]
    exact Aug.Barrier.chart (Drum.GuardsAt.barrier_raise snd hg he hd hf)
      (ch.pose_reg _) (ch.pose_valid _)

lemma cons_reg (t) {k : ℕ∞} {z : X 3} : CAt k (X.cons t) z := by
  unfold CAt; fun_prop

variable {υ t : ℝ}

lemma skew_law [c.Ready] (f : Fits s D q)
    (reg : CAt (c.N+1) G (q.ray t)) (domain : q.ray t ∈ q.domain)
    (j : JEq (q.pose t).center (c.N+1) (G ∘ X.cons t) (q.g ∘ X.cons t)) :
    skew c q.rates (lined q G ∘ X.cons t) = 0 := by
  have ch := f.solves.charts
  have m : JEq _ (c.N+1) (tensor G ∘ X.cons t) (tensor q.g ∘ X.cons t) :=
    j.post (p := unpack) (CAt.unpack contDiffAt_id)
  have tg : Temporal ((tensor q.g ∘ X.cons t) (q.pose t).center) :=
    f.solves.sol.ok.temporal_domain domain
  have tv : Temporal ((tensor G ∘ X.cons t) (q.pose t).center) := by rwa [m.value]
  refine skew_of_pose ((ch.pose_reg t).lower (by thinom c)) (ch.pose_valid t) ?_ ?_
  · apply TemporalAt.of_symm _ tv (Eventually.of_forall (tensor_symm _))
    exact reg.tensor
  rw [Source.poseVel_eq (ch.pose_valid t) m.left tv, m.tape (by simp),
    ← Source.poseVel_eq (ch.pose_valid t) m.right tg]
  exact (f.solves.sol.slots t trivial).fst.fst

-- The template plus alteration still satisfies the pose law:
-- on this slice its jets and the play's agree at the ray.

lemma Seat.skew [c.Ready] {w g} (h : Seat s D A σ a η ρ q g G)
    (alt : Alteration c (stage A q ρ 0) υ t w) :
    skew c q.rates (lined q (G+w) ∘ X.cons t) = 0 := by
  have r := h.room
  have ray := ray_seam (q := q) r.sound r.pos t
  have dom := r.domain h.fits ray
  obtain ⟨_, st⟩ := h.narrow.big.sturdy
  have gj := ((h.mid _ ray).trans (trim_match h.fits st h.trim dom)).lower
    (show (c.N:ℕ∞)+1 ≤ Aug.mid c by thinom c)
  have reg : CAt (c.N+1) (G+w) (q.ray t) :=
    gj.left.add ((alt.size _ (q.ray_time t)).smooth.lower (by thinom c))
  apply skew_law h.fits reg dom
  rw [show q.ray t = X.cons t (q.pose t).center from rfl] at gj reg
  refine (JEq.of_closure (reg.comp _ (cons_reg t)) (gj.left.comp _ (cons_reg t)) ?_).trans
    (gj.pre (cons_reg t))
  have v : (stage A q ρ 0).Valid := h.valid (.raise _ le_rfl)
  apply closure_mono (s := interior (X.cons t ⁻¹' (stage A q ρ 0).carrier))
  · apply interior_mono
    intro y hy
    simp [alt.zero _ hy (X.cons_zero ..)]
  rw [(v.cones.lip_slice v.pos t).closure_interior]
  refine subset_closure ?_
  rw [mem_preimage, stage_zero]
  have snd := h.narrow.nest.sound
  exact ⟨A.axis t, snd.axis_mem_wedge _, by rw [Drum.axis, snd.center]; rfl⟩

end real

lemma lined_cv {k : ℕ∞} {p : ℋ (Aug.Play c)} {q : Aug.Play c}
    {G : ℋ TenF} {B : TenF} {x : ℋ (X 4)} {y : X 4}
    (phi : CvJet (k+1) p.phi x q.phi y) (h : CvJet k G (p.phi x) B (q.phi y)) :
    CvJet k (lined p G) x (lined q B) y :=
  phi.pull_metric (h.smooth (CAt.unpack contDiffAt_id))

lemma view_cv {p : ℋ (Aug.Play c)} {q : Aug.Play c} {G : ℋ TenF} {B : TenF}
    {x : ℋ (X 4)} {y} (cv : Cv x y)
    (phi : CvJet (c.N+2) p.phi x q.phi y) (h : CvJet (c.N+1) G (p.phi x) B (q.phi y)) :
    Cv (view p G x) (view q B y) := by
  have j := lined_cv (phi.lower (by enat_omega)) h
  have split := cv.post X.continuous_tail.continuousAt
  have t := cv.post (continuous_apply 0).continuousAt
  have sp : CvJet (c.N+1) (X.cons (x 0)) (X.tail x) (X.cons (y 0)) (X.tail y) :=
    (CvJet.const t).xcons (CvJet.id split)
  exact (CvJet.comp (by simpa only [X.cons_tail] using j) sp).tape_lim_of_le (by simp)

variable [c.Ready]

lemma lined_reg {q : Aug.Play c} {G : TenF} {x : X 4}
    (ch : q.Charts (Aug.mid c)) (h : CAt (c.N+1) G (q.phi x)) :
    CAt (c.N+1) (lined q G) x :=
  (lined_cv (p := q) (G := G) (B := G) (x := x)
    (CvJet.fixed ((ch.phi_reg x).lower (by thinom c)) cv_const)
    (CvJet.fixed h cv_const)).reg

def CheckView (s : Station c) (ε : ℝ) (q : Aug.Play c) (υ : ℝ) (G : TenF) : Prop :=
  ∀ x ∈ tube 0.4, ∀ w : TenF, Wave.JetBound (m c - 3) w (q.phi x) υ →
    dist (view q (G+w) x) (view s.orbit (s.g .inner) x) < ε

/-- With the narrow drum fixed, choose an alarm threshold. To get robust
outflow it suffices that perturbations keep the view within this threshold. -/
lemma alarm (h : Base s) (good : Source.Good c s.v) (n : Narrow s D A a η) (σ ρ : ℝ) :
    ∃ ε > 0, ∀ {q g G}, Seat s D A σ a η ρ q g G → q.rates = s.v →
      ∀ {υ}, CheckView s ε q υ G → Ward A q ρ υ G := by
  replace n := n.nest
  have ch := h.solves.charts
  have per : Periodic s.orbit.aligned s.L := by
    intro x
    have eq := lined_echo ch 1 x _ _ (h.solves.periodic.g.int_mul 1)
    rw [Int.cast_one, one_mul] at eq; exact eq
  have reg : COn (c.N+1) s.orbit.aligned A.full := by
    intro x hx
    exact lined_reg ch ((base_reg h _ ((ch.phi_tube (by norm_num)).mpr hx.1)).lower (by thinom c))
  obtain ⟨ε, pos, k⟩ := Drum.Guards.stable_full
    n.sound (by rwa [n.rates]) h.good.pos n.echo n.guards reg per
  refine ⟨ε, pos, ?_⟩
  intro q g G seat rates υ test x hx w alt
  have f := seat.fits.solves.charts
  refine guards_lab (f.lower (by thinom c)) n.sound ?_ pos hx ρ
  let t := x 0
  have eq : q.psi x = X.cons t (X.tail (q.psi x)) := by
    simpa only [q.psi_time] using (X.cons_tail (q.psi x)).symm
  rw [eq]
  refine k t (lined q (G+w) ∘ X.cons t) ?_ ?_ ?_ _ (by rwa [← eq])
  · intro y hy
    have mem := (f.phi_tube (by norm_num)).mpr (n.sound.bounded hy)
    exact (lined_reg f (((seat.reg _ (small_ball mem)).lower (by thinom c)).add
      ((alt.size _ (by simp [t])).smooth.lower (by thinom c)))).comp _ (cons_reg t)
  · rw [n.rates, ← rates]
    exact seat.skew alt
  intro y hy
  refine ⟨(tensor_symm _ _).pull _, ?_⟩
  have e := test _ (n.sound.bounded hy) w (alt.size _ (by simp [t]))
  simp only [view, X.cons_zero, X.tail_cons] at e
  exact e.le

variable {G : ℋ TenF} {B : TenF} {ε : ℝ}

def Clear (s : Station c) (B : TenF) (ε : ℝ) : Prop :=
  ∀ x ∈ tube 0.4, dist (view s.orbit B x) (view s.orbit (s.g .inner) x) < ε

-- If a standard template avoids triggering the alarm at zero perturbation,
-- the check succeeds for nearby templates and size of perturbation
-- tending to zero. Reduce to compact block, perturbation included.

lemma check_view (h : Base s) (g : Shift s p) (c0 : Clear s B ε)
    (per : Ev (Periodic G s.L))
    (cv : ∀ (x : ℋ (X 4)) y, Cv x y → Ev (x ∈ tube 0.4) →
      CvJet (c.N+1) G x B y)
    {υ : ℋ ℝ} (small : Cv υ 0) :
    Ev (CheckView s ε p υ G) := by
  simp only [CheckView, Ev.forall_iff, Ev.imp_iff]
  intro x hx w hw
  obtain ⟨n, _, y, ⟨hy, _⟩, cy⟩ := (PeriodCompact.tube h.good.pos _).slip_cv hx
  let v : ℋ (X 4) := X.cons (n*s.L) 0
  have dx : Ev (p.phi (x+v) + -v = p.phi x) := by
    evt [g.charts, g.period] with ch e
    unfold v; rw [← e, ch.phi_shift]; abel
  have k := g.phi cy
  have z : CvJet (c.N+1) (shift (-v) w) (p.phi (x+v)) 0 (s.orbit.phi y) :=
    ((jetBound_zero hw small).translate dx).lower (by thinom c)
  have mem : Ev (p.phi (x+v) ∈ tube 0.4) := by
    evt [g.charts, hx] with ch hx; rw [ch.phi_tube (by norm_num)]
    simpa [v, tube, rad] using hx
  have cj : CvJet (c.N+1) (G + shift (-v) w) (p.phi (x+v)) B (s.orbit.phi y) := by
    simpa using! (cv _ _ k.val mem).add z
  have cp := view_cv cy k cj
  have ch := h.solves.charts
  have reg := base_reg h _ ((ch.phi_tube (by norm_num)).mpr (to_one (small_ball hy)))
  have k0 := (Shift.base h).phi cy
  have cs := view_cv cy k0 (CvJet.fixed (reg.lower (by thinom c)) k0.val)
  evt [(cp.dist cs).eventually (gt_mem_nhds (c0 y hy)), per, g.period, g.charts] with ld per ep hp
  rw [← view_echo ch n x (s.g .inner) (s.g .inner) (h.solves.periodic.g.int_mul n)]
  rw [← view_echo hp n x (G + shift (-v) w) (G + w), ep]
  · exact ld
  · intro u; rw [ep]; simp [shift, v, per.int_mul n u]

-- In particular we can choose a standard taper that itself passes.

lemma Plan.clear {E} (h : Plan s D σ a E) (pos : 0 < ε) :
    ∃ B, Ideal s D σ a B ∧ Clear s B ε := by
  obtain ⟨t, cv, tp⟩ := exists_pos_cv_zero
  apply Ev.const_iff.mp
  let B : ℋ TenF := taper s (face D s.orbit a a) E t
  have cb : Clear s (s.g .inner) ε := fun _ _ => by rw [dist_self]; exact pos
  have check : Ev (CheckView s ε s.orbit 0 B) := check_view h.base (Shift.base h.base) cb
    (tp.mono fun ht => h.perT ht)
    (fun _ _ cxy hx => (h.cv tp cv cxy
      (to_one (small_ball (cxy.mem_closed (tube_closed _) hx)))).lower (by simp))
    tendsto_const_nhds
  evt [check, tp, h.cool tp cv] with check tp cool
  refine ⟨B, h.ideal tp cool, fun x hx => ?_⟩
  have b := check x hx 0 ⟨contDiffAt_const, fun _ _ => by simp⟩
  rw [add_zero] at b
  exact b

end Thin
end

-- end internal

namespace Surgery

open Wedge
open Thin -- internal

/-- Characteristic fill [V N1], up to an enclosing rim. -/
public theorem fill_collar {c : Source.Config} [c.Ready]
    {s : Station c} {D : Drum} {K : Scale} {b : ℝ} {p : ℋ (Aug.Play c)}
    (h : Intake s D K b p)
    (hg : Source.Good c s.v)
    (hd : ∃ F, s.Engine F ∧ ∃ hi ∈ Icc F.upper (2*F.upper),
      ∃ δ ∈ Ioc 0 F.top, D = F.drum hi δ)
    (hr : Ev (p.rates = s.v))
    (hp : ∀ (t : ℋ ℝ) (u : ℝ), Cv t u → CvJet (c.N+2) p.pose t s.orbit.pose u)
    {η : ℝ} (hη : 0 < η) :
    ∃ r f, Collar s D K b η p r f := /-impl-/ by
  change Forged s D at hd
  obtain ⟨σ, g, u⟩ := h.upper
  have kit : Kit s D K b p σ g := ⟨h, Shift.of_pose h.base h.fits hp, u, hd.nest.sturdy⟩
  -- Standard choices in order: prism; narrow drum; alarm threshold; taper.
  obtain ⟨a, E, plan⟩ := kit.plan
  obtain ⟨A, n⟩ := hd.narrow plan.room.pos hη
  have ch := h.base.solves.charts
  have per : Ev (Function.Periodic p.pose s.L) := by
    evt [h.fits] with f; rw [← f.period]; exact f.solves.charts.pose_per
  obtain ⟨ρ, pp, inward⟩ := Drum.InwardImage.stable_cv ch.pose_valid h.base.good.pos ch.pose_per
    n.nest.inward per (fun t y cv => (hp t y cv).lower (by thinom c))
  obtain ⟨ε, pos, listen⟩ := alarm h.base hg n σ ρ
  obtain ⟨B, j, c0⟩ := plan.clear pos
  -- Improve the taper to match the moving data.
  obtain ⟨G, i, weld⟩ := kit.improve j
  have seat : Ev (Seat s D A σ a η ρ p g G) := by
    evt [h.fits, u.trim, i.reg, weld, i.periodic, inward] with f t rg w per inward
    exact ⟨w, j.room, f, t, rg, n, per, pp, inward⟩
  -- Only remains to verify robust outflow via view proximity.
  apply kit.finish hη i seat
  intro υ small
  have check := check_view h.base kit.shift c0 i.periodic
    (fun _ _ cv hx => (i.cv (hx.mono fun hx => small_ball hx) cv).lower (by thinom c))
    small
  evt [seat, hr, check]; exact listen seat hr check

end Surgery

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
