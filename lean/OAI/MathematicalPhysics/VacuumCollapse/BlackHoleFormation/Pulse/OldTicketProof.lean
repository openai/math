module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.BalanceProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tuned
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.TicketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.IdealAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Land
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Board
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.ScreenProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.SlabMono
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.VIPhysicalZoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts

/-!
# From old solutions to the pulse ticket supply

Iteration of the old stability result, starting from an ideal
strand with successful aim. Provider for `TicketAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Reading news after departure

Use the prescribed shear characterisation of AP data in a known
realization germ at every point. In particular no gluing of the
realizing AP fields needed here. The readout is a statement about
the metric alone, via the shared marking.
-/

section
namespace Pulse

open Set Filter AP AP.Scri
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable [PhysicalAPI] {a : ℝ} {T L : Tilt} {S : Beam} {G : V 4 → Mat 4 4}

private lemma localGear (h : AtMinus a L S G) {p : Sky} (hu : p.2 ≠ 0) (hv : a ≤ p.1) :
    ∃ s, Gear L G s p ∧ (s (here p)).t 2 = S p := by
  obtain ⟨hg, s, he, hn⟩ := h.germ (here p) hu rfl hv
  obtain ⟨hd, hf, -, hp⟩ := hn.self_of_nhds le_rfl
  refine ⟨s, ⟨hu, hg.of_le (by decide), he, hd.differentiableAt (by decide), hf, ?_, ?_⟩, ?_⟩
  · have u : ∀ᶠ q in 𝓝 (here p), q.u ≠ 0 :=
      continuousAt_snd.eventually (eventually_ne_nhds (show (here p).2 ≠ 0 from hu))
    have w : ∀ᶠ q in 𝓝 (here p), q.w < 2 :=
      continuousAt_fst.snd.eventually (gt_mem_nhds zero_lt_two)
    filter_upwards [u, w, hn] with q hq hw H hw'
    exact (cg_event hq hw (isInv_lapse L q hq) (he _ hq)).trans (H hw').2.2.1.symm
  · have hc : ContinuousAt here p :=
      (continuousAt_fst.prodMk_nhds tendsto_const_nhds).prodMk_nhds continuousAt_snd
    exact (hc.eventually hn).mono fun _ H =>
      let g := ((H le_rfl).2.2.2 rfl).gauge
      ⟨g.dyad, g.boost⟩
  · exact (hp rfl).shear

lemma AtMinus.insignia [ReadAPI] (h : AtMinus a L S G)
    {B : Bridge} (hB : B.Good) (hT : Sweep T L)
    {σ : News} (hs : σ.Smooth)
    (he : ∀ p : Sky, a ≤ p.1 → p.2 ≠ 0 → S p = B.aimed σ T p)
    (p : V 4) (hp : p ∈ NP.cyl) (hv : a ≤ B.mark T p 0) :
    News.Insignia G B.scale (B.mark T) σ p := by
  obtain ⟨q, hu, rfl⟩ := hB.cast_surj hT hp
  rw [hB.mark_cast hT hu] at hv
  obtain ⟨s, hg, d⟩ := localGear h hu hv
  exact (ReadAPI.insignia_iff hT hB hg (hs.angular _ hp)).mpr (d.trans (he q hv hu))

end Pulse
end

/-!
## Chopped notices

In station units the chops still form a stable family in
the news offset; rescaling is a homeomorphism in Schwartz.
And in an AP bridge calibrated on a quiet tail, the base chop has
identical shear there (even though the chop occurs at *early*
times), once the chopping time is sufficiently remote.
-/

section
namespace Pulse.Old

open Set Filter AP AP.Scri
open scoped Topology

lemma tendsto_zoom {L : ℝ} (hL : 0 < L) :
    Tendsto (News.zoom L) newsSmall newsSmall := by
  refine tendsto_newsSmall.mpr ⟨eventually_newsSmall_schwartz.mono
    (fun _ h => h.zoom hL), fun k w ε he => ?_⟩
  obtain ⟨C, hC, h⟩ := News.control_zoom hL k w
  exact (eventually_newsSmall_control k w (div_pos he hC)).mono fun _ hf =>
    mul_div_cancel₀ ε hC.ne' ▸ h hf

variable {rig : NP.Rig} {b : Fills} (hb : b.Good rig) {M : ℝ} (hM : 0 < M)
include hb hM

lemma Fills.Good.offset (N : ℕ) {s : News} (hs : s ∈ b.U)
    {t : ℕ → News} (ht : Tendsto t atTop newsSmall) :
    ∃ s' : ℕ → News,
      Filling.Conv rig atTop (fun i => b.solve N (s' i)) (b.solve N s) ∧
      ∀ᶠ i in atTop, s' i ∈ b.U ∧
        News.zoom M (b.solve N (s' i)).f = News.zoom M (b.solve N s).f + t i := by
  let t' (i) := News.zoom (M⁻¹) (t i)
  have ht' : Tendsto t' atTop newsSmall := (tendsto_zoom (inv_pos.mpr hM)).comp ht
  refine ⟨fun i => s + t' i, (hb.varies N hs).reindex ht', ?_⟩
  refine (ht'.eventually (hb.open_news _ hs).2).mono fun i hi => ⟨hi, ?_⟩
  rw [hb.add N hi, hb.add N hs]
  dsimp only [t']
  rw [← add_assoc, News.zoom_add, News.zoom_mul, mul_inv_cancel₀ hM.ne', News.zoom_one]

lemma Fills.Good.balanced {B : Bridge} (hg : B.Good) {a : ℝ}
    (h : B.Balanced (News.zoomShear M b.center.shear) a) :
    ∀ᶠ N in atTop, B.Balanced (News.zoomShear M (b.solve N 0).shear) a := by
  obtain ⟨C, hC⟩ := hg.bounded_above a
  filter_upwards [hb.match_chop (C/M)] with N hN p hp hq
  have hn := rad_n hq
  have hs : News.zoomShear M (b.solve N 0).shear (B.cast straight p) =
      News.zoomShear M b.center.shear (B.cast straight p) := by
    refine congrArg (M • ·) (hN _ (News.old_mem.mpr
      (hg.cyl_cast straight hq)) ?_)
    rw [News.old_time]
    refine div_le_div_of_nonneg_right (hC _ ?_ _ hn) hM.le
    simpa [tilt, straight, aim] using hp.le
  rw [← h p hp hq]
  simp only [Bridge.aimed, Bridge.via, hs]

end Pulse.Old
end

/-!
## Booking tickets from a boat at the ideal chop limit

Assume the material at the chop limit already comes with a boat at
high enough regularity. It suffices to check the static tail and
the pinning for *this* boat; we then get everything required through
the four perturbation steps by the old stability results.

We isolate a step argument, used also to inductively book room for the
last three perturbations. Perturbed boat margins and tuning margins are
chosen uniformly within each approximating sequence; there is no need
to select continuations continuously across sequences.
-/

section
namespace Pulse.Old
open Set Filter SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star AP AP.Scri
open scoped Topology

variable {row : Star.Row} {x : Aim} {ε a : ℝ} {B : Bridge}
  {rig : NP.Rig} {mark : V 4 → V 4} {f : Filling} {j k : ℕ}

def book [ExtractAPI] (ε : ℝ) (row : Star.Row) (f : Filling) (b : Sol) (y : Inlet) : Booking :=
  ⟨b.embark ε y, f.notice row.mass⟩

lemma late_zero {y : Notice} {T L : Tilt}
    (hB : B.Good) (hs : Sweep T L) (he : T a = straight a) (hl : y.Late B a)
    {p} (hp : p ∈ NP.cyl) (hv : B.mark T p 0 ≤ a) : y.σ p = 0 := by
  have hn := hB.sky_ray (sky_ne hp)
  rw [← hB.send_decode hp]
  refine hl _ ?_ _ hn
  have hm := (hs.mono hn).monotone hv
  rw [he] at hm
  exact (hs.target _ (B.ray p)).symm.trans_le (hm.trans_eq (by simp [straight, aim]))

variable [ExtractAPI] [CoreKit]

structure Fits (row : Star.Row) (rig : NP.Rig) (mark : V 4 → V 4) (x : Aim)
    (ε a : ℝ) (B : Bridge) (j : ℕ) (f : Filling) (b : Sol) (y : Inlet)
    (r : ℝ) : Prop where
  budget : ∃ J, row.Valid J ∧ j + 10 ≤ J
  base : rig.Good
  fill : f.Good rig mark
  sol : b.Good (j + 10) row ε rig f
  boat : Boarded j ε a r b y
  pins : x.Pins b.address
  tune : b.Rigged B row.mass ε mark f (Embark.band a r)

namespace Fits

variable {b : Sol} {y : Inlet} {r : ℝ}
  (h : Fits row rig mark x ε a B j f b y r)

section
include h

lemma mass : 0 < row.mass := h.budget.choose_spec.1.sample_match.pos
lemma pos : 0 < ε := h.boat.embark.cargo.pos
lemma band : b.b.v ∈ Embark.band a r := by
  rw [h.boat.v]
  exact Embark.band_mem h.boat.embark.width.le

end

variable [CurvatureAPI] [PhysicalAPI] [ReadAPI]

section
variable [News.Insignia.API]
include h

lemma anchor {p : Sky} (hp : p.1 ∈ Embark.band a r) (hq : p.2 ≠ 0) :
    (b.embark ε y).S p = B.aimed (book ε row f b y).x.σ straight p :=
  (h.boat.shore hp hq).anchor h.tune.good (h.fill.notice h.mass).shear
    (fun _ hz he => Tuned.insignia h.tune h.mass h.pos h.fill hz (he.symm ▸ hp))

lemma valid_of_ancient (hj : 42 ≤ j) (hk : k ≤ j)
    (hi : B.Inertial)
    {Λ : Mat 4 4} (hu : B.restSky.Uses Λ)
    (ha : B.Ancient (f.notice row.mass) a y.bill) :
    Booking.Valid (warranty row x Λ) k a B (book ε row f b y) r := by
  have hs := h.sol.mono (show 42 ≤ j+10 by omega)
  refine ⟨?_, h.boat.embark.lower hk, h.fill.notice h.mass, h.anchor, hi, ha⟩
  refine ⟨hu, ⟨rig, b.c, b.b, b.fields f, row.mass, ε⟩, rfl, h.tune.scale.symm, h.boat.v, rfl,
    rfl, hs.reply, hs.zero, ?_, h.pins, ⟨r, h.boat.embark.width, @h.boat.metric⟩, ?_⟩
  · have past := h.fill.pastOK h.base hs.shape.past
    intro fuel
    exact ⟨h.mass, h.pos, hs.shape, hs.fits, hs.join, past, fuel⟩
  · intro G S T L y sw he late hu minus heq
    refine Tuned.reads h.mass h.fill rfl rfl h.tune h.band sw ?_
      hu.shear hu.primitive ?_ ?_
    · show T =ᶠ[𝓝 b.b.v] straight
      rwa [h.boat.v]
    · intro p hp hv
      exact add_eq_left.mpr (late_zero h.tune.good sw he.eq_of_nhds late hp
        (hv.trans_eq h.boat.v))
    · intro p hp hv
      exact minus.insignia h.tune.good sw hu.shear heq p hp (h.boat.v ▸ hv)

end

variable [PerturbAPI] [CoreClean]

lemma advance (hj : 42 ≤ j) (h : Fits row rig mark x ε a B (j+500) f b y r)
    {f' : ℕ → Filling} (hf : ∀ᶠ i in atTop, (f' i).Good rig mark)
    (hc : Filling.Conv rig atTop f' f) :
    ∃ r' ≤ r, ∃ b' : ℕ → Sol, ∃ y' : ℕ → Inlet,
      Embark.Conv j a (fun i => (b' i).embark ε (y' i)) (b.embark ε y) ∧
      ∀ᶠ i in atTop, Fits row rig mark x ε a B j (f' i) (b' i) (y' i) r' := by
  obtain ⟨J, hr, hJ⟩ := h.budget
  obtain ⟨b', hs⟩ := PerturbAPI.step (k := j+10) hr (by omega) hJ h.pos h.base h.fill hf hc h.sol
  have hp := h.pins.eventually (B := fun i => (b' i).address) (fun _ hn =>
    (hs.addr hn).tendsto.mono_left (prod_mono le_rfl nhdsWithin_le_nhds))
  have ht := Board.track h.sol hs h.tune h.band
  rw [h.boat.v] at ht
  have hx : Boarded j ε a r b y :=
    { h.boat with embark := h.boat.embark.lower (by omega) }
  obtain ⟨d, ⟨-, hd⟩, ht, y', hy, cv⟩ := (Eventually.and (Ioc_mem_nhdsGT h.boat.embark.width)
    (ht.and (Board.carry (h.sol.mono (by omega)) hx hs))).exists
  refine ⟨d, hd, b', y', cv, ?_⟩
  filter_upwards [hf, hs.good, hy, hp, ht] with i hf hs hy hp ht
  exact ⟨⟨J, hr, by omega⟩, h.base, hf, hs, hy, hp, ht⟩

variable {g : Fills} (hf : g.Good rig)
include hf

variable {N : ℕ} {s : News}

lemma step (hj : 42 ≤ j) (hs : s ∈ g.U)
    (h : Fits row rig g.z x ε a B (j+500) (g.solve N s) b y r)
    (t : ℕ → News) (ht : Tendsto t atTop newsSmall) :
    ∃ s' : ℕ → News, ∃ r', ∃ b' : ℕ → Sol, ∃ y' : ℕ → Inlet,
      Embark.Conv j a (fun i => (b' i).embark ε (y' i)) (b.embark ε y) ∧
      ∀ᶠ i in atTop, s' i ∈ g.U ∧
        News.zoom row.mass (g.solve N (s' i)).f = News.zoom row.mass (g.solve N s).f + t i ∧
        Fits row rig g.z x ε a B j (g.solve N (s' i)) (b' i) (y' i) r' := by
  obtain ⟨s', hc, hs'⟩ := hf.offset h.mass N hs ht
  obtain ⟨d, -, b', y', cv, he⟩ := h.advance hj (hs'.mono fun _ hi => hf.solve N hi.1) hc
  exact ⟨s', d, b', y', cv, (hs'.and he).mono fun _ ⟨h, h'⟩ => ⟨h.1, h.2, h'⟩⟩

variable [ADM.OffsetAPI] [ConformalAPI] [NP.UAPI] [Seeley.Theory] [News.Insignia.API]
variable {Λ : Mat 4 4} (hu : B.restSky.Uses Λ)
include hu

/-- One extra step is enough for mass balance. -/
lemma valid (hi : B.Inertial) (hj : k + 42 ≤ j) (hs : s ∈ g.U)
    (h : Fits row rig g.z x ε a B (j+500) (g.solve N s) b y r) :
    Booking.Valid (warranty row x Λ) k a B (book ε row (g.solve N s) b y) r := by
  have schwartz : (g.solve N s).f.Schwartz :=
    hf.add N hs ▸ (hf.pulse N).1.add (hf.open_news _ hs).1
  refine h.valid_of_ancient (by omega) (by omega) hi hu ?_
  refine Balance.closure (b := book ε row _ b y) h.tune.good hi (h.fill.notice h.mass)
    (schwartz.zoom h.mass) (h.boat.embark.lower (by omega)) ?_
  intro t ht hc
  obtain ⟨s', d, b', y', cv, he⟩ := h.step hf (by omega) hs t ht
  refine ⟨d, fun i => book ε row (g.solve N (s' i)) (b' i) (y' i), cv.lower (by omega), ?_⟩
  refine he.mono fun i ⟨_, eq, h'⟩ => ⟨h'.fill.notice h.mass, eq, h'.boat.embark.lower (by omega),
    Balance.compact h.base h.mass h'.fill h'.sol h'.boat h'.tune hi ?_⟩
  rw [eq]
  exact hc i

/-- Book room for the remaining perturbations. -/
lemma reserve (hi : B.Inertial) (d : ℕ) (hs : s ∈ g.U)
    (h : Fits row rig g.z x ε a B (k+42 + 500*d + 500) (g.solve N s) b y r) :
    Booking.Room (warranty row x Λ) k a B d (book ε row (g.solve N s) b y) := by
  induction d generalizing s b y r with
  | zero => trivial
  | succ d ih =>
    rw [Nat.mul_succ, ← add_assoc] at h
    rw [Booking.Room]
    intro t ht
    obtain ⟨s', r', b', y', cv, he⟩ := h.step hf (by omega) hs t ht
    exact ⟨r', fun i => book ε row (g.solve N (s' i)) (b' i) (y' i), cv.lower (by omega),
      he.mono fun _ ⟨hs', eq, h'⟩ => ⟨h'.valid hf hu hi (by omega) hs', eq, ih hs' h'⟩⟩

lemma ticket
    (h : Fits row rig g.z x ε a B (k+42 + 500*3 + 500 + 500) g.center b y r)
    {t} (ht : t < a - r)
    (hbal : B.Balanced (News.zoomShear row.mass g.center.shear) t) :
    Ticket (warranty row x Λ) k a (b.embark ε y).toCargo := by
  refine ⟨B, h.tune.good, b.embark ε y, rfl, r, h.boat.embark.lower (by omega),
    fun p hp hq => (h.anchor hp hq).trans (hbal _ (ht.trans_le hp.1) hq), ?_⟩
  have hfc : Filling.Conv rig atTop (fun i => g.solve i 0) g.center :=
    hf.ideal.reindex (tendsto_id.prodMk (tendsto_const_pure.mono_right pure_le_newsSmall))
  obtain ⟨r', hr, b', y', cv, he⟩ := h.advance (by omega)
    (Eventually.of_forall fun i => hf.solve i hf.origin) hfc
  have hlt : t < a - r' := ht.trans_le (by gcongr)
  refine ⟨r', fun i => book ε row (g.solve i 0) (b' i) (y' i), cv.lower (by omega), ?_⟩
  filter_upwards [he, hf.balanced h.mass h.tune.good hbal] with i hi hb'
  have hc := (hf.pulse i).2.zoom h.mass
  have hB := Balance.inertial h.tune.good (hi.fill.notice h.mass) hc hb'
  exact ⟨hi.valid hf hu hB (by omega) hf.origin, hc, fun p hp => hb' p (hlt.trans hp),
    hi.reserve hf hu hB 3 hf.origin⟩

end Fits

end Pulse.Old
end

/-!
## Supplying tickets

Fix a persistent star row. We use its center to get, for the
chosen mass, a strand of ideal solutions. Rotation fixes the aim;
control of addresses on that strand ensures it is successful through
a *fixed* cap. The screen estimate gives suitable characteristic
data. We turn each such solution into a boat, and can do so after
any time shift, using exactly the same data. (The time shift is
important since the time itinerary of the full experiment depends
on the early choices.) Thus the previous perturbation argument gives
tickets, with the same cargo for every time shift.
-/

section
namespace Pulse.Old
open Set Filter SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star AP AP.Scri
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Ideal

/-- The available datum extends through the edge. -/
lemma through {j m ε b g D δ r c M} (hs : Start j m ε b g D δ r c M)
    (hd : 0 < δ) (hc : ∀ n, rad n = 1 → ContinuousAt D n)
    {n} (hn : rad n = 1) :
    ContinuousAt (fun n => level m ε (D n + δ/2)) n ∧
      b.edge n < level m ε (D n + δ/2) := by
  have he := hs.buffered.pos
  have hl : 0 < 2*m - ε * (D n + δ/2) := by
    apply (inv_pos.mp (hs.buffered.roof hn).1).trans
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (add_lt_add_right (half_lt_self hd) _) he) _
  refine ⟨(continuousAt_const.sub (continuousAt_const.mul
    ((hc n hn).add continuousAt_const))).inv₀ hl.ne', ?_⟩
  exact Collar.edge_below hs hn (by linarith) (inv_pos.mpr hl)

/-- Inlet with quiet bill. -/
def incoming (ε : ℝ) (f : Beam) : Inlet := ⟨f, fun _ => (ε, 0, 0)⟩

lemma good_incoming [ExtractAPI] {k m ε v a D δ f}
    (h : Left k m ε v a D δ f) :
    (incoming ε f).Good k :=
  ⟨fun _ => h.cd, h.spin, cash_mass ε⟩

/-- Reserve for four perturbation steps plus the balance reserve, starting with base k. -/
def base (k : ℕ) := k + 42 + 500*3 + 500 + 500

end Ideal

variable [IdealAPI] [PerturbAPI] [FillsAPI]
    [ExtractAPI] [PhysicalAPI] [CurvatureAPI] [ReadAPI]
    [News.Insignia.API] [ADM.OffsetAPI] [ConformalAPI] [NP.UAPI] [Seeley.Theory]
    [Cartan.GeometryAPI] [Cartan.YMAPI] [NP.G.GAPI]

namespace Ideal

variable [CoreKit] [CoreClean]
variable {row : Star.Row} {k j J : ℕ} (hr : row.Valid J)
    {r : NP.Rig} (hg : r.Good)
    {Λ : Mat 4 4} (hΛ : NP.Alt.Sphere.Frame Λ)
    (hj : base k + 20 ≤ j) (hk : base k + 10 ≤ J)
    {x : Aim}
include hr hg hΛ hj hk

lemma allowable_of_start {m ε b g D δ}
    (hs₀ : Start j m ε b g D δ r row.sample row.mass) (hd : 0 < δ)
    (hc : ∀ n, rad n = 1 → ContinuousAt D n)
    {f : Beam} (hl : Left (base k) m ε b.v g.a D δ f)
    (hp : x.Pins (b.addr g.G)) :
    ⟨ε, incoming ε f, b.edge⟩ ∈ allowable (warranty row x Λ) k := by
  intro v
  obtain ⟨b', g', hs, rfl, hshift, hedge, haddr⟩ := IdealAPI.shift hs₀ v
  obtain ⟨t, ht⟩ := hs.tail
  obtain ⟨u, B, hu, htune, hbal, huse⟩ :=
    Tuned.ideal hΛ hr.sample_match.pos hs.buffered.pos hg hs.ref.1 hs.ref.2 ht
  obtain ⟨s, rfl, rfl, hsol⟩ := Collar.completion (k := base k + 10)
    (by omega) hd hg hu.center hu.centered hr hs
  have hboard := Board.center hs.buffered.pos hsol
    (fun _ hp hw => (ht.collar (ht.margin.trans_eq hp.1.symm) hw).mono fun _ h => h.2.2.2.2.2.2)
    (good_incoming hl) (fun _ => rfl) (fun _ => through hs hd hc)
    (fun _ _ hv hw hgood => hl.eq hgood (fun q => (congrFun hshift q).trans (by rw [hv])) hw.2)
  obtain ⟨d, hboard, -, hd⟩ := (hboard.and (Ioo_mem_nhdsGT (sub_pos.mpr ht.margin))).exists
  have ht := lt_sub_comm.mp hd
  change s.address = _ at haddr
  have hfits : Fits row r u.z x ε s.b.v B (base k) u.center s (incoming ε f) d :=
    ⟨⟨J, hr, hk⟩, hg, hu.center, hsol, hboard, haddr.symm ▸ hp, htune.good, htune.scale,
      fun hv hw => htune.seam (ht.trans_le hv.1) hw⟩
  rw [← hedge]
  exact hfits.ticket hu huse ht hbal

lemma supply_of_ready {m s A}
    (hs : Ready j m s r row.sample row.mass A) (hp : x.Pins A) :
    Cargo.Supply (allowable (warranty row x Λ) k) k m := by
  have hkk : k ≤ base k := by unfold base; omega
  obtain ⟨f, hf, ht⟩ := CutData.exists_left (k := base k) (by omega) hs.gathers
  have hp' := hp.eventually (B := fun i => (s.b i).addr (s.g i).G) (fun _ => hs.addr)
  refine ⟨fun i => ⟨s.ε i, incoming (s.ε i) (f i), (s.b i).edge⟩,
    ?_, hs.gathers.small, ⟨_, fun n hn =>
      (hs.edge hn).of_le (Nat.cast_le.mpr (by omega))⟩, fun (d, q) hq =>
      (ht d hq).of_le (Nat.cast_le.mpr hkk)⟩
  filter_upwards [hf, hp'] with i hf hp
  have hm := (hs.start i).buffered.large
  refine ⟨allowable_of_start hr hg hΛ hj hk (hs.start i) hs.gathers.margin
    (fun _ hn => (hs.gathers.cd hn).continuousAt) hf hp, ?_,
    ⟨fun _ => rfl, fun q => hf.zero (inv_nonneg.mpr (by linarith)) q⟩,
    fun _ hw q _ => hf.zero hw.2 q⟩
  refine ⟨(hs.start i).buffered.pos, (good_incoming hf).lower hkk, ?_, fun hn =>
    ((hs.start i).shape.cut.edge_cd hn).of_le (Nat.cast_le.mpr (by omega))⟩
  intro n hn
  obtain ⟨h₁, h₂, h₃⟩ := (hs.start i).shape.cut.bounds hn
  exact ⟨h₁.trans h₂, h₃⟩

end Ideal

public theorem ticketAPI : TicketAPI where
  supply {_ _ J k} hk _ hr := by
    obtain ⟨r, hg, A, hA, h⟩ := IdealAPI.make (k := Ideal.base k + 20)
      (by omega) (by unfold Ideal.base; omega) hr
    refine ⟨A, hA, ?_⟩
    intro row' hr' e d R hR _ _ ht hs hp
    obtain ⟨cap, hcap, hpin⟩ := Aim.exists_pins hA hR ht hs hp
    refine ⟨cap, hcap, fun Λ hΛ m hm => ?_⟩
    obtain ⟨s, hs⟩ := h R hR m hm
    rw [← e, ← d] at hs
    exact Ideal.supply_of_ready hr' hg hΛ le_rfl (by unfold Ideal.base; omega) hs hpin

end Pulse.Old
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Old.ticketAPI
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
