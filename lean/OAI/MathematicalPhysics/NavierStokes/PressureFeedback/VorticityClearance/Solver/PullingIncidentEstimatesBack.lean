module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Targets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Probe
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.WideAngularSheet

/-!
# Pulling incident estimates back to the stage

The album still covers full spatial steps after booking the incumbent.
Even displacement with *both* the spatial and the angular variable
moving is cheap; the pack therefore pays on the turned ledger. On
the stage the same estimates follow by reading at labels nudged
vertically (B).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Repinning Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

-- Factoring a single step without optimizing class arguments to private lemmas

namespace Wind

/-! Temporal tests use the sharp time width; spatial tests can be
lengthened slightly, allowing us to deduce a fare from an a priori
fare and an improved pointwise bound. -/
section
variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {L : MovingDomain.Ledger X} {p : 𝓡 × X} {F : 𝓡 × X → AsymptoticVector3} {B : ℝ}

theorem spatial (ok : L.OK) (f : MovingDomain.HasLineExtensionBound L F) (hp : p ∈ L.dom)
    (hb : ∀ y, (p.1, y) ∈ L.dom → ‖L.cap p.1 (y - p.2)‖ < 1 → ‖F (p.1, y) - F p‖ ≤ B)
    {v} (hv : ‖L.cap p.1 v‖ < 1) :
    Fare (fun z => F (p.1, p.2 + z • v) - F p) B := by
  have h := ok.time hp
  obtain ⟨a, ha, hv⟩ := MovingDomain.cap_dilates (ok.linear h) v hv
  have expand := (f.loan.space_fare ok hp hv).sub (LineExtensionBound.const _ (F p))
  refine (expand.fare_small ?_ MovingDomain.zero_mem_slit (v := a⁻¹) (by trop [ha])).congr ?_
  · intro z hz
    apply hb
    · exact (ok.slice h).ray hp hv |>.stays z hz
    · rw [add_sub_cancel_left]
      exact MovingDomain.cap_move (ok.linear h) hv hz
  · intro z _
    have n : a ≠ 0 := norm_pos_iff.mp (by trop [ha])
    simp [smul_smul, n]

end

wvariable HarmonicTransfer.FarApart Hotel Booking Accepted

omit [HarmonicTransfer.FarApart] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Base] [Accepted] in
lemma ready : lodge.Ready old HarmonicTransfer.BufferedCylinder.Signal.shutter slim :=
    Hotel.ready le_rfl

omit [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] in
lemma temporal (σ) {t x} (h : (t, x) ∈ lodge.S)
    {w} (hw : w ∈ RP.D.width t) :
    Fare (fun z => old σ (t + z * w, x) - old σ (t, x)) leeway := by
  have s := ready.spot σ
  simpa only [sightline, zero_sub, neg_sub_neg, neg_sub] using!
    ((s.oscillation (Steady.const s.pos.le 0) h hw).mono s.reach.le).neg

abbrev rollOld := roll RP.banner old
abbrev L := Ledger.turn album.L RP.banner.da
omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [Hotel] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Base] [Accepted] in
lemma ok : L.OK := Booking.albumOK.turn

omit [Hotel] in
lemma gap {t x y} (hx : (t, x) ∈ L.dom) (hy : (t, y) ∈ L.dom)
    (near : ‖L.cap t (y - x)‖ < 1) :
    ‖rollOld (t, y) - rollOld (t, x)‖ ≤ leeway := by
  have ht : t ∈ J := hx.1
  change y - x ∈ ((Ledger.turn album.L RP.banner.da).slice t).dir x at near
  rw [Booking.albumOK.ok.slice_eq ht] at near
  refine (Accepted.legacy.move ht hx.2 hy.2 near.1 ?_).1.trans (by trop [Booking.one t])
  simp only [add_sub_cancel]
  exact ⟨_, near.2, fun _ => by simp⟩

lemma shift {p v} (r : MovingDomain.Ray L.sheet p v) :
    Fare (fun z => rollOld (p + z • v) - rollOld p) leeway := by
  rcases p with ⟨t, x⟩
  rcases v with ⟨w, u⟩
  rcases r.mem_dir ok.sheet with ⟨(rfl : u = 0), hw⟩ | ⟨(rfl : w = 0), hu⟩
  · simp
    exact temporal (x.2 - RP.banner.theta x.1) r.mem hw
  · simpa using spatial ok Booking.position.filed r.mem (fun _ => gap r.mem) hu

omit [HarmonicTransfer.FarApart] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Base] [Accepted] in
lemma oldMaps (σ) : MapsTo (MovingDomain.along (old σ)) lodge.S region :=
  fun _ hp => (ready.safe σ _ hp).in_region hp.1.1

/-! ### Album charges -/

def FairHere (b : HarmonicTransfer.TwoRegionControl.Wind) : Prop :=
  ∃ P, 0 ≤ P ∧ P ≤ rate 490.9 ∧ Fair RP.D region b P

variable {b : HarmonicTransfer.TwoRegionControl.Wind}

/-- Read the leeway estimate across offsets as well as at fixed angles. -/
lemma through {vs} (a : FairHere b) (h : ∀ v ∈ vs, ‖v‖ ≤ leeway) :
    let f := sample old (fun t => cds univ vs (b t))
    albumLeaf.Fresh f ∧ ∀ h σ, MovingDomain.LineExtensionBound
      (albumLeaf.day h) (f σ) (rate 490.9) := by
  intro f
  obtain ⟨P, hp, le, fair⟩ := a
  have pay : MovingDomain.LineExtensionBound L (roll RP.banner f) P :=
    fair.over.lineExtensionBound_cds hp region_open ok (fun _ _ => .rfl)
      Booking.position.filed.ni (fun _ h => oldMaps _ h) shift h
  have fresh : albumLeaf.Fresh f :=
    ⟨Booking.position.tag.map₂ (.base Prod.fst) (fun y t => cds univ vs (b t) y), pay.filed⟩
  exact ⟨fresh, fun _ σ => (albumLeaf.improve fresh σ hp
    (fun _ h => timely_of_lineExtensionBound_roll pay ok σ _ h.1)).mono le⟩

lemma read (a : FairHere b) : albumLeaf.Fresh (sample old b) ∧
    ∀ h σ, MovingDomain.LineExtensionBound (albumLeaf.day h) (sample old b σ) (rate 490.9) :=
  through (vs := []) a (by simp)

lemma cost (a : FairHere b) (h σ) :
    MovingDomain.LineExtensionBound (albumLeaf.day h)
      (fun p => jacobianWithin univ (b p.1) (old σ p)) (rate 491) := by
  let k := Geo.rod leeway
  have norm : ‖k‖ = leeway := Geo.norm_rod (by trop [])
  refine LineExtensionBound.of_entry (by positivity) fun i j => ?_
  have m := (through (vs := [k • asymptoticUnitVec j]) a
    (by simp [norm_smul, norm_asymptoticUnitVec, norm])).2 h σ
  refine ((((LineExtensionBound.const _ k⁻¹).smul m).apply i).mono
    (by rw [norm_inv, norm]; trop [])).congr ?_
  intro p _
  symm
  change (k⁻¹ • dirDerivWithin univ (k • asymptoticUnitVec j) (b p.1) (old σ p)) i =
    dirDerivWithin univ (asymptoticUnitVec j) (b p.1) (old σ p) i
  rw [dirDerivWithin_smul_dir, inv_smul_smul₀ (Geo.rod_ne _)]

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID]
  [Hotel] [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] in
lemma jac_eq (a : FairHere b) {Y} (t : MovingDomain.Travel lodge.S Y)
    (m : MapsTo (MovingDomain.along Y) lodge.S region)
    {p} (hp : p ∈ lodge.S) :
    MovingDomain.jacY Y (fun p => b p.1 (Y p)) p = jacobianWithin univ (b p.1) (Y p) := by
  obtain ⟨_, _, _, f⟩ := a
  exact MovingDomain.jacY_along (w := Function.uncurry b) (t.slice p.1) hp
    (f.reg.regAt (region_open.mem_nhds (m hp))).freeze

/-! ### Stage -/

variable [Profile] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory]
variable {l : Stock} {x e : Pose}

omit [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] [Booking]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Accepted] in
lemma ambient {p} (hp : Cheap RP.D p) : FairHere p.ambient :=
  ⟨_, by trop [], by trop [], (Profile.report ready.dial).ambient hp⟩

omit [Profile] [Geo.SectorTheory] [Geo.CollarTheory] [Booking]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] in
lemma incident (hx : Playing l x) : FairHere x.pack.incident :=
  ⟨_, by trop [], by trop [], (hx.cheap le_rfl).fair ready.dial⟩

omit [HarmCol] in
lemma grad (hx : Playing l x) (h σ) :
    MovingDomain.LineExtensionBound (l.day h)
      (MovingDomain.jacY (x.G σ) (sample x.G (total x).ambient σ)) (rate 491) :=
  have a := ambient hx.total_cheap
  ((hx.up.carries h σ).pull (cost a h σ)).congr fun _ hp =>
    jac_eq a (hx.travelG σ) (fun _ hp => (hx.safeG σ hp).in_region hp.1.1) hp.1

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma disc (s : Row l x e) (σ)
    (p) (hp : p ∈ lodge.S) :
    Disc (fun z => sample (path x e z).G (total (path x e z)).ambient σ p) := by
  have fixed {b} (a : FairHere b) : Disc (fun z => sample (path x e z).G b σ p) :=
    -- `congr` avoids an expensive Disc-level defeq check.
    (s.disc_B σ hp ((read a).2 _ σ).filed).congr fun _ _ => rfl
  have base := fixed (ambient s.base.total_cheap)
  refine (base.add (Disc.id.smul (fixed (incident s.direction)))).congr fun z _ => ?_
  rw [show total (path x e z) = total x + z • e.pack from (add_assoc ..).symm,
    Pack.ambient_add (total x) (z • e.pack), Pack.incident_smul]
  rfl

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ Weather

omit [Profile] [Geo.SectorTheory] [Geo.CollarTheory] in
/-- Where the depth factor would become expensive, all times
of the day are still in the prefix so the increment vanishes. -/
lemma cheap (hx : Playing l x) (h σ) :
    MovingDomain.LineExtensionBound (l.day h)
      (sample x.G x.pack.incident σ) (rate 492 / depthProfile h.t) := by
  rcases le_total (depthProfile h.t) (rate 490) with low | high
  · have pay := (read (incident hx)).2 h σ
    exact ((hx.up.carries h σ).pull pay).mono (by trop [low])
  · refine ((LineExtensionBound.zero _ (Y := AsymptoticVector3)).mono
      (by trop [])).congr ?_
    intro p hp
    have ht : p.1 ∈ J := hp.1.1
    have pre := Atlas.to_prefix le_rfl hp.1.1.1
      (by rw [Atlas.depth_J le_rfl ht]; exact high.trans (Booking.same h.time hp.2).ge)
    have pin := Atlas.prefix_pin le_rfl (Atlas.J_screen le_rfl ht).2 pre
    have eq := Weather.held hx.pin ⟨pin, (Atlas.prefix_small pre).trans (by norm_num)⟩
    rw [Pack.ambient_eq] at eq
    have van : x.pack.incident p.1 = 0 := by simpa using eq
    exact congrFun van (x.G σ p)

end Wind

public theorem stepBreeze [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
      Profile Weather Accepted Hotel Booking)
      (: Breeze) := by
  filter_upwards
  intros
  exact {
    album := (Wind.read (Wind.ambient Accepted.owner.resident.cheap)).1
    fresh hx := hx.up.pull (Wind.read (Wind.ambient hx.total_cheap)).1
    grad := Wind.grad
    cheap := Wind.cheap
    disc := Wind.disc }

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
