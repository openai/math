module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Renderer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Ribbon
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# Q apertures and slots

Render Q, the first two slots of K, in each of the two campaigns.
Paper III §RQ, compare e.g. §RQ.s2. Static, in original labels.
No clearance pair needed on these sectors.

Six lanes over distinct vertical slices (three ordinary stations and three
beacon stations). In a given lane:

* Horizontal phase direction `ray`, the lift of `station.e`. The tilt frame
  reads pitch coordinates using kx = ray, ky = z − α ray (z vertical unit).
* Clock pitch −α⁻¹ ky; in particular the **horizontal** part is ray
  (note the normalization change compared with P). Probe pitch kx + r ky
  at slope r; αr small. Spell on K's harmonics.
* Thus the horizontal axis coming from the Reed is nearly dual to
  both pitches; locally it is ray.
* Apertures: use peak addresses for the slope windows; price data
  even before full assembly. Horizontal label rate κ^.979; a much
  higher vertical rate.
* `mandateQ`: activities restricted to stations even at gate level.

`hoistQ`: gated aperture setup.
`pitchQDeck`: render (actual slots; see `Renderer`).
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open NonlinearStack LeadingFrame Cadence PortEnvironment FinalInsertion
open Material
open Real (exp)

section

/-! ## Spelling and cue registration -/

lemma slot_tickQ (q) : Master.slot (angQ.tick q) = pitchQ q := by cases q <;> rfl

omit [Scale] in
lemma pitchQ_lt (q) : pitchQ q < 2 := by cases q <;> decide

omit [Scale] in
lemma pitchQ_cover {i : Fin 17} (hi : i < 2) : ∃ q, Cue.Use false q ∧ pitchQ q = i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨.clock, trivial, rfl⟩
  · exact ⟨.probe, trivial, rfl⟩

variable [p : Params]

abbrev spreadQ : 𝓡 := cpowN (0.957 * p.B 800)

lemma meterQ [Farm] [Badge] [Collars] (peak)
    (hs : 1 ≤ ‖meshQ.J‖) : Spelling (scoreQ peak) angQ Master.slot where
  clearance r := by cases r
  later := Nat.lt_succ_self 0
  clock _ := by
    change Key _ 0 (Pi.single 0 1) _
    refine ⟨by simp, fun k => ?_⟩
    by_cases h : k = 0 <;> simp [h]
  probe _ j hj := by
    change Key Master.slot 2 (Pi.single 2 1 + Pi.single 1 j) ‖meshQ.J‖
    refine ⟨by simp, fun k => ?_⟩
    rcases eq_or_ne k 2 with rfl | h
    · simp [hs]
    rcases eq_or_ne k 1 with rfl | h'
    · right
      refine ⟨rfl, ?_⟩
      change j ∈ meshQ.keys at hj
      simpa using And.intro hj.1 (norm_key hj)
    left
    simp [h, h']
  ni _ := by
    refine (NearlyInternalOn.const (Pi.single 2 1)).add (NearlyInternalOn.pi fun k => ?_)
    simp only [Pi.single_apply]
    split_ifs
    · exact .id
    · exact .const _

/-! ## Widths -/

section

wvariable Location
variable {r : Master.Reed} {g : Gate}

lemma landQ_world [StationLaw] [Badge] (i) : landQ i ⊆ Room.world.W := by
  rw [Location.W]
  exact inter_subset_left.trans Station.red

lemma shoreQ_core [StationLaw] : shoreQ ⊆ Room.core := by
  rw [Location.core]
  rintro x ⟨hy, hm⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  exact ⟨⟨yard_mono (by norm_num) hy, StationLaw.inner _ hi.2⟩, (Station.red hi).2⟩

variable [HarmonicTransfer.FarApart] [GridOK]

lemma capsQ : (banner r g).xdirs ⊆ qCaps := by
  intro v hv
  have hx : ∀ i, ki 0.979 ≤ ‖Room.dxStatic i‖ := fun i => (Location.rates i).1
  have hz : ‖Room.dxStatic 2 * v 2‖ ≤ 1 :=
    (norm_le_pi_norm (Room.dxStatic * v) 2).trans hv
  rw [norm_mul] at hz
  have h := Banner.xdirs_le (Real.exp_pos _) hx hv
  constructor <;> trop [h, hz, Location.dx_z (p := p)]

omit [GridOK] in
lemma paceQ {k} (hk : Master.slot k < 2) : ‖spreadQ‖ ≤ ‖Room.world.da k‖ := by
  rw [Location.norm_da, width, ite_eq_right]
  · trop
  exact fun h => hk.not_ge ((show (2 : Fin 17) ≤ Master.slot 17 by decide).trans
    (Master.slot_mono h))

wvariable Strung

lemma canopyQ : Canopy (banner r g) weft spreadQ where
  land := Location.W.subset.trans inter_subset_left
  thick := by
    intro x y hx hy
    exact Strung.add hx hy
  small := by trop
  wider v hv := by
    obtain ⟨h, hz⟩ := capsQ hv
    constructor
    · change ‖_‖ ≤ (price 300)⁻¹
      trop [h]
    · rw [Pi.smul_apply]; trop [hz]
  rooms := by
    intro v hv
    obtain ⟨h, hz⟩ := capsQ hv
    exact ⟨h.trans (by trop), hz.trans (by trop)⟩
  through := fun _ hv => hv.1
  da i := by
    change _ ≤ ‖Room.world.da i‖
    rw [Location.norm_da, width]
    split_ifs <;> trop

wvariable HighQ RoomsQ Lamp StationLaw

abbrev tuneQ := scoreQ highQ

lemma horizonQ (i) : Horizon (tuneQ.lane i) (banner r g) (landQ i) := by
  have h : landQ i ⊆ yard 8 :=
    (landQ_world i).trans <| Location.W.subset.trans inter_subset_left
  have hm := Lamp.menuQ i
  refine ⟨(RoomsQ.market i).open_, RoomsQ.land i, HighQ.ni i, ?_, ?_, ?_⟩
  · exact (hm.ni.mono (prod_mono Subset.rfl h)).mul (.const _)
  · exact fun b hb => ⟨HighQ.reg i b hb, fun x hx =>
      ((HighQ.jet i b hb x hx).mono_set capsQ).mono (by trop)⟩
  · intro b hb
    change RegularOn (fun x => widthQ (rateQ i b x)) _ ∧ _
    refine ⟨((hm.reg b hb).mono h).mul (.const _), ?_⟩
    intro x hx
    obtain ⟨⟨hle, _⟩, hf, _⟩ := hm.fees b hb x (h hx)
    have hg := canopyQ (r := r) (g := g) |>.narrow hf (by trop [hle]) le_rfl
    change 1 ≤ ‖rateQ i b x * _‖ ∧ JetBound _ _ _ ‖rateQ i b x * _‖
    rw [norm_mul]
    exact ⟨by trop [hle], hg.mul (.const _)⟩

lemma standQ : Stand (banner r g) tuneQ angQ shoreQ weft spreadQ (speeds 1.091) where
  canopy := canopyQ
  meter := meterQ _ (by trop [Lamp.gridQ.norm])
  pace q _ k hk := paceQ (by
    change Master.slot k = Master.slot _ at hk
    rw [hk, slot_tickQ]
    exact pitchQ_lt _)
  keys := by change ‖meshQ.J‖ ≤ _; trop [Lamp.gridQ.norm]
  scenery := sceneryQ _
  price := by trop
  dew := (sceneryQ _).dew canopyQ horizonQ

/-! ## Gates -/

abbrev ribbon (q) := tuneQ.wick angQ q

lemma goodQ {q} (hq : tuneQ.Use q) :
    (ribbon q).Good (banner r g) (pitchQ q) := by
  rw [← slot_tickQ]
  exact standQ.cellar.wick hq

class LayoutQ [RibbonQ] : Prop where
  band {q} (hq : tuneQ.Use q) :
    RibbonQ.band (pitchQ q) = (ribbon q).gate Master.slot (pitchQ q)

private lemma layout_hung [RibbonQ] [Stage] [LayoutQ] :
    HungQ where
  laws i hi := by
    obtain ⟨q, hq, rfl⟩ := pitchQ_cover hi
    let B := banner Stage.reed RibbonQ.band
    have h : (ribbon q).SetUp B (pitchQ q) := ⟨goodQ hq, LayoutQ.band hq⟩
    exact h.laws canopyQ.isOpen

end

omit [Scale] p in
theorem hoistQ :
    WStep (HarmonicTransfer.FarApart Lamp HighQ RoomsQ StationLaw GridOK Location Stage Strung)
      (RibbonQ LayoutQ : HungQ) := by
  filter_upwards with p
  intros
  let _ : RibbonQ := ⟨fun i => (ribbon (if i = 0 then .clock else .probe)).gate Master.slot i⟩
  have _ : LayoutQ := by
    constructor
    rintro (_ | _ | _ | _) h
    · cases h
    · cases h
    · rfl
    · rfl
  exact ⟨‹RibbonQ›, ‹LayoutQ›, layout_hung⟩

section

wvariable BandLaw LayoutQ

lemma ribbon_uses (dark) {q} (hq : tuneQ.Use q) :
    (ribbon q).Uses (flag dark) (pitchQ q) :=
  (BandLaw.q dark _ (pitchQ_lt _)).trans (LayoutQ.band hq)

end

omit [Scale] p in
private lemma nonport (i) : (station i).isPort = false := by
  induction i using lanes
  · rw [station_ord]; rfl
  · rw [station_cyan]; rfl

omit [Scale] p in
theorem mandateQ :
    WStep (Lamp RoomsQ StationLaw BandLaw LayoutQ) (: QMandate) := by
  filter_upwards with p
  intros
  constructor
  intro i hi z _ a ha hz
  obtain ⟨q, hq, rfl⟩ := pitchQ_cover hi
  have h : (ribbon q).lit z := by
    by_contra hu
    exact hz ((ribbon_uses false hq).mem.mpr ⟨ha, fun hl => (hu hl).elim⟩)
  obtain ⟨hy, hm⟩ := (sceneryQ highQ).lit hq h
  obtain ⟨j, _, hj⟩ := mem_iUnion.mp hm
  exact ⟨yard_mono (by norm_num) hy, station j, nonport _, hj⟩

end

/-! ## Pitch -/

section

variable [p : Params]
wvariable StationLaw InsertionBounds Badge Collars

def sheetQ (r : Master.Reed) : Renderer (Fin 19) 6 16 where
  rig := rigQ highQ
  a := angQ
  slot := pitchQ
  spin := 0
  H _ x := inj2 (r.axis (x 2))
  fee := speeds 1.091
  P := weft
  s := spreadQ
  M := price 803

end

section
variable [p : Params]
wvariable Lamp HarmonicTransfer.FarApart

private lemma marginQ :
    Renderer.Margin (p.B 812.2) .clear (-1) (-1) spreadQ (speeds 1.091)
      (‖csqrt (εQ * meshQ.step)‖ * ‖meshQ.J‖) (price 803) where
  normalize := by simp
  one := by trop
  probe := by
    rw [Source.probePrice, norm_csqrt (mul_pos Lamp.epsQ.1 Lamp.gridQ.step).le]
    constructor <;> trop [Lamp.epsQ.2, Lamp.gridQ.width, Lamp.gridQ.norm]
  loud := by trop
  contrast := by change _ ≤ ki (-0.94); trop
  chirp := by trop

end

section
variable [p : Params]

open Filter
open scoped Topology

variable [Room] {r : Master.Reed} {g : Gate} {x : AsymptoticVector3} {i : Fin 6}

private def lineQ (x : AsymptoticVector3) (r : Master.Reed) (i) :=
  r.axis =ᶠ[𝓝 (x 2)] fun _ => (station i).e

private lemma note (hr : r.Works) (hx : lineQ x r i)
    (k : Fin 19) (a) :
    LayerMatching.pitch (banner r g) (Master.slot k) (Pi.single k a) x =
      a • (Master.gamma k • ray i + (r.slope k (x 2)) • asymptoticUnitVec 2) := by
  simp only [LayerMatching.pitch, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  change Master.pitch k • (a • _) = _
  rw [smul_comm]
  change a • (Master.pitch k • r.grad k x) = _
  rw [hr.sector _ _ _ hx, ray, inj2_apply, ← mk3_smul (Master.gamma k), mul_zero,
    smul_asymptoticUnitVec_two, ← mk3_add_height, zero_add]

wvariable StationLaw
variable [HarmonicTransfer.FarApart]

private lemma strongSpot (hr : r.Works) (hx : lineQ x r i) :
    Renderer.Spot
      (LayerMatching.pitch (banner r g) 0 (angQ.clock i) x)
      ((-ShearAmplifier.α⁻¹) • (frameQ i).ky)
      (inj2 (r.axis (x 2))) (price 803) := by
  rw [frameQ_ky, smul_sub, smul_smul, neg_mul,
    inv_mul_cancel₀ (show ShearAmplifier.α ≠ 0 from (cpowN_pos _).ne'), neg_one_smul, sub_neg_eq_add,
    add_comm _ (ray i), hx.self_of_nhds]
  constructor
  · exact (note (g := g) hr hx 0 1).trans (by
      simp [Master.gamma, Master.Reed.slope])
  · change ‖_ ⬝ᵥ ray i - 1‖ < 1
    simp [add_dotProduct, ray_dot, smul_dotProduct, asymptoticUnitVec_dotProduct, ray_two]
  · unfold ShearAmplifier.α
    trop [ray_norm i, norm_asymptoticUnitVec (2 : Fin 3)]

private lemma probeSpot [Badge] [Lamp] (hr : r.Works) (hx : lineQ x r i)
    {j} (hj : j ∈ meshQ.keys) :
    Renderer.Spot
      (LayerMatching.pitch (banner r g) 1 (angQ.probe i j) x)
      (RegistrationParameters.probeK (meshQ.slope j) (frameQ i))
      (inj2 (r.axis (x 2))) (price 803) := by
  rw [RegistrationParameters.probeK, frameQ_kx, frameQ_ky, hx.self_of_nhds]
  constructor
  · let k (m) := LayerMatching.pitch (banner r g) 1 m x
    have add (a b) : k (a + b) = k a + k b := by
      simp [k, LayerMatching.pitch, add_smul, Finset.sum_add_distrib, smul_add]
    change k _ = ray i + (j * Master.delta) • _
    calc
      _ = _ := add (Pi.single 2 1) (Pi.single 1 j)
      _ = _ := congrArg₂ (· + ·) (note hr hx 2 1) (note hr hx 1 j)
      _ = _ := by
        simp +decide [Master.gamma, Master.Reed.slope]
        module
  · change ‖_ ⬝ᵥ ray i - 1‖ < 1
    simpa [add_dotProduct, ray_dot, smul_dotProduct,
      sub_dotProduct, asymptoticUnitVec_dotProduct, ray_two,
      mul_comm] using Lamp.gridQ.tilt j hj
  · unfold ShearAmplifier.α
    trop [Lamp.gridQ.max _ hj, ray_norm i, norm_asymptoticUnitVec (2 : Fin 3)]

end

section
variable [p : Params]

wvariable Location GridOK HarmonicTransfer.FarApart

private lemma axisQ {r : Master.Reed} (hr : r.Ready) (g) :
    Renderer.Axis (banner r g) (fun x => inj2 (r.axis (x 2))) (price 803) where
  reg := (hr.reg.comp (RegularOn.id.apply 2) (mapsTo_univ ..)).clm _
  jet x _ := by
    refine (CJet.inj2 ((hr.jet _).comp ?_)).mono (by trop)
    refine PositiveOrderJetBound.of_clm (ContinuousLinearMap.proj 2 : AsymptoticVector3 →L[𝓡] 𝓡) ?_ ?_
    · simp; positivity
    · exact fun v hv => (capsQ hv).2.trans (by trop)
  horizontal _ _ := rfl

wvariable Lamp RoomsQ StationLaw Strung BandLaw LayoutQ
wvariable HighQ Master.Law LongitudeLaw Issued Tuned

private lemma priceQ (dark) :
    (sheetQ Stage.reed).Price (flag dark) (p.B 812.2) cupFee 1 where
  stand := standQ
  order := ⟨(fun h => by cases h), rfl⟩
  slot := slot_tickQ
  usage _ := ribbon_uses dark
  ok := (Tuned.heading dark).ok
  core := shoreQ_core
  zone := RoomsQ.land
  tuning hr := by cases hr
  margin := marginQ
  da q _ := by
    change ‖Room.world.da (angQ.tick q)‖ ≤ _
    rw [Location.norm_da, width]
    split_ifs <;> trop
  axis _ _ := axisQ Issued.ready _
  spot t ht x _ hz := by
    have hl i (hi : x ∈ landQ i) : lineQ x Stage.reed i := plateau_axis _ hi.1.2
    have hw := Master.Law.works _ Issued.ready
    cases t with
    | one => cases ht
    | two => cases ht
    | clock i => exact strongSpot hw (hl i hz)
    | probe i b j => exact probeSpot hw (hl i hz) ht.2

end

section
variable [Params]
wvariable Room InsertionBounds Stage Gates Harp Farm Badge Collars
  BufferedCylinder.Day Cadence.Act LaunchLabels.Address

/-- Rendering of the Q score in both solver campaigns. -/
class PlaybackQ : Prop where
  plays (dark) :
    tuneQ.Plays angQ (flag dark) relay.isle 0 1
end

omit [Scale] in
theorem pitchQDeck :
    WStep (HarmonicTransfer.FarApart GridOK Location Lamp RoomsQ StationLaw Strung
      BandLaw LayoutQ HighQ Master.Law LongitudeLaw Issued Tuned)
      (Harp CastTicket RungQ : PlaybackQ) := by
  filter_upwards with p
  intros
  let d := sheetQ Stage.reed
  let _ : Harp := ⟨d.deck (flag false) root⟩
  have P := priceQ false
  have hi i (h : i < 2) : ∃ q, d.Uses q ∧ d.slot q = i := pitchQ_cover h
  have ticket : CastTicket :=
    { start := rfl
      shore := by
        rintro _ ⟨_, ha⟩
        obtain ⟨i, hu⟩ := mem_iUnion.mp ha
        induction i using lanes
        · rw [station_ord] at hu
          exact Or.inr (mem_iUnion.mpr ⟨_, hu⟩)
        · rw [station_cyan] at hu
          exact Or.inl (mem_iUnion.mpr ⟨_, hu⟩)
      base := rfl
      flat := fun _ _ => rfl
      ticket := fun dark => (priceQ dark).ticket _
      voices := by
        intro i h z hz
        obtain ⟨q, hq, rfl⟩ := hi i h
        change ‖((sheetQ Stage.reed).rack (flag false) ((sheetQ Stage.reed).slot q)).reed.v z‖ ≤ _
        rw [P.order.rack hq]
        exact (P.loud hz hq).1.trans (by change price 803 ≤ _; trop) }
  exact ⟨‹Harp›, ticket, ⟨fun dark => (priceQ dark).grip⟩,
    ⟨fun dark => (priceQ dark).plays root⟩⟩

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
