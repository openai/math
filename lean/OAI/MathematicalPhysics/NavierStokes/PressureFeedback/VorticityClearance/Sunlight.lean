module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Express
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CadenceSchedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Performance
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback Filter
open BufferedCylinder (Day Hall)
open HarmonicTransfer (FarApart)
open WindingPlacement LaunchLabels PortEnvironment Arcade Cleared
open scoped FastCol

section
variable [Scale] [p : Params]

namespace Dawn

section
open LayerMatching
omit p

theorem root_jet {E : Estate} (e : E.OK) {π h} (u : E.Plain π h) : E.Jet (E.root h) 1 := by
  have hd : 1 ≤ E.d := le_trans (Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) e.p.le)) e.depth.le
  have cost : E.fee / E.d ^ 2 ≤ 1 :=
    (div_le_one (pow_pos e.d _)).mpr (e.cheap.le.trans (le_self_pow₀ hd (by decide)))
  intro q hq
  simpa using ((u.kept.y q hq).mono cost).add (e.jet q hq)

/-- Pair stability on an estate: unchanged valuation of a difference
under full narrow displacement of both labels. -/
theorem root_pair {E : Estate} (e : E.OK) {π h} (u : E.Plain π h)
    {t} (ht : t ∈ E.U) {x y} (hx : x ∈ E.Ω) (hy : y ∈ E.Ω)
    {v} (hv : ‖E.dx * v‖ < 1) :
    ‖E.root h (t, x + v) - E.root h (t, y + v)‖ = ‖E.root h (t, x) - E.root h (t, y)‖ := by
  have d {x y} (hx : x ∈ E.Ω) (hy : y ∈ E.Ω) :
      ‖E.root h (t, x) - E.root h (t, y)‖ = ‖E.S (t, x) - E.S (t, y)‖ := by
    apply um_eq_rel ((div_lt_one e.d).mpr e.cheap)
    rw [sub_sub_sub_comm]
    exact u.kept.close.pair ht hx hy
  rw [d hx hy, d (e.stable_Ω hx hv) (e.stable_Ω hy hv)]
  simpa using e.pair_norm ht hx hy (s := 0) (by simpa using Real.exp_pos _) hv

end

section
wvariable LayerMatching.Studio.Issued FarApart

abbrev soil := Address.disk ∩ active

theorem advance_soil {x} (hx : x ∈ soil) {d} (hd : d ∈ waxDirs) : x + d ∈ soil :=
  LayerMatching.Studio.Issued.focus.stable hx ⟨hd.1.trans (by tfast), hd.2.trans (by tfast)⟩

wvariable Booth YardLaws

theorem advance_front {x} (hx : x ∈ front) {d} (hd : d ∈ waxDirs) : x + d ∈ front := by
  refine ⟨YardLaws.stable hx.1 ?_, (advance_soil (front_soil hx) hd).2⟩
  rw [add_sub_cancel_left, norm_asymptoticVector3]
  exact max_le (hd.1.trans (by tfast)) (hd.2.trans (by tfast))

end

section
wvariable Depth₂

theorem wind_pos : 0 < Era.wind :=
  pow_pos (zero_lt_one.trans_le (Depth₂.gear.one_le _)) _

theorem reach_mono : Antitone reach₂ :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (Depth₂.gear.one_le _)) (Depth₂.gear.anti h) _)
    (Real.sqrt_nonneg _)

end

wvariable GridOK

theorem overshoot : Real.sqrt (Real.sqrt Act.loom.turns) ≤ Act.loom.turns :=
  let a : Real.sqrt Act.loom.turns ≤ Act.loom.turns :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans turns₂, le_self_pow₀ turns₂ (by decide)⟩
  (Real.sqrt_le_sqrt a).trans a

wvariable Depth₂

theorem advance : Era.wind = R₂ (nodeV + 1) ^ 2 * Act.loom.turns := by
  unfold Era.wind
  rw [Depth₂.gear.step GridOK.v.lt, mul_pow]
  exact congrArg _ (Real.sq_sqrt (zero_le_one.trans turns₂))

theorem reach_wind {i} (h : nodeV < i) : reach₂ i ≤ Era.wind :=
  (reach_mono (Nat.succ_le_of_lt h)).trans <| by
    rw [advance]
    exact mul_le_mul_of_nonneg_left overshoot (sq_nonneg _)

wvariable FarApart

theorem reach_small {i} (h : nodeV ≤ i) : reach₂ i ≤ Era.small := by
  refine (reach_mono h).trans ?_
  have hm : Act.loom.turns ≤ R₂ nodeV := GridOK.timed₂.mesh.trans
    ((show Real.exp (p.S 270) ≤ rate 811 by tfast).trans GridOK.v.lo)
  calc
    _ ≤ R₂ nodeV ^ 2 * Act.loom.turns :=
      mul_le_mul_of_nonneg_left overshoot (sq_nonneg _)
    _ ≤ R₂ nodeV ^ 3 := (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    _ ≤ Era.small := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (Depth₂.gear.one_le _) (by norm_num)

wvariable Address ReferenceMotion.Plate

theorem reach_ge {i} (hi : i ≤ t2.m) : waxZ ≤ reach₂ i :=
  (depth_reach hi).trans (le_mul_of_one_le_right (sq_nonneg _)
    (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr turns₂)))

theorem reach_pos {i} (hi : i ≤ t2.m) : 0 < reach₂ i :=
  lt_of_lt_of_le (by tfast) (reach_ge hi)

theorem entry : waxZ ≤ Era.wind := depth_reach GridOK.v.lt.le

theorem axial {d : 𝓡} (h : ‖d‖ < Era.wind⁻¹) : d • asymptoticUnitVec (2 : Fin 3) ∈ waxDirs := by
  refine ⟨?_, ?_⟩
  · rw [map_smul, hor_asymptoticUnitVec_two, smul_zero, norm_zero]
    tfast
  · simpa [asymptoticUnitVec] using h.le.trans (inv_anti₀ (by tfast) entry)

wvariable LayerMatching.Studio.Issued

/-! ### Illumination -/

section
wvariable Readout₂ Ready₂ ArcOK

open Classical in
def side (x : AsymptoticVector3) : Bool := if x ∈ lanes true then true else false

abbrev address := address₂ (nodeV + 1)

def spot (x : AsymptoticVector3) := address.q (side x) x

def sea (c : Color) : Sky AsymptoticVector3 := ⟨c, asymptoticUnitVec 2, soil⟩

def flagship := focus nodeV (LaunchDepth.Track.pairBand t2 nodeV)

variable {c : Color} (s : Era.Sun c)
include s

theorem sails : RunsOn t2 nodeV (k₂ (nodeV + 1)) (sea c) flagship.S side spot := by
  have choice {x} (hx : x ∈ active) : x ∈ lanes (side x) := by
    unfold side; split
    · assumption
    · exact hx.resolve_right ‹_›

  have side_shift (x) {d} (hd : d ∈ waxDirs) : side (x + d) = side x := by
    have n : ‖(x + d) 2 - x 2‖ < ‖kappa‖⁻¹ := by
      rw [Pi.add_apply, add_sub_cancel_left, GridOK.norm_kappa]
      exact hd.2.trans_lt (by tfast)
    have iff : x + d ∈ lanes true ↔ x ∈ lanes true :=
      ⟨ArcOK.lanes_local _ ((norm_sub_rev ..).trans_lt n), ArcOK.lanes_local _ n⟩
    classical
    unfold side; exact if_congr iff rfl rfl

  have z {x} (hx : x ∈ (sea c).dom) : x ∈ address.zone (side x) := ⟨hx.1, choice hx.2⟩
  have read := Readout₂.reading GridOK.v.lt
  refine { stable := fun _ hx _ hd => advance_soil hx (axial (s.width ▸ hd))
           strip := ?_
           fly := ?_
           pair := ?_ }
  · intro x hx
    have h := read.strip _ (z hx)
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  · intro x y hx hy
    choose L p q using Readout₂.pair_leaf GridOK.v.lt hx.1 hy.1
    refine ⟨L, p, ?_⟩
    intro u hu d hd
    have d' : ‖d‖ < Era.wind⁻¹ := s.width ▸ hd
    have i := side_shift u (axial d')
    refine ⟨i, ?_⟩
    have e : ‖d‖ < ((R₂ (nodeV + 1)) ^ 2)⁻¹ := d'.trans_le
      (inv_anti₀ (pow_pos (zero_lt_one.trans_le (Depth₂.gear.one_le _)) _)
        (pow_le_pow_left₀ (zero_le_one.trans (Depth₂.gear.one_le _))
          (Depth₂.gear.anti (Nat.le_succ _)) _))
    change _ = spot (u + d • asymptoticUnitVec 2)
    unfold spot address
    rw [i, q _ _ hu d e, Asymptotic.Wind.shift_asymptoticUnitVec]
  · intro t x ht hx
    exact (Ready₂.route.pair GridOK.v.lt (subset_thicken (Real.exp_pos _) ht) hx.1).trans
      (congrArg ((t2.pairPlay nodeV).f t) (read.post _ (z hx)).symm)

variable (pays : c.Plays t2 nodeV (k₂ (nodeV + 1)))
include pays

wvariable Booth YardLaws Bonded Clearances Replay Itinerary

theorem awake (σ) : Awake (Era.sun c) (Y σ nodeV) := by
  have stable : (Era.sun c).Stable :=
    fun _ hx _ h => advance_front hx (axial (s.width ▸ h))

  have lit {π} (h : Seal π) : Lit (sea c) (π ∘ Prod.snd) := by
    refine Lit.static fun x _ d hd => ⟨waxCash, ?_⟩
    simpa only [sea, mul_smul] using BDisc.of_cjet_line (x := x) isOpen_univ h.reg
      (fun x _ => h.jet x) (axial (s.width ▸ hd)) (fun _ _ => trivial)

  have arc : c.period ⊆ (LaunchDepth.Track.pairBand t2) nodeV := by
    rw [Color.period, s.start, s.stop]
    exact subset_thicken (Real.exp_pos _)

  have light : flagship.Light (sea c) :=
    ⟨rfl, s.start, arc (right_mem_Icc.mpr c.ordered), (sails s).stable,
      pays.awake rfl (sails s)⟩

  obtain ⟨h, a, m⟩ := Replay.lit (.pair GridOK.v.lt) (Bonded.valid σ)
  have r := (a.light light (lit (Bonded.valid σ).seal)).awake
  refine Awake.congr stable (r.over front_soil) ?_
  intro q hq
  have b := arc hq.1
  refine (Clearances.patch σ le_rfl GridOK.v.lt.le ⟨?_, hq.2⟩).trans (m ⟨b, hq.2⟩)
  rw [Roll.self, ← Itinerary.piece_eq GridOK.v.lt.le, Sloop.piece_pair GridOK.v.lt]
  exact b

end

/-! ### Charged width on replay -/

open LayerMatching

wvariable Booth YardLaws Bonded Replay

/-- Read a sharpened price on any open time patch agreeing with the
corresponding one of a pass. -/
theorem pinned {i U} (σ) (w : Band i U)
    {G T} (op : OpenRep T)
    (eq : EqOn G ((pass σ).row i) (T ×ˢ front))
    {t} (ht : t ∈ U) (ht' : t ∈ T) {Z} (hz : reach₂ i ≤ Z) :
    Sharpened G t Z := by
  have b := Replay.sharp w
  obtain ⟨h, u, row⟩ := Replay.lit w (Bonded.valid σ)
  let root := (focus i U).root h
  have link : EqOn G root ((T ∩ U) ×ˢ front) :=
    fun _ h => (eq ⟨h.1.1, h.2⟩).trans (row ⟨h.1.2, h.2⟩)
  have cut := inv_anti₀ (reach_pos w.le) hz
  constructor
  · intro a ha
    have l := root_jet b.ok u (t, a) ⟨ht, front_soil ha⟩
    rw [b.dirs] at l
    exact (l.congr (link.eventuallyEq_of_mem
      (((op.inter b.ok.open_U).prod Booth.front_open).isOpen.mem_nhds
        ⟨⟨ht', ht⟩, ha⟩))).mono_set (fun _ v => ⟨v.1, v.2.1, v.2.2.trans cut⟩)
  intro x y hx hy v hh vr
  have vt := vr.trans_le cut
  have s : v ∈ waxDirs :=
    ⟨hh.le, vt.le.trans (inv_anti₀ (by tfast) (reach_ge w.le))⟩
  have d : ‖(focus i U).dx * v‖ < 1 := by
    refine (pi_norm_lt_iff zero_lt_one).mpr fun j => ?_
    rw [Pi.mul_apply, norm_mul]
    by_cases j2 : j = 2
    · rw [j2, b.vert]
      exact (lt_div_iff₀' (reach_pos w.le)).mp (by simpa using vt)
    rw [b.horiz j j2]
    have h : ‖v j‖ < waxX⁻¹ := by
      fin_cases j
      · exact (norm_le_pi_norm (hor v) 0).trans_lt hh
      · exact (norm_le_pi_norm (hor v) 1).trans_lt hh
      · contradiction
    exact (lt_div_iff₀' (show 0 < waxX by tfast)).mp (by simpa using h)
  have pair : ‖G (t, x + v) - G (t, y + v)‖ = ‖G (t, x) - G (t, y)‖ := by
    have e {z} (hz : z ∈ front) : G (t, z) = root (t, z) :=
      link ⟨⟨ht', ht⟩, hz⟩
    rw [e hx, e hy, e (advance_front hx s), e (advance_front hy s)]
    exact root_pair b.ok u ht (front_soil hx) (front_soil hy) d
  exact um_sub pair.le le_rfl

wvariable Clearances Itinerary Sloop.Almanac

theorem path (σ) (t) (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV ∩ (LaunchDepth.Track.early t2)) :
    Sharpened (Y σ nodeV) t (Era.cap t) := by
  have ok := Itinerary.route_ok
  -- Enter the reservation on a leg with the right price.
  obtain ⟨i, vi, hi, hp, hz⟩ : ∃ i, nodeV ≤ i ∧ i ≤ t2.m ∧
      t ∈ passage.patch nodeV i ∧ reach₂ i ≤ Era.cap t := by
    unfold Era.cap
    split
    · next hw =>
        obtain ⟨i, a, b, q⟩ := ok.cover GridOK.v.lt (t := t)
          ⟨ht.1.1, ok.enter le_rfl GridOK.v.lt hw⟩
        exact ⟨i, Nat.le_of_succ_le a, b, Roll.OK.next_patch a hw q, reach_wind a⟩
    · obtain ⟨i, a, b, q⟩ := ok.cover GridOK.v.lt.le ht.1
      exact ⟨i, a, b, q, reach_small a⟩
  have hp' := Roll.patch_piece hp
  obtain ⟨U, w, ht'⟩ : ∃ U, Band i U ∧ t ∈ U := by
    rcases hi.eq_or_lt with rfl | g
    · refine ⟨_, .short le_rfl, ?_⟩
      exact (ok.route.short le_rfl).symm.subset ⟨(ok.piece_screen hp').2, ht.2⟩
    · rw [Roll.leg g] at hp'
      exact ⟨_, .pair g, hp'⟩
  have op : OpenRep Sloop.half := openRep_thicken_Iic (Real.exp_pos _) _
  exact pinned σ w ((passage.open_patch _ _).inter op) (Clearances.patch σ vi hi)
    ht' ⟨hp, Sloop.Almanac.before ht.2⟩ hz

end Dawn
end

open Dawn

public theorem sunlight :
    WStep (Depth₂ GridOK FarApart Paint₂ Booth LayerMatching.Studio.Issued YardLaws ArcOK
      Readout₂ Ready₂ Bonded Clearances Replay Sloop.Almanac Itinerary)
      (Solar : LightUp) := by
  filter_upwards
  intros
  have w : Era.wind⁻¹ * ‖k₂ (nodeV + 1)‖ * t2.L.turns ≤ 1 := by
    rw [(Ready₂.print GridOK.v.lt).k_norm, mul_assoc]
    exact ((congrArg _ advance.symm).trans (inv_mul_cancel₀ wind_pos.ne')).le
  obtain ⟨c, r, p⟩ := exists_color GridOK.timed₂.setup GridOK.timed₂.laws
    Paint₂.two GridOK.v.lt (k₂ (nodeV + 1)) w
  let s : Era.Sun c := ⟨p.launch, p.gate, r⟩
  let v : Solar := ⟨c⟩
  exact ⟨v, {
    sun := s
    awake := awake s p
    path := path
  }⟩

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
