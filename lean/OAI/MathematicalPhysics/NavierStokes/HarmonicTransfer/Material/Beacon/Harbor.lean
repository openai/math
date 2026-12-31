module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Reach
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.VacuumEstimatesForMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.LaunchCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Action
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Restore.PhysicalLayerRestore

/-!
# Quiet collars

Apply the through-layer continuation estimate to the archived layer
at a late time, using the terminal reel's sharp tangential bounds
and the late exterior and incident estimates on the bank.
Report quietness in slot units throughout the edge strip.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.Stress Harmonic.SolidHarmonic
open PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Material.Beacon

open AsymptoticField Set Filter Topology ChamberSolution Slot JoinedLayer
open FiberEquations.Trip (cyl)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
wvariable Page

/-- Total velocity, in slot units. -/
public abbrev current := Page.layer.current Page.v

end

variable [Scale]
variable {s : 𝓡} {x : AsymptoticVector3}

/-- Look up a terminal label in the archive (stress zero). -/
def here (s : 𝓡) (x : AsymptoticVector3) : Spot := ((term s, 0), x)

section Geometry

def inlet : Inlet where
  edge := Launch.edge
  top := wide.hi
  dom := {x | x 2 ∈ wide.dom}
  connected := ordConnected_Icc
  greatest := isGreatest_Icc (sub_le_self _ (mul_nonneg (by norm_num) (by tfast)))
  thin hh := (AsymptoticField.norm_mono (sub_nonneg.mpr hh.2)
    ((sub_le_comm.mpr hh.1).trans (mul_le_of_le_one_left
      (by tfast) (by norm_num)))).trans (by tfast)
  open_dom := wide.isOpen_dom.preimage (continuous_apply 2)
  sub hx := wide.Icc_dom (Launch.edge_inside hx)

lemma level_coord (h x) : level h x = Gap.coord (Gap.label x) h := by
  ext i; fin_cases i <;> rfl

abbrev width := Metric.closedBall (0 : AsymptoticVector3) (scalePowerNorm (-1e5))

lemma coord (i : Fin 3) (x) :
    PositiveOrderJetBound width (fun y => y i) x {v | ‖v‖ ≤ scalePowerNorm (-1e5)} :=
  (PositiveOrderJetBound.id_closedBall x (by tfast)).clm (.proj i) fun v hv =>
    (norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.mp hv)

lemma probeJet (p : StripGridPoint) (s h : 𝓡) (x) :
    PositiveOrderJetBound width
      (fun y => ChamberSolution.probe p (here s (level h y))) x crispCap := by
  have c (u : 𝓡) : PositiveOrderJetBound width (fun _ => u) x {0} := PositiveOrderJetBound.const _ rfl
  refine (((((c (term s)).prod (coord 0 x)).prod (coord 1 x)).prod (c p.y)).prod
    (c (p.localQ h))).mono ?_
  rintro ⟨⟨⟨⟨t, z⟩, a⟩, y⟩, q⟩ ⟨⟨⟨⟨rfl, hz⟩, ha⟩, rfl⟩, rfl⟩
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [Prod.norm_def, norm_zero, max_le_iff]
  have lo : 0 ≤ scalePowerNorm (-10000) := by tfast
  have hi : scalePowerNorm (-1e5) ≤ scalePowerNorm (-10000) := by tfast
  exact ⟨⟨⟨⟨lo, le_trans hz hi⟩, le_trans ha hi⟩, lo⟩, lo⟩

lemma decompose {F : AsymptoticVector3 → AsymptoticVector3}
    (j : JetBound width (fun y => cyl (y 1) (F y)) x (scalePowerNorm 1e5)) :
    JetBound width F x (scalePowerNorm 1e5) := by
  have h : scalePowerNorm (-1e5) ≤ 1 := by tfast
  have ha := (coord 1 x).mono (Q' := {v | ‖v‖ ≤ 1}) (fun _ hv => le_trans hv h)
  simpa only [FiberEquations.Trip.cart_cyl] using FiberEquations.Trip.cjet_cart j ha

lemma site [Params] (hs : s ∈ second) (hx : x ∈ inlet.dom) {p : StripGridPoint} (hp : p.Covers (x 2)) :
    ChamberSolution.probe p (here s x) ∈ sites ChamberSolution.late :=
  ⟨term_late.mpr hs, p.y_mem, hp.mem hx⟩

lemma pure_of {F : AsymptoticVector3 → AsymptoticVector3}
    (h : cdiv univ F x = 0 ∧ ccurl univ F x = 0) :
    VacuumStrain (jacobianWithin univ F x) :=
  ⟨(axial_eq_zero _).mp h.2, (trace_jacobianWithin ..).trans h.1⟩

lemma pure_air {A : PhysicalLayer.Trial} (ha : PhysicalLayer.Scene A) (hx : ((s, 0), x) ∈ A.film) :
    VacuumStrain (jacobianWithin univ (fun y => A.H ((s, 0), y)) (A.Y ((s, 0), x))) :=
  pure_of (ha.incident _ hx)

end Geometry

/-! ## The reach corresponding to the archive -/

wvariable ReportLaw PromptSet

/-- Launch's film, read at the final prompt. -/
public abbrev film := Launch.film Final.prompt
private abbrev R := Report.right Final.prompt
private abbrev L := Annals.layer Final.prompt
private abbrev reel := Finale.reel Final.prompt

lemma news : News Final.prompt := ReportLaw.news PromptSet.ok
lemma head : Headlines Final.prompt second film Slot.spanWidth := news.rightHead

lemma display : reel.Displays rail ChamberSolution.late terminalCoeff R :=
  news.secondEra.toDisplays

lemma film_base (hs : s ∈ second) : (s, 0) ∈ film.base :=
  Launch.film_base news hs

lemma film_edge (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    ((s, 0), x) ∈ film.film :=
  Launch.in_film news hs (Launch.edge_inside hx)

lemma fullR (hs : s ∈ second) (hx : x ∈ inlet.dom) : here s x ∈ R.full := by
  have b : (term s, 0) ∈ R.base := film_base hs
  refine ⟨b, ?_⟩
  change x 2 ∈ R.levels
  rw [display.levels]; exact hx

def air (s : 𝓡) (x : AsymptoticVector3) := film.H ((s, 0), x)

lemma air_regular (hs : s ∈ second) : Regular (air s) :=
  head.incidentReg.comp (f := fun y => ((s, 0), y)) ((RegularOn.const _).prod .id)
    fun _ _ => ⟨film_base hs, trivial⟩

lemma fit : Gap.Fit R.toSlab (EmissionCurve.collar (base ChamberSolution.late)) reel.height := by
  obtain ⟨_, h⟩ := news.secondEra.inlay
  exact h.toFit

lemma pin (hs : s ∈ second) (hx : x ∈ inlet.dom) {p : StripGridPoint} (hp : p.Covers (x 2)) :
    reel.AtPin rail R p (here s x) :=
  (display.pin (fullR hs hx) hp).self_of_nhds

lemma b_regular [NearlyInternal.ColKernelTheory] (hs : s ∈ second) : Regular (L.b (s, 0)) :=
  head.history.toEvolving.reg_b.holdLeft (film_base hs)

wvariable Page

/-- Reach in terminal units. -/
def harbor (s : 𝓡) : Reach where
  toInlet := inlet
  Q := EmissionCurve.chart
  H := reel.height ∘ here s
  B y := vStar⁻¹ • current s (rStar • y)

lemma pos (hs : s ∈ second) (hx : x ∈ inlet.dom) :
    (harbor s).P x = R.Y (here s x) :=
  (congrArg EmissionCurve.chart (level_coord ((harbor s).H x) x)).trans
    (fit.eqn (fullR hs hx)).symm

lemma pos_slot (hs : s ∈ second) (hx : x ∈ inlet.dom) :
    rStar • (harbor s).P x = film.Y ((s, 0), x) :=
  congrArg (rStar • ·) (pos hs hx)

lemma pos_det (hs : s ∈ second) (hx : x ∈ inlet.dom) :
    (jacobianWithin univ (harbor s).P x).det = R.J (here s x) := by
  have eq : (harbor s).P =ᶠ[𝓝 x] R.Y ∘ here s :=
    (eventually_mem_set.mpr (inlet.open_dom.mem_nhds hx)).mono fun y hy => pos hs hy
  rw [jacobianWithin_congr eq]
  rfl

lemma regH (hs : s ∈ second) : RegularOn (harbor s).H inlet.dom :=
  fit.reg.comp (f := here s) ((RegularOn.const _).prod .id) fun _ hx => fullR hs hx

lemma strain (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    (harbor s).G x = hStar • jacobianWithin univ (current s) (film.Y ((s, 0), x)) := by
  rw [← pos_slot hs (inlet.sub hx)]
  change jacobianWithin univ (fun y => vStar⁻¹ • current s (rStar • y)) _ = _
  rw [jacobianWithin_smul_left, jacobianWithin_comp_smul, ← mul_smul, vStar, inv_div,
    div_mul_cancel₀ _ rStar_pos.ne']

/-! ## Velocity and vacuum -/

section
wvariable FromArchive FarApart

lemma current_eq (hs : s ∈ second) :
    current s = air s + L.b (s, 0) := by
  rw [current, FromArchive.shows.flow (second_hours hs)]
  funext y
  rw [Vortex.current, Raw.vel, one_smul, Pi.add_apply]
  have e : air s y = input Final.prompt s y := head.H ((s, 0), y) ⟨film_base hs, trivial⟩
  rw [e]; rfl

lemma current_V (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    current s (film.Y ((s, 0), x)) = film.V ((s, 0), x) := by
  rw [current_eq hs]
  exact head.vel _ (film_edge hs hx)

lemma vel (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    (harbor s).V x = R.V (here s x) := by
  have m : film.V ((s, 0), x) = vStar • R.V (here s x) :=
    PhysicalLayer.Restore.vel (T := R) _
  change vStar⁻¹ • current s (rStar • (harbor s).P x) = _
  rw [pos_slot hs (inlet.sub hx), current_V hs hx, m, inv_smul_smul₀ vStar_pos.ne']

variable [NearlyInternal.ColKernelTheory]

public lemma current_regular (hs : s ∈ second) : Regular (current s) := by
  rw [current_eq hs]
  exact RegularOn.add (air_regular hs) (b_regular hs)

lemma regB (hs : s ∈ second) : Regular (harbor s).B :=
  (RegularOn.const _).smul ((current_regular hs).after (f := fun y => rStar • y)
    ((RegularOn.const _).smul .id))

wvariable Launch.Collar

/-- Missing-column constraints, by vacuum. -/
lemma current_pure (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    VacuumStrain (jacobianWithin univ (current s) (film.Y ((s, 0), x))) := by
  let y := film.Y ((s, 0), x)
  have a : VacuumStrain (jacobianWithin univ (air s) y) :=
    pure_air head.toPhysical.toScene (film_edge hs hx)
  have e := head.history.toEvolving
  have b : VacuumStrain (jacobianWithin univ (L.b (s, 0)) y) := pure_of
    ⟨congrFun (e.cdiv_b (film_base hs)) y, (congrFun (e.ccurl_b (film_base hs)) y).trans
      (Launch.Collar.vacuum PromptSet.ok s hs x hx)⟩
  change VacuumStrain (jacobianWithin univ (current s) y)
  rw [current_eq hs, jacobianWithin_add ((air_regular hs).regAt univ_mem).diff
    ((b_regular hs).regAt univ_mem).diff]
  exact ⟨by rw [Matrix.transpose_add, a.symm, b.symm],
    (Matrix.trace_add ..).trans ((congrArg₂ (· + ·) a.trace b.trace).trans (add_zero _))⟩

lemma pure (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    VacuumStrain ((harbor s).G x) := by
  rw [strain hs hx]
  have p := current_pure hs hx
  exact ⟨by rw [Matrix.transpose_smul, p.symm], by rw [Matrix.trace_smul, p.trace, smul_zero]⟩

end

/-! ## Pins and horizontal jet bounds -/

wvariable FinaleLaw

omit [Page] in
lemma incident_eq (hs : s ∈ second) :
    (fun y => R.H (here s y)) = Incident.vel Final.prompt.trial.veil (term s) := by
  funext y
  have hm : here s y ∈ R.world := ⟨film_base hs, trivial⟩
  exact (display.incident hm).trans
    (FinaleLaw.incident PromptSet.ok _ zero_mem_disk _ (term_late.mpr hs) _)

wvariable FarApart

omit [Annals] [Report] [ReportLaw] in
lemma within (hs : s ∈ second) (hx : x ∈ inlet.dom) :
    ‖(harbor s).H x‖ ≤ Real.exp (-0.195) := by
  let p := readPin (x 2)
  exact ((FinaleLaw.phase PromptSet.ok).narrow 0 (disk_loose zero_mem_disk) p.block p.strip _
    (site hs hx (readPin_covers _))).le.trans (by tfast)

/-- Narrow height bound, for patch location. -/
public theorem roof_point (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    ∃ h, ‖h‖ ≤ Real.exp (-0.195) ∧
      rStar⁻¹ • film.Y ((s, 0), x) = EmissionCurve.chart (level h x) := by
  rw [← pos_slot hs (inlet.sub hx), inv_smul_smul₀ rStar_pos.ne']
  exact ⟨_, within hs (inlet.sub hx), rfl⟩

omit [Annals] [Report] [ReportLaw] in
lemma roof_low (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    ‖roof (harbor s).H x 2‖ < 1 :=
  (within hs (inlet.sub hx)).trans_lt (by tfast)

wvariable FromArchive

/-- Pull crisp jet bounds through pin chart at height h. -/
lemma pinJet (hs : s ∈ second) {h} (hh : h ∈ Launch.edge) (x) :
    JetBound width (fun y =>
      (cyl (y 1) ((harbor s).V (level h y)), (harbor s).H (level h y),
       -R.J (here s (level h y)))) x (scalePowerNorm 1e5) := by
  let p := readPin h
  have hp (y) : p.Covers (level h y 2) := readPin_covers h
  have he (y) : level h y 2 ∈ Launch.edge := hh
  have j := (FinaleLaw.phase PromptSet.ok).crisp 0 (disk_loose zero_mem_disk) p.block p.strip _
    (site hs (inlet.sub (he x)) (hp x))
  refine (((j.comp (f := fun y => ChamberSolution.probe p (here s (level h y)))
    (probeJet p s h x)).mono
    (by tfast)).congr (Eventually.of_forall fun y => ?_))
  have pin := pin hs (inlet.sub (he y)) (hp y)
  dsimp only
  rw [vel hs (he y), pin.J, neg_neg]
  exact Prod.ext pin.V (Prod.ext pin.height rfl)

section
wvariable Launch.Collar EmissionCurve.Props

lemma coarse [NearlyInternal.ColKernelTheory] (hs : s ∈ second) :
    (harbor s).Coarse where
  regH := regH hs
  regQ := EmissionCurve.Track.reg
  regB := regB hs
  det {x} hx := by
    rw [pos_det hs (inlet.sub hx)]
    have hj : ‖-R.J (here s (level (x 2) x))‖ ≤ scalePowerNorm 1e5 := (pinJet hs hx x).snd.snd.norm
    rwa [norm_neg, level_self] at hj
  detQ hx := EmissionCurve.Track.det _ (roof_low hs hx)
  jetQ hx := (EmissionCurve.Track.jet _ (roof_low hs hx)).mono (by tfast)
  jetH hh x := (pinJet hs hh x).snd.fst
  jetV hh x := decompose (pinJet hs hh x).fst
  pure hx := pure hs hx

end

/-! ## Input at the bank -/

/-- Top velocity data via vacuum extension. -/
def E (s : 𝓡) := R.Vvac ∘ here s

omit [Seam.Floe] [FinaleLaw] in
lemma top_agrees (hs : s ∈ second) (hx : x 2 = inlet.top) :
    (harbor s).V x = E s ((harbor s).P x) := by
  have hx' : x 2 ∈ inlet.edge := hx.symm ▸ inlet.greatest.1
  rw [vel hs hx', pos hs (inlet.sub hx')]
  exact news.dynamic.ready.agrees (here s x)
    ⟨film_base hs, Or.inr (hx.trans display.top.symm)⟩

def duration (s : 𝓡) : ℝ := max 1 ‖term s‖

wvariable Guard.Late.Speeds
variable [VJet.ColPotential]

/-- Late vacuum and bank-incident estimates give extension even of top quietness. -/
lemma bank (hs : s ∈ second) : (harbor s).Top (duration s) (E s) where
  low := le_max_left ..
  high := by
    have hn : ‖s - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (hours_norm (second_hours hs)) (by rw [norm_neg, norm_one]))
    refine max_le (by tfast) ?_
    rw [term, norm_div]
    exact (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans (by tfast)
  agrees _ hx := top_agrees hs hx
  jet x hx := by
    change x 2 = inlet.top at hx
    let y := (harbor s).P x
    let k := Real.exp (-0.22) / duration s
    let W := Metric.closedBall (0 : AsymptoticVector3) (Real.exp (-0.21))
    have ht := term_late.mpr hs
    have j : JetBound W (fun z => R.H (here s z)) y k := by
      rw [incident_eq hs]
      exact Incident.bank_velocity PromptSet.ok.trial ht.2 y
    have b : JetBound W (fun z => R.bVac (here s z)) y k := by
      rw [show y = R.Y (here s x) from pos hs (inlet.sub (hx.symm ▸ inlet.greatest.1))]
      have b := Guard.Late.Speeds.bank PromptSet.ok _ ht x (hx.trans display.top.symm)
      refine (b.mono_set (fun _ h => mem_closedBall_zero_iff.mp h)).mono ?_
      exact div_le_div_of_nonneg_left (by tfast) (one_pos.trans_le (le_max_left ..))
        (max_le_max (by tfast) le_rfl)
    exact (b.add j).mono (max_le le_rfl le_rfl)

wvariable Launch.Collar EmissionCurve.Props
variable [NearlyInternal.ColKernelTheory]

public abbrev calmCost := Real.exp (-0.01)

/-- Quiet velocity and strain throughout the edge strip. -/
public lemma quiet_edge (hs : s ∈ second) (hx : x 2 ∈ Launch.edge) :
    ‖s - 1‖ * ‖rStar⁻¹ • current s (film.Y ((s, 0), x))‖ ≤ calmCost ∧
    ‖s - 1‖ * ‖jacobianWithin univ (current s) (film.Y ((s, 0), x))‖ ≤ calmCost := by
  obtain ⟨v, g⟩ := (coarse hs).quiet (bank hs) hx
  let y := film.Y ((s, 0), x)
  have vel : (harbor s).V x = hStar • rStar⁻¹ • current s y := by
    change vStar⁻¹ • current s (rStar • (harbor s).P x) = _
    rw [pos_slot hs (inlet.sub hx), vStar, inv_div, div_eq_mul_inv, mul_smul]
  rw [vel, norm_smul] at v
  rw [strain hs hx, norm_smul] at g
  have pos : 0 < duration s := one_pos.trans_le (le_max_left ..)
  have key {k} (hk : 0 ≤ k) (h : ‖hStar‖ * k ≤ calmCost / duration s) :
      ‖s - 1‖ * k ≤ calmCost := by
    rw [show s - 1 = term s * hStar from (div_mul_cancel₀ _ hStar_pos.ne').symm,
      norm_mul, mul_assoc]
    exact (mul_le_mul (le_max_right ..) h (mul_nonneg (norm_nonneg _) hk) pos.le).trans_eq
      (mul_div_cancel₀ _ pos.ne')
  exact ⟨key (norm_nonneg _) v, key (norm_nonneg _) g⟩

end HarmonicTransfer.Material.Beacon

end

end OAI.MathematicalPhysics.NavierStokes
