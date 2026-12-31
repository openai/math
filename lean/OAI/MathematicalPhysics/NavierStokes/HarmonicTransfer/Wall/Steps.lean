module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.FastReturn.FastReturnSpin
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Inertia.CompactLayerConservation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Inertia.Series


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.Inertia

open Analysis.AsymptoticField Packet SpinPadding
open scoped FastPack

section
variable [Scale] [Challenge] {e : Reach}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a]

lemma vanish (e : Reach) {f : Duo (Packet a)} (hm : ∀ i : World, Macro i.width (f i))
    (mid : DO f Mid (hrad (-0.09))) (far : DO f Far (prad (-0.02))) :
    Shadow e f 0 := by
  refine Shadow.zero_iff.mpr (DWOver.dbnd ?_ hm)
  cases e
  · exact mid
  · exact far
  · exact DWOver.le far (by unfold Reach.ε; tfast)

lemma dust {f : Duo (Packet a)} {k} (h : Halo e f k) (hk : k ≤ prad (-0.09)) : Shadow e f 0 :=
  Shadow.zero_iff.mpr (h.mono (hk.trans (by cases e <;> unfold Reach.ε <;> tfast)))

lemma Shadow.disturbed {x : Cloud e a} {f g}
    (hf : Shadow e f x) (h : Fits (fun i => g i - f i) (prad (-0.09))) : Shadow e g x :=
  let tiny := dust (from_fits h e) le_rfl
  ((tiny.add hf).rewrite (zero_add _)).congr fun _ => (sub_add_cancel ..).symm

end

variable [Vacuum] [AxisymmetricTransport] [KPop] [DPop] [ElasticDrive.Base]

/-- One trial, over one exterior zone. -/
structure View (e : Reach) (s : Duo Scene) (x : Duo Skt) where
  bounds : Scene.Bounds s
  running : Running s
  pattern : Pattern s x
  norm_MW : ‖MW‖ = 1
  input (w : World) : ElasticDrive.Input.OK w.width (s w).engine.input
  elastic : Shadow e (FastReturn.elastic s) 0
  core : Layer (CY e)
  spin : Layer (CY e)
  L : Scan e (fun w => (s w).engine) .core core
  R : Scan e (fun w => (s w).engine) .spin spin

namespace View

variable {s : Duo Scene} {x} (v : View e s x)

/-- The column in the exterior quotient. -/
def c : Column (CS e) (CY e) where
  V := tower e
  core := v.core
  spin := v.spin
  X := traceOf e x
  bore := traceOf e (fun w => (s w).bore)
  roof := traceOf e (fun w => (s w).dop)
  u := number U

lemma X : Shadow e x v.c.X :=
  ((from_fits v.pattern.size e).mono (by tfast)).shadow

/-- The actual wall pattern and its linear input have the same shadow
(the nonlinear addend contains a mean reduced field). -/
lemma Xw : Shadow e (fun w => (s w).Xw) v.c.X := by
  have mw : ‖MW⁻¹‖ ≤ 1 := by rw [norm_inv, v.norm_MW, inv_one]
  have sx := v.X
  exact ((sx.add ((sx.red.mean.mul sx.pane).smul mw)).rewrite (by
    rw [mean_ang, zero_mul, mul_zero, add_zero])).congr v.pattern.wall

lemma bore : Shadow e (fun w => (s w).bore) v.c.bore :=
  ((from_fits v.bounds.bore e).mono (by tfast)).shadow

lemma roof : Shadow e (fun w => (s w).dop) v.c.roof :=
  ((from_fits v.bounds.dop e).mono (by tfast)).shadow

lemma steady : Dt v.c.u = 0 := by
  have h : Shadow e (fun _ => (U • 1 : Skt)) v.c.u := .number speed
  apply h.dt.transfer ((Shadow.one.dt.smul speed).rewrite (by rw [dt_one, mul_zero]))
  intro _
  rw [LinearMapClass.map_smul_of_tower]

lemma mass : Shadow e (fun w => (s w).engine.N) v.c.mass :=
  v.L.mass.intY.add v.R.mass.intY

lemma current : Shadow e (fun w => (s w).engine.flux) v.c.current :=
  v.L.flux.intY.add v.R.flux.intY

lemma iY : Shadow e (fun w => (s w).engine.iY) (half + v.c.y) :=
  .add .half ((v.Xw.red.disturbed v.running.iY).sub v.mass)

lemma flux : Shadow e (fun w => (s w).iF) v.c.flux :=
  ((v.Xw.stream.disturbed v.running.iF).add
    (((v.current.sub (v.mass.smul speed)).mean.gz).rewrite (Algebraic.mean_idem _))).sub
    v.mass.stream.pane

/-! ## Vertical bookkeeping -/

lemma area₁ : v.c.core.z = v.c.V.up v.c.y + v.c.V.pre v.c.core.b := by
  have h := (v.Xw.red.liftY.disturbed (v.running.dY .core)).sub
    (v.R.mass.intY.liftY.add v.L.mass.uppY)
  refine (v.L.z.rep h).trans ?_
  simp only [Column.y, Column.mass, c, map_add, map_sub]
  abel

lemma area₂ : v.c.spin.z =
    v.c.V.up (v.c.y + v.c.V.all v.c.core.b) + v.c.V.pre v.c.spin.b := by
  have h := (v.Xw.red.liftY.disturbed (v.running.dY .spin)).sub v.R.mass.uppY
  refine (v.R.z.rep h).trans ?_
  simp only [Column.y, Column.mass, c, map_add, map_sub]
  abel

include v in
lemma dp (b : Bank) : Shadow e (fun w => (s w).engine.feed.dp b) 0 :=
  vanish e (fun w => ((v.input w).feed.good.dp b).macro) (v.running.mid b) (v.running.far b)

lemma press₁ : v.c.core.p = v.c.V.up v.c.bore + v.c.V.pre v.c.core.g :=
  v.L.p.rep ((((v.dp .core).add v.bore.liftY).rewrite (zero_add _)).add v.L.g.priY)

lemma press₂ : v.c.spin.p =
    v.c.V.up (v.c.bore + v.c.V.all v.c.core.g) + v.c.V.pre v.c.spin.g := by
  rw [map_add, add_assoc]
  apply v.R.p.rep
  exact (((v.dp .spin).add v.bore.liftY).rewrite (zero_add _)).add
    (((v.L.g.intY.liftY.add v.R.g.priY).add v.elastic).rewrite (add_zero _))

/-- Evaluate the pressure at the layer top, taking priY to intY. -/
lemma top : Shadow e (fun w => dipY 1 ((s w).dp .spin)) v.c.top := by
  have low := drops (e := e) (a := ySlab) (vert_dipY 1)
  have bottom := v.bore.add v.L.g.intY
  refine ((v.R.p.rewrite v.press₂).map low).rewrite
    (((bottom.liftY.add v.R.g.priY).map low).transfer (bottom.add v.R.g.intY) ?_)
  intro w
  rw [map_add, dipY_liftY, show (1 : 𝓡) = Block.core.len from rfl, dipY_len_priY]

/-! ## Inner and outer vacuum response -/

lemma bore_law [ExteriorPotential.API] [ExteriorPotential.FarAPI] :
    Cavity.Reply .inner (half + v.c.y) v.c.flux v.c.bore := by
  have hd : Mean (Dt (half + v.c.y)) = 0 := by rw [map_add, dt_half, zero_add, v.c.static]
  obtain ⟨p, sp, reply⟩ := cavity .inner v.iY v.flux hd v.bounds.boreY v.bounds.iF.clear
  have dip : Shadow e (fun w => (s w).engine.dip) p :=
    (sp.add (dust (from_fits v.bounds.ipCorr e) (by tfast))).rewrite (add_zero _)
  -- The Engine's bore mismatch is purely on the kp label class,
  -- which disappears on the exterior.
  have mismatch := v.bore.sub dip
  have eq := mismatch.transfer mismatch.kp (fun w => by
    have h : kp (s w).engine.Pk = (s w).engine.Pk := (v.input w).kp
    simp only [Scene.bore, ElasticDrive.State.bore, map_sub, map_add, ← red_kp, h, kp_kp]
    abel)
  rw [sub_eq_zero.mp eq]
  exact reply

lemma roof_law [ExteriorPotential.API] [ExteriorPotential.FarAPI] [BedEst] :
    Mean v.c.roof = 0 ∧ Freq v.c.roof = Ang (Dt (Dt v.c.X)) := by
  -- Static bed geometry, mean-only bed flux.
  have cy := AxisymmetricTransport.roofY
  rw [ExteriorPotential.half_real] at cy
  obtain ⟨yd, syd⟩ := ((from_clear cy e).mono (by tfast)).exists_shadow
  obtain ⟨f, sf⟩ := ((from_clear AxisymmetricTransport.roofF e).mono (by tfast)).exists_shadow
  have sy : Shadow e (fun _ => AxisymmetricTransport.oY) (yd + half) :=
    (syd.add .half).congr fun _ => (sub_add_cancel ..).symm
  have steady : Dt (yd + half) = 0 := sy.dt.rep <|
    dust (from_constant (BedEst.base_oY.dt.macro _) BedEst.norm_dt_oY e) (by tfast)
  have mean : Mean f = f := sf.mean.transfer sf fun _ => BedEst.base_oF.sole.mean_eq
  have hd : Mean (Dt (yd + half + Ang v.c.X)) = 0 := by
    rw [map_add, steady, zero_add, dt_ang, mean_ang]
  obtain ⟨p, sp, reply⟩ := cavity .outer (sy.add v.Xw.red)
    (sf.add v.Xw.stream) hd v.bounds.roofY v.bounds.roofF
  have bed := dust (from_constant (BedEst.base_op.macro _) BedEst.norm_op e) (by tfast)
  have corr := dust (from_fits v.bounds.opCorr e) (by tfast)
  rw [v.roof.rep ((sp.sub bed).add corr), add_zero, sub_zero]
  refine ⟨reply.outer rfl, reply.angle.trans ?_⟩
  dsimp only [Cavity.polar]
  rw [Ang, map_add, mean, add_sub_add_left_eq_sub, ← Ang, dt_ang]

/-! ## Applying the abstract calculation -/

variable [ExteriorPotential.API] [ExteriorPotential.FarAPI] [BedEst]

lemma aligned : v.c.Aligned where
  steady := v.steady
  area₁ := v.area₁
  area₂ := v.area₂
  press₁ := v.press₁
  press₂ := v.press₂
  inner_mean := v.bore_law.inner rfl
  inner_ang := v.bore_law.angle
  outer_mean := v.roof_law.1
  outer_ang := v.roof_law.2

include v in
lemma inertia :
    DO (fun w => normalize area (inner (s w)) - dt (dt (x w))) e.zone e.ε := by
  have ha : Shadow e (fun _ => area) v.c.area :=
    .add .half (v.L.n₀.intY.add v.R.n₀.intY)
  have hg : Shadow e (fun w => inner (s w)) v.c.gap := v.top.sub v.roof
  apply Shadow.weight
  refine (((ha.mul hg.mean).sub (hg.am.smul (c := 1 / 2) (by tfast))).sub
    v.X.dt.dt).rewrite ?_
  exact sub_eq_zero.mpr v.aligned.inertia

lemma vacant (v : View .vacant s x) :
    DO (fun w => (s w).dop) Far (prad (-0.009)) ∧
    DO (fun w => (s w).dp .spin) Far (prad (-0.009)) := by
  have hz : Dt (Dt v.c.X) = 0 := by
    have shadow := v.X.dt.dt
    apply shadow.rep
    apply Shadow.zero_iff.mpr
    exact DWOver.dbnd (DWOver.le v.pattern.far (by unfold Reach.ε; tfast)) shadow.halo.macro
  obtain ⟨_, hr, _, hs⟩ := v.aligned.zero hz
  exact ⟨(v.roof.rewrite hr).weight, (v.R.p.rewrite hs).weight⟩

end View

/-! ## Constructing the view -/

wvariable SceneLaw WallLaw BankPopBounds SceneEngineLaw
  PadPopBounds ElasticDrive.SolvedLaw ElasticDrive.Pad.FullFormula
    ModelTail ElasticDrive.Pad.PairedLaw
  ElasticDrive.ReferenceLaw ElasticDrive.CastFullLaw ElasticDrive.FullBounds ElasticDrive.BaseLaw
omit [Params]

lemma view (e : Reach) {s x} (hs : SceneRule.test s) (hx : Pattern s x) :
    Nonempty (View e s x) := by
  have full := SceneEngineLaw.full hs
  have ok := ElasticDrive.SolvedLaw.solved full
  have input := ElasticDrive.nearbyInput.subset ok.near_input
  have rows := ElasticDrive.nearbyRows.subset ok.near_rows
  obtain ⟨core, L⟩ := scan e full rows .core
  obtain ⟨spin, R⟩ := scan e full rows .spin
  obtain ⟨mid, far⟩ := FastReturn.tail hs
  exact ⟨{
    bounds := SceneLaw.bounds hs
    running := WallLaw.running hs
    pattern := hx
    norm_MW := BankPopBounds.norm_MW
    input := input.1
    elastic := vanish e (ElasticDrive.FullBounds.bounds full).elastic.fits.clear.macro
      (mid.le (by tfast)) (far.le (by tfast))
    core := core
    spin := spin
    L := L
    R := R
  }⟩

lemma inertiaLaw [ExteriorPotential.API] [ExteriorPotential.FarAPI] [BedEst] : InertiaLaw where
  estimate hs := by
    obtain ⟨x, hx⟩ := (WallLaw.running hs).pattern
    obtain ⟨v⟩ := view .vacant hs hx
    refine ⟨?_, ?_, v.vacant.1, v.vacant.2⟩
    · intro y hy
      obtain ⟨m⟩ := view .mid hs hy
      exact DWOver.le m.inertia (by unfold Reach.ε; tfast)
    · intro y hy
      obtain ⟨f⟩ := view .far hs hy
      exact DWOver.le f.inertia (by unfold Reach.ε; tfast)

end

public lemma build :
    WStep (SceneLaw WallLaw BankPopBounds SceneEngineLaw
      PadPopBounds ElasticDrive.SolvedLaw ElasticDrive.Pad.FullFormula
        ModelTail ElasticDrive.Pad.PairedLaw
      ElasticDrive.ReferenceLaw ElasticDrive.CastFullLaw ElasticDrive.FullBounds ElasticDrive.BaseLaw
      ExteriorPotential.API ExteriorPotential.FarAPI BedEst) (: InertiaLaw) := by
  filter_upwards
  intros
  exact inertiaLaw

end HarmonicTransfer.Wall.Inertia

/-!
## Normalization area

Proof of the wall area estimates, integrating the reference density.
-/

namespace HarmonicTransfer.Wall

open Analysis.AsymptoticField Packet
open ElasticDrive (BaseLaw)
open ElasticDrive.Base
open scoped FastPack

section

variable [Scale] [ElasticDrive.Base] [Challenge] [KPop] [DPop] [BaseLaw]

def amount (b : Bank) := intY .core (intQ (m b))

lemma base (b : Bank) : Base (amount b) :=
  (vert_intY .core).base (vert_intQ.base (BaseLaw.m_base b).toBase)

lemma pale (b : Bank) : Pale .narrow (amount b) (Real.exp (-0.1)) :=
  (base b).pale <| calc
    _ ≤ _ := (vert_intY .core).norm _
    _ ≤ ‖m b‖ := vert_intQ.norm _
    _ ≤ _ := (BaseLaw.m_norm b).trans (by tfast)

variable [BankPopBounds]

lemma center (b : Bank) {x} (hx : x ∈ slab.dom) (hz : x ∈ Farᶜ) (l : Label) :
    amount b l x = (nMass b • (1 : Skt)) l x := by
  classical
  rw [Pack.smul_apply, Pack.one_apply]
  split
  next h =>
    subst l
    rw [TrigonometricField.smul_apply, TrigonometricField.one_apply,
      Algebra.smul_def, mul_one, amount, intY_apply _ _ _ hx]
    change intervalIntegral 0 1 _ = _
    refine (intervalIntegral_congr ?_).trans ((intervalIntegral_const 0 1 (nMass b : 𝓒)).trans ?_)
    · intro y hy
      have hxy : (x, y) ∈ ySlab.dom := ⟨hx, yBand.uIcc_dom hy⟩
      dsimp only
      rw [intQ_apply _ _ hxy]
      have hn := (BankPopBounds.is_n0 b).reg.ni.mono (Set.subset_univ (Set.uIcc (1 / 2) 4))
      refine (intervalIntegral_congr ?_).trans (intervalIntegral_clm hn (algebraMapCLM 𝓡 𝓒))
      intro q hq
      change ¬ Real.exp (0.1 * Ex.P) < ‖Frame.z x‖ at hz
      exact BaseLaw.m_apply_center b ⟨hxy, qBand.uIcc_dom hq⟩
        ((not_lt.mp hz).trans_lt (by tfast))
    · rw [sub_zero, one_smul]
  next h => rw [(base b).only l (Ne.symm h), smul_zero]

lemma assembleArea : AreaLaw where
  pale := ((Pale.one.smul (1 / 2)).add ((pale .core).add (pale .spin))).mono (by tfast)
  close := by
    rw [area, add_sub_cancel_left]
    exact ((pale .core).add (pale .spin)).norm.trans (max_le le_rfl le_rfl)
  center x hx hz l := by
    rw [Cost.eval_const, mul_zero, Pack.sub_apply,
      TrigonometricField.sub_apply, norm_le_zero_iff, sub_eq_zero]
    change ((1 / 2 : 𝓡) • 1 + (amount .core + amount .spin)) l x = _
    rw [MW, add_smul, add_smul]
    simp only [Pack.add_apply, TrigonometricField.add_apply, center _ hx hz]

end

public theorem areaStep : WStep (BaseLaw BankPopBounds) (: AreaLaw) := by
  filter_upwards
  intros
  exact assembleArea

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
