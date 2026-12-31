module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolExt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.BridgeCov
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity

/-!
# The stationary normalized Hessian

For ADS xlocal. We work on graph states including one gradient.
Extraction first recovers a connection by the retarded homotopy
kit; a final pointwise projection enforces stabilization of I.
The Hessian is the pulled-back raw Hessian plus Gram squares
for the complement and the gauges (including the full connection
Hessian penalty).

This file identifies the principal symbol, matching exactly the
finite pencil of Action.API.Algebra.Pencil.

A subtlety in the normalization is the mismatch of orders of
phase components. The connection row of readPhase has order −1,
all others order 0. This is essential for the first-order kinetic
term; also for the graph projection (its gradient is applied only
to this row). When taking symbols one can either use Pencil.extract
row by row, or extract at order 0 in bulk by Pencil.main. Going
between these two descriptions involves inserting trimA.

For the c-gauge both residual and its curl are in fact order 0 on
phases: expand residual_eq and use the curvature identity. For the
connection we take a Gram square of all Hessian components; like
a Laplacian penalty this brings the symbol up by two orders in the
measurement. We also penalize lowHa itself, which will allow the
exact kernel argument without any caveat at zero frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Micro

open scoped RM.Charge RM.Matcalc

/-- Shared inputs to this part of the argument. -/
class Tools [Primitive] : Prop where
  PrimitiveSymbol : PrimitiveSymbol
  PrimitiveSpectral : PrimitiveSpectral
  IconAPI : IconAPI
  ExtOpAPI : ExtOpAPI
  CoreAPI : CoreAPI
  PencilAPI : Pencil.API
  MonoAPI : MonoAPI
  MonoExt : MonoExt
  StationAPI : StationAPI
  BaseAPI : BaseAPI
  StabilizerAPI : StabilizerAPI
  ReflectionAPI : ReflectionAPI
  MirrorOK : MirrorOK

theorem mkTools [Primitive] [PrimitiveSymbol] [PrimitiveSpectral] [IconAPI] [ExtOpAPI] [CoreAPI]
    [Pencil.API] [MonoAPI] [MonoExt] [StationAPI] [BaseAPI] [StabilizerAPI]
    [ReflectionAPI] [MirrorOK] :
    Tools := by constructor <;> infer_instance

attribute [scoped instance] Tools.PrimitiveSymbol Tools.PrimitiveSpectral Tools.IconAPI
    Tools.ExtOpAPI Tools.CoreAPI Tools.PencilAPI Tools.MonoAPI Tools.MonoExt Tools.StationAPI
    Tools.BaseAPI Tools.StabilizerAPI Tools.ReflectionAPI Tools.MirrorOK

variable [Primitive]

/-! ## Definition -/

section
variable [Period]

/-- Retarded extraction of a connection, before pointwise projection. -/
def takeConn : COp Ix.State Ix.a :=
  lrValOp ⊚ phaseA ⊚ statePhase + lrGradOp ⊚ stateGrad

def readPhase : COp Ix.State Ix.Phase :=
  phaseProj ⊚ (phaseTail ⊚ statePhase + phaseA† ⊚ takeConn)

def readConn : COp Ix.State Ix.a := phaseA ⊚ readPhase

def graphOp : COp Ix.Phase Ix.State :=
  statePhase† + stateGrad† ⊚ connGradOp ⊚ phaseA

/-- Defect from the admissible graph. -/
def excess : COp Ix.State Ix.State :=
  1 - graphOp ⊚ readPhase

def lowHa : COp Ix.State Ix.Alg := ha₁Op ⊚ readConn

def highHa : COp Ix.State (Ix.one Ix.a) :=
  connGradOp ⊚ connDiff₀Op ⊚ lowHa

def residualOp : COp Ix.Phase Ix.c :=
  phaseC - hc₂Op ⊚ (highDiffOp ⊚ phaseC + phaseF)

def lowR : COp Ix.State Ix.c := residualOp ⊚ readPhase

def highR : COp Ix.State Ix.F := highDiffOp ⊚ lowR

def gram {I J : Type} (T : COp I J) : COp I I := T† ⊚ T

def penalty : COp Ix.State Ix.State :=
  gram excess + gram lowHa + gram highHa + gram lowR + gram highR

def vacuumK : COp Ix.State Ix.State :=
  readPhase† ⊚ phaseK ⊚ readPhase + penalty

end

attribute [irreducible] takeConn readPhase readConn graphOp excess
    lowHa highHa residualOp lowR highR penalty vacuumK

@[instance_reducible] def raw : RawKit where
  projectPhase := readPhase
  opEmpty := vacuumK
  triCoeff p a i j := sideSign p * triCell p.2 (bothSolder pump p) a i j
  quartCoeff p := quartCell p.2

attribute [scoped instance] raw

lemma raw_phase [Period] : projectPhase = readPhase := rfl
lemma raw_conn [Period] [CoreAPI] : projectConn = readConn := by
  rw [CoreAPI.projectConn_eq, raw_phase, readConn]
lemma raw_k [Period] : opEmpty = vacuumK := rfl

/-! ## Assembling symbols -/

-- Scoped charge fallbacks for atoms with known symbols.

attribute [scoped charge_rule low] Mono.has HasMono.station Station.rigid

variable [Tools]

open MonoExt

lemma mono_A : Mono 0 phaseA (fun _ _ _ => Pencil.rowA) := Mono.mmul _
lemma mono_B : Mono 0 phaseB (fun _ _ _ => Pencil.rowB) := Mono.mmul _
lemma mono_C : Mono 0 phaseC (fun _ _ _ => Pencil.rowC) := Mono.mmul _
lemma mono_F : Mono 0 phaseF (fun _ _ _ => Pencil.rowF) := Mono.mmul _
lemma mono_S : Mono 0 statePhase (fun _ _ _ => Pencil.rowVals) := Mono.mmul _
lemma mono_P : Mono 0 stateGrad (fun _ _ _ => Pencil.rowGrad) := Mono.mmul _
lemma mono_drive : Mono 0 driveB (fun _ _ _ => Pencil.drive) := Mono.mmul _

lemma mono_tail : Mono 0 phaseTail (fun _ _ _ => trimA) := by
  rw [CoreAPI.tail_eq]
  exact Mono.mmul _

lemma proj_smooth : Cm S3 ∞ Pencil.proj :=
  (I₀_snd_cm 0).postcomp Pencil.API.proj_smooth

lemma mass_smooth : Cm S3 ∞ (fun q => Pencil.mass q 1) :=
  ((I₀_snd_cm 0).prodMk cm_const).postcomp Pencil.API.mass_smooth

lemma mono_proj : Mono 0 phaseProj (fun q _ _ => Pencil.proj q) :=
  Mono.matrix (fun j i => (proj_smooth.apply j).apply i)

lemma mono_mass : Mono 0 phaseMass (fun q _ _ => Pencil.mass q 1) :=
  Mono.matrix (fun j i => (mass_smooth.apply j).apply i)

attribute [scoped charge_rule] mono_A mono_B mono_C mono_F mono_S mono_P mono_drive
  mono_tail mono_proj mono_mass

lemma order_kinetic : HasMono 1 phaseKinetic := by
  unfold phaseKinetic
  charge <;> norm_num

attribute [scoped charge_rule] order_kinetic

lemma order_phaseK : HasMono 1 phaseK := by
  unfold phaseK
  charge [mono_mass.has] <;> norm_num

attribute [scoped charge_rule] order_phaseK

private lemma hom_contract {I J : Type}
    {f : (Fin 4 → ℂ) → Matrix I J ℂ} (hf : IsLinearMap ℂ f)
    (q ζ) {r : ℝ} (hr : 0 < r) :
    -Complex.I • f (primitiveSym q (r • ζ)) =
      r ^ (-1 : ℝ) • -Complex.I • f (primitiveSym q ζ) := by
  rw [PrimitiveSymbol.hom q ζ hr, Real.rpow_neg_one,
    ← Complex.coe_smul, hf.map_smul, smul_comm, Complex.coe_smul]

lemma mono_ha₁ : Mono (-1) ha₁Op (fun q _ ζ => -Complex.I • icon₁ (primitiveSym q ζ)) :=
  Mono.of_principal spec_ha₁.station.coherent spec_ha₁.principal
    fun p ζ _ _ hr => hom_contract (Icon.mat _).icon₁_lin p.2 ζ hr

lemma mono_ha₂ : Mono (-1) ha₂Op (fun q _ ζ => -Complex.I • icon₂ (primitiveSym q ζ)) :=
  Mono.of_principal spec_ha₂.station.coherent spec_ha₂.principal
    fun p ζ _ _ hr => hom_contract (Icon.mat _).icon₂_lin p.2 ζ hr

lemma mono_lrGrad : Mono (-1) lrGradOp (fun q _ ζ => -Complex.I • icon₁ (primitiveSym q ζ)) :=
  Mono.of_principal spec_lrGrad.station.coherent spec_lrGrad.principal
    fun p ζ _ _ hr => hom_contract (Icon.mat _).icon₁_lin p.2 ζ hr

lemma mono_hc₁ : Mono (-1) hc₁Op (fun q _ ζ => -Complex.I • icon₁ (primitiveSym q ζ)) :=
  Mono.of_principal spec_hc₁.station.coherent spec_hc₁.principal
    fun p ζ _ _ hr => hom_contract (Icon.mat _).icon₁_lin p.2 ζ hr

lemma mono_hc₂ : Mono (-1) hc₂Op (fun q _ ζ => -Complex.I • icon₂ (primitiveSym q ζ)) :=
  Mono.of_principal spec_hc₂.station.coherent spec_hc₂.principal
    fun p ζ _ _ hr => hom_contract (Icon.mat _).icon₂_lin p.2 ζ hr

lemma mono_lrVal : Mono (-1) lrValOp 0 := by
  apply Mono.raise
  convert spec_lrVal.station using 1; norm_num

lemma station_rc₁ : Station (-2) rc₁Op := spec_rc₁.station

attribute [scoped charge_rule] mono_ha₁ mono_ha₂ mono_lrGrad mono_hc₁ mono_hc₂
  mono_lrVal station_rc₁

lemma smooth_project₀ (a) : Cm S3 ∞ (fun q => project₀ (0, q) a) :=
  ((I₀_snd_cm 0).prodMk cm_const).postcomp StabilizerAPI.projectAlg_smooth

lemma smooth_project₁ (a) : Cm S3 ∞ (fun q => project₁ (0, q) a) :=
  cm_pi.mpr fun i => smooth_project₀ (a i)

lemma order_project₀ : HasMono 0 project₀Op :=
  HasMono.matrix (f := fun q => Pack.matrix Pack.alg Pack.alg (project₀ (0, q))) fun j i => by
    simp only [Pack.matrix_apply_enc]
    exact ((smooth_project₀ _).postcomp (Pack.contDiff_enc _)).apply j

lemma order_project₁ : HasMono 0 project₁Op :=
  HasMono.matrix
    (f := fun q => Pack.matrix (Pack.one Pack.alg) (Pack.one Pack.alg) (project₁ (0, q)))
    fun j i => by
      simp only [Pack.matrix_apply_enc]
      exact ((smooth_project₁ _).postcomp (Pack.contDiff_enc _)).apply j

attribute [scoped charge_rule] order_project₀ order_project₁

/-! ## Extraction symbol -/

open CoreAPI Pencil.API

-- Apply to first infer a symbol by charge; prove the pointwise formula afterward.

lemma by_symbol {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} {a b : ASym I J}
    (hb : Mono m T b) (eqn : ∀ q ζ, b q 1 ζ = a q 1 ζ) : Mono m T a :=
  hb.congr rfl (fun q ζ _ => eqn q ζ)

lemma mono_take : Mono (-1) takeConn
    (fun q _ ζ => (-Complex.I • icon₁ (primitiveSym q ζ)) * Pencil.rowGrad) := by
  unfold takeConn
  apply by_symbol
  · charge <;> norm_num
  · simp

attribute [scoped charge_rule] mono_take

lemma mono_readPhase : Mono 0 readPhase pencilMain := by
  have h : Mono 0 takeConn 0 := Mono.raise (by rw [zero_sub]; exact mono_take.station)
  unfold readPhase
  apply by_symbol
  · charge [h] <;> norm_num
  · intro q ζ
    simp only [pencilMain, Pi.add_apply, Pi.zero_apply, Matrix.mul_zero, add_zero,
      ← Matrix.mul_assoc]
    rfl

attribute [scoped charge_rule] mono_readPhase

lemma mono_readConn : Mono (-1) readConn pencilConn := by
  have he : ∀ [Period], readConn = phaseA ⊚ phaseProj ⊚ phaseA† ⊚ takeConn := by
    intro _
    unfold readConn readPhase phaseTail
    matrigid [A_proj, AA]
  simp_rw [he]
  apply by_symbol
  · charge <;> norm_num
  · intro q ζ
    have hz : Pencil.rowA * Pencil.main q = 0 := by
      rw [← trim_main q]
      matcalc +finite [rowA_left.symm, rowA_right]
    unfold pencilConn
    rw [← rowA_extract]
    unfold Pencil.main at hz
    unfold Pencil.extract Pencil.Ambient.extract Pencil.proj
    matcalc +finite [hz]

attribute [scoped charge_rule] mono_readConn

lemma order_graph : HasMono 1 graphOp := by
  unfold graphOp
  charge [mono_S.has] <;> norm_num

attribute [scoped charge_rule] order_graph

lemma read_graph [Period] : readPhase ⊚ graphOp = phaseProj := by
  rw [readPhase, graphOp, takeConn, phaseTail]
  matrigid [PP, PG, GP, GG, lr_exact_op]

lemma proj_read [Period] : phaseProj ⊚ readPhase = readPhase := by
  rw [readPhase]
  matrigid [proj_sq]

lemma graph_read_symbol : Mono 0 (graphOp ⊚ readPhase)
    (fun q _ ζ => Pencil.inject ζ * Pencil.extract q (primitiveSym q ζ)) := by
  have he : ∀ [Period], graphOp ⊚ readPhase =
      statePhase† ⊚ readPhase + stateGrad† ⊚ connGradOp ⊚ readConn := by
    intro _
    rw [graphOp, readConn]
    matrigid
  simp_rw [he]
  apply by_symbol
  · charge <;> norm_num
  · intro q ζ
    simp only [pencilMain, pencilConn, Pencil.inject, Pi.add_apply]
    simp only [Matrix.add_mul, Matrix.mul_assoc, trim_extract, rowA_extract]
    rfl

lemma mono_excess : Mono 0 excess (fun q _ ζ => Pencil.excess q ζ (primitiveSym q ζ)) := by
  unfold excess
  exact Mono.one.sub graph_read_symbol

attribute [scoped charge_rule] mono_excess

/-! ## Symbol of the pulled-back Hessian -/

private lemma trim_left {I : Type} [Fintype I] {M : Matrix I Ix.Phase ℂ}
    {T : COp Ix.Phase I} (ht : Mono 0 T (fun _ _ _ => M)) (he : T ⊚ phaseA† = 0)
    (q h) :
    M * Pencil.extract q h = M * Pencil.main q := by
  have hz : M * Pencil.rowAᴴ = 0 :=
    (ht.mul mono_A.dag).unique Mono.zero he q (ζ := 1) one_ne_zero
  rw [extract_eq, Matrix.mul_add, ← Matrix.mul_assoc, hz, Matrix.zero_mul, add_zero]

private lemma mono_mass_pull : Mono 0 (readPhase† ⊚ phaseMass ⊚ readPhase)
    (fun q _ ζ =>
      (Pencil.extract q (primitiveSym q ζ))ᴴ * Pencil.mass q 1 *
        Pencil.extract q (primitiveSym q ζ)) := by
  apply by_symbol
  · charge <;> norm_num
  · intro q ζ
    simp only [pencilMain]
    conv_lhs => rw [← trim_extract q (primitiveSym q ζ)]
    rw [conjTranspose_mul, trimA_adj, ← Matrix.mul_assoc (Pencil.mass q 1), mass_trim,
      Matrix.mul_assoc, ← Matrix.mul_assoc trimA, trim_mass, Matrix.mul_assoc]

private lemma mono_kinetic_pull : Mono 0 (readPhase† ⊚ phaseKinetic ⊚ readPhase)
    (fun q _ ζ =>
      (Pencil.extract q (primitiveSym q ζ))ᴴ * Pencil.kineticBlock ζ *
        Pencil.extract q (primitiveSym q ζ)) := by
  have he : ∀ [Period], phaseKinetic ⊚ readPhase =
      phaseB† ⊚ driveB ⊚ connDiffOp ⊚ readConn := by
    intro _
    rw [phaseKinetic, readConn]
    matrigid
  simp_rw [he]
  apply by_symbol
  · charge <;> norm_num
  · intro q ζ
    simp only [pencilMain, pencilConn, Pencil.kineticBlock, Matrix.mul_assoc, rowA_extract]
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, ← trim_left mono_B BA q (primitiveSym q ζ),
      conjTranspose_mul, Matrix.mul_assoc]
    rfl

private lemma mono_phaseK_pull : Mono 0 (readPhase† ⊚ phaseK ⊚ readPhase)
    (fun q _ ζ =>
      (Pencil.extract q (primitiveSym q ζ))ᴴ * Pencil.raw q 1 ζ *
        Pencil.extract q (primitiveSym q ζ)) := by
  refine (mono_mass_pull.add (mono_kinetic_pull.add mono_kinetic_pull.dag)).congr ?_ ?_
  · intro _
    rw [phaseK]
    matrigid
  · intro q ζ _
    have h : Pencil.raw q 1 ζ =
        Pencil.mass q 1 + (Pencil.kineticBlock ζ + (Pencil.kineticBlock ζ)ᴴ) := rfl
    simp only [Pi.add_apply, h, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-! ## Gauge r and its curl -/

lemma residual_eq [Period] :
    residualOp = highDiff₀Op ⊚ hc₁Op ⊚ phaseC - rc₁Op ⊚ phaseC - hc₂Op ⊚ phaseF := by
  rw [residualOp]
  matrigid [hc_exact₁_op]

lemma mono_residual : Mono 0 residualOp
    (fun q _ ζ => Pencil.gaugeR ζ (primitiveSym q ζ)) := by
  have h₁ : Mono 0 (rc₁Op ⊚ phaseC) 0 :=
    Mono.raise ((station_rc₁.mul mono_C.station).mono (by norm_num))
  have h₂ : Mono 0 (hc₂Op ⊚ phaseF) 0 := Mono.raise (by charge <;> norm_num)
  simp_rw [residual_eq]
  apply by_symbol
  · charge [h₁, h₂] <;> norm_num
  · intro q ζ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Pencil.gaugeR]
    rw [show Icon.cx = Pencil.column from rfl]
    matcalc +finite

attribute [scoped charge_rule] mono_residual

private lemma mono_curl : Mono 0 (highDiffOp ⊚ residualOp)
    (fun q _ ζ => Pencil.gaugeD ζ (primitiveSym q ζ)) := by
  have he : ∀ [Period], highDiffOp ⊚ residualOp =
      (highDiffOp ⊚ highDiff₀Op) ⊚ hc₁Op ⊚ phaseC -
      highDiffOp ⊚ rc₁Op ⊚ phaseC - highDiffOp ⊚ hc₂Op ⊚ phaseF := by
    intro _
    rw [residual_eq]
    matrigid
  have h₀ : Station 0 (highDiffOp ⊚ highDiff₀Op) := by
    simp_rw [highDiff_sq₀]
    exact (Mono.matrix (f := fun _ => Pack.matrix _ _ highCurv₀) (fun _ _ => cm_const)).station
  have h₁ : Mono 0 ((highDiffOp ⊚ highDiff₀Op) ⊚ hc₁Op ⊚ phaseC) 0 :=
    Mono.raise ((h₀.mul (mono_hc₁.station.mul mono_C.station)).mono (by norm_num))
  have h₂ : Mono 0 (highDiffOp ⊚ rc₁Op ⊚ phaseC) 0 :=
    Mono.raise ((mono_highDiff.station.mul (station_rc₁.mul mono_C.station)).mono (by norm_num))
  simp_rw [he]
  apply by_symbol
  · charge [h₁, h₂] <;> norm_num
  · intro q ζ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, zero_sub, Pencil.gaugeD]
    congr 1
    rw [show Icon.cx = Pencil.column from rfl]
    matcalc +finite

lemma order_curl : HasMono 0 (highDiffOp ⊚ residualOp) := mono_curl.has

lemma mono_lowR : Mono 0 lowR (fun q _ ζ =>
    Pencil.gaugeR ζ (primitiveSym q ζ) * Pencil.extract q (primitiveSym q ζ)) := by
  unfold lowR
  apply by_symbol
  · charge <;> norm_num
  · intro q ζ
    simp only [pencilMain, Pencil.gaugeR, Matrix.mul_assoc, trim_left mono_C CA]

lemma mono_highR : Mono 0 highR (fun q _ ζ =>
    Pencil.gaugeD ζ (primitiveSym q ζ) * Pencil.extract q (primitiveSym q ζ)) := by
  have he : ∀ [Period], highR = (highDiffOp ⊚ residualOp) ⊚ readPhase := by
    intro _
    rw [highR, lowR]
    matrigid
  simp_rw [he]
  apply by_symbol
  · charge [mono_curl] <;> norm_num
  · intro q ζ
    simp only [pencilMain, Pencil.gaugeD, Matrix.neg_mul, Matrix.mul_assoc, trim_left mono_F FA]

attribute [scoped charge_rule] mono_lowR mono_highR

/-! ## Connection gauge -/

def lowSymbol (q : S3) (ζ : V 4) : Matrix Ix.Alg Ix.State ℂ :=
  (-Complex.I • icon₁ (primitiveSym q ζ)) * Pencil.conn q (primitiveSym q ζ)

def dSymbol (I : Type) (ζ : V 4) : Matrix (Ix.one I) I ℂ :=
  Complex.I • wedge₀ (Pencil.column ζ)

def highSymbol (q : S3) (ζ : V 4) :=
  dSymbol Ix.a ζ * (dSymbol Ix.Alg ζ * lowSymbol q ζ)

lemma mono_lowHa : Mono (-2) lowHa (fun q _ ζ => lowSymbol q ζ) := by
  unfold lowHa
  apply by_symbol
  · charge <;> norm_num
  · exact fun _ _ => rfl

attribute [scoped charge_rule] mono_lowHa

lemma mono_highHa : Mono 0 highHa (fun q _ ζ => highSymbol q ζ) := by
  unfold highHa
  apply by_symbol
  · charge <;> norm_num
  · exact fun _ _ => rfl

attribute [scoped charge_rule] mono_highHa

private lemma dGram (I : Type) [Fintype I] [DecidableEq I] (ζ : V 4) :
    (dSymbol I ζ)ᴴ * dSymbol I ζ = (ζ ⬝ᵥ ζ) • 1 := by
  have adj : (wedge₀ (I := I) (Pencil.column ζ))ᴴ = icon₁ (Pencil.column ζ) := by
    have h : star (Pencil.column ζ) = Pencil.column ζ := by ext; simp [Pencil.column]
    simpa only [h] using! congrArg transpose ((Icon.mat I).wedge₀_conj (Pencil.column ζ))
  have dot : (Pencil.column ζ) ⬝ᵥ Pencil.column ζ = ((ζ ⬝ᵥ ζ : ℝ) : ℂ) := by
    simp [Pencil.column, dotProduct]
  have pair := (Icon.mat I).cartan₀ (Pencil.column ζ) (Pencil.column ζ)
  rw [dot] at pair
  unfold dSymbol
  matcalc +finite [adj, pair]

private lemma highGram (q : S3) (ζ : V 4) :
    Pencil.gram (highSymbol q ζ) =
      Pencil.gram (Pencil.gaugeA ζ (primitiveSym q ζ) * Pencil.extract q (primitiveSym q ζ)) := by
  have h : Pencil.gaugeA ζ (primitiveSym q ζ) * Pencil.extract q (primitiveSym q ζ) =
      (ζ ⬝ᵥ ζ) • lowSymbol q ζ := by
    rw [Pencil.gaugeA, Matrix.mul_assoc, rowA_extract, Matrix.smul_mul]
    rfl
  rw [h]
  unfold highSymbol Pencil.gram
  matcalc +finite [dGram Ix.a ζ, dGram Ix.Alg ζ]

/-! ## Putting it together -/

lemma mono_gram {I J : Type} [Fintype I] [Fintype J] {T : PerOp I J} {a}
    (h : Mono 0 T a) : Mono 0 (gram T) (fun q e ζ => Pencil.gram (a q e ζ)) := by
  simpa only [zero_add] using! h.dag.mul h

lemma mono_k : Mono 0 vacuumK pencilK := by
  have lo : Mono 0 lowHa 0 := Mono.raise (mono_lowHa.station.mono (by norm_num))
  unfold vacuumK penalty
  apply by_symbol
  · charge -relax [mono_phaseK_pull, mono_gram, lo]
  · intro q ζ
    have hz : Pencil.gram (0 : Matrix Ix.Alg Ix.State ℂ) = 0 := Matrix.mul_zero _
    simp only [Pi.add_apply, Pi.zero_apply, hz, add_zero, highGram, ← add_assoc]
    rfl

attribute [scoped charge_rule] mono_k

lemma k_dag [Period] : vacuumK† = vacuumK := by
  unfold vacuumK penalty gram
  matrigid [K_dag]

theorem mkRawMono : RawMono where
  k := mono_k
  phase := mono_readPhase
  conn := mono_readConn.congr raw_conn.symm fun _ _ _ => rfl

/-! ## Reality and symmetry -/

variable [Period]

open ReflectionAPI Reflection

-- The plain real structure on all form types in the penalties.

scoped instance : Swap Ix.c := .trivial
scoped instance : Swap Ix.F := .trivial
scoped instance : Swap Ix.Alg := .trivial
scoped instance : Swap (Ix.one Ix.a) := .trivial

omit [Primitive] [Tools] [Period] in
lemma cbarMat_plain {I J : Type} (T : COp I J) :
    letI : Swap I := .trivial
    letI : Swap J := .trivial
    cbarMat T = barMat T :=
  letI : Swap I := .trivial
  letI : Swap J := .trivial
  MatOp.ext fun q p => cbarMat_get T q p

abbrev signed {I : Type} (X : Reflection → COp I I) (r : Reflection) :=
  connSign r • X r

abbrev flipAlg := turnOp Pack.alg turnAlg

lemma trPhase : TurnsRigid reflectPhase := MirrorOK.phase.turnsRigid

lemma trState : TurnsRigid reflectState := MirrorOK.state.turnsRigid

lemma trWave : TurnsRigid reflectWave := MirrorOK.wave.turnsRigid

lemma trA : TurnsRigid flipA :=
  (MirrorOK.turn (turnOne_unit turnAlg_unit) (fun _ => rfl)).turnsRigid

lemma trC : TurnsRigid flipC :=
  (MirrorOK.turn (turnOne_unit turnLor_unit) (fun _ => rfl)).turnsRigid

lemma trF : TurnsRigid flipF :=
  (MirrorOK.turn (turnTwo_unit turnLor_unit) (fun _ => rfl)).turnsRigid

lemma trGrad : TurnsRigid flipGrad :=
  (MirrorOK.turn (turnOne_unit (turnOne_unit turnAlg_unit)) (fun _ => rfl)).turnsRigid

lemma trAlg : TurnsRigid flipAlg :=
  (MirrorOK.turn turnAlg_unit (fun _ => rfl)).turnsRigid

attribute [scoped charge_rule] trPhase trState trWave

lemma cov_A : Cov reflectPhase (signed flipA) phaseA :=
  ⟨trPhase, trA.smul _, by charge -relax, (cbarMat_plain _).trans A_bar, A_reflect⟩

lemma cov_C : Cov reflectPhase flipC phaseC :=
  ⟨trPhase, trC, by charge -relax, (cbarMat_plain _).trans C_bar, C_reflect⟩

lemma cov_F : Cov reflectPhase flipF phaseF :=
  ⟨trPhase, trF, by charge -relax, (cbarMat_plain _).trans F_bar, F_reflect⟩

lemma cov_S : Cov reflectState reflectPhase statePhase :=
  ⟨trState, trPhase, by charge -relax, (cbarMat_plain _).trans P_bar, P_reflect⟩

lemma cov_P : Cov reflectState (signed flipGrad) stateGrad :=
  ⟨trState, trGrad.smul _, by charge -relax, (cbarMat_plain _).trans G_bar, G_reflect⟩

lemma cov_proj : Cov reflectPhase reflectPhase phaseProj :=
  ⟨trPhase, trPhase, by charge -relax, (cbarMat_plain _).trans proj_bar, proj_reflect⟩

lemma cov_phaseK : Cov reflectPhase reflectPhase phaseK :=
  ⟨trPhase, trPhase, by charge -relax, (cbarMat_plain _).trans K_bar, K_reflect⟩

lemma cov_highDiff : Cov flipC flipF highDiffOp :=
  ⟨trC, trF, by charge -relax, (cbarMat_plain _).trans first_highDiff.bar, first_highDiff.reflect⟩

lemma cov_hc₂ : Cov flipF flipC hc₂Op :=
  ⟨trF, trC, by charge -relax, (cbarMat_plain _).trans spec_hc₂.bar, spec_hc₂.reflect⟩

lemma cov_connGrad : Cov (signed flipA) (signed flipGrad) connGradOp :=
  Cov.smul_both
    ⟨trA, trGrad, by charge -relax, (cbarMat_plain _).trans first_connGrad.bar,
      first_connGrad.reflect⟩ _

lemma cov_lrGrad : Cov (signed flipGrad) (signed flipA) lrGradOp :=
  Cov.smul_both
    ⟨trGrad, trA, by charge -relax, (cbarMat_plain _).trans spec_lrGrad.bar,
      spec_lrGrad.reflect⟩ _

lemma cov_lrVal : Cov (signed flipA) (signed flipA) lrValOp :=
  Cov.smul_both
    ⟨trA, trA, by charge -relax, (cbarMat_plain _).trans spec_lrVal.bar,
      spec_lrVal.reflect⟩ _

lemma cov_ha₁ : Cov (signed flipA) (signed flipAlg) ha₁Op :=
  Cov.smul_both
    ⟨trA, trAlg, by charge -relax, (cbarMat_plain _).trans spec_ha₁.bar,
      spec_ha₁.reflect⟩ _

lemma cov_connDiff₀ : Cov (signed flipAlg) (signed flipA) connDiff₀Op :=
  Cov.smul_both
    ⟨trAlg, trA, by charge -relax, (cbarMat_plain _).trans first_connDiff₀.bar,
      first_connDiff₀.reflect⟩ _

attribute [scoped charge_rule] cov_A cov_C cov_F cov_S cov_P cov_proj cov_phaseK
    cov_highDiff cov_hc₂ cov_connGrad cov_lrGrad cov_lrVal cov_ha₁ cov_connDiff₀

@[scoped charge_rule] lemma cov_take : Cov reflectState (signed flipA) takeConn := by
  unfold takeConn; charge

@[scoped charge_rule] lemma cov_phase : Cov reflectState reflectPhase readPhase := by
  unfold readPhase phaseTail; charge

@[scoped charge_rule] lemma cov_conn : Cov reflectState (signed flipA) readConn := by
  unfold readConn; charge

@[scoped charge_rule] lemma cov_graph : Cov reflectPhase reflectState graphOp := by
  unfold graphOp; charge

@[scoped charge_rule] lemma cov_excess : Cov reflectState reflectState excess := by
  unfold excess; charge

@[scoped charge_rule] lemma cov_lowHa : Cov reflectState (signed flipAlg) lowHa := by
  unfold lowHa; charge

@[scoped charge_rule] lemma cov_highHa : Cov reflectState (signed flipGrad) highHa := by
  unfold highHa; charge

@[scoped charge_rule] lemma cov_residual : Cov reflectPhase flipC residualOp := by
  unfold residualOp; charge

@[scoped charge_rule] lemma cov_lowR : Cov reflectState flipC lowR := by
  unfold lowR; charge

@[scoped charge_rule] lemma cov_highR : Cov reflectState flipF highR := by
  unfold highR; charge

@[scoped charge_rule] lemma cov_k : Cov reflectState reflectState vacuumK := by
  unfold vacuumK penalty gram; charge

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Bridge.mkTools
  SmoothBranching.ADS.Action.Bridge.raw
  SmoothBranching.ADS.Action.Bridge.mkRawMono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge
