module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISwingMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.AlgebraVariation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil.AlgebraPencilBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIEnacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The raw Hessian, gauge and curvature

See ADS `xlocal` §§1–2, §6.

* Provides CoreAPI: the elementary identities (rows, symmetries,
  projection and flux). Pointwise and differential identities on
  smooth real fields lift to the cylinder operators via `Enacts`.
* `kernel_maxwell`: the high two-form on the admissible kernel is
  closed and satisfies the algebraic Weyl condition.
* `kernel_high_zero`: at zero high two-form we recover pure gauge.
* `K_canon`: evaluation of K on the canonical plane. For general
  inputs the triangular Gaussian reduction uses that the quadratic
  term, on the plane, only fires against the B test slot; see `el`.
* `columnC`: arbitrary potential as gauge; `column_flux`: its
  time-frequency deformation.

In particular the curvature reading and arbitrary-potential gauge
receive no spectral truncations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RM.Charge RM.Matcalc PolyFamily VRing
open CEFE Matrix Reflection RM Micro
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

section
open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

attribute [local instance] makeReflectionAPI makeCovarianceAPI makeSymmetryAPI
open Pencil

attribute [scoped charge_rule] Enacts.comp Enacts.zero Enacts.one Enacts.add Enacts.neg
  Enacts.sub Enacts.smul
attribute [scoped charge_rule low] Enacts.rigid

section
variable {E F I J : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Fintype I] [Fintype J]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
variable [Period] [BaseAPI]

lemma en_matrix {M : Matrix J I ℂ} {L : E → F} (h : IsLinearMap ℝ L)
    (he : ∀ x, M *ᵥ enc d x = enc e (L x)) :
    Enacts d e (fun f p => L (f p)) (MatOp.mmul fun _ => M) := by
  have hm : M = matrix d e L := matrix_ext_enc d fun _ =>
    (he _).trans (matrix_mulVec_enc d e h _).symm
  rw [hm, ← matrixOp_const]
  exact .const _ _ h

end

lemma dot_mk (x : Phase) (a b c f) :
    phase x ⬝ᵥ phase (a, b, c, f) =
      packA x.a ⬝ᵥ packA a + (packB x.b ⬝ᵥ packB b +
      (packC x.c ⬝ᵥ packC c + packF x.F ⬝ᵥ packF f)) :=
  dot_phase x (a, b, c, f)

lemma dot_zero {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (x : E) : d x ⬝ᵥ d 0 = 0 := by rw [map_zero, dotProduct_zero]

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_A : Enacts phase packA (fun f p => (f p).a) phaseA :=
  en_matrix _ _ (by poly_fam) rowA_enc

@[scoped charge_rule]
lemma en_Ad : Enacts packA phase (fun f p => onlyA (f p)) phaseA† := by
  rw [phaseA, MatOp.dag_mmul]
  exact en_matrix _ _ (by unfold onlyA; poly_fam) rowA_adj

@[scoped charge_rule]
lemma en_B : Enacts phase packB (fun f p => (f p).b) phaseB :=
  en_matrix _ _ (by poly_fam) rowB_enc

def onlyB (x : Two TAlg) : Phase := (0, x, 0, 0)

@[scoped charge_rule]
lemma en_Bd : Enacts packB phase (fun f p => onlyB (f p)) phaseB† := by
  rw [phaseB, MatOp.dag_mmul]
  refine en_matrix _ _ (L := onlyB) (by unfold onlyB; poly_fam) fun x => ?_
  refine adj_apply _ _ _ _ _ rowB_enc fun y => ?_
  rw [onlyB, dot_mk, dot_zero, dot_zero, dot_zero, zero_add, zero_add, add_zero]

@[scoped charge_rule]
lemma en_C : Enacts phase packC (fun f p => (f p).c) phaseC :=
  en_matrix _ _ (by poly_fam) rowC_enc

def onlyC (x : Frm LorAlg) : Phase := (0, 0, x, 0)

@[scoped charge_rule]
lemma en_Cd : Enacts packC phase (fun f p => onlyC (f p)) phaseC† := by
  rw [phaseC, MatOp.dag_mmul]
  refine en_matrix _ _ (L := onlyC) (by unfold onlyC; poly_fam) fun x => ?_
  refine adj_apply _ _ _ _ _ rowC_enc fun y => ?_
  rw [onlyC, dot_mk, dot_zero, dot_zero, dot_zero, zero_add, zero_add, add_zero]

@[scoped charge_rule]
lemma en_F : Enacts phase packF (fun f p => (f p).F) phaseF :=
  en_matrix _ _ (by poly_fam) rowF_enc

def onlyF (x : Two LorAlg) : Phase := (0, 0, 0, x)

@[scoped charge_rule]
lemma en_Fd : Enacts packF phase (fun f p => onlyF (f p)) phaseF† := by
  rw [phaseF, MatOp.dag_mmul]
  refine en_matrix _ _ (L := onlyF) (by unfold onlyF; poly_fam) fun x => ?_
  refine adj_apply _ _ _ _ _ rowF_enc fun y => ?_
  rw [onlyF, dot_mk, dot_zero, dot_zero, dot_zero, zero_add, zero_add, zero_add]

@[scoped charge_rule]
lemma en_P : Enacts state phase (fun f p => (f p).vals) statePhase :=
  en_matrix _ _ (by poly_fam) rowVals_enc

def onlyP (x : Phase) : State := (x, 0)

@[scoped charge_rule]
lemma en_Pd : Enacts phase state (fun f p => onlyP (f p)) statePhase† := by
  rw [statePhase, MatOp.dag_mmul]
  exact en_matrix _ _ (L := onlyP) (by unfold onlyP; poly_fam) rowVals_adj

@[scoped charge_rule]
lemma en_G : Enacts state packGrad (fun f p => (f p).grad) stateGrad :=
  en_matrix _ _ (by poly_fam) rowGrad_enc

def onlyG (x : Frm (Frm TAlg)) : State := (0, x)

@[scoped charge_rule]
lemma en_Gd : Enacts packGrad state (fun f p => onlyG (f p)) stateGrad† := by
  rw [stateGrad, MatOp.dag_mmul]
  exact en_matrix _ _ (L := onlyG) (by unfold onlyG; poly_fam) rowGrad_adj

/-- Transfer from an operator identity to its physical content on smooth periodic fields. -/
scoped macro "physical" : tactic => `(tactic|
  (apply (allowSynthFailures := true) Enacts.transfer
   · charge
   · charge))

scoped macro "physical_at" f:ident hp:ident hf:ident p:ident : tactic => `(tactic|
  (physical
   intro $f $hp $hf
   funext $p
   try dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
     Pi.neg_apply, Pi.zero_apply, id_eq]))

/-! ## Selectors -/
theorem AA : phaseA ⊚ phaseA† = 1 := by physical; exact fun _ _ _ => rfl
theorem AB : phaseA ⊚ phaseB† = 0 := by physical; exact fun _ _ _ => rfl
theorem AC : phaseA ⊚ phaseC† = 0 := by physical; exact fun _ _ _ => rfl
theorem AF : phaseA ⊚ phaseF† = 0 := by physical; exact fun _ _ _ => rfl
theorem BA : phaseB ⊚ phaseA† = 0 := by physical; exact fun _ _ _ => rfl
theorem BB : phaseB ⊚ phaseB† = 1 := by physical; exact fun _ _ _ => rfl
theorem BC : phaseB ⊚ phaseC† = 0 := by physical; exact fun _ _ _ => rfl
theorem BF : phaseB ⊚ phaseF† = 0 := by physical; exact fun _ _ _ => rfl
theorem CA : phaseC ⊚ phaseA† = 0 := by physical; exact fun _ _ _ => rfl
theorem CB : phaseC ⊚ phaseB† = 0 := by physical; exact fun _ _ _ => rfl
theorem CC : phaseC ⊚ phaseC† = 1 := by physical; exact fun _ _ _ => rfl
theorem CF : phaseC ⊚ phaseF† = 0 := by physical; exact fun _ _ _ => rfl
theorem FA : phaseF ⊚ phaseA† = 0 := by physical; exact fun _ _ _ => rfl
theorem FB : phaseF ⊚ phaseB† = 0 := by physical; exact fun _ _ _ => rfl
theorem FC : phaseF ⊚ phaseC† = 0 := by physical; exact fun _ _ _ => rfl
theorem FF : phaseF ⊚ phaseF† = 1 := by physical; exact fun _ _ _ => rfl
theorem PP : statePhase ⊚ statePhase† = 1 := by physical; exact fun _ _ _ => rfl
theorem PG : statePhase ⊚ stateGrad† = 0 := by physical; exact fun _ _ _ => rfl
theorem GP : stateGrad ⊚ statePhase† = 0 := by physical; exact fun _ _ _ => rfl
theorem GG : stateGrad ⊚ stateGrad† = 1 := by physical; exact fun _ _ _ => rfl

omit [Period] [BaseAPI] in
lemma sum_only (a b c f) :
    onlyA a + onlyB b + onlyC c + onlyF f = (a, b, c, f) := by
  change (a + 0 + 0 + 0, 0 + b + 0 + 0, 0 + 0 + c + 0, 0 + 0 + 0 + f) = _
  simp only [add_zero, zero_add]

theorem sum_phase :
    phaseA† ⊚ phaseA + phaseB† ⊚ phaseB + phaseC† ⊚ phaseC + phaseF† ⊚ phaseF = 1 := by
  physical_at f hp hf p
  exact sum_only ..

theorem sum_state : statePhase† ⊚ statePhase + stateGrad† ⊚ stateGrad = 1 := by
  physical_at f hp hf p
  exact Prod.ext (add_zero (f p).vals) (zero_add (f p).grad)

omit [BaseAPI] in
theorem projectConn_eq [RawKit] : projectConn = phaseA ⊚ projectPhase := by
  rw [phaseA]
  apply MatOp.ext
  rintro ⟨k, i⟩ j
  rw [MatOp.mmul_mul_get]
  exact (rowA_apply (fun i => projectPhase.get (k, i) j) i).symm

theorem tail_eq : phaseTail = MatOp.mmul fun _ => trimA := by
  have h := en_matrix phase phase (L := Phase.withoutA) (by poly_fam) trim_enc
  refine ((Enacts.one phase).sub (en_Ad.comp en_A)).transfer h (fun f _ _ => funext fun p => ?_)
  let u := f p
  exact Prod.ext (sub_self u.a) (Prod.ext (sub_zero u.b) (Prod.ext (sub_zero u.c) (sub_zero u.F)))

/-! ## Adjoints -/

section
variable {E F G I J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype K]
  {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {k : G ≃ₗ[ℝ] (K → ℝ)}

lemma dag_mul_of {A : COp I K} {B : COp J K} {C : COp J I} {a b c}
    (ha : Enacts d k a A) (hb : Enacts e k b B) (hc : Enacts e d c C)
    (h : ∀ f g p, k (a f p) ⬝ᵥ k (b g p) = d (f p) ⬝ᵥ d (c g p)) :
    A† ⊚ B = C := by
  refine cop_ext_pair e d fun g gp hg f fp hf => ?_
  rw [ha.rigid.dag.mul_ap hb.rigid (swift_cf _ gp hg),
    ← ha.rigid.law (swift_cf _ fp hf) (hb.rigid.ap (swift_cf _ gp hg)),
    ha.cf fp hf, hb.cf gp hg, hc.cf gp hg,
    pair_cf _ (memLp_cylVol (ha.smooth fp hf).continuous)
      (memLp_cylVol (hb.smooth gp hg).continuous),
    pair_cf _ (memLp_cylVol hf.continuous) (memLp_cylVol (hc.smooth gp hg).continuous)]
  simp only [h]

lemma dag_of {A : COp I J} {B : COp J I} {a b}
    (ha : Enacts d e a A) (hb : Enacts e d b B)
    (h : ∀ f g p, e (a f p) ⬝ᵥ e (g p) = d (f p) ⬝ᵥ d (b g p)) :
    A† = B :=
  (MatOp.mul_one _).symm.trans (dag_mul_of ha (.one _) hb h)
end

end

/-! ## Stabilizer and mass -/

lemma cm_I : Cm S3 ∞ (fun q => ESU.I₀ (0, q)) := by
  have hx : Cm S3 ∞ (fun q => vecT 0 (-S3.xyz q)) := by
    refine cm_pi.mpr (Fin.cases cm_const (fun i => ?_))
    simp only [vecT_succ]
    exact S3.cm_xyz.neg.apply i
  exact S3.cm_z.prodMk (hx.prodMk (S3.cm_z.postcomp (contDiff_id.div_const 2)))

lemma cm_proj (x) : Cm S3 ∞ (fun q => project (0, q) x) :=
  (cm_I.prodMk cm_const).postcomp StabilizerAPI.project_smooth

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_proj : Enacts phase phase (fun f p => project p (f p)) phaseProj :=
  .stationary _ _ (fun q => project_lin (0, q)) cm_proj

@[scoped charge_rule]
lemma en_proj₁ : Enacts packA packA (fun f p => projectOne p (f p)) project₁Op :=
  .stationary _ _ (fun q => projectOne_lin (0, q)) (fun x => (cm_proj (onlyA x)).fst)

@[scoped charge_rule]
lemma en_proj₂ : Enacts packB packB (fun f p => projectTwo p (f p)) project₂Op :=
  .stationary _ _ (fun q => projectTwo_lin (0, q)) (fun x => (cm_proj (onlyB x)).snd.fst)

theorem proj_sq : phaseProj ⊚ phaseProj = phaseProj := by
  physical_at f hp hf p
  exact project_eq (project_admissible ..)
theorem A_proj : phaseA ⊚ phaseProj = project₁Op ⊚ phaseA := by physical; exact fun _ _ _ => rfl
theorem B_proj : phaseB ⊚ phaseProj = project₂Op ⊚ phaseB := by physical; exact fun _ _ _ => rfl
theorem C_proj : phaseC ⊚ phaseProj = phaseC := by physical; exact fun _ _ _ => rfl
theorem F_proj : phaseF ⊚ phaseProj = phaseF := by physical; exact fun _ _ _ => rfl

theorem proj_A : phaseProj ⊚ phaseA† = phaseA† ⊚ project₁Op := by
  physical_at f hp hf p
  exact Prod.ext rfl (Prod.ext (projectTwo_lin p).map_zero rfl)

theorem proj_B : phaseProj ⊚ phaseB† = phaseB† ⊚ project₂Op := by
  physical_at f hp hf p
  exact Prod.ext ((projectOne_lin p).map_zero) rfl

theorem proj_C : phaseProj ⊚ phaseC† = phaseC† := by
  physical_at f hp hf p
  exact Prod.ext ((projectOne_lin p).map_zero) (Prod.ext (projectTwo_lin p).map_zero rfl)

theorem proj_F : phaseProj ⊚ phaseF† = phaseF† := by
  physical_at f hp hf p
  exact Prod.ext ((projectOne_lin p).map_zero) (Prod.ext (projectTwo_lin p).map_zero rfl)

end

def payAt (I : Tcr) (u : Phase) : Phase :=
  phase.symm fun i => bias * AtI.quadratic I 1 (vector phase i) u

def pay (p : ESU) := payAt (ESU.I₀ p)

lemma pay_lin (p) : IsLinearMap ℝ (pay p) := by
  unfold pay payAt
  poly_fam

lemma cm_pay (u) : Cm S3 ∞ (fun q => pay (0, q) u) :=
  cm_I.postcomp (show ContDiff ℝ ∞ (fun I => payAt I u) by unfold payAt; poly_fam)

lemma pay_matrix (p) : matrix phase phase (pay p) = mass p.2 1 := by
  apply Matrix.ext
  intro i j
  rw [matrix_apply_enc, pay, payAt, enc_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma dot_pay (p u v) :
    phase u ⬝ᵥ phase (pay p v) = bias * quadratic p 1 u v := by
  apply Complex.ofReal_injective
  rw [← dot_enc, ← matrix_mulVec_enc phase phase (pay_lin p), pay_matrix, mass_eval]
  rfl

lemma dotExt {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) {x y : E} (h : ∀ z, d z ⬝ᵥ d x = d z ⬝ᵥ d y) :
    x = y :=
  enc_injective d (ext_dot d fun _ => by rw [dot_enc, dot_enc, h])

lemma drive_lin : IsLinearMap ℝ pushB := by poly_fam

lemma dot_drive (b y) : packB b ⬝ᵥ packB (pushB y) = bias * pair22 b y := dot_pushB ..

lemma pay_clean {p} {u : Phase} (h : u.b = canonical p 1 u) :
    pay p u = onlyB (pushB (coupling p 1 u)) := by
  refine dotExt phase fun v => ?_
  rw [dot_pay, quadratic_comm, quadratic_of_canonical _ h, onlyB, dot_mk,
    dot_zero, dot_zero, dot_zero, zero_add, zero_add, add_zero, dot_drive]

lemma cartan_project (p a) :
    Generator.cartan (projectAlg p a) = projectAlg p (Generator.cartan a) := by
  vring

lemma transverse_project (p x) :
    Generator.transverse (projectTwo p x) = projectTwo p (Generator.transverse x) :=
  Prod.ext (funext fun i => cartan_project p _) (funext fun i => by
    exact (congrArg Neg.neg (cartan_project p _)).trans ((projectAlg_lin p).map_neg _).symm)

lemma pay_proj (p u v) :
    quadratic p 1 (project p u) v = quadratic p 1 u (project p v) := by
  have plane (x) : (project p x).plane 1 = x.plane 1 := rfl
  have f (x) : canonical p 1 (project p x) = canonical p 1 x := by
    unfold canonical; rw [plane]
  have g (x) : coupling p 1 (project p x) = coupling p 1 x := by
    unfold coupling; rw [plane]
  have b (x) : (project p x).b = projectTwo p x.b := rfl
  have m (x : Phase) :
      projectTwo p x.b - canonical p 1 x = projectTwo p (x.b - canonical p 1 x) := by
    rw [(projectTwo_lin p).map_sub, (canonical_fix _ _ _).eq]
  rw [quadratic_eq, quadratic_eq]
  simp only [f, g, b, m]
  rw [projectTwo_pair, projectTwo_pair, (projectTwo_lin p).map_add,
    (coupling_fix _ _ _).eq, (coupling_fix _ _ _).eq, transverse_project]

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_drive : Enacts packB packB (fun f p => pushB (f p)) driveB := by
  rw [driveB, ← matrixOp_const]
  exact .const _ _ drive_lin

@[scoped charge_rule]
lemma en_mass : Enacts phase phase (fun f p => pay p (f p)) phaseMass := by
  rw [phaseMass, ← show (fun p => matrix phase phase (pay p)) =
    (fun p : ESU => mass p.2 1) from funext pay_matrix]
  exact .stationary _ _ (fun q => pay_lin (0, q)) cm_pay

theorem mass_A : phaseMass ⊚ phaseA† = 0 := by
  physical_at f hp hf p
  suffices h : pay p (onlyA (f p)) = pay p 0 from h.trans (pay_lin p).map_zero
  exact dotExt phase fun v => by rw [dot_pay, dot_pay]; rfl

theorem drive_dag : driveB† = driveB :=
  dag_of en_drive en_drive fun f g p => by rw [dotProduct_comm, dot_drive, dot_drive, pair22_comm]

theorem mass_dag : phaseMass† = phaseMass :=
  dag_of en_mass en_mass fun f g p => by rw [dotProduct_comm, dot_pay, dot_pay, quadratic_comm]

theorem drive_proj : project₂Op† ⊚ driveB = driveB ⊚ project₂Op :=
  dag_mul_of en_proj₂ en_drive (en_drive.comp en_proj₂) fun f g p => by
    rw [Function.comp_apply, dot_drive, dot_drive, projectTwo_pair]

theorem mass_proj : phaseProj† ⊚ phaseMass = phaseMass ⊚ phaseProj :=
  dag_mul_of en_proj en_mass (en_mass.comp en_proj) fun f g p => by
    rw [Function.comp_apply, dot_pay, dot_pay, pay_proj]
theorem A_bar : barMat phaseA = phaseA := en_A.bar
theorem B_bar : barMat phaseB = phaseB := en_B.bar
theorem C_bar : barMat phaseC = phaseC := en_C.bar
theorem F_bar : barMat phaseF = phaseF := en_F.bar
theorem P_bar : barMat statePhase = statePhase := en_P.bar
theorem G_bar : barMat stateGrad = stateGrad := en_G.bar
theorem drive_bar : barMat driveB = driveB := en_drive.bar
theorem proj_bar : barMat phaseProj = phaseProj := en_proj.bar
theorem mass_bar : barMat phaseMass = phaseMass := en_mass.bar

/-! ## Reflections -/

@[scoped charge_rule]
lemma en_flipA (r : Reflection) :
    Enacts packA packA (r.pull (turnOne turnAlg)) (flipA r) :=
  .turnOp _ Sym.turnAlg_unit.one.toTurns r

omit [Period] in
theorem flipA_dag (r) : (flipA r)† = flipA r :=
  Sym.turnAlg_unit.one.swing.dag_pullOp r

@[scoped charge_rule]
lemma en_flipB (r : Reflection) :
    Enacts packB packB (r.pull (turnTwo turnAlg)) (flipB r) :=
  .turnOp _ Sym.turnAlg_unit.two.toTurns r

omit [Period] in
theorem flipB_dag (r) : (flipB r)† = flipB r :=
  Sym.turnAlg_unit.two.swing.dag_pullOp r

@[scoped charge_rule]
lemma en_flipC (r : Reflection) :
    Enacts packC packC (r.pull (turnOne turnLor)) (flipC r) :=
  .turnOp _ Sym.turnLor_unit.one.toTurns r

omit [Period] in
theorem flipC_dag (r) : (flipC r)† = flipC r :=
  Sym.turnLor_unit.one.swing.dag_pullOp r

@[scoped charge_rule]
lemma en_flipF (r : Reflection) :
    Enacts packF packF (r.pull (turnTwo turnLor)) (flipF r) :=
  .turnOp _ Sym.turnLor_unit.two.toTurns r

omit [Period] in
theorem flipF_dag (r) : (flipF r)† = flipF r :=
  Sym.turnLor_unit.two.swing.dag_pullOp r

@[scoped charge_rule]
lemma en_flipGrad (r : Reflection) :
    Enacts packGrad packGrad (r.pull (turnOne (turnOne turnAlg))) (flipGrad r) :=
  .turnOp _ Sym.turnAlg_unit.one.one.toTurns r

omit [Period] in
theorem flipGrad_dag (r) : (flipGrad r)† = flipGrad r :=
  Sym.turnAlg_unit.one.one.swing.dag_pullOp r

@[scoped charge_rule]
lemma en_reflectPhase (r : Reflection) :
    Enacts phase phase (r.pull (viaPhase r)) (reflectPhase r) :=
  .turnOp _ (Sym.viaPhase_unit r).toTurns r

omit [Period] in
theorem reflectPhase_dag (r) : (reflectPhase r)† = reflectPhase r :=
  (Sym.viaPhase_unit r).swing.dag_pullOp r

@[scoped charge_rule]
lemma en_reflectState (r : Reflection) :
    Enacts state state (r.pull (viaState r)) (reflectState r) :=
  .turnOp _ (Sym.viaState_unit r).toTurns r

omit [Period] in
theorem reflectState_dag (r) : (reflectState r)† = reflectState r :=
  (Sym.viaState_unit r).swing.dag_pullOp r

theorem A_reflect (r) : phaseA ⊚ reflectPhase r = (connSign r • flipA r) ⊚ phaseA := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem B_reflect (r) : phaseB ⊚ reflectPhase r = (-connSign r • flipB r) ⊚ phaseB := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem C_reflect (r) : phaseC ⊚ reflectPhase r = flipC r ⊚ phaseC := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem F_reflect (r) : phaseF ⊚ reflectPhase r = flipF r ⊚ phaseF := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem P_reflect (r) : statePhase ⊚ reflectState r = reflectPhase r ⊚ statePhase := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem G_reflect (r) : stateGrad ⊚ reflectState r = (connSign r • flipGrad r) ⊚ stateGrad := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  rfl

theorem pull_conn (r) : pullOp r (viaConnMat r) = connSign r • flipA r :=
  (Enacts.turnOp packA (Sym.viaConn_unit r).toTurns r).transfer
    ((en_flipA r).smul _) fun _ _ _ => rfl

theorem proj_reflect (r) : phaseProj ⊚ reflectPhase r = reflectPhase r ⊚ phaseProj := by
  physical_at f hp hf p
  rw [Reflection.pull, Reflection.pull]
  exact Sym.project_via r p _

theorem mass_reflect (r) : phaseMass ⊚ reflectPhase r = reflectPhase r ⊚ phaseMass := by
  physical_at f hp hf p
  simp only [Reflection.pull]
  refine dotExt phase fun z => ?_
  let t := Sym.viaPhase_unit r
  rw [← t.inv r p.2 z, t.dot, dot_pay, dot_pay]
  simp only [← Sym.quadratic_via r p, Sym.turnSolder_one]

theorem drive_reflect (r) : driveB ⊚ flipB r = -(flipB r ⊚ driveB) := by
  physical_at f hp hf p
  simp only [Reflection.pull]
  refine dotExt (Pack.two alg) fun z => ?_
  let t := Sym.turnAlg_unit.two
  rw [← t.inv r p.2 z, map_neg, dotProduct_neg, t.dot, dot_pushB, dot_pushB,
    Sym.pair22_turn, mul_neg]

lemma block_reflect {T : COp Ix.a Ix.b} (ht : Rigid T) {r} (h : T ⊚ flipA r = flipB r ⊚ T) :
    let B := phaseB† ⊚ (driveB ⊚ (T ⊚ phaseA))
    B ⊚ reflectPhase r = reflectPhase r ⊚ B ∧
      B† ⊚ reflectPhase r = reflectPhase r ⊚ B† := by
  have hb : reflectPhase r ⊚ phaseB† = phaseB† ⊚ (-connSign r • flipB r) := by
    simpa only [MatOp.dag_mul, reflectPhase_dag, MatOp.dag_rsmul, flipB_dag] using
      congrArg (·†) (B_reflect r)
  intro B
  have k : B ⊚ reflectPhase r = reflectPhase r ⊚ B := by
    unfold B
    matrigid [hb, A_reflect r, h, drive_reflect r] using [ht]
  refine ⟨k, ?_⟩
  simpa only [MatOp.dag_mul, reflectPhase_dag] using congrArg (·†) k.symm

/-! ## Hessian -/

section
variable [StationAPI] [ExtOpAPI]

omit [BaseAPI] in
@[scoped charge_rule]
lemma en_D : Enacts packA packB connDiff connDiffOp := ExtOpAPI.first_connDiff.enacts

@[scoped charge_rule]
lemma rigid_Cell : Rigid phaseKinetic := by unfold phaseKinetic; charge

@[scoped charge_rule]
lemma rigid_K : Rigid phaseK := by unfold phaseK; charge

theorem K_A : phaseK ⊚ phaseA† = phaseB† ⊚ (driveB ⊚ connDiffOp) := by
  unfold phaseK phaseKinetic
  matrigid [mass_A, AA, BA]

theorem K_proj : phaseProj† ⊚ phaseK = phaseK ⊚ phaseProj := by
  have h : phaseProj† ⊚ phaseKinetic = phaseKinetic ⊚ phaseProj := by
    rw [phaseKinetic]
    matrigid [congrArg (·†) B_proj, A_proj, ExtOpAPI.connDiff_project₁_op, drive_proj]
  rw [phaseK]
  matcalc [mass_proj, h, congrArg (·†) h]

theorem K_reflect (r) : phaseK ⊚ reflectPhase r = reflectPhase r ⊚ phaseK := by
  have ⟨h, hd⟩ := block_reflect en_D.rigid (ExtOpAPI.first_connDiff.reflect r)
  rw [← phaseKinetic] at h hd
  rw [phaseK]
  matcalc [mass_reflect r, h, hd]

theorem K_bar : barMat phaseK = phaseK := by
  have hk : barMat phaseKinetic = phaseKinetic := by
    unfold phaseKinetic
    exact (en_Bd.comp (en_drive.comp (en_D.comp en_A))).bar
  rw [phaseK, map_add, map_add, ← dag_barMat, mass_bar, hk]

end

theorem K_dag : phaseK† = phaseK := by rw [phaseK]; matcalc [mass_dag]

end

/-! ## Flux coefficient -/

section
variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

def fixMat (f : E → F) : COp I J :=
  MatOp.mmul fun _ => matrix d e f

lemma en_fix [Fintype I] [Fintype J] [Period] [BaseAPI] {f : E → F} (h : IsLinearMap ℝ f) :
    Enacts d e (fun x p => f (x p)) (fixMat d e f) :=
  en_matrix d e h (matrix_mulVec_enc _ _ h)

end

open RM.Icon

def dtA : COp Ix.a Ix.b := fixMat packA packB (w₁ (ESU.leg 0))

lemma flux_eq [IconAPI] :
    phaseFluxCell = phaseB† ⊚ (driveB ⊚ (dtA ⊚ phaseA)) := by
  rw [phaseFluxCell, ← (IconAPI.pack alg).w₁_mat]
  rfl

theorem Y_dag : phaseY† = phaseY := by rw [phaseY]; matcalc

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_dtA : Enacts packA packB (fun f p => w₁ (ESU.leg 0) (f p)) dtA :=
  en_fix _ _ (by unfold w₁; poly_fam)

lemma dtA_reflect (r) : dtA ⊚ flipA r = flipB r ⊚ dtA := by
  physical_at f hp hf p
  exact (Sym.turn_dt_one Sym.turnAlg_unit.toTurns _ _).symm

variable [IconAPI]

@[scoped charge_rule]
lemma rigid_flux : Rigid phaseFluxCell := by rw [flux_eq]; charge

@[scoped charge_rule]
lemma rigid_Y : Rigid phaseY := by rw [phaseY]; charge

theorem A_Y_A : phaseA ⊚ (phaseY ⊚ phaseA†) = 0 := by
  rw [phaseY, flux_eq]
  matrigid [AB, BA]

theorem Y_reflect (r) : phaseY ⊚ reflectPhase r = reflectPhase r ⊚ phaseY := by
  have ⟨h, hd⟩ := block_reflect en_dtA.rigid (dtA_reflect r)
  rw [← flux_eq] at h hd
  rw [phaseY]
  matcalc [h, hd]

theorem Y_bar : barMat phaseY = -phaseY := by
  have hk : barMat phaseFluxCell = phaseFluxCell := by
    rw [flux_eq]
    exact (en_Bd.comp (en_drive.comp (en_dtA.comp en_A))).bar
  rw [phaseY, map_smulₛₗ, map_sub, ← dag_barMat, hk]
  matcalc
end

-- Use an arbitrary circle for the identities of period-independent operators.

local instance (priority := low) : Period := ⟨1, le_rfl⟩

theorem makeCoreAPI [BaseAPI] [StationAPI] [ExtOpAPI] [IconAPI] : CoreAPI where
  AA := AA
  AB := AB
  AC := AC
  AF := AF
  BA := BA
  BB := BB
  BC := BC
  BF := BF
  CA := CA
  CB := CB
  CC := CC
  CF := CF
  FA := FA
  FB := FB
  FC := FC
  FF := FF
  sum_phase := sum_phase
  PP := PP
  PG := PG
  GP := GP
  GG := GG
  sum_state := sum_state
  projectConn_eq := projectConn_eq
  tail_eq := tail_eq
  proj_sq := proj_sq
  A_proj := A_proj
  proj_A := proj_A
  B_proj := B_proj
  proj_B := proj_B
  C_proj := C_proj
  proj_C := proj_C
  F_proj := F_proj
  proj_F := proj_F
  drive_proj := drive_proj
  mass_proj := mass_proj
  K_proj := K_proj
  drive_dag := drive_dag
  mass_dag := mass_dag
  mass_A := mass_A
  K_dag := K_dag
  K_A := K_A
  Y_dag := Y_dag
  A_Y_A := A_Y_A
  A_bar := A_bar
  B_bar := B_bar
  C_bar := C_bar
  F_bar := F_bar
  P_bar := P_bar
  G_bar := G_bar
  drive_bar := drive_bar
  proj_bar := proj_bar
  mass_bar := mass_bar
  K_bar := K_bar
  Y_bar := Y_bar
  A_reflect := A_reflect
  B_reflect := B_reflect
  C_reflect := C_reflect
  F_reflect := F_reflect
  pull_conn := pull_conn
  P_reflect := P_reflect
  G_reflect := G_reflect
  drive_reflect := drive_reflect
  proj_reflect := proj_reflect
  mass_reflect := mass_reflect
  K_reflect := K_reflect
  Y_reflect := Y_reflect
  flipA_dag := flipA_dag
  flipB_dag := flipB_dag
  flipC_dag := flipC_dag
  flipF_dag := flipF_dag
  flipGrad_dag := flipGrad_dag

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.LiftPole.makeCoreAPI

end

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open Pencil RM.Icon

/-! ## Bianchi couplings

We work with both the coupling and its conjugate momentum.
In each case split on the high slot: `wrap2` inserts an F
and `spring` inserts a potential c through the kinetic relation.
-/

inductive Tone where
  | principal
  | momentum

open Tone

def co (t : Tone) : Tcr → Slot → TAlg :=
  match t with
  | principal => couple
  | momentum => bCouple

def button (t : Tone) (I : Tcr) (x : LorAlg) : TAlg := co t I (x, 0)
def wrap (t : Tone) (I : Tcr) (x : Frm LorAlg) := button t I ∘ x
def wrap2 (t : Tone) (I : Tcr) := map₂ (button t I)
def tailButton (t : Tone) (I : Tcr) (x : HP) := co t I (0, x)

def stitch (t : Tone) (I : Tcr) (x : Frm HP) (i) := tailButton t I (x i)

def spring (t : Tone) (I : Tcr) (x : Frm LorAlg) :=
  map₂ (tailButton t I) (kinetic (col 1) x)

def constraint : Two LorAlg → Frm HP := hWedge (col 1)

lemma co_lin (t I) : IsLinearMap ℝ (co t I) := by
  cases t <;> [exact couple_lin I; exact bCouple_lin I]
lemma button_bil (t) : IsBilinearMap ℝ (button t) := by
  cases t <;> unfold button <;> dsimp only [co] <;> poly_fam

lemma tail_lin (t I) : IsLinearMap ℝ (tailButton t I) := by
  cases t <;> unfold tailButton <;> dsimp only [co] <;> poly_fam

lemma co_split (t I x y) :
    co t I (x, y) = button t I x + tailButton t I y := by
  unfold button tailButton
  rw [← (co_lin t I).map_add]
  exact congrArg _ (Prod.ext (add_zero x).symm (zero_add y).symm)

open CEFE.FormCalc

lemma button_br (t I i x) :
    let a := ESU.A₀ i
    button t (-a.act I) x + a.br (button t I x) =
    button t I (a.op x) + tailButton t I (packAct x (col 1 i)) := by
  intro a
  have he (a : TAlg) :
      slotAct a (x, 0) = (a.op x, packAct x a.e) := by vring
  have hz (a : TAlg) : lowBit a.e 0 = 0 := by vring
  have h : a.e = col 1 i := by
    funext j
    change (Pi.single i 1 : V 4) j = (1 : Mat 4 4) j i
    rw [Pi.single_apply, Matrix.one_apply]
  obtain ⟨l, hl⟩ : ∃ l, Equivariant (co t) l := by
    cases t
    · exact ⟨_, equivariant_couple⟩
    · exact ⟨_, equivariant_bCouple⟩
  rw [← h, ← co_split, (lft (button_bil t) x).map_neg]
  unfold button
  rw [hl.eqn, he, hz, (hl.low_lin _).map_zero, add_zero, neg_add_cancel_left]

lemma get_lin {E : Type} [AddCommGroup E] [Module ℝ E] (i j) :
    IsLinearMap ℝ (fun x : Two E => x.get i j) := by poly_fam

lemma wrap_br (t I x y) :
    w11 (button t) (fun i => -(ESU.A₀ i).act I) x + wrap2 t I y +
      w11 TAlg.br ESU.A₀ (wrap t I x) =
    wrap2 t I (y + w11 TAlg.op ESU.A₀ x) - spring t I x := by
  refine Two.ext fun i j => ?_
  have hb := rgt (button_bil t) I
  rw [(get_lin (E := TAlg) i j).map_add, (get_lin (E := TAlg) i j).map_add,
    (get_lin (E := TAlg) i j).map_sub,
    wrap2, get_map₂ hb, get_map₂ hb, spring, get_map₂ (tail_lin t I),
    (get_lin (E := LorAlg) i j).map_add, kinetic, get_w11, get_w11, get_w11, get_w11,
    hb.map_add, hb.map_sub, (tail_lin t I).map_sub, add_right_comm,
    sub_add_sub_comm]
  unfold wrap
  rw [Function.comp_apply, Function.comp_apply, button_br, button_br]
  abel

lemma constraint_cyc (x) :
    constraint x = cyc fun i j k => packAct (x.get j k) (col 1 i) := by
  unfold constraint hWedge
  funext i
  rw [cyc_eq, cyc_eq]
  exact (add_assoc ..).trans (add_comm ..)

lemma wrap2_br (t I x y) :
    w12 (button t) (fun i => -(ESU.A₀ i).act I) x + wrap t I y +
      w12 TAlg.br ESU.A₀ (wrap2 t I x) =
    wrap t I (y + w12 TAlg.op ESU.A₀ x) + stitch t I (constraint x) := by
  have hb := rgt (button_bil t) I
  funext d
  simp only [Pi.add_apply, wrap, Function.comp_apply, stitch]
  rw [add_right_comm, hb.map_add, add_assoc (button ..), add_comm (button _ _ _),
    constraint_cyc, w12, w12, w12, cyc_map hb, cyc_map (tail_lin t I), cyc_add, cyc_add]
  refine congrArg (· + button t I (y d)) (congrArg (cyc · d)
    (funext fun i => funext fun j => funext fun k => ?_))
  rw [wrap2, get_map₂ hb, button_br]

section
variable {E F I J : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

lemma cm_thread {L : Tcr → E → F} (h : IsBilinearMap ℝ L) (x) :
    Cm S3 ∞ (fun q => L (ESU.I₀ (0, q)) x) :=
  cm_I.postcomp (asCLM (IsLinearMap.mk' _ (lft h x))).contDiff

variable [Period]

def thread (L : Tcr → E → F) : COp I J :=
  matrixOp fun p => matrix d e (L (ESU.I₀ p))

lemma en_thread [BaseAPI] [Fintype I] [Fintype J] {L : Tcr → E → F}
    (h : IsBilinearMap ℝ L) :
    Enacts d e (fun x p => L (ESU.I₀ p) (x p)) (thread d e L) :=
  .stationary _ _ (fun q => rgt h (ESU.I₀ (0, q))) (cm_thread h)

end

abbrev beltIx := Ix.one (Fin 4 ⊕ Fin 4)
def belt : Frm HP ≃ₗ[ℝ] (beltIx → ℝ) :=
  Pack.one (Pack.prod (.refl _ _) (.refl _ _))

def constrain : COp Ix.F beltIx := fixMat packF belt constraint

lemma stitch_bil (t) : IsBilinearMap ℝ (stitch t) := by
  cases t <;> unfold stitch tailButton <;> dsimp only [co] <;> poly_fam

def hem [Period] (t : Tone) := thread belt packA (stitch t)

lemma spring_bil (t) : IsBilinearMap ℝ (spring t) := by
  cases t <;> unfold spring tailButton <;> dsimp only [co] <;> poly_fam

def link [Period] (t : Tone) := thread packC packB (spring t)

lemma wrap_bil (t) : IsBilinearMap ℝ (wrap t) := by
  cases t <;> unfold wrap button <;> dsimp only [co] <;> poly_fam

def hook [Period] (t : Tone) := thread packC packA (wrap t)

lemma wrap2_bil (t) : IsBilinearMap ℝ (wrap2 t) := by
  cases t <;> unfold wrap2 button <;> dsimp only [co] <;> poly_fam

def loop [Period] (t : Tone) := thread packF packB (wrap2 t)

def dtB : COp Ix.b Ix.a := fixMat packB packA (w₂ (ESU.leg 0))
def dtC : COp Ix.c Ix.F := fixMat packC packF (w₁ (ESU.leg 0))
def dtF : COp Ix.F Ix.c := fixMat packF packC (w₂ (ESU.leg 0))

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_constrain : Enacts packF belt (fun f p => constraint (f p)) constrain :=
  en_fix _ _ (by poly_fam)

@[scoped charge_rule]
lemma en_hem (t) :
    Enacts belt packA (fun f p => stitch t (ESU.I₀ p) (f p)) (hem t) :=
  en_thread _ _ (stitch_bil t)

@[scoped charge_rule]
lemma en_link (t) :
    Enacts packC packB (fun f p => spring t (ESU.I₀ p) (f p)) (link t) :=
  en_thread _ _ (spring_bil t)

@[scoped charge_rule]
lemma en_hook (t) :
    Enacts packC packA (fun f p => wrap t (ESU.I₀ p) (f p)) (hook t) :=
  en_thread _ _ (wrap_bil t)

@[scoped charge_rule]
lemma en_loop (t) :
    Enacts packF packB (fun f p => wrap2 t (ESU.I₀ p) (f p)) (loop t) :=
  en_thread _ _ (wrap2_bil t)

@[scoped charge_rule]
lemma en_dtB :
    Enacts packB packA (fun f p => w₂ (ESU.leg 0) (f p)) dtB :=
  en_fix _ _ (by unfold w₂; poly_fam)

@[scoped charge_rule]
lemma en_dtC :
    Enacts packC packF (fun f p => w₁ (ESU.leg 0) (f p)) dtC :=
  en_fix _ _ (by unfold w₁; poly_fam)

@[scoped charge_rule]
lemma en_dtF :
    Enacts packF packC (fun f p => w₂ (ESU.leg 0) (f p)) dtF :=
  en_fix _ _ (by unfold w₂; poly_fam)

lemma dt_hook (t) : dtA ⊚ hook t = loop t ⊚ dtC := by
  physical_at f hp hf p
  have hb := rgt (button_bil t) (ESU.I₀ p)
  unfold w₁ wrap wrap2
  refine Two.ext fun i j => ?_
  rw [get_w11, get_map₂ hb, get_w11, hb.map_sub, hb.map_smul, hb.map_smul]
  rfl

lemma dt_loop (t) : dtB ⊚ loop t = hook t ⊚ dtF := by
  physical_at f hp hf p
  have hb := rgt (button_bil t) (ESU.I₀ p)
  unfold w₂ w12 wrap wrap2
  funext i
  rw [Function.comp_apply, cyc_map hb]
  simp only [get_map₂ hb, hb.map_smul]
end

lemma c1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (h : Cm ESU ∞ f) {p} : CmAt ESU 1 f p := h.cmAt.of_le (by decide)

lemma Ed_I [GeoExterior] (p) :
    Ed ESU.I₀ p = fun i => -(ESU.A₀ i).act (ESU.I₀ p) :=
  eq_neg_of_add_eq_zero_left (par_I₀ p)

section
variable [Period] [StationAPI] [ExtOpAPI]

@[scoped charge_rule]
lemma en_D₂ : Enacts packB packA connDiff₂ connDiff₂Op := ExtOpAPI.first_connDiff₂.enacts

@[scoped charge_rule]
lemma en_d₁ : Enacts packC packF highDiff highDiffOp := ExtOpAPI.first_highDiff.enacts

@[scoped charge_rule]
lemma en_d₂ : Enacts packF packC highDiff₂ highDiff₂Op := ExtOpAPI.first_highDiff₂.enacts

variable [BaseAPI] [GeoExterior]

lemma D_hook (t) :
    connDiffOp ⊚ hook t = loop t ⊚ highDiffOp - link t := by
  physical_at f hp hf p
  rw [connDiff, highDiff]
  unfold wrap Function.comp
  rw [Ed₁_bilinear (button_bil t) (c1 cm_I₀) (c1 hf), Ed_I]
  exact wrap_br ..

lemma D_loop (t) :
    connDiff₂Op ⊚ loop t = hook t ⊚ highDiff₂Op + hem t ⊚ constrain := by
  physical_at f hp hf p
  rw [connDiff₂, highDiff₂]
  unfold wrap2
  rw [Ed₂_bilinear (button_bil t) (c1 cm_I₀) (c1 hf), Ed_I]
  exact wrap2_br ..

lemma D_dt : connDiff₂Op ⊚ dtA = -(dtB ⊚ connDiffOp) := by
  physical_at f hp hf p
  have t : Cm ESU ∞ Prod.fst := ESU.cm_fst
  have de (p : ESU) : Ed Prod.fst p = ESU.leg 0 := by
    funext i; rw [ESU.leg, Pi.single_apply]; exact Ederiv_fst p i
  let D := ExtOpAPI.first_connDiff
  let D₂ := ExtOpAPI.first_connDiff₂
  have h : (fun q => w₁ (ESU.leg 0) (f q)) =
      connDiff (fun q => q.1 • f q) - (fun q => q.1 • connDiff f q) := by
    funext q
    rw [Pi.sub_apply, D.smul (c1 t) (c1 hf), de, add_sub_cancel_left]
  have a := D.smooth hf
  have b := t.smul hf
  rw [h, D₂.sub (c1 (D.smooth b)) (c1 (t.smul a)), D₂.smul (c1 t) (c1 a), de,
    connDiff₂_connDiff (b.cmAt.of_le (by decide)),
    connDiff₂_connDiff (hf.cmAt.of_le (by decide)), smul_zero, zero_add, zero_sub]
end

/-! ## Canonical columns

On the canonical plane the B field is determined:
`link momentum` applied to c plus `loop momentum` applied to F.
-/

lemma spring_momentum (p u) :
    spring momentum (ESU.I₀ p) u.c + wrap2 momentum (ESU.I₀ p) u.F =
      canonical p 1 u := by
  exact Prod.ext (funext fun i => ((add_comm ..).trans (co_split ..).symm))
    (funext fun i => ((add_comm ..).trans (co_split ..).symm))

lemma spring_principal (p u) :
    spring principal (ESU.I₀ p) u.c + wrap2 principal (ESU.I₀ p) u.F =
      coupling p 1 u := by
  exact Prod.ext (funext fun i => ((add_comm ..).trans (co_split ..).symm))
    (funext fun i => ((add_comm ..).trans (co_split ..).symm))

def driveA := fixMat packA packA driveTri

section
variable [Period] [BaseAPI] [DriveAdjointAPI]

@[scoped charge_rule]
lemma en_driveA : Enacts packA packA (fun f p => driveTri (f p)) driveA :=
  en_fix _ _ DriveAdjointAPI.driveTri_linear

lemma dt_adj :
    dtA† ⊚ driveB = -(driveA ⊚ dtB) := by
  have h (a b) : pair22 (w₁ (ESU.leg 0) a) b =
      -w13 algPair a (w₂ (ESU.leg 0) b) := by vring
  refine dag_mul_of en_dtA en_drive (en_driveA.comp en_dtB).neg fun f g p => ?_
  rw [dot_drive, Pi.neg_apply, Pi.neg_apply, Function.comp_apply, map_neg, dotProduct_neg,
    h, mul_neg, packA, DriveAdjointAPI.dot_driveTri]

lemma Y_cell [IconAPI] :
    phaseY = (-Complex.I) •
      (phaseB† ⊚ driveB ⊚ dtA ⊚ phaseA + phaseA† ⊚ driveA ⊚ dtB ⊚ phaseB) := by
  rw [phaseY, flux_eq]
  matrigid [drive_dag, dt_adj]

lemma K_cell [StationAPI] [ExtOpAPI] :
    phaseK = phaseMass +
      phaseB† ⊚ driveB ⊚ connDiffOp ⊚ phaseA + phaseA† ⊚ driveA ⊚ connDiff₂Op ⊚ phaseB := by
  have h : connDiffOp† ⊚ driveB = driveA ⊚ connDiff₂Op :=
    DriveAdjointAPI.connDiffOp_dag_drive
  rw [phaseK, phaseKinetic]
  matrigid [drive_dag, h]
end

section
variable [Period]

/-- Coupling on the whole phase. -/
def pullTone (t : Tone) : COp Ix.Phase Ix.b :=
  link t ⊚ phaseC + loop t ⊚ phaseF

variable [BaseAPI]

@[scoped charge_rule]
lemma en_momentum :
    Enacts phase packB (fun f p => canonical p 1 (f p)) (pullTone momentum) :=
  ((en_link momentum |>.comp en_C).add (en_loop momentum |>.comp en_F)).congr
    fun _ _ _ => funext fun _ => spring_momentum ..

@[scoped charge_rule]
lemma en_principal :
    Enacts phase packB (fun f p => coupling p 1 (f p)) (pullTone principal) :=
  ((en_link principal |>.comp en_C).add (en_loop principal |>.comp en_F)).congr
    fun _ _ _ => funext fun _ => spring_principal ..

@[scoped charge_rule]
lemma rigid_tone (t) : Rigid (pullTone t) := by unfold pullTone; charge

lemma pay_canon :
    phaseMass ⊚ (1 - phaseB† ⊚ (phaseB - pullTone momentum)) =
      phaseB† ⊚ driveB ⊚ pullTone principal := by
  physical_at f hp hf p
  let z := f p
  have hv : z - onlyB (z.b - canonical p 1 z) =
      (z.a, canonical p 1 z, z.c, z.F) :=
    Prod.ext (sub_zero _) (Prod.ext (sub_sub_self ..) (Prod.ext (sub_zero _) (sub_zero _)))
  erw [hv, pay_clean (show (show Phase from _).b = _ from rfl)]
  rfl

lemma K_canon [StationAPI] [ExtOpAPI] [DriveAdjointAPI] {I : Type} {Z : COp I Ix.Phase}
    (hz : Rigid Z) (hb : phaseB ⊚ Z = pullTone momentum ⊚ Z) :
    phaseK ⊚ Z =
      phaseB† ⊚ driveB ⊚ (connDiffOp ⊚ phaseA ⊚ Z + pullTone principal ⊚ Z) +
      phaseA† ⊚ driveA ⊚ connDiff₂Op ⊚ pullTone momentum ⊚ Z := by
  rw [K_cell]
  matrigid [hb] subtracting [congrArg (· ⊚ Z) pay_canon] using [hz]

lemma pull_high [StationAPI] [ExtOpAPI] [GeoExterior] (t) :
    pullTone t = loop t ⊚ phaseHigh - connDiffOp ⊚ hook t ⊚ phaseC := by
  rw [pullTone, phaseHigh]
  matrigid [D_hook t]

end

/-! ## Raw kernel -/

lemma dot_onlyB (v b) : phase v ⬝ᵥ phase (onlyB b) = packB v.b ⬝ᵥ packB b := by
  rw [onlyB, dot_mk, dot_zero, dot_zero, dot_zero, zero_add, zero_add, add_zero]

lemma dot_onlyA (v a) : phase v ⬝ᵥ phase (onlyA a) = packA v.a ⬝ᵥ packA a := by
  rw [onlyA, dot_mk, dot_zero, dot_zero, dot_zero, zero_add, zero_add, add_zero]

lemma el [DriveAdjointAPI] {p u η β}
    (hp : project p u = u)
    (h : pay p u + onlyB (pushB η) + onlyA (driveTri β) = 0) :
    u.b = canonical p 1 u ∧ η + coupling p 1 u = 0 ∧ β = 0 := by
  have hu : FixTwo p u.b := by rw [← hp]; exact projectTwo_fix p _
  have hc := (canonical_iff p kinMix_onto.self_of_nhds hu).mpr fun v ha hb => by
    have ht := congrArg (fun x => phase v ⬝ᵥ phase x) h
    rw [map_add, map_add, map_zero, dotProduct_zero, dotProduct_add, dotProduct_add,
      dot_onlyA, dot_onlyB, ha, hb, map_zero, map_zero, zero_dotProduct,
      zero_dotProduct, add_zero, add_zero, dot_pay, quadratic_comm] at ht
    exact (mul_eq_zero.mp ht).resolve_left bias_ne
  rw [pay_clean hc, add_comm (onlyB _) (onlyB _)] at h
  refine ⟨hc, pair22_detect fun x => ?_, pair13_detect fun y => ?_⟩
  · have ht : pushB η + pushB (coupling p 1 u) + 0 = 0 := congrArg Phase.b h
    rw [add_zero, ← drive_lin.map_add] at ht
    apply (mul_eq_zero.mp (show bias * pair22 x _ = 0 from ?_)).resolve_left bias_ne
    rw [← dot_drive, ht, map_zero, dotProduct_zero]
  · have ht : 0 + 0 + driveTri β = 0 := congrArg Phase.a h
    rw [add_zero, zero_add] at ht
    apply (mul_eq_zero.mp (show bias * w13 algPair y β = 0 from ?_)).resolve_left bias_ne
    rw [← DriveAdjointAPI.dot_driveTri, ht, map_zero, dotProduct_zero]

/-- Real readout after phase rotation. -/
def realAt {I E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (d : E ≃ₗ[ℝ] (I → ℝ)) (x : CField I) :=
  rfn d (c • x)

section
variable [Period] [BaseAPI]
variable {E F I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
  {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
  {x y : CField I}

lemma real_ext (d : E ≃ₗ[ℝ] (I → ℝ)) (hx : SwiftC x) (hy : SwiftC y)
    (h : ∀ c, realAt c d x = realAt c d y) : x = y :=
  rfn_ext d hx hy (by simpa only [realAt, one_smul] using h 1) (h _)

lemma real_zero (c : ℂ) (d : E ≃ₗ[ℝ] (I → ℝ)) : realAt c d 0 = 0 := by
  rw [realAt, smul_zero, rfn_zero]

lemma real_ap {T : COp I J} {u} (h : Enacts d e u T) (hx : SwiftC x) (c : ℂ) :
    realAt c e (T x) = u (realAt c d x) := by
  rw [realAt, ← MatOp.ap_smul, h.rfn (hx.smul _)]
  rfl

lemma ap_zero_iff {T : COp I J} {u} (h : Enacts d e u T) (hx : SwiftC x) :
    T x = 0 ↔ ∀ c, u (realAt c d x) = 0 :=
  ⟨fun he c => by rw [← real_ap h hx, he, real_zero],
   fun he => real_ext e (h.rigid.ap hx) .zero fun c => by rw [real_ap h hx, he, real_zero]⟩

lemma real_add (hx : SwiftC x) (hy : SwiftC y) (c : ℂ) :
    realAt c d (x + y) = realAt c d x + realAt c d y := by
  unfold realAt
  rw [smul_add, rfn_add d (hx.smul _) (hy.smul _)]

end

section
variable [Period] [BaseAPI] [StationAPI] [ExtOpAPI] [DriveAdjointAPI]

lemma kernel_eqns {x : PhaseField}
    (hx : SwiftC x) (hp : phaseProj x = x) (hk : phaseK x = 0) :
    phaseB x = pullTone momentum x ∧
    (connDiffOp ⊚ phaseA + pullTone principal) x = 0 ∧
    (connDiff₂Op ⊚ phaseB) x = 0 := by
  rw [K_cell] at hk
  have h := (ap_zero_iff ((en_mass.add
    (en_Bd.comp (en_drive.comp (en_D.comp en_A)))).add
    (en_Ad.comp (en_driveA.comp (en_D₂.comp en_B)))) hx).mp hk
  have hp' (c) := (real_ap en_proj hx c).symm.trans (congrArg (realAt c phase) hp)
  have hd (c p) := congrFun (h c) p
  simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at hd
  have t (c p) := el (congrFun (hp' c) p) (hd c p)
  refine ⟨real_ext packB (en_B.rigid.ap hx) (en_momentum.rigid.ap hx) (fun c => ?_), ?_, ?_⟩
  · rw [real_ap en_B hx, real_ap en_momentum hx]
    exact funext fun p => (t c p).1
  · refine (ap_zero_iff ((en_D.comp en_A).add en_principal) hx).mpr fun c => ?_
    funext p
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply]
    exact (t c p).2.1
  · refine (ap_zero_iff (en_D₂.comp en_B) hx).mpr fun c => ?_
    funext p
    simp only [Function.comp_apply, Pi.zero_apply]
    exact (t c p).2.2

end

section
variable [Period] [BaseAPI]

lemma tones_inj {x : CField Ix.c} {y : CField beltIx} (hx : SwiftC x) (hy : SwiftC y)
    (h : ∀ t, hook t x + hem t y = 0) : x = 0 ∧ y = 0 := by
  have he (c p i t) :
      co t (ESU.I₀ p) (realAt c packC x p i, realAt c belt y p i) =
      co t (ESU.I₀ p) 0 := by
    have ht := congrArg (realAt c packA) (h t)
    rw [real_add ((en_hook t).rigid.ap hx) ((en_hem t).rigid.ap hy),
      real_ap (en_hook t) hx, real_ap (en_hem t) hy, real_zero] at ht
    rw [(co_lin _ _).map_zero, co_split]
    exact congrFun (congrFun ht p) i
  have t (c p i) := joint p (he c p i principal) (he c p i momentum)
  constructor
  · refine real_ext packC hx .zero fun c => ?_
    rw [real_zero]
    exact funext fun p => funext fun i => congrArg Prod.fst (t c p i)
  · refine real_ext belt hy .zero fun c => ?_
    rw [real_zero]
    exact funext fun p => funext fun i => congrArg Prod.snd (t c p i)

variable [StationAPI] [ExtOpAPI]

@[scoped charge_rule]
lemma rigid_high : Rigid phaseHigh := by unfold phaseHigh; charge

lemma kernel_maxwell [DriveAdjointAPI] [GeoExterior] {x : PhaseField}
    (hx : SwiftC x) (hp : phaseProj x = x) (hk : phaseK x = 0) :
    highDiff₂Op (phaseHigh x) = 0 ∧ constrain (phaseHigh x) = 0 := by
  obtain ⟨hb, ha, hd⟩ := kernel_eqns hx hp hk
  have h (t) : connDiff₂Op (pullTone t x) = 0 := by
    cases t with
    | principal => matrigid [ExtOpAPI.connDiff_sq₁]
        subtracting [congrArg (fun y => connDiff₂Op y) ha] using [hx]
    | momentum => matrigid [hb.symm, hd] using [hx]
  refine tones_inj (by charge [hx]) (by charge [hx]) fun t => ?_
  matrigid [(D_loop t), ExtOpAPI.connDiff_sq₁, pull_high t]
    subtracting [h t] using [hx]
end

/-! ## Canonical injections -/

lemma wrap_principal (I x) : wrap principal I x = -insertJ₁ I x := by
  funext i
  change couple I (x i, 0) = -insertJ I (x i)
  generalize x i = y
  vring

section
variable [Period]

def wingC := phaseC† + phaseB† ⊚ link momentum
def wingF := phaseF† + phaseB† ⊚ loop momentum

variable [BaseAPI]

lemma tone_proj (t) : project₂Op ⊚ pullTone t = pullTone t := by
  cases t
  · physical_at f hp hf p
    exact (coupling_fix _ _ _).eq
  · physical_at f hp hf p
    exact (canonical_fix _ _ _).eq

lemma hook_proj : project₁Op ⊚ hook principal = hook principal := by
  physical_at f hp hf p
  funext i
  exact projectAlg_eq (couple_act _ (f p i, 0))

def coSign (t : Tone) (r : Reflection) : ℝ :=
  match t with
  | principal => connSign r
  | momentum => -connSign r

lemma tone_reflect (t r) :
    pullTone t ⊚ reflectPhase r = coSign t r • flipB r ⊚ pullTone t := by
  cases t
  · physical_at f hp hf p
    simp only [Reflection.pull, coupling]
    nth_rw 1 [← Sym.turnSolder_one p.2]
    rw [Sym.plane_via]
    exact Sym.pCoord_turn r p _
  · physical_at f hp hf p
    simp only [Reflection.pull, canonical]
    nth_rw 1 [← Sym.turnSolder_one p.2]
    rw [Sym.plane_via]
    exact Sym.bCoord_turn r p _

lemma hook_reflect (r) :
    hook principal ⊚ flipC r = (connSign r • flipA r) ⊚ hook principal := by
  physical_at f hp hf p
  simp only [Reflection.pull, wrap_principal]
  rw [Sym.insertJ_one_turn, (Sym.turnAlg_unit.one.lin _).map_neg, smul_neg]

lemma reflectBd (r) :
    reflectPhase r ⊚ phaseB† = phaseB† ⊚ (coSign momentum r • flipB r) := by
  simpa only [coSign, MatOp.dag_mul, reflectPhase_dag, MatOp.dag_rsmul, flipB_dag] using
    congrArg (·†) (B_reflect r)

lemma reflectAd (r) :
    reflectPhase r ⊚ phaseA† = phaseA† ⊚ (connSign r • flipA r) := by
  simpa only [MatOp.dag_mul, reflectPhase_dag, MatOp.dag_rsmul, flipA_dag] using
    congrArg (·†) (A_reflect r)

lemma link_eq (t) : link t = pullTone t ⊚ phaseC† := by
  rw [pullTone]
  matrigid [CC, FC]

lemma link_proj (t) : project₂Op ⊚ link t = link t := by
  rw [link_eq]
  matrigid [tone_proj t]

lemma reflectCd (r) : reflectPhase r ⊚ phaseC† = phaseC† ⊚ flipC r := by
  simpa only [MatOp.dag_mul, reflectPhase_dag, flipC_dag] using congrArg (·†) (C_reflect r)

lemma link_reflect (t r) :
    link t ⊚ flipC r = (coSign t r • flipB r) ⊚ link t := by
  rw [link_eq]
  matrigid [(reflectCd r).symm, tone_reflect t r]

lemma loop_eq (t) : loop t = pullTone t ⊚ phaseF† := by
  rw [pullTone]
  matrigid [CF, FF]

lemma loop_proj (t) : project₂Op ⊚ loop t = loop t := by
  rw [loop_eq]
  matrigid [tone_proj t]

lemma reflectFd (r) : reflectPhase r ⊚ phaseF† = phaseF† ⊚ flipF r := by
  simpa only [MatOp.dag_mul, reflectPhase_dag, flipF_dag] using congrArg (·†) (F_reflect r)

lemma loop_reflect (t r) :
    loop t ⊚ flipF r = (coSign t r • flipB r) ⊚ loop t := by
  rw [loop_eq]
  matrigid [(reflectFd r).symm, tone_reflect t r]

@[scoped charge_rule]
lemma en_wingC : Enacts packC phase
    ((fun f p => onlyC (f p)) + ((fun f p => onlyB (f p)) ∘
      (fun f p => spring momentum (ESU.I₀ p) (f p)))) wingC :=
  en_Cd.add (en_Bd.comp (en_link momentum))

lemma wingC_reflect (r) : wingC ⊚ flipC r = reflectPhase r ⊚ wingC := by
  rw [wingC]
  matrigid [reflectCd r, reflectBd r, link_reflect momentum r]

lemma wingC_proj : phaseProj ⊚ wingC = wingC := by
  rw [wingC]
  matrigid [proj_C, proj_B, link_proj momentum]

lemma A_wingC : phaseA ⊚ wingC = 0 := by
  rw [wingC]
  matrigid [AC, AB]

lemma B_wingC : phaseB ⊚ wingC = link momentum := by
  rw [wingC]
  matrigid [BC, BB]

lemma C_wingC : phaseC ⊚ wingC = 1 := by
  rw [wingC]
  matrigid [CC, CB]

lemma F_wingC : phaseF ⊚ wingC = 0 := by
  rw [wingC]
  matrigid [FC, FB]

@[scoped charge_rule]
lemma en_wingF : Enacts packF phase
    ((fun f p => onlyF (f p)) + ((fun f p => onlyB (f p)) ∘
      (fun f p => wrap2 momentum (ESU.I₀ p) (f p)))) wingF :=
  en_Fd.add (en_Bd.comp (en_loop momentum))

lemma wingF_reflect (r) : wingF ⊚ flipF r = reflectPhase r ⊚ wingF := by
  rw [wingF]
  matrigid [reflectFd r, reflectBd r, loop_reflect momentum r]

lemma wingF_proj : phaseProj ⊚ wingF = wingF := by
  rw [wingF]
  matrigid [proj_F, proj_B, loop_proj momentum]

lemma A_wingF : phaseA ⊚ wingF = 0 := by
  rw [wingF]
  matrigid [AF, AB]

lemma B_wingF : phaseB ⊚ wingF = loop momentum := by
  rw [wingF]
  matrigid [BF, BB]

lemma C_wingF : phaseC ⊚ wingF = 0 := by
  rw [wingF]
  matrigid [CF, CB]

lemma F_wingF : phaseF ⊚ wingF = 1 := by
  rw [wingF]
  matrigid [FF, FB]

end

/-! ## The raw gauge column and companion -/

section
variable [Period]

def columnC :=
  phaseA† ⊚ hook principal + wingC - wingF ⊚ highDiffOp

def companion := (-Complex.I) • (wingF ⊚ dtC)

variable [BaseAPI] [StationAPI] [ExtOpAPI]

lemma column_proj : phaseProj ⊚ columnC = columnC := by
  rw [columnC]
  matrigid [proj_A, hook_proj, wingC_proj, wingF_proj]

lemma column_reflect (r) :
    columnC ⊚ flipC r = reflectPhase r ⊚ columnC := by
  rw [columnC]
  have h : highDiffOp ⊚ flipC r = flipF r ⊚ highDiffOp :=
    ExtOpAPI.first_highDiff.reflect r
  matrigid [reflectAd r, hook_reflect r, wingC_reflect r, wingF_reflect r, h]

lemma column_bar : barMat columnC = columnC :=
  (((en_Ad.comp (en_hook principal)).add en_wingC).sub (en_wingF.comp en_d₁)).bar

@[scoped charge_rule]
lemma rigid_column : Rigid columnC := by rw [columnC]; charge

lemma column_A : phaseA ⊚ columnC = hook principal := by
  rw [columnC]
  matrigid [AA, A_wingC, A_wingF]

lemma column_B : phaseB ⊚ columnC = link momentum - loop momentum ⊚ highDiffOp := by
  rw [columnC]
  matrigid [BA, B_wingC, B_wingF]

lemma column_C : phaseC ⊚ columnC = 1 := by
  rw [columnC]
  matrigid [CA, C_wingC, C_wingF]

lemma column_F : phaseF ⊚ columnC = -highDiffOp := by
  rw [columnC]
  matrigid [FA, F_wingC, F_wingF]

lemma column_tone (t) [GeoExterior] :
    pullTone t ⊚ columnC = -(connDiffOp ⊚ hook t) := by
  rw [pullTone]
  matrigid [column_C, column_F, D_hook t]

lemma column_clean :
    phaseB ⊚ columnC = pullTone momentum ⊚ columnC := by
  rw [pullTone]
  matrigid [column_C, column_F, column_B]

lemma column_K [GeoExterior] [DriveAdjointAPI] : phaseK ⊚ columnC = 0 := by
  rw [K_canon rigid_column column_clean]
  matrigid [column_tone principal, column_tone momentum, ExtOpAPI.connDiff_sq₁, column_A]

lemma column_flux [GeoExterior] [DriveAdjointAPI] [IconAPI] :
    phaseY ⊚ columnC = phaseK ⊚ companion := by
  have hb : phaseB ⊚ wingF = pullTone momentum ⊚ wingF := by
    rw [pullTone]
    matrigid [B_wingF, C_wingF, F_wingF]
  have hw (t) : pullTone t ⊚ wingF = loop t := by
    rw [pullTone]
    matrigid [C_wingF, F_wingF]
  rw [Y_cell, companion]
  matrigid [K_canon en_wingF.rigid hb, A_wingF, hw principal, hw momentum,
    (dt_hook principal).symm, (dt_hook momentum).symm, D_dt, column_A, column_clean,
    column_tone momentum]

lemma kernel_high_zero [GeoExterior] [DriveAdjointAPI] {x : PhaseField}
    (hx : SwiftC x) (hp : phaseProj x = x) (hk : phaseK x = 0) (hw : phaseHigh x = 0) :
    ∃ c a, SwiftC c ∧ SwiftC a ∧ connDiffOp a = 0 ∧ x = columnC c + phaseA† a := by
  obtain ⟨hb, ha, -⟩ := kernel_eqns hx hp hk
  have hm (t) : pullTone t x = -(connDiffOp (hook t (phaseC x))) := by
    rw [pull_high t]
    matrigid [hw] using [hx]
  refine ⟨phaseC x, phaseA x - hook principal (phaseC x),
    by charge [hx], by charge [hx], ?_, ?_⟩
  · matrigid [hm principal] subtracting [ha] using [hx]
  · let y := x - columnC (phaseC x)
    have hy : SwiftC y := by unfold y; charge [hx]
    have hb' : phaseB y = 0 := by
      unfold y
      matrigid [hb, column_clean, column_tone momentum, hm momentum] using [hx]
    have hc : phaseC y = 0 := by unfold y; matrigid [column_C] using [hx]
    have hf : phaseF y = 0 := by
      rw [phaseHigh] at hw
      unfold y
      matrigid [column_F] subtracting [hw] using [hx]
    have eq : phaseA† (phaseA y) = y := by
      matrigid [hb', hc, hf] subtracting [congrArg (fun M => MatOp.run M y) sum_phase] using [hy]
    unfold y at eq
    matrigid [column_A] subtracting [eq.symm] using [hx]
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole
