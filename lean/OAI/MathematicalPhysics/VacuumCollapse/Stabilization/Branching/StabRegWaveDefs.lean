module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Physical wave operators

For a wave choice (actual equation or paraproduct configurations) and local
wave coefficients we define the operator in physical variables. It is obtained
from the sliced signed residual on jets; each term is formed by multiplying
the `LC.resid` jet contraction against a specific piece of the jet by one
of the three multiplication operators (true multiplication for the second time
derivative, potential choice for zeroth order, main choice otherwise).
The acceleration part omits the second time derivative and changes sign.

We also specify a regularity and polynomial structure class for nonlinear
`Form`s whose linearizations we use.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace WJ

/-- Globally smooth form with signed normalized temporal coefficient
and at-most-quadratic dependence of RHS on first derivatives. -/
structure Form.Regular {P I : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
    (F : Form P I) : Prop where
  smooth : ∀ z, F.smoothAt z
  tt : ∀ z, F.a z 0 0 = -1
  quad : ∀ p u d, ∃ a b c : I → ℝ, ∀ r : ℝ,
    F.rhs (p, u, r • d) = a + r • b + (r^2) • c

/-! ## Splitting a jet into temporal, main, potential -/

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Projection on all entries except the pure second time derivative. -/
def noTT : Jet2 E →ₗ[ℝ] Jet2 E where
  toFun j := (j.1, fun a b => if a = 0 ∧ b = 0 then 0 else j.2 a b)
  map_add' j k := Prod.ext rfl (funext fun a => funext fun b => by
    simp only [Prod.snd_add, Pi.add_apply]; split; exact (zero_add _).symm; rfl)
  map_smul' r j := Prod.ext rfl (funext fun a => funext fun b => by
    simp only [Prod.smul_snd, RingHom.id_apply, Pi.smul_apply]
    split; exact (smul_zero _).symm; rfl)

/-- Projection on the pure second time derivative. -/
def jetTT : Jet2 E →ₗ[ℝ] Jet2 E := LinearMap.id - noTT

/-- Projection on the value entry. -/
def jetPot : Jet2 E →ₗ[ℝ] Jet2 E :=
  ((LinearMap.fst .. ∘ₗ LinearMap.fst ..).prod 0).prod 0

/-- Projection on all positive-order derivatives except TT. -/
def jetMain : Jet2 E →ₗ[ℝ] Jet2 E := noTT - jetPot

variable (j : Jet2 E)

theorem noTT_apply : noTT j = (j.1, fun a b => if a = 0 ∧ b = 0 then 0 else j.2 a b) := rfl

theorem jetPot_apply : jetPot j = ((j.1.1,0),0) := rfl

theorem jetTT_add_noTT : jetTT j + noTT j = j := sub_add_cancel ..

theorem jetMain_add_jetPot : jetMain j + jetPot j = noTT j := sub_add_cancel ..

theorem jetMain_apply : jetMain j = ((0,j.1.2),(noTT j).2) :=
  Prod.ext (Prod.ext (sub_self _) (sub_zero _)) (sub_zero _)

theorem jetTT_apply : jetTT j = (0, fun a b => if a = 0 ∧ b = 0 then j.2 a b else 0) :=
  Prod.ext (sub_self _) (funext fun a => funext fun b => by
    change j.2 a b - (if _ then _ else _) = if _ then _ else _
    split
    · exact sub_zero _
    · exact sub_self _)

@[simp] theorem noTT_noTT : noTT (noTT j) = noTT j := by
  rw [noTT_apply, noTT_apply]
  exact Prod.ext rfl (funext fun a => funext fun b => by dsimp; split <;> rfl)

@[simp] theorem jetTT_noTT : jetTT (noTT j) = 0 := by
  rw [jetTT, LinearMap.sub_apply, LinearMap.id_apply, noTT_noTT, sub_self]

@[simp] theorem jetPot_noTT : jetPot (noTT j) = jetPot j := rfl

@[simp] theorem jetMain_noTT : jetMain (noTT j) = jetMain j := by
  simp only [jetMain, LinearMap.sub_apply, jetPot_noTT, noTT_noTT]

theorem boxJet_jetTT (a : Mat 4 4) :
    boxJet a (jetTT j).2 = a 0 0 • j.2 0 0 := by
  simp [boxJet, jetTT_apply, apply_ite, ite_and]

theorem boxJet_noTT (a : Mat 4 4) :
    boxJet a (noTT j).2 = boxJet a j.2 - a 0 0 • j.2 0 0 := by
  rw [← boxJet_jetTT]
  change _ = _ - boxJet _ (j.2 - (noTT j).2)
  simp only [boxJet, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]

end

namespace LC
open SmoothBranching.WJ.LC
variable {I K : Type*} [Fintype I] [Ring K] [Algebra ℝ K]

theorem resid_jetTT (l : LC I K) (j : Jet2 (I → K)) :
    l.resid (jetTT j) = -(l.a 0 0 • j.2 0 0) := by
  have : (jetTT j).1 = 0 := by rw [jetTT_apply]
  simp [resid, boxJet_jetTT, this, lower]

theorem resid_noTT (l : LC I K) (j : Jet2 (I → K)) :
    l.resid (noTT j) = l.resid j + l.a 0 0 • j.2 0 0 := by
  have h := l.resid_add (jetTT j) (noTT j)
  rw [jetTT_add_noTT, resid_jetTT] at h
  rw [h, add_right_comm, neg_add_cancel, zero_add]

end LC

end WJ

open Branching.WJ

namespace Micro.WaveChoice
open SmoothBranching.Micro SmoothBranching.Micro.WaveChoice

section
variable {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Physical multiplication, true or paradifferential. -/
def physMul : Option (ParaCfg n) →
    (V n → E →L[ℝ] F) →ₗ[ℝ] (V n → E) →ₗ[ℝ] (V n → F)
  | none => {
    toFun := fun a => {
      toFun := fun f x => a x (f x)
      map_add' := fun _ _ => funext fun _ => map_add ..
      map_smul' := fun _ _ => funext fun _ => map_smul ..
    }
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  | some c => c.phys

/-- A jet-contraction term, projecting the input and using a chosen multiplication. -/
def physTerm (m : Option (ParaCfg n)) (L : G →L[ℝ] E →L[ℝ] F) (p : E →ₗ[ℝ] E) :
    (V n → G) →ₗ[ℝ] (V n → E) →ₗ[ℝ] (V n → F) where
  toFun a := physMul m (L.toLinearMap.compLeft _ a) ∘ₗ p.compLeft _
  map_add' _ _ := by rw [map_add, map_add]; rfl
  map_smul' _ _ := by rw [map_smul, map_smul]; rfl

theorem physTerm_apply (m : Option (ParaCfg n)) (L : G →L[ℝ] E →L[ℝ] F) (p) (a f) :
    physTerm m L p a f = physMul m (L ∘ a) (p ∘ f) := rfl

end

variable {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

section Slice

variable (c : WaveChoice 3)

/-- The acceleration RHS, omitting any forcing.
Intended for principal coefficients with `a 0 0 = -1`. -/
def physAccel :
    (V 3 → LC I K) →ₗ[ℝ] (V 3 → Jet2 (I → K)) →ₗ[ℝ] (V 3 → I → K) :=
  -(physTerm c.mainT (LC.residL I K) jetMain +
    physTerm c.potT (LC.residL I K) jetPot)

/-- Signed residual on jets, slice-wise. -/
def resid :
    (V 3 → LC I K) →ₗ[ℝ] (V 3 → Jet2 (I → K)) →ₗ[ℝ] (V 3 → I → K) :=
  physTerm none (LC.residL I K) jetTT - c.physAccel

variable (l : V 3 → LC I K) (j : V 3 → Jet2 (I → K))

theorem physAccel_apply : c.physAccel l j =
    -(physMul c.mainT (LC.residL I K ∘ l) (jetMain ∘ j) +
      physMul c.potT (LC.residL I K ∘ l) (jetPot ∘ j)) := rfl

attribute [irreducible] physAccel

theorem resid_apply (x) : c.resid l j x =
    -((l x).a 0 0 • (j x).2 0 0) - c.physAccel l j x :=
  congrArg (· - c.physAccel l j x) ((l x).resid_jetTT (j x))

attribute [irreducible] resid

theorem physAccel_noTT :
    c.physAccel l (noTT ∘ j) = c.physAccel l j := by
  have e : jetMain ∘ (noTT ∘ j) = jetMain ∘ j := funext fun _ => jetMain_noTT _
  rw [physAccel_apply, physAccel_apply, e]
  rfl

theorem resid_noTT (x) :
    c.resid l (noTT ∘ j) x = -c.physAccel l j x := by
  rw [resid_apply, physAccel_noTT, Function.comp_apply, noTT_apply]
  simp

theorem physAccel_actual (x) :
    actual.physAccel l j x = -(l x).resid (noTT (j x)) := by
  rw [physAccel_apply, ← jetMain_add_jetPot, LC.resid_add]
  rfl

theorem resid_actual (x) : actual.resid l j x = (l x).resid (j x) := by
  rw [resid_apply, physAccel_actual, LC.resid_noTT, sub_neg_eq_add, add_left_comm,
    neg_add_cancel, add_zero]

end Slice

/-- Linear wave operator on fields with given coefficients.
Unbundled since linearity in the field uses differentiability. -/
def op (c : WaveChoice 3) (l : Ground (LC I K)) (u : Ground (I → K)) :
    Ground (I → K) := fun t => c.resid (l t) (u.j2 t)

theorem op_apply (c : WaveChoice 3) (l : Ground (LC I K)) (u : Ground (I → K)) (t) :
    c.op l u t = c.resid (l t) (u.j2 t) := rfl

theorem op_actual (l : Ground (LC I K)) (u : Ground (I → K)) (t x) :
    actual.op l u t x = (l t x).resid (u.j2 t x) :=
  resid_actual ..

end Micro.WaveChoice

/-! ## Dropping TT from nonlinear coefficients -/

namespace WJ.Form.Regular
open SmoothBranching.WJ.Form

open scoped SmoothBranching.FastInstances.Normed

variable {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
  {F : Form P I} (h : F.Regular)
include h

theorem resid_noTT (p : P) (j : Jet2 (I → ℝ)) :
    F.resid (p, noTT j) = F.resid (p, j) - j.2 0 0 := by
  simp only [resid, show (noTT j).1 = j.1 from rfl, boxJet_noTT, h.tt, neg_one_smul]
  abel

theorem fderiv_a_tt (z v) : fderiv ℝ F.a z v 0 0 = 0 := by
  let L : Mat 4 4 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ 0 0).toContinuousLinearMap
  have ha := L.hasFDerivAt.comp z
    ((h.smooth z).1.differentiableAt (by decide)).hasFDerivAt
  rw [show L ∘ F.a = fun _ => -1 from funext h.tt] at ha
  exact DFunLike.congr_fun (ha.unique (hasFDerivAt_const _ _)) v

theorem lin_noTT (p : P) (j : Jet2 (I → ℝ)) :
    F.lin (p, noTT j) = F.lin (p, j) := by
  simp only [lin, linC, show (noTT j).1 = j.1 from rfl, boxJet_noTT, h.fderiv_a_tt,
    zero_smul, sub_zero]

end WJ.Form.Regular

/-! ## Sliced derivatives and jets -/

namespace Ground
open SmoothBranching.Extensions
open SmoothBranching.Ground

open _root_.Set _root_.Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Ground E} {T : Set ℝ} {k : ℕ} {t : ℝ} {z : V 4}

def dx (u : Ground E) (i : Fin 3) : Ground E := fun t => pd i (u t)

/-- Spacetime derivative defined by slicing. -/
def derivSlice (u : Ground E) : Fin 4 → Ground E := Fin.cons u.dt u.dx

@[simp] theorem derivSlice_zero (u : Ground E) : u.derivSlice 0 = u.dt := rfl

@[simp] theorem derivSlice_succ (u : Ground E) (i : Fin 3) :
    u.derivSlice i.succ = u.dx i := Fin.cons_succ ..

private theorem tx_space (i : Fin 3) :
    tx 0 (Pi.single i 1) = Pi.single i.succ 1 := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Pi.single_apply]

theorem uncurry_dx_eq (h : DifferentiableAt ℝ u.uncurry z) (i : Fin 3) :
    (u.dx i).uncurry z = pd i.succ u.uncurry z := by
  change pd i (u (z 0)) (sp z) = _
  rw [show u (z 0) = u.uncurry ∘ tx (z 0) from
    funext fun _ => (u.uncurry_tx ..).symm]
  have hf := (txCLE 3).hasFDerivAt.comp (sp z)
    ((hasFDerivAt_const (z 0) _).prodMk (hasFDerivAt_id _))
  change HasFDerivAt (tx (z 0)) _ _ at hf
  rw [pd_comp (by rwa [tx_sp]) hf.differentiableAt, tx_sp]
  unfold pd
  rw [hf.fderiv]
  exact congrArg _ (tx_space i)

theorem uncurry_derivSlice_eq (h : DifferentiableAt ℝ u.uncurry z) (i : Fin 4) :
    (u.derivSlice i).uncurry z = pd i u.uncurry z := by
  cases i using Fin.cases with
  | zero =>
      rw [derivSlice_zero, dt_eq_fderiv h]
      unfold pd
      refine congrArg _ (funext fun i => ?_)
      cases i using Fin.cases <;> simp
  | succ i => rw [derivSlice_succ]; exact uncurry_dx_eq h i

theorem uncurry_derivSlice_eventuallyEq (h : ContDiffAt ℝ 1 u.uncurry z) (i : Fin 4) :
    (u.derivSlice i).uncurry =ᶠ[𝓝 z] pd i u.uncurry :=
  (h.eventually (by decide)).mono fun _ hz =>
    uncurry_derivSlice_eq (hz.differentiableAt (by decide)) i

theorem Class.derivSlice (hu : u.Class (k+1) T) (i : Fin 4) :
    (u.derivSlice i).Class k T :=
  fun _ ht x => ((hu _ ht x).pd i (by simp)).congr_of_eventuallyEq
    (uncurry_derivSlice_eventuallyEq ((hu.of_le (Nat.succ_pos k)) _ ht x) i)

theorem Class.dx (hu : u.Class (k+1) T) (i : Fin 3) : (u.dx i).Class k T :=
  derivSlice_succ u i ▸ hu.derivSlice i.succ

theorem Class.j1 (hu : u.Class (k+1) T) : u.j1.Class k T := by
  intro t ht x
  rw [uncurry_j1]
  exact WJ.j1_cd (hu _ ht x) (by simp)

theorem Class.j2 (hu : u.Class (k+2) T) : u.j2.Class k T := by
  intro t ht x
  rw [uncurry_j2]
  exact WJ.j2_cd (hu _ ht x) (by simp)

theorem Class.grad (hu : u.Class 1 T) (ht : t ∈ T) (x i) :
    (u.j1 t x).2 i = u.derivSlice i t x := by
  rw [← uncurry_tx (u.derivSlice i)]
  exact (uncurry_derivSlice_eq ((hu _ ht x).differentiableAt (by decide)) i).symm

theorem Class.hess (hu : u.Class 2 T) (ht : t ∈ T) (x i j) :
    (u.j2 t x).2 i j = (u.derivSlice j).derivSlice i t x := by
  rw [← (hu.derivSlice j).grad ht x]
  exact (uncurry_derivSlice_eventuallyEq (hu.of_le (by decide) _ ht x) j).symm.pd_eq

theorem Class.hess_symm (hu : u.Class 2 T) (ht : t ∈ T) (x i j) :
    (u.j2 t x).2 i j = (u.j2 t x).2 j i :=
  pd_comm (hu _ ht x) i j

theorem Class.hess_tt (hu : u.Class 2 T) (ht : t ∈ T) (x) :
    (u.j2 t x).2 0 0 = u.dt.dt t x :=
  hu.hess ht x 0 0

theorem Class.derivSlice_congr (hu : u.Class 1 T) (hv : v.Class 1 T)
    (hT : Span T) (he : EqOn u v T) (i) : EqOn (u.derivSlice i) (v.derivSlice i) T := by
  cases i using Fin.cases with
  | zero => exact hu.dt_congr hv hT he
  | succ i =>
      rw [derivSlice_succ, derivSlice_succ]
      exact fun _ ht => congrArg (pd i) (he ht)

theorem Class.j1_congr (hu : u.Class 1 T) (hv : v.Class 1 T)
    (hT : Span T) (he : EqOn u v T) : EqOn u.j1 v.j1 T :=
  fun _ ht => funext fun x => Prod.ext (congrFun (he ht) x) (funext fun i => by
    rw [hu.grad ht x, hv.grad ht x]; exact congrFun (hu.derivSlice_congr hv hT he i ht) x)

theorem Class.j2_congr (hu : u.Class 2 T) (hv : v.Class 2 T)
    (hT : Span T) (he : EqOn u v T) : EqOn u.j2 v.j2 T := by
  have hu' := hu.of_le (by decide : 1 ≤ 2)
  have hv' := hv.of_le (by decide : 1 ≤ 2)
  intro t ht
  refine funext fun x => Prod.ext (congrFun (hu'.j1_congr hv' hT he ht) x)
    (funext fun i => funext fun j => ?_)
  rw [hu.hess ht x, hv.hess ht x]
  exact congrFun ((hu.derivSlice j).derivSlice_congr (hv.derivSlice j)
    hT (hu'.derivSlice_congr hv' hT he j) i ht) x

theorem Class.j1_add (hu : u.Class 1 T) (hv : v.Class 1 T) :
    EqOn (u+v).j1 (u.j1+v.j1) T :=
  fun _ ht => funext fun x => Prod.ext rfl <|
    funext fun i => pds_add (l := [i]) (hu _ ht x) (hv _ ht x)

theorem j1_smul (a : ℝ) (u : Ground E) : (a • u).j1 = a • u.j1 :=
  funext fun t => funext fun x => Prod.ext rfl <| funext fun i =>
    pds_const_smul (f := u.uncurry) (x := tx t x) (l := [i]) a

theorem Class.j2_add (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (u+v).j2 (u.j2+v.j2) T :=
  fun _ ht => funext fun x =>
    Prod.ext (congrFun ((hu.of_le (by decide)).j1_add (hv.of_le (by decide)) ht) x)
      (funext fun i => funext fun j => pds_add (l := [i,j]) (hu _ ht x) (hv _ ht x))

theorem j2_smul (a : ℝ) (u : Ground E) : (a • u).j2 = a • u.j2 :=
  funext fun t => funext fun x => Prod.ext (congrFun (congrFun (j1_smul a u) t) x) <|
    funext fun i => funext fun j =>
      pds_const_smul (f := u.uncurry) (x := tx t x) (l := [i,j]) a

theorem j2_neg (u : Ground E) : (-u).j2 = -u.j2 := by simpa using j2_smul (-1) u

theorem Class.j2_sub (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (u-v).j2 (u.j2-v.j2) T := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← j2_neg]
  exact hu.j2_add hv.neg

/-- Second jet omitting the TT entry. -/
def j2x (u : Ground E) : Ground (Jet2 E) :=
  fun t => noTT ∘ u.j2 t

theorem Class.j2x_add (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (u+v).j2x (u.j2x+v.j2x) T := by
  intro t ht
  funext x
  rw [Pi.add_apply, Pi.add_apply]
  simp only [j2x, Function.comp_apply, hu.j2_add hv ht, Pi.add_apply, map_add]

theorem j2x_smul (a : ℝ) (u : Ground E) : (a • u).j2x = a • u.j2x := by
  funext t x
  simp only [j2x, Function.comp_apply, j2_smul, Pi.smul_apply, map_smul]

end Ground

/-! ## Wave operator identities -/

namespace Micro.WaveChoice
open SmoothBranching.Micro SmoothBranching.Micro.WaveChoice

open Set

variable {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
  (c : WaveChoice 3) (l m : Ground (LC I K))
  {u v : Ground (I → K)} {T : Set ℝ} {t : ℝ}

theorem op_eq_accel (hu : u.Class 2 T) (ht : t ∈ T)
    (h : ∀ x, (l t x).a 0 0 = -1) :
    c.op l u t = u.dt.dt t - c.physAccel (l t) (u.j2x t) := by
  rw [op_apply, Ground.j2x, physAccel_noTT]
  funext x
  rw [resid_apply, h, hu.hess_tt ht, neg_one_smul, neg_neg, Pi.sub_apply]

theorem op_congr (hu : u.Class 2 T) (hv : v.Class 2 T)
    (hT : Ground.Span T) (hl : EqOn l m T) (he : EqOn u v T) :
    EqOn (c.op l u) (c.op m v) T := by
  intro t ht
  rw [op_apply, op_apply, hu.j2_congr hv hT he ht, hl ht]

theorem op_add (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (c.op l (u+v)) (c.op l u + c.op l v) T := by
  intro t ht
  rw [op_apply, hu.j2_add hv ht, Pi.add_apply, map_add]
  rfl

theorem op_sub (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (c.op l (u-v)) (c.op l u - c.op l v) T := by
  intro t ht
  rw [op_apply, hu.j2_sub hv ht, Pi.sub_apply, map_sub]
  rfl

theorem op_smul (u : Ground (I → K)) (a : ℝ) : c.op l (a • u) = a • c.op l u := by
  funext t
  rw [op_apply, Ground.j2_smul, Pi.smul_apply, map_smul]
  rfl

theorem add_op (u : Ground (I → K)) : c.op (l+m) u = c.op l u + c.op m u := by
  funext t
  rw [op_apply, Pi.add_apply, map_add]
  rfl

theorem sub_op (u : Ground (I → K)) : c.op (l-m) u = c.op l u - c.op m u := by
  funext t
  rw [op_apply, Pi.sub_apply, map_sub]
  rfl

theorem smul_op (u : Ground (I → K)) (a : ℝ) : c.op (a • l) u = a • c.op l u := by
  funext t
  rw [op_apply, Pi.smul_apply, map_smul]
  rfl

end Micro.WaveChoice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
