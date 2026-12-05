module

public import OAI.DifferentialTopology.Differential

namespace OAI

@[expose] public section

/-! Differential calculation helpers. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X E F G : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

-- Simp rules for tangent differentials.
attribute [tangent_differential]
 tangentProjection_apply_vector
 differential_apply_comp differential_apply_mk differential_apply_id differential_apply_const differential_apply_fst differential_apply_snd differential_apply_pi₁ differential_apply_pi₂ d_embed d_retract

variable {x : X} {f : X → E}

@[fun_prop] lemma SmoothAt.add {p : X → E} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) :
    SmoothAt (fun z => p z + q z) x := by
 apply (a.mk b).thenComp (g := fun v => v.1 + v.2)
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_add {p : X → E} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) (v : Ambient X) :
    differential (fun z => p z + q z) x v = differential p x v + differential q x v := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => p z + q z) = (fun z => ambientMap p z + ambientMap q z) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.fun_add b.hasFDerivAt_ambientMap).fderiv

 rw [h]; rfl

@[fun_prop] lemma SmoothAt.sub {p : X → E} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) :
    SmoothAt (fun z => p z - q z) x := by
 apply (a.mk b).thenComp (g := fun v => v.1 - v.2)
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_sub {p : X → E} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) (v : Ambient X) :
    differential (fun z => p z - q z) x v = differential p x v - differential q x v := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => p z - q z) = (fun z => ambientMap p z - ambientMap q z) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.fun_sub b.hasFDerivAt_ambientMap).fderiv

 rw [h]; rfl

@[fun_prop] lemma SmoothAt.smul {p : X → ℝ} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) :
    SmoothAt (fun z => p z • q z) x := by
 apply (a.mk b).thenComp (g := fun v => v.1 • v.2)
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_smul {p : X → ℝ} {q : X → E} (a : SmoothAt p x) (b : SmoothAt q x) (v : Ambient X) :
    differential (fun z => p z • q z) x v = p x • differential q x v + differential p x v • q x := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => p z • q z) = (fun z => ambientMap p z • ambientMap q z) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.fun_smul b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed, ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.clm {p:X→E→L[ℝ] F}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z => (p z) (q z)) x := by
 apply (a.mk b).thenComp (g := fun v => (v.1) (v.2))
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_clm {p:X→E→L[ℝ] F}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    differential (fun z => (p z) (q z)) x v = (p x) (differential q x v) + (differential p x v) (q x) := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => (p z) (q z)) = (fun z => (ambientMap p z) (ambientMap q z)) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.clm_apply b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed, ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.clm_comp {p:X→F→L[ℝ] G}{q:X→E→L[ℝ] F}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z => (p z).comp (q z)) x := by
 apply (a.mk b).thenComp (g := fun v => (v.1).comp (v.2))
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_clm_comp {p:X→F→L[ℝ] G}{q:X→E→L[ℝ] F}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    differential (fun z => (p z).comp (q z)) x v = (p x).comp (differential q x v)+(differential p x v).comp (q x) := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => (p z).comp (q z)) = (fun z => (ambientMap p z).comp (ambientMap q z)) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.clm_comp b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed, ambientMap_embed] at h
 rw [h]; rfl
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

@[fun_prop] lemma SmoothAt.mul {p : X → A} {q : X → A} (a : SmoothAt p x) (b : SmoothAt q x) :
    SmoothAt (fun z => p z * q z) x := by
 apply (a.mk b).thenComp (g := fun v => v.1 * v.2)
 apply SmoothAt.of_contDiff; fun_prop
@[tangent_differential] lemma differential_apply_mul {p : X → A} {q : X → A} (a : SmoothAt p x) (b : SmoothAt q x) (v : Ambient X) :
    differential (fun z => p z * q z) x v = p x * differential q x v + q x * differential p x v := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => p z * q z) = (fun z => ambientMap p z * ambientMap q z) := by rw [ambientMap_eq_comp, ambientMap_eq_comp p, ambientMap_eq_comp q]; rfl
 rw [differential, e]; have h := (a.hasFDerivAt_ambientMap.fun_mul b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed, ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.neg (a : SmoothAt f x) : SmoothAt (fun z => -f z) x :=
 a.thenComp (g := fun z => -z) (SmoothAt.of_contDiff (by fun_prop))
@[tangent_differential] lemma differential_apply_neg (a : SmoothAt f x) (v : Ambient X) :
    differential (fun z => -f z) x v = -differential f x v := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun z => -f z) = (fun z => -ambientMap f z) := by rw[ambientMap_eq_comp, ambientMap_eq_comp]; rfl
 rw [differential, e, a.hasFDerivAt_ambientMap.fun_neg.fderiv]; rfl

@[fun_prop] lemma SmoothAt.lin (M:E →L[ℝ] F) (u:E) : SmoothAt M u:=SmoothAt.of_contDiff M.contDiff
lemma differential_lin (M:E →L[ℝ] F) (u:E) : differential M u=M := by
 rw [differential_eq_fderiv]
 exact M.hasFDerivAt.fderiv
@[tangent_differential] lemma differential_apply_lin (M:E →L[ℝ] F)(u v:E) : differential M u v=M v:=by rw [differential_lin];try rfl

@[fun_prop] lemma SmoothAt.iso (M:E ≃L[ℝ] F) (u:E) : SmoothAt M u:=SmoothAt.of_contDiff M.contDiff
lemma differential_iso (M:E ≃L[ℝ] F) (u:E) : differential M u=↑M := by
 rw [differential_eq_fderiv]
 exact M.hasFDerivAt.fderiv
@[tangent_differential] lemma differential_apply_iso (M:E ≃L[ℝ] F)(u v:E) : differential M u v=M v:=by rw [differential_iso];try rfl

open Lean Meta Mathlib.Meta.FunProp
private meta def derivativeOf? : Name → Option Name
 | ``SmoothAt.id => some ``differential_apply_id
 | ``SmoothAt.const => some ``differential_apply_const
 | ``SmoothAt.thenComp => some ``differential_apply_app
 | ``SmoothAt.mk => some ``differential_apply_mk
 | ``SmoothAt.fst => some ``differential_apply_fst
 | ``SmoothAt.snd => some ``differential_apply_snd
 | ``SmoothAt.smooth_embed => some ``d_embed
 | ``SmoothAt.add => some ``differential_apply_add
 | ``SmoothAt.sub => some ``differential_apply_sub
 | ``SmoothAt.smul => some ``differential_apply_smul
 | ``SmoothAt.clm => some ``differential_apply_clm
 | ``SmoothAt.clm_comp => some ``differential_apply_clm_comp
 | ``SmoothAt.mul => some ``differential_apply_mul
 | ``SmoothAt.neg => some ``differential_apply_neg
 | ``SmoothAt.lin => some ``differential_apply_lin
 | ``SmoothAt.iso => some ``differential_apply_iso
 | _ => none

/-- Simplify application of a differential using the head theorem used
by `fun_prop`. Can be used via e.g. `simp only [differentialProc]`. -/
simproc_decl differentialProc (_) := fun e => withConfig (fun _ => {}) do
  -- recognize literal derivative application
  unless e.isAppOfArity ``DFunLike.coe 6 do return .continue
  let p := e.getArg! 4
  unless p.isAppOfArity ``differential 8 do return .continue
  if e.hasExprMVar then return .continue
  if (p.getArg! 6).isFVar then return .continue
  withNewMCtxDepth do
    -- find proof
    let env ← getEnv
    let s := {
      morTheorems        := morTheoremsExt.getState env
      transitionTheorems := transitionTheoremsExt.getState env }
    let ctx : Mathlib.Meta.FunProp.Context :=
        { config := {}
          disch := fun e => do tacticToDischarge (← `(tactic| assumption)) e
          constToUnfold := .ofArray defaultNamesToUnfold _}
    let (r?, _) ← funProp (Lean.mkAppN (mkConst ``SmoothAt) p.getAppArgs) ctx |>.run s

    let some r := r? | return .continue
    let f := r.proof.headBeta.consumeMData
    let some c := f.getAppFn.constName? | return .continue
    let n := (derivativeOf? c).getD (c ++ `differentialRule)
    if !(env.contains n) then return .continue
    -- Each derivative theorem takes the same arguments plus the direction
    let cert := Lean.mkAppN (mkConst n) (f.getAppArgs.push (e.getArg! 5))
    let some (_, lhs, rhs) := (← inferType cert).eq? | return .continue
    unless ← isDefEq lhs e do return .continue

    return .visit {expr := rhs, proof? := some cert}

end DifferentialTopology

end

end

end OAI
