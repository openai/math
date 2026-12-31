module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Regularity of the transposed coefficients

We isolate a few elementary linear differential operations on fields, to
decouple estimates from formulas.
-/

set_option autoImplicit false

public section
noncomputable section
open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Stabilization
open SmoothBranching

/-- Syntax for linear differential operators, with input and output
regularity counters. -/
inductive Skill : {E F : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] →
    [NormedAddCommGroup F] → [NormedSpace ℝ F] →
    ℕ → ℕ → (Ground E → Ground F) → Prop where
  | mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {k j : ℕ} (le : j ≤ k) :
      Skill k j (fun u : Ground E => u)
  | clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {k : ℕ} (L : E →L[ℝ] F) :
      Skill k k (fun u t x => L (u t x))
  | jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {k : ℕ} :
      Skill (k+1) k (fun u : Ground E => u.j1)
  | comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : Ground E → Ground F} {g : Ground F → Ground G} {k j i : ℕ}
      (hg : Skill j i g) (hf : Skill k j f) :
      Skill k i (fun u => g (f u))
  | pair {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : Ground E → Ground F} {g : Ground E → Ground G} {k j : ℕ}
      (hf : Skill k j f) (hg : Skill k j g) :
      Skill k j (fun u t x => (f u t x, g u t x))

namespace Skill

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ground E → Ground F} {k j : ℕ}

lemma smooth (hf : Skill k j f) {T u} (h : u.Class k T) :
    (f u).Class j T := by
  induction hf with
  | mono le => exact h.of_le le
  | clm L => exact fun t ht x => L.contDiff.contDiffAt.comp _ (h _ ht _)
  | jet => exact h.j1
  | comp _ _ ih ig => exact ih (ig h)
  | pair _ _ ih ig => exact fun _ ht _ => (ih h _ ht _).prodMk (ig h _ ht _)

lemma per (hf : Skill k j f) {T u} (ht : Ground.Span T)
    (h : u.Class k T) (hp : u.Per T) :
    (f u).Per T := by
  induction hf with
  | mono => exact hp
  | clm L => exact fun t ht x n => congrArg L (hp _ ht _ _)
  | jet => exact hp.j1 (h.of_le (Nat.succ_pos _)) ht
  | comp _ hf ih ig => exact ih (hf.smooth h) (ig h hp)
  | pair _ _ ih ig =>
    exact fun _ ht _ _ => Prod.ext (ih h hp _ ht _ _) (ig h hp _ ht _ _)

lemma periodic (hf : Skill k j f) {u} {P : ℝ} (h : Function.Periodic u P) :
    Function.Periodic (f u) P := by
  induction hf with
  | mono => exact h
  | clm L => exact fun t => funext fun _ => congrArg L (congrFun (h t) _)
  | jet => exact periodic_j1 h
  | comp _ _ ih ig => exact ih (ig h)
  | pair _ _ ih ig =>
    exact fun t => funext fun _ => Prod.ext (congrFun (ih h t) _) (congrFun (ig h t) _)

lemma profile (hf : Skill k j f) {u} (h : Profile k u) : Profile j (f u) where
  cd := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    rw [← tx_sp z]
    exact hf.smooth h.class _ (mem_univ _) _
  per t := hf.per .univ h.class (fun _ _ => h.per _) t (mem_univ _)

lemma post (hf : Skill k j f) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] (L : F →ₗ[ℝ] G) :
    Skill k j (fun u t x => L (f u t x)) :=
  (clm L.toContinuousLinearMap).comp hf

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground

lemma near (hf : Skill k j f) {u v : Hy (Ground E)}
    (h : u - v ≺₀g[Iso k univ] 1)
    (hu : Ev (u.Class k univ)) (hv : Ev (v.Class k univ)) :
    f u - f v ≺₀g[Iso j univ] 1 := by
  induction hf with
  | mono le => exact h.iso_of_le le
  | clm L =>
    exact (h.iso_clm L).congr (.of_forall (funext fun _ => funext fun _ => L.map_sub ..))
  | jet =>
    have hu₁ := hu.mono fun x => x.of_le (Nat.succ_pos _)
    have hv₁ := hv.mono fun x => x.of_le (Nat.succ_pos _)
    refine (h.iso_j1 ((hu₁.and hv₁).mono fun x => x.1.sub x.2) (.of_forall .univ)).congr ?_
    refine (hu₁.and hv₁).mono fun a => funext fun t => funext fun x => ?_
    exact ClassOn.j1_sub (fun _ _ _ _ => a.1 _ trivial _)
      (fun _ _ _ _ => a.2 _ trivial _) (mem_univ _) (mem_univ _)
  | comp _ hf ig ih =>
    exact ig (ih h hu hv) (hu.mono fun x => hf.smooth x) (hv.mono fun x => hf.smooth x)
  | pair _ _ ih ig =>
    exact (ih h hu hv).iso_prod (ig h hu hv)

end Skill
end Stabilization

open Stabilization

variable {I : Type} [Fintype I]

namespace SmoothBranching.WJ.LC
open Stabilization.Branching.WJ.LC

variable {k : ℕ}

lemma skill_div : Skill (k+1) k (@divAg I) := by
  have a : Skill (k+1) (k+1) (fun l : Ground (LC I ℝ) => fun t x => (l t x).a) :=
    Skill.clm (ContinuousLinearMap.fst ℝ _ _ : LC I ℝ →L[ℝ] Mat 4 4)
  let L : Jet1 (Mat 4 4) →ₗ[ℝ] V 4 :=
    { toFun := fun p j => ∑ i, p.2 i i j
      map_add' := by intros; funext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum] }
  exact (Skill.jet.comp a).post L

variable [DecidableEq I]

lemma skill_remainder : Skill (k+1) k (fun l : Ground (LC I ℝ) => remainder l) := by
  let L : (LC I ℝ × V 4) →ₗ[ℝ] (Fin 4 → Matrix I I ℝ) :=
    { toFun := fun p i => p.1.b i - p.2 i • 1
      map_add' := by intros; funext i; simp [b, add_smul]; abel
      map_smul' := by intros; funext i; simp [b, mul_smul, smul_sub] }
  exact ((Skill.mono (Nat.le_succ k)).pair skill_div).post L

lemma skill_formal : Skill (k+2) k (fun l : Ground (LC I ℝ) => formal l) := by
  let L : ((LC I ℝ × V 4) × Jet1 (Fin 4 → Matrix I I ℝ)) →ₗ[ℝ] LC I ℝ :=
    { toFun := fun p => (p.1.1.a,
        fun i => (p.1.2 i • 1 - p.2.1 i)ᵀ,
        (p.1.1.c - ∑ i, p.2.2 i i)ᵀ)
      map_add' := by
        intros; refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) ?_) <;>
          simp [c, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
      map_smul' := by
        intros; refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) ?_) <;>
          simp [c, mul_smul, ← smul_sub, ← Finset.smul_sum] }
  exact (((Skill.mono (Nat.le_succ_of_le (Nat.le_succ k))).pair
    ((Skill.mono (Nat.le_succ k)).comp skill_div)).pair
    (Skill.jet.comp skill_remainder)).post L

end SmoothBranching.WJ.LC

namespace SmoothBranching.Ha.Delay
open Stabilization.Branching.Ha.Delay

@[expose] def demod (u : Ground (Jet1 (I → ℝ))) : Ground (I → ℝ) :=
  fun t x => (u t x).1 - ∑ i, (pd i u.uncurry (tx t x)).2 i

lemma skill_demod {k : ℕ} : Skill (k+1) k (demod (I := I)) := by
  let L : Jet1 (Jet1 (I → ℝ)) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun p => p.1.1 - ∑ i, (p.2 i).2 i
      map_add' := by intros; simp [Finset.sum_add_distrib, add_sub_add_comm]
      map_smul' := by intros; simp [smul_sub, Finset.smul_sum] }
  exact Skill.jet.post L

lemma demodSensor_class {d : Delay I} {i k T}
    (h : (d.sensor i).Class (k+1) T) : (d.demodSensor i).Class k T :=
  skill_demod.smooth h

end SmoothBranching.Ha.Delay

end
end

end OAI.MathematicalPhysics.VacuumCollapse
