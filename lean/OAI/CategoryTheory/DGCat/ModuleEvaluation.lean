import OAI.CategoryTheory.BigradedDG.BarMappingCone
import OAI.CategoryTheory.DGCat.RightModuleHom
import OAI.CategoryTheory.DGCat.TwistedExtension

/-!
Evaluation and currying identify natural pairings with maps into the Hom complex of right modules.
-/

namespace OAI.CategoryTheory.DGCat.RightModuleHom

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG

variable {A : Semicategory}
namespace Evaluation
variable {R S : BigradedDG.RightModule A} {C : Cochain}

def ev (R S : BigradedDG.RightModule A) (a : A.Obj) : Pairing (space R S) (R.C a) (S.C a) :=
   (HomComplex.ev _ _).arg₁ (componentMap a)

def Natural (p : ∀ a : A.Obj, Pairing C (R.C a) (S.C a)) : Prop :=
   ∀ {a b} z x v, (p a).e z ((R.act a b).e x v) = (S.act a b).e ((p b).e z x) v

lemma natural_eval (R S : BigradedDG.RightModule A) : Natural (ev R S) := by
   intro a b z x v
   induction z using RightModuleHom.induction with
   | zero => simp
   | letter i z => simp only [ev, Pairing.e_arg₁,componentMap_inclusion,HomComplex.ev_inclusion]; exact z.naturality ..
   | add => simp [*]

lemma ev_ext {z y : space R S} (h : ∀ a x, (ev R S a).e z x = (ev R S a).e y x) : z = y :=
   componentMap_ext fun a => HomComplex.ev_ext' fun x => h a x

variable (p : ∀ a, Pairing C (R.C a) (S.C a)) (h : Natural p)

private def curryComponent (i : Degree) : C →ₗ[ℂ] GradedMap R S i where
  toFun z := ⟨fun a => ⟨(p a).e (C.cx.proj i z),
    fun j x l => (p a).deg (C.cx.mem_component.mpr (C.cx.proj_idempotent ..)) l⟩,
    fun _ _ _ _ => h ..⟩
  map_add' x y := GradedMap.ext (fun a t => by
    change (p a).e ((C.cx.proj i) (x+y)) t = _
    rw [map_add, map_add]; rfl)
  map_smul' r x := GradedMap.ext (fun a t => by
    change (p a).e ((C.cx.proj i) (r•x)) t = _
    rw [map_smul, map_smul]; rfl)

def curryLinear : C →ₗ[ℂ] space R S :=
  C.cx.sumMaps fun i => (inclusion i).comp (curryComponent p h i)

lemma curryLinear_degree {i x} (k : x ∈ C.G i) :
    curryLinear p h x = inclusion i (curryComponent p h i x) :=
  C.cx.sumMaps_apply k _

lemma curry_degree {i x} (k : x ∈ C.G i) : curryLinear p h x ∈ (space R S).G i := by
  rw [curryLinear_degree _ _ k];exact inclusion_degree _

lemma ev_curryLinear (z a) : (ev R S a).e (curryLinear p h z) = (p a).e z := by
   induction z using C.cx.toGrading.induction with
   | A => simp [*]
   | H i z v =>
      rw [curryLinear_degree p h v]
      change (HomComplex.ev _ _).e (componentMap a (inclusion i (curryComponent p h i z))) =
        (p a).e z
      rw [componentMap_inclusion, HomComplex.ev_inclusion]
      change (p a).e ((C.cx.proj i) z) = _
      rw [C.cx.mem_component.mp v]

def curry : Hom C (space R S) where
   map := curryLinear p h
   preservesDegree _ _ := curry_degree p h
   comm x := ev_ext (fun a y => by
       change (ev R S a).e (curryLinear p h (C.d x)) y = _
       induction x using C.cx.toGrading.induction with
       | A => simp_all only [map_add,LinearMap.add_apply]
       | H i x hx =>
        apply Eq.symm
        change (ev R S a).e ((space R S).d _) _ = _
        have rhs := (ev R S a).diff (curry_degree p h hx) y
        rw [ev_curryLinear p h] at rhs
        rw [(p a).diff hx y] at rhs
        rw [ev_curryLinear p h]
        exact add_right_cancel rhs.symm
        )

@[simp] lemma ev_curry (z a) : (ev R S a).e (curry p h z) = (p a).e z := ev_curryLinear p h z a

end Evaluation

end

end OAI.CategoryTheory.DGCat.RightModuleHom
