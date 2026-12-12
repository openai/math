import OAI.Algebra.BigradedComplex.DGAlgebra

/-!
A commutative square induces a map of cones. Interchanging the two ways to take a second cone proves
that the map is a quasi-isomorphism when the vertical maps are.
-/

namespace OAI.CategoryTheory.BigradedDG.MappingCone

open OAI.Algebra.BigradedComplex

universe u1
variable {k M N P Q : Type u1} [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
variable {A : Complex k M} {B : Complex k N} {C : Complex k P} {D : Complex k Q}

variable (f : CochainMap A B) (g : CochainMap C D) (l : CochainMap A C) (r : CochainMap B D)
  (e : r.comp f = g.comp l)

def coneMap : CochainMap f.cone g.cone where
  map := l.map.prodMap r.map
  preservesDegree _ _ h := g.mem_cone_component.mpr ⟨l.preservesDegree (f.mem_cone_component.mp h).1, r.preservesDegree (f.mem_cone_component.mp h).2⟩
  comm x := by
    simp [CochainMap.cone_d_apply, CochainMap.map_add, CochainMap.map_neg, ← l.commute_d,
        ← r.commute_d]
    exact (show r (f x.1) = g (l x.1) from DFunLike.congr_fun e _)

@[simp] lemma coneMap_apply (z : M × N) :
    coneMap f g l r e z = (l z.1, r z.2) := rfl

private def transposePair (k M N P Q : Type u1) [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] :
    ((M×N)×(P×Q)) →ₗ[k] ((M×P)×(N×Q)) where
  toFun z := ((-z.1.1, z.2.1), z.1.2, z.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' := by simp

def swapCone : CochainMap ((coneMap f g l r e).cone) ((coneMap l r f g e.symm).cone) where
  map := transposePair k M N P Q
  preservesDegree i x h := by
    obtain ⟨h, h'⟩ := (coneMap f g l r e).mem_cone_component.mp h
    obtain ⟨a, b⟩ := f.mem_cone_component.mp h
    obtain ⟨c, d⟩ := g.mem_cone_component.mp h'
    exact (coneMap l r f g e.symm).mem_cone_component.mpr
      ⟨l.mem_cone_component.mpr ⟨(A.component _).neg_mem a, c⟩, r.mem_cone_component.mpr ⟨b, d⟩⟩
  comm x := by
    simp [CochainMap.cone_d_apply, transposePair, add_left_comm, add_comm]

@[simp] lemma swapCone_twice (z : (M×N)×(P×Q)) :
    swapCone l r f g e.symm (swapCone f g l r e z) = z := by
  change ((- -z.1.1, z.1.2), z.2.1, z.2.2) = _
  simp

lemma quasiIso_coneMap (hl : l.QuasiIso) (hr : r.QuasiIso) : (coneMap f g l r e).QuasiIso :=
  let X := swapCone f g l r e
  let u : Iso (coneMap f g l r e).cone (coneMap l r f g e.symm).cone :=
    ⟨X, swapCone l r f g e.symm, fun _ => swapCone_twice .., fun _ => swapCone_twice ..⟩
  (coneMap f g l r e).quasiIso_iff_acyclic_cone.mpr
    (u.symm.acyclic ((coneMap l r f g e.symm).quasiIso_iff_acyclic_cone.mp (fun i => by
      have := l.cone.subsingleton_cohomology_iff.mpr (l.quasiIso_iff_acyclic_cone.mp hl i)
      have := r.cone.subsingleton_cohomology_iff.mpr (r.quasiIso_iff_acyclic_cone.mp hr i)
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩)))

end OAI.CategoryTheory.BigradedDG.MappingCone
