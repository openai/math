import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.BigOperators
import OAI.CategoryTheory.BigradedDG.BarFiltration
import OAI.Geometry.ExoticSphere.Incidence

/-!
A homogeneous map of coefficients induces a map of the same degree on the bar complex, giving the
comparison with mapping cones.
-/

namespace OAI.CategoryTheory.BarDegree

noncomputable section
open Function OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type} (A B : I→Cochain) {X Y : Cochain}

def HasDegree (d : Degree) (f : X→ₗ[ℂ]Y) : Prop :=
  ∀ (i : Degree) (x : X), x ∈ X.G i → f x ∈ Y.G (i+d)

open scoped TensorProduct

lemma tensorSum_component_le (d) (u : Submodule ℂ (tensorSum A B))
   (v : ∀ a i j (x : A a)(y : B a), x ∈ (A a).G i → y ∈ (B a).G j → i+j = d →
       (TensorSum.wrap A B a).e x y ∈ u) : (tensorSum A B).G d ≤ u := fun x h => by
  apply Coprod.on_degree (A := fun i => tensor (A i) (B i)) (fun x => x ∈ u) u.zero_mem ?_
    (fun _ _ h k => u.add_mem h k) h
  exact fun a x hx => Tensor.on_degree (A a) (B a) (fun z => Coprod.put (fun i => tensor (A i) (B i)) a z ∈ u) (by rw [CochainMap.map_zero]; exact u.zero_mem) (fun i j e x h y k => v a i j x y h k e.symm) (fun _ _ h j => by rw [CochainMap.map_add]; exact u.add_mem h j) hx

variable {D : Semicategory} {L K : BigradedDG.LeftModule D} (R : BigradedDG.RightModule D)
section
variable (F : LeftModule.UngradedMap L K) (d : Degree) (s : ∀ a, HasDegree d (F.f a))
include s
lemma hasDegree_path (n : ℕ) (a : D.Obj) : HasDegree d (F.onTail n a) := by
 induction n generalizing a with
 | zero=> exact s a
 | succ n h=>
   intro i x e
   apply (tensorSum_component_le (fun b => D.homComplex b a) (L.T n) i
       (((K.T (n+1) a).G (i+d)).comap (F.onTail (n+1) a)) ?_) e
   rintro b i j y x g k rfl
   change F.onTail (n+1) a ((L.cons n b a).e y x) ∈ (K.T (n+1) a).G (i+j+d)
   rw [F.onTail_cons, add_assoc]; exact (K.cons n b a).deg g (h b j x k)

lemma hasDegree_layer (n) : HasDegree d (F.layer R n) := by
  intro i x t; apply tensorSum_component_le R.C (L.T n) i ((((R.barData K).layer n).G (i+d)).comap (F.layer R n)) ?_ t
  rintro a i j x y g h rfl
  change F.layer R n (((R.barData L).pairLayer n a).e x y) ∈ ((R.barData K).layer n).G (i+j+d)
  rw [F.layer_box, add_assoc]; exact ((R.barData K).pairLayer n a).deg g (hasDegree_path F d s n a j y h)

lemma hasDegree_total : HasDegree d (F.total R) := by
  intro i x h
  refine (R.barData L).lengthComplex.part (fun x => F.total R x ∈ ((R.barData K).bar).G (i+d)) ?_ ?_
    ?_ h
  · change F.total R 0 ∈ _; simp
  · intro m z u; change F.total R ((R.barData L).inc m z) ∈ _; erw [LeftModule.UngradedMap.total_inc]; exact (show _ from (show i-DoubleComplex.degreeShift m+d+DoubleComplex.degreeShift m = i+d from by abel) ▸ (R.barData K).lengthComplex.inc_G (hasDegree_layer R F d s m (i-DoubleComplex.degreeShift m) z u))
  intro x y u v; erw [map_add]; exact Submodule.add_mem _ u v

end
variable (f : L.Morphism K)

local notation "F" => R.barData f.coneL
private def coneToBar : Hom (Cochain.twistedCone (f.barMap R).onBar) (F).bar := {
 map := f.assemble R
 comm x := (f.assemble_d R x).symm
 preservesDegree := @fun i x h => by
   change f.assemble R x ∈ (F).bar.G i; erw [f.assemble_apply]; obtain ⟨a, b⟩ := ((f.barMap R).onBar.mem_cone_component|>.1 h)
   apply Submodule.add_mem _ _ _
   · refine (show i+step+ -step = i by abel) ▸ (hasDegree_total R f.includeSource (-step)
         (fun a i t h => ?_) _ _ a)
     refine (Cochain.twistedCone_G ..).2 ⟨?_, Submodule.zero_mem _⟩; rw [add_assoc, neg_add_cancel, add_zero]; exact h
   refine add_zero i ▸ (hasDegree_total R f.includeTarget 0 (fun a i t h => ?_) _ _ b); rw [add_zero]; exact (Cochain.twistedCone_G ..).2 ⟨Submodule.zero_mem _, h⟩ }

def barConeIso : Iso (F).bar.cx (f.barMap R).onBar.cone :=
  ((coneToBar R f).isoOfInverse (f.parts R) (f.parts_assemble R) (f.assemble_parts R)).symm.trans
    (Cochain.coneIso _)

end

end OAI.CategoryTheory.BarDegree
