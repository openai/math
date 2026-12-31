module

public import OAI.NumberTheory.Langlands.Sb.Project
public import OAI.CategoryTheory.Langlands.Slicing.Cut

/-!
# Borel projections; aligned cuts
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped Ac

set_option autoImplicit false

variable {C D : Ac.{0}}

/-- A system of event projectors. Only its values on Borel sets matter. -/
structure Prism (X : C) where
  slice : Set ℝ → Mor X X
  full : slice univ = aid X
  compl {s} : MeasurableSet s → slice sᶜ = aid X - slice s
  inter {s t} : MeasurableSet s → MeasurableSet t → slice (s ∩ t) = slice s ≫ₐ slice t

namespace Prism
variable {X Y : C} (P : Prism X)

lemma idem {s} (h : MeasurableSet s) :
    P.slice s ≫ₐ P.slice s = P.slice s := by rw [← P.inter h h, inter_self]

lemma empty : P.slice ∅ = 0 := by simpa [P.full] using P.compl .univ

lemma orth {s t} (h : MeasurableSet s) (k : MeasurableSet t) (d : Disjoint s t) :
    P.slice s ≫ₐ P.slice t = 0 := by rw [← P.inter h k, d.inter_eq, P.empty]

lemma union {s t} (h : MeasurableSet s) (k : MeasurableSet t) (d : Disjoint s t) :
    P.slice (s ∪ t) = P.slice s + P.slice t := by
  rw [← compl_compl (s ∪ t), P.compl (h.union k).compl, compl_union,
    P.inter h.compl k.compl, P.compl h, P.compl k,
    Mor.seq_sub, Mor.seq_aid, Mor.sub_seq, Mor.aid_seq, P.orth h k d, sub_zero]
  rw [sub_sub, sub_sub_cancel]

def map (F : AF C D) : Prism (F X) where
  slice s := F.map (P.slice s)
  full := by rw [P.full, AF.map_aid]
  compl h := by rw [P.compl h, AF.map_sub, AF.map_aid]
  inter h k := by rw [P.inter h k, AF.map_seq]

variable [Abel C]

def Fits (U : Sb X) (z : ℝ) : Prop :=
  IsCompl U (P.slice (Iic z)).ker

namespace Fits
variable {P} {U : Sb X} {z : ℝ} (h : P.Fits U z)

lemma of_push (onto : (P.slice (Iic z)).push U = (P.slice (Iic z)).range)
    (inj : U ⊓ (P.slice (Iic z)).ker = ⊥) : P.Fits U z := by
  refine ⟨disjoint_iff.mpr inj, codisjoint_iff.mpr ?_⟩
  rw [← Mor.pull_push, onto, Mor.pull_range]

def proj (h : P.Fits U z) : Mor X X := U.project _ h

lemma fixes (x) : h.proj x = x ↔ x ∈ U := Sb.project_eq_self h
lemma range : h.proj.range = U := Sb.range_project h

lemma test (x y) : h.proj x = y ↔ y ∈ U ∧ P.slice (Iic z) x = P.slice (Iic z) y := by
  erw [proj, Sb.project_eq_iff, ← sub_eq_zero (b := P.slice (Iic z) y),
    ← Mor.map_sub]
  rfl

lemma natural {Q : Prism Y} {V : Sb Y} (k : Q.Fits V z)
    {f : Mor X Y} (hf : f.Sends U V)
    (hh : P.slice (Iic z) ≫ₐ f = f ≫ₐ Q.slice (Iic z)) :
    h.proj ≫ₐ f = f ≫ₐ k.proj := by
  apply Sb.project_natural h k hf
  intro x hx
  change P.slice _ x = 0 at hx
  change Q.slice _ (f x) = 0
  rw [← Mor.seq_apply, ← hh, Mor.seq_apply, hx, Mor.map_zero]

lemma compat {V z'} (k : P.Fits V z') (uv : U ≤ V) (zz : z ≤ z') :
    h.proj ≫ₐ k.proj = h.proj ∧ k.proj ≫ₐ h.proj = h.proj := by
  constructor
  · apply Mor.ext
    intro x
    rw [Mor.seq_apply]
    exact (k.fixes _).mpr (uv (Sb.project_mem h _))
  · apply Mor.ext
    intro x
    rw [Mor.seq_apply, h.test]
    obtain ⟨a,b⟩ := (h.test x _).mp rfl
    refine ⟨a, ?_⟩
    let f := P.slice (Iic z)
    have e : P.slice (Iic z) = P.slice (Iic z') ≫ₐ f := by
      rw [show f = _ from rfl, ← P.inter measurableSet_Iic measurableSet_Iic,
        inter_eq_self_of_subset_right (Iic_subset_Iic.mpr zz)]
    rw [← b, e, Mor.seq_apply, Mor.seq_apply, ((k.test x _).mp rfl).2]

end Fits
end Prism

end OAI.CategoryTheory.Langlands.Slicing
