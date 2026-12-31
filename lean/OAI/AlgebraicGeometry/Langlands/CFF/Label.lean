module

public import OAI.AlgebraicGeometry.Langlands.CFF.Fan.Cap
public import OAI.AlgebraicGeometry.Langlands.CFF.Branch.BranchAffine
public import OAI.AlgebraicGeometry.Langlands.CFF.Frame
import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize

/-! # Labeling the places by Gauss directions -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [Algebra k K]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

def baseFan (h : Stability.Represents k K) : Fan K (Option k) where
  pole := none
  c w := algebraMap k K (w.getD 0)
  bound _ := Branch.kle h _
  sep := by
    rintro (_|w) (_|v) hw hv hne <;> try contradiction
    rw [dist_eq_norm_sub, ← map_sub]
    exact h.1 _ (sub_ne_zero.mpr (fun e => hne (congrArg some e)))
  cover x hx := by
    obtain ⟨w, hw⟩ := h.2 x hx
    exact ⟨some w, by simp, by rw [dist_eq_norm_sub]; exact hw⟩

def Fan.relabel {ι τ : Type} (D : Fan K ι) (e : τ ≃ ι) : Fan K τ where
  pole := e.symm D.pole
  c w := D.c (e w)
  bound w := D.bound _
  sep hw hv hne :=
    D.sep (fun h => hw (e.eq_symm_apply.mpr h))
      (fun h => hv (e.eq_symm_apply.mpr h)) (e.injective.ne hne)
  cover x hx := by
    obtain ⟨w, hw, h⟩ := D.cover _ hx
    exact ⟨e.symm w, e.symm.injective.ne hw, by simpa⟩

private def seq (ι : Type) [Countable ι] [Infinite ι] : ι ≃ ℕ :=
  letI := Encodable.ofCountable ι
  letI := Denumerable.ofEncodableOfInfinite ι
  Denumerable.eqv _

theorem exists_fan [Countable k] (h : Stability.Represents k K) (w : Place k F) :
    ∃ D : Fan K (Place k F), D.pole = w := by
  classical
  let e := (seq (Place k F)).trans (seq (Option k)).symm
  let f := e.trans (Equiv.swap (e w) none)
  refine ⟨(baseFan h).relabel f, ?_⟩
  change f.symm none = w
  rw [f.symm_apply_eq, Equiv.trans_apply, Equiv.swap_apply_left]

end OAI.AlgebraicGeometry.Langlands.CFF
