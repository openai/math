module

public import OAI.NumberTheory.BSD.C12.Diag.ZSeq
public import OAI.NumberTheory.BSD.UltrafilterSum

/-!
# Compact sequences on a dependent sum of ultrafilters

Limit of row limits.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Facet.Zs

variable {I : Type} {J : I → Type} {G : PhaseGroup} {f : Facet}
  (x y : f.Zs (Σ i, J i) G)

def row (i : I) : f.Zs (J i) G := x.comp (Sigma.mk i)

@[simp] theorem row_apply (i : I) (j : J i) : x.row i j = x ⟨i,j⟩ := rfl

@[simp] theorem row_const (z : f.Param G) (i : I) :
    (const z : f.Zs (Σ i, J i) G).row i = const z := rfl

@[simp] theorem row_one (i : I) : (1 : f.Zs (Σ i, J i) G).row i = 1 := rfl

@[simp] theorem row_mul (i : I) : (x*y).row i = x.row i * y.row i := rfl

@[simp] theorem row_inv (i : I) : (x⁻¹).row i = (x.row i)⁻¹ := rfl

@[simp] theorem row_div (i : I) : (x/y).row i = x.row i / y.row i := rfl

theorem tendsto_row_lim (u : Ultrafilter I) (v : ∀ i, Ultrafilter (J i)) :
    Tendsto (fun i => (x.row i).lim (v i)) u (𝓝 (x.lim (uSum u v))) := by
  refine (tendsto_uSum_iff ?_).mp (x.tendsto _)
  exact Eventually.of_forall fun i => (x.row i).tendsto _

end OAI.NumberTheory.BSD.Facet.Zs
