module

public import OAI.NumberTheory.Langlands.FRep.FRepExact
public import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# Exactness of internal Hom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  {X Y Z : FRep k G} {i : X.Hom Y} {p : Y.Hom Z} (W : FRep k G)

/-- Postcomposition on internal Hom. -/
def Hom.linPost (i : X.Hom Y) : (W.linHom X).Hom (W.linHom Y) :=
  Hom.mk' _ _ (i.toLinearMap.compRight k) fun g _ =>
    LinearMap.ext fun _ => i.comm g _

lemma Hom.linPost_apply (i : X.Hom Y) (f : W.linHom X) (w : W) :
    W.linEval Y (i.linPost W f) w = i (W.linEval X f w) := rfl

lemma ShortExact.linPost (h : ShortExact i p) :
    ShortExact (i.linPost W) (p.linPost W) := by
  refine ShortExact.of_dim ?_ ?_ ?_ ?_
  · intro a b e
    exact LinearMap.ext fun w => h.injective (congrArg (fun x => W.linEval Y x w) e)
  · obtain ⟨-, s, -, hs, -⟩ := h.exists_linear_splitting
    intro a
    exact ⟨s ∘ₗ W.linEval Z a, LinearMap.ext fun _ => LinearMap.congr_fun hs _⟩
  · exact fun _ => LinearMap.ext fun _ => h.zero _
  · rw [← (W.dual_tensor_hom _).dim, ← (W.dual_tensor_hom _).dim,
      ← (W.dual_tensor_hom _).dim, dim_tensor, dim_tensor, dim_tensor, h.ses.dim, mul_add]

end OAI.NumberTheory.Langlands.FRep
