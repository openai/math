module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TautCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Put
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp

/-!
# Precomposing taut operators with absolute operators

An identity on the absolute cap propagates to all windows. We prove
this via equality of the whole taut operators. We include a precomposition
variant that avoids intermediate guardedness: the covers needed are
only on the target of the composite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L M : Set D} {S : List (ℝ →+o D)} {s : D}

namespace Op

theorem restrict_put_pre (g : G.Op H K s) (f : F.Op G M 0)
    (k : G.Covers M K) (l : G.Covers M L)
    (j : H.Covers K L) :
    (g.putR (f.restrict k)).restrict j = (g.restrict j).putR (f.restrict l) := by
  apply ext_rf
  intro d v i x
  obtain ⟨y,hy⟩ := G.rf_surj M d ((f.diag d).f ((F.rf M d).f x))
  unfold diag at hy
  simp only [restrict_rf_apply, putR_map, diag, Hom.comp_f, LinearMap.comp_apply, ← hy,
    Covers.map_rf]

end Op

namespace Taut

theorem ext_empty {g h : F.Taut G e}
    (k : ∀ d, g.cap ∅ d = h.cap ∅ d) : g = h := by
  apply Taut.ext
  funext a ha
  have u : g.cut ∅ a ha = h.cut ∅ a ha := by
    apply Op.ext_diag
    intro d
    ext x
    obtain ⟨y,rfl⟩ := F.capEval_surj [e] ∅ d a ha x
    rw [← eval_cap,← eval_cap,k]
  have v : insert (e a) (∅ : Set D) ⊆ {e a} := by simp
  simpa only [cut,Op.cut,Op.restrict_restrict,Op.restrict_refl] using congrArg (·.cut v) u

variable (g : G.Taut H e) (f : F.Op G ∅ 0)

def preOp : F.Taut H e where
  op a ha := (g.op a ha).putR (f.cut (Set.empty_subset _))
  short ha h := by
    rw [Op.cut, Op.restrict_put_pre _ _ _ (G.covers_subset (Set.empty_subset _)), g.short ha h]

theorem pre_extend (k : H.CapGuard e S K) (d) :
    (g.preOp f).extend k d =
      (g.extend k d).comp ((f.cut (Set.empty_subset K)).capDiag S d) := by
  ext x t ht
  obtain ⟨a,ha,r⟩ := k t ht
  rw [Hom.comp_f, LinearMap.comp_apply, eval_extend _ _ _ ht ha r, eval_extend _ _ _ ht ha r,
      Op.capEval_diag, Op.cut_cut]
  simp only [preOp,Op.cut]
  rw [Op.restrict_put_pre _ _ _ (G.covers_subset (Set.empty_subset _)), Op.diag, Op.putR_map]
  rfl

theorem pre_empty (d) :
    (g.preOp f).cap ∅ d =
      (g.cap ∅ d).comp (f.capDiag [e] d) := by
  rw [cap, pre_extend, Op.cut, Op.restrict_refl]

end Taut
end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
