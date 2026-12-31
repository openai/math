module

public import OAI.NumberTheory.Langlands.AG.Refocus
public import OAI.NumberTheory.Langlands.AG.FocusCut
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.Excision
import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.AG.Focus
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Refocusing proof
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open palette

variable {k : Type} [Field k] {X Z : Space k} {f : Z ⟶ X}

lemma palette.Wrap.hits (w : Wrap f) :
    range (ptMap w.mark) = cap f Unit := by
  refine Subset.antisymm (range_subset_iff.mpr w.mem) ?_
  refine cap_subset fun _ _ x z _ hx p => ?_
  rw [hx.ext (w.picked z), ← ptMap_point]
  exact mem_range_self ..

variable [ChowBM k]

lemma palette.Wrap.carries [CarrierAPI k] (w : Wrap f) : Carries w.mark (cap f Unit) :=
  w.hits ▸ w.classifier.closedImm.carries

variable [Biv (Space k)] [Orientation k]

variable [FlatBasic k] [CycleAPI k]

omit [Orientation k] [FlatBasic k] in
private lemma uncrop {s : Set X.Pt} {t : Set Z.Pt} (e : ptMap f ⁻¹' s = t)
    (ht : IsClosed t) (x : SupOp s) :
    SupOp.pull f e x = SupOp.enlarge e.subset (SupOp.pull f rfl x) := by
  subst t
  exact (Op.post_id _ (Carries.of_closed ht).rep).symm

lemma refocus [BranchExcisionAPI k] [WrapAPI k] [ChowModelAPI k] [CarrierAPI k] :
    Refocus k where
  branch hf := ⟨WrapAPI.colorable hf, WrapAPI.wrap hf⟩
  equivalence w := by
    have pk := w.classifier.toIsEnvelope
    have r := (Carries.of_closed w.carries.closed).rep
    have b : BEquiv w.embark := w.carries.bequiv
    refine ⟨w.hits, (Op.post_bijective r b w.embark_incl).comp pk.bijective_pick,
      fun x n => ⟨fun h => (pk.degree_pick x n).mp ?_, fun hx => hx.focus w⟩⟩
    rw [←Op.post_thenEquiv r b (x.pick w.comm) w.embark_incl]
    simpa [Wrap.focus_apply] using h.thenAs b.op_degree w.embark_incl
  natural y _ _ _ _ cf sq w w' _ _ h _ over α eq := by
    rw [← over.act _ h (cap_bank ..), eq, uncrop _ w'.carries.closed]
    exact Wrap.focus_bank w.classifier.branch.bproper.rep w.carries.closed w'.carries.closed
      cf sq w w' _

end OAI.NumberTheory.Langlands.AG
