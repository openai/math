module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C]

private lemma chain_prod {W : C} {n : ℕ} (f : Fin n → End W) :
    BSD.chain (X := fun _ => W) (fun i => f i.rev) = End.asHom (List.ofFn f).prod := by
  induction n with
  | zero =>
    rw [BSD.chain_nil, List.ofFn_zero, List.prod_nil]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ', BSD.chain_cons]
    simp only [List.prod_concat, fstV_eq, Fin.rev_zero, tgt_eq, Fin.rev_succ]
    exact congrArg (fun z => f (Fin.last n) ≫ z) (ih fun i => f i.castSucc)

variable [CostCat C]

/-- The Plot of tame endomorphisms, defined using scaled weights. -/
@[instance_reducible]
def archPlot (W : C) : Plot (End W) where
  Tame b f := ScaledWeight b.v b.T (fun _ => 0) (fun i => End.asHom (f i))
  bit {I} {_} {x} hx := by
    refine ⟨0,fun i _ _ => ?_⟩
    dsimp only
    rcases hx i with h|h
    · rw [h, show End.asHom (0 : End W) = 0 from rfl, ocost_zero]
      exact bot_le
    · rw [h, show End.asHom (1 : End W) = 𝟙 W from rfl, ocost_id]
      · exact bot_le
      · positivity
  sub hx hy := by exact hx.sub hy
  mul hx hy := by simpa only [add_zero] using! hx.mul hy
  reindex r h hx := by exact (hx.reindex r).rescale h.rel h.scaleRatio' h.scaleRatio
  sum x h hx := by exact ScaledWeight.sum_scaled (F := fun i j => End.asHom (x i j)) h hx
  prod {I} {b} {n} x hn hx := by
    have h := ScaledWeight.chain (T := b.T) (b := fun _ _ => 0) (Z := fun _ _ => W)
      (F := fun i j => End.asHom (x i j.rev)) hn (hx.reindex (fun e : Σ i, Fin (n i) => ⟨e.1,e.2.rev⟩))
    simpa only [chain_prod, Finset.sum_const_zero] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
