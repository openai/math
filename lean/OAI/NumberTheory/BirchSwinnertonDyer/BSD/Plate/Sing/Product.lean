module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import Mathlib.Topology.Connected.PathConnected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import Mathlib.Topology.Homotopy.Product

/-!
# Degree one on product spaces
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {M : Type} [AddCommGroup M]
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

set_option backward.isDefEq.respectTransparency false

private lemma loop_split (x : S) (y : T) (p : PathQ (x,y) (x,y)) :
    ((p.push continuous_fst).push (continuous_id.prodMk
      (continuous_const (y := y)))).trans
      ((p.push continuous_snd).push
        ((continuous_const (y := x)).prodMk continuous_id)) = p := by
  have l (q : PathQ x x) : q.push (continuous_id.prodMk (continuous_const (y := y))) =
      Path.Homotopic.prod q (.refl y) := by
    induction q using Quotient.inductionOn; rfl
  have r (q : PathQ y y) : q.push ((continuous_const (y := x)).prodMk continuous_id) =
      Path.Homotopic.prod (.refl x) q := by
    induction q using Quotient.inductionOn; rfl
  rw [l,r,Path.Homotopic.comp_prod_eq_prod_comp]
  simp
  exact Path.Homotopic.prod_projLeft_projRight p

theorem bPull_split [PathConnectedSpace S] [PathConnectedSpace T]
    (x : S) (y : T) {a : Betti (S × T) M}
    (d : (Betti (S × T) M).Deg 1 a) :
    a = bPull continuous_fst M
      (bPull (continuous_id.prodMk (continuous_const (y := y))) M a) +
      bPull continuous_snd M
      (bPull ((continuous_const (y := x)).prodMk continuous_id) M a) := by
  refine evalLoop_ext (x,y) d (.add ((bPull ..).deg₀ ((bPull ..).deg₀ d))
    ((bPull ..).deg₀ ((bPull ..).deg₀ d))) (fun p => ?_)
  simp only [map_add, evalLoop_bPull, ← evalLoop_trans, loop_split]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
