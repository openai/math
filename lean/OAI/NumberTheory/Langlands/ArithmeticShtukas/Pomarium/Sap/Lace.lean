module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.AcToCategory
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.ULPlan.Map

/-! # Functoriality of tape readings along raw arrows -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Lace

open _root_.CategoryTheory LatticeModifications PIT Supply Cuisine Cache Freight

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {U : UFrame I} {l : Lamps M} {s p : Batch M.N}
    {v w z : Grain M.N}

variable (U l s p) in
abbrev fits (v : Grain M.N) := (plank U l).ok (glow l (stack s v.box p))

variable (U l s p) in
def line (f : Shoot M v w) :
    meal U l (stack s v.box p) ⟶ meal U l (stack s w.box p) :=
  mealMap U l ((f.tape.wl s).wr p)

lemma line_id : line U l s p (.id _ v) = 𝟙 _ := by
  rw [line, Shoot.tape_id, Tape.wl_id, Tape.wr_id]
  exact mealMap_id ..

lemma line_same {f g : Shoot M v w} (h : Shoot.Same U f g) :
    line U l s p f = line U l s p g :=
  mealMap_congr _ (((Shoot.tape_same.mpr h).wl s).wr p)

lemma line_seq (hw : fits U l s p w) (f : Shoot M v w) (g : Shoot M w z) :
    line U l s p f ≫ line U l s p g = line U l s p (f.seq g) := by
  symm
  rw [line, Shoot.tape_seq, Tape.wl_seq, Tape.wr_seq]
  exact mealMap_seq _ _ hw

private lemma add {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) (X Y : ∀ i, C i)
    (f g k : ∀ i, Mor (X i) (Y i)) (e : ∀ i, k i = f i + g i) :
    P.totalMap X Y k = P.totalMap X Y f + P.totalMap X Y g := by
  rw [funext e]
  unfold ULPlan.totalMap
  split
  · rw [P.map_add, Mor.add_seq, Mor.seq_add]
  · rw [add_zero]

lemma line_add (f g : Shoot M v w) :
    line U l s p (f + g) = line U l s p f + line U l s p g := by
  refine add _ _ _ _ _ _ (fun i => ?_)
  let a (t : Shoot M v w) := (l i).eye.map (M.fire i (((t.tape.val i).wl (s i)).wr (p i)))
  change a (f + g) = a f + a g
  unfold a
  rw [show (f + g).tape.val i = f.tape.val i + g.tape.val i from rfl, Mat.wl_add, Mat.wr_add,
    Machine.fire_add, Bench.Eye.map_add]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Lace
