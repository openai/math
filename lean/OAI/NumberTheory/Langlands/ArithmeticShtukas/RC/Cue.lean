module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Path
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Debt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel

/-!
# Programs with coefficients in a rational corner

Coefficients involve active wires and a single low gate known to be
rational in the corner. `Cue` points to the active slot and the gate.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M}

abbrev Corner.rat (c : Corner R m) : TFun N R.RatCat := c.coh.seq R.toRatT

structure Cue (c : Corner R m) (i : TFun N I) (U V : N) where
  x : Arm i c.wire
  g : Mor (m U) (m V)
  gate : Mor (c.rat U) (c.rat V)
  code : R.ratClass.gen.map gate = c.code g

namespace Cue

variable {c : Corner R m} {i : TFun N I} {U V X Y : N}
    (q : Cue c i U V)

abbrev coh (a : Mor (i X) (i Y)) : Mor (c.coh X) (c.coh Y) := R.nObj.map (q.x.cast a)

def prog : Program i U V c.rat where
  act a := R.toRat.map (q.coh a)
  gate := q.gate

def run (z : Ash R) (g : Mor (pad z (c.coh U)) (pad z (c.coh V))) :
    Program i U V (fun X => pad z (c.coh X)) where
  act a := (padMap z).map (q.coh a)
  gate := g


variable (s : (Map.id R).Spec)

abbrev exactRun (z : Ash R) := q.run z (Ash.read s z (c.code q.g))

theorem move (z : Ash R) (p : Path i U V X Y) :
    (s.act.left z).map (R.ratClass.gen.map (q.prog.eval p)) ≫ₐ (s.move z (c.coh Y)).hom =
      (s.move z (c.coh X)).hom ≫ₐ (q.exactRun s z).eval p := by
  let F := R.ratClass.gen.seq (s.act.left z)
  change F.map _ ≫ₐ _ = _
  rw [← Program.post_eval]
  exact Program.intertwine _ _ (fun X => (s.move z (c.coh X)).hom)
    (fun a => Ash.move_integral s z (q.coh a)) (by
      change (s.act.left z).map (R.ratClass.gen.map q.gate) ≫ₐ _ = _
      rw [q.code]
      exact Ash.read_move s z _) p

end Cue
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
