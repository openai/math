module

public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Strict associativity and change of endpoints

Composition of tensor functors associates on the nose (but not by
definition). Since the underlying objects are definitionally equal,
we can transport comparisons `TI` across the strict associativity
without changing their components.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E H : Ac}

namespace TFun

variable [Tensor C] [Tensor D] [Tensor E] [Tensor H]

theorem seq_assoc (F : TFun C D) (G : TFun D E) (K : TFun E H) :
    (F.seq G).seq K = F.seq (G.seq K) := by
  refine hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · simp
  · simp

theorem seq_id (F : TFun C D) : F.seq (id D) = F := by
  refine hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · simp
  · simp

theorem id_seq (F : TFun C D) : (id C).seq F = F := by
  refine hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · simp
  · simp

end TFun

/-- Transport an additive comparison to equal functors, without changing the
components (up to transport on objects). In particular if objects are definitionally
equal, components don't change definitionally. -/
@[instance_reducible]
def AI.copyEnds {F F' G G' : AF C D} (i : AI F G) (h : F = F') (k : G = G') :
    AI F' G' where
  app X := cast (congr (congrArg IsoA (congrArg (·.obj X) h)) (congrArg (·.obj X) k)) (i.app X)
  natural := by cases h; cases k; exact i.natural

variable [Tensor C] [Tensor D]

/-- Transport a tensor comparison to equal functors, without changing the
components (up to transport on objects). In particular if objects are definitionally
equal, components don't change definitionally. -/
@[instance_reducible]
def TI.copyEnds {F F' G G' : TFun C D} (i : TI F G) (h : F = F') (k : G = G') :
    TI F' G' where
  toAI := i.toAI.copyEnds (by rw [h]) (by rw [k])
  mul := by cases h; cases k; exact i.mul
  unit := by cases h; cases k; exact i.unit

end OAI.NumberTheory.Langlands
