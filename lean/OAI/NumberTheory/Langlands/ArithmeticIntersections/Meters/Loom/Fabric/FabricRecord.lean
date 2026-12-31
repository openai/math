module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Fabric

/-!
# Loom: stitchable records
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom.Fabric

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]

variable (p X) in
@[implicit_reducible] def mark (a : Book N) : Fabric p X Unit where
  tag _ := ()
  raw u := (p u).record a id
  pad f u := (p u).record a f

lemma mark_tight {a} (h : Stitchable p w a) : (mark p X a).Tight w where
  idle {_ _ _ _ _ _} e _ := by
    simp [mark,back,Scene.pull_record,e,Scene.record_const]
  run {L I _ _ f g} b _ e _ u := by
    simp only [mark,Scene.pull_record,e,id_eq]
    congr 1
    exact (p u).record_eq _ (fun _ _ => Option.some.injEq .. |>.to_iff)
  guard f u := h u f

end Loom.Fabric
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
