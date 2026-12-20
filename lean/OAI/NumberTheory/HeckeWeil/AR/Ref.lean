module

public import OAI.NumberTheory.HeckeWeil.AR.Solar

/-!
# Common references
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

/-- A local reference point built by chordal interpolation between solar points.
The same expression can be interpreted across evaluations. -/
inductive Ref (X : Type*)
  | solar (x : X)
  | chord (p q : Ref X) (t : I)

namespace Ref

variable {X Y : Type*}

/-- Interpret a common reference. -/
@[simp] def eval [Cat Y] (R : X → Y) : Ref X → Y
  | .solar x => R x
  | .chord p q t => OAI.NumberTheory.Transcendence.Schanuel.CAT.chord (p.eval R) (q.eval R) t

/-- Map the inputs. -/
@[simp] def map (f : X → Y) : Ref X → Ref Y
  | .solar x => .solar (f x)
  | .chord p q t => .chord (p.map f) (q.map f) t

end Ref
end OAI.NumberTheory.HeckeWeil.AR
