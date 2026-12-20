module

public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Root bundle links through spectator tensor

In the renewal proof, we start with a diagonal limit (constant families)
modeled by a functor F, and tensor it on the right by a limit n of a
spectator family. To keep weak-link and crossing checks simple we use
the actual composite functor and its root bundles, not the literal
tensor product of bundles (though they are the same up to the link).
Here we get links of the tensor families using those target bundles.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.AC

variable {A B : AC} [B.Tensor]

/-- On both sides we already have definitionally the same generic and arithmetic
objects. This checks agreement on the identification as well. -/
theorem Map.link_bundle_amp (F : Map A B) (X : A.Bundle) (n : B.Bundle) :
    ((n.tensRight.comp F).bundle X).link = (F.bundle X ⊗ᵦ n).link := by
  refine ((n.tensRight.comp F).root X).comm.right_unique ?_
  have h := ((n.tensRightLink (F.bundle X)).comp (F.root X)).comm
  change (n.tensRight.comp F).sq.Compat _ _
    ((n.tensRight.C.root _).comp (F.C.root _))
    ((n.tensRight.G.root _).comp (F.G.root _)) at h
  rw [← AddFun.root_comp, ← AddFun.root_comp] at h
  exact h

namespace Transport.Link

variable {I : Type*} {u : Ultrafilter I} [A.Tensor]
variable {P : Transport u (fun _ => A) B}
variable (F : Map A B)
variable {X Y : A.Bundle} {N : I → A.Bundle} {n : B.Bundle}

@[implicit_reducible] def spectate
    (l : P.Link (fun _ => X) (F.bundle X))
    (m : P.Link N n) :
    P.Link (fun i => X ⊗ᵦ N i) ((n.tensRight.comp F).bundle X) where
  ui := (l.tens m).ui
  obj := (l.tens m).obj
  fiber := (l.tens m).fiber
  comm := by rw [Map.link_bundle_amp]; exact (l.tens m).comm

/-- If diagonal transport realizes the action of F on this arrow (generic check),
then the tensor transport realizes the composite action. -/
theorem spectate_rel
    (l : P.Link (fun _ => X) (F.bundle X))
    (k : P.Link (fun _ => Y) (F.bundle Y))
    (m : P.Link N n)
    {f : X ⟶ᵦ Y}
    (h : l.fiber.relHom k.fiber (fun _ => f.fiber) (F.G.map f.fiber))
    {g : (n.tensRight.comp F).bundle X ⟶ᵦ (n.tensRight.comp F).bundle Y}
    (r : ((n.tensRight.comp F).root X).relHom ((n.tensRight.comp F).root Y) f g) :
    (l.spectate F m).relHom (k.spectate F m) (fun i => f ⊗ₕᵦ (N i).id) g := by
  apply relHom_iff_fiber.mpr
  rw [r.fiber.unique ((n.tensRight.comp F).G.root_rel_map f.fiber)]
  exact h.tens m.fiber.rel_id

end Transport.Link
end OAI.NumberTheory.BSD.AC
