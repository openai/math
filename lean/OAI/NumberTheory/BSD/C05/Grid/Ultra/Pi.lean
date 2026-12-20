module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Pi
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Rep

/-!
# Transport of finite sums of diagrams
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

namespace Rep.Link

variable {ι : Type*} {C : ι → Stage} {D : Stage} {Q : Shape}
variable {P : Transport C D} {κ : Type} [Finite κ]
variable {X : κ → ∀ i, Rep Q (C i)} {x : κ → Rep Q D}

/-- Link on the finite sum of diagrams. -/
@[implicit_reducible]
def pi (l : ∀ k, Link P (X k) (x k)) :
    Link P (fun i => Rep.pi (fun k => X k i)) (Rep.pi x) where
  app j := Transport.Link.pi (fun k => (l k).app j)
  rel_map a h := Transport.Link.rel_piMap (fun k => (l k).rel_map a h)

end Rep.Link
end OAI.NumberTheory.BSD.C05
