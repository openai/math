module

public import OAI.NumberTheory.Langlands.AG.Groupoid
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.PerfModuleDefs

/-!
# Dévissage for equivariant weak-perfect classes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space
variable {k : Type} [Field k]

def RegAtlas (X : Space k) : Prop :=
  ∃ A, ∃ u : Spec A ⟶ X, Flat u ∧ FpqcSurj u ∧ RegCoh A

namespace WK

variable {X W : Space k} {G : GD X} {H : GD W}

structure Ambient {u : W ⟶ X} (i : GD.Map H G u) (s : Set X.Pt) : Prop where
  reg : RegAtlas X
  flat : Flat G.src
  closed : ClosedImm u
  lfp : LocallyFinitePresentation u
  cart : i.Cart
  range : Set.range (ptMap u) = s

/-- A description of weak K-classes supported on an fp closed subspace,
independent of choice of regular ambient, compatible with flat pullback. -/
structure DGroup (k : Type) [Field k] where
  val {W : Space k} : GD W → Type 1
  pull {W W' : Space k} {H : GD W} {H' : GD W'} {f : W' ⟶ W}
    (a : GD.Map H' H f) (hf : Flat f) : val H → val H'
  lift {X W : Space k} {G : GD X} {H : GD W} {u : W ⟶ X} {i : GD.Map H G u} {s}
    (h : Ambient i s) : val H ≃ WK s G.steps
  pull_refl {W : Space k} {H : GD W} (hf) (x : val H) :
    pull H.refl hf x = x
  lift_pull {X X' W W' : Space k} {G : GD X} {G' : GD X'} {H : GD W} {H' : GD W'}
    {u : W ⟶ X} {u' : W' ⟶ X'} {i : GD.Map H G u} {i' : GD.Map H' G' u'} {s s'}
    {f : W' ⟶ W} {g : X' ⟶ X}
    (h : Ambient i s) (h' : Ambient i' s') (a : GD.Map H' H f) (b : GD.Map G' G g)
    (hf : Flat f) (hg : Flat g)
    (sq : IsPullback f u' u g) (w : a.arr ≫ i.arr = i'.arr ≫ b.arr)
    (e : ptMap g ⁻¹' s ⊆ s') (x : val H) :
    lift h' (pull a hf x) = pullG b e (lift h x)

class EGAPI (k : Type) [Field k] : Prop where
  nonempty : Nonempty (DGroup k)

end WK
end OAI.NumberTheory.Langlands.AG
