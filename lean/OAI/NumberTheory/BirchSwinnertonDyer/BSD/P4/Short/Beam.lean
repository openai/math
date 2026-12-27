module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Graph
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Maps of abelian graphs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
variable {S : Shape}

/-- Edge-arrow-preserving map of graphs over a fixed shape.
Actions on verticals and on skew arrows (so composites of the actions work strictly).
-/
structure Beam (G H : Graph S) where
  vertex : ∀ i, G.C i ⥤ H.C i
  edge : ∀ e {a b}, ((G.map e).obj a ⟶ b) →
    ((H.map e).obj ((vertex _).obj a) ⟶ (vertex _).obj b)
  square : ∀ e {a b a' b'} (v : a ⟶ a') (w : b ⟶ b')
    (f : (G.map e).obj a ⟶ b) (g : (G.map e).obj a' ⟶ b'),
    (G.map e).map v ≫ g = f ≫ w →
    (H.map e).map ((vertex _).map v) ≫ edge e g = edge e f ≫ (vertex _).map w

namespace Beam

variable {G H K : Graph S}

def id (G : Graph S) : Beam G G where
  vertex _ := 𝟭 _
  edge _ _ _ f := f
  square _ _ _ _ _ _ _ _ _ h := h

def trans (u : Beam G H) (v : Beam H K) : Beam G K where
  vertex i := u.vertex i ⋙ v.vertex i
  edge e _ _ f := v.edge e (u.edge e f)
  square e _ _ _ _ _ _ _ _ h := v.square e _ _ _ _ (u.square e _ _ _ _ h)


@[instance_reducible]
def send (u : Beam G H) : G.Rep ⥤ H.Rep where
  obj X := ⟨fun i => (u.vertex i).obj (X.val i), fun e => u.edge e (X.act e)⟩
  map f := ⟨fun i => (u.vertex i).map (f.app i),
    fun e => u.square e _ _ _ _ (f.naturality e)⟩
  map_id _ := Graph.Rep.hom_ext fun i => (u.vertex i).map_id _
  map_comp _ _ := Graph.Rep.hom_ext fun i => (u.vertex i).map_comp _ _

variable (u : Beam G H)

theorem trans_send (v : Beam H K) : (u.trans v).send = u.send ⋙ v.send := rfl

theorem eval_send (i : S.V) :
    u.send ⋙ H.eval i = G.eval i ⋙ u.vertex i := rfl

instance [∀ i, (u.vertex i).Additive] : u.send.Additive where
  map_add := Graph.Rep.hom_ext fun i => (u.vertex i).map_add

section
variable [∀ i, PreservesFiniteLimits (u.vertex i)]
  [∀ i, PreservesFiniteColimits (u.vertex i)]

local instance add : u.send.Additive := by
  let : ∀ i, (u.vertex i).Additive :=
    fun _ => Functor.additive_of_preserves_binary_products _
  infer_instance

private theorem ex : u.send.PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro X hX
  have hx : ExactPair X.f X.g := ⟨_, hX⟩
  exact (Graph.Rep.exactPair (u.send.map X.f) (u.send.map X.g) fun i =>
    (hx.map (G.eval i)).map (u.vertex i)).exact

instance : PreservesFiniteLimits u.send :=
  have := u.ex
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits u.send :=
  have := u.ex
  Functor.preservesFiniteColimits_of_preservesHomology _

end
end Beam
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
