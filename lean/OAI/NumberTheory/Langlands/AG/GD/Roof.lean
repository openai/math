module

public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Morphisms of groupoids with local choices

A roof (`GD.Roof`) is presented by a "space of choices" over the source
object space, locally surjective for the fpqc topology. The full groupoid
on choices must map to the target.

This is for pulling back invariants with descent.
Less category theory is needed here than for a general theory of stacks:
there is no need to quotient roofs or prove coherence for compositions.
For comparisons, give a common cover and a natural transformation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD
open _root_.CategoryTheory Space
variable {k : Type} [CommRing k]
  {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

structure Roof (G : GD X) (H : GD Y) where
  U : Space k
  src : U ⟶ X
  tgt : U ⟶ Y
  cover : FpqcSurj src
  map : Map (G.restrict src) H tgt

def Map.roof {f : X ⟶ Y} (a : Map G H f) : Roof G H where
  U := X
  src := 𝟙 X
  tgt := f
  cover _ _ := .of_forall fun _ => ⟨_,rfl⟩
  map := (G.restrictMap _).trans a

namespace Roof

def refl (G : GD X) := (GD.refl G).roof

variable (r : Roof G H) (s : Roof H I)

/-- Groupoid on the choices -/
abbrev gd : GD r.U := G.restrict r.src

def forget : Map r.gd G r.src := G.restrictMap _

/-- Realization with a choice -/
def atMap {f : Z ⟶ X} (a : Map I G f) (u : Z ⟶ r.U) (h : u ≫ r.src = f) :=
  (a.lift u h).trans r.map

def trans : Roof G I where
  U := pb r.tgt s.src
  src := pb.fst .. ≫ r.src
  tgt := pb.snd .. ≫ s.tgt
  cover := (s.cover.base (pb.isPullback ..).flip).comp r.cover
  map := s.atMap
    (r.atMap (G.restrictMap _) (pb.fst ..) rfl) (pb.snd ..) (pb.condition ..).symm

/-- Sufficient to identify pullbacks by two roofs: common cover
with naturally isomorphic realizations -/
def Agree (r' : Roof G H) :=
  ∃ (Z : Space k) (f : Z ⟶ X), FpqcSurj f ∧
  ∃ (u : Z ⟶ r.U) (u' : Z ⟶ r'.U) (h : u ≫ r.src = f) (h' : u' ≫ r'.src = f),
    Nonempty (Transform (r.atMap (G.restrictMap _) u h) (r'.atMap (G.restrictMap _) u' h'))

/-- Pullback of a set of points; intended for invariant sets. -/
def preimage (s : Set Y.Pt) : Set X.Pt := ptMap r.src '' (ptMap r.tgt ⁻¹' s)

end Roof
end OAI.NumberTheory.Langlands.AG.GD
