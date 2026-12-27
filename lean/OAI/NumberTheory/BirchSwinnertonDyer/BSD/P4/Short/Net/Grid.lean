module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenPull

/-!
# The visible grid of a net
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short.Net

open P2 Log

variable {α I : Type} {b : Budget α} (N : Net b)
variable (R : Realization) [R.World] (B : α × ℕ → AxBlock ℝ I)

abbrev Pt.pre {N : Net b} {X : Type} (i : N.Pt) (f : α × ℕ → X) :=
  fun j => f (i.rr j)

abbrev linkPull (e : N.Link) :=
  Seen.pull (R:=R) (b:=e.src.full) (B:=e.src.pre B) e.tgt.full e.ss

def grid : Graph N.shape where
  C i := Seen R i.full (i.pre B)
  map e := linkPull N R B e
  left e := inferInstanceAs (PreservesFiniteLimits (linkPull N R B e))
  right e := inferInstanceAs (PreservesFiniteColimits (linkPull N R B e))

abbrev Gallery := (N.grid R B).Rep

variable {R N B}

@[instance_reducible]
def visit (i : N.Pt) :
    N.Gallery R B ⥤ Seen R i.full (i.pre B) :=
  (N.grid R B).eval i

def pack
    (X : ∀ i : N.Pt, Seen R i.full (i.pre B))
    (f : ∀ e : N.Link, (Seen.pull e.tgt.full e.ss).obj (X e.src) ⟶ X e.tgt) :
    N.Gallery R B :=
  ⟨X,f⟩

def unpack (X : N.Gallery R B) (e : N.Link) :
    (Seen.pull e.tgt.full e.ss).obj ((visit e.src).obj X) ⟶ (visit e.tgt).obj X :=
  X.act e

def wrap {X Y : N.Gallery R B}
    (f : ∀ i, (visit i).obj X ⟶ (visit i).obj Y)
    (h : ∀ e : N.Link,
      (Seen.pull e.tgt.full e.ss).map (f e.src) ≫ unpack Y e =
        unpack X e ≫ f e.tgt) : X ⟶ Y :=
  ⟨f,h⟩

@[instance_reducible]
def steady : Seen R b.bump B ⥤ N.Gallery R B where
  obj X := pack (fun i => (Seen.pull i.full i.rr).obj X) (fun _ => 𝟙 _)
  map f := wrap (fun i => (Seen.pull i.full i.rr).map f)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  map_id _ := Graph.Rep.hom_ext fun i => (Seen.pull i.full i.rr).map_id _
  map_comp _ _ := Graph.Rep.hom_ext fun i => (Seen.pull i.full i.rr).map_comp _ _

end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
