module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Hang

/-!
# Yarn

We will use washes (i.e. invertible zero-fee operations requiring
markers on certain axes) to lift some cells/slots before we know how
to lift the full wire history. A yarn records for a word a choice of
wash, which must be suitable on all the small slots in the movement
calculations. The slots must listen for markers on the keys of the yarn.
The resulting model is taken via the "dry" word.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

structure Yarn (α I : Type) where
  word : α → Wrd I
  dry : α → Wrd I
  keys : Set I
  wash : ∀ i, Wash keys (word i) (dry i)

variable {α β I J : Type}

namespace Yarn

@[simps]
def pull (y : Yarn α I) (r : β → α) : Yarn β I where
  word i := y.word (r i)
  dry i := y.dry (r i)
  keys := y.keys
  wash i := y.wash (r i)

@[simps]
def bare (w : α → Wrd I) : Yarn α I where
  word := w
  dry := w
  keys := ∅
  wash _ := .refl _ _

@[simps]
def times (x y : Yarn α I) : Yarn α I where
  word i := x.word i * y.word i
  dry i := x.dry i * y.dry i
  keys := x.keys ∪ y.keys
  wash i := ((x.wash i).mono Set.subset_union_left).tensor
    ((y.wash i).mono Set.subset_union_right)


@[simps]
def reaxis (x : Yarn α I) (e : I ↪ J) : Yarn α J where
  word i := (x.word i).reaxis e
  dry i := (x.dry i).reaxis e
  keys := e '' x.keys
  wash i := (x.wash i).reaxis e (Set.mapsTo_image _ _)

abbrev outer (p : Yarn α Unit) (x : Yarn α I) : Yarn α (Plus I) :=
  (p.reaxis Plus.fresh).times (x.reaxis Plus.old)

end Yarn

namespace Net
open Log

variable {b : Budget α}

/-- Yarn with walking action. This need not preserve the washing:
we use that morphisms in the net category encode compatibility
with the walk, independently of the need to lift certain slots. -/
structure Fabric (N : Net b) (I : Type) extends Yarn (α × ℕ) I where
  actor (e : N.Link) (i : e.tgt.index × ℕ) :
    Brush ∅ (word (e.tgt.rr i)) (word (e.tgt.rr i))

variable {N : Net b}

namespace Fabric

abbrev pattern (x : N.Fabric I) : N.Pattern I := ⟨x.word,x.actor⟩

abbrev here (x : N.Fabric I) (i : N.Pt) : Yarn (i.index × ℕ) I :=
  x.pull i.rr

abbrev constant (y : Yarn (α × ℕ) I) : N.Fabric I :=
  ⟨y, fun _ _ => .id _ _⟩

def times (x y : N.Fabric I) : N.Fabric I :=
  ⟨x.toYarn.times y.toYarn, fun e i => (x.actor e i).tensor (y.actor e i)⟩

def reaxis (x : N.Fabric I) (e : I ↪ J) : N.Fabric J :=
  ⟨x.toYarn.reaxis e, fun l i => (x.actor l i).reaxis e (Set.mapsTo_empty _ _)⟩


abbrev outer (p : N.Fabric Unit) (x : N.Fabric I) : N.Fabric (Plus I) :=
  (p.reaxis Plus.fresh).times (x.reaxis Plus.old)

@[simp]
lemma yarn_times (x y : N.Fabric I) :
    (x.times y).toYarn = x.toYarn.times y.toYarn := rfl

@[simp]
lemma yarn_reaxis (x : N.Fabric I) (e : I ↪ J) :
    (x.reaxis e).toYarn = x.toYarn.reaxis e := rfl

end Fabric
end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
