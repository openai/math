module

public import OAI.NumberTheory.BSD.C05.Flags.Basic

/-! Image grading under map of lattices. -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Grading

variable {L M : Type*} [RankLat L] [RankLat M]
variable (g : Grading L) {f : L → M}

-- Semireducible wrappers keep the endpoint interval instance available
-- while allowing the index type (and its instances) to compute.
def imageLo {c} (_h : Push c f) (i : g.I) := f (g.lo i)
def imageHi {c} (_h : Push c f) (i : g.I) := f (g.hi i)

instance {c} (h : Push c f) (i : g.I) :
    Fact (g.imageLo h i ≤ g.imageHi h i) := ⟨h.mono (g.le i)⟩

/-- Image grading, same index type. Endpoint formulas are semireducible;
avoid unfolding ambient endpoints under `Cell` (instance search relies on
the shape of these endpoints). -/
abbrev image {c} (h : Push c f) : Grading M where
  I := g.I
  lo := g.imageLo h
  hi := g.imageHi h
  le i := h.mono (g.le i)
  before hij := h.mono (g.before hij)
  tele ψ := by simpa only [imageLo, imageHi, h.top, h.bot] using g.tele (fun x => ψ (f x))

section Maps
variable {c} (h : Push c f)

lemma image_lo (i : g.I) : (g.image h).lo i = f (g.lo i) := rfl

lemma image_hi (i : g.I) : (g.image h).hi i = f (g.hi i) := rfl

/-- Map of steps. -/
abbrev partImage (i : g.I) (x : g.Cell i) : (g.image h).Cell i :=
  ⟨f x.1, h.mono x.2.1, h.mono x.2.2⟩

/-- Map on the graded lattice. -/
def pieces (x : g.Gr) : (g.image h).Gr :=
  WProd.mk fun i => g.partImage h i (x i)

lemma pieces_apply (x : g.Gr) (i : g.I) : g.pieces h x i = g.partImage h i (x i) := rfl

end Maps

variable {c} (h : Embed c f)

lemma partImage_embed (i : g.I) : Embed c (g.partImage h.toPush i) where
  nonneg := h.nonneg
  top := rfl
  mono := fun _ _ le => h.mono le
  len_eq x := by
    change len (f x.1) - len (f (g.lo i)) = c * (len x.1 - len (g.lo i))
    rw [h.len_eq, h.len_eq, mul_sub]
  inf _ _ := Subtype.ext (h.inf _ _)

lemma pieces_embed : Embed c (g.pieces h.toPush) where
  nonneg := h.nonneg
  top := rfl
  mono := fun _ _ le i => h.mono (le i)
  len_eq x := by
    rw [WProd.len_eq, WProd.len_eq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [g.pieces_apply, (g.partImage_embed h i).len_eq, mul_left_comm]
  inf x y := by
    ext i
    exact h.inf _ _

lemma pieces_grade (x) :
    g.pieces h.toPush (g.grade x) = (g.image h.toPush).grade (f x) := by
  ext i
  change f (g.lo i ⊔ g.hi i ⊓ x) = _
  rw [h.sup, h.inf]
  rfl

end OAI.NumberTheory.BSD.Grading
