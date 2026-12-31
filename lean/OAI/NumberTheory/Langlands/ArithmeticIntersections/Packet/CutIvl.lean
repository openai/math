module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRel

/-!
# Intervals and graphs

An interval of cuts is used as a subquotient. A subobject is represented
by its preimage (a cut). A morphism is represented by a relation between
numerators, saturated under denominators (again a cut).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Interval of cuts (think of hi modulo lo). -/
@[ext]
structure Ivl (S : PP Mat) where
  lo : Cut S
  hi : Cut S
  le : lo ≤ hi

open Pt

variable {S : PP Mat} {a b : Mat} {I J : Ivl S} {X Y R : Cut S}

namespace Ivl

/-- Interval membership. -/
def Has (I : Ivl S) (X : Cut S) : Prop := I.lo ≤ X ∧ X ≤ I.hi

@[simp] theorem has_lo (I : Ivl S) : I.Has I.lo := ⟨le_rfl, I.le⟩

@[simp] theorem has_hi (I : Ivl S) : I.Has I.hi := ⟨I.le, le_rfl⟩

theorem Has.sup (hx : I.Has X) (hy : I.Has Y) : I.Has (X ⊔ Y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

theorem Has.inf (hx : I.Has X) (hy : I.Has Y) : I.Has (X ⊓ Y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

/-- Clamp to be within interval. -/
def clamp (I : Ivl S) (X : Cut S) : Cut S := X ⊓ I.hi ⊔ I.lo

@[simp] theorem has_clamp (I : Ivl S) (X) : I.Has (I.clamp X) :=
  ⟨le_sup_right, sup_le inf_le_right I.le⟩

theorem Has.clamp_eq (hx : I.Has X) : I.clamp X = X := by
  rw [clamp, inf_eq_left.mpr hx.2, sup_eq_left.mpr hx.1]

theorem clamp_mono (I : Ivl S) : Monotone I.clamp :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

/-- Subinterval keeping denominator. -/
def sub (I : Ivl S) (X : Cut S) : Ivl S :=
  ⟨I.lo, I.clamp X, (I.has_clamp X).1⟩

/-- Quotient by subobject. -/
def quot (I : Ivl S) (X : Cut S) : Ivl S :=
  ⟨I.clamp X, I.hi, (I.has_clamp X).2⟩

@[simp] theorem sub_lo (I : Ivl S) (X) : (I.sub X).lo = I.lo := rfl
@[simp] theorem sub_hi (I : Ivl S) (X) : (I.sub X).hi = I.clamp X := rfl

@[simp] theorem quot_lo (I : Ivl S) (X) : (I.quot X).lo = I.clamp X := rfl
@[simp] theorem quot_hi (I : Ivl S) (X) : (I.quot X).hi = I.hi := rfl

/-- Direct sum. -/
def prod (I J : Ivl S) : Ivl S :=
  ⟨I.lo.prod J.lo, I.hi.prod J.hi, Cut.prod_mono I.le J.le⟩

@[simp] theorem prod_lo (I J : Ivl S) : (I.prod J).lo = I.lo.prod J.lo := rfl
@[simp] theorem prod_hi (I J : Ivl S) : (I.prod J).hi = I.hi.prod J.hi := rfl

theorem Has.prod (hx : I.Has X) (hy : J.Has Y) :
    (I.prod J).Has (X.prod Y) :=
  ⟨Cut.prod_mono hx.1 hy.1, Cut.prod_mono hx.2 hy.2⟩

def Bare (I : Ivl S) : Prop := I.hi.Bare

def In (I : Ivl S) (s : Set Key) : Prop := I.hi.In s

/-- Cut as interval with bottom denominator. -/
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.ivl (X : Cut S) : Ivl S := ⟨⊥, X, bot_le⟩

@[simp] theorem ivl_lo (X : Cut S) : X.ivl.lo = ⊥ := rfl
@[simp] theorem ivl_hi (X : Cut S) : X.ivl.hi = X := rfl

instance : Inhabited (Ivl S) := ⟨Cut.ivl ⊥⟩

open Cut

theorem mem_preident (I : Ivl S) (p : Pt S) :
    p ∈ I.hi.diag ⊔ I.lo.prod I.lo ↔ p.fst ∈ I.hi ∧ p.fst - p.snd ∈ I.lo := by
  constructor
  · rintro ⟨q, hq, z, ⟨hx, hy⟩, rfl⟩
    obtain ⟨h, he⟩ := mem_diag.mp hq
    rw [fst_add, snd_add, ← he, add_sub_add_left_eq_sub]
    exact ⟨add_mem h (I.le hx), sub_mem hx hy⟩
  · rintro ⟨hx, h⟩
    refine ⟨pair p.fst p.fst, ⟨hx, rfl⟩, pair 0 (p.snd - p.fst), ⟨zero_mem _, ?_⟩, ?_⟩
    · rw [snd_pair, ← neg_sub]; exact neg_mem h
    · simp

/-- Identity relation on the interval. -/
def ident (I : Ivl S) : Cut S :=
  of (fun p => p.fst ∈ I.hi ∧ p.fst - p.snd ∈ I.lo) (by
    obtain ⟨a, e, q, he⟩ := (I.hi.diag ⊔ I.lo.prod I.lo).exists_place
    exact valid_of_place e q (fun p => by rw [← he, mem_preident]))

@[simp] theorem mem_ident {p : Pt S} :
    p ∈ I.ident ↔ p.fst ∈ I.hi ∧ p.fst - p.snd ∈ I.lo := Iff.rfl

theorem pair_mem_ident {x y : Pt S} :
    pair x y ∈ I.ident ↔ x ∈ I.hi ∧ x - y ∈ I.lo := Iff.rfl

theorem ident_eq (I : Ivl S) :
    I.ident = I.hi.diag ⊔ I.lo.prod I.lo :=
  (Cut.ext (mem_preident I)).symm

/-- Zero morphism. -/
def zero (I J : Ivl S) : Cut S := I.hi.prod J.lo

/-- Typed box as interval. -/
def place (e : Frame a) (A : S.Box a) : Ivl S :=
  ⟨Cut.place e A.lo, Cut.place e A.hi, place_le_place.mpr A.le⟩

@[simp] theorem place_lo (e : Frame a) (A : S.Box a) :
    (place e A).lo = Cut.place e A.lo := rfl

@[simp] theorem place_hi (e : Frame a) (A : S.Box a) :
    (place e A).hi = Cut.place e A.hi := rfl

end Ivl

namespace Cut

/-- Well-formed relation between intervals. -/
def Rel (R : Cut S) (I J : Ivl S) : Prop := (I.prod J).Has R

theorem rel_def :
    R.Rel I J ↔ I.lo.prod J.lo ≤ R ∧ R ≤ I.hi.prod J.hi := Iff.rfl

/-- A morphism. -/
structure Hom (R : Cut S) (I J : Ivl S) : Prop where
  rel : R.Rel I J
  dom : R.dom = I.hi
  mulVal : R.mulVal = J.lo

/-- Isomorphism. -/
structure Iso (R : Cut S) (I J : Ivl S) : Prop where
  hom : R.Hom I J
  rev_hom : R.rev.Hom J I

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
