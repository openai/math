module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Category
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Retracts and sums. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Log

universe u v
variable {I : Type u} {R : I → Type v} [∀ i, Ring (R i)] {C : Control R}

namespace Proj
variable (X : Proj C)

/-- Ambient free object. -/
abbrev ambient : Proj C := free C X.n X.size

def inclusionRep : Rep X X.ambient :=
  ⟨X.e, X.good, X.idem', .of_eq X.size X.size (MF.one_mul _)⟩
def projectionRep : Rep X.ambient X :=
  ⟨X.e, X.good, .of_eq X.size X.size (MF.mul_one _), X.idem'⟩
def inclusion : X ⟶ X.ambient := X.inclusionRep.arrow
def projection : X.ambient ⟶ X := X.projectionRep.arrow

@[reassoc (attr := simp)] theorem inclusion_projection :
    X.inclusion ≫ X.projection = 𝟙 X := by
  rw [inclusion, projection, Rep.arrow_comp_arrow, id_eq]
  exact (Rep.arrow_eq_iff ..).mpr X.idem'

@[simp] theorem mat_inclusion [C.Exact] : X.inclusion.mat = X.e :=
  X.inclusionRep.mat_arrow
@[simp] theorem mat_projection [C.Exact] : X.projection.mat = X.e :=
  X.projectionRep.mat_arrow

variable {X}

instance : IsIdempotentComplete (Proj C) where
  idempotents_split X f := by
    induction f using Hom.induction with
    | _ a =>
      rw [Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
      intro h
      let Y : Proj C := ⟨X.n, a.mat, a.good, h⟩
      let i : Rep Y X := ⟨a.mat,a.good,h,a.left⟩
      let p : Rep X Y := ⟨a.mat,a.good,a.right,h⟩
      refine ⟨Y, i.arrow, p.arrow, ?_, ?_⟩
      · rw [Rep.arrow_comp_arrow, id_eq]
        exact (Rep.arrow_eq_iff ..).mpr h
      · rw [Rep.arrow_comp_arrow]
        exact (Rep.arrow_eq_iff ..).mpr h

end Proj

section

variable {m n k : I → Shape}

namespace MF

variable (R) in
/-- Coordinate pullback. -/
def select (f : (i : I) → m i → n i) : MF R m n :=
  fun i => Matrix.of fun x y => if f i x = y then 1 else 0

variable (R) in
/-- Coordinate pushforward. -/
def insert (f : (i : I) → m i → n i) : MF R n m :=
  fun i => Matrix.of fun y x => if f i x = y then 1 else 0

variable (f : (i : I) → m i → n i)
@[simp] theorem select_apply (i x y) :
    select (R := R) f i x y = if f i x = y then 1 else 0 := rfl
@[simp] theorem insert_apply (i y x) :
    insert (R := R) f i y x = if f i x = y then 1 else 0 := rfl
theorem select_mul_apply (b : MF R n k) (i x y) :
    (select R f * b) i x y = b i (f i x) y := by
  simp [Matrix.mul_apply]
theorem mul_insert_apply (a : MF R k n) (i x y) :
    (a * insert R f) i x y = a i x (f i y) := by
  simp [Matrix.mul_apply]

theorem select_insert_inj (h : ∀ i, Function.Injective (f i)) :
    select R f * insert R f = 1 := by
  ext i x y
  rw [select_mul_apply, insert_apply, one_apply, Matrix.one_apply]
  simp [h i |>.eq_iff, eq_comm]

end MF

namespace Bounds

theorem good_select (B : Bounds R) (hm : B.Size m) (hn : B.Size n) (f : (i : I) → m i → n i) :
    B.Good (MF.select R f) :=
  B.good_bit hm hn (by intros; rw [MF.select_apply]; split <;> simp)

theorem good_insert (B : Bounds R) (hm : B.Size m) (hn : B.Size n) (f : (i : I) → m i → n i) :
    B.Good (MF.insert R f) :=
  B.good_bit hn hm (by intros; rw [MF.insert_apply]; split <;> simp)

end Bounds
end

/-! Binary sum from two pairs of coordinate maps. More generally, compatible
sections/retractions giving the identities on the two inputs suffice to
produce a biproduct presented by their embedded direct sum. -/

namespace Proj
variable {X Y : Proj C} {m : I → Shape}

/-- Inclusion and projection of an ambient shape. -/
structure Slot (X : Proj C) (m : I → Shape) where
  i : MF R m X.n
  p : MF R X.n m
  gi : C.Good i
  gp : C.Good p
  split : p*i = 1

namespace Slot

variable (s : Slot X m) (t : Slot Y m)

def endo : MF R m m := s.i*(X.e*s.p)
theorem good_endo : C.Good s.endo := s.gi.mul (X.good.mul s.gp)
theorem endo_i : s.endo * s.i = s.i * X.e := by
  simp [endo, MF.mul_assoc, s.split]
theorem p_endo : s.p * s.endo = X.e * s.p := by
  simp [endo, ← MF.mul_assoc, s.split]
theorem endo_idem : C.Rel (s.endo * s.endo) s.endo := by
  rw [show s.endo*s.endo = s.i * ((X.e * X.e)*s.p) by
        simp [endo, MF.mul_assoc]
        rw [← MF.mul_assoc s.p s.i, s.split]
        simp]
  exact (X.idem'.mul_right s.gp).mul_left s.gi

theorem endo_i_zero (h : s.p * t.i = 0) : s.endo * t.i = 0 := by
  simp [endo, MF.mul_assoc, h]
theorem p_endo_zero (h : s.p * t.i = 0) : s.p * t.endo = 0 := by
  simp [endo, ← MF.mul_assoc, h]
theorem endo_endo_zero (h : s.p * t.i = 0) : s.endo * t.endo = 0 :=
  (MF.mul_assoc ..).symm.trans (by rw [s.endo_i_zero t h]; simp)

section
variable {Z : Proj C}

/-- Inclusion and projection of a compatible slot. -/
def incl (s : Slot X Z.n) (h : Z.e * s.i = s.i * X.e) : Rep X Z where
  mat := s.i * X.e
  good := s.gi.mul X.good
  right := by rw [MF.mul_assoc]; exact X.idem'.mul_left s.gi
  left := by
    rw [← MF.mul_assoc, h, MF.mul_assoc]
    exact X.idem'.mul_left s.gi

def proj (s : Slot X Z.n) (h : s.p * Z.e = X.e * s.p) : Rep Z X where
  mat := X.e * s.p
  good := X.good.mul s.gp
  right := by
    rw [MF.mul_assoc, h, ← MF.mul_assoc]
    exact X.idem'.mul_right s.gp
  left := by rw [← MF.mul_assoc]; exact X.idem'.mul_right s.gp

theorem incl_proj (s : Slot X Z.n) (hi hp) :
    (s.incl hi).arrow ≫ (s.proj hp).arrow = 𝟙 X := by
  rw [Rep.arrow_comp_arrow, id_eq, Rep.arrow_eq_iff]
  change C.Rel (X.e * s.p * (s.i * X.e)) X.e
  rw [MF.mul_assoc, ← MF.mul_assoc s.p, s.split, MF.one_mul]
  exact X.idem'

theorem incl_proj_zero (s : Slot X Z.n) (t : Slot Y Z.n) (hi hp)
    (h : t.p * s.i = 0) : (s.incl hi).arrow ≫ (t.proj hp).arrow = 0 := by
  rw [Rep.arrow_comp_arrow, zero_eq, Rep.arrow_eq_iff]
  change C.Rel (Y.e * t.p * (s.i * X.e)) 0
  rw [MF.mul_assoc, ← MF.mul_assoc t.p, h]
  exact .of_eq Y.size X.size (by simp)

theorem proj_incl (s : Slot X Z.n) (hi hp) :
    C.Rel ((s.proj hp).comp (s.incl hi)).mat s.endo := by
  change C.Rel (s.i * X.e * (X.e * s.p)) _
  rw [MF.mul_assoc, ← MF.mul_assoc X.e]
  exact (X.idem'.mul_right s.gp).mul_left s.gi

end

def ofInjection (X : Proj C) (hm : C.Size m)
    (f : (i:I) → X.n i → m i) (h : ∀ i, Function.Injective (f i)) : Slot X m where
  i := MF.insert R f
  p := MF.select R f
  gi := C.good_insert X.size hm f
  gp := C.good_select X.size hm f
  split := MF.select_insert_inj _ h

end Slot

variable (X Y)

def lslot : Slot X (X.n+Y.n) :=
  .ofInjection X (C.size_add X.size Y.size) (fun _ => Sum.inl) (fun _ _ _ h => Sum.inl.inj h)
def rslot : Slot Y (X.n+Y.n) :=
  .ofInjection Y (C.size_add X.size Y.size) (fun _ => Sum.inr) (fun _ _ _ h => Sum.inr.inj h)

theorem lr : (lslot X Y).p * (rslot X Y).i = 0 := by
  ext i x y
  simp only [lslot, rslot, Slot.ofInjection, MF.select_mul_apply, MF.insert_apply, MF.zero_apply,
    Matrix.zero_apply]
  exact _root_.ite_eq_right (by intro h; cases h)
theorem rl : (rslot X Y).p * (lslot X Y).i = 0 := by
  ext i x y
  simp only [lslot, rslot, Slot.ofInjection, MF.select_mul_apply, MF.insert_apply, MF.zero_apply,
    Matrix.zero_apply]
  exact _root_.ite_eq_right (by intro h; cases h)

/-- Explicit direct sum: projector is the sum of the two embedded projectors. -/
@[instance_reducible] def plus : Proj C where
  n := X.n + Y.n
  e := (lslot X Y).endo + (rslot X Y).endo
  good := (lslot X Y).good_endo.add (rslot X Y).good_endo
  idem := by
    rw [MF.add_mul, MF.mul_add, MF.mul_add, Slot.endo_endo_zero _ _ (lr X Y),
      Slot.endo_endo_zero _ _ (rl X Y), add_zero, zero_add]
    exact (lslot X Y).endo_idem.add (rslot X Y).endo_idem

section

def inlRep : Rep X (plus X Y) :=
  (lslot X Y).incl (by
    dsimp only [plus]
    rw [MF.add_mul, Slot.endo_i, Slot.endo_i_zero _ _ (rl X Y), add_zero])
def inrRep : Rep Y (plus X Y) :=
  (rslot X Y).incl (by
    dsimp only [plus]
    rw [MF.add_mul, Slot.endo_i, Slot.endo_i_zero _ _ (lr X Y), zero_add])
def fstRep : Rep (plus X Y) X :=
  (lslot X Y).proj (by
    dsimp only [plus]
    rw [MF.mul_add, Slot.p_endo, Slot.p_endo_zero _ _ (lr X Y), add_zero])
def sndRep : Rep (plus X Y) Y :=
  (rslot X Y).proj (by
    dsimp only [plus]
    rw [MF.mul_add, Slot.p_endo, Slot.p_endo_zero _ _ (rl X Y), zero_add])

def bicone : BinaryBicone X Y where
  pt := plus X Y
  fst := (fstRep X Y).arrow
  snd := (sndRep X Y).arrow
  inl := (inlRep X Y).arrow
  inr := (inrRep X Y).arrow
  inl_fst := Slot.incl_proj ..
  inl_snd := Slot.incl_proj_zero _ _ _ _ (rl X Y)
  inr_fst := Slot.incl_proj_zero _ _ _ _ (lr X Y)
  inr_snd := Slot.incl_proj ..

theorem total :
    (fstRep X Y).arrow ≫ (inlRep X Y).arrow +
    (sndRep X Y).arrow ≫ (inrRep X Y).arrow = 𝟙 (plus X Y) := by
  rw [Rep.arrow_comp_arrow, Rep.arrow_comp_arrow, Rep.arrow_add_arrow, id_eq, Rep.arrow_eq_iff]
  exact (Slot.proj_incl _ _ _).add (Slot.proj_incl _ _ _)

end


def plusIsBilimit : (bicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (total X Y)

def null (C : Control R) : Proj C := free C 0 C.size_zero

theorem null_isZero (C : Control R) : IsZero (null C) := by
  rw [IsZero.iff_id_eq_zero]
  apply Hom.ext
  ext i x
  exact Empty.elim x

instance : HasFiniteBiproducts (Proj C) := by
  let : HasBinaryBiproducts (Proj C) :=
    ⟨fun X Y => hasBinaryBiproduct_of_total (bicone X Y) (total X Y)⟩
  let : HasZeroObject (Proj C) := ⟨null C, null_isZero C⟩
  let : HasFiniteProducts (Proj C) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Proj
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
