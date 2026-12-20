module
public import OAI.NumberTheory.BSD.AG.Space.Open
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Line bundles in pointwise AG

A `Line X` is a framed line bundle. At each test point a trivialization
of the fiber is implicit, not necessarily related to any other point's
trivialization. Thus raw sections are elements of `Val X`, the ring of
all scalar-valued functions on points. The regularity structure is given
by choosing a frame near each point (transition functions regular).
Equality of `Line X` remembers this choice. Use isomorphisms (nowhere
vanishing sections of a difference) as appropriate.

This works even for non-locally-affine spaces. The definition gives strict
ring operations on sections of different bundles; watch out that a
relationship such as a cube identity may require a nontrivial isomorphism.

Vector bundles defined in the next file are analogous.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AG
open Filter Topology
noncomputable section

/-- Line with a chosen local frame near each point, whose values outside
that neighborhood are irrelevant to regularity of sections.
We ask the transition to be regular both ways. -/
structure Line (X : Space) where
  frame (p : Point X) : (Val X)ˣ
  coherence (p : Point X) : ∀ᶠ q in 𝓝 p,
    RegAt q (((frame q)⁻¹).val * (frame p).val) ∧ RegAt q (((frame p)⁻¹).val * (frame q).val)

namespace Line
variable {X Y Z : Space}

@[ext] theorem ext {L M : Line X} (h : ∀ p, L.frame p = M.frame p) : L = M := by
  cases L; cases M
  congr; exact funext h

/-- Regularity of a section near a point; computed in the chosen frame. -/
def RegAt (L : Line X) (p : Point X) (s : Val X) : Prop :=
  AG.RegAt p (((L.frame p)⁻¹).val * s)

/-- A global section, as a predicate. -/
def Section (L : Line X) (s : Val X) : Prop := ∀ p, L.RegAt p s

variable {L M : Line X} {p : Point X} {s t : Val X}

theorem RegAt.congr (h : L.RegAt p s) (h' : ∀ᶠ q in 𝓝 p, s q.x = t q.x) :
    L.RegAt p t :=
  AG.RegAt.congr h <| h'.mono fun q hq => by simp only [Val.mul_apply, hq]

theorem RegAt.eventually (h : L.RegAt p s) : ∀ᶠ q in 𝓝 p, L.RegAt q s := by
  filter_upwards [AG.RegAt.eventually h, L.coherence p] with q hq htr
  have := htr.1.mul hq
  rw [mul_assoc, ← mul_assoc (L.frame p).val, Units.mul_inv, one_mul] at this
  exact this

theorem regAt_frame (L : Line X) (p : Point X) : L.RegAt p (L.frame p) :=
  (L.coherence p).self_of_nhds.1

/-! ## Group of lines -/

instance : Zero (Line X) :=
  ⟨⟨fun _ => 1, fun _ => Eventually.of_forall fun _ =>
    ⟨by simpa using AG.RegAt.one, by simpa using AG.RegAt.one⟩⟩⟩

instance : Add (Line X) where
  add L M :=
    ⟨fun p => L.frame p * M.frame p, fun p => by
      filter_upwards [L.coherence p, M.coherence p] with q hl hm
      simp only [mul_inv, Units.val_mul]
      rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (L.frame q).val]
      exact ⟨hl.1.mul hm.1, hl.2.mul hm.2⟩⟩

instance : Neg (Line X) where
  neg L :=
    ⟨fun p => (L.frame p)⁻¹, fun p => by
      filter_upwards [L.coherence p] with q hl
      simp only [inv_inv]
      exact ⟨by rw [mul_comm]; exact hl.2, by rw [mul_comm]; exact hl.1⟩⟩

@[simp] theorem zero_frame (p : Point X) : (0 : Line X).frame p = 1 := rfl
@[simp] theorem add_frame (L M : Line X) (p) : (L + M).frame p = L.frame p * M.frame p := rfl
@[simp] theorem neg_frame (L : Line X) (p) : (-L).frame p = (L.frame p)⁻¹ := rfl

instance : AddCommGroup (Line X) where
  zero_add L := ext fun p => one_mul (L.frame p)
  add_zero L := ext fun p => mul_one (L.frame p)
  add_assoc L M N := ext fun p => mul_assoc (L.frame p) (M.frame p) (N.frame p)
  add_comm L M := ext fun p => mul_comm (L.frame p) (M.frame p)
  neg_add_cancel L := ext fun p => inv_mul_cancel (L.frame p)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_frame (L M : Line X) (p) :
    (L - M).frame p = L.frame p / M.frame p := by
  rw [sub_eq_add_neg, add_frame, neg_frame, div_eq_mul_inv]

@[simp] theorem nsmul_frame (L : Line X) (n : ℕ) (p) :
    (n • L).frame p = L.frame p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_frame, ih, pow_succ]

/-! ## Section arithmetic -/

@[simp] theorem zero_regAt_iff : (0 : Line X).RegAt p s ↔ AG.RegAt p s := by
  simp [RegAt]

@[simp] theorem zero_section_iff : (0 : Line X).Section s ↔ Reg s := by
  simp only [Section, reg_iff_regAt, zero_regAt_iff]

theorem RegAt.one : (0 : Line X).RegAt p 1 := zero_regAt_iff.mpr AG.RegAt.one
theorem Section.one : (0 : Line X).Section 1 := fun _ => RegAt.one

@[simp] theorem regAt_zero (L : Line X) (p) : L.RegAt p 0 := by
  rw [RegAt, mul_zero]; exact AG.RegAt.zero
@[simp] theorem section_zero (L : Line X) : L.Section 0 := L.regAt_zero

theorem RegAt.add (h : L.RegAt p s) (k : L.RegAt p t) : L.RegAt p (s + t) := by
  rw [Line.RegAt, mul_add]; exact AG.RegAt.add h k
theorem Section.add (h : L.Section s) (k : L.Section t) : L.Section (s + t) :=
  fun _ => (h _).add (k _)

theorem RegAt.neg (h : L.RegAt p s) : L.RegAt p (-s) := by
  rw [Line.RegAt, mul_neg]; exact AG.RegAt.neg h
theorem Section.neg (h : L.Section s) : L.Section (-s) := fun _ => (h _).neg

theorem RegAt.sub (h : L.RegAt p s) (k : L.RegAt p t) : L.RegAt p (s - t) := by
  rw [sub_eq_add_neg]; exact h.add k.neg
theorem Section.sub (h : L.Section s) (k : L.Section t) : L.Section (s - t) := fun _ => (h _).sub (k _)

theorem RegAt.mul (h : L.RegAt p s) (k : M.RegAt p t) : (L + M).RegAt p (s * t) := by
  rw [Line.RegAt, add_frame, mul_inv, Units.val_mul, mul_mul_mul_comm]
  exact AG.RegAt.mul h k
theorem Section.mul (h : L.Section s) (k : M.Section t) : (L + M).Section (s * t) :=
  fun _ => (h _).mul (k _)

theorem RegAt.pow (h : L.RegAt p s) (n : ℕ) : (n • L).RegAt p (s ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
theorem Section.pow (h : L.Section s) (n : ℕ) : (n • L).Section (s ^ n) :=
  fun _ => (h _).pow n

theorem RegAt.osmul (h : L.RegAt p s) (a : O X) : L.RegAt p (a • s) := by
  rw [Algebra.smul_def, O.algebraMap_apply]
  simpa only [zero_add] using (zero_regAt_iff.mpr (a.reg.regAt p)).mul h
theorem Section.osmul (h : L.Section s) (a : O X) : L.Section (a • s) :=
  fun _ => (h _).osmul a

/-! ## Modules -/

/-- Global sections as a submodule of raw sections. -/
def sections (L : Line X) : Submodule (O X) (Val X) where
  carrier := {s | L.Section s}
  zero_mem' := L.section_zero
  add_mem' := Section.add
  smul_mem' a _ h := Section.osmul h a

theorem mem_sections : s ∈ L.sections ↔ L.Section s := Iff.rfl

/-- Type of global sections. -/
abbrev Γ (L : Line X) : Type 1 := L.sections

theorem Γ.isSection (u : L.Γ) : L.Section u.val := u.property

section base
variable {A : Type} [CommRing A] [Over A X]

theorem RegAt.smul (h : L.RegAt p s) (a : A) : L.RegAt p (a • s) :=
  h.osmul (algebraMap A (O X) a)
theorem Section.smul (h : L.Section s) (a : A) : L.Section (a • s) :=
  fun _ => (h _).smul a
end base

/-! ## Pullback -/

/-- Strict pullback. For `map_*` lemmas see `pullHom`. -/
@[implicit_reducible] def pull (L : Line X) (f : Hom Y X) : Line Y where
  frame p := Units.map f.val.toMonoidHom (L.frame (f.point p))
  coherence p := by
    filter_upwards [f.continuous_point.continuousAt.eventually (L.coherence (f.point p))] with q h
    constructor
    · have := h.1.pull
      rw [map_mul] at this
      exact this
    · have := h.2.pull
      rw [map_mul] at this
      exact this

def pullHom (f : Hom Y X) : Line X →+ Line Y where
  toFun L := pull L f
  map_zero' := ext fun _ => map_one (Units.map f.val.toMonoidHom)
  map_add' L M := ext fun _ => map_mul (Units.map f.val.toMonoidHom) (L.frame _) (M.frame _)


theorem pull_frame (L : Line X) (f : Hom Y X) (p : Point Y) :
    (L.pull f).frame p = Units.map f.val.toMonoidHom (L.frame (f.point p)) := rfl

@[simp] theorem pull_id (L : Line X) : L.pull (.id X) = L := rfl

theorem pull_comp (L : Line X) (f : Hom Y X) (g : Hom Z Y) :
    L.pull (f.comp g) = (L.pull f).pull g := rfl

section
variable (L M) (f : Hom Y X)

@[simp] theorem zero_pull : (0 : Line X).pull f = 0 := (pullHom f).map_zero
@[simp] theorem add_pull : (L + M).pull f = L.pull f + M.pull f := (pullHom f).map_add ..
@[simp] theorem neg_pull : (-L).pull f = -(L.pull f) := map_neg (pullHom f) _
@[simp] theorem sub_pull : (L - M).pull f = L.pull f - M.pull f := map_sub (pullHom f) ..
@[simp] theorem nsmul_pull (n : ℕ) : (n • L).pull f = n • L.pull f := map_nsmul (pullHom f) ..
@[simp] theorem zsmul_pull (n : ℤ) : (n • L).pull f = n • L.pull f := map_zsmul (pullHom f) ..
end

theorem RegAt.pull {q : Point Y} {f : Hom Y X} (h : L.RegAt (f.point q) s) :
    (L.pull f).RegAt q (f.val s) := by
  have := AG.RegAt.pull h
  rw [map_mul] at this
  exact this

theorem Section.pull (h : L.Section s) (f : Hom Y X) :
    (L.pull f).Section (f.val s) := fun _ => (h _).pull

/-! ## Isomorphisms -/

/-- Isomorphism as nowhere-vanishing section of difference. -/
structure Iso (L M : Line X) where
  unit : (Val X)ˣ
  isSection' : (M - L).Section unit.val

namespace Iso

def val (e : L.Iso M) : Val X := e.unit.val

theorem isSection (e : L.Iso M) : (M - L).Section e.val := e.isSection'

@[simp] theorem unit_val (e : L.Iso M) : e.unit.val = e.val := rfl


@[ext] theorem ext {e d : L.Iso M} (h : e.val = d.val) : e = d := by
  have hu : e.unit = d.unit := Units.ext h
  cases e; cases d; cases hu; rfl

theorem transport (e : L.Iso M) (h : L.Section s) : M.Section (e.val * s) := by
  have := e.isSection.mul h
  rw [sub_add_cancel] at this
  exact this

def refl (L : Line X) : L.Iso L :=
  ⟨1, by rw [sub_self]; exact Section.one⟩

def trans {N : Line X} (e : L.Iso M) (d : M.Iso N) : L.Iso N :=
  ⟨d.unit * e.unit, by
    have := d.isSection.mul e.isSection
    rw [sub_add_sub_cancel] at this
    exact this⟩

@[simp] theorem refl_val (L : Line X) : (refl L).val = 1 := rfl
@[simp] theorem trans_val {N : Line X} (e : L.Iso M) (d : M.Iso N) :
    (e.trans d).val = d.val * e.val := rfl

def pull (e : L.Iso M) (f : Hom Y X) : (L.pull f).Iso (M.pull f) :=
  ⟨Units.map f.val.toMonoidHom e.unit, by
    have := e.isSection.pull f
    rw [sub_pull] at this
    exact this⟩

@[simp] theorem pull_val (e : L.Iso M) (f : Hom Y X) :
    (e.pull f).val = f.val e.val := rfl

end Iso

/-! ## Units -/

theorem val_inv_unit (u : (Val X)ˣ) : u.val.inv = (u⁻¹).val :=
  Val.ext _ _ fun x => Ring.inverse_unit (Units.map (Val.eval x).toMonoidHom u)

theorem isUnit_normalize (u : (Val X)ˣ) :
    IsUnit ((u.val * s) p.x) ↔ IsUnit (s p.x) := by
  rw [Val.mul_apply, IsUnit.mul_iff]
  exact and_iff_right (u.isUnit.map (Val.eval p.x))

theorem RegAt.eventually_unit (h : L.RegAt p s) (hu : IsUnit (s p.x)) :
    ∀ᶠ q in 𝓝 p, IsUnit (s q.x) := by
  simpa only [isUnit_normalize] using AG.RegAt.eventually_unit h ((isUnit_normalize _).mpr hu)

theorem RegAt.inv (h : L.RegAt p s) (hu : IsUnit (s p.x)) : (-L).RegAt p s.inv := by
  have := AG.RegAt.inv h ((isUnit_normalize _).mpr hu)
  have e (u : (Val X)ˣ) : (u.val * s).inv = u.val.inv * s.inv :=
    Val.ext _ _ fun x =>
      (Ring.inverse_mul (.inl (u.isUnit.map (Val.eval x)))).trans (mul_comm ..)
  rw [e, val_inv_unit] at this
  exact this

theorem Section.inv (h : L.Section s) (hu : ∀ p : Point X, IsUnit (s p.x)) :
    (-L).Section s.inv := fun _ => (h _).inv (hu _)

theorem Section.inv_unit {u : (Val X)ˣ} (h : L.Section u.val) : (-L).Section (u⁻¹).val := by
  simpa only [val_inv_unit] using h.inv fun p => u.isUnit.map (Val.eval p.x)

namespace Iso

def symm (e : L.Iso M) : M.Iso L :=
  ⟨e.unit⁻¹, by simpa only [neg_sub] using e.isSection'.inv_unit⟩

theorem symm_val (e : L.Iso M) : e.symm.val = e.val.inv :=
  (val_inv_unit e.unit).symm

@[simp] theorem val_symm_mul (e : L.Iso M) : e.symm.val * e.val = 1 := e.unit.inv_mul
@[simp] theorem val_mul_symm (e : L.Iso M) : e.val * e.symm.val = 1 := e.unit.mul_inv

@[simp] theorem symm_symm (e : L.Iso M) : e.symm.symm = e := rfl

@[simp] theorem trans_symm (e : L.Iso M) : e.trans e.symm = refl L :=
  ext e.val_symm_mul

@[simp] theorem symm_trans (e : L.Iso M) : e.symm.trans e = refl M :=
  ext e.val_mul_symm

theorem isUnit (e : L.Iso M) : IsUnit e.val := e.unit.isUnit

def mk' (s : Val X) (h : (M - L).Section s) (hu : ∀ p : Point X, IsUnit (s p.x)) : L.Iso M :=
  ⟨⟨s, s.inv,
    Val.ext _ _ (fun x => Ring.mul_inverse_cancel _ (hu ⟨_, x⟩)),
    Val.ext _ _ (fun x => Ring.inverse_mul_cancel _ (hu ⟨_, x⟩))⟩, h⟩

@[simp] theorem mk'_val {h hu} : (mk' (L := L) (M := M) s h hu).val = s := rfl

end Iso
end Line
end
end OAI.NumberTheory.BSD.AG
