module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Elementary cochain complexes

We use explicit complexes in nonnegative degrees. All abelian groups can
live in Type 1; in particular we won't have to worry about special choices of
geometric points for smallness reasons.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure Ab where
  carrier : Type 1
  [add : AddCommGroup carrier]

attribute [instance] Ab.add

instance : CoeSort Ab (Type 1) := ⟨Ab.carrier⟩

abbrev Ab.of (X : Type 1) [AddCommGroup X] : Ab := ⟨X⟩

structure Cx where
  X : ℕ → Ab
  d (i : ℕ) : X i →+ X (i + 1)
  d_d (i : ℕ) (x : X i) : d _ (d i x) = 0

namespace Cx

attribute [simp] d_d

variable (A B C : Cx)

@[ext]
structure Hom where
  f (i : ℕ) : A.X i →+ B.X i
  comm (i : ℕ) (x : A.X i) : B.d i (f i x) = f _ (A.d i x)

@[simps]
def id : A.Hom A where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

variable {A B C}

@[simps]
def Hom.comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp [Hom.comm]

instance : Zero (A.Hom B) := ⟨⟨0, by simp⟩⟩
instance : Add (A.Hom B) := ⟨fun f g => ⟨f.f + g.f, by simp [Hom.comm]⟩⟩
instance : Neg (A.Hom B) := ⟨fun f => ⟨-f.f, by simp [Hom.comm]⟩⟩

lemma Hom.inj : Function.Injective (@Hom.f A B) :=
  fun _ _ h => Hom.ext h

instance : AddCommGroup (A.Hom B) where
  add_assoc f g h := Hom.inj (add_assoc f.f g.f h.f)
  zero_add f := Hom.inj (zero_add f.f)
  add_zero f := Hom.inj (add_zero f.f)
  add_comm f g := Hom.inj (add_comm f.f g.f)
  neg_add_cancel f := Hom.inj (neg_add_cancel f.f)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Hom.zero_f (i) : (0 : A.Hom B).f i = 0 := rfl
@[simp] lemma Hom.add_f (f g : A.Hom B) (i) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma Hom.neg_f (f : A.Hom B) (i) : (-f).f i = -f.f i := rfl

/-! ## Cohomology -/

variable (A)

abbrev cycles (i : ℕ) : AddSubgroup (A.X i) := (A.d i).ker

def dCycles (i : ℕ) : A.X i →+ A.cycles (i+1) :=
  (A.d i).codRestrict _ (A.d_d i)

def boundaries : (i : ℕ) → AddSubgroup (A.cycles i)
  | 0 => ⊥
  | i+1 => (A.dCycles i).range

def H (i : ℕ) : Ab :=
  .of (A.cycles i ⧸ A.boundaries i)

def π (i : ℕ) : A.cycles i →+ A.H i :=
  QuotientAddGroup.mk' _

variable {i : ℕ}

def cls (x : A.X i) (hx : A.d i x = 0) : A.H i := A.π i ⟨x, hx⟩

@[simp] lemma cls_zero : A.cls (i := i) 0 (map_zero _) = 0 := map_zero (A.π i)

@[simp] lemma cls_add (x y : A.X i) (hx : A.d i x = 0) (hy : A.d i y = 0) :
    A.cls (x + y) (by rw [map_add, hx, hy, add_zero]) = A.cls x hx + A.cls y hy :=
  map_add (A.π i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cls_d (x : A.X i) : A.cls (A.d i x) (A.d_d ..) = 0 :=
  (QuotientAddGroup.eq_zero_iff (A.dCycles i x)).mpr ⟨x, rfl⟩

lemma cls_sub (x y : A.X i) (hx : A.d i x = 0) (hy : A.d i y = 0) :
    A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
  map_sub (A.π i) ⟨x, hx⟩ ⟨y, hy⟩

lemma cls_congr {x y : A.X i} {hx hy} (e : x = y) : A.cls x hx = A.cls y hy := by
  cases e; rfl

lemma eq_zero_of_cls {x : A.X 0} {hx} (h : A.cls x hx = 0) : x = 0 := by
  have : (⟨x, hx⟩ : A.cycles 0) ∈ A.boundaries 0 :=
    (QuotientAddGroup.eq_zero_iff _).mp h
  exact congrArg Subtype.val this

lemma exact_of_cls {x : A.X (i+1)} {hx} (h : A.cls x hx = 0) :
    ∃ y, A.d i y = x := by
  have : (⟨x, hx⟩ : A.cycles (i+1)) ∈ A.boundaries (i+1) :=
    (QuotientAddGroup.eq_zero_iff _).mp h
  obtain ⟨y, hy⟩ := this
  exact ⟨y, congrArg Subtype.val hy⟩

@[elab_as_elim]
lemma induction {P : A.H i → Prop} (cls : ∀ x hx, P (A.cls x hx)) (c : A.H i) : P c :=
  QuotientAddGroup.induction_on c (fun x => cls x.1 x.2)

universe u

def Kills {M : Type u} [AddCommGroup M] :
    {i : ℕ} → (A.cycles i →+ M) → Prop
  | 0, _ => True
  | i+1, f => ∀ x : A.X i, f ⟨A.d i x, A.d_d ..⟩ = 0

lemma kills_iff {M : Type u} [AddCommGroup M] (f : A.cycles i →+ M) :
    A.Kills f ↔ A.boundaries i ≤ f.ker := by
  cases i with
  | zero => exact (iff_true_intro bot_le).symm
  | succ i =>
    constructor
    · rintro h _ ⟨x, rfl⟩
      exact h x
    · intro h x
      exact h (show A.dCycles i x ∈ _ from ⟨x, rfl⟩)

def lift {M : Type u} [AddCommGroup M] (f : A.cycles i →+ M) (h : A.Kills f) : A.H i →+ M :=
  QuotientAddGroup.lift _ f ((A.kills_iff f).mp h)

lemma lift_cls {M : Type u} [AddCommGroup M] (f : A.cycles i →+ M) (h : A.Kills f)
    (x : A.X i) (hx) :
    A.lift f h (A.cls x hx) = f ⟨x, hx⟩ := rfl

namespace Hom

variable {A} (f : A.Hom B)

lemma cocycle {x : A.X i} (hx : A.d i x = 0) : B.d i (f.f i x) = 0 := by
  rw [comm, hx, map_zero]

def cycles (i : ℕ) : A.cycles i →+ B.cycles i :=
  ((f.f i).comp (A.cycles i).subtype).codRestrict _ (fun x => f.cocycle x.2)

def H (i : ℕ) : A.H i →+ B.H i :=
  A.lift ((B.π i).comp (f.cycles i)) (by
    cases i with
    | zero => trivial
    | succ i =>
      intro x
      exact (B.cls_congr (f.comm i x).symm).trans (B.cls_d _))

@[simp] lemma H_cls (x : A.X i) (hx) :
    f.H i (A.cls x hx) = B.cls (f.f i x) (f.cocycle hx) := rfl

@[simp]
lemma id_H : (id A).H i = AddMonoidHom.id _ := by
  ext c
  induction c using Cx.induction
  rfl

@[simp]
lemma comp_H (g : B.Hom C) : (g.comp f).H i = (g.H i).comp (f.H i) := by
  ext c
  induction c using Cx.induction
  rfl

@[simp]
lemma zero_H : (0 : A.Hom B).H i = 0 := by
  ext c
  induction c using Cx.induction
  simp

@[simp]
lemma add_H (g : A.Hom B) : (f + g).H i = f.H i + g.H i := by
  ext c
  induction c using Cx.induction with
  | cls x hx => exact B.cls_add _ _ (f.cocycle hx) (g.cocycle hx)

/-- Quasi-isomorphism. -/
def QI : Prop := ∀ i, Function.Bijective (f.H i)

end Hom
end Cx

/-- Bundle biadditivity. -/
@[simps!]
def bi {A : Type*} {B : Type*} {C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B → C)
    (h₁ : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (h₂ : ∀ x y y', f x (y + y') = f x y + f x y') :
    A →+ B →+ C :=
  .mk' (fun x => .mk' (f x) (h₂ x))
    (fun x x' => AddMonoidHom.ext (h₁ x x'))

def sgn (n : ℕ) : ℤ := (-1)^n
@[simp] lemma sgn_zero : sgn 0 = 1 := rfl
lemma sgn_add (a b) : sgn (a+b) = sgn a * sgn b := pow_add ..
@[simp] lemma sgn_succ (a) : sgn (a+1) = -sgn a := by simp [sgn, pow_succ]
@[simp] lemma sgn_mul_self (a) : sgn a * sgn a = 1 := by simp [sgn, ← mul_pow]

namespace Cx
variable (A B C : Cx)

@[ext]
structure Pair where
  cup {i j k : ℕ} (e : i+j=k) : A.X i →+ B.X j →+ C.X k
  d_cup {i j k} (e : i+j=k) (x : A.X i) (y : B.X j) :
    C.d k (cup e x y) = cup (by omega) (A.d i x) y + sgn i • cup (by omega) x (B.d j y)

namespace Pair

variable {A B C} (p : Pair A B C) {i j k : ℕ}

lemma cocycle (e : i+j=k) {x : A.X i} {y : B.X j}
    (hx : A.d i x = 0) (hy : B.d j y = 0) :
    C.d k (p.cup e x y) = 0 := by simp [d_cup, hx, hy]

def cupClass (e : i+j=k) :
    A.cycles i →+ B.cycles j →+ C.H k :=
  bi (fun x y => C.cls (p.cup e x y) (p.cocycle e x.2 y.2))
    (fun x x' y => Eq.trans (C.cls_congr (by simp))
      (C.cls_add _ _ (p.cocycle e x.2 y.2) (p.cocycle e x'.2 y.2)))
    (fun x y y' => Eq.trans (C.cls_congr (by simp))
      (C.cls_add _ _ (p.cocycle e x.2 y.2) (p.cocycle e x.2 y'.2)))

lemma cupClass_kills (e : i+j=k) :
    A.Kills (p.cupClass e) := by
  cases i with
  | zero => trivial
  | succ i =>
    obtain rfl : k = i+j+1 := by omega
    intro x
    ext y
    apply Eq.trans _ (C.cls_d (p.cup rfl x y.val))
    apply C.cls_congr
    rw [d_cup, show B.d j y = 0 from y.2]
    simp

def H (e : i+j=k) : A.H i →+ B.H j →+ C.H k :=
  let f := A.lift _ (p.cupClass_kills e)
  (B.lift f.flip (by
    cases j with
    | zero => trivial
    | succ j =>
      subst k
      intro y
      ext c
      induction c using Cx.induction with
      | cls x hx =>
        apply Eq.trans _ (C.cls_d (sgn i • p.cup rfl x y))
        apply C.cls_congr
        rw [map_zsmul, d_cup, hx]
        simp [smul_smul])).flip

lemma H_cls (e : i+j=k) (x : A.X i) (y : B.X j) (hx hy) :
    p.H e (A.cls x hx) (B.cls y hy) = C.cls (p.cup e x y) (p.cocycle e hx hy) := rfl

end Pair
end Cx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
