module

public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Endomorphisms of towers and lift chains
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function
open scoped DC Tower

variable {R : Type} [Ring R]

namespace Tower

namespace Hom

variable {S T : Tower R}

instance : Ring (S ⟶t S) where
  one := id _
  mul := Hom.comp
  mul_one _ := rfl
  one_mul _ := rfl
  mul_assoc _ _ _ := rfl
  mul_zero a := by ext n x; exact map_zero (a.f n)
  zero_mul _ := rfl
  left_distrib a b c := by ext n x; exact map_add (a.f n) (b.f n x) (c.f n x)
  right_distrib _ _ _ := rfl

lemma one_eq : (1 : S ⟶t S) = id _ := rfl
lemma mul_eq (a b : S ⟶t S) : a*b = a.comp b := rfl

end Hom

variable (S : Tower R)

def fRing (n : ℕ) : (S ⟶t S) →+* Module.End R (S.X n) where
  toFun f := f.f n
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma fRing_apply (n : ℕ) (f : S ⟶t S) :
    fRing S n f = f.f n := rfl

@[simp] lemma Hom.one_f (n : ℕ) :
    (1 : S ⟶t S).f n = .id :=
  map_one (fRing S n)

@[simp] lemma Hom.mul_f (n : ℕ) (f g : S ⟶t S) :
    (f * g).f n = (f.f n).comp (g.f n) :=
  map_mul (fRing S n) f g

def limRing : (S ⟶t S) →+* Module.End R S.lim where
  toFun f := f.lim
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma limRing_apply (f : S ⟶t S) :
    limRing S f = f.lim := rfl

@[simp] lemma Hom.one_lim :
    (1 : S ⟶t S).lim = .id :=
  map_one (limRing S)

@[simp] lemma Hom.mul_lim (f g : S ⟶t S) :
    (f * g).lim = (f.lim).comp (g.lim) :=
  map_mul (limRing S) f g

def LRing (p : ℕ) : (S ⟶t S) →+* Module.End R (S.L p) where
  toFun f := f.L p
  map_zero' := Hom.zero_L ..
  map_add' _ _ := Hom.add_L ..
  map_one' := Hom.id_L ..
  map_mul' _ _ := Hom.comp_L ..

@[simp] lemma LRing_apply (p : ℕ) (f : S ⟶t S) :
    LRing S p f = f.L p := rfl

@[simp] lemma Hom.one_L (p : ℕ) :
    (1 : S ⟶t S).L p = .id :=
  map_one (LRing S p)

@[simp] lemma Hom.mul_L (p : ℕ) (f g : S ⟶t S) :
    (f * g).L p = (f.L p).comp (g.L p) :=
  map_mul (LRing S p) f g

end Tower

namespace LiftChain

namespace Hom

variable {S T : LiftChain R}

-- As in Tower.
instance : Zero (S ⟶l T) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (S ⟶l T) := ⟨fun a b => ⟨fun n => a.f n + b.f n, by simp [down_f]⟩⟩
instance : Neg (S ⟶l T) := ⟨fun a => ⟨fun n => -a.f n, by simp [down_f]⟩⟩
instance : Sub (S ⟶l T) := ⟨fun a b => ⟨fun n => a.f n - b.f n, by simp [down_f]⟩⟩
instance : SMul ℕ (S ⟶l T) := ⟨fun k a => ⟨fun n => k • a.f n, by simp [down_f]⟩⟩
instance : SMul ℤ (S ⟶l T) := ⟨fun k a => ⟨fun n => k • a.f n, by simp [down_f]⟩⟩

instance : AddCommGroup (S ⟶l T) := fast_instance%
  Injective.addCommGroup Hom.f (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (a b : S ⟶l T)
@[simp] lemma zero_f (n) : (0 : S ⟶l T).f n = 0 := rfl
@[simp] lemma add_f (n) : (a+b).f n = a.f n + b.f n := rfl
@[simp] lemma neg_f (n) : (-a).f n = -a.f n := rfl
@[simp] lemma sub_f (n) : (a-b).f n = a.f n - b.f n := rfl
@[simp] lemma nsmul_f (k : ℕ) (n) : (k • a).f n = k • a.f n := rfl
@[simp] lemma zsmul_f (k : ℤ) (n) : (k • a).f n = k • a.f n := rfl

instance : Ring (S ⟶l S) where
  one := S.id
  mul := Hom.comp
  mul_one _ := rfl
  one_mul _ := rfl
  mul_assoc _ _ _ := rfl
  mul_zero a := by ext n x; exact map_zero (a.f n).f
  zero_mul _ := rfl
  left_distrib a b c := by ext n x; exact map_add (a.f n).f ((b.f n).f x) ((c.f n).f x)
  right_distrib _ _ _ := rfl

lemma one_eq : (1 : S ⟶l S) = S.id := rfl
lemma mul_eq (a b : S ⟶l S) : a*b = a.comp b := rfl

end Hom

variable (S : LiftChain R)

def fRing (n : ℕ) : (S ⟶l S) →+* (S.X n ⟶d S.X n) where
  toFun f := f.f n
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma fRing_apply (n : ℕ) (f : S ⟶l S) :
    fRing S n f = f.f n := rfl

@[simp] lemma Hom.one_f (n : ℕ) :
    (1 : S ⟶l S).f n = (1 : (S.X n ⟶d S.X n)) :=
  map_one (fRing S n)

@[simp] lemma Hom.mul_f (n : ℕ) (f g : S ⟶l S) :
    (f * g).f n = (f.f n * g.f n : (S.X n ⟶d S.X n)) :=
  map_mul (fRing S n) f g

def allRing : (S ⟶l S) →+* (S.all ⟶t S.all) where
  toFun f := f.all
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma allRing_apply (f : S ⟶l S) :
    allRing S f = f.all := rfl

@[simp] lemma Hom.one_all :
    (1 : S ⟶l S).all = (1 : (S.all ⟶t S.all)) :=
  map_one (allRing S)

@[simp] lemma Hom.mul_all (f g : S ⟶l S) :
    (f * g).all = (f.all * g.all : (S.all ⟶t S.all)) :=
  map_mul (allRing S) f g

def cyclesRing (i : ℤ) : (S ⟶l S) →+* (S.cycles i ⟶t S.cycles i) where
  toFun f := f.cycles i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma cyclesRing_apply (i : ℤ) (f : S ⟶l S) :
    cyclesRing S i f = f.cycles i := rfl

@[simp] lemma Hom.one_cycles (i : ℤ) :
    (1 : S ⟶l S).cycles i = (1 : (S.cycles i ⟶t S.cycles i)) :=
  map_one (cyclesRing S i)

@[simp] lemma Hom.mul_cycles (i : ℤ) (f g : S ⟶l S) :
    (f * g).cycles i = (f.cycles i * g.cycles i : (S.cycles i ⟶t S.cycles i)) :=
  map_mul (cyclesRing S i) f g

lemma hom_ext {T : LiftChain R} {a b : S ⟶l T} (h : ∀ m, a.f m = b.f m) :
    a = b := Hom.ext (funext h)

variable {A : Type*} [Semiring A]

/-- Compatible levelwise actions. -/
def assemble (u : ∀ m, A →+* (S.X m ⟶d S.X m))
    (h : ∀ {m k} (i : m ≤ k) r x, (S.down i).f ((u k r).f x) = (u m r).f ((S.down i).f x)) :
    A →+* (S ⟶l S) where
  toFun r := ⟨fun m => u m r, fun i => h i r⟩
  map_zero' := hom_ext _ fun m => map_zero (u m)
  map_add' _ _ := hom_ext _ fun m => map_add (u m) _ _
  map_one' := hom_ext _ fun m => map_one (u m)
  map_mul' _ _ := hom_ext _ fun m => map_mul (u m) _ _

/-- Induced action on sections. -/
abbrev sectionsAct (u : A →+* (S ⟶l S)) := (S.cyclesRing 0).comp u

abbrev sectionsActL (p : ℕ) (u : A →+* (S ⟶l S)) :=
  ((S.cycles 0).LRing p).comp (S.sectionsAct u)

end LiftChain

end OAI.NumberTheory.Langlands.BlochKato.TP
