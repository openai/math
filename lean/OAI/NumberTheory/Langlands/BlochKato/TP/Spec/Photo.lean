module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Ring reduced products

Convenience language for limits, internal to the spectral construction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Filter

variable {ι : Type} (l : Filter ι) (R : ι → Type) [∀ i, CommRing (R i)]

private def germCon : RingCon ((i : ι) → R i) where
  r x y := ∀ᶠ i in l, x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => by filter_upwards [h] with _ using Eq.symm,
    fun h g => by filter_upwards [h,g] with _ using Eq.trans⟩
  add' h g := by filter_upwards [h,g] with _ using congrArg₂ (· + ·)
  mul' h g := by filter_upwards [h,g] with _ using congrArg₂ (· * ·)

def Limit := (germCon l R).Quotient

@[no_expose] instance : CommRing (Limit l R) :=
  inferInstanceAs (CommRing (germCon l R).Quotient)

def Limit.q : ((i : ι) → R i) →+* Limit l R := (germCon l R).mk'

theorem Limit.surj : Function.Surjective (Limit.q l R) := (germCon l R).mk'_surjective

theorem Limit.eq (x y) : q l R x = q l R y ↔ ∀ᶠ i in l, x i = y i :=
  (germCon l R).eq

/-- A way to see a ring S inside a reduced product. -/
structure Photo (S : Type) [CommRing S] where
  map : S →+* Limit l R
  inj : Function.Injective map

@[expose] def Photo.id : Photo l R (Limit l R) := ⟨RingHom.id _, Function.injective_id⟩

namespace Photo

variable {l R} {S : Type} [CommRing S]

@[expose] def Rep (P : Photo l R S) (x : S) (a : (i : ι) → R i) : Prop := P.map x = Limit.q l R a

theorem rep_id (a) : (id l R).Rep (Limit.q l R a) a := rfl

theorem represents (P : Photo l R S) (x) : ∃ a, P.Rep x a :=
  let ⟨a,h⟩ := Limit.surj l R (P.map x)
  ⟨a,h.symm⟩

def rep (P : Photo l R S) (x : S) : (i : ι) → R i := (P.represents x).choose

theorem represents_rep (P : Photo l R S) (x) : P.Rep x (P.rep x) :=
  (P.represents x).choose_spec

theorem zero (P : Photo l R S) : P.Rep 0 (fun _ => 0) :=
  (map_zero P.map).trans (map_zero (Limit.q l R)).symm

theorem one (P : Photo l R S) : P.Rep 1 (fun _ => 1) :=
  (map_one P.map).trans (map_one (Limit.q l R)).symm

theorem int (P : Photo l R S) (n : ℤ) : P.Rep n (fun _ => n) :=
  (map_intCast P.map n).trans (map_intCast (Limit.q l R) n).symm

variable {P : Photo l R S} {x y : S} {a b : (i : ι) → R i}

theorem Rep.eq (h : P.Rep x a) (g : P.Rep y b) : x = y ↔ ∀ᶠ i in l, a i = b i := by
  rw [← P.inj.eq_iff, h,g,Limit.eq]

theorem Rep.congr (h : P.Rep x a) (e : ∀ᶠ i in l, a i = b i) : P.Rep x b :=
  Eq.trans h ((Limit.eq l R a b).mpr e)

theorem Rep.add (h : P.Rep x a) (g : P.Rep y b) :
    P.Rep (x+y) (fun i => a i + b i) := by
  change _ = Limit.q l R (a + b)
  rw [map_add,h,g,map_add]

theorem Rep.sub (h : P.Rep x a) (g : P.Rep y b) :
    P.Rep (x-y) (fun i => a i - b i) := by
  change _ = Limit.q l R (a - b)
  rw [map_sub,h,g,map_sub]

theorem Rep.neg (h : P.Rep x a) : P.Rep (-x) (fun i => -a i) := by
  change _ = Limit.q l R (-a)
  rw [map_neg,h,map_neg]

theorem Rep.mul (h : P.Rep x a) (g : P.Rep y b) :
    P.Rep (x*y) (fun i => a i * b i) := by
  change _ = Limit.q l R (a * b)
  rw [map_mul,h,g,map_mul]

theorem Rep.pow (h : P.Rep x a) (n : ℕ) : P.Rep (x^n) (fun i => a i ^ n) := by
  change _ = Limit.q l R (a ^ n)
  rw [map_pow,h,map_pow]

def pull (P : Photo l R S) (A : (i : ι) → Set (R i)) : Set S :=
  {x | ∀ᶠ i in l, P.rep x i ∈ A i}

theorem Rep.mem (h : P.Rep x a) (A) : x ∈ P.pull A ↔ ∀ᶠ i in l, a i ∈ A i := by
  have e := ((P.represents_rep x).eq h).mp rfl
  constructor
  · intro g
    filter_upwards [g,e] with i hi ei
    rwa [← ei]
  · intro g
    filter_upwards [g,e] with i hi ei
    rwa [ei]

def sub (P : Photo l R S) (A : (i : ι) → AddSubgroup (R i)) : AddSubgroup S where
  carrier := P.pull fun i => A i
  zero_mem' := (P.zero.mem _).mpr (Eventually.of_forall fun i => (A i).zero_mem)
  add_mem' {x y} hx hy := by
    apply (((P.represents_rep x).add (P.represents_rep y)).mem _).mpr
    filter_upwards [hx,hy] with i using (A i).add_mem
  neg_mem' {x} hx := by
    apply ((P.represents_rep x).neg.mem _).mpr
    filter_upwards [hx] with i using (A i).neg_mem

theorem Rep.sub_mem (h : P.Rep x a) (A : (i : ι) → AddSubgroup (R i)) :
    x ∈ P.sub A ↔ ∀ᶠ i in l, a i ∈ A i := h.mem (fun i => ↑(A i))

end Photo

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
