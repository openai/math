module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# A small language for linear differential operations

We need to lift certain linear differential equations through mode-independent
profile fields. We also need estimates uniformly on these differential operations,
mapping various spaces of fields respecting analytic families and their costs.

Rather than collect coefficients of a normal form, we use one property of these
operators, `Cooks`. See its introduction below.

`Bins` records record/vector coordinates. Where useful we can work entrywise at
a vertex of the product/`Pi` tree; the coordinates are **complex**, so that
e.g. on Fourier transforming a vector it doesn't split into two frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Complex coordinates -/

/-- Binning a (finite complex vector) payload. -/
class Bins (A : Type) where
  Belt : Type
  fin : Finite Belt
  bin : Belt → A → KC
  rebin : (Belt → KC) → A
  bin_rebin (i : Belt) (f : Belt → KC) : bin i (rebin f) = f i
  rebin_bin (a : A) : rebin (fun i => bin i a) = a

export Bins (Belt bin rebin)
attribute [simp] Bins.bin_rebin Bins.rebin_bin
attribute [instance] Bins.fin

/-- Bin coordinates respect KC-module operations. -/
class Binned (A : Type) [AddCommGroup A] [SMul KC A] [Bins A] : Prop where
  bin_add (i : Belt A) (x y : A) : bin i (x+y) = bin i x + bin i y
  bin_smul (i : Belt A) (c : KC) (x : A) : bin i (c • x) = c * bin i x

attribute [simp] Binned.bin_add Binned.bin_smul
export Binned (bin_add bin_smul)

/-- Bin coordinates respect prices and arcs (see also `Cart`). -/
class Racked (A : Type) [Prices A] [Arcs A] [Bins A] : Prop where
  price_iff {p : ℝ} {a : A} : Price p a ↔ ∀ i, Price p (bin i a)
  arc_iff {f : K → A} : Arc f ↔ ∀ i, Arc (fun t => bin i (f t))

section

variable {A : Type} [Bins A]

theorem bin_ext {x y : A} (h : ∀ i, bin i x = bin i y) : x = y := by
  rw [← Bins.rebin_bin x, ← Bins.rebin_bin y, funext h]

theorem bin_eq {x y : A} : x = y ↔ ∀ i, bin i x = bin i y :=
  ⟨by rintro rfl i; rfl, bin_ext⟩

variable [AddCommGroup A] [SMul KC A] [Binned A]

@[simp] theorem bin_zero (i : Belt A) : bin i 0 = 0 :=
  add_left_cancel <| (bin_add i 0 0).symm.trans (by rw [add_zero, add_zero])

@[simp] theorem bin_neg (i : Belt A) (x : A) : bin i (-x) = -bin i x := by
  apply add_left_cancel (a := bin i x)
  rw [← bin_add, add_neg_cancel, add_neg_cancel, bin_zero]

@[simp] theorem bin_sub (i : Belt A) (x y : A) :
    bin i (x-y) = bin i x - bin i y := by
  simp [sub_eq_add_neg]

theorem bin_smulk [SMul K A] [IsScalarTower K KC A]
    (i : Belt A) (c : K) (x : A) :
    bin i (c • x) = c • bin i x := by
  have : (1:KC) • x = x := bin_ext fun i => by simp
  conv_lhs => rw [← this, ← smul_assoc, bin_smul, smul_mul_assoc, one_mul]

theorem bin_sum {ι : Type} (i : Belt A) (s : Finset ι) (f : ι → A) :
    bin i (∑ j ∈ s, f j) = ∑ j ∈ s, bin i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [hj, ih]

end

instance : Bins KC where
  Belt := Unit
  fin := inferInstance
  bin _ x := x
  rebin f := f ()
  bin_rebin _ _ := rfl
  rebin_bin _ := rfl

instance : Binned KC where
  bin_add _ _ _ := rfl
  bin_smul _ _ _ := rfl

instance : Racked KC where
  price_iff := ⟨fun h _ => h, fun h => h ()⟩
  arc_iff := ⟨fun h _ => h, fun h => h ()⟩

@[simp] theorem bin_KC (i : Belt KC) (x : KC) : bin i x = x := rfl

section

variable {A B : Type} [Bins A] [Bins B]

instance : Bins (A × B) where
  Belt := Belt A ⊕ Belt B
  fin := inferInstance
  bin i x := i.elim (fun a => bin a x.1) (fun b => bin b x.2)
  rebin f := ⟨rebin fun i => f (.inl i), rebin fun j => f (.inr j)⟩
  bin_rebin := by rintro (i|j) f <;> simp
  rebin_bin x := by simp

theorem bin_inl (i : Belt A) (x : A × B) : bin (Sum.inl i) x = bin i x.1 := rfl
theorem bin_inr (i : Belt B) (x : A × B) : bin (Sum.inr i) x = bin i x.2 := rfl

instance [AddCommGroup A] [AddCommGroup B] [SMul KC A] [SMul KC B] [Binned A] [Binned B] :
    Binned (A × B) where
  bin_add := by rintro (i|j) x y; exact bin_add i x.1 y.1; exact bin_add j x.2 y.2
  bin_smul := by rintro (i|j) c x; exact bin_smul i c x.1; exact bin_smul j c x.2

instance [Prices A] [Arcs A] [Prices B] [Arcs B] [Racked A] [Racked B] :
    Racked (A × B) where
  price_iff := price_prod_iff.trans <|
    (Racked.price_iff.and Racked.price_iff).trans (by symm; exact Sum.forall)
  arc_iff := arc_prod_iff.trans <|
    (Racked.arc_iff.and Racked.arc_iff).trans (by symm; exact Sum.forall)

end

section

variable {A I J : Type} [Bins A] [Finite I] [Finite J]

instance : Bins (I → A) where
  Belt := I × Belt A
  fin := inferInstance
  bin i x := bin i.2 (x i.1)
  rebin f i := rebin fun j => f (i,j)
  bin_rebin _ _ := by simp
  rebin_bin _ := by simp

theorem bin_pi (i : I) (j : Belt A) (x : I → A) : bin (i,j) x = bin j (x i) := rfl

instance [AddCommGroup A] [SMul KC A] [Binned A] : Binned (I → A) where
  bin_add i x y := bin_add i.2 (x i.1) (y i.1)
  bin_smul i c x := bin_smul i.2 c (x i.1)

instance [Prices A] [Arcs A] [Racked A] : Racked (I → A) where
  price_iff := price_pi_iff.trans <| (forall_congr' fun _ => Racked.price_iff).trans (by symm; exact Prod.forall)
  arc_iff := arc_pi_iff.trans <| (forall_congr' fun _ => Racked.arc_iff).trans (by symm; exact Prod.forall)

instance : Bins (Matrix I J A) :=
  inferInstanceAs (Bins (I → J → A))

theorem bin_matrix (i : I) (j : J) (k : Belt A) (x : Matrix I J A) :
    bin (i,j,k) x = bin k (x i j) := rfl

instance [AddCommGroup A] [SMul KC A] [Binned A] : Binned (Matrix I J A) :=
  inferInstanceAs (Binned (I → J → A))

instance [Prices A] [Arcs A] [Racked A] : Racked (Matrix I J A) :=
  inferInstanceAs (Racked (I → J → A))

end

/-! ## Ovens

An oven is the choice of domain, parameters, space of coefficients with
given gains, etc. It does not yet tell us what's a differential operator.
The coefficient space (usually built from conormal regularity) needs a few
closure properties at the outset.
-/

variable {Z X : Type} [Add X] [SMul K X] [Prices X]

/-- Domain of coefficients. `X` is the space on which the PDE lives;
everything may be in families indexed by `Z`. -/
structure Oven (Z X : Type) [Add X] [SMul K X] [Prices X] where
  /-- Having regularity and gain. -/
  Holds : ℝ → (Z → X → KC) → Prop
  /-- Maximum price loss allowed for ordinary derivatives. -/
  cost : ℝ
  mono : ∀ {p q f}, Holds p f → q ≤ p → Holds q f
  const : ∀ {p c}, Price p c → Holds p (fun _ _ => c)
  add : ∀ {p f g}, Holds p f → Holds p g → Holds p (fun z x => f z x + g z x)
  mul : ∀ {p q f g}, Holds p f → Holds q g → Holds (p+q) (fun z x => f z x * g z x)
  diff : ∀ {p f} {v : X}, Holds p f → Price 0 v →
    Holds (p-cost) (fun z x => difZ (f z) x v)

variable {o : Oven Z X}

namespace Oven.Holds

variable {f g : Z → X → KC} {p q : ℝ}

theorem mono (hf : o.Holds p f) (hq : q ≤ p) : o.Holds q f := o.mono hf hq

theorem const {c : KC} (hc : Price p c) : o.Holds p (fun _ _ => c) := o.const hc

theorem zero : o.Holds p (fun _ _ => 0) := o.const .zero
theorem one : o.Holds 0 (fun _ _ => 1) := o.const .one

theorem add (hf : o.Holds p f) (hg : o.Holds p g) :
    o.Holds p (fun z x => f z x + g z x) := o.add hf hg

theorem mul (hf : o.Holds p f) (hg : o.Holds q g) :
    o.Holds (p+q) (fun z x => f z x * g z x) := o.mul hf hg

theorem neg (hf : o.Holds p f) : o.Holds p (fun z x => -f z x) := by
  simpa only [neg_one_mul, zero_add] using mul (.const (.neg .one)) hf

theorem sub (hf : o.Holds p f) (hg : o.Holds p g) :
    o.Holds p (fun z x => f z x - g z x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem diff {v : X} (hf : o.Holds p f) (hv : Price 0 v) :
    o.Holds (p-o.cost) (fun z x => difZ (f z) x v) := o.diff hf hv

theorem sum {ι : Type} {s : Finset ι} {f : ι → Z → X → KC}
    (hf : ∀ i, o.Holds p (f i)) :
    o.Holds p (fun z x => ∑ i ∈ s, f i z x) := by
  classical
  induction s using Finset.induction_on <;> simp [*]
  · exact zero
  · exact add (hf _) ‹_›

end Oven.Holds

variable {A B : Type} [Bins A] [Bins B]

/-- `Holds` per bin. -/
def Oven.Keeps (o : Oven Z X) (p : ℝ) (f : Z → X → A) : Prop :=
  ∀ i, o.Holds p (fun z x => bin i (f z x))

namespace Oven.Keeps

theorem kc {p : ℝ} {f : Z → X → KC} :
    o.Keeps p f ↔ o.Holds p f := ⟨fun h => h (), fun h _ => h⟩

variable {f g : Z → X → A} {p q : ℝ}

theorem mono (hf : o.Keeps p f) (hq : q ≤ p) : o.Keeps q f :=
  fun i => (hf i).mono hq

theorem const [Prices A] [Arcs A] [Racked A] {a : A} (ha : Price p a) :
    o.Keeps p (fun _ _ => a) :=
  fun i => o.const (Racked.price_iff.mp ha i)

variable [AddCommGroup A] [SMul KC A] [Binned A]

theorem zero : o.Keeps p (fun _ _ => (0:A)) := by intro; simp; exact .zero

theorem add (hf : o.Keeps p f) (hg : o.Keeps p g) :
    o.Keeps p (fun z x => f z x + g z x) := by
  intro i; simp; exact (hf i).add (hg i)

theorem smul {c : Z → X → KC} (hc : o.Holds p c) (hf : o.Keeps q f) :
    o.Keeps (p+q) (fun z x => c z x • f z x) := by
  intro i; simp; exact hc.mul (hf i)

theorem neg (hf : o.Keeps p f) : o.Keeps p (fun z x => -f z x) := by
  intro i; simp; exact (hf i).neg

theorem sub (hf : o.Keeps p f) (hg : o.Keeps p g) :
    o.Keeps p (fun z x => f z x - g z x) := by
  intro i; simp; exact (hf i).sub (hg i)

theorem sum {ι : Type} {s : Finset ι} {f : ι → Z → X → A}
    (hf : ∀ i, o.Keeps p (f i)) :
    o.Keeps p (fun z x => ∑ i ∈ s, f i z x) := by
  intro j; simp only [bin_sum]
  exact Oven.Holds.sum fun i => hf i j

end Oven.Keeps

/-! ## Linear differential operations -/

/--
Formed from input-field coordinates by linear differential operations, with at least
a given overall gain (derivative losses along each branch are charged to that branch).

This is deliberately just a predicate on the operations users write down, rather
than a data type carrying an operator. Parameterized by `z` (e.g. wave labels),
the operation acts on sections at fixed `z`. Due to the differential syntax
it maps families with sufficient regularity even when the input is itself
parameterized. The constructors are for induction, to pass this and other facts
cleanly through e.g. mode extraction.
-/
inductive Mixes (o : Oven Z X) : ℝ → (Z → (X → A) → X → KC) → Prop
  | input (i : Belt A) : Mixes o 0 (fun _ h x => bin i (h x))
  | zero {p} : Mixes o p (fun _ _ _ => 0)
  | add {p F G} (hf : Mixes o p F) (hg : Mixes o p G) :
      Mixes o p (fun z h x => F z h x + G z h x)
  | mul {p q c F} (hc : o.Holds p c) (hf : Mixes o q F) :
      Mixes o (p+q) (fun z h x => c z x * F z h x)
  | diff {p F} {v : X} (hf : Mixes o p F) (hv : Price 0 v) :
      Mixes o (p-o.cost) (fun z h x => difZ (F z h) x v)
  | mono {p F} {q : ℝ} (hf : Mixes o p F) (hq : q ≤ p) : Mixes o q F

/-- Formed by linear differential operations with overall gain p, bin by bin. -/
def Cooks (o : Oven Z X) (p : ℝ) (F : Z → (X → A) → X → B) : Prop :=
  ∀ i, Mixes o p (fun z h x => bin i (F z h x))

variable {p q : ℝ}

namespace Mixes

variable {F G : Z → (X → A) → X → KC}

theorem neg (hf : Mixes o p F) :
    Mixes o p (fun z h x => -F z h x) := by
  simpa only [neg_one_mul, zero_add] using mul (.const (.neg .one)) hf

theorem sub (hf : Mixes o p F) (hg : Mixes o p G) :
    Mixes o p (fun z h x => F z h x - G z h x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul_right {c} (hf : Mixes o p F) (hc : o.Holds q c) :
    Mixes o (p+q) (fun z h x => F z h x * c z x) := by
  conv => arg 3; ext z h x; rw [mul_comm]
  rw [add_comm]; exact mul hc hf

theorem sum {ι : Type} {s : Finset ι} {F : ι → Z → (X → A) → X → KC}
    (hf : ∀ i, Mixes o p (F i)) :
    Mixes o p (fun z h x => ∑ i ∈ s, F i z h x) := by
  classical
  induction s using Finset.induction_on <;> simp [*]
  · exact zero
  · exact add (hf _) ‹_›

theorem eval (hf : Mixes o p F) {h : Z → X → A} (hh : o.Keeps q h) :
    o.Holds (p+q) (fun z => F z (h z)) := by
  induction hf with
  | input i => rw [zero_add]; exact hh i
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul hc _ ih => rw [add_assoc]; exact hc.mul ih
  | diff _ hv ih => rw [sub_add_eq_add_sub]; exact ih.diff hv
  | mono _ hq ih => exact ih.mono (by gcongr)

theorem comp (hf : Mixes o p F) {G : Z → (X → B) → X → A} (hg : Cooks o q G) :
    Mixes o (p+q) (fun z h => F z (G z h)) := by
  induction hf with
  | input i => rw [zero_add]; exact hg i
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul hc _ ih => rw [add_assoc]; exact mul hc ih
  | diff _ hv ih => rw [sub_add_eq_add_sub]; exact ih.diff hv
  | mono _ hq ih => exact ih.mono (by gcongr)

end Mixes

namespace Cooks

variable {C : Type} [Bins C]

theorem input : Cooks o 0 (fun _ h => (h : X → A)) := fun i => .input i

theorem kc {F : Z → (X → A) → X → KC} :
    Cooks o p F ↔ Mixes o p F := ⟨fun h => h (), fun h _ => h⟩

variable {F G : Z → (X → A) → X → B}

theorem mono (hf : Cooks o p F) (hq : q ≤ p) : Cooks o q F :=
  fun i => (hf i).mono hq

theorem eval (hf : Cooks o p F) {h : Z → X → A} (hh : o.Keeps q h) :
    o.Keeps (p+q) (fun z => F z (h z)) :=
  fun i => (hf i).eval hh

theorem comp (hf : Cooks o p F) {G : Z → (X → C) → X → A} (hg : Cooks o q G) :
    Cooks o (p+q) (fun z h => F z (G z h)) :=
  fun i => (hf i).comp hg

variable [AddCommGroup B] [SMul KC B] [Binned B]

theorem zero : Cooks o p (fun _ (_ : X → A) _ => (0 : B)) := by intro; simp; exact .zero

theorem neg (hf : Cooks o p F) : Cooks o p (fun z h x => -F z h x) := by
  intro i; simp; exact (hf i).neg

theorem add (hf : Cooks o p F) (hg : Cooks o p G) :
    Cooks o p (fun z h x => F z h x + G z h x) := by
  intro i; simp; exact (hf i).add (hg i)

theorem sub (hf : Cooks o p F) (hg : Cooks o p G) :
    Cooks o p (fun z h x => F z h x - G z h x) := by
  intro i; simp; exact (hf i).sub (hg i)

theorem smul {c} (hc : o.Holds p c) (hf : Cooks o q F) :
    Cooks o (p+q) (fun z h x => c z x • F z h x) := by
  intro i; simp; exact .mul hc (hf i)

theorem sum {ι : Type} {s : Finset ι} {F : ι → Z → (X → A) → X → B}
    (hf : ∀ i, Cooks o p (F i)) :
    Cooks o p (fun z h x => ∑ i ∈ s, F i z h x) := by
  intro j; simp only [bin_sum]
  exact Mixes.sum fun i => hf i j

end Cooks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
