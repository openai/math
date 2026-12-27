module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HFormat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

/-!
Finite placed tensors. Indices may be empty. A place with one-dimensional
alphabet can be a dummy point; coincident points are identified automatically
(see `Format.map`). `b : Box P` is an index type `b.I` and format `b.fmt`;
`t : Ten P K` bundles this with the array `t.val : t.I → K`.
Index types are definitionally friendly:

* `(t*u).I` is `t.I × u.I`,
* `(t^n).I` is `Fin n → t.I`,
* `(t.push f).I` is `t.I`.

Array transforms and sums on a fixed box can thus be stated directly
as equalities of functions. Box/tensor constructors are usually
`implicit_reducible` so implicit-defeq tactics can see these index
identities (but prefer exact matches in `rw`/`simp` patterns, and
`change` for normalization of dependent types).

Most notation needs minimal structure on coefficients. Kernels are
matrices factorizing over points, via `Format.Sep`. Indices are ordered
source then target; `k.act u` transforms the array `u`.
-/

/-- Finite ambient array format -/
structure Box (P : Type) where
  I : Type
  [finite : Finite I]
  fmt : Format P I

attribute [instance] Box.finite

/-- Finite placed tensor -/
structure Ten (P K : Type) extends Box P where
  val : I → K

/-- Full set of a finite type -/
def full (P : Type) [Finite P] : Finset P := (Set.finite_univ : (Set.univ : Set P).Finite).toFinset

@[simp] theorem mem_full [Finite P] (p : P) : p ∈ full P := by simp [full]

theorem full_eq_univ [Fintype P] : full P = Finset.univ := by ext; simp

theorem full_nonempty (P : Type) [Finite P] [Nonempty P] : (full P).Nonempty :=
  ⟨Classical.ofNonempty, mem_full _⟩

namespace Box

@[instance_reducible] def of {I : Type} [Finite I] (f : Format P I) : Box P := ⟨I, f⟩

/-- Box with given values -/
abbrev tensor (b : Box P) (u : b.I → K) : Ten P K := ⟨b,u⟩

abbrev On (b : Box P) (s : Finset P) : Prop := b.fmt.On (s : Set P)

def support (b : Box P) : Finset P := b.fmt.finite_support.toFinset

theorem on_iff (b : Box P) {s : Finset P} : b.On s ↔ b.support ⊆ s := by
  simp [On,Format.on_iff,support,← Finset.coe_subset]

theorem on_support (b : Box P) : b.On b.support := b.on_iff.mpr le_rfl

theorem On.mono {b : Box P} {s r : Finset P} (h : b.On s) (e : s ⊆ r) : b.On r :=
  Format.On.mono h e

@[simp] theorem on_full [Finite P] (b : Box P) : b.On (full P) :=
  b.on_iff.mpr (fun _ _ => mem_full _)

@[instance_reducible] def push (b : Box P) (f : P → Q) : Box Q :=
  ⟨b.I,b.fmt.map f⟩

@[instance_reducible] def unit (P : Type) : Box P := ⟨Unit,Format.tiny P Unit⟩

@[simp] theorem unit_on (s : Finset P) : (unit P).On s := fun _ _ _ _ => trivial

@[instance_reducible] def prod (b c : Box P) : Box P := ⟨_,b.fmt.prod c.fmt⟩

instance : Mul (Box P) := ⟨prod⟩

theorem On.prod {b c : Box P} {s} (hb : b.On s) (hc : c.On s) : (b.prod c).On s :=
  Format.On.prod hb hc

@[instance_reducible] def pi [Finite L] (b : L → Box P) : Box P :=
  ⟨_,Format.pi fun l => (b l).fmt⟩

instance : Pow (Box P) ℕ := ⟨fun b n => pi (fun _ : Fin n => b)⟩

theorem pi_on [Finite L] {b : L → Box P} {s} (h : ∀ l, (b l).On s) : (pi b).On s :=
  Format.pi_on h

theorem On.pow {b : Box P} {s} (h : b.On s) (n : ℕ) : (b ^ n).On s :=
  pi_on fun (_ : Fin n) => h

@[instance_reducible] def leg (p : P) (I : Type) [Finite I] : Box P := of (Format.leg p I)

@[instance_reducible] def legs [Finite L] (x : L → P) (ι : L → Type)
    [∀ l, Finite (ι l)] : Box P := of (Format.legs (ι := ι) x)

end Box

namespace Ten

abbrev of {I : Type} [Finite I] (f : Format P I) (u : I → K) : Ten P K :=
  (Box.of f).tensor u

def NZ [Zero K] (t : Ten P K) : Prop := t.val ≠ 0

theorem nz_iff [Zero K] (t : Ten P K) : t.NZ ↔ ∃ i, t.val i ≠ 0 := by
  simp [NZ,funext_iff]

@[instance_reducible] def push (t : Ten P K) (f : P → Q) : Ten Q K :=
  ⟨t.toBox.push f,t.val⟩

@[simp] theorem push_val (t : Ten P K) (f : P → Q) (i) :
    (t.push f).val i = t.val i := rfl

@[simp] theorem push_nz [Zero K] (t : Ten P K) (f : P → Q) :
    (t.push f).NZ ↔ t.NZ := Iff.rfl

@[instance_reducible] def mapCoeff (t : Ten P K) (f : K → L) : Ten P L :=
  ⟨t.toBox,fun i => f (t.val i)⟩

@[simp] theorem mapCoeff_val (t : Ten P K) (f : K → L) (i) :
    (t.mapCoeff f).val i = f (t.val i) := rfl

instance [Mul K] : SMul K (Ten P K) :=
  ⟨fun r t => t.mapCoeff (r * ·)⟩

@[simp] theorem smul_val [Mul K] (r : K) (t : Ten P K) (i) :
    (r • t).val i = r * t.val i := rfl

@[instance_reducible] def scalar (x : K) : Ten P K :=
  (Box.unit P).tensor (fun _ => x)

@[simp] theorem scalar_val (x : K) (i) : (scalar (P := P) x).val i = x := rfl

instance [Zero K] : Zero (Ten P K) := ⟨scalar 0⟩

instance [One K] : One (Ten P K) := ⟨scalar 1⟩

@[simp] theorem scalar_nz [Zero K] (x : K) :
    (scalar (P := P) x).NZ ↔ x ≠ 0 := (nz_iff _).trans ⟨Exists.choose_spec, fun h => ⟨(),h⟩⟩

@[simp] theorem not_zero_nz [Zero K] : ¬(0 : Ten P K).NZ := fun h => h rfl

@[simp] theorem one_nz [MulZeroOneClass K] [Nontrivial K] :
    (1 : Ten P K).NZ := (scalar_nz _).mpr one_ne_zero

@[instance_reducible] def prod [Mul K] (t u : Ten P K) : Ten P K :=
  ⟨t.toBox.prod u.toBox,fun i => t.val i.1 * u.val i.2⟩

instance [Mul K] : Mul (Ten P K) := ⟨prod⟩

@[simp] theorem mul_val [Mul K] (t u : Ten P K) (i) :
    (t*u).val i = t.val i.1 * u.val i.2 := rfl

@[instance_reducible] def pi [CommMonoid K] [Finite L] (t : L → Ten P K) : Ten P K :=
  ⟨Box.pi (fun l => (t l).toBox), fun i => ∏ᶠ l, (t l).val (i l)⟩

@[simp] theorem pi_val [CommMonoid K] [Finite L] (t : L → Ten P K) (i) :
    (pi t).val i = ∏ᶠ l, (t l).val (i l) := rfl

instance [CommMonoid K] : Pow (Ten P K) ℕ := ⟨fun t n => pi (fun _ : Fin n => t)⟩

@[simp] theorem pow_val [CommMonoid K] (t : Ten P K) (n : ℕ) (i) :
    (t^n).val i = ∏ l, t.val (i l) :=
  finprod_eq_prod_of_fintype _

section
variable [CommMonoidWithZero K] [NoZeroDivisors K]

@[simp] theorem mul_nz (t u : Ten P K) : (t*u).NZ ↔ t.NZ ∧ u.NZ := by
  simp only [nz_iff,mul_val,mul_ne_zero_iff]
  exact ⟨fun ⟨i,a,b⟩ => ⟨⟨_,a⟩,⟨_,b⟩⟩, fun ⟨⟨i,a⟩,⟨j,b⟩⟩ => ⟨(i,j),a,b⟩⟩

theorem NZ.mul {t u : Ten P K} (ht : t.NZ) (hu : u.NZ) : (t*u).NZ :=
  (mul_nz ..).mpr ⟨ht,hu⟩

variable [Nontrivial K]

@[simp] theorem pi_nz [Finite L] (t : L → Ten P K) : (pi t).NZ ↔ ∀ l, (t l).NZ := by
  let := Fintype.ofFinite L
  simp only [nz_iff,pi_val,finprod_eq_prod_of_fintype,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies]
  exact ⟨fun ⟨_,h⟩ l => ⟨_,h l⟩, fun h => ⟨fun l => (h l).choose,fun l => (h l).choose_spec⟩⟩

@[simp] theorem pow_nz (t : Ten P K) (n : ℕ) :
    (t^n).NZ ↔ n ≠ 0 → t.NZ :=
  (pi_nz (fun _ : Fin n => t)).trans ⟨fun h e => h ⟨0,Nat.pos_of_ne_zero e⟩, by
    rintro h ⟨i,hi⟩; exact h (by omega)⟩

theorem NZ.pow {t : Ten P K} (ht : t.NZ) (n : ℕ) : (t^n).NZ :=
  (pow_nz ..).mpr fun _ => ht

end

end Ten

/-- Separable kernel from one box to another -/
@[ext] structure Ker (b c : Box P) (K : Type) [CommMonoid K] where
  val : b.I → c.I → K
  sep : (b.fmt.prod c.fmt).Sep (fun z => val z.1 z.2)

/-- Kernel action -/
def Ker.act {b c : Box P} [CommSemiring K] (k : Ker b c K) (u : b.I → K) :
    c.I → K := fun j => ∑ᶠ i, u i * k.val i j

/-- Restriction relation -/
def Ten.Res [CommSemiring K] (t u : Ten P K) : Prop :=
  ∃ k : Ker u.toBox t.toBox K, k.act u.val = t.val

instance [CommSemiring K] : LE (Ten P K) := ⟨Ten.Res⟩

theorem Ten.le_def [CommSemiring K] (t u : Ten P K) :
    t ≤ u ↔ ∃ k : Ker u.toBox t.toBox K, k.act u.val = t.val := Iff.rfl

open Classical in
/-- Standalone diagonal as the indicator of constant labels:
inputs indexed by one symbol in `I` per position in `s`.
Particularly useful for nonempty `s`. -/
@[instance_reducible] def Ten.diag (K : Type) [Zero K] [One K]
    (s : Finset P) (I : Type) [Finite I] : Ten P K :=
  (Box.legs ((↑) : s → P) (fun _ => I)).tensor fun x =>
    if ∃ i, x = fun _ => i then (1:K) else 0

open Classical in
@[instance_reducible] def Ten.wire (K : Type) [Zero K] [One K]
    (p q : P) (I : Type) [Finite I] : Ten P K :=
  ((Box.leg p I).prod (Box.leg q I)).tensor fun x => if x.1 = x.2 then 1 else 0

theorem Ten.wire_val [Zero K] [One K] (p q : P) (I : Type) [Finite I] [DecidableEq I] (x) :
    (wire K p q I).val x = if x.1 = x.2 then 1 else 0 := by
  unfold wire Box.tensor
  dsimp only
  split <;> simp_all

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
