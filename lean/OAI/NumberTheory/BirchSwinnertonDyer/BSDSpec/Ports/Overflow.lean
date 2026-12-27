module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Inventory

/-!
# Widths of the Laurent inventory

`Inventory.Headroom`: three requirements on an inventory (in the presence
of `Inventory.Rules`). Log-cutoff r corresponds to cutoff exp r. In all
uniform bounds we fix the coefficient system X and test a, besides the inventory.

## Overflow

On each page, the joint projection π : ⊕ L_v → Y has the following properties.

* Above a threshold H in depth (inclusive), π preserves exact depth,
  identifying these tails, with inverse σ there.
  More precisely, each deep slot has a partner at the same depth,
  with the two columns supported on each other and entries a pair
  of inverse isomorphisms.
* Thus π descends to heads (< d) for d ≥ H.
  Here are two finite slicing conditions on such heads. Take the
  rectangle of π, rows the Y slots of depth < d, columns the L_v
  slots with depth in [k_v,d), for any vector k of integers ≤ d.
  This is a finite matrix (`Dock.small`, Y depths nonnegative).
  When total k is low (≤ −H), it is split epi.
  When total k is high (≥ H), it is split mono.
* An inverse rectangle can be taken from **one** matrix q for all
  such d (k fixed), with deep columns as in σ starting at depth
  max(H, max k). Equivalently for our purposes this q can be regarded
  just on rows of depth ≥ k_v at each v; rows below can be
  filled with zeros.
* H positive, O(1 + cutoff). One slot per integer depth in each L_v.
  In Y at most (#places + 1) slots per depth.
* Joint archimedean cost uniformity for the entries of π, σ and the
  chosen splittings q: as `Board.Weigh` with weight zero and size
  |r| + lg input depth + lg output depth (plus sum of lg k_v for q).

We formulate this entirely as **matrix identities and witness
existence** (not e.g. quantifying over infinite streams of elements).
Everything here uses matrices of **integral** maps (`Grain.Map`).
We give identities on their archimedean components; they then hold on
the lattice and reductions as well, by the defining properties:
additivity of `Board.draw`, compatibility of arrows with inclusion
and reduction, and mono/epi respectively.

## Gauged

The L_v slots have constant `Board.rank`: normalized coefficient rank
times product of normalized spoke integrals. Each normalization
divides by the reference width b.

## Faired

As the per-page niceness of slots, with uniformity also in r:
we use the proxy integer ⌈exp |r|⌉ + |depth| instead of depth
(so lg, up to additive and multiplicative constants, tracks |r| + lg depth).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSDSpec.Ports

open Laurent

variable {P : Plaza} {Λ : Alphabet P} {B : Board Λ ℝ}

namespace Overflow

/-! X indexes columns (joint L), Y rows of the projection. -/

variable {ι κ : Type}

open scoped Classical in
def delta (X : ι → Grain B) (i' i : ι) : (X i).arch ⟶ (X i').arch :=
  if h : i = i' then eqToHom (congrArg (fun k => (X k).arch) h) else 0

variable (X : ι → Grain B) (Y : κ → Grain B)
variable (p : ∀ j i, (X i).Map (Y j)) (s : ∀ i j, (Y j).Map (X i))

def Partners (i : ι) (j : κ) : Prop :=
  ((p j i).arch ≫ (s i j).arch) = 𝟙 _ ∧
  ((s i j).arch ≫ (p j i).arch) = 𝟙 _ ∧
  (∀ j', j' ≠ j → (p j' i).arch = 0) ∧
  (∀ i', i' ≠ i → (s i' j).arch = 0)

variable {V : Type} [Fintype V]

/-- Entry cost (tameness with budget exponent n and ambient size |r|). -/
def Cost (n : ℕ) (r : ℝ) (x y : ℤ) {U W : Grain B} (f : U.Map W) : Prop :=
  ∀ h : ℝ, 1 ≤ h →
    B.cost f.arch ((2 + (|r| + lg x + lg y + h))^n) ≤ ENNReal.ofReal (Real.exp (-h))

def size (r : ℝ) (k : V → ℤ) : ℝ :=
  |r| + ∑ v, lg (k v)

variable (q : ∀ i j, (Y j).Map (X i))

/-- On rows R and columns C, p has right inverse q. -/
def Right (C : ι → Prop) (R : κ → Prop) : Prop :=
  ∃ t : Finset ι, (∀ i, i ∈ t ↔ C i) ∧
    ∀ j j', R j → R j' →
      (∑ i ∈ t, (q i j).arch ≫ (p j' i).arch) = delta Y j' j

/-- On rows R and columns C, p has left inverse q. -/
def Left (C : ι → Prop) (R : κ → Prop) : Prop :=
  ∃ t : Finset κ, (∀ j, j ∈ t ↔ R j) ∧
    ∀ i i', C i → C i' →
      (∑ j ∈ t, (p j i).arch ≫ (q i' j).arch) = delta X i' i

def Mild (x : ι → ℤ) (y : κ → ℤ) (n : ℕ) (r : ℝ) (H : ℤ) (k : V → ℤ) : Prop :=
  (∀ i j, Cost n (size r k) (y j) (x i) (q i j)) ∧
  ∀ i j, H ≤ y j → (∀ v, k v ≤ y j) → (q i j).arch = (s i j).arch

structure Pattern (v : ι → V) (x : ι → ℤ) (y : κ → ℤ) (n : ℕ) (r : ℝ) (H : ℤ) : Prop where
  costP (j i) : Cost n r (x i) (y j) (p j i)
  costS (i j) : Cost n r (y j) (x i) (s i j)
  deepX (i) : H ≤ x i → ∃ j, x i = y j ∧ Partners X Y p s i j
  deepY (j) : H ≤ y j → ∃ i, x i = y j ∧ Partners X Y p s i j
  low (k : V → ℤ) : ∑ w, k w ≤ -H →
    ∃ q, Mild X Y s q x y n r H k ∧
      ∀ d, H ≤ d → (∀ w, k w ≤ d) →
        Right X Y p q (fun i => k (v i) ≤ x i ∧ x i < d) (fun j => y j < d)
  high (k : V → ℤ) : H ≤ ∑ w, k w →
    ∃ q, Mild X Y s q x y n r H k ∧
      ∀ d, H ≤ d → (∀ w, k w ≤ d) →
        Left X Y p q (fun i => k (v i) ≤ x i ∧ x i < d) (fun j => y j < d)

end Overflow

variable {M : Menu} {S : Finset Nat.Primes}
variable {C : Chamber Λ} {D : Dock C.Z} {V : Type} [Fintype V]

/-- Page condition. -/
def Overflow.Page {L : V → Reel C D} {Y : Reel C D}
    (π : ∀ v, Roll (L v) Y) (σ : ∀ v, Roll Y (L v)) (n : ℕ) (r : ℝ) (H : ℤ) : Prop :=
  (∀ v, Function.Bijective (L v).d) ∧
  (∀ d, Nonempty ({j // Y.d j = d} ↪ Option V)) ∧
  Overflow.Pattern (fun i : Σ v, (L v).ι => (L i.1).slot i.2) Y.slot
    (fun j i => (π i.1).entry j i.2)
    (fun i j => (σ i.1).entry i.2 j)
    (fun i => i.1) (fun i => (L i.1).d i.2) Y.d n r H

def Overflow.proxy (r : ℝ) (d : ℤ) : ℤ := ⌈Real.exp |r|⌉ + |d|

/-- Joint niceness for a family of reels. -/
def Overflow.Fair (L : ℝ → Reel C D) (Ω : Grain C.R) : Prop :=
  let slot := fun i : Σ r, (L r).ι => (L i.1).slot i.2
  let d := fun i : Σ r, (L r).ι => Overflow.proxy i.1 ((L i.1).d i.2)
  Grain.Layered slot Ω d ∧ Grain.Gentle slot d

variable (I : Inventory M S C D V)

/-- Width pattern uniformly across the inventory. -/
def Inventory.Overflow : Prop :=
  ∀ X a, ∃ (c : ℝ) (n : ℕ), ∀ r, ∃ H : ℤ, 0 < H ∧ H ≤ c * (1 + Real.exp r) ∧
    Overflow.Page (I.π X a r) (I.σ X a r) n r H

def Inventory.Gauged (b : ℝ) : Prop :=
  ∀ X a r v i,
    (C.R.rank ((I.L X a r v).slot i).arch).toReal =
      Fintype.card (M.systemOf X).ι / b *
        ∏ j ∈ a.face.erase a.root, (∫ t, a.wind j t) / b

def Inventory.Faired (Ω : Grain C.R) : Prop :=
  ∀ X a, Overflow.Fair (I.Y X a) Ω ∧
    ∀ v, Overflow.Fair (fun r => I.L X a r v) Ω

structure Inventory.Headroom (b : ℝ) (Ω : Grain C.R) : Prop where
  overflow : I.Overflow
  gauged : I.Gauged b
  faired : I.Faired Ω

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
