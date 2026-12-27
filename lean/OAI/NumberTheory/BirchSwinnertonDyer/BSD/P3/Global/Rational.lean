module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

universe d v' r v u


/-- Cell with rational lower coordinates too. -/
structure RCell (d : Type) extends Cell d where
  lo_rat (i) : ∃ r : ℚ, lo i = r

instance {d : Type} : Coe (RCell d) (Cell d) where coe := RCell.toCell

open Real Filter Topology

/-- Unit interval for log slopes. -/
structure Window where
  top : ℝ
  nonpos : top ≤ 0

def Window.has (w : Window) (θ : ℝ) := log θ ∈ Set.Icc (w.top - 1) w.top

/-- Sequence of digit lengths and slope windows. -/
structure Wallet where
  B : ℕ → ℕ
  pos (i) : 0 < B i
  large : Tendsto B atTop atTop
  p : ℕ → ℝ
  lo (i) : exp 1 ≤ p i
  small : Tendsto (fun i => log (log (p i)) / B i) atTop (𝓝 0)
  count : ℕ → ℕ
  size (i) : count i ≤ p i
  window (i) : Fin (count i) → Window

def Wallet.has (b : Wallet) (i : ℕ) (θ : ℝ) :=
  ∃ j, (b.window i j).has θ

def Cell.Nearby {d : Type} (q q' : Cell d) (δ θ : ℝ) (z : d → ℝ) : Prop :=
  ∀ i, |q'.lo i - (θ * q.lo i + z i)| < δ * θ ∧
       |q'.hi i - (θ * q.hi i + z i)| < δ * θ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Slot for a digit-recovery test. -/
abbrev RecoverySlot (W : C) := ℕ → Subobject W → Subobject W → Prop

/-- Matrices for testing cells in a given block. -/
structure RTest (R : Type r) [Ring R] (d : Type) where
  out : Mat R
  src (q : RCell d) : Mat R
  tgt (q : RCell d) : Mat R
  j (q : RCell d) : src q ⟶ out
  p (q : RCell d) : tgt q ⟶ tgt q
  idem (q) : p q ≫ p q = p q

variable {R : Type r} [Ring R] {d : Type}

namespace RTest

variable (t : RTest R d)

/-- Image cut realized on a probe. -/
def J (q : RCell d) (X : RObj R C) : Subobject (arr X.X t.out) :=
  imageSubobject (X.eval.map (t.j q))

/-- Idempotent acting on a probe. -/
def P (q : RCell d) (X : RObj R C) : arr X.X (t.tgt q) ⟶ arr X.X (t.tgt q) :=
  X.eval.map (t.p q)

end RTest

variable {I : Type} (σ : Supports I R)

/-- Family of tests in disjoint blocks. -/
structure RTests where
  d : Type
  [finite : Fintype d]
  L : Type
  [uncountable : Uncountable L]
  b : L → Block I
  disjoint : Pairwise (fun i k => Disjoint (b i).s (b k).s)
  t (l : L) : RTest (σ.R (b l).s) d
  β : L → ℝ

attribute [instance] RTests.uncountable RTests.finite

variable {σ}

namespace RTests

variable (T : RTests σ) (W : RObj R C)

abbrev J (l : T.L) (q : RCell T.d) : Subobject (arr W.X (T.t l).out) :=
  (T.t l).J q (σ.on _ W)

/-- Idempotent pulled up to ambient ring. -/
abbrev p (l : T.L) (q : RCell T.d) :=
  (Mat.prolong (σ.R (T.b l).s).subtype).map ((T.t l).p q)

/-- Length identity for a single block; both lengths are needed. -/
structure Computes (S : Series σ) (j : ℤ) (r : Len C ℝ) (e : Len C ℝ≥0∞)
    (B : Block I) {d : Type} [Fintype d] (t : RTest (σ.R B.s) d) : Prop where
  rank (q) (X : RObj (σ.R B.s) C) :
    r.size (t.J q X) + q.vol * r ((S.H B j).obj X) = r.rk (t.P q X)
  entropy (q) (X : RObj (σ.R B.s) C) (hx : r X.X = 0) :
    (e.size (t.J q X)).toReal + q.vol * (e ((S.H B j).obj X)).toReal =
      (e.rk (t.P q X)).toReal

/-- Source costs for transport. -/
structure Source (r : Len C ℝ) (w ε : ℝ) where
  δ : T.L → ℝ
  pos (l) : 0 < δ l
  minus (l : T.L) (q : RCell T.d) : Subobject (arr W.X (T.t l).out)
  le (l q) (h : q.side = w) : minus l q ≤ T.J W l q
  bound (l q) (h : q.side = w) :
    r.size (T.J W l q) ≤ r.size (minus l q) + q.vol * ε

variable {T W} {r : Len C ℝ} {w ε : ℝ}

/-- Family of actions at each fineness for a given list. -/
structure Source.Actions (s : T.Source W r w ε) (recovers : RecoverySlot W.X)
    (b : Wallet) {n : ℕ} (L : Fin n → T.L) where
  has : ℕ → Action.{d,v'} W.X → (Fin n → T.d → ℝ) → Prop
  maps {k a z} (h : has k a z) (i x) : 0 ≤ z i x ∧ a.slope + z i x ≤ 1
  transport (i q q') (hw : q.side = w) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ a z, has k a z → c ≤ a.slope →
      q.Nearby q' (s.δ (L i)) a.slope (z i) →
      a.SendsArray (s.minus (L i) q) (T.J W (L i) q')
  recovery (j k : ℕ) (X Y) :
    (∀ a z, has k a z → b.has j a.slope → a.Sends X Y) → recovers (b.B j) X Y

def Source.Use (s : T.Source W r w ε) (recovers : RecoverySlot W.X)
    (b : Wallet) : Prop :=
  ∀ n, 0 < n → ∀ L : Fin n → T.L, Function.Injective L →
    Nonempty (s.Actions.{d,v'} recovers b L)

variable (T C) in
/-- Direct sum condition. -/
def Independent : Prop :=
  ∀ (l : T.L) (X : RObj (σ.R (T.b l).s) C)
    {ι : Type} [Fintype ι] (q : ι → RCell T.d),
    Pairwise (fun i k => (q i).Apart (q k)) → ∀ (i : ι) (u : Finset ι), i ∉ u →
      (T.t l).J (q i) X ⊓ u.sup (fun k => (T.t l).J (q k) X) = ⊥

/-- Packing requirements on a test family. -/
structure Good (T : RTests σ) (S : Series σ) (W : RObj R C) (r : Len C ℝ)
    (e : Len C ℝ≥0∞) (recovers : RecoverySlot W.X) (j : ℤ) : Prop where
  computes (i) : Computes S j r e (T.b i) (T.t i)
  independent : T.Independent C
  rank (i q) : r.rk (W.eval.map (T.p i q)) = q.vol * T.β i
  pair (i k : T.L) (h : i ≠ k) (q) :
    r.rk (W.eval.map (Mat.kron (T.p i q) (T.p k q))) =
      r.rk (W.eval.map (T.p i q)) * r.rk (W.eval.map (T.p k q))
  recovery (w : ℝ) (h : 0 < w) (h' : w ≤ 1) (rat : ∃ q : ℚ, w = q)
      (ε : ℝ) (he : 0 < ε) :
    ∃ s : T.Source W r w ε, ∃ b, s.Use.{d,v'} recovers b

end RTests

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
