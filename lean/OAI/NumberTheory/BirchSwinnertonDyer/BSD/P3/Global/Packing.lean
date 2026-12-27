module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mat.Kronecker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P3.Global

open SharedCat

universe d v' r v u

/-! ## Cells -/

/-- A closed cube with rational side length, contained in the unit cube. -/
@[ext]
structure Cell (d : Type) where
  lo : d → ℝ
  side : ℝ
  lo_nonneg (i : d) : 0 ≤ lo i
  end_le (i : d) : lo i + side ≤ 1
  side_pos : 0 < side
  side_le : side ≤ 1
  rat : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ side = m / (n : ℝ)

namespace Cell

variable {d : Type}

def hi (q : Cell d) (i : d) : ℝ := q.lo i + q.side

lemma hi_le (q : Cell d) (i : d) : q.hi i ≤ 1 := q.end_le i

lemma lo_lt (q : Cell d) (i : d) : q.lo i < q.hi i :=
  lt_add_of_pos_right _ q.side_pos

/-- Volume. -/
def vol [Fintype d] (q : Cell d) : ℝ := q.side ^ Fintype.card d

lemma vol_pos [Fintype d] (q : Cell d) : 0 < q.vol := pow_pos q.side_pos _

/-- Disjoint interiors, formulated in terms of endpoints. -/
def Apart (q q' : Cell d) : Prop :=
  ∃ i, q.hi i ≤ q'.lo i ∨ q'.hi i ≤ q.lo i

theorem Apart.symm {q q' : Cell d} (h : q.Apart q') : q'.Apart q := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.symm⟩

/-- The points `θ x + t` for endpoints x of q are close to those of q'. -/
def Close (q q' : Cell d) (δ θ : ℝ) (t : d → ℝ) : Prop :=
  ∀ i, |q'.lo i - (θ * q.lo i + t i)| ≤ δ * θ ∧
       |q'.hi i - (θ * q.hi i + t i)| ≤ δ * θ

end Cell

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ## Actions -/

-- Universes d, v' for action target categories may differ; we will have them
-- occurring only together as universe parameters.

/-- A transport operator (e.g., acting after rational realization in the
sheaves on the slice over some probe). -/
structure Action (W : C) where
  D : Type d
  [cat : Category.{v'} D]
  [ab : Abelian D]
  F : C ⥤ D
  [add : F.Additive]
  [lim : PreservesFiniteLimits F]
  [colim : PreservesFiniteColimits F]
  f : F.obj W ⟶ F.obj W
  slope : ℝ
  slope_pos : 0 < slope
  slope_le : slope ≤ 1


/-- Finite array. -/
abbrev arr (X : C) (ι : Type) [Fintype ι] := ⨁ (fun _ : ι => X)

namespace Action

attribute [instance] cat ab add lim colim

variable {W : C} (a : Action W)

/-- Operator takes X into Y after exact functor. -/
def Sends (X Y : Subobject W) : Prop :=
  a.F.map X.arrow ≫ a.f ≫ a.F.map (cokernel.π Y.arrow) = 0

/-- Diagonal action. -/
def diag (ι : Type) [Fintype ι] : a.F.obj (arr W ι) ⟶ a.F.obj (arr W ι) :=
  ∑ i : ι, a.F.map (biproduct.π (fun _ : ι => W) i) ≫ a.f ≫
    a.F.map (biproduct.ι (fun _ : ι => W) i)

/-- Diagonal operator takes X into Y. -/
def SendsArray {ι : Type} [Fintype ι] (X Y : Subobject (arr W ι)) : Prop :=
  a.F.map X.arrow ≫ a.diag ι ≫ a.F.map (cokernel.π Y.arrow) = 0

end Action

/-! ## Cell tests -/

/-- Matrices for testing cells in a given block. -/
structure Test (R : Type r) [Ring R] (d : Type) where
  out : Mat R
  src (q : Cell d) : Mat R
  tgt (q : Cell d) : Mat R
  j (q : Cell d) : src q ⟶ out
  p (q : Cell d) : tgt q ⟶ tgt q
  idem (q) : p q ≫ p q = p q
  separates {ι : Type} [Fintype ι] (q : ι → Cell d)
      (h : Pairwise (fun i k => (q i).Apart (q k))) (i : ι) :
    ∃ f : out ⟶ out, j (q i) ≫ f = j (q i) ∧ ∀ k ≠ i, j (q k) ≫ f = 0

variable {R : Type r} [Ring R] {d : Type}

namespace Test

variable (t : Test R d)

/-- Image cut realized on a probe. -/
def J (q : Cell d) (X : RObj R C) : Subobject (arr X.X t.out) :=
  imageSubobject (X.eval.map (t.j q))

/-- Idempotent acting on a probe. -/
def P (q : Cell d) (X : RObj R C) : arr X.X (t.tgt q) ⟶ arr X.X (t.tgt q) :=
  X.eval.map (t.p q)

end Test

variable {I : Type} (σ : Supports I R)

/-- Family of tests in disjoint blocks. -/
structure Tests where
  d : Type
  [finite : Fintype d]
  L : Type
  [uncountable : Uncountable L]
  b : L → Block I
  disjoint : Pairwise (fun i k => Disjoint (b i).s (b k).s)
  t (l : L) : Test (σ.R (b l).s) d
  β : L → ℝ

attribute [instance] Tests.uncountable Tests.finite

variable {σ}

namespace Tests

variable (T : Tests σ) (W : RObj R C)

abbrev J (l : T.L) (q : Cell T.d) : Subobject (arr W.X (T.t l).out) :=
  (T.t l).J q (σ.on _ W)

/-- Idempotent pulled up to ambient ring. -/
abbrev p (l : T.L) (q : Cell T.d) :=
  (Mat.prolong (σ.R (T.b l).s).subtype).map ((T.t l).p q)

/-- Length identity for a single block; both lengths are needed. -/
structure Computes (S : System σ) (j : ℤ) (r : Len C ℝ) (e : Len C ℝ≥0∞)
    (B : Block I) {d : Type} [Fintype d] (t : Test (σ.R B.s) d) : Prop where
  rank (q) (X : RObj (σ.R B.s) C) :
    r.size (t.J q X) + q.vol * r ((S.H B j).obj X) = r.rk (t.P q X)
  entropy (q) (X : RObj (σ.R B.s) C) (hx : r X.X = 0) :
    (e.size (t.J q X)).toReal + q.vol * (e ((S.H B j).obj X)).toReal =
      (e.rk (t.P q X)).toReal

/-- Source costs for transport. -/
structure Source (r : Len C ℝ) (w ε : ℝ) where
  δ : T.L → ℝ
  pos (l) : 0 < δ l
  minus (l : T.L) (q : Cell T.d) : Subobject (arr W.X (T.t l).out)
  le (l q) (h : q.side = w) : minus l q ≤ T.J W l q
  bound (l q) (h : q.side = w) :
    r.size (T.J W l q) ≤ r.size (minus l q) + q.vol * ε

variable {T W} {r : Len C ℝ} {w ε : ℝ}

/-- Actions approximating the affine motions on the source cuts.
We require transport for a nonempty finite list of blocks. -/
def Source.Moves (s : T.Source W r w ε)
    (l : Finset T.L) (a : Action W.X) (t : T.L → T.d → ℝ) : Prop :=
  ∀ i ∈ l, (∀ k, 0 ≤ t i k ∧ a.slope + t i k ≤ 1) ∧
    ∀ q q' : Cell T.d, q.side = w → q.Close q' (s.δ i) a.slope (t i) →
      a.SendsArray (s.minus i q) (T.J W i q')

end Tests

/-- Slot for the digit recovery conclusion. On the reference lattice it will read
"if a base-two sum of B digits is in X then the digits are in Y". -/
abbrev Binary (W : C) := ℕ → Subobject W → Subobject W → Prop

/-- Packing requirements on a test family. -/
structure Tests.Good (T : Tests σ) (S : System σ) (W : RObj R C) (r : Len C ℝ)
    (e : Len C ℝ≥0∞) (recovers : Binary W.X) (j : ℤ) : Prop where
  computes (i) : Tests.Computes S j r e (T.b i) (T.t i)
  rank (i q) : r.rk (W.eval.map (T.p i q)) = q.vol * T.β i
  pair (i k : T.L) (h : i ≠ k) (q) :
    r.rk (W.eval.map (Mat.kron (T.p i q) (T.p k q))) =
      r.rk (W.eval.map (T.p i q)) * r.rk (W.eval.map (T.p k q))
  recovery (w : ℝ) (h : 0 < w) (h' : w ≤ 1) (ε : ℝ) (he : 0 < ε) :
    ∃ s : T.Source W r w ε, ∀ (l : Finset T.L), l.Nonempty →
      ∀ (B : ℕ), 0 < B →
        ∀ (X Y : Subobject W.X),
          (∀ (a : Action.{d,v'} W.X), (1/2)^B ≤ a.slope →
            ∀ t, s.Moves l a t → a.Sends X Y) →
          recovers B X Y

/-- Transport and packing in every nonnegative degree. -/
def System.Packing (S : System σ) (W : RObj R C) (r : Len C ℝ) (e : Len C ℝ≥0∞)
    (recovers : Binary W.X) : Prop :=
  ∀ j : ℤ, 0 ≤ j → ∃ T : Tests σ, Tests.Good.{d,v'} T S W r e recovers j

end BSD.P3.Global

end
end OAI.NumberTheory.BirchSwinnertonDyer
