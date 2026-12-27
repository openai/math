module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board.PriceDisk


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal

open MeasureTheory TopologicalSpace

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Disk

variable {d : Closed} {i : Index} {W : Lens L i} {C : Canvas B}

/-! ### Differential and hypotheses -/

namespace Exact

/-- A single block of a perturbation. Values and coefficients on
positive-radius closed disks in unit coordinates.
Coefficients for point disks are junk. -/
structure Entry (X Y : B.C) where
  val : ℂ → (X ⟶ Y)
  coeff : Closed → ℕ → (X ⟶ Y)

variable {X Y Z : B.C}

def Entry.Expands (a : Entry X Y) : Prop :=
  ∀ d : Closed, 0 < d.r → ∀ z : ℂ, ‖z‖ < 1 →
    Tendsto (fun n => ∑ k ∈ Finset.range n, z^k • a.coeff d k)
      atTop (𝓝 (a.val (d.c + d.r * z)))

def Entry.plusId (a : Entry X X) : Entry X X where
  val z := a.val z + 𝟙 X
  coeff d k := a.coeff d k + if k = 0 then 𝟙 X else 0

def compose (a : Entry X Y) (b : Entry Y Z) (d : Closed) (n : ℕ) : X ⟶ Z :=
  ∑ p ∈ Finset.antidiagonal n, a.coeff d p.1 ≫ b.coeff d p.2

/-- The recurrence bound, applied to a particular block family.
Each coefficient cost at log-radius `-t - 2 log(k+1)`,
i.e. the unit cost after scaling by `exp(t) (k+1)^2`. -/
structure Good {X Y : ℤ → B.C} (a : ∀ j, Entry (X j) (Y j)) : Prop where
  expands (j) : (a j).Expands
  bound (d : Closed) (pos : 0 < d.r) :
    ∃ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      (∑' j, ∑' k : ℕ, (k+1 : ℝ≥0∞) * B.cost ((a j).coeff d k) (-t - 2 * Real.log (k+1))) ≤
        ENNReal.ofReal ((2+t)^m)

/-- The family on paired terms. Indexed via the canvas for
convenience: each R j just means a Banach object (C.base is
an equivalence), with specified disk germ realizations.

Differential in degree j+1 on R j ⊕ R (j+1) has columns
(a j, b j) and (id + k (j+1), c (j+1)).
-/
structure Family (C : Canvas B) where
  R : ℤ → C.C
  a : ∀ j, Entry (C.base (R j)) (C.base (R (j+1)))
  b : ∀ j, Entry (C.base (R j)) (C.base (R (j+1+1)))
  c : ∀ j, Entry (C.base (R j)) (C.base (R (j+1)))
  k : ∀ j, Entry (C.base (R j)) (C.base (R j))

variable (F : Family C)

def Family.p (j) := (F.k j).plusId

def Family.rows : Rows B :=
  ⟨fun j => C.base (F.R j), fun j => (F.p j).val⟩

/-- Formal square zero. -/
structure Formal (d : Closed) : Prop where
  aa (j n) :
    compose (F.a j) (F.a (j+1)) d n + compose (F.b j) (F.p (j+1+1)) d n = 0
  ab (j n) :
    compose (F.a j) (F.b (j+1)) d n + compose (F.b j) (F.c (j+1+1)) d n = 0
  pa (j n) :
    compose (F.p j) (F.a j) d n + compose (F.c j) (F.p (j+1)) d n = 0
  pb (j n) :
    compose (F.p j) (F.b j) d n + compose (F.c j) (F.c (j+1)) d n = 0

/-- Compatible formally square-zero expansions with recurrence bound;
global growth; decay on a sector slightly wider than the quarter-plane. -/
structure Hyp : Prop where
  formal (d : Closed) (pos : 0 < d.r) : Formal F d
  a : Good F.a
  b : Good F.b
  c : Good F.c
  k : Good F.k
  growth : F.rows.Growth
  sector : ∃ c : ℝ, 1 < c ∧ ∃ m : ℕ, ∀ z : ℂ, |z.im| < c * z.re →
    ∀ t : ℝ, 0 ≤ t →
      F.rows.jointCost z t ≤ ENNReal.ofReal ((2+t)^m / (1+‖z‖)^2)

/-! ### Disk complexes -/

/-- Complex on paired terms. -/
structure Kit {D : Type 1} [LargeCategory D] [Abelian D] (R : ℤ → D) where
  a : ∀ j, R j ⟶ R (j+1)
  b : ∀ j, R j ⟶ R (j+1+1)
  c : ∀ j, R j ⟶ R (j+1)
  p : ∀ j, R j ⟶ R j
  chain : CochainComplex D ℤ
  chart (j : ℤ) : chain.X (j+1) ≅ R j ⊞ R (j+1)
  block (j : ℤ) :
    (chart j).inv ≫ chain.d (j+1) (j+1+1) ≫ (chart (j+1)).hom =
      biprod.desc (biprod.lift (a j) (b j)) (biprod.lift (p (j+1)) (c (j+1)))

abbrev Family.Form (H : Water C W) (d : Closed) :=
  Kit fun j => (H.O d).obj (F.R j)

/-- There exists a disk complex on germs, with action on charts by
the given coefficients; Euler with finite total length. The rule on
representatives pins its differential uniquely. -/
def Plain (H : Water C W) (d : Closed) (v : ℝ) : Prop :=
  ∃ K : F.Form H d, Euler W K.chain v ∧
    ∀ p : Chart d, ∀ j,
      H.ActsAt p (here p (F.a j).coeff) (K.a j) ∧
      H.ActsAt p (here p (F.b j).coeff) (K.b j) ∧
      H.ActsAt p (here p (F.c j).coeff) (K.c j) ∧
      H.ActsAt p (here p (F.p j).coeff) (K.p j)

/-- Same, after substitution. Only act on charts within U; these
are cofinal. -/
def Pulled (H : Water C W) (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ) (v : ℝ) : Prop :=
  ∃ K : F.Form H d, Euler W K.chain v ∧
    ∀ p : Chart d, p.plate.set ⊆ U → ∀ j,
      H.ActsAt p (after p g (F.a j).coeff) (K.a j) ∧
      H.ActsAt p (after p g (F.b j).coeff) (K.b j) ∧
      H.ActsAt p (after p g (F.c j).coeff) (K.c j) ∧
      H.ActsAt p (after p g (F.p j).coeff) (K.p j)

/-! ### Fold -/

abbrev Slice (i : ZMod 2) := {j : ℤ // (j : ZMod 2) = i}

def step {i} (j : Slice i) : Slice (i+1) := ⟨j.val+1, by simp [j.property]⟩

def Family.lane (i : ZMod 2) : B.C :=
  B.basket fun j : Slice i => C.base (F.R j)

def Family.proj {i} (j : Slice i) : F.lane i ⟶ C.base (F.R j) :=
  B.proj (fun j : Slice i => C.base (F.R j)) j

abbrev Family.Fold := Grid B F.lane

/-- Folded differential pinned by coordinates. -/
structure Folded (z : ℂ) (G : F.Fold) : Prop where
  a (i : ZMod 2) (j : Slice i) : G.a i ≫ F.proj (step j) = F.proj j ≫ (F.a j).val z
  b (i : ZMod 2) (j : Slice i) : G.b i ≫ F.proj (step (step j)) = F.proj j ≫ (F.b j).val z
  c (i : ZMod 2) (j : Slice i) : G.c i ≫ F.proj (step j) = F.proj j ≫ (F.c j).val z
  p (i : ZMod 2) (j : Slice i) : G.p i ≫ F.proj j = F.proj j ≫ (F.p j).val z

/-! ### Scalar assertions -/

/-- Scalar regularity, with sharp normalization.
The bounded integral here says precisely that the area means on
`|z-H| ≤ H/2` are `O(H⁻²)` as `H → +∞`. -/
structure Stable : Prop where
  priceable (j z) : B.Priceable (F.rows.pivot j z)
  subharmonic (j) : Subharmonic (F.rows.u j)
  summability : Copolar fun z => F.rows.absSum z < ∞
  measurable : Measurable F.rows.absSum
  growth : ∃ n : ℕ, ∀ r : ℝ, 0 ≤ r →
    (∫⁻ z in Metric.closedBall 0 r, F.rows.absSum z) ≤ ENNReal.ofReal ((2+r)^n)
  sharp : ∃ C : ℝ, ∀ᶠ h : ℝ in atTop,
    (∫⁻ z in Metric.closedBall (h:ℂ) (h/2), F.rows.absSum z) ≤ ENNReal.ofReal C

/-! ### Conclusions -/

def RapidNear (G : ℂ → F.Fold) (z : ℂ) : Prop :=
  ∃ s ∈ 𝓝 z, Grid.WideApprox (fun w : s => G w)

/-- Whenever exact at z, with the numerical rapid approximation
on a neighborhood, the fold has torsion there and the potential
has that value in the strong sense. -/
def Values (μ : Mass) : Prop :=
  ∃ G : ℂ → F.Fold, (∀ z, Folded F z (G z)) ∧
    ∀ z, (G z).Acyclic → RapidNear F G z →
      μ.val {z} = 0 ∧
      ∃ τ, HasTorsionWide (G z) τ ∧ Near z F.rows.Φ τ ∧ ExpMean F.rows.Φ z τ

def Result (S : Spray B) : Prop :=
  ∀ F : Family S.C, Hyp F →
    Stable F ∧
    ∃ μ : Mass, Curvature F.rows.Φ μ ∧
      (∀ i d, Plain F (S.germ i) d (μ.val d.set)) ∧
      (∀ d U g, Substitution d U g →
        Counts d U g μ ∧ ∀ i, Pulled F (S.germ i) d U g (μ.integral (countZeros g d))) ∧
      Values F μ

end Exact
end Disk

/-- Curvature, normalization and values. -/
def PV : Prop :=
  ∀ T : TestSite, ∃ (P : Plaza) (L : Alphabet P) (B : Board L ℂ) (S : Disk.Spray B),
    L.S = T ∧ B.WidthRule ∧ Disk.Exact.Result S

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
