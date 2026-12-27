module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Limits Filter MeasureTheory TopologicalSpace BSDSpec Laurent
open Disk Exact
open scoped ENNReal Topology

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {X Y : B.C}

/-- Single smaller source, bounded coefficients and (e9) on each disk. -/
def Singly (a : Entry X Y) (U : Opens ℂ) : Prop :=
  ∃ W, ∃ e : W ≅ X, B.cost e.hom 0 = 0 ∧ ∀ d : Closed, d.set ⊆ U → 0 < d.r →
    Develops a d e ∧ ∃ t, ∀ k, B.cost (e.hom ≫ a.coeff d k) t = 0

/-- Re-expand on V after holomorphic change g. Coefficients by
Taylor substitution on each disk d of positive radius, using any
positive-radius disk e at the new center (disk in U). -/
structure ReExpansion (a : Entry X Y) (U : Opens ℂ) (g : ℂ → ℂ)
    (b : Entry X Y) (V : Opens ℂ) : Prop where
  expanded : Expanded b V
  eval (z : ℂ) (hz : z ∈ V) : b.val z = a.val (g z)
  coeff (d e : Closed) (hd : d.set ⊆ V) (pd : 0 < d.r) (he : e.set ⊆ U)
      (pe : 0 < e.r) (eq : e.c = g d.c) (n : ℕ) :
    b.coeff d n = (d.r : ℂ)^n • ∑ k ∈ Finset.range (n+1),
      (iteratedDeriv n (fun z => (g z - g d.c)^k) d.c / n.factorial) •
        (((e.r : ℂ)^k)⁻¹ • a.coeff e k)

/-- Not identically minus infinity on any component. -/
def Live (u : ℂ → EReal) (U : Opens ℂ) :=
  ∀ z ∈ U, ∃ w ∈ connectedComponentIn (U : Set ℂ) z, u w ≠ ⊥

/-- One-sided derivatives of circle means in log radius equal
the open and closed disk masses, respectively; circles may have
singular centers (the subtraction in `increment` then subtracts zero). -/
def Slopes (u : ℂ → EReal) (U : Opens ℂ) (μ : Measure ℂ) :=
  ∀ (z : ℂ) (x : ℝ), Metric.closedBall z (Real.exp x) ⊆ U →
    (∀ᵐ w ∂circle z (Real.exp x), u w ≠ ⊥) ∧
    Integrable (fun w => (u w).toReal) (circle z (Real.exp x)) ∧
    HasDerivWithinAt (fun t => increment u z (Real.exp t))
      (μ.real (Metric.ball z (Real.exp x))) (Set.Iio x) x ∧
    HasDerivWithinAt (fun t => increment u z (Real.exp t))
      (μ.real (Metric.closedBall z (Real.exp x))) (Set.Ioi x) x

/-- After substitution, mass on a disk is the multiplicity integral;
in an injective chart this is also the image mass. -/
def CountsMass (μ : Measure ℂ) (V : Opens ℂ) (g : ℂ → ℂ) (ν : Measure ℂ) :=
  ∀ d : Closed, d.set ⊆ V →
    (∀ w, {z ∈ d.set | g z = w}.Finite) ∧
    (∀ w, ∀ z ∈ d.set, analyticOrderAt (fun y => g y - w) z ≠ ⊤) ∧
    Measurable (countZeros g d) ∧ (∃ C, ∀ w, |countZeros g d w| ≤ C) ∧
    Integrable (countZeros g d) μ ∧
    ν.real d.set = (∫ w, countZeros g d w ∂μ) ∧
    (Set.InjOn g (V : Set ℂ) → ν d.set = μ (g '' d.set))

variable (S : Spray B)

/-- Measure of any closed disk is the cokernel length for
the injective action on germs there, for every precision ultrafilter.
The action is by Taylor multiplication in every relevant chart.
The measure is the curvature; see also the slopes description. -/
structure Occupied {A : S.C.C} (a : Entry (S.C.base A) (S.C.base A))
    (U : Opens ℂ) (μ : Measure ℂ) : Prop where
  riesz : Riesz (determinant a) U μ
  slopes : Slopes (determinant a) U μ
  length (i : Index) (d : Closed) (hd : d.set ⊆ U) :
    ∃ f : ((S.germ i).O d).obj A ⟶ ((S.germ i).O d).obj A,
      Mono f ∧ (S.W i).len (cokernel f) = μ d.set ∧
      ∀ p : Chart d, p.plate.set ⊆ U →
        (S.germ i).ActsAt p (here p a.plusId.coeff) f

structure Occupancy : Prop where
  singly {X Y : B.C} {a : Entry X Y} {U : Opens ℂ} :
    Expanded a U → Singly a U
  sums {X Y : B.C} {a : Entry X Y} {U : Opens ℂ} :
    Expanded a U → ∀ d : Closed, d.set ⊆ U → 0 < d.r → ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun k => z^k • a.coeff d k) (a.val (d.c + d.r*z))
  reExpand {X Y : B.C} {a : Entry X Y} {U V : Opens ℂ} {g : ℂ → ℂ} :
    Expanded a U → AnalyticOnNhd ℂ g V → Set.MapsTo g V U →
      ∃ b, ReExpansion a U g b V
  price {X : B.C} {a : Entry X X} {U : Opens ℂ} :
    Expanded a U →
      (∀ z ∈ U, B.Priceable (a.plusId.val z)) ∧ SubharmonicOn (determinant a) U
  constIso {X Y : S.C.C} (e : S.C.base X ≅ S.C.base Y) (i : Index) (d : Closed) :
    ∃ f : ((S.germ i).O d).obj X ⟶ ((S.germ i).O d).obj Y,
      IsIso f ∧ ∀ p : Chart d, (S.germ i).ActsAt p (fun k => if k = 0 then e.hom else 0) f
  kernel {A : S.C.C} {a : Entry (S.C.base A) (S.C.base A)} {U : Opens ℂ} :
    Expanded a U → Live (determinant a) U →
    ∃ μ, Occupied S a U μ ∧
      ∀ (V : Opens ℂ) (g : ℂ → ℂ), IsConnected (V : Set ℂ) → AnalyticOnNhd ℂ g V →
        Set.MapsTo g V U → (∃ x ∈ V, ∃ y ∈ V, g x ≠ g y) →
        ∃ b ν, ReExpansion a U g b V ∧ Occupied S b V ν ∧ CountsMass μ V g ν

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
