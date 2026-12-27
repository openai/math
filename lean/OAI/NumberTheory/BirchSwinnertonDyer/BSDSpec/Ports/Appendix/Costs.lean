module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory BSDSpec Laurent Filter MeasureTheory
open scoped ENNReal Topology

variable {P : Plaza} {L : Alphabet P}

/-! ## The capacity determinant -/

section

variable {k : Type} [RCLike k] {B : Board L k}

def dyadic (p : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((√2)⁻¹ ^ j) * p (2 ^ j)

section

variable {X Y : B.C}

/-- Size ω of the operator scaled by exp t. -/
def sizeAt (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞ :=
  dyadic fun x => B.cost f (-(t + Real.log x))

/-- The dyadic series bounding the error in the radius average. -/
def dyadicWidth (T : B.Test X) (f : X ⟶ X) (R : ℝ) : ℝ≥0∞ :=
  dyadic fun x => T.width f (x * (16 * R))

/-- A pivot. -/
def Perturbs (f : X ⟶ X) : Prop := B.Nuclear (f - 𝟙 X)

end

section

variable {I : Type} {X : I → B.C}

def JointCost (f : ∀ i, X i ⟶ X i) : Prop :=
  ∃ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∑' i, B.cost (f i - 𝟙 _) (-t) ≤ ENNReal.ofReal ((2+t)^n)

/-- Diagonal action, determined by its projections. -/
def IsDiag (f : ∀ i, X i ⟶ X i) (F : B.basket X ⟶ B.basket X) : Prop :=
  ∀ i, F ≫ B.proj X i = B.proj X i ≫ f i

end

variable (B)

/-- Regular iff the log determinant is finite, by definition;
`P_f(t)` on isomorphisms is `cost (inv f) t`. -/
structure DetRules : Prop where
  price {X : B.C} (f : X ⟶ X) : Perturbs f → B.Priceable f
  width : B.WidthRule
  width_error {X : B.C} (f : X ⟶ X) [IsIso f] (T : B.Test X) :
    Perturbs f → T.IsNuclear → T.Captures f → ∀ R : ℝ, 1 ≤ R →
    dyadicWidth T f R < ∞ ∧
    |(B.logDet f).toReal - T.average f R| ≤ 9 * (dyadicWidth T f R).toReal / √R
  inv_rule {X : B.C} (f : X ⟶ X) [IsIso f] : Perturbs f →
    Perturbs (inv f) ∧ B.logDet (inv f) = -B.logDet f
  conjugate {X Y : B.C} (f : X ⟶ X) (e : X ≅ Y) : Perturbs f →
    Perturbs (e.inv ≫ f ≫ e.hom) ∧ B.logDet (e.inv ≫ f ≫ e.hom) = B.logDet f
  comp {X : B.C} (f g : X ⟶ X) : Perturbs f → Perturbs g →
    Perturbs (f ≫ g) ∧ B.logDet (f ≫ g) = B.logDet f + B.logDet g
  finite {X : B.C} (a : X ⟶ X) : B.Nuclear a → ∀ t, sizeAt a t < ∞
  finite_lift {X : B.C} (f : X ⟶ X) [IsIso f] : Perturbs f →
    ∀ t, 1 ≤ t → B.cost (inv f) t < ∞
  bound {X : B.C} (f : X ⟶ X) [IsIso f] : Perturbs f →
    |(B.logDet f).toReal + (B.cost (inv f - 𝟙 X) 0).toReal| ≤
      40 * (sizeAt (f - 𝟙 X) 0).toReal
  perturb {X : B.C} (f g : X ⟶ X) [IsIso f] [IsIso g] :
    Perturbs f → Perturbs g → ∀ t, 2 ≤ t →
    B.Nuclear (g - f) ∧
    |(B.logDet g).toReal - (B.logDet f).toReal - (B.cost (inv f) t).toReal| ≤
      100 * ((sizeAt (g - f) t).toReal + 2 * (B.cost (inv g) (t-1)).toReal)
  usc {X : B.C} (f : ℕ → (X ⟶ X)) (g : X ⟶ X) :
    (∀ n, Perturbs (f n)) → Perturbs g →
    Tendsto (fun n => sizeAt (f n - g) 0) atTop (𝓝 0) →
    ∀ c : EReal, B.logDet g < c → ∀ᶠ n in atTop, B.logDet (f n) < c
  /-- Finite direct sums are included in `product`. -/
  finite_sum {I : Type} [Finite I] {X : I → B.C} (f : ∀ i, X i ⟶ X i) :
    (∀ i, Perturbs (f i)) → JointCost f
  product {I : Type} [Countable I] {X : I → B.C} (f : ∀ i, X i ⟶ X i) :
    JointCost f → ∃ F, IsDiag f F ∧ Perturbs F ∧
      HasSum (fun i => B.logDet (f i)) (B.logDet F)
  unitriangular {n : ℕ} (X : Fin n → B.C) (F : B.basket X ⟶ B.basket X)
      (b : ∀ i j, X i ⟶ X j) :
    (∀ j, F ≫ B.proj X j = B.proj X j + ∑ i ∈ Finset.Iio j, B.proj X i ≫ b i j) →
    Perturbs F → B.logDet F = 0

end

/-! ## Disk identity -/

variable {B : Board L ℂ}

section

variable {X V : B.C} (g : V ≅ X) (a : ℕ → (X ⟶ X))

/-- Identity plus the series `a`. -/
def seriesAt (z : ℂ) : X ⟶ X := 𝟙 X + ∑' k, z^k • a k

/-- Its log determinant. -/
def seriesDet (z : ℂ) : EReal := B.logDet (seriesAt a z)

/-- The isomorphism from V- to X-coefficients given by applying g and multiplying
by identity plus `a`, then reducing modulo the n-th power of the variable.
The condition determines J, by the projections. -/
def IsJet (n : ℕ) (J : B.basket (fun _ : Fin n => V) ≅ B.basket (fun _ : Fin n => X)) :
    Prop :=
  ∀ j, J.hom ≫ B.proj _ j = B.proj _ j ≫ g.hom +
    ∑ i ∈ Finset.Iic j, B.proj _ i ≫ g.hom ≫ a (j.val - i.val)

/-- Lift cost (when the jet exists). -/
def jetCost (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ J, ⨆ _ : IsJet g a n J, B.cost J.inv t

def jetRate (t : ℝ) : ℝ≥0∞ :=
  ⨆ n, ⨆ _ : 0 < n, jetCost g a n t / n

/-- Increment = asymptotic lift cost per slot. -/
structure JetLaw (D : ℝ) (r : ℕ) : Prop where
  exists_jet (n : ℕ) : ∃ J, IsJet g a n J
  fixed_scale (t : ℝ) :
    Tendsto (fun n => jetCost g a n t / n) atTop (𝓝 (jetRate g a t))
  iterated : Tendsto (jetRate g a) atTop (𝓝 (ENNReal.ofReal D))
  logarithmic :
    Tendsto (fun n => jetCost g a n (2 * Real.log n) / n) atTop (𝓝 (ENNReal.ofReal D))
  moving (t : ℕ → ℝ) : Tendsto t atTop atTop →
    Tendsto (fun n => t n ^ r / n) atTop (𝓝 0) →
    Tendsto (fun n => jetCost g a n (t n) / n) atTop (𝓝 (ENNReal.ofReal D))

/-- Increment conclusions at a regular center. -/
structure DiskLaw (r : ℕ) : Prop where
  ae : ∀ᵐ z ∂(circle 0 1), seriesDet a z ≠ ⊥
  integrable : Integrable (fun z => (seriesDet a z).toReal) (circle 0 1)
  nonneg : 0 ≤ increment (seriesDet a) 0 1
  limits {W : B.C} (e : W ≅ X) : JetLaw e a (increment (seriesDet a) 0 1) r

end

variable (B)

/-- Jensen formula on one closed disk, and plurisubharmonicity.
For subharmonicity on an open set given compatible expansions, see the
results about local germs. -/
structure DiskRules : Prop where
  identity {X W : B.C} (a : ℕ → (X ⟶ X)) (e : W ≅ X) (C : ℝ) (r : ℕ) :
    E9 a e C r →
    (∀ z : ℂ, ‖z‖ ≤ 1 → Summable (fun k => z^k • a k) ∧ Perturbs (seriesAt a z)) ∧
    UpperSemicontinuousOn (seriesDet a) {z | ‖z‖ ≤ 1} ∧
    (seriesDet a 0 ≠ ⊥ → DiskLaw a r)
  affine {X : B.C} {n : ℕ} (f : X ⟶ X) (a : Fin n → (X ⟶ X)) :
    let F := fun z : Fin n → ℂ => f + ∑ i, z i • a i
    ((∀ z, Perturbs (F z)) ↔ Perturbs f ∧ ∀ i, B.Nuclear (a i)) ∧
    ((∀ z, Perturbs (F z)) →
     UpperSemicontinuous (fun z => B.logDet (F z)) ∧
     ∀ p q : Fin n → ℂ, Subharmonic (fun z : ℂ => B.logDet (F (p + z • q))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
