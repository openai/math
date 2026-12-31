module

public import OAI.NumberTheory.Langlands.FRep.Tower
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Formula
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Backdrop

/-!
# Logbook of orders

A short path to the three theorems of the introduction of Paper 9.
The theorem is in Closure.lean.

The `Statement` includes, among other things:

* Site and WD specifications (using Paper 7's Charter).
* Local conditions by period trivialization; identification with
  conditions from any finite coefficient model.
* Euler product and meromorphic continuation, with all factors
  computed on the actual pairs.
* Central order, mixed order.
* Artin multiplicity formulas, including an explicit description of
  the finite levels, transitions and actions.

We use the actual terminology of the rest of the project
(geometricity, weight, Selmer spaces, L-functions, etc.),
but pin down what it means by clauses in the very same theorem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Logbook

open ArithmeticGeometry.Langlands

open FinPlace
open scoped _root_.NumberField TensorProduct

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
variable [PeriodRings] [LocalWDData]

open WeightMonodromy.Charter

/-! ### Arithmetic anchors -/

/-- Conventions for field embeddings, levels, twists. -/
structure Arithmetic (ℓ : ℕ) [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F] :
    Prop where
  restriction {K L : Type} [Field K] [Field L] (i : ClosureHom K L) (g x) :
    i.bar (i.galMap g x) = g (i.bar x)
  places {K : Type} [Field K] [NumberField K] (i : F →+* K)
    (T : Finset (FinPlace F)) (w : FinPlace K) :
    (w ∈ above i T ↔ w.restrict i ∈ T) ∧
    (∀ x, x ∈ (w.restrict i).asIdeal ↔ NumberField.RingOfIntegers.mapRingHom i x ∈ w.asIdeal)
  cyclotomic (g : AbsGal F) (n : ℕ) (ζ : AlgClosure F) (h : ζ ^ ℓ ^ n = 1) :
    g ζ = ζ ^ ((cyclo F ℓ g).val.toZModPow n).val
  tate (X : FRep (QpBar ℓ) (AbsGal F)) (m : ℤ) :
    ∃ χ : AbsGal F →* QpBar ℓ, X.tate m = X.twist χ ∧
      ∀ g, χ g = (algebraMap ℚ_[ℓ] _ (cyclo F ℓ g).val) ^ m
  dagger (X : FRep (QpBar ℓ) (AbsGal F)) : X.dagger = X.dual.tate 1
  galRes {K : Type} [Field K] (i : ClosureHom F K) (X : FRep (QpBar ℓ) (AbsGal F)) :
    (X.galRes i).ρ = X.ρ.comp i.galMap.toMonoidHom
  loc (X : FRep (QpBar ℓ) (AbsGal F)) (v : FinPlace F) :
    (X.loc v).ρ = X.ρ.comp (camp v).gal

open Filter in
/-- Dictionary on the sites and pairs; geometricity and Frobenius choices. -/
structure Dictionary (b : Beaker ℓ) (F : Type) [Field F] [NumberField F] : Prop where
  local_data (v : FinPlace F) :
    (camp v).Spec ∧ (vista ℓ v).Properties ∧ Sound b (vista ℓ v)
  geometric (X : FRep (QpBar ℓ) (AbsGal F)) :
    X.Geometric ↔ X.IsContinuous ∧
      {v | ¬∀ g, (camp v).deg g = 0 → (X.loc v).ρ ((camp v).send g) = 1}.Finite ∧
      ∀ v : FinPlace F, v.p.val = ℓ → (vista ℓ v).good (X.loc v)
  wd (X : FRep (QpBar ℓ) (AbsGal F)) (v : FinPlace F) (geo : X.Geometric) :
    (vista ℓ v).good (X.loc v) ∧
      (vista ℓ v).wd (X.loc v) = ⟨(X.wd v).r, (X.wd v).N⟩
  frob (v : FinPlace F) :
    ∃ g, (camp v).deg g = 1 ∧ v.gFrob = ((camp v).gal ((camp v).send g))⁻¹
  weight (X : FRep (QpBar ℓ) (AbsGal F)) (ι : QpBar ℓ ≃+* ℂ) (w : ℤ) :
    X.HasWeight ι w ↔
      ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ X.roots v.gFrob,
        ‖ι z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2)

/-! ### BK conditions -/

/-- To also name the classical B_cris and its action. It consists of
the constants of the polynomial ring, equivalently the kernel of N. -/
structure Crystal (b : Beaker ℓ) where
  C : Subalgebra ℚ_[ℓ] b.B
  poly : Polynomial C ≃+* b.S
  gal : Gp ℓ → (C →ₐ[ℚ_[ℓ]] C)
  constant (x) : b.inc (poly (Polynomial.C x)) = x
  mon (z) : b.N (poly z) = -poly (Polynomial.derivative z)
  restrict (g x) : (gal g x).val = b.gal g x.val

/-- Submodule L means exactly "coboundary on extension of scalars to A".
The tensor is over the local coefficient base ℚ_[ℓ]. -/
def Test {E G A : Type} [NontriviallyNormedField E] [Algebra ℚ_[ℓ] E]
    [Group G] [TopologicalSpace G] [CommRing A] [Algebra ℚ_[ℓ] A]
    (i : G →* Gp ℓ) (act : Gp ℓ → (A →ₐ[ℚ_[ℓ]] A))
    (Y : FRep E G) (L : Submodule E Y.H1) : Prop :=
  let _ := Module.compHom Y (algebraMap ℚ_[ℓ] E)
  ∃ d : G → Module.End ℚ_[ℓ] (Y ⊗[ℚ_[ℓ]] A),
    (∀ g y a, d g (y ⊗ₜ a) = Y.ρ g y ⊗ₜ act (i g) a) ∧
    ∀ c : Y.Z1, Y.mkH1 c ∈ L ↔ ∃ x, ∀ g, c g ⊗ₜ 1 = d g x - x

/-- The local conditions and extension to algebraically closed coefficients. -/
structure Local {b : Beaker ℓ} (c : Crystal b) (v : FinPlace F) : Prop where
  here (h : v.p.val = ℓ) :
    ∃ i : ClosureHom ℚ_[ℓ] v.Comp, Isometry i.base ∧
      ∀ {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[ℓ] E]
        (Y : FRep E (AbsGal v.Comp)),
        Test i.galMap.toMonoidHom c.gal Y (Y.localCondition ℓ .f) ∧
        Test i.galMap.toMonoidHom b.gal Y (Y.localCondition ℓ .g)
  away (h : v.p.val ≠ ℓ)
      {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[ℓ] E]
      (Y : FRep E (AbsGal v.Comp)) :
    (∀ c : Y.Z1, Y.mkH1 c ∈ Y.localCondition ℓ .f ↔
      ∃ y, ∀ g : AbsGal v.Comp, (∀ a, ‖a‖ ≤ 1 → ‖g a - a‖ < 1) → c g = Y.ρ g y - y) ∧
      Y.localCondition ℓ .g = ⊤
  extension {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[ℓ] E]
      [FiniteDimensional ℚ_[ℓ] E]
      [NormedAlgebra E (QpBar ℓ)] [IsScalarTower ℚ_[ℓ] E (QpBar ℓ)]
      {Y : FRep E (AbsGal v.Comp)} (cont : Y.IsContinuous)
      {X : FRep (QpBar ℓ) (AbsGal v.Comp)} (a : (Y.baseChange (QpBar ℓ)).Equiv X) :
    ∃ e : QpBar ℓ ⊗[E] Y.H1 ≃ₗ[QpBar ℓ] X.H1,
      (∀ c : Y.Z1, ∃ d : X.Z1, (∀ g, d g = a (1 ⊗ₜ c g)) ∧
        e (1 ⊗ₜ Y.mkH1 c) = X.mkH1 d) ∧
      ∀ L z, e z ∈ X.localCondition ℓ L ↔
        z ∈ (Y.localCondition ℓ L).baseChange (QpBar ℓ)

/-! ### Selmer spaces -/

open scoped Classical in
/-- Both descriptions in the paper (art:selmer and via geometric
extensions). -/
structure Selmer (X : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  loc (c : X.Z1) (v : FinPlace F) :
    ∃ d : (X.loc v).Z1, (∀ g, d g = c (v.loc.galMap g)) ∧
      X.locH1 v (X.mkH1 c) = (X.loc v).mkH1 d
  selmer (T : Finset (FinPlace F)) (z : X.H1) :
    z ∈ X.selmer T ↔
      ∀ v, X.locH1 v z ∈ (X.loc v).localCondition ℓ (if v ∈ T then .g else .f)
  ext (c : X.Z1) : X.mkH1 c ∈ X.geomExt ↔ c.extension.Geometric
  criterion (T : Finset (FinPlace F)) (z : X.H1) :
    z ∈ X.selmer T ↔
      z ∈ X.geomExt ∧ ∀ v ∉ T, X.locH1 v z ∈ (X.loc v).localCondition ℓ .f
  finite (T : Finset (FinPlace F)) : FiniteDimensional (QpBar ℓ) (X.selmer T)
  h0 : X.h0 = Module.finrank (QpBar ℓ) X.ρ.invariants

/-! ### L-functions -/

/-- Correctness of the roots used in Euler factors: kernel, inertia
invariants, geometric Frobenius charpoly. -/
def Roots {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD (QpBar ℓ) W) : Prop :=
  (∃ inc : D.eulerPart.ρ.IntertwiningMap D.r.ρ, Function.Injective inc ∧
    ∀ x, (∃ y, inc y = x) ↔ D.N x = 0 ∧ ∀ g, WeilDegree.deg g = 0 → D.r.ρ g x = x) ∧
  ∃ φ : W, WeilDegree.deg φ = -1 ∧ D.eulerRoots = (D.eulerPart.ρ φ).charpoly.roots

/-- Euler denominator. -/
def det (X : FRep (QpBar ℓ) (AbsGal F)) (ι : QpBar ℓ ≃+* ℂ)
    (v : FinPlace F) (s : ℂ) : ℂ :=
  ((X.wd v).eulerRoots.map fun a => 1 - (v.q : ℂ) ^ (-s) * ι a).prod

/-- Continuation from the convergent product; bk:finite. -/
structure Euler (X : FRep (QpBar ℓ) (AbsGal F)) (ι : QpBar ℓ ≃+* ℂ)
    (T : Finset (FinPlace F)) : Prop where
  roots (v : FinPlace F) : Roots (X.wd v)
  product : ∃ a : ℝ, ∀ s : ℂ, a < s.re →
    X.L ι T s ≠ 0 ∧ (∀ v ∉ T, det X ι v s ≠ 0) ∧
    HasProd (fun v : {v // v ∉ T} => (det X ι v.val s)⁻¹) (X.L ι T s)
  meromorphic (s : ℂ) : MeromorphicNFAt (X.L ι T) s
  order (s : ℂ) : meromorphicOrderAt (X.L ι T) s = (X.L ι T).ord s
  zero : X.ordL ι T = (X.L ι T).ord 0

/-! ### The Artin formulas -/

section Artin

open Filter Topology

variable (X : FRep (QpBar ℓ) (AbsGal F)) (T : Finset (FinPlace F))
variable {V : Type} [AddCommGroup V] [Module (QpBar ℓ) V]
variable (ρ : Representation (QpBar ℓ) (AbsGal F) V)

/-- The τ-multiplicity spaces, their finite-dimensionality, and what the
order formulas say about their dimensions. Note: using X itself in degree
zero. -/
def Multiplicities {K : Type} [Field K] [NumberField K] (i : ClosureHom F K)
    (τ : FRep (QpBar ℓ) (AbsGal K)) (ι : QpBar ℓ ≃+* ℂ) : Prop :=
  let M₁ := τ.ρ.IntertwiningMap (ρ.comp i.galMap.toMonoidHom)
  let M₀ := τ.ρ.IntertwiningMap (X.ρ.comp i.galMap.toMonoidHom)
  FiniteDimensional (QpBar ℓ) M₁ ∧ FiniteDimensional (QpBar ℓ) M₀ ∧
  ((Module.finrank (QpBar ℓ) M₁ : ℤ) - Module.finrank (QpBar ℓ) M₀ =
    ((X.dagger.galRes i).tensor τ).ordL ι (above i.base T)) ∧
  (T = ∅ → X.HasWeight ι (-1) →
    (Module.finrank (QpBar ℓ) M₁ : ℤ) =
      ((X.galRes i).tensor τ.dual).ordL ι ∅)

/-- bk:artin at (X,T).

* `ρ`: the smooth union (in degree one);
* `inc`: inclusion at each level.

We give **one formula** handling both restriction to higher levels and
conjugation. For σ in G_F suppose σ⁻¹ G_L σ ≤ G_K. Then acting by σ
on a class from K gives exactly the class at L computed on cocycles by
conjugating and restricting. Taking K=L and σ in the normalizer of
G_K, in particular, this also gives the action on a finite level. -/
structure Artin (inc : ∀ {K : Type} [Field K] [NumberField K] (i : ClosureHom F K),
    (X.galRes i).selmer (above i.base T) →ₗ[QpBar ℓ] V) : Prop where
  smooth : ∀ x, ∀ᶠ g in 𝓝 1, ρ g x = x
  levels {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) :
    Function.Injective (inc i) ∧
    ∀ x, (∃ z, inc i z = x) ↔ ∀ g, ρ (i.galMap g) x = x
  transport {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : ClosureHom F K) (j : ClosureHom F L) (σ : AbsGal F)
    (le : ∀ h, ∃ g, i.galMap g = σ⁻¹ * j.galMap h * σ)
    (c : (X.galRes i).Z1)
    (hc : (X.galRes i).mkH1 c ∈ (X.galRes i).selmer (above i.base T)) :
    ∃ d : (X.galRes j).Z1,
      (∀ h g, i.galMap g = σ⁻¹ * j.galMap h * σ → d h = X.ρ σ (c g)) ∧
      ∃ hd : (X.galRes j).mkH1 d ∈ (X.galRes j).selmer (above j.base T),
        inc j ⟨_, hd⟩ = ρ σ (inc i ⟨_, hc⟩)
  formula {K : Type} [Field K] [NumberField K] (i : ClosureHom F K)
    (τ : FRep (QpBar ℓ) (AbsGal K)) (artin : IsOpen (τ.ρ.ker : Set (AbsGal K)))
    (ι : QpBar ℓ ≃+* ℂ) :
    Multiplicities X T ρ i τ ι

/-- Inclusion for our concrete union. -/
def incl {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) :
    (X.galRes i).selmer (above i.base T) →ₗ[QpBar ℓ] X.selmerTowerSpace ℓ T :=
  (Submodule.subtype _).comp (X.selmerFixedEquiv ℓ T i).toLinearMap

end Artin

/-- Conclusions for a geometric X. -/
structure Orders (X : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  /-- bk:central -/
  central (ι : QpBar ℓ ≃+* ℂ) (weight : X.HasWeight ι (-1)) :
    X.ordL ι ∅ = Module.finrank (QpBar ℓ) (X.selmer ∅) ∧
    X.selmer ∅ = X.geomExt
  /-- bk:mixed -/
  mixed (ι : QpBar ℓ ≃+* ℂ) (T : Finset (FinPlace F)) :
    X.dagger.ordL ι T =
      (Module.finrank (QpBar ℓ) (X.selmer T) : ℤ) - Module.finrank (QpBar ℓ) X.ρ.invariants
  /-- bk:artin -/
  artin (T : Finset (FinPlace F)) : Artin X T (X.selmerTower ℓ T) (incl X T)
  -- Side conditions
  dagger : X.dagger.Geometric
  restriction {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) :
    (X.galRes i).Geometric
  twists {K : Type} [Field K] [NumberField K] (i : ClosureHom F K)
    (τ : FRep (QpBar ℓ) (AbsGal K)) (artin : IsOpen (τ.ρ.ker : Set (AbsGal K))) :
    ((X.dagger.galRes i).tensor τ).Geometric ∧
    ((X.galRes i).tensor τ.dual).Geometric

/-- The logbook's complete entry for a number field. -/
structure Entry {b : Beaker ℓ} (c : Crystal b) (F : Type) [Field F] [NumberField F] :
    Prop where
  arithmetic : Arithmetic ℓ F
  dictionary : Dictionary b F
  conditions (v : FinPlace F) : Local c v
  model (X : FRep (QpBar ℓ) (AbsGal F)) (cont : X.IsContinuous) :
    ∃ E : IntermediateField ℚ_[ℓ] (QpBar ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∃ Y : FRep E (AbsGal F), Y.IsContinuous ∧ (Y.baseChange (QpBar ℓ)).Iso X
  conclusions (X : FRep (QpBar ℓ) (AbsGal F)) (geo : X.Geometric) :
    Selmer X ∧ (∀ ι T, Euler X ι T) ∧ Orders X

/-- The logbook. The theorem (`Logbook.proved`) is this whole statement,
at our canonical choices. -/
def Statement : Prop :=
  Background ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    Nonempty (QpBar ℓ ≃+* ℂ) ∧
    ∃ b : Beaker ℓ, Standard b ∧
      ∃ c : Crystal b, ∀ (F : Type) [Field F] [NumberField F], Entry c F

end OAI.NumberTheory.Langlands.BlochKato.Logbook
