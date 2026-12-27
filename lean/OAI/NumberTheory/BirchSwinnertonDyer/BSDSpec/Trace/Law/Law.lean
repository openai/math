module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.LawTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.HaarProb


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

open Abelian Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K]
  (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
  (E : IntermediateField ℚ ℂ)
  {I D : Type} [Fintype I] [Group D] [Finite D]
  (V : I → Rho (Galois K)) (w d : I → ℕ) (π : Galois K →* D)

/-- Pure representations, specified dimensions, and a finite quotient. -/
structure Input : Prop where
  field_finite : FiniteDimensional ℚ E
  pure (i : I) : IsPure F ℓ E (w i) (V i)
  dim (i : I) : (V i).dim = d i
  onto : Function.Surjective π
  open_kernel : IsOpen (π.ker : Set (Galois K))

abbrev leftRegular (D : Type) [Group D] [Finite D] : Rho D :=
  Rho.of (Representation.leftRegular ℂ D)

/-- Direct sum recording the family, the distinguished line and the finite
quotient (via the left regular representation). -/
def bundle {G : Type} [Group G] (T : I → Rho G) (χ : G →* ℂ) (pr : G →* D) : Rho G :=
  Finset.univ.toList.foldr (fun i W => (T i).prod W)
    ((Rho.line χ).prod ((leftRegular D).pull pr))

/-- Model of the joint monodromy group: closed, with Zariski dense image,
and with defining representation the direct sum above for
*semisimplifications*. This means the matrix group is precisely the
required Zariski closure (after a choice of basis). -/
structure Model where
  n : ℕ
  M : Subgroup (GL (Fin n) ℂ)
  j : Galois K →* M
  closed : ZClosed (M : Set (GL (Fin n) ℂ))
  dense : ZDense M (Set.range j)
  T : I → Rho M
  χ : M →* ℂ
  pr : M →* D
  regular (i : I) : (T i).Regular
  regular_chi : (⇑χ) ∈ reg M
  regular_pr (f : D → ℂ) : (fun g => f (pr g)) ∈ reg M
  pull (i : I) : ((T i).pull j).Iso (V i).ss
  chi_comp : χ.comp j = cyclo K ℓ
  pr_comp : pr.comp j = π
  defining : (Rho.ofGL M.subtype).Iso (bundle T χ pr)

def Good (v : F.V) : Prop :=
  cyclo K ℓ (F.frob v) = F.q v ∧
  ∀ i z, z ∈ (V i).roots (F.frob v) → ‖z‖ = (F.q v : ℝ) ^ ((w i : ℝ) / 2)

/-- `y` is the Frobenius tuple. -/
def Matches (v : F.V) (y : Space d D) : Prop :=
  (∀ i k,
    let r := (F.q v : ℝ) ^ ((w i : ℝ) / 2)
    (y.1 i).val k = (((V i).roots (F.frob v)).map (· / (r : ℂ))).esymm k) ∧
  y.2 = cl (π (F.frob v))

/-- Joint law, written in a given monodromy model. -/
def Joint (m : Model ℓ V π) : Prop :=
  IsReductive m.M ∧
  (∀ z : ℂ, z ≠ 0 → ∃ c : m.M,
    m.χ c = z^2 ∧ m.pr c = 1 ∧ ∀ i, (m.T i).ρ c = z ^ w i • 1) ∧
  (∃ U, IsMaxCompact (charKer m.χ) U) ∧
  ∀ U, IsMaxCompact (charKer m.χ) U →
  ∀ [CompactSpace U] [MeasurableSpace U] [BorelSpace U],
  ∃ p : U → Space d D, Continuous p ∧
    -- p reads spectra and class
    (∀ u : U, ∃ g : m.M, u.val = g.val ∧
      (∀ i k, ((p u).1 i).val k = ((m.T i).roots g).esymm k) ∧
      (p u).2 = cl (m.pr g)) ∧
    -- every good tuple in the image
    (∀ v, Good F ℓ V w v → ∃ u, Matches F V w d π v (p u)) ∧
    let μ := (haarProb U).map p
    (∀ Ω : Set (Space d D), IsOpen Ω → (∃ u, p u ∈ Ω) → 0 < μ Ω) ∧
    ∀ x : F.V → Space d D, (∀ᶠ v in cofinite, Matches F V w d π v (x v)) →
      RegularLaw F ℓ m.j x μ ∧ Rates F E w x μ

/-- Joint Frobenius law, distribution and uniqueness. -/
structure Goal (F : Framing) : Prop where
  joint
    {K : Type} [Field K] [NumberField K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (E : IntermediateField ℚ ℂ)
    {I D : Type} [Fintype I] [Group D] [Finite D]
    (V : I → Rho (Galois K)) (w d : I → ℕ) (π : Galois K →* D) :
    Input (F K) ℓ E V w d π →
    (∀ᶠ v in cofinite, Good (F K) ℓ V w v) ∧
    (∃ x : (F K).V → Space d D, ∀ v, Good (F K) ℓ V w v → Matches (F K) V w d π v (x v)) ∧
    Nonempty (Model ℓ V π) ∧
    ∀ m, Joint (F K) ℓ E V w d π m

  distributed
    {K : Type} [Field K] [NumberField K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Subgroup (GL n ℂ)} (j : Galois K →* M)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x : (F K).V → X) (μ : Measure X) :
    RegularLaw (F K) ℓ j x μ → Distributed (F K) x μ

  unique
    {K : Type} [Field K] [NumberField K]
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x y : (F K).V → X) (μ ν : Measure X) :
    Distributed (F K) x μ → Distributed (F K) y ν →
    (∀ᶠ v in cofinite, x v = y v) → μ = ν

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law
