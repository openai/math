module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.HaarProb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Yoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Abelian Matrix Filter MeasureTheory

set_option autoImplicit false

-- Conjugacy classes: quotient topology and its Borel sets.
scoped instance (H : Type) [Group H] [TopologicalSpace H] :
    TopologicalSpace (ConjClasses H) :=
  .coinduced ConjClasses.mk inferInstance

scoped instance (H : Type) [Group H] [TopologicalSpace H] :
    MeasurableSpace (ConjClasses H) := borel _

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Cut out in GL by rational polynomial equations. -/
def OverQ (M : Subgroup (GL n ℂ)) : Prop :=
  ∀ x : GL n ℂ, (∀ f ∈ Algebra.adjoin ℚ (Set.range fun ij : n × n =>
    fun g : GL n ℂ => g.val ij.1 ij.2), (∀ g ∈ M, f g = 0) → f x = 0) → x ∈ M

/-- Rational monodromy group of similitudes containing scalars,
extending each `V c` from the Galois group (similitude cyclotomic)
with Zariski dense image. -/
structure Envelope (V : View → Galois K →* GL n ℂ) (P : Matrix n n ℂ)
    (M : Subgroup (GL n ℂ)) (χ : M →* ℂ) (j : View → Galois K →* M) : Prop where
  rational : OverQ M
  reductive : IsReductive M
  scalar : ∀ z : ℂ, z ≠ 0 → ∃ x : M, x.val.val = z • 1
  simil (x : M) : x.val.valᵀ * P * x.val.val = χ x • P
  regular : (⇑χ) ∈ reg M
  cyclotomic (c) : χ.comp (j c) = cyclo K c.ℓ
  extends_rep (c) : M.subtype.comp (j c) = V c
  dense (c) : ZDense M (Set.range (j c))

/-- The normalized element belongs to N and its Jordan semisimple part
has N-conjugacy class intersecting U in precisely the U-class of u. -/
def ClassAt (N : Subgroup (GL n ℂ)) {U : Subgroup (GL n ℂ)}
    (q : ℕ) (g : GL n ℂ) (u : U) : Prop :=
  ∃ x y : N, (Real.sqrt q : ℂ) • x.val.val = g.val ∧ Jordan x.val y.val ∧
    ∀ u' : U, IsConj u u' ↔ ∃ k : N, (k * y * k⁻¹).val = u'.val

section Classes

variable (F : Frame K) (ok : F.V → Prop)
variable {U : Subgroup (GL n ℂ)} [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- For the character test, rate (even with finite changes), and, for a
nontrivial irreducible, logarithmic continuation of the Euler product
over all places selected by `ok`. -/
def ForCharacter (u : F.V → U) (W : Rho U) : Prop :=
  let m := ∫ x, W.char x ∂(haarProb U)
  ∃ Z : ℝ,
    (∀ a : F.V → ℂ, (∀ᶠ v in cofinite, a v = W.char (u v)) →
      Sums.Rate (Sums.aggregate F.q a) 0 0 m Z) ∧
    (¬ W.Iso (.triv U) → m = 0 ∧
      ∃ f, Log.SharpLog F.q
        (Log.factors F.q ({v | ok v}.indicator fun v => W.roots (u v)))
        0 Z (Sums.maxBeta Z) f)

/-- Compatibility of classes at all selected places and regular law
(thus also ordinary and interval distributions, using the law theorem),
as well as the rate/log results for every irreducible of U. -/
structure Classes {M : Subgroup (GL n ℂ)} (χ : M →* ℂ)
    (j : View → Galois K →* M) (u : F.V → U) : Prop where
  common (c : View) (v) : ok v → c.ℓ ≠ F.p v →
    ClassAt (charKer χ) (F.q v) (j c (F.frob v)).val (u v)
  regular (c : View) : RegularLaw F c.ℓ (j c)
    (ConjClasses.mk ∘ u) ((haarProb U).map ConjClasses.mk)
  character (W : Rho U) : W.Irred →
    (∀ (v : W) (e : Module.Dual ℂ W), Continuous fun g => e (W.ρ g v)) →
    ForCharacter F ok u W

end Classes

def HasLaw (F : Frame K) (V : View → Galois K →* GL n ℂ)
    (ok : F.V → Prop) (P : Matrix n n ℂ) : Prop :=
  (∀ᶠ v in cofinite, ok v) ∧
  (∀ (c : View) (v), ok v → c.ℓ ≠ F.p v → F.inertia v ≤ (V c).ker) ∧
  ∃ (M : Subgroup (GL n ℂ)) (χ : M →* ℂ) (j : View → Galois K →* M),
    Envelope V P M χ j ∧
    (∃ U, IsMaxCompact (charKer χ) U) ∧
    ∀ U, IsMaxCompact (charKer χ) U →
      ∀ [CompactSpace U] [MeasurableSpace U] [BorelSpace U],
      ∃ u : F.V → U, Classes F ok χ j u

open scoped Kronecker

/-- Sato–Tate for abelian varieties. -/
def Goal (F : Framing) : Prop :=
  (∀ ℓ : Nat.Primes, Nonempty (Algebra ℚ_[ℓ] ℂ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Points K) (η : AlgebraicClosure K →ₐ[K] ℂ),
    A.IsAV →
    Nonempty (Mark A η) ∧
    ∀ m : Mark A η, 0 < m.n →
      HasLaw (F K) m.rho (fun v => A.Good ((F K).index v)) m.formC ∧
      ∀ (D : Type) [Group D] [Fintype D] [DecidableEq D] (π : Galois K →* D),
        IsOpen (π.ker : Set (Galois K)) →
        HasLaw (F K) (fun c => yoke (m.rho c) π)
          (fun v => A.Good ((F K).index v) ∧ (F K).inertia v ≤ π.ker)
          (m.formC ⊗ₖ (1 : Matrix D D ℂ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
