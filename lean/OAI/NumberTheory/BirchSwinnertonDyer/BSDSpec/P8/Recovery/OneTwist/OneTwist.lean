module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist

/-!
# Recovery from one twist

* `AllCoincidences` (including existence)
* `Distinction` (Smit's question)

A single character works for all abelian varieties of positive, bounded
dimension over the given field. The distinguishing twists have order
five or three.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open Abelian Filter
open scoped Topology

structure ArtChar (K : Base) where
  wt : K.fixingSubgroup →* ℂ
  finite : IsOpen (SetLike.coe wt.ker)

variable {K L : Base}

def ArtChar.order (χ : ArtChar K) : ℕ := orderOf χ.wt

/-- Same character on Gal(K̄/K) in the model used to define H¹. -/
def ArtChar.localWt (χ : ArtChar K) : Galois K →* ℂ :=
  χ.wt.comp (galAxis K).symm.toMonoidHom

section

variable [NumberField K] (A : Points K) (χ : ArtChar K)

/-- Euler product of the twist. -/
def twist : EulerProduct K := Classical.epsilon (P7.IsTwist A (twistLine χ.localWt))

structure TwistProductOk : Prop where
  spec (D) : P7.IsTwist A (twistLine χ.localWt) D ↔ D = twist A χ
  converges : (twist A χ).Converges

end

/-- Local prescription: p suitable, χ of order ℓ ramified at
the marked place but not at any other place of K over p. -/
structure Prescription (ℓ : Nat.Primes) (m : Mark) (χ : ArtChar K) : Prop where
  cong : m.p.val ≡ 1 [MOD ℓ.val]
  split : Split m K
  order : χ.order = ℓ.val
  active : ∃ t : K.fixingSubgroup, m.I t ∧ χ.wt t ≠ 1
  quiet (g : G) : g ∉ K.fixingSubgroup →
    ∀ t : K.fixingSubgroup, m.I (g * t * g⁻¹) → χ.wt t = 1

variable {M N : Type} [Field M] [Field N] [Algebra K M] [Algebra L N]

/-- M cut out by χ. -/
def Cuts (χ : ArtChar K) (j : M →ₐ[K] Ω) : Prop :=
  ∀ g : K.fixingSubgroup, (g : G) ∈ (image j).fixingSubgroup ↔ χ.wt g = 1

section

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  (D : EulerProduct E) (D' : EulerProduct F)

def Coincide : Prop := ∀ s : ℂ, 3/2 < s.re → D.L s = D'.L s

/-- Grouped Euler polynomial at p, the denominator in the variable X → p^(−s). -/
def grouped (p : Nat.Primes) : Polynomial ℂ :=
  ∏ᶠ v : {v : FinitePrime E // p.val ∣ q v},
    Polynomial.expand ℂ (Nat.log p.val (q v.val)) (D v.val)

def mass (S : Set Nat.Primes) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, S.indicator (fun q => (q.val : ℝ)^(-s)) p

/-- Agreement off a set of Dirichlet density zero. -/
def DenseAgreement : Prop :=
  ∃ bad : Set Nat.Primes,
    Tendsto (fun s => mass bad s / mass Set.univ s) (𝓝[>] 1) (𝓝 0) ∧
    ∀ p ∉ bad, grouped D p = grouped D' p

end

section

variable (A : Points K) (B : Points L) (χ : ArtChar K) (ψ : ArtChar L)
  (j : M →ₐ[K] Ω) (d : N →ₐ[L] Ω)

/-- After conjugation by c, K ⊆ L and A is K-isogenous to Res B. -/
def Related (c : G) : Prop :=
  ∃ _ : Algebra K L,
    (∀ x : K, c (algebraMap L Ω (algebraMap K L x)) = algebraMap K Ω x) ∧
    A.Isogenous (B.res K)

def LineAnswer (c : G) : Prop :=
  Related A B c ∧
  ∀ h : L.fixingSubgroup, ∃ g : K.fixingSubgroup, (g : G) = c * h * c⁻¹ ∧ ψ.wt h = χ.wt g

def conjugated (c : G) (T : Base) : Base := T.map c.toAlgHom

def FieldAnswer (c : G) : Prop :=
  Related A B c ∧ conjugated c (image d) = conjugated c L ⊔ image j

end

variable (K L) in
/-- The conclusions common to the three kinds of coincidence.
`answer c`: conclusion after transport by c.
`same`: competitor is marked with the same prescription. -/
structure Criterion {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
    (D : EulerProduct E) (D' : EulerProduct F) (answer : G → Prop) (same : Prop) : Prop where
  coincidences : Coincide D D' ↔ ∃ c, answer c
  dense : DenseAgreement D D' → Coincide D D'
  same_mark : Coincide D D' → same → K = L ∧ answer 1

variable [NumberField K] [NumberField L]

/-- Compared to B. -/
structure Reconstruction (ℓ : Nat.Primes) (m : Mark)
    (χ : ArtChar K) (A : Points K) (B : Points L) : Prop where
  line (ψ : ArtChar L) : ψ.order = ℓ.val →
    Criterion K L (twist A χ) (twist B ψ) (LineAnswer A B χ ψ) (Prescription ℓ m ψ)
  fields (M : Type) [Field M] [NumberField M] [Algebra K M] (j : M →ₐ[K] Ω)
      (N : Type) [Field N] [NumberField N] [Algebra L N] (d : N →ₐ[L] Ω) :
    Cuts χ j → Module.finrank L N = ℓ.val →
    let answer := FieldAnswer A B j d
    let same := ∃ ψ, Prescription ℓ m ψ ∧ Cuts ψ d
    Criterion K L (A.over M).euler (B.over N).euler answer same ∧
    Criterion K L (A.traceKernel M).euler (B.traceKernel N).euler answer same ∧
    ((∃ c, answer c) → IsGalois L N ∧ IsCyclic Gal(N/L))
  size (c) : Related A B c → A.dim ≤ B.dim → K = conjugated c L

structure AllCoincidences : Prop where
  ok (K : Base) [NumberField K] (A : Points K) (χ : ArtChar K) :
    A.IsAV → TwistProductOk A χ
  primes (K : Base) [NumberField K] (ℓ : Nat.Primes) (n : ℕ) :
    ∃ m : Mark, n ≤ m.p.val ∧ m.p.val ≡ 1 [MOD ℓ.val] ∧ Split m K
  prescribe (K : Base) [NumberField K] (ℓ : Nat.Primes) (m : Mark) :
    3 ≤ ℓ.val → m.p.val ≡ 1 [MOD ℓ.val] → Split m K →
    ∃ χ : ArtChar K, Prescription ℓ m χ
  cuts (K : Base) [NumberField K] (χ : ArtChar K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M)
      (j : M →ₐ[K] Ω), Cuts χ j
  theorem_ (K : Base) [NumberField K]
      (ℓ : Nat.Primes) (m : Mark) (χ : ArtChar K) :
    Prescription ℓ m χ →
    ∀ A : Points K, A.IsAV → 0 < A.dim → 2 * A.dim + 1 < ℓ.val →
    ∀ (L : Base) [NumberField L] (B : Points L), B.IsAV → 0 < B.dim →
    Reconstruction ℓ m χ A B

/-- Equivalence of pairs (transport from B to A). -/
def EquivalentPairs (A : Points K) (B : Points L) : Prop :=
  ∃ e : L ≃ₐ[ℚ] K, A.Isogenous (B.bc e.toAlgHom.toRingHom)

def Distinguishes (A : Points K) (B : Points L) (χ : ArtChar K) : Prop :=
  ∀ ψ : ArtChar L, Odd ψ.order → ¬ Coincide (twist A χ) (twist B ψ)

structure Distinction : Prop where
  five (K : Base) [NumberField K] (A : Points K) : A.IsAV → 0 < A.dim →
    ∃ χ : ArtChar K, χ.order = 5 ∧
    ∀ (L : Base) [NumberField L] (B : Points L),
      B.IsAV → A.dim ≤ B.dim → ¬ EquivalentPairs A B →
      Distinguishes A B χ
  three (K L : Base) [NumberField K] [NumberField L] (A : Points K) (B : Points L) :
    A.IsAV → 0 < A.dim → B.IsAV → A.dim ≤ B.dim → ¬ EquivalentPairs A B →
    ∃ χ : ArtChar K, χ.order = 3 ∧ Distinguishes A B χ
  zero (K : Base) [NumberField K] (A : Points K) (χ : ArtChar K) : A.IsAV →
    (A.dim = 0 ↔ ∀ s : ℂ, 3/2 < s.re → (twist A χ).L s = 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
