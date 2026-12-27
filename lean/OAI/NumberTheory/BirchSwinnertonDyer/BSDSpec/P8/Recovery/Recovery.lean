module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open Abelian CategoryTheory

abbrev Ω := AlgebraicClosure ℚ
abbrev Base := IntermediateField ℚ Ω
abbrev G := Gal(Ω/ℚ)

variable {K K' : Base} {M M' : Type} [Field M] [Field M']
  [Algebra K M] [Algebra K' M']

def image (j : M →ₐ[K] Ω) : Base := j.fieldRange.restrictScalars ℚ

/-- Place of Ω at p. -/
structure Mark where
  p : Nat.Primes
  v : FinitePrime ℚ
  dvd : p.val ∣ q v
  w : Prolong v

abbrev Mark.I (m : Mark) : G → Prop := m.w.Inertia
abbrev Mark.D (m : Mark) : G → Prop := m.w.Decomposition

variable (m : Mark)

/-- Unramified at p; marked place of local degree one. -/
structure GoodBase (K : Base) : Prop where
  unram (g τ : G) : m.I τ → g⁻¹ * τ * g ∈ K.fixingSubgroup
  marked (d : G) : m.D d → d ∈ K.fixingSubgroup

/-- p splits completely. -/
def Split (K : Base) : Prop :=
  ∀ g d : G, m.D d → g⁻¹ * d * g ∈ K.fixingSubgroup

def Distinguished (j : M →ₐ[K] Ω) : Prop :=
  ∀ d : G, m.D d → d ∈ (image j).fixingSubgroup

/-- With GoodBase: cubic with linear and ramified quadratic factors
at marked place, unramified at other places over p.
j singles out the linear factor. -/
structure Cubic (j : M →ₐ[K] Ω) : Prop where
  degree : Module.finrank K M = 3
  distinguished : Distinguished m j
  active : ∃ g ∈ K.fixingSubgroup, ∃ τ : G, m.I τ ∧ g⁻¹ * τ * g ∉ (image j).fixingSubgroup
  quiet (g τ : G) : g ∉ K.fixingSubgroup → m.I τ → g⁻¹ * τ * g ∈ (image j).fixingSubgroup

variable {F : Type} [Field F]

def GoodAt [NumberField F] (A : Points F) : Prop :=
  ∀ v : FinitePrime F, m.p.val ∣ q v → A.Good v

structure Triple [NumberField K] (j : M →ₐ[K] Ω) (A : Points K) : Prop where
  base : GoodBase m K
  cubic : Cubic m j
  av : A.IsAV
  pos : 0 < A.dim
  good : GoodAt m A

def SameTate (ℓ : Nat.Primes) (A B : Points F) : Prop :=
  ∃ e : tate A ℓ ≃+ tate B ℓ, ∀ g x, e (onTate (A.act g) x) = onTate (B.act g) (e x)

def torsion (A : Points F) (n : ℕ) : AddSubgroup A.geom :=
  (n • AddMonoidHom.id _).ker

def actTorsion {A : Points F} {n : ℕ} (g : Galois F) (x : torsion A n) : torsion A n :=
  ⟨A.act g x, by
    have h : n • x.val = 0 := x.property
    change n • A.act g x = 0
    rw [← map_nsmul, h, map_zero]⟩

def SameTorsion (n : ℕ) (A B : Points F) : Prop :=
  ∃ e : torsion A n ≃+ torsion B n, ∀ g x, e (actTorsion g x) = actTorsion g (e x)

def Isomorphic (A B : Points F) : Prop := Nonempty (A ≅ B)

variable (j : M →ₐ[K] Ω) (j' : M' →ₐ[K'] Ω) (A : Points K) (B : Points K')

def Answer (R : Points K → Points K → Prop) : Prop :=
  image j = image j' ∧ ∃ h : K' = K, R A (h ▸ B)

structure Recovers (X Y : Points ℚ) : Prop where
  L : (∀ s : ℂ, 3/2 < s.re → X.euler.L s = Y.euler.L s) → Answer j j' A B Points.Isogenous
  iso : Isomorphic X Y → Answer j j' A B Isomorphic
  tate (ℓ : Nat.Primes) : ℓ ≠ m.p → SameTate ℓ X Y → Answer j j' A B (SameTate ℓ)
  torsion (n : ℕ) : 1 < n → ¬ m.p.val ∣ n → SameTorsion n X Y → Answer j j' A B (SameTorsion n)

inductive Variant where
| full
| kernel

section
variable [NumberField F] (N : Type) [Field N] [NumberField N] [Algebra F N] (Y : Points F)

def inner : Variant → Points F
| .full => Y.resB N
| .kernel => Y.traceKernel N

def output (k : Variant) : Points ℚ := (inner N Y k).res ℚ

structure OutputOk : Prop where
  av (k : Variant) : (output N Y k).IsAV
  full (s : ℂ) : 3/2 < s.re → (output N Y .full).euler.L s = (Y.over N).euler.L s
  kernel (s : ℂ) : 3/2 < s.re →
    (output N Y .kernel).euler.L s = (Y.over N).euler.L s / Y.euler.L s

end

structure CubicRecovery : Prop where
  marking (K : Base) [NumberField K] (A : Points K) :
    A.IsAV → ∃ m, GoodBase m K ∧ Split m K ∧ GoodAt m A
  extension (m : Mark) (K : Base) [NumberField K] : GoodBase m K →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (j : M →ₐ[K] Ω), Cubic m j
  distinguished (m : Mark) (K : Base) [NumberField K]
      (M : Type) [Field M] [NumberField M] [Algebra K M] (j j' : M →ₐ[K] Ω) :
    GoodBase m K → Cubic m j → Distinguished m j' → j = j'
  outputs (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M]
      [Algebra K M] (A : Points K) : A.IsAV → OutputOk M A
  recovery (m : Mark)
      (K : Base) [NumberField K] (M : Type) [Field M] [NumberField M] [Algebra K M]
      (K' : Base) [NumberField K'] (M' : Type) [Field M'] [NumberField M'] [Algebra K' M']
      (j : M →ₐ[K] Ω) (j' : M' →ₐ[K'] Ω) (A : Points K) (B : Points K') (k k' : Variant) :
    Triple m j A → Triple m j' B →
    Recovers m j j' A B (output M A k) (output M' B k')


variable (K)

-- Help instance search identify the algebra structures on Ω over ℚ.
lemma baseClosure : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩

def axis : Ω ≃ₐ[K] AlgebraicClosure K :=
  haveI := baseClosure K
  IsAlgClosure.equiv _ _ _

def galAxis : K.fixingSubgroup ≃* Galois K :=
  K.fixingSubgroupEquiv.trans (axis K).autCongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
