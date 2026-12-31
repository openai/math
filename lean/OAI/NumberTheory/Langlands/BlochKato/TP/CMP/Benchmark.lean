module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam
public import OAI.GroupTheory.Langlands.GS
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Finite compact comparison: interface to the TP test

This is the output condition on the finite-coefficient raw theory. `Measures` computes entropy in terms of the
numbers of Galois solutions. This statement needs no higher Galois or
star complexes. The proof plan of course uses them.

* Amateurs of cones: the Galois count is equivalently
  `#Hc¹(S, M) * #ker(T → Hc²(S, M))`, using the boundary of the local
  cocycle class with parameter in T. Signs of that boundary don't matter.
* For odd p, this comparison is conditional on `Boot`: availability
  of very small exam length at some Tate powers. To be supplied
  separately by synchronization once we have comparison for 2.

Inputs to `Measures`:
* Some sufficiently large S depending on p and an open subgroup N
* An action on a finite p-primary coefficient, trivial mod p on N
* Arbitrary good local cocycle data in the format used by Exam
-/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

section
variable {M T : Coef}

/-- Local maps in standard inhomogeneous coordinates. -/
abbrev LocalMaps (S : Finset VPlace) (T M : Coef) :=
  ∀ v : ↥S, AbsGal v.val.Comp → T →+ M

structure Lens.Describes (l : Lens T M) {S : Finset VPlace} (v : ↥S)
    (δ : LocalMaps S T M) : Prop where
  at_v (σ t) : δ v σ t = l 1 (v.val.loc.galMap (σ⁻¹)) t
  away : ∀ w ≠ v, ∀ σ t, δ w σ t = 0

/-- Triples: parameter, crossed homomorphism, and local primitives. -/
abbrev Solutions (S : Finset VPlace) (a : Dye M) (δ : LocalMaps S T M) :=
  {x : T × (GS S → M) × (↥S → M) //
    IsLocallyConstant x.2.1 ∧
    (∀ g h, x.2.1 (GS.pi S g * h) = a g (x.2.1 h) + x.2.1 (GS.pi S g)) ∧
    ∀ v : ↥S, ∀ σ, x.2.1 (GS.loc S v σ) =
      a (v.val.loc.galMap σ) (x.2.2 v) - x.2.2 v + δ v σ x.1}

def logCard (X : Type) : ℝ := Real.log (Nat.card X : ℝ)

abbrev Level := OpenNormalSubgroup (AbsGal ℚ)

structure Dye.SplitMod (a : Dye M) (p : ℕ) (N : Level) : Prop where
  primary (x : M) : ∃ n : ℕ, p^n • x = 0
  split : ∀ g ∈ N, ∀ x, ∃ y, p • y = a g x - x

structure Dye.Tate (a : Dye M) (p n : ℕ) : Prop where
  card : Nat.card M = p ^ n
  root : ∃ ψ : M → AlgClosure ℚ, Function.Injective ψ ∧ ψ 0 = 1 ∧
    (∀ x y, ψ (x+y) = ψ x * ψ y) ∧ ∀ g x, ψ (a g x) = g (ψ x)

end

variable {E : Point}

structure Nominal.Scale (W : Nominal E.R) : Prop where
  stone (M) : E.Stone (W.val M)
  length (M) : E.length (W.val M) = ENNReal.ofReal (logCard M)

namespace Album

variable {W : Nominal E.R} (B : Album W)

/-- Odd-prime bootstrap condition. For S fixed, the exams can use any
axes and horizons. -/
def Boot (p : ℕ) (S : Finset VPlace) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (_ : 0 < n) (M T : Coef) (a : Dye M) (l : Lens T M) (v : ↥S)
      (J : Finset ℕ) (h : ℝ),
      Scene S h ∧ 4 ≤ J.card ∧ a.Good S ∧ l.Good a v ∧
      a.Tate p n ∧ p^n ≤ Nat.card T ∧
      E.length (B.exam S h a v l J) ≤ ENNReal.ofReal (ε * n)

/-- Count agreement at one S and splitting level. -/
def Measures (p : ℕ) (N : Level) (S : Finset VPlace) :=
  ∀ {M T : Coef} {a : Dye M} {l : Lens T M} {h : ℝ} {v : ↥S} {J : Finset ℕ}
      {δ : LocalMaps S T M},
    Scene S h → 4 ≤ J.card → a.Good S → l.Good a v → a.SplitMod p N →
    l.Describes v δ →
      Finite (Solutions S a δ) ∧
      (E.length (B.exam S h a v l J)).toReal =
        logCard (Solutions S a δ) - logCard M

/-- Common properties independent of coefficient primes. -/
structure Checked (b : ℕ → ℝ) : Prop extends B.Operates where
  scale : W.Scale
  detects : B.Detects b
  p_stone (S M X) : E.Stone (B.p S M X)
  exam_stone {M T : Coef} (S h) (a : Dye M) (v) (l : Lens T M) (J) :
    E.Stone (B.exam S h a v l J)
  exam_finite {M T : Coef} {a : Dye M} {l : Lens T M} {S h}
      {v : ↥(S : Finset VPlace)} {J : Finset ℕ} :
    Scene S h → a.Good S → l.Good a v → 4 ≤ J.card →
      E.length (B.exam S h a v l J) ≠ ⊤

/-- Measurement property for a coefficient prime. -/
def Benchmark (p : ℕ) :=
  ∀ N : Level, ∃ S₀ : Finset VPlace, ∀ S : Finset VPlace, S₀ ⊆ S →
    (p = 2 ∨ B.Boot p S) → B.Measures p N S

end Album

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
