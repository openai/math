module

public import OAI.NumberTheory.BSD.AG.Jet.Unary
public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
public import OAI.NumberTheory.ShaFiniteness.Green.Height

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness Filter
open scoped Topology

/-! ## Specification -/

@[expose] section

/-- One simultaneous choice of global jet matrices. -/
structure JetMatChoice where
  mat (E : Geo) (n : ℕ) (F : Amb) (P : Pt) (p : Nat.Primes) : Matrix (Fin n) (Fin n) ℂ
  cost (E : Geo) : ℝ
  err (E : Geo) (F : Amb) (p : Nat.Primes) (n : ℕ) : ℝ

instance : Inhabited JetMatChoice := ⟨⟨fun _ _ _ _ _ => 0, fun _ => 0, fun _ _ _ _ => 0⟩⟩

/-- Specifications of one matrix, including the jet flag and growth bound. -/
structure JetMatSpec (E : Geo) (n : ℕ) [NeZero n] (F : Amb) (P : Pt) (p : Nat.Primes)
    (J : Matrix (Fin n) (Fin n) ℂ) (cost err : ℝ) : Prop where
  mem (j i : Fin n) : J j i ∈ F
  fin (q : Nat.Primes) (e : ℂ ≃+* Cp q) (j i : Fin n) : ‖e (J j i)‖ ≤ 1
  det (e : ℂ ≃+* Cp p) : ‖e J.det‖ = 1
  arch (g : ℂ ≃+* ℂ) (j i : Fin n) :
    ‖g (J j i)‖ ≤ Real.exp (n * height E P +
      cost * j.val * Real.log (Real.exp 1 * n / j.val) + err)
  flag {k : ℕ} (hk : k < n) (x : Fin n → ℂ) :
    (∀ j : Fin n, j.val < k → J.mulVec x j = 0) ↔
      k ≤ unaryOrder E n P (∑ i, x i • unaryBasis E n i)

structure JetMatChoice.Spec (J : JetMatChoice) : Prop where
  cost_nonneg (E : Geo) : 0 ≤ J.cost E
  err_nonneg (E : Geo) (F : Amb) (p : Nat.Primes) (n : ℕ) : 0 ≤ J.err E F p n
  err_lim (E : Geo) (F : Amb) [NumberField F] (p : Nat.Primes) :
    Tendsto (fun n : ℕ => J.err E F p n / n) atTop (𝓝 0)
  spec {E : Geo} {F : Amb} [NumberField F] {P : Pt}
      (hP : P ∈ Defined E F) (n : ℕ) [NeZero n] (p : Nat.Primes) :
    JetMatSpec E n F P p (J.mat E n F P p) (J.cost E) (J.err E F p n)

end

/-! ## Canonical choices -/

def jetMatChoice : JetMatChoice := Classical.epsilon JetMatChoice.Spec

@[expose] def jetMat := jetMatChoice.mat

@[expose] def jetCost := jetMatChoice.cost

@[expose] def jetErr := jetMatChoice.err

/-- Interface obligation: construct the jet matrices. -/
class JetMatAPI : Prop where
  choice_spec : jetMatChoice.Spec

theorem JetMatAPI.of_exists (h : ∃ J : JetMatChoice, J.Spec) : JetMatAPI :=
  ⟨Classical.epsilon_spec h⟩

variable [JetMatAPI]

theorem jetCost_nonneg (E : Geo) : 0 ≤ jetCost E :=
  JetMatAPI.choice_spec.cost_nonneg E

theorem jetErr_nonneg (E : Geo) (F : Amb) (p : Nat.Primes) (n : ℕ) :
    0 ≤ jetErr E F p n :=
  JetMatAPI.choice_spec.err_nonneg E F p n

theorem jetErr_lim (E : Geo) (F : Amb) [NumberField F] (p : Nat.Primes) :
    Tendsto (fun n : ℕ => jetErr E F p n / n) atTop (𝓝 0) :=
  JetMatAPI.choice_spec.err_lim E F p

theorem jetMat_spec {E : Geo} {F : Amb} [NumberField F] {P : Pt}
    (hP : P ∈ Defined E F) (n : ℕ) [NeZero n] (p : Nat.Primes) :
    JetMatSpec E n F P p (jetMat E n F P p) (jetCost E) (jetErr E F p n) :=
  JetMatAPI.choice_spec.spec hP n p

end OAI.NumberTheory.BSD.AG
