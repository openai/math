module

public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Module Filter Topology

structure UnaryTable (E : Geo) where
  error : ℕ → ℝ
  basis : (n : ℕ) → [NeZero n] → Basis (Fin n) ℂ (Sects E 1 n)

variable (E : Geo)

instance : Nonempty (UnaryTable E) :=
  ⟨fun _ => 0, fun n _ => finBasisOfFinrankEq ℂ (Sects E 1 n)
    (by rw [finrank_Sects] <;> simp [Nat.pos_of_neZero n])⟩

structure UnaryTable.Spec (T : UnaryTable E) : Prop where
  err_lim : Tendsto (fun n => T.error n / n) atTop (𝓝 0)
  err_nonneg (n : ℕ) : 0 ≤ T.error n
  cov (n : ℕ) [NeZero n] (i : Fin n) (g : AutC) (P : Pt) :
    (T.basis n i).val (E.auto g P) = g ((T.basis n i).val P)
  fin (n : ℕ) [NeZero n] {p : Nat.Primes} (e : ℂ ≃+* Cp p) (i : Fin n) :
    supS E n (.fin e) (T.basis n i) ≤ 1
  arch (n : ℕ) [NeZero n] (g : AutC) (i : Fin n) :
    supS E n (.inf g) (T.basis n i) ≤ Real.exp (T.error n)
  coord (n : ℕ) [NeZero n] (w : World) (f : Sects E 1 n) (i : Fin n) :
    w.v ((T.basis n).repr f i) ≤ Real.exp (T.error n) * supS E n w f
  good (n : ℕ) [NeZero n] {p : Nat.Primes} (hp : E.Good p) (e : ℂ ≃+* Cp p) (f : Sects E 1 n) (i : Fin n) :
    ‖e ((T.basis n).repr f i)‖ ≤ supS E n (.fin e) f

def chosenUnaryTable : UnaryTable E := Classical.epsilon (UnaryTable.Spec E)

def unaryBasis (n : ℕ) [NeZero n] : Basis (Fin n) ℂ (Sects E 1 n) :=
  (chosenUnaryTable E).basis n

def unaryErr : ℕ → ℝ := (chosenUnaryTable E).error

class UnaryBasisAPI : Prop where
  existence (E : Geo) : ∃ T, UnaryTable.Spec E T

namespace UnaryBasisAPI

variable [UnaryBasisAPI]

lemma spec : UnaryTable.Spec E (chosenUnaryTable E) :=
  Classical.epsilon_spec (existence E)

lemma err_lim : Tendsto (fun n => unaryErr E n / n) atTop (𝓝 0) :=
  (spec E).err_lim

lemma err_nonneg (n : ℕ) : 0 ≤ unaryErr E n :=
  (spec E).err_nonneg n

variable (n : ℕ) [NeZero n]

lemma cov (i : Fin n) (g : AutC) (P : Pt) :
    (unaryBasis E n i).val (E.auto g P) = g ((unaryBasis E n i).val P) :=
  (spec E).cov n i g P

lemma fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (i : Fin n) :
    supS E n (.fin e) (unaryBasis E n i) ≤ 1 :=
  (spec E).fin n e i

lemma arch (g : AutC) (i : Fin n) :
    supS E n (.inf g) (unaryBasis E n i) ≤ Real.exp (unaryErr E n) :=
  (spec E).arch n g i

lemma coord (w : World) (f : Sects E 1 n) (i : Fin n) :
    w.v ((unaryBasis E n).repr f i) ≤ Real.exp (unaryErr E n) * supS E n w f :=
  (spec E).coord n w f i

lemma good {p : Nat.Primes} (hp : E.Good p) (e : ℂ ≃+* Cp p) (f : Sects E 1 n) (i : Fin n) :
    ‖e ((unaryBasis E n).repr f i)‖ ≤ supS E n (.fin e) f :=
  (spec E).good n hp e f i

end UnaryBasisAPI

end OAI.NumberTheory.BSD.AG
