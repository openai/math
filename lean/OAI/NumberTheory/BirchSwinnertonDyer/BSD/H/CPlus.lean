module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlusModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Plus.CPlusImpl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

theorem cplus_exists (p : Nat.Primes) : Nonempty (CPlusModel p) := by
  -- Construction in CPlusImpl
  exact Plus.model p

@[no_expose]
def CPlus.model (p : Nat.Primes) : CPlusModel p :=
  (cplus_exists p).some

/-- Enhanced p-adic coefficient field, realized by a metric ultrapower. -/
abbrev CPlus (p : Nat.Primes) : Type := (CPlus.model p).K

namespace CPlus

lemma exists_norm_eq (p : Nat.Primes) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x : CPlus p, ‖x‖ = r :=
  (model p).norm_surj hr

lemma sphere {p : Nat.Primes} (x : ℕ → CPlus p) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n)
    (h : ∀ n m, n ≤ m → dist (x n) (x m) ≤ r n) :
    ∃ a : CPlus p, ∀ n, dist (x n) a ≤ r n :=
  (model p).sphere x r hr h

variable {F : Type} [Field F] [NumberField F] [Places F]

/-- Fix an embedding of each completion. -/
def base (v : FPlace F) : v.Completion →ₐ[ℚ_[v.p]] CPlus v.p :=
  IsAlgClosed.lift

@[simp] lemma norm_base (v : FPlace F) (x : v.Completion) :
    ‖base v x‖ = ‖x‖ :=
  norm_eq_of_algHom _ _

lemma isometry_base (v : FPlace F) : Isometry (base v) :=
  AddMonoidHomClass.isometry_of_norm (base v) (norm_base v)

/-- Inclusion of `F` at `v`. -/
def embed (v : FPlace F) : F →+* CPlus v.p :=
  (base v).toRingHom.comp (algebraMap F v.Completion)

@[simp] lemma base_algebraMap (v : FPlace F) (x : F) :
    base v (algebraMap F v.Completion x) = embed v x := rfl

lemma norm_embed (v : FPlace F) (x : F) :
    ‖embed v x‖ = ‖algebraMap F v.Completion x‖ :=
  norm_base v _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlus
