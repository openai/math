module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-!
# Maps of clouds at controlled cost
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

variable {E : Point} {X Y : Type}
  [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  (A : ACloud E X) (B : ACloud E Y)

/-- Ambient fee estimate at cost c, stretch K. -/
def Bound (f : X →ₗ[E.R] Y) (K c : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    E.h (A.ball r.toNNReal) (f ⁻¹' B.ball (K*r).toNNReal) ≤ .ofReal c

/-- Tame-map fee estimate. -/
def TBound (f : A.tame →ₗ[E.R] B.tame) (K c : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ x : A.tame, x.val ∈ A.ball r.toNNReal →
    B.fee (f x).val (K*r).toNNReal ≤ .ofReal c

theorem bound_iff (f : X →ₗ[E.R] Y) (K c : ℝ) :
    A.Bound B f K c ↔
    ∀ r : ℝ, 0 ≤ r → ∀ x ∈ A.ball r.toNNReal,
      B.fee (f x) (K*r).toNNReal ≤ .ofReal c := by
  simp only [Bound, Point.h, fee, mem_preimage, iSup_le_iff]
  simp_rw [show ∀ (m : E.M) x, f (m • x) = m • f x from E.equivar_linearMap f]

variable {A B} {K c c' : ℝ}

theorem Bound.cost {f} (h : A.Bound B f K c) (h' : c ≤ c') : A.Bound B f K c' :=
  fun r hr => (h r hr).trans (ENNReal.ofReal_le_ofReal h')

theorem TBound.cost {f} (h : A.TBound B f K c) (h' : c ≤ c') : A.TBound B f K c' :=
  fun r hr x hx => (h r hr x hx).trans (ENNReal.ofReal_le_ofReal h')

theorem Bound.tBound {f} (h : A.Bound B f K c)
    (g : A.tame →ₗ[E.R] B.tame) (hg : ∀ x, (g x).val = f x.val) :
    A.TBound B g K c := by
  intro r hr x hx
  rw [hg]
  exact (bound_iff ..).mp h r hr x hx

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
