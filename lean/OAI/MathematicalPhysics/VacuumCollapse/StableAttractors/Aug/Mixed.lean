module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs

-- internal

/-!
# Smoothness for inverses, with loss

A finite ladder of spaces with coherent drops. A compatible family of
operators at each level is smooth after taking a loss. Its inverses are
then smooth after a sufficiently large loss, provided they are controlled
at all levels.

Both polynomially smooth and classical versions. Used for moving
Jacobians and for resolvents in spectral projection [V F5].

The proof uses finite interpolation (`poly_fit` in `Fit`). We seek a
right inverse with loss: A(x) P(x) = drop. At finitely many sample
points, suppose a smooth P already matches. To add a sample y, set

  Q(x) = P(x) + A(y)⁻¹ (drop − A(x) P(x)),

with one additional drop for smoothness. This exact identity takes
the place of repeatedly differentiating a resolvent identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Function Filter Topology Set Scale

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  (D : ∀ {i j}, i ≤ j → E j →L[ℝ] E i)
  (coh : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) x, D h (D g x) = D (h.trans g) x)
  {n r lo hi : ℕ} (room : lo + (n+2)*r ≤ hi)

include coh room

public theorem polyAt_inverse_loss {K : Scale} {x : ℋ X} [CompleteSpace (E lo)]
    (A B : ∀ i ∈ Icc lo hi, ℋ (X → E i →L[ℝ] E i))
    (inv : ∀ i h, ∀ y : ℋ X, K.Negl (y-x) →
      Ev (LeftInverse (B i h y) (A i h y)) ∧
      Ev (RightInverse (B i h y) (A i h y)) ∧ K.Modt (B i h y))
    (compat : ∀ i j h g (le : i ≤ j), ∀ y : ℋ X, K.Negl (y-x) →
      Ev (∀ v, D le (A j g y v) = A i h y (D le v)))
    (smooth : ∀ i ∈ Icc lo hi, ∀ j g (gap : i+r ≤ j),
      K.PolyAt (n+1) (fun y => (D (by omega : i ≤ j)).comp (A j g y)) x) :
    K.PolyAt n (fun y => (D (by omega : lo ≤ hi)).comp
      (B hi (right_mem_Icc.mpr (by omega)) y)) x := /-impl-/ by
  refine poly_fit fun k hk Y hY => ?_
  -- Interpolate at m points at any level i with room.
  suffices fit : ∀ m i : ℕ, i + m*r ≤ hi → ∀ h : i ∈ Icc lo hi,
      ∃ P : ℋ (X → E hi →L[ℝ] E i), K.PolyAt (n+1) P x ∧
        ∀ a < m, Ev (∀ v, A i h (Y a) (P (Y a) v) = D h.2 v) by
    have le : lo ≤ hi := by omega
    have h : lo ∈ Icc lo hi := ⟨le_rfl, le⟩
    have g : hi ∈ Icc lo hi := ⟨le, le_rfl⟩
    have hk : k ≤ n+1 := by exact_mod_cast hk
    obtain ⟨P, hp, he⟩ := fit (k+1) lo ((Nat.add_le_add_left
      (Nat.mul_le_mul_right r (Nat.succ_le_succ hk)) _).trans room) h
    refine ⟨P, hp, fun a ha => ?_⟩
    evt [he a (Nat.lt_succ_of_le ha), (inv lo h _ (hY a)).1,
      (inv hi g _ (hY a)).2.1, compat lo hi h g le _ (hY a)] with he left right e
    refine ContinuousLinearMap.ext fun v => left.injective ?_
    rw [he, ContinuousLinearMap.comp_apply, ← e, right v]

  intro m
  induction m with
  | zero =>
    exact fun _ _ _ => ⟨fun _ => 0, .const .zero, by simp⟩
  | succ m ih =>
    intro i hi' h
    let j := i+r
    have le : i ≤ j := Nat.le_add_right ..
    rw [Nat.succ_mul] at hi'
    have g : j ∈ Icc lo hi := ⟨h.1.trans le, by omega⟩
    obtain ⟨P, hp, he⟩ := ih j (by omega) g
    -- Descend from j to i, adding the next sample.
    refine ⟨fun y => (D le).comp (P y) +
      (B i h (Y m)).comp (D h.2 - ((D le).comp (A j g y)).comp (P y)), ?_, ?_⟩
    · exact ((PolyAt.const (const_m _)).clm_comp hp).add
        ((PolyAt.const (inv i h _ (hY m)).2.2).clm_comp
          ((PolyAt.const (const_m _)).sub ((smooth i h j g le_rfl).clm_comp hp)))
    intro a ha
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha|rfl
    · evt [he a ha, compat i j h g le _ (hY a)] with he e
      intro v
      rw [he, coh, sub_self, map_zero, add_zero, ← e, he, coh]
    · evt [(inv i h _ (hY a)).2.1, compat i j h g le _ (hY a)] with right e
      intro v
      rw [map_add, right _, ← e, add_sub_cancel]

public theorem contDiffAt_inverse_loss {x : X} [CompleteSpace (E lo)]
    (A B : ∀ i ∈ Icc lo hi, X → E i →L[ℝ] E i)
    (inv : ∀ i h, ∃ M : ℝ, ∀ᶠ y in 𝓝 x,
      LeftInverse (B i h y) (A i h y) ∧ RightInverse (B i h y) (A i h y) ∧ ‖B i h y‖ ≤ M)
    (compat : ∀ i j h g (le : i ≤ j),
      ∀ᶠ y in 𝓝 x, ∀ v, D le (A j g y v) = A i h y (D le v))
    (smooth : ∀ i ∈ Icc lo hi, ∀ j g (gap : i+r ≤ j),
      ContDiffAt ℝ (n+1) (fun y => (D (by omega : i ≤ j)).comp (A j g y)) x) :
    ContDiffAt ℝ n (fun y => (D (by omega : lo ≤ hi)).comp
      (B hi (right_mem_Icc.mpr (by omega)) y)) x := /-impl-/ by
  have cv {y : ℋ X} (hy : Ep.K.Negl (y-x)) : Cv y x :=
    tendsto_sub_nhds_zero_iff.mp hy.cv
  refine Ev.const_iff.mp ((polyAt_inverse_loss E D coh room (x := x) (K := Ep.K)
    (fun i h => A i h) (fun i h => B i h) ?_ ?_ ?_).reg n le_rfl)
  · intro i h y hy
    obtain ⟨M, hm⟩ := inv i h
    have H := (cv hy).eventually hm
    exact ⟨H.mono fun _ f => f.1, H.mono fun _ f => f.2.1,
      modt_of_bound M (H.mono fun _ f => f.2.2)⟩
  · exact fun i j h g le _ hy => (cv hy).eventually (compat i j h g le)
  · exact fun i h j g gap => PolyAt.of_cv (smooth i h j g gap) tendsto_const_nhds

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
