module

public import OAI.Geometry.Langlands.EF.Glue.Shapes
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.PrecisionLemmas

/-!
# Aligning the auxiliary code with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable {s : Scale}

structure BoardGood (u : Board s) : Prop where
  xv : XV (s.e / s.H) u
  universal : ∀ (T : (s.Lane → ULane s) → ℤ), TV (s.tiny 6) T →
    ∃ d : Code s, ∀ x, u (fun l => (x l, d l)) = T x

structure Combine (s : Scale) where
  add : s.Cost × s.Cost → s.Cost
  tc : TC (100*s.h^2) add
  sum (j k : s.Cost) :
    (s.exp j).natAbs ≤ s.e^2 → (s.exp k).natAbs ≤ s.e^2 →
    s.exp (add (j,k)) = s.exp j + s.exp k

private def rule (c : Combine s) (f : Coeff s) (b : Fee s) (pt : State s)
    (query : Query s) (p : State s) : ℤ :=
  iv (((query 0).1, p) = (false, pt)) +
    ∑ᶠ j, ∑ᶠ k, iv (query 0 = (true, c.add (j,k))) *
      f (p.1, p.2.1, j) * b (p.2.2, k)

def ruleVol (s : Scale) : ℕ :=
  272 * (width (Bool × State s) +
      ((width (QLane s) + 100*s.h^2) + s.tiny 7 + s.tiny 11
        + width s.Cost + width s.Cost)) + 1

private def target (c : Combine s) (f : Coeff s) (b : Fee s) (pt : State s)
    (x : s.Lane → ULane s) : ℤ :=
  rule c f b pt (fun l => (x l).1)
    (fun l => (x l).2.1, fun l => (x l).2.2.1, fun l => (x l).2.2.2)

variable {f : Coeff s} {b : Fee s}

private theorem target_tv (c : Combine s) (pt : State s)
    (hf : TV (s.tiny 7) f) (hb : TV (s.tiny 11) b) :
    TV (ruleVol s) (target c f b pt) := by
  unfold target rule ruleVol
  dsimp only
  refine TV.add ?_ ?_
  · tvolume
    simp only [Nat.add_zero, finsum_zero, le_refl]
  · tvolume [c.tc, hf, hb]
    simp only [Nat.add_zero, Nat.zero_add, finsum_zero, le_refl]

theorem tame_tv {α : Type} [Bits α] {n : ℕ} {T : α → ℤ}
    (h : TV n T) (x : α) : Tame n (T x) := by
  apply Tame.intCast (Int.natCast_nonneg _)
  rw [zpow_natCast]
  have : |T x| ≤ (2 : ℤ)^n := by
    simpa using Int.ofNat_le.mpr (h.small_eval x)
  exact_mod_cast this

theorem align {u : Board s} (c : Combine s)
    (hvol : ruleVol s ≤ s.tiny 6) (he : s.tiny 6 ≤ s.e)
    (hu : BoardGood u)
    (tf : TV (s.tiny 7) f) (hf : ∀ q a j, f (q,a,j) ≠ 0 → (s.exp j).natAbs ≤ s.e^2)
    (tb : TV (s.tiny 11) b) (hb : ∀ τ j, b (τ,j) ≠ 0 → (s.exp j).natAbs ≤ s.e^2) :
    ∃ d : Code s, Aligned u d f b := by
  let pt : State s := bits.symm (fun _ => false)
  have t := (target_tv c pt tf tb).mono hvol
  obtain ⟨d, hd⟩ := hu.universal _ t
  have eq (q p) : U u d q p = rule c f b pt q p :=
    congrArg (Int.cast : ℤ → ℚ) (hd (fun l => (q l, lanes p l)))
  refine ⟨d, ?_, ?_, ?_⟩
  · simp only [eq, queryId, rule, Prod.mk.injEq, true_and,
      Bool.false_eq_true, false_and, iv_false, zero_mul, finsum_zero, add_zero]
    rw [finsum_eq_single _ pt]
    · simp
    · intro p hp
      simp [hp]
  · intro q a τ
    simp only [eq, regular, rule, Prod.mk.injEq, true_and, Bool.true_eq_false,
      false_and, iv_false, zero_add, FS.intCast_sum, Int.cast_mul, FS.mul_sum]
    rw [FS.sum_comm, C, FS.sum_mul]
    refine finsum_congr fun j => ?_
    rw [FS.sum_comm, B, FS.mul_sum]
    refine finsum_congr fun k => ?_
    rw [finsum_eq_single _ (c.add (j,k))]
    · simp only [iv_true, Int.cast_one, one_mul]
      by_cases h : f (q,a,j) = 0
      · simp [h]
      by_cases g : b (τ,k) = 0
      · simp [g]
      rw [wt, c.sum j k (hf _ _ _ h) (hb _ _ g), zpow_add₀ (by decide), wt, wt]
      exact mul_mul_mul_comm ..
    · intro j₀ hj
      simp [hj]
  · intro q p
    rw [eq]
    exact tame_tv (t.mono he) (fun l => (q l, lanes p l))

end OAI.Geometry.Langlands.EF.Glue
