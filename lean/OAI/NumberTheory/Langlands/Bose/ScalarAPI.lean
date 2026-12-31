module

public import OAI.NumberTheory.Langlands.Bose.Basic
public import OAI.NumberTheory.Langlands.Bose.Nu
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.Analysis.Langlands.WithBotToEReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.Tensor.Subbox
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

/-! # One-row Bose model tensor with finite caps

For clients using ordinary finite price API, in particular Paper I
Section Y. We single out a final leg (parameter `d`); can set its cap `k` to
zero if unwanted, e.g. before an increment.
-/

namespace OAI.NumberTheory.Langlands.Bose.Scalar

open Tensor

abbrev Index (ι : Type) (n k : ℕ) :=
  (Fin (n+1) × (ι → Fin (n+1))) × Fin (k+1)

variable {X K E ι : Type} [Fintype ι]

def fmt (φ : E → X) (r : AffineEnd E) (a : ι → AffineEnd E) (d : AffineEnd E)
    (n k : ℕ) : Format X (Index ι n k) :=
  ((Format.single (φ r.1)).prod (.pi fun i => .single (φ (a i).1))).prod (.single (φ d.1))

def score (b : ℝ) (r : AffineEnd E) (a : ι → AffineEnd E) (d : AffineEnd E)
    (pen : ℕ → ℝ) {n k : ℕ} (i : Index ι n k) : ℝ :=
  -(r.2 / b * i.1.1.val) + (∑ j, (a j).2 / b * (i.1.2 j).val) +
    (d.2 / b * i.2.val - pen i.2.val)

def entry [Zero K] [One K] {n k : ℕ} (i : Index ι n k) : K :=
  if i.1.1.val = (∑ j, (i.1.2 j).val) + i.2.val then 1 else 0

def model [Field K] (p : Price X K) (φ : E → X) (b : ℝ) (r : AffineEnd E)
    (a : ι → AffineEnd E) (d : AffineEnd E)
    (pen : ℕ → ℝ) (n k : ℕ) : EReal :=
  wExtend (p.score (fmt φ r a d n k) entry (score b r a d pen))

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum of root and others; excludes distinguished leg. -/
def peak (r : AffineEnd E) (a : ι → AffineEnd E) (z : E) : ℝ :=
  (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty fun i =>
    aff (i.elim r a) z

theorem peak_le_iff (r : AffineEnd E) (a : ι → AffineEnd E) (z : E) (c : ℝ) :
    peak r a z ≤ c ↔ aff r z ≤ c ∧ ∀ i, aff (a i) z ≤ c := by
  simp only [peak, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Option.forall,
    Option.elim_none, Option.elim_some]

end OAI.NumberTheory.Langlands.Bose.Scalar

/-! ## API: Paper I Section Y Scalar pressure

Use via
```
have H := ScalarAPI.law hp hτ φ hgap hb r a hfee d
-- H.with_last hd, H.without_last
```
-/

namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Tensor Scalar

structure Scalar.Law {X K E ι} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (p : Price X K) (φ : E → X) (b : ℝ)
    (r : AffineEnd E) (a : ι → AffineEnd E) (d : AffineEnd E) : Prop where
  without_last :
    (⨆ n, model p φ b r a d 0 n 0) =
      ↑(∫ z, peak r a z - aff r z ∂(nu E b))
  with_last : d.2 < r.2 →
    (⨆ n, model p φ b r a d 0 n n) =
      ↑(∫ z, max (peak r a z) (aff d z) - aff r z ∂(nu E b))
  integrable_without :
    Integrable (fun z => peak r a z - aff r z) (nu E b)
  integrable_with : d.2 < r.2 →
    Integrable (fun z => max (peak r a z) (aff d z) - aff r z) (nu E b)

class ScalarAPI : Prop where
  law : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → τ.side = 0 →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (φ : E → X), (∀ x y, p.gap τ (φ x) (φ y) = dist x y) →
    ∀ {b}, 0 < b → ∀ {ι} [Fintype ι] (r : AffineEnd E) (a : ι → AffineEnd E),
    (∀ i, (a i).2 < r.2) → ∀ d, Scalar.Law p φ b r a d

end OAI.NumberTheory.Langlands.Bose

/-! ## Basics for finite caps -/

namespace OAI.NumberTheory.Langlands.Bose.Scalar

open Tensor

variable {X K E ι : Type} [Field K] [Fintype ι]
  (φ : E → X) (b : ℝ) (r : AffineEnd E) (a : ι → AffineEnd E) (d : AffineEnd E)

theorem local_score (pen : ℕ → ℝ) (n k : ℕ) :
    (fmt φ r a d n k).LocalSum (score b r a d pen) := by
  open Format.LocalSum in
  exact ((single _ (fun i : Fin (n+1) => -(r.2/b * i.val))).prod
    ((pi fun j => single _ (fun i : Fin (n+1) => (a j).2/b * i.val)).congr
      fun _ => finsum_eq_sum_of_fintype _)).prod
    (single _ (fun i : Fin (k+1) => d.2/b * i.val - pen i.val))

variable {φ b r a d} [ScoreAPI] {p : Price X K} {τ} {pen : ℕ → ℝ}

theorem model_mono (hp : p.Law τ) {n k n' k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    model p φ b r a d pen n k ≤ model p φ b r a d pen n' k' := by

  apply wExtend_mono
  let f := Fin.castLE (Nat.succ_le_succ hn)
  let g := Fin.castLE (Nat.succ_le_succ hk)
  have H : (fmt φ r a d n k).Subbox (fmt φ r a d n' k')
      (fun i => ((f i.1.1, fun j => f (i.1.2 j)), g i.2)) :=
    .prod (.prod (.single _ (Fin.castLE_injective _))
      (.pi fun _ => .single _ (Fin.castLE_injective _)))
      (.single _ (Fin.castLE_injective _))
  refine hp.score.subbox_le H ?_ (local_score φ b r a d pen n' k') ?_
  · intro; rfl
  · intro; rfl

theorem model_pen (hp : p.Law τ) {pen' : ℕ → ℝ} (h : pen ≤ pen') {n k} :
    model p φ b r a d pen' n k ≤ model p φ b r a d pen n k := by
  unfold model
  apply wExtend_mono
  rw [← add_zero (p.score _ _ (score b r a d pen)), ← WithBot.coe_zero]
  refine hp.score.mono (local_score ..) 0 (fun i _ => ?_)
  rw [add_zero]
  exact add_le_add le_rfl (sub_le_sub le_rfl (h _))

theorem model_ne_bot (hp : p.Law τ) {n k} :
    model p φ b r a d pen n k ≠ ⊥ := by
  unfold model
  rw [ne_eq, wExtend_eq_bot, hp.score.bot_iff]
  intro h
  simpa [entry] using congrFun h ((0, fun _ => 0), 0)

end OAI.NumberTheory.Langlands.Bose.Scalar
