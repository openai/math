module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Spend
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter
open scoped NNReal ENNReal Topology

/-- Compact balls for a Banach gauge, embedded in a larger Stone
module. The actual Banach vectors are the `tame` elements, locally
exhausted by the balls. -/
@[ext]
structure ACloud (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  ball : ℝ≥0 → Set X
  stone : E.Stone X
  torsion {n : ℕ} : 0 < n → Function.Injective (fun x : X => n • x)
  compact (r) : E.Compact (ball r)
  mono : Monotone ball
  right {x r} : (∀ s, r < s → x ∈ ball s) → x ∈ ball r
  sep : ball 0 = {0}
  add {r s x y} : x ∈ ball r → y ∈ ball s → x+y ∈ ball (r+s)
  neg {r x} : x ∈ ball r → -x ∈ ball r
  root {n : ℕ} {r x} : 0 < n → x ∈ ball (n*r) → ∃ y ∈ ball r, n • y = x

namespace ACloud

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X) {r s : ℝ≥0} {x y : X}

theorem stable (r) : E.Stable (A.ball r) := (A.compact r).stable

theorem zero (r) : (0 : X) ∈ A.ball r :=
  A.mono (zero_le : 0 ≤ r) (by simp [A.sep])

theorem sub (hx : x ∈ A.ball r) (hy : y ∈ A.ball s) :
    x-y ∈ A.ball (r+s) := by
  rw [sub_eq_add_neg]
  exact A.add hx (A.neg hy)

theorem nsmul (n : ℕ) (hx : x ∈ A.ball r) : n • x ∈ A.ball (n*r) := by
  induction n with
  | zero => simpa using A.zero 0
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact A.add ih hx

theorem desmul {n : ℕ} (hn : 0 < n) (hx : n • x ∈ A.ball (n*r)) : x ∈ A.ball r := by
  obtain ⟨y,hy,h⟩ := A.root hn hx
  rwa [← A.torsion hn h]

theorem nsmul_iff {n : ℕ} (hn : 0 < n) :
    n • x ∈ A.ball (n*r) ↔ x ∈ A.ball r :=
  ⟨A.desmul hn, A.nsmul n⟩

/-- Cost of imposing radius `r` on `x`. -/
def fee (x : X) (r : ℝ≥0) : ℝ≥0∞ := E.cost {m | m • x ∈ A.ball r}

theorem fee_anti (x) : Antitone (A.fee x) :=
  fun _ _ h => E.valid.anti (fun _ hm => A.mono h hm)

theorem fee_free (hx : x ∈ A.ball r) : A.fee x r = 0 :=
  nonpos_iff_eq_zero.mp <| E.payFree fun m => A.stable _ m hx

theorem fee_zero_iff : A.fee x r = 0 ↔ x ∈ A.ball r :=
  ⟨E.valid.reflect A.stone (A.compact _), A.fee_free⟩

theorem fee_neg_le (x r) : A.fee (-x) r ≤ A.fee x r := by
  apply E.valid.anti
  intro m h
  change _ ∈ A.ball _
  rw [smul_neg]
  exact A.neg h

theorem fee_neg (x r) : A.fee (-x) r = A.fee x r :=
  (A.fee_neg_le ..).antisymm (by simpa only [neg_neg] using A.fee_neg_le (-x) r)

theorem fee_add (x y r s) : A.fee (x+y) (r+s) ≤ A.fee x r + A.fee y s := by
  unfold fee
  refine E.payBoth le_rfl le_rfl fun m hx hy => ?_
  rw [smul_add]
  exact A.add hx hy

theorem fee_sub (x y r s) : A.fee (x-y) (r+s) ≤ A.fee x r + A.fee y s := by
  simpa only [fee_neg, sub_eq_add_neg] using A.fee_add x (-y) r s

theorem fee_smul (m : E.M) (x r) : A.fee (m • x) r ≤ A.fee x r := by
  refine le_trans (E.valid.anti ?_) (E.valid.residual m {m | m • x ∈ A.ball r})
  simp [mul_smul]

theorem fee_nsmul {n : ℕ} (hn : 0 < n) (x r) :
    A.fee (n • x) (n*r) = A.fee x r := by
  simp [fee, smul_comm _ n, A.nsmul_iff hn]

def Exhausts (x : X) : Prop := ∀ c : ℝ≥0∞, 0 < c → ∃ r, A.fee x r ≤ c

theorem exhausts (hx : x ∈ A.ball r) : A.Exhausts x :=
  fun _ _ => ⟨r, (A.fee_free hx).le.trans zero_le⟩

/-- The Banach vectors of `A`. -/
def tame : Submodule E.R X :=
  Point.Stable.submodule (A := {x | A.Exhausts x})
    (by
      intro m x hx c hc
      obtain ⟨r,h⟩ := hx c hc
      exact ⟨r, (A.fee_smul ..).trans h⟩)
    (A.exhausts (A.zero 0))
    (by
      intro x hx y hy c hc
      have : 0 < c / 2 := ENNReal.half_pos hc.ne'
      obtain ⟨r,h⟩ := hx _ this
      obtain ⟨s,j⟩ := hy _ this
      exact ⟨_, (A.fee_sub ..).trans ((add_le_add h j).trans (ENNReal.add_halves _).le)⟩)

theorem mem_tame :
    x ∈ A.tame ↔ ∀ c : ℝ≥0∞, 0 < c → ∃ r, A.fee x r ≤ c :=
  Iff.rfl

theorem bounded (hx : x ∈ A.ball r) : x ∈ A.tame := A.exhausts hx

theorem of_nsmul_tame {n : ℕ} (hn : 0 < n) (h : n • x ∈ A.tame) : x ∈ A.tame := by
  intro c hc
  obtain ⟨r,hf⟩ := h c hc
  refine ⟨r, ?_⟩
  rw [← A.fee_nsmul hn]
  refine le_trans (A.fee_anti _ ?_) hf
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast hn)

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
