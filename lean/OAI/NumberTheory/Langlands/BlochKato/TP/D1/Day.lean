module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Staff
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Single-site bare data for synchronized Tate comparison

Fixed site prime and ENV coefficients (other cutoff normalized to zero).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable (K : Type) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (E : Point)

structure Day where
  p : ℕ
  base : Warp E.R (Paint K)
  staff : ENV.Staff base Unit

variable {K E}

namespace Day

variable (D : Day K E)

abbrev bulb (x : ℕ) (c : ℝ) : Warp E.R (Paint K) := D.staff.patch x c 0

abbrev lit (x : ℕ) (c : ℝ) (i : ℕ) := (D.bulb x c).F (height D.p i)

abbrev scalar (i : ℕ) := D.base.F (height D.p i)

abbrev ascend (x : ℕ) (a c : ℝ) (J : Set (Paint K)) :
    (D.bulb x a).CoOp (D.bulb x c) J 0 :=
  (D.staff.raise x a 0 c 0).cut (Set.empty_subset J)

abbrev ferry (x z : ℕ) (B : Seam K) (c a : ℝ) (r : Paint K)
    {J} (sub : {seam x z B} ⊆ J) :
    (D.bulb z a).CoOp (D.bulb x c) J r :=
  (D.staff.move x z B c 0 a 0 r).cut sub

variable (T : Zoom E)

abbrev room (x : ℕ) (c : ℝ) (J d j) := Case T (D.lit x c) J d j

def raise (x : ℕ) (a c : ℝ) (J d j) :
    D.room T x a J d j →ₗ[T.target.R] D.room T x c J d j :=
  run T (fun _ => (D.ascend x a c J).op _) (add_zero d).le j

def move (x z : ℕ) (B : Seam K) (c a : ℝ) (r : Paint K)
    {J} (sub : {seam x z B} ⊆ J) {d e} (pay : d+r ≤ e) (j) :
    D.room T z a J d j →ₗ[T.target.R] D.room T x c J e j :=
  run T (fun _ => (D.ferry x z B c a r sub).op _) pay j

variable {x z : ℕ} {a c : ℝ} {J J' : Set (Paint K)} {d d' e e' : Paint K} {j : ℤ}

lemma grow_raise (h : d ≤ e) (v) :
    grow T (D.lit x c) J h j (D.raise T x a c J d j v) =
      D.raise T x a c J e j (grow T (D.lit x a) J h j v) := by
  rw [raise,raise,run_pre,run_post]

lemma inlay_raise (h : J ⊆ J') (v) :
    inlay T (D.lit x c) h d j (D.raise T x a c J d j v) =
      D.raise T x a c J' d j (inlay T (D.lit x a) h d j v) := by
  rw [raise,raise,inlay_run]
  simp only [ascend,Warp.CoOp.cut_op,Fabric.Op.cut_cut]

variable {B : Seam K} {r : Paint K} (sub : {seam x z B} ⊆ J)

lemma grow_move (h : d ≤ d') (k : e ≤ e') (s : d + r ≤ e) (t : d' + r ≤ e') (v) :
    grow T (D.lit x c) J k j (D.move T x z B c a r sub s j v) =
      D.move T x z B c a r sub t j (grow T (D.lit z a) J h j v) := by
  rw [move,move,run_pre,run_post]

lemma inlay_move (h : J ⊆ J') (s : d + r ≤ e) (v) :
    inlay T (D.lit x c) h e j (D.move T x z B c a r sub s j v) =
      D.move T x z B c a r (sub.trans h) s j (inlay T (D.lit z a) h d j v) := by
  rw [move,move,inlay_run]
  simp only [ferry,Warp.CoOp.cut_op,Fabric.Op.cut_cut]

end Day

abbrev hem (x : ℕ) (r : ℝ) := (Pi.single x r : ℕ → ℝ)

@[simp] lemma hem_self (x r) : hem x r x = r := Pi.single_eq_same ..

@[simp] lemma hem_away {x i} (h : i ≠ x) (r) : hem x r i = 0 := Pi.single_eq_of_ne h _

lemma hem_mono (x : ℕ) : Monotone (hem x) := by
  intro a b h i
  rcases eq_or_ne i x with rfl|ne <;> simp_all

@[simp] lemma hem_zero (x : ℕ) : hem x 0 = 0 := by simp [hem]

lemma hem_nonneg (x : ℕ) {r} (h : 0 ≤ r) : 0 ≤ hem x r :=
  (hem_zero x ▸ hem_mono x h)


end OAI.NumberTheory.Langlands.BlochKato.TP.D1
