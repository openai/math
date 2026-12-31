module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Decor
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Frames on apartment lines

The line is specified simultaneously in a family of systems. The
component segments are scalar lines (fixed speed, on a reference
that can vary but has fixed valuation). Compatibility uses shears in
both directions on matched summands (`Slot.Matches`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
set_option autoImplicit false

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C}

namespace Slot

open Decor
variable {S : LMS C}

/-- A summand respects points in both directions. -/
structure Matches (p : Slot A) (x : S A) (y : S p.row) : Prop where
  out : Stable S p.same x p.out y
  inc : Stable S p.same.symm y p.inc x

theorem Matches.shift {p : Slot A} {x : S A} {y : S p.row}
    (m : p.Matches x y) (t : ℝ) : p.Matches (shift x t) (shift y t) where
  out := by rw [Stable, S.sum_shift, S.act_shift, m.out]
  inc := by rw [Stable, S.sum_shift, S.act_shift, m.inc]

variable [DecorKit]

theorem Matches.under {p : Slot A} {q : Slot p.row} {x : S A} {y : S p.row} {z : S q.row}
    (m : p.Matches x y) (n : q.Matches y z) : (p.under q).Matches x z :=
  ⟨(DecorKit.law S).seq m.out n.out, (DecorKit.law S).seq n.inc m.inc⟩

theorem Matches.sum {p q : Slot A} {x : S A} {y : S p.row} {z : S q.row}
    (m : p.Matches x y) (n : q.Matches x z) (a : p.Apart q) :
    a.sum.Matches x (S.sum (p.like q) y z) := by
  let h := p.like q
  let law := DecorKit.law S
  exact ⟨law.add (law.seq m.out (law.inl h y z)) (law.seq n.out (law.inr h y z)),
    law.add (law.seq (law.fst h y z) m.inc) (law.seq (law.snd h y z) n.inc)⟩

theorem Matches.mul {p : Slot A} {q : Slot B}
    {x : S A} {y : S B} {z : S p.row} {w : S q.row}
    (m : p.Matches x z) (n : q.Matches y w) :
    (p.mul q).Matches (S.mul x y) (S.mul z w) :=
  ⟨(DecorKit.law S).tensor m.out n.out, (DecorKit.law S).tensor m.inc n.inc⟩

theorem full_matches (x : S A) : (full A).Matches x x :=
  ⟨stable_id S x, stable_id S x⟩

theorem fst_matches (h : A.Same B) (x : S A) (y : S B) : (fst h).Matches (S.sum h x y) x :=
  ⟨(DecorKit.law S).fst .., (DecorKit.law S).inl ..⟩

theorem snd_matches (h : A.Same B) (x : S A) (y : S B) : (snd h).Matches (S.sum h x y) y :=
  ⟨(DecorKit.law S).snd .., (DecorKit.law S).inr ..⟩

theorem move_matches (f : A.Iso B) (x : S A) : (move f).Matches (S.act f x) x :=
  ⟨((DecorKit.law S).iso f.symm ..).mpr (by simp [← S.act_trans]),
    ((DecorKit.law S).iso f ..).mpr le_rfl⟩

def equiv (p : Slot A) (h : p.e = aid _) : A.Iso p.row :=
  ⟨⟨p.out, p.inc, h, p.retract⟩, p.same⟩

theorem Matches.equiv {p : Slot A} {x : S A} {y : S p.row}
    (m : p.Matches x y) (h : p.e = aid _) :
    S.act (p.equiv h) x = y :=
  (allow_match S (p.equiv h)).mp ⟨.inr ⟨_,m.out⟩, .inr ⟨_,m.inc⟩⟩

theorem Matches.fork {p q : Slot A} {x : S A} {y : S p.row} {z : S q.row}
    (m : p.Matches x y) (n : q.Matches x z) (a : p.Apart q) (h : p.e + q.e = aid _) :
    S.act (a.fork h).iso x = S.sum (p.like q) y z :=
  (m.sum n a).equiv (a.e_sum.trans h)

end Slot

variable {I : Type*} (T : I → LMS C)
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Frame F and speeds u describe x as an apartment line. -/
def Fits (F : Frame A ι) (u : ι → ℝ) (x : ∀ i, ℝ → T i A) : Prop :=
  ∀ k, ∃ y : ∀ i, T i (F.piece k).row,
    (∀ i j, rk (y i) = rk (y j)) ∧
    ∀ i t, (F.piece k).Matches (x i t) (shift (y i) (t * u k))

namespace Fits
variable {T} {F : Frame A ι} {G : Frame B κ} {u : ι → ℝ} {v : κ → ℝ}
variable {x : ∀ i, ℝ → T i A} {z : ∀ i, ℝ → T i B}

theorem speed (h : Fits T F u x) (r : ℝ) :
    Fits T F (fun k => u k + r) (fun i t => shift (x i t) (t * r)) := by
  intro k
  obtain ⟨y,h₁,h₂⟩ := h k
  exact ⟨y, h₁, fun i t => by rw [mul_add, ← shift_shift]; exact (h₂ i t).shift _⟩

theorem scale (h : Fits T F u x) (r : ℝ) :
    Fits T F (fun k => r * u k) (fun i t => x i (r * t)) := by
  intro k
  obtain ⟨y,h₁,h₂⟩ := h k
  exact ⟨y, h₁, fun i t => by rw [← mul_assoc, mul_comm t]; exact h₂ ..⟩

variable [DecorKit]

theorem stationary (y : ∀ i, T i A) (h : ∀ i j, rk (y i) = rk (y j)) :
    Fits T (Frame.single A) (fun _ => 0) (fun i _ => y i) :=
  fun _ => ⟨y, h, fun i _ => by erw [mul_zero, shift_zero]; exact Slot.full_matches _⟩

theorem act (h : Fits T F u x) (f : A.Iso B) :
    Fits T (F.act f) u (fun i t => (T i).act f (x i t)) := by
  intro k
  obtain ⟨y,h₁,h₂⟩ := h k
  exact ⟨y, h₁, fun i t => (Slot.move_matches ..).under (h₂ i t)⟩

theorem sum (h : Fits T F u x) (g : Fits T G v z) (e : A.Same B) :
    Fits T (F.sum G e) (Sum.elim u v) (fun i t => (T i).sum e (x i t) (z i t)) := by
  rintro (k|k)
  · obtain ⟨y,h₁,h₂⟩ := h k
    exact ⟨y, h₁, fun i t => (Slot.fst_matches ..).under (h₂ i t)⟩
  · obtain ⟨y,h₁,h₂⟩ := g k
    exact ⟨y, h₁, fun i t => (Slot.snd_matches ..).under (h₂ i t)⟩

theorem mul (h : Fits T F u x) (g : Fits T G v z) :
    Fits T (F.mul G) (fun k => u k.1 + v k.2) (fun i t => (T i).mul (x i t) (z i t)) := by
  intro k
  change ∃ y : ∀ i, T i ((F.piece k.1).row * (G.piece k.2).row), _
  obtain ⟨y,h₁,h₂⟩ := h k.1
  obtain ⟨w,g₁,g₂⟩ := g k.2
  refine ⟨fun i => (T i).mul (y i) (w i), ?_, ?_⟩
  · intro i j
    erw [LMS.rk_mul, LMS.rk_mul, h₁ i j, g₁ i j]
  · intro i t
    erw [mul_add, ← LMS.shift_mul_shift]
    exact (h₂ i t).mul (g₂ i t)

end Fits

/-- A split line with speeds satisfying P, presented as an expression. -/
inductive Run (P : ℝ → Prop) : {A : Row C} → (∀ i, ℝ → T i A) → Prop
  | line {A : Row C} (y : ∀ i, T i A) (r : ℝ) (pr : P r) (same : ∀ i j, rk (y i) = rk (y j)) :
    Run P (fun i t => BT.shift (y i) (t * r))
  | sum {A B : Row C} (h : Row.Same A B) {x : ∀ i, ℝ → T i A} {z : ∀ i, ℝ → T i B} :
    Run P x → Run P z → Run P (fun i t => (T i).sum h (x i t) (z i t))
  | act {A B : Row C} (f : Row.Iso A B) {x : ∀ i, ℝ → T i A} :
    Run P x → Run P (fun i t => (T i).act f (x i t))

variable {T} {F : Frame A ι} {u : ι → ℝ} {x : ∀ i, ℝ → T i A}

lemma Frame.univ_nonempty (F : Frame A ι) : (Finset.univ : Finset ι).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro e
  exact Slot.row_nonzero A (by rw [← F.total, e, Finset.sum_empty])

section
variable [DecorKit]

/-- Collapse a nonempty mask, tracking matches. -/
theorem Fits.collapse (h : Fits T F u x) (P : ℝ → Prop)
    {s : Finset ι} (ne : s.Nonempty) (hp : ∀ k ∈ s, P (u k)) :
    ∃ p : Slot A, p.e = F.mask s ∧
      ∃ y : ∀ i, ℝ → T i p.row, Run T P y ∧ ∀ i t, p.Matches (x i t) (y i t) := by
  let W (s : Finset ι) (p : Slot A) := (∀ k ∈ s, P (u k)) →
    ∃ y : ∀ i, ℝ → T i p.row, Run T P y ∧ ∀ i t, p.Matches (x i t) (y i t)
  suffices ∃ p : Slot A, p.e = F.mask s ∧ W s p by
    obtain ⟨p,e,hp'⟩ := this
    exact ⟨p,e,hp' hp⟩
  refine F.collapse W ?_ ?_ ne
  · intro k hk
    obtain ⟨y,h₁,h₂⟩ := h k
    exact ⟨_, .line y (u k) (hk k (by simp)) h₁, h₂⟩
  · intro _ k s p a _ _ hk hs hp
    obtain ⟨z,rz,mz⟩ := hk fun j hj => hp j (Finset.mem_insert.mpr
      (.inl (Finset.mem_singleton.mp hj)))
    obtain ⟨y,ry,my⟩ := hs fun j hj => hp j (Finset.mem_insert_of_mem hj)
    exact ⟨_, .sum ((F.piece k).like p) rz ry, fun i t => (mz i t).sum (my i t) a⟩

theorem Fits.run (h : Fits T F u x) (P : ℝ → Prop) (hp : ∀ k, P (u k)) :
    Run T P x := by
  obtain ⟨p,e,y,r,m⟩ := h.collapse P F.univ_nonempty (fun k _ => hp k)
  let f := p.equiv (e.trans F.total)
  have g : x = fun i t => (T i).act f.symm (y i t) := by
    funext i t
    rw [← (m i t).equiv (e.trans F.total)]
    simp [← LMS.act_trans, f]
  rw [g]
  exact .act f.symm r

end

open Filter
variable {P : ℝ → Prop}

theorem Run.rk_eq (h : Run T P x) (i j : I) (t : ℝ) :
    rk (x i t) = rk (x j t) := by
  induction h with
  | line _ _ _ same => simp [rk_shift, same i j]
  | sum e _ _ a b =>
    apply mul_left_cancel₀ e.sum.dim_ne_zero
    rw [LMS.rk_sum, LMS.rk_sum, a,b]
  | act _ _ a => simpa

theorem Run.low (h : Run T P x) (s : ℝ) (hp : ∀ r, P r → r < s)
    (i : I) (b : ℝ) :
    ∀ᶠ t : ℝ in atTop, shift (x i t) (-t * s) ≤ shift (x i 0) b := by
  induction h with
  | line y r hr _ =>
    filter_upwards [eventually_ge_atTop (-b/(s-r))] with t ht
    simp only [zero_mul, shift_zero, shift_shift]
    apply shift_mono le_rfl
    linarith only [(div_le_iff₀ (sub_pos.mpr (hp r hr))).mp ht]
  | sum e _ _ a b =>
    filter_upwards [a,b] with t h k
    rw [← LMS.sum_shift, ← LMS.sum_shift]
    exact (T i).sum_mono e h k
  | act f _ a =>
    filter_upwards [a] with t h
    simpa only [LMS.act_shift] using (T i).act_mono f h

theorem Run.high (h : Run T P x) (s : ℝ) (hp : ∀ r, P r → s < r)
    (i : I) (b : ℝ) :
    ∀ᶠ t : ℝ in atTop, shift (x i 0) b ≤ shift (x i t) (-t * s) := by
  induction h with
  | line y r hr _ =>
    filter_upwards [eventually_ge_atTop (b/(r-s))] with t ht
    simp only [zero_mul, shift_zero, shift_shift]
    apply shift_mono le_rfl
    linarith only [(div_le_iff₀ (sub_pos.mpr (hp r hr))).mp ht]
  | sum e _ _ a b =>
    filter_upwards [a,b] with t h k
    rw [← LMS.sum_shift, ← LMS.sum_shift]
    exact (T i).sum_mono e h k
  | act f _ a =>
    filter_upwards [a] with t h
    simpa only [LMS.act_shift] using (T i).act_mono f h

theorem Run.range (h : Run T P x) (i : I) (t H : ℝ) (ht : 0 ≤ t)
    (hp : ∀ r, P r → |r| ≤ H) :
    shift (x i 0) (-(t*H)) ≤ x i t ∧ x i t ≤ shift (x i 0) (t*H) := by
  induction h with
  | line y r hr _ =>
    simp only [zero_mul, shift_zero]
    rw [← mul_neg]
    obtain ⟨h,k⟩ := abs_le.mp (hp r hr)
    exact ⟨shift_mono le_rfl (by gcongr), shift_mono le_rfl (by gcongr)⟩
  | sum e _ _ a b =>
    rw [← LMS.sum_shift, ← LMS.sum_shift]
    exact ⟨(T i).sum_mono e a.1 b.1, (T i).sum_mono e a.2 b.2⟩
  | act f _ a =>
    rw [← LMS.act_shift, ← LMS.act_shift]
    exact ⟨(T i).act_mono f a.1, (T i).act_mono f a.2⟩

open BTMetric

theorem Run.ray (h : Run T P x) (i : I) (t s : ℝ) :
    dist (x i t) (x i s) = |t-s| * dist (x i 1) (x i 0) := by
  induction h with
  | line =>
    rw [dist_shift_shift_self, dist_shift_shift_self, ← sub_mul, abs_mul]
    simp
  | act _ _ ih => simpa
  | sum e _ _ a b =>
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
    apply mul_left_cancel₀ e.sum.dim_ne_zero
    rw [LMS.dist_sum_sq, mul_left_comm e.sum.dim, LMS.dist_sum_sq, a,b]
    ring

/-- Apartment increments are determinate: tensoring with arbitrary
increments gives the independent distance formula. -/
theorem Run.dist_mul (h : Run T P x) (i : I) (t s : ℝ) (y z : T i B) :
    dist ((T i).mul (x i t) y) ((T i).mul (x i s) z)^2 =
      dist (x i t) (x i s)^2 + dist y z^2 +
      2 * (rk (x i t) - rk (x i s)) * (rk y - rk z) := by
  induction h with
  | line =>
    rw [LMS.shift_mul, LMS.shift_mul, dist_shift_left_sq, dist_shift_right_sq,
      dist_shift_left_sq, dist_shift_right_sq]
    simp only [LMS.dist_mul_right, rk_shift, LMS.rk_mul, LMS.mass, dist_self]
    ring
  | act f _ ih =>
    have k w l : (T i).mul ((T i).act f w) l = (T i).act (f.mul (.refl B)) ((T i).mul w l) := by
      rw [LMS.act_mul,LMS.act_refl]
    simpa [k]
  | @sum A D e x w _ _ a b =>
    rw [← (T i).dist_act (.sumMul e B), LMS.act_sumMul, LMS.act_sumMul]
    apply mul_left_cancel₀ (e.mul (.refl B)).sum.dim_ne_zero
    rw [LMS.dist_sum_sq, a,b]
    rw [← (Row.Iso.sumMul e B).dim_eq, Row.dim_mul, Row.dim_mul, Row.dim_mul]
    linear_combination
      - B.dim * (T i).dist_sum_sq e (x i t) (x i s) (w i t) (w i s) +
      (- B.dim * dist y z ^ 2) * Row.dim_sum e +
      (-2 * B.dim * (rk y - rk z)) * (T i).rk_sum e (x i t) (w i t) +
      (2 * B.dim * (rk y - rk z)) * (T i).rk_sum e (x i s) (w i s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
