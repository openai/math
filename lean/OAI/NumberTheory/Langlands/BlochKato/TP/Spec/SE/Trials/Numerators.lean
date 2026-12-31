module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Trials.Boxes

/-!
# Passing equations and hits to the limit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


namespace Trials

open Filter

variable {ι T σ : Type} [Fintype ι] {K : ℝ} {B : T → Band ι} {E : Set (Word T)}
    {P : σ → Rect ι} (N : Trials K B E P)

def dRep : N.Rep :=
  ⟨fun i => (N.s i).d, 0, Eventually.of_forall fun i => by
    rw [zero_mul]
    exact (N.fits i).d_tick⟩

def letterRep (t : T) : N.Rep :=
  ⟨fun i => (N.s i).letter t, 1, Eventually.of_forall fun i => by
    rw [one_mul]
    exact (N.fits i).letter_tick t⟩

def inputRep (j : σ) : N.Rep :=
  ⟨fun i => (N.s i).input j, 0, Eventually.of_forall fun i => by
    rw [zero_mul]
    exact (N.fits i).input_tick j⟩

def d := N.classOf N.dRep

def letter (t : T) := N.classOf (N.letterRep t)

def input (j : σ) := N.classOf (N.inputRep j)

def numer := Term.numer N.d (fun a => N.cut a) N.letter N.input

def numerRep :=
  Term.numer N.dRep (fun a => N.cutRep a) N.letterRep N.inputRep

theorem class_numer (p : Term T σ) : N.classOf (N.numerRep p) = N.numer p := by
  apply map_term <;> intros <;> rfl

theorem eval_numer (p : Term T σ) (i) : N.eval i (N.numerRep p) = (N.s i).numer p := by
  apply map_term <;> intros <;> rfl

theorem null_of_large (x : N.Rep) (w : ℝ)
    (h : ∀ᶠ i in N.l, (N.s i).X.Tick (N.s i).c ((w-(N.s i).M) * (N.s i).β) (N.eval i x)) :
    N.classOf x = 0 := by
  rw [N.null]
  intro a
  filter_upwards [h,N.large (w-a)] with i hi hm
  exact hi.mono (mul_le_mul_of_nonneg_right (by linarith) (N.fits i).β_pos.le)

theorem equation (q : Word T) (hq : q ∈ E) : Word.numer N.d N.letter q = 0 := by
  rw [← map_word (e := N.d) (m := N.letter) (d := N.dRep) (l := N.letterRep)
    N.classOf rfl (fun _ => rfl)]
  apply N.null_of_large _ q.weight
  exact Eventually.of_forall fun i => by
    rw [map_word (d := N.dRep) (l := N.letterRep)
      (e := (N.s i).d) (m := (N.s i).letter) (N.eval i) rfl (fun _ => rfl)]
    exact (N.fits i).equation q hq

theorem paid (q : Rect ι) (p : Term T σ) (h : ∀ᶠ i in N.l, (N.s i).Hits K q p)
    (k : ℕ) :
    N.project (shifted K q (k+p.weight)) (N.d^k * N.numer p) = 0 := by
  rw [d, ← map_pow, ← N.class_numer, ← map_mul, project, screen_class]
  apply N.null_of_large _ 0
  filter_upwards [h, N.large (2 * (k:ℝ))] with i hi hk
  rw [eval_screen, map_mul, map_pow, eval_numer, zero_sub]
  exact Trial.clears (N.fits i) hi k hk

theorem survives [Finite σ] : ∃ j, N.d * N.input j ≠ 0 := by
  by_contra! h
  simp only [d, input, ← map_mul, N.null] at h
  have := N.nonempty
  obtain ⟨i,hi⟩ := (eventually_all.mpr (fun j => h j (-1))).exists
  obtain ⟨j,hj⟩ := (N.fits i).survives
  specialize hi j
  rw [map_mul] at hi
  exact hj (hi.better (by simpa using (N.fits i).β_pos))

private theorem bound (x : N.Rep) (b : Face ι → ℝ)
    (h : ∀ i j, (N.s i).X.Bound home (normal (N.s i).e j) (b j + (N.s i).η) (N.eval i x))
    (j : Face ι) :
    N.lies j (b j) (N.classOf x) :=
  ⟨x,1,rfl,Eventually.of_forall fun i => by rw [one_mul]; exact h i j⟩

theorem d_spot :
    N.lo.Cap 0 N.d ∧ N.boxed (offset K) N.d :=
  ((N.packed_iff ..).mp (N.bound N.dRep _ (fun i => (N.fits i).d_box))).2

theorem letter_spot (t : T) :
    N.lo.Cap 0 (N.letter t) ∧ N.boxed (B t + offset K) (N.letter t) :=
  ((N.packed_iff ..).mp (N.bound (N.letterRep t) _ (fun i => (N.fits i).letter_box t))).2

theorem input_spot (j : σ) :
    N.hi.Cap (-(P j).lo) (N.input j) ∧
    N.lo.Cap (P j).hi (N.input j) ∧
    N.boxed ((P j).box + (1:ℕ) • offset K) (N.input j) :=
  (N.packed_iff ..).mp (N.bound (N.inputRep j) (shifted K (P j) 1)
    (fun i => (N.fits i).input_box j))

def bounded : Subring N.R where
  carrier := {x | ∃ w, N.boxed w x}
  zero_mem' := ⟨0, Gauge.Cap.zero⟩
  one_mem' := ⟨0, Gauge.Cap.one⟩
  add_mem' := by
    rintro x y ⟨u, hx⟩ ⟨v, hy⟩
    exact ⟨u ⊔ v, (hx.mono le_sup_left).add (hy.mono le_sup_right)⟩
  neg_mem' := by rintro x ⟨u,hx⟩; exact ⟨u,hx.neg⟩
  mul_mem' := by rintro x y ⟨_,hx⟩ ⟨_,hy⟩; exact ⟨_,hx.mul hy⟩

theorem bounded_d : N.d ∈ N.bounded := ⟨_, N.d_spot.2⟩

theorem bounded_cut (b : ℝ) {x : N.R} (hx : x ∈ N.bounded) :
    N.cut b x ∈ N.bounded := by
  obtain ⟨u,h⟩ := hx
  exact ⟨u,N.cut_box h b⟩

theorem bounded_numer (p : Term T σ) : N.numer p ∈ N.bounded := by
  induction p with
  | atom t => exact ⟨_, (N.letter_spot t).2⟩
  | var j => exact ⟨_, (N.input_spot j).2.2⟩
  | int n => exact N.bounded.mul_mem N.bounded_d (intCast_mem N.bounded n)
  | add _ _ h h' =>
    exact N.bounded.add_mem
      (N.bounded.mul_mem (N.bounded.pow_mem N.bounded_d _) h)
      (N.bounded.mul_mem (N.bounded.pow_mem N.bounded_d _) h')
  | mul _ _ h h' => exact N.bounded.mul_mem h h'
  | cut _ _ h => exact N.bounded_cut _ h


/-! ## Gaps

Inside the bounded subring the additive group of elements with all guard
screens zero has disjoint low/high parts at every positive cut. This suffices
for all gap requirements.
-/

def Quiet (x : N.R) : Prop :=
  x ∈ N.bounded ∧ ∀ b > 0, ∀ w, N.project (edges b b w) x = 0

theorem quiet_numer (p : Term T σ) (k : ℕ) : N.Quiet (N.d^k * N.numer p) := by
  refine ⟨N.bounded.mul_mem (N.bounded.pow_mem N.bounded_d _) (N.bounded_numer p), ?_⟩
  intro b hb w
  let q : Rect ι := ⟨b,b,hb,le_rfl,w - (k+p.weight) • offset K⟩
  have h := N.paid q p (N.guard q rfl p) k
  simpa only [shifted, q, sub_add_cancel] using h

namespace Quiet

variable {N} {x y : N.R}

theorem cut (hx : N.Quiet x) (a : ℝ) : N.Quiet (N.cut a x) :=
  ⟨N.bounded_cut a hx.1, fun b hb w => by rw [N.project_cut, hx.2 b hb w, map_zero]⟩

theorem sub (hx : N.Quiet x) (hy : N.Quiet y) : N.Quiet (x-y) :=
  ⟨N.bounded.sub_mem hx.1 hy.1,
    fun b hb w => by rw [map_sub, hx.2 b hb w, hy.2 b hb w, sub_self]⟩

variable {b : ℝ}

theorem gap (hx : N.Quiet x) (hb : 0 < b)
    (lo : N.lo.Cap b x) (hi : N.hi.Cap (-b) x) : x = 0 := by
  obtain ⟨w,h⟩ := hx.1
  exact (N.fixes _ ((N.packed_iff ..).mpr ⟨hi,lo,h⟩)).symm.trans (hx.2 b hb w)

theorem on_lo (hx : N.Quiet x) (hb : 0 < b)
    (lo : N.lo.Cap b x) : N.cut b x = x :=
  (sub_eq_zero.mp ((hx.sub (hx.cut b)).gap hb (lo.sub (N.cut_low ..)) (N.cut_high ..))).symm

theorem on_hi (hx : N.Quiet x) (hb : 0 < b)
    (hi : N.hi.Cap (-b) x) : N.cut b x = 0 :=
  (hx.cut b).gap hb (N.cut_low ..) (N.cut_keeps hi b)

end Quiet

theorem clear_cut {b : ℝ} (hb : 0 < b) (p : Term T σ) (k : ℕ) :
    N.cut b (N.d ^ k * N.numer p) = N.d ^ k * N.cut b (N.numer p) := by
  let x := N.numer p
  have h := N.quiet_numer p k
  have h₁ : N.Quiet (N.d^k * N.cut b x) := N.quiet_numer (.cut b p) k
  have h₂ : N.Quiet (N.d^k * (x-N.cut b x)) := by
    rw [mul_sub]
    exact h.sub h₁
  have lo : N.lo.Cap b (N.d^k * N.cut b x) :=
    ((N.d_spot.1.pow k).mul (N.cut_low ..)).mono (by simp)
  have hi : N.hi.Cap (-b) (N.d^k * (x-N.cut b x)) :=
    ((N.high_zero _).mul (N.cut_high ..)).mono (by simp)
  have H := h₂.on_hi hb hi
  rw [mul_sub, map_sub, h₁.on_lo hb lo, sub_eq_zero] at H
  exact H

end Trials
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
