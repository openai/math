module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Raw
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Basic

/-!
# Mixed differences along steps

Width witnesses and basic calculus for the seed gap conditions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open scoped Quaternion Topology
open Filter

section Step

open QMat

/-- Row giving the step. -/
def stepRow (i j : ℕ) (q : ℍ) : QRow ℕ :=
  unitRow j + scalar q * unitRow i

lemma sq_stepRow (i j q) : (stepRow i j q).sq = step i j q := rfl

variable {i j : ℕ} {s : Finset ℕ} {q : ℍ}

lemma ray_stepRow (hc : color i = color j) (hq : q ∈ (color i).coeff) :
    (stepRow i j q).Ray (color i) :=
  QMat.Graded.add (by rw [hc]; exact .unitRow j)
    ((QMat.Graded.scalar hq).mul (.unitRow i))

lemma step_step (hc : color i = color j) (hq : q ∈ (color i).coeff) :
    (step i j q).Step :=
  (ray_stepRow hc hq).step

lemma cols_stepRow (hi : i ∈ s) (hj : j ∈ s) (q) :
    (stepRow i j q).Cols s :=
  (cols_unitRow hj).add ((cols_unitRow hi).mul _)

lemma ren_step (f : ℕ → ℕ) (i j q) :
    (step i j q).ren f = step (f i) (f j) q := by
  rw [step, ← sq_renR, renR_add, renR_mul, renR_unitRow, renR_unitRow, step]

lemma step_nonneg (i j q) : 0 ≤ step i j q := (stepRow i j q).sq_nonneg

lemma on_step (hi : i ∈ s) (hj : j ∈ s) (q) : (step i j q).On s :=
  (cols_stepRow hi hj q).sq

lemma width_step (hc : color i = color j) (hi : i ∈ s) (hj : j ∈ s)
    (hq : q ∈ (color i).coeff) :
    (step i j q).Width s :=
  (step_step hc hq).width (on_step hi hj q)

end Step

variable {p : Finset Pos} {x y : Pos} {q : ℍ}

lemma step_step_a (he : x.kind = y.kind) (hq : q ∈ x.src.coeff) :
    (step x.a y.a q).Step :=
  step_step (by simp [Pos.src_eq he]) (by simpa)

lemma step_step_b (y : Pos) (hq : q ∈ x.src.coeff) :
    (step x.b y.b q).Step :=
  step_step (by simp) (by simpa using x.src.coeff_le_qRatI hq)

namespace Sw

variable (h : Sw p x y)
include h

lemma on_step_a (q) : (step x.a y.a q).On (marks p) :=
  on_step (a_mem_marks.mpr h.left) (a_mem_marks.mpr h.right) q

lemma on_step_b (q) : (step x.b y.b q).On (marks p) :=
  on_step (b_mem_marks.mpr h.left) (b_mem_marks.mpr h.right) q

lemma width_step_a (hq : q ∈ x.src.coeff) :
    (step x.a y.a q).Width (marks p) :=
  (step_step_a h.kind hq).width (h.on_step_a q)

lemma width_step_b (hq : q ∈ x.src.coeff) :
    (step x.b y.b q).Width (marks p) :=
  (step_step_b y hq).width (h.on_step_b q)

lemma ok_step_a (hq : q ∈ x.src.coeff) : Ok p (step x.a y.a q) :=
  Ok.zero.of_le (h.width_step_a hq) (step_nonneg _ _ _)

lemma ok_step_b (hq : q ∈ x.src.coeff) : Ok p (step x.b y.b q) :=
  Ok.zero.of_le (h.width_step_b hq) (step_nonneg _ _ _)

lemma ok_steps (hq : q ∈ x.src.coeff) : Ok p (step x.b y.b q + step x.a y.a q) :=
  Ok.zero.of_le ((h.width_step_b hq).add (h.width_step_a hq))
    (add_nonneg (step_nonneg _ _ _) (step_nonneg _ _ _))

end Sw

section Algebra
variable (f g : HMat ℕ → ℝ)

lemma diff_add (A B) :
    diff (fun u => f u + g u) A B = diff f A B + diff g A B := by
  unfold diff; ring

lemma diff_sub (A B) :
    diff (fun u => f u - g u) A B = diff f A B - diff g A B := by
  unfold diff; ring

lemma diff_mul (c : ℝ) (A B) :
    diff (fun u => c * f u) A B = c * diff f A B := by
  unfold diff; ring

lemma gap_add (i j m n q) :
    gap (fun u => f u + g u) i j m n q = gap f i j m n q + gap g i j m n q := by
  unfold gap
  rw [diff_add, diff_add, add_add_add_comm]

lemma gap_sub (i j m n q) :
    gap (fun u => f u - g u) i j m n q = gap f i j m n q - gap g i j m n q := by
  unfold gap
  rw [diff_sub, diff_sub]
  ring

lemma gap_mul (c : ℝ) (i j m n q) :
    gap (fun u => c * f u) i j m n q = c * gap f i j m n q := by
  unfold gap
  rw [diff_mul, diff_mul, mul_add]

lemma gap_mul_right (c : ℝ) (i j m n q) :
    gap (fun u => f u * c) i j m n q = gap f i j m n q * c := by
  simpa only [mul_comm c] using gap_mul f c i j m n q

lemma gap_ren (r : ℕ → ℕ) (i j m n q) :
    gap (fun u => f (u.ren r)) i j m n q =
      gap f (r i) (r j) (r m) (r n) q := by
  simp only [gap, diff, HMat.ren_add, HMat.ren_zero, ren_step]

lemma gap_sum {ι : Type*} (s : Finset ι) (a : ι → HMat ℕ → ℝ) (i j m n q) :
    gap (fun u => ∑ t ∈ s, a t u) i j m n q = ∑ t ∈ s, gap (a t) i j m n q := by
  simp only [gap, diff, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Algebra

/-! Pass gap conditions through pointwise statements on the cone
of nonnegative widths. -/

variable {f g : HMat ℕ → ℝ}

lemma gap_congr_nonneg (hs : Sw p x y) (hq : q ∈ x.src.coeff)
    (e : ∀ u, u.Width (marks p) → 0 ≤ u → f u = g u) :
    gap f x.b y.b x.a y.a q = gap g x.b y.b x.a y.a q := by
  have h (v) (hv : v ∈ x.src.coeff) :
      diff f (step x.b y.b v) (step x.a y.a v) =
        diff g (step x.b y.b v) (step x.a y.a v) := by
    have ha := hs.width_step_a hv
    have hb := hs.width_step_b hv
    rw [diff, e _ (hb.add ha) (add_nonneg (step_nonneg _ _ _) (step_nonneg _ _ _)),
      e 0 .zero le_rfl, e _ hb (step_nonneg _ _ _), e _ ha (step_nonneg _ _ _), diff]
  rw [gap, gap, h q hq, h _ (neg_mem hq)]

lemma gap_congr (hs : Sw p x y) (hq : q ∈ x.src.coeff)
    (e : ∀ u, Ok p u → f u = g u) :
    gap f x.b y.b x.a y.a q = gap g x.b y.b x.a y.a q :=
  gap_congr_nonneg hs hq fun u hu hn => e u (Ok.zero.of_le hu hn)

section Limits

variable {ι : Type*} {l : Filter ι} {F : ι → HMat ℕ → ℝ}

lemma tendsto_gap_nonneg (hs : Sw p x y) (hq : q ∈ x.src.coeff)
    (h : ∀ u, u.Width (marks p) → 0 ≤ u → Tendsto (fun i => F i u) l (𝓝 (f u))) :
    Tendsto (fun i => gap (F i) x.b y.b x.a y.a q) l
      (𝓝 (gap f x.b y.b x.a y.a q)) := by
  have hd {v} (hv : v ∈ x.src.coeff) :
      Tendsto (fun i => diff (F i) (step x.b y.b v) (step x.a y.a v)) l
        (𝓝 (diff f (step x.b y.b v) (step x.a y.a v))) := by
    have ha := hs.width_step_a hv
    have hb := hs.width_step_b hv
    have hsum := h _ (hb.add ha) (add_nonneg (step_nonneg _ _ _) (step_nonneg _ _ _))
    exact (((hsum.add (h _ .zero le_rfl)).sub (h _ hb (step_nonneg _ _ _))).sub
      (h _ ha (step_nonneg _ _ _)))
  exact (hd hq).add (hd (neg_mem hq))

lemma tendsto_gap (hs : Sw p x y) (hq : q ∈ x.src.coeff)
    (h : ∀ u, Ok p u → Tendsto (fun i => F i u) l (𝓝 (f u))) :
    Tendsto (fun i => gap (F i) x.b y.b x.a y.a q) l
      (𝓝 (gap f x.b y.b x.a y.a q)) :=
  tendsto_gap_nonneg hs hq fun u hu hn => h u (Ok.zero.of_le hu hn)

lemma Gaps.of_tendsto_nonneg {δ : ℝ} [l.NeBot]
    (h : ∀ u, u.Width (marks p) → 0 ≤ u → Tendsto (fun i => F i u) l (𝓝 (f u)))
    (he : ∀ᶠ i in l, Gaps (F i) p δ) : Gaps f p δ where
  gap_one hs hn :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_gap_nonneg hs (one_mem _) h)
      tendsto_const_nhds (he.mono fun _ hi => hi.gap_one hs hn)
  gap_i hs hn hm :=
    ge_of_tendsto (tendsto_gap_nonneg hs (by simp [hm]) h)
      (he.mono fun _ hi => hi.gap_i hs hn hm)

lemma Gaps.of_tendsto {δ : ℝ} [l.NeBot]
    (h : ∀ u, Ok p u → Tendsto (fun i => F i u) l (𝓝 (f u)))
    (he : ∀ᶠ i in l, Gaps (F i) p δ) : Gaps f p δ :=
  .of_tendsto_nonneg (fun u hu hn => h u (Ok.zero.of_le hu hn)) he

end Limits

variable {δ : ℝ}

lemma Gaps.congr_nonneg (h : Gaps f p δ)
    (e : ∀ u, u.Width (marks p) → 0 ≤ u → f u = g u) : Gaps g p δ where
  gap_one hs hn := by rw [← gap_congr_nonneg hs (one_mem _) e]; exact h.gap_one hs hn
  gap_i hs hn hm := by rw [← gap_congr_nonneg hs (by simp [hm]) e]; exact h.gap_i hs hn hm

lemma Gaps.congr_ok (h : Gaps f p δ)
    (e : ∀ u, Ok p u → f u = g u) : Gaps g p δ :=
  h.congr_nonneg fun u hu hn => e u (Ok.zero.of_le hu hn)

lemma Gaps.left_mul {Ω : Set Pos} (h : Gaps f Ω δ) {c : ℝ} (hc : 0 ≤ c) :
    Gaps (fun u => c * f u) Ω (c * δ) where
  gap_one hs hn := by rw [gap_mul, h.gap_one hs hn, mul_zero]
  gap_i hs hn hm := by rw [gap_mul]; exact mul_le_mul_of_nonneg_left (h.gap_i hs hn hm) hc

end OAI.NumberTheory.BSD.RADCOM.SF
