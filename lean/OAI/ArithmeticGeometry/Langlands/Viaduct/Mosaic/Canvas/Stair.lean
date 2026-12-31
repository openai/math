module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Glyph
import Mathlib.MeasureTheory.Function.LpOrder

/-!
Approximation by increasing functions, clipped to the unit interval.
The approximants are real constants plus nonnegative combinations of
words avoiding a bit; they have off-bit threshold words. Thus bounds
on payments for words extend to clipped approximants and limits.

MS comparison: `bridge:paths`.
-/

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas

/-- A constant plus a finite sum of nonnegative multiples of off-bit words. -/
inductive Stair (c : Canvas) (e : Edge) : c.H → Prop
  | const (t : ℝ) : Stair c e (t • c.vec .top)
  | step {x w a} (prev : Stair c e x) (off : w ∈ free e) (nn : 0 ≤ (a : ℝ)) :
    Stair c e (x + a • c.vec w)

variable {c : Canvas} {e : Edge} {x y : c.H}

lemma Stair.zero : c.Stair e 0 := by simpa using Stair.const (c := c) (e := e) 0

lemma Stair.word {w : Word} (off : w ∈ free e) : c.Stair e (c.vec w) := by
  have h : c.Stair e 0 := .zero
  simpa using h.step off zero_le_one

lemma Stair.smul {t : ℝ} (hx : c.Stair e x) (ht : 0 ≤ t) : c.Stair e (t • x) := by
  induction hx with
  | const a => rw [smul_smul]; exact .const _
  | step _ off nn ih =>
    rw [smul_add, smul_smul]
    exact ih.step off (mul_nonneg ht nn)

lemma Stair.add (hx : c.Stair e x) (hy : c.Stair e y) : c.Stair e (x + y) := by
  induction hy with
  | step _ off nn ih => rw [← add_assoc]; exact ih.step off nn
  | const b =>
    rw [add_comm]
    induction hx with
    | step _ off nn ih => rw [← add_assoc]; exact ih.step off nn
    | const a => rw [← add_smul]; exact .const _

private lemma scale_ae (c : Canvas) (a : ℝ) (w : Word) :
    (a • c.vec w : c.H) =ᵐ[c.μ] (w.eval light).indicator (fun _ => a) := by
  refine (Lp.coeFn_smul _ _).trans ?_
  unfold vec
  filter_upwards [c.atom_ae (word_meas w)] with z hz
  rw [Pi.smul_apply, hz]
  by_cases h : z ∈ w.eval light <;> simp [h]

private lemma const_ae (c : Canvas) (a : ℝ) :
    (a • c.vec .top : c.H) =ᵐ[c.μ] fun _ => a := by
  simpa using scale_ae c a .top

private lemma Stair.values (hx : c.Stair e x) :
    ∃ s : Finset ℝ, ∀ᵐ z ∂c.μ, x z ∈ s := by
  induction hx with
  | const t =>
    refine ⟨{t}, ?_⟩
    filter_upwards [c.const_ae t] with z hz using Finset.mem_singleton.mpr hz
  | @step x w a _ _ _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ∪ s.image (· + a), ?_⟩
    filter_upwards [hs, Lp.coeFn_add x (a • c.vec w), c.scale_ae a w] with z hz h h'
    rw [h, Pi.add_apply, h', Finset.mem_union]
    by_cases g : z ∈ w.eval light
    · rw [Set.indicator_of_mem g]
      exact .inr (Finset.mem_image_of_mem _ hz)
    · simpa [g] using Or.inl hz

private lemma Stair.threshold (hx : c.Stair e x) (t : ℝ) :
    ∃ u ∈ free e, ∀ᵐ z ∂c.μ, z ∈ u.eval light ↔ t < x z := by
  induction hx generalizing t with
  | const a =>
    by_cases h : t < a
    · refine ⟨.top, by simp [free], ?_⟩
      filter_upwards [c.const_ae a] with z hz using by simp [hz, h]
    · refine ⟨.bot, by simp [free], ?_⟩
      filter_upwards [c.const_ae a] with z hz using by simp [hz, h]
  | @step x w a _ off nn ih =>
    obtain ⟨u, hu, hu'⟩ := ih t
    obtain ⟨v, hv, hv'⟩ := ih (t - a)
    refine ⟨.sup u (.inf w v), (by simpa [free] using And.intro hu ⟨off, hv⟩), ?_⟩
    filter_upwards [hu', hv', Lp.coeFn_add x (a • c.vec w), c.scale_ae a w]
      with z eu ev h h'
    change (_ ∨ _ ∧ _) ↔ _
    rw [h, Pi.add_apply, h', eu, ev, sub_lt_iff_lt_add]
    by_cases g : z ∈ w.eval light
    · simpa [g] using or_iff_right_of_imp (show t < x z → t < x z + a from
        fun h => h.trans_le (le_add_of_nonneg_right nn))
    · simp [g]

private def cap (x : c.H) (a : ℝ) : c.H := x ⊓ (a • c.vec .top)
private def clip (x : c.H) : c.H := cap x 1 - cap x 0

private lemma clip_continuous : Continuous (clip : c.H → c.H) :=
  (continuous_id.inf continuous_const).sub (continuous_id.inf continuous_const)

private lemma gap_ae (x : c.H) (a b : ℝ) :
    (cap x b - cap x a : c.H) =ᵐ[c.μ] fun z => min (x z) b - min (x z) a := by
  have aux t : cap x t =ᵐ[c.μ] fun z => min (x z) t := by
    refine (Lp.coeFn_inf _ _).trans ?_
    filter_upwards [c.const_ae t] with z hz using congrArg (min (x z)) hz
  exact (Lp.coeFn_sub _ _).trans ((aux b).sub (aux a))

/-- Transitive property of intervals tested between successive values of a finite set. -/
private lemma across (P : ℝ → ℝ → Prop) (s : Finset ℝ)
    (trans : ∀ a b c, P a b → P b c → P a c)
    (small : ∀ a b, a < b → (∀ c ∈ s, ¬(a < c ∧ c < b)) → P a b) :
    ∀ a b, a < b → P a b := by
  induction s using Finset.induction with
  | empty => exact fun a b h => small a b h (by simp)
  | @insert c s _ ih =>
    apply ih
    intro a b h adj
    have local_small (x y : ℝ) (ha : a ≤ x) (hb : y ≤ b)
        (hc : ¬(x < c ∧ c < y)) (h : x < y) : P x y := by
      apply small _ _ h
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hc
      · exact fun t => adj d hd ⟨ha.trans_lt t.1, t.2.trans_le hb⟩
    by_cases hc : a < c ∧ c < b
    · exact trans a c b (local_small _ _ le_rfl hc.2.le (by simp) hc.1)
        (local_small _ _ hc.1.le le_rfl (by simp) hc.2)
    · exact local_small _ _ le_rfl le_rfl hc h

/-- The clipped approximant pays at most `t`: divide the clipping interval
at all possible values and sum scaled threshold payments. -/
private lemma Stair.pay (hx : c.Stair e x) (y : c.H) (t : ℝ)
    (h : ∀ u ∈ free e, ⟪y, c.vec u⟫ ≤ t) :
    ⟪y, clip x⟫ ≤ t := by
  obtain ⟨s, hs⟩ := hx.values
  let P (a b : ℝ) := ⟪y, cap x b - cap x a⟫ ≤ (b - a) * t
  suffices H : P 0 1 by simpa [P, clip] using H
  refine across P s ?_ ?_ 0 1 zero_lt_one
  · simp only [P, inner_sub_right]
    intro a b c h₁ h₂
    linarith only [h₁, h₂]
  · intro a b lt adj
    obtain ⟨u, hu, hu'⟩ := hx.threshold a
    have gap : cap x b - cap x a = (b - a) • c.vec u := by
      apply Lp.ext
      filter_upwards [hs, hu', gap_ae x a b, c.scale_ae (b - a) u] with z hz eu hg hu
      rw [hg, hu]
      by_cases g : z ∈ u.eval light
      · have hi := eu.mp g
        have hi' : b ≤ x z := le_of_not_gt fun low => adj _ hz ⟨hi, low⟩
        rw [min_eq_right hi', min_eq_right hi.le, Set.indicator_of_mem g]
      · have lo : x z ≤ a := le_of_not_gt fun hi => g (eu.mpr hi)
        rw [min_eq_left (lo.trans lt.le), min_eq_left lo, sub_self,
          Set.indicator_of_notMem g]
    unfold P
    rw [gap, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h u hu) (sub_nonneg.mpr lt.le)

private lemma scalar (t a : ℝ) (lt : 0 ≤ t) (gt : t ≤ 1) :
    let q := min a 1 - min a 0
    (t - q) * (a - q) ≤ 0 := by
  dsimp
  rcases le_total a 0 with h | h
  · simpa [min_eq_left h, min_eq_left (h.trans zero_le_one)]
      using mul_nonpos_of_nonneg_of_nonpos lt h
  rw [min_eq_right h, sub_zero]
  rcases le_total a 1 with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gt) (sub_nonneg.mpr h)

/-- Variational inequality for clipping. -/
private lemma clip_opt (x : c.H) (e : Edge) (b : Bool) :
    ⟪c.target e b - clip x, x - clip x⟫ ≤ 0 := by
  let B := blink e b
  have m : MeasurableSet B := (blink_clopen e b).1.measurableSet
  have cl : clip x =ᵐ[c.μ] _ := gap_ae x 0 1
  unfold target
  rw [L2.inner_def]
  apply integral_nonpos_of_ae
  filter_upwards [cl, c.atom_ae m, Lp.coeFn_sub (c.atom B) (clip x), Lp.coeFn_sub x (clip x)]
    with z hc ha hz hz'
  rw [hz, hz', Pi.sub_apply, Pi.sub_apply, ha, hc, Real.inner_apply]
  exact scalar _ _ (by by_cases h : z ∈ B <;> simp [h]) (by by_cases h : z ∈ B <;> simp [h])

/-- For an orthogonal predictor approximated by `Stair`,
payment bounds pass to the predictor itself. (Clip; then orthogonality
shows that clipping doesn't change the predictor.) -/
lemma stair_bary {b : Bool} (hx : x ∈ closure {v | c.Stair e v}) (mem : x ∈ c.avoid e)
    (orth : ∀ v ∈ c.avoid e, ⟪c.target e b - x, v⟫ = 0)
    (y : c.H) (t : ℝ) (h : ∀ u ∈ free e, ⟪y, c.vec u⟫ ≤ t) :
    ⟪y, x⟫ ≤ t := by
  have pay (v : c.H) (a : ℝ) (hv : ∀ u ∈ free e, ⟪v, c.vec u⟫ ≤ a) :
      ⟪v, clip x⟫ ≤ a :=
    have cl : IsClosed {z | ⟪v, clip z⟫ ≤ a} :=
      isClosed_le (continuous_const.inner clip_continuous) continuous_const
    cl.closure_subset_iff.mpr (fun z (hp : c.Stair e z) => hp.pay v a hv) hx
  have nn : 0 ≤ ⟪c.target e b - x, x - clip x⟫ := by
    rw [inner_sub_right, orth x mem, sub_nonneg]
    exact pay _ _ (fun _ hu => (orth _ (c.vec_mem hu)).le)
  have np := clip_opt x e b
  rw [← sub_add_sub_cancel (c.target e b) x, inner_add_left] at np
  have fix : x = clip x :=
    sub_eq_zero.mp (inner_self_eq_zero.mp
      (le_antisymm ((le_add_of_nonneg_left nn).trans np) real_inner_self_nonneg))
  rw [fix]
  exact pay y t h

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas
