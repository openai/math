module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Basic

/-!
# Working given the cut calculus rules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

/-- A mixed module equipped with the rules. -/
structure Engine {T : Tower} {W : Coh} [W.Linear KB] (F : Pen T W.C)
    (m u : Finset ℕ) (t : HMat ℕ) : Prop extends Mixed F m u t where
  rule : MixedRule F m u
  interval : IntervalRule W

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

theorem Mixed.engine [RuleService] [T.Laws]
    [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
    (h : Mixed F m u t) : Engine F m u t :=
  ⟨h,RuleService.mixed h,RuleService.interval W⟩

def pairMeter (F : Pen T W.C) (L H : HMat ℕ → W.G.Cut) : Meter (HMat ℕ) where
  r b := len (H b) - len (L b)
  d b := F.cutDeg H b - F.cutDeg L b
  c := call F L H

namespace Engine
variable [W.Linear KB] (e : Engine F m u t)
include e

theorem bottom (h : Lex F X) : Pair F ⊥ X :=
  ⟨e.rule.bot.lex,h,fun _ => bot_le⟩

theorem top (h : Lex F X) : Pair F X F.gen.full :=
  ⟨h,e.rule.full.lex,h.le⟩

theorem sound (h : Pair F L H) (hb : b ∈ F.dom) : (pairMeter F L H).sound b :=
  e.interval.sound (h.lo.reg hb) (h.hi.reg hb) (h.le hb)



theorem cut_sound (h : Lex F X) (hb : b ∈ F.dom) : (cutMeter F X).sound b := by
  have s := e.sound (e.bottom h) hb
  simp only [Meter.sound, pairMeter, deg_bot e.bun hb, Pi.bot_apply,
    Cut.len_bot, sub_zero] at s
  exact s

theorem limit (h : Lex F X) (hb : b ∈ F.dom) :
    Tendsto (fun s => call F ⊥ X s b - s * len (X b)) atTop (nhds (F.cutDeg X b)) :=
  (e.cut_sound h hb).2

theorem le_call (h : Pair F L H) (hb : b ∈ F.dom) :
    F.cutDeg H b - F.cutDeg L b ≤ call F L H 0 b := by
  have p := (e.sound h hb).1 0
  rw [zero_mul,add_zero] at p
  exact p

theorem fibre_rank (h : Lex F X) :
    FibreConst F.dom (shifts m u) (fun b => len (X b)) :=
  fun _ _ hb hx => e.rule.rank h (e.stable hb hx) hb (by simp [hx.2])

theorem deg_convex_of_rank (h : Lex F X)
    (hb : b ∈ F.dom) (hx : Step (m ∪ u) x)
    (hr : d2 (fun b => len (X b)) b x x = 0) :
    0 ≤ d2 (F.cutDeg X) b x x := by
  have t0 := e.limit h hb
  have t1 := e.limit h (e.step hb hx)
  have t2 := e.limit h (e.step (e.step hb hx) hx)
  refine ge_of_tendsto ((t2.sub t1).sub (t1.sub t0)) (Eventually.of_forall fun s => ?_)

  have k := e.rule.convex h hb hx s
  simp only [d2,diff] at k hr
  linear_combination k + s * hr

theorem deg_convex (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x) :
    0 ≤ d2 (F.cutDeg X) b x x :=
  e.deg_convex_of_rank h.lex hb hx (e.rule.rank_affine h hb hx)

theorem deg_convex_free (h : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) :
    0 ≤ d2 (F.cutDeg X) b x x := by
  apply e.deg_convex_of_rank h hb hx.right
  have k := e.fibre_rank h
  simp only [FibreConst] at k
  simp only [d2,diff]
  rw [k (e.step hb hx.right) (e.shift hx.width), k hb (e.shift hx.width)]
  abel


theorem deg_convex_signed (h : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) (r : ℚ) :
    0 ≤ d2 (F.cutDeg X) b (r • x) (r • x) := by
  rcases le_total 0 r with hr|hr
  · exact e.deg_convex_free h hb (hx.smul hr)
  · have k := hx.smul (neg_nonneg.mpr hr)
    rw [show r • x = -(-r • x) by simp, d2_neg]
    exact e.deg_convex_free h (e.twist (e.twist hb k.width.neg) k.width.neg) k

theorem deg_opposite (h : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) (r : ℚ) :
    0 ≤ diff (F.cutDeg X) b (r • x) + diff (F.cutDeg X) b (-r • x) := by
  have i := e.deg_convex_signed h (e.twist hb ((hx.width.rat_smul r).neg)) hx r
  rw [d2,neg_add_cancel_right] at i
  rw [neg_smul,diff_neg]
  exact i

theorem deg_test (h : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) (r : ℚ) (g C : ℝ)
    (hC : ∀ t : ℚ, 0 ≤ t → F.cutDeg X (b + (t*r) • x) ≤ C + t * g) :
    diff (F.cutDeg X) b (r • x) ≤ g := by
  let f (n : ℕ) := F.cutDeg X (b + ((n:ℚ)*r) • x) - n * g
  suffices f 1 ≤ f 0 by

    simp [f] at this
    rw [diff]
    linear_combination this
  refine nat_slope_nonpos f (fun n => ?_) ⟨C,fun n => ?_⟩
  · simp only [f, show n+2 = n+1+1 from rfl, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_smul, ← add_assoc]
    have i := e.deg_convex_signed h (e.twist hb (hx.width.rat_smul ((n:ℚ)*r))) hx r
    simp only [d2,diff] at i
    linear_combination i
  · have i := hC n (by positivity)
    rw [Rat.cast_natCast] at i
    exact sub_le_iff_le_add.mpr i

theorem gain_mono (h : Pair F L H) (hb : b ∈ F.dom)
    (hx : x.Width u) (hn : 0 ≤ x) :
    diff (F.cutDeg L) b x ≤ diff (F.cutDeg H) b x :=
  sub_nonneg.mp <| (sub_nonneg.mpr (e.rule.mono h hb (e.twist hb hx)
    (le_add_of_nonneg_right hn) 0)).trans (e.rule.slow h hb hx hn 0)

theorem slow (h : Lex F X) (hb : b ∈ F.dom)
    (hx : x.Width u) (hn : 0 ≤ x) (s : ℝ) :
    diff (call F ⊥ X s) b x ≤ diff (F.cutDeg X) b x := by
  have k := e.rule.slow (e.bottom h) hb hx hn s
  simp only [diff] at *
  rwa [deg_bot e.bun (e.twist hb hx),deg_bot e.bun hb,
    sub_zero,sub_zero] at k

end Engine


namespace Mixed
variable [W.Linear KB] (h : Mixed F m u t)
include h

theorem upward (hx : Step (m ∪ u) x) : Upward F.dom x :=
  fun _ hb _ hs => h.step hb (hx.smul hs)

theorem down (hb : b ∈ F.dom) (hx : x.Width (m ∪ u)) :
    ∃ s : ℚ, s < 0 ∧ b + s • x ∈ F.dom := by
  obtain ⟨s,hs,k⟩ := mixedDom.lower_along (h.mixed hb) hx
  exact ⟨-s,neg_neg_of_pos hs,by simpa [sub_eq_add_neg] using h.mem k⟩

end Mixed
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
