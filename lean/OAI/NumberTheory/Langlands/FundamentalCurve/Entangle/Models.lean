module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.CutTilt

/-! Scalar models of chart degrees. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open scoped NNReal
open Ledger

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

namespace Models

open Combinatorics.Langlands

variable {p : L → Prop} {d : L → ℝ} {D : Degree L}

lemma goodRaw (h : Models p d D) : GoodRaw p d := by
  have hb : p ⊥ := h.ne_bot.mp D.bot_ne_bot
  have hs {x y} (hx : p x) (hy : p y) : p (x ⊔ y) ∧ p (x ⊓ y) := by
    rw [←h.ne_bot, ←h.ne_bot]
    exact D.finite_sup_inf (h.ne_bot.mpr hx) (h.ne_bot.mpr hy)
  exact {
    bot := hb
    top := h.ne_bot.mp D.top_ne_bot
    zero := by simpa using (h.on hb).symm
    bounded := by
      obtain ⟨C,hC⟩ := D.bounded
      refine ⟨C,fun x hx => ?_⟩
      simpa [h.on hx] using hC x
    sup := fun hx hy => (hs hx hy).1
    inf := fun hx hy => (hs hx hy).2
    supermod := by
      intro x y hx hy
      have z := D.supermod x y
      rw [h.on hx,h.on hy,h.on (hs hx hy).1, h.on (hs hx hy).2] at z
      exact_mod_cast z
  }

lemma congr (h : Models p d D) {f : L → ℝ}
    (he : ∀ x, p x → d x = f x) : Models p f D where
  on hx := by rw [h.on hx, he _ hx]
  off := h.off

lemma add (h : Models p d D) {f : L → ℝ} {E : Degree L} (hf : ∀ x, p x → E x = (f x : ℝ)) :
    Models p (d + f) (D + (E : Degree L)) where
  on hx := by simp [h.on hx, hf _ hx]
  off hx := by simp [h.off hx]

variable [CutOK L]

lemma flat (h : Models p d D) (a : ℝ) :
    Models p (d + a • rk) (D + Degree.flat a) :=
  h.add fun _ _ => rfl

lemma add_ticket (h : Models p d D) (a : ℝ≥0) (x) :
    Models p (d + (a : ℝ) • ticket x) (D + a • Degree.cut x) :=
  h.add fun _ _ => by simp [ticket]

lemma slice (h : Models p d D) {a b} (hab : a ≤ b) (ha : p a) (hb : p b) :
    Models (fun x : RankIcc hab => p x.val) (fun x => d x.val - d a)
      (D.slice hab (h.ne_bot.mpr ha) (h.ne_bot.mpr hb)) where
  on hx := by rw [Degree.slice_apply,h.on hx,h.on ha,EReal.coe_sub]
  off hx := by rw [Degree.slice_apply,h.off hx]; simp

lemma cell (h : Models p d D) {n} (G : FlagChain L n) (hg : All G p) (i) :
    ∃ E, Models (dom G p i) (part G d i) E :=
  ⟨_,h.slice (G.le i) (hg _) (hg _)⟩

section Pi

variable {I : Type*} [Fintype I] {M : I → Type*}
  [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)]

private def pull (i : I) (E : Degree (M i)) : Degree (∀ j, M j) where
  toFun x := E (x i)
  bot := E.bot
  top_ne_bot := E.top_ne_bot
  bounded := E.bounded.imp fun _ h x => h (x i)
  supermod x y := E.supermod (x i) (y i)
  usc := by
    let := Ranked.metricSpace (M i)
    let := Ranked.metricSpace (∀ j, M j)
    have : LipschitzWith 1 (fun x : ∀ j, M j => x i) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one,one_mul]
        exact rdist_apply_le x y i
    exact E.upperSemicontinuous.comp this.continuous
lemma coe_sum (f : I → ℝ) : (↑(∑ i, f i) : EReal) = ∑ i, ↑(f i) :=
  map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _

lemma pi {p : ∀ i, M i → Prop} {d : ∀ i, M i → ℝ}
    (h : ∀ i, ∃ E, Models (p i) (d i) E) :
    ∃ D, Models (fun x : ∀ i, M i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) D := by
  classical
  choose E he using h
  refine ⟨∑ i, pull i (E i), ?_, ?_⟩
  · intro x hx
    rw [Degree.sum_apply,coe_sum]
    exact Finset.sum_congr rfl fun i _ => (he i).on (hx i)
  · intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i), Degree.add_apply]
    rw [show pull i (E i) x = ⊥ from (he i).off hi]
    simp

end Pi
end Models

namespace Chart.Closed

lemma pi {I : Type*} [Fintype I] {M : I → Type*}
    [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)]
    (c : ∀ i, Chart (M i) ι) (hc : ∀ i, (c i).Closed) :
    (Chart.pi c).Closed := by
  intro X hx
  obtain ⟨D,hD⟩ := Models.pi fun i => hc i X hx
  exact ⟨D,hD.congr fun x _ => (LinearMap.sum_apply ..).symm⟩

variable [CutOK L] {c : Chart L ι}

lemma slice (hc : c.Closed) {x y : L} (h : x ≤ y) (hx hy) :
    (c.slice h hx hy).Closed := by
  intro X hX
  obtain ⟨D,hD⟩ := hc X hX
  exact ⟨_,hD.slice h hx hy⟩

lemma shift (hc : c.Closed) (g hs) :
    (c.shift g hs).Closed := by
  intro X hX
  obtain ⟨D,hD⟩ := hc X hX
  refine ⟨_,(hD.flat (g X)).congr fun x _ => ?_⟩
  simp [d,Chart.shift,mul_comm]

lemma center (hc : c.Closed) : c.center.Closed := hc.shift _ _

variable {n} (G : FlagChain L n)

lemma cell (hc : c.Closed) (h i) : (c.cell G h i).Closed := hc.slice _ _ _

lemma grade (hc : c.Closed) (h) : (c.grade G h).Closed :=
  pi _ (hc.cell G h)

lemma centerGrade (hc : c.Closed) (h) : (c.centerGrade G h).Closed :=
  pi _ (fun i => (hc.cell G h i).center)
