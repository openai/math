module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Calculus of exponents

In the proof of the concentration estimate, we work with orders of growth in X.
Rather than tracking nested big-O constants and sufficiently-large thresholds
through many steps of the proof, pass to an ultrafilter and use power bounds.
For example, to show F has power bound p (`Up`) one allows every exponent > p.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open Real Filter

structure Scale (ι : Type) where
  ultra : Ultrafilter ι
  X : ι → ℝ
  tendsto : Tendsto X ultra atTop

namespace Scale
variable {ι : Type} (s : Scale ι)

abbrev l : Filter ι := s.ultra

def Up (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃b : ℝ⦄, a < b → ∀ᶠ i in s.l, f i ≤ s.X i ^ b

def Down (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃b : ℝ⦄, b < a → ∀ᶠ i in s.l, s.X i ^ b ≤ f i

structure Level (f : ι → ℝ) (a : ℝ) : Prop where
  up : s.Up f a
  down : s.Down f a

lemma one_lt : ∀ᶠ i in s.l, 1 < s.X i :=
  s.tendsto.eventually (eventually_gt_atTop _)

lemma xpos : ∀ᶠ i in s.l, 0 < s.X i :=
  s.one_lt.mono fun _ h => zero_lt_one.trans h

variable {s} {a b c : ℝ} {f g : ι → ℝ}

lemma Up.weaken (h : s.Up f a) (hle : a ≤ b) : s.Up f b :=
  fun {_} hb => h (hle.trans_lt hb)

lemma Down.weaken (h : s.Down f a) (hle : b ≤ a) : s.Down f b :=
  fun {_} hb => h (hb.trans_le hle)

lemma Up.mono (h : s.Up f a) (hle : ∀ᶠ i in s.l, g i ≤ f i) : s.Up g a :=
  fun {_} hb => (hle.and (h hb)).mono fun _ ⟨h₁,h₂⟩ => h₁.trans h₂

lemma Down.mono (h : s.Down f a) (hle : ∀ᶠ i in s.l, f i ≤ g i) : s.Down g a :=
  fun {_} hb => ((h hb).and hle).mono fun _ ⟨h₁,h₂⟩ => h₁.trans h₂

lemma Level.congr (h : s.Level f a) (he : f =ᶠ[s.l] g) : s.Level g a :=
  ⟨h.up.mono he.symm.le, h.down.mono he.le⟩

lemma Down.pos (h : s.Down f a) : ∀ᶠ i in s.l, 0 < f i := by
  obtain ⟨_,hc⟩ := exists_lt a
  filter_upwards [h hc, s.xpos] with i hi hx
  exact (rpow_pos_of_pos hx _).trans_le hi

lemma Down.nonneg (h : s.Down f a) : ∀ᶠ i in s.l, 0 ≤ f i :=
  h.pos.mono fun _ h' => h'.le

lemma Up.lt (h : s.Up f a) (hg : s.Down g b) (hab : a < b) :
    ∀ᶠ i in s.l, f i < g i := by
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  filter_upwards [h hac, hg hdb, s.one_lt] with i h1 h2 hx
  exact (h1.trans_lt (rpow_lt_rpow_of_exponent_lt hx hcd)).trans_le h2

lemma Up.le_eventually (h : s.Up f a) (hg : s.Down g b) (hab : a < b) :
    ∀ᶠ i in s.l, f i ≤ g i :=
  (h.lt hg hab).mono fun _ hx => hx.le

lemma Down.le (h : s.Down f a) (hg : s.Up f b) : a ≤ b := by
  by_contra! hn
  exact (hg.lt h hn).exists.elim fun _ => lt_irrefl _

lemma up_or_down (s : Scale ι) (f : ι → ℝ) (a : ℝ) :
    s.Up f a ∨ s.Down f a := by
  by_cases H : ∀ᶠ i in s.l, f i ≤ s.X i ^ a
  · left
    intro c hc
    filter_upwards [H, s.one_lt] with i hi hx
    exact hi.trans (rpow_le_rpow_of_exponent_le hx.le hc.le)
  · rw [not_eventually, Ultrafilter.frequently_iff_eventually] at H
    right
    intro c hc
    filter_upwards [H, s.one_lt] with i hi hx
    exact (rpow_le_rpow_of_exponent_le hx.le hc.le).trans (not_le.mp hi).le

lemma Down.exists_level (h : s.Down f a) (hg : s.Up f b) : ∃ c, s.Level f c := by
  let S := {u | s.Down f u}
  have ne : S.Nonempty := ⟨a,h⟩
  have bd : BddAbove S := ⟨b, fun _ hx => Down.le hx hg⟩
  refine ⟨sSup S, ?_, ?_⟩
  · intro d hd
    obtain ⟨e,he,h0⟩ := exists_between hd
    rcases s.up_or_down f e with h'|h'
    · exact h' h0
    · exact (he.not_ge (le_csSup bd h')).elim
  · intro d hd
    obtain ⟨e,he,h0⟩ := exists_lt_of_lt_csSup ne hd
    exact he h0

lemma level_pow (s : Scale ι) (a : ℝ) : s.Level (fun i => s.X i ^ a) a := by
  constructor <;> intro b hb <;>
    exact s.one_lt.mono fun _ hx => rpow_le_rpow_of_exponent_le hx.le hb.le

lemma up_zero (s : Scale ι) (a : ℝ) : s.Up (fun _ => 0) a :=
  fun {_} _ => s.xpos.mono fun _ h => rpow_nonneg h.le _

lemma up_const (s : Scale ι) (C : ℝ) : s.Up (fun _ => C) 0 :=
  fun {_} hb => ((tendsto_rpow_atTop hb).comp s.tendsto).eventually (eventually_ge_atTop C)

lemma level_const (s : Scale ι) {C : ℝ} (hC : 0 < C) : s.Level (fun _ => C) 0 := by
  refine ⟨s.up_const _, ?_⟩
  intro a ha
  exact ((tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp s.tendsto).eventually
    (ge_mem_nhds hC) |>.mono fun i hi => by simpa using hi

lemma Up.mul (h : s.Up f a) (hg : s.Up g b) (nn : ∀ᶠ i in s.l, 0 ≤ f i) :
    s.Up (fun i => f i * g i) (a+b) := by
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h hd, hg (show b < c-d by linarith), nn, s.xpos] with i hf hg hi hx
  calc
    _ ≤ s.X i ^ d * s.X i ^ (c-d) := mul_le_mul_of_nonneg hf hg hi (rpow_nonneg hx.le _)
    _ = _ := by rw [← rpow_add hx, add_sub_cancel]

lemma Down.mul (h : s.Down f a) (hg : s.Down g b) :
    s.Down (fun i => f i * g i) (a+b) := by
  intro c hc
  obtain ⟨d,hd',hd⟩ := exists_between (show c-b < a by linarith)
  filter_upwards [h hd, hg (show c-d < b by linarith), h.nonneg, s.xpos] with i hf hg hi hx
  calc
    _ = s.X i ^ d * s.X i ^ (c-d) := by rw [← rpow_add hx, add_sub_cancel]
    _ ≤ _ := mul_le_mul hf hg (rpow_nonneg hx.le _) hi

lemma Level.mul_up (h : s.Level f a) (hg : s.Up g b) :
    s.Up (fun i => f i * g i) (a+b) :=
  h.up.mul hg h.down.nonneg

lemma Level.mul (h : s.Level f a) (hg : s.Level g b) :
    s.Level (fun i => f i * g i) (a+b) :=
  ⟨h.mul_up hg.up, h.down.mul hg.down⟩

lemma Up.const_mul (h : s.Up f a) {C : ℝ} (hC : 0 ≤ C) :
    s.Up (fun i => C * f i) a := by
  simpa only [zero_add] using (s.up_const C).mul h (Eventually.of_forall fun _ => hC)

lemma Down.const_mul (h : s.Down f a) {C : ℝ} (hC : 0 < C) :
    s.Down (fun i => C * f i) a := by
  simpa only [zero_add] using (s.level_const hC).down.mul h

lemma Up.add (h : s.Up f a) (hg : s.Up g a) : s.Up (fun i => f i + g i) a := by
  intro b hb
  have h1 := h.const_mul (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := hg.const_mul (by norm_num : (0 : ℝ) ≤ 2)
  filter_upwards [h1 hb, h2 hb] with i hi hi'
  linarith

lemma up_sum {α : Type*} {v : Finset α} {f : α → ι → ℝ}
    (h : ∀ j ∈ v, s.Up (f j) a) :
    s.Up (fun i => ∑ j ∈ v, f j i) a := by
  classical
  induction v using Finset.induction_on with
  | empty => simpa using s.up_zero a
  | @insert j v hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Down.sub (h : s.Down f a) (hg : s.Up g b) (hb : b < a) :
    s.Down (fun i => f i - g i) a := by
  have h1 := h.const_mul (by norm_num : (0:ℝ) < 1/2)
  refine h1.mono ?_
  filter_upwards [hg.le_eventually h1 hb] with i hi
  linarith

lemma Level.inv (h : s.Level f a) : s.Level (fun i => (f i)⁻¹) (-a) := by
  constructor
  · intro b hb
    filter_upwards [h.down (neg_lt.mp hb), s.xpos, h.down.pos] with i hi hx hf
    rwa [inv_le_comm₀ hf (rpow_pos_of_pos hx _), ← rpow_neg hx.le]
  · intro b hb
    filter_upwards [h.up (lt_neg.mp hb), s.xpos, h.down.pos] with i hi hx hf
    rwa [le_inv_comm₀ (rpow_pos_of_pos hx _) hf, ← rpow_neg hx.le]

lemma Level.div (h : s.Level f a) (hg : s.Level g b) : s.Level (fun i => f i / g i) (a-b) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul hg.inv

lemma Up.rpow (h : s.Up f a) (nn : ∀ᶠ i in s.l, 0 ≤ f i) {b : ℝ} (hb : 0 < b) :
    s.Up (fun i => f i ^ b) (a*b) := by
  intro c hc
  filter_upwards [h ((lt_div_iff₀ hb).mpr hc), nn, s.xpos] with i hi hi0 hx
  simpa only [← rpow_mul hx.le, div_mul_cancel₀ _ hb.ne'] using rpow_le_rpow hi0 hi hb.le

lemma Level.rpow (h : s.Level f a) (b : ℝ) : s.Level (fun i => f i ^ b) (a*b) := by
  have pos {b} (hb : (0 : ℝ) < b) : s.Level (fun i => f i ^ b) (a*b) := by
    refine ⟨h.up.rpow h.down.nonneg hb, ?_⟩
    intro c hc
    filter_upwards [h.down ((div_lt_iff₀ hb).mpr hc), s.xpos] with i hi hx
    simpa only [← rpow_mul hx.le, div_mul_cancel₀ _ hb.ne'] using
      rpow_le_rpow (rpow_nonneg hx.le _) hi hb.le
  rcases lt_trichotomy 0 b with hb|rfl|hb
  · exact pos hb
  · simpa using s.level_const zero_lt_one
  · have hi := (pos (neg_pos.mpr hb)).inv
    rw [mul_neg, neg_neg] at hi
    refine hi.congr ?_
    filter_upwards [h.down.nonneg] with i hx
    rw [rpow_neg hx, inv_inv]

lemma Level.pow (h : s.Level f a) (n : ℕ) : s.Level (fun i => f i ^ n) (a*n) := by
  simpa using h.rpow n

/-- Pick a member whose exponent is within η of the supremum, still at
least as large as the lower bound we start with. -/
lemma exists_near {α : Type*} {F : α → ι → ℝ} (h : ∀ x, s.Up (F x) b)
    {x : α} (hx : s.Down (F x) a) {η : ℝ} (hη : 0 < η) :
    ∃ (y : α) (c : ℝ), a ≤ c ∧ s.Level (F y) c ∧ ∀ z, s.Up (F z) (c+η) := by
  let S := {u | a ≤ u ∧ ∃ y, s.Down (F y) u}
  have ne : S.Nonempty := ⟨a, le_rfl, x, hx⟩
  have bd : BddAbove S := ⟨b, by rintro u ⟨_,y,hy⟩; exact hy.le (h y)⟩
  obtain ⟨u,⟨ha,y,hy⟩,hu⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ hη)
  obtain ⟨c,hc⟩ := hy.exists_level (h y)
  have huc := hy.le hc.up
  refine ⟨y, c, ha.trans huc, hc, fun z => ?_⟩
  rcases s.up_or_down (F z) (c+η) with hz|hz
  · exact hz
  · have := le_csSup bd (show c+η ∈ S from ⟨by linarith, z, hz⟩)
    linarith

end Scale

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est
