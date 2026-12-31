module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Two-sided slope tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter

section

variable {R : Arith}

namespace Bundle

variable (A B C : R.Bundle)

/-- Two-sided tail: positive part above t plus negative part below -t. -/
def escape (t : ℝ) : ℝ := A.dPlus t + A.dNeg (-t)

theorem rank_le_of_monic {f : Mor A.obj B.obj} (hf : f.Monic) : A.rank ≤ B.rank := by
  have h := R.rk_exact (f := f) ⟨hf, f.exact_range, f.range.proj_epic⟩
  rw [A.rank_eq_rk, B.rank_eq_rk, h]
  exact le_add_of_nonneg_right (R.rk_nonneg _)

variable [Coherent R]

theorem dNeg_le_of_image {X : R.C} {f : Mor A.obj X}
    (hf : (R.η.map f).Epic) (t : ℝ) :
    t * R.rk X - R.deg X ≤ A.dNeg t := by
  have he : (R.η.map f.range.incl).Epic := Mor.Epic.of_seq (f := R.η.map f.factor) (by
    rwa [← AF.map_seq, f.factor_incl])
  have hr : R.rk f.range.obj = R.rk X :=
    R.rank_iso ((R.exact.map_monic f.range.incl_monic).isIso he).iso
  rw [← hr]
  exact (sub_le_sub_left (R.deg_le_of_monic f.range.incl_monic hr) _).trans
    (A.epic_le_dNeg f.factor_epic t)

theorem dNeg_le_of_gen_epic {f : Mor A.obj B.obj} (hf : (R.η.map f).Epic) (t : ℝ) :
    B.dNeg t ≤ A.dNeg t :=

  B.dNeg_le_of_epic fun _ g hg => A.dNeg_le_of_image (f := f ≫ₐ g)
    (by rw [AF.map_seq]; exact hf.seq (R.exact.map_epic hg)) t

theorem escape_nonneg (t : ℝ) : 0 ≤ A.escape t :=
  add_nonneg (A.dPlus_nonneg _) (A.dNeg_nonneg _)

theorem escape_anti : Antitone A.escape :=
  fun _ _ h => add_le_add (A.dPlus_antitone h) (A.dNeg_monotone (neg_le_neg h))

theorem escape_short {f : Mor A.obj B.obj} {g : Mor B.obj C.obj} (he : ShortExactA f g)
    (t : ℝ) : B.escape t ≤ A.escape t + C.escape t := by
  rw [escape, escape, escape, add_add_add_comm (A.dPlus t)]
  exact add_le_add (A.dPlus_exact B C he.monic he.exact t) (A.dNeg_short B C he (-t))

theorem escape_sandwich {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
    (hf : (R.η.map f).Epic) (hg : g.Monic) (t : ℝ) :
    B.escape t ≤ A.escape t + C.escape t := by
  have hn := A.dNeg_le_of_gen_epic B hf (-t)
  have hp := B.dPlus_monic C hg t
  unfold escape
  linarith [A.dPlus_nonneg t, C.dNeg_nonneg (-t)]

end Bundle
end


variable {I : Type} {U : UFrame I} {R : I → Arith} [∀ i, Coherent (R i)]
  {A B C : ∀ i, (R i).Bundle}

theorem ui_iff_deviation :
    UI U A ↔
      (∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).dPlus t ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).dNeg t ≤ ε) := by
  constructor
  · intro h
    refine ⟨h.rank, fun ε hε => ?_, fun ε hε => ?_⟩
    · simpa only [Bundle.tiltSup_nil, EReal.coe_le_coe_iff] using h.upper ε hε
    obtain ⟨t, ht⟩ := h.lower ε hε
    refine ⟨-t, ht.mono fun i hi => ?_⟩
    rw [Bundle.tiltSup_nil, EReal.coe_le_coe_iff] at hi
    rw [Bundle.dNeg]
    linarith
  · rintro ⟨hr, up, lo⟩
    refine ⟨hr, fun ε hε => ?_, fun ε hε => ?_⟩
    · simpa only [Bundle.tiltSup_nil, EReal.coe_le_coe_iff] using up ε hε
    obtain ⟨t, ht⟩ := lo ε hε
    refine ⟨-t, ht.mono fun i hi => ?_⟩
    rw [neg_neg, Bundle.tiltSup_nil, EReal.coe_le_coe_iff]
    rw [Bundle.dNeg] at hi
    linarith


namespace UI

theorem upper' (h : UI U A) (ε : ℝ) (hε : 0 < ε) : ∃ t, ∀ᶠ i in U.f, (A i).dPlus t ≤ ε :=
  (ui_iff_deviation.mp h).2.1 ε hε

theorem lower' (h : UI U A) (ε : ℝ) (hε : 0 < ε) : ∃ t, ∀ᶠ i in U.f, (A i).dNeg t ≤ ε :=
  (ui_iff_deviation.mp h).2.2 ε hε

theorem eventually_escape (h : UI U A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in U.f, (A i).escape t ≤ ε := by
  obtain ⟨x, hx⟩ := h.upper' _ (half_pos hε)
  obtain ⟨y, hy⟩ := h.lower' _ (half_pos hε)
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop (-y)] with t ht ht'
  filter_upwards [hx, hy] with i h₁ h₂
  exact (add_le_add (((A i).dPlus_antitone ht).trans h₁)
    (((A i).dNeg_monotone (show -t ≤ y by linarith)).trans h₂)).trans (add_halves ε).le

theorem of_escape (hr : ∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).escape t ≤ ε) :
    UI U A := by
  refine ui_iff_deviation.mpr ⟨hr, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨t, ht⟩ := h ε hε
    exact ⟨t, ht.mono fun i hi => le_trans (le_add_of_nonneg_right ((A i).dNeg_nonneg _)) hi⟩
  · obtain ⟨t, ht⟩ := h ε hε
    exact ⟨-t, ht.mono fun i hi => le_trans (le_add_of_nonneg_left ((A i).dPlus_nonneg _)) hi⟩

private theorem of_le_add (ha : UI U A) (hc : UI U C)
    (h : ∀ᶠ i in U.f, (B i).rank ≤ (A i).rank + (C i).rank ∧
      ∀ t : ℝ, (B i).escape t ≤ (A i).escape t + (C i).escape t) :
    UI U B := by
  apply of_escape
  · obtain ⟨a, h₁⟩ := ha.rank
    obtain ⟨c, h₂⟩ := hc.rank
    refine ⟨a + c, ?_⟩
    filter_upwards [h, h₁, h₂] with i hi h₁ h₂
    exact hi.1.trans (add_le_add h₁ h₂)
  intro ε hε
  obtain ⟨t, h₁, h₂⟩ := ((ha.eventually_escape _ (half_pos hε)).and
    (hc.eventually_escape _ (half_pos hε))).exists
  refine ⟨t, ?_⟩
  filter_upwards [h, h₁, h₂] with i hi h₁ h₂
  exact ((hi.2 t).trans (add_le_add h₁ h₂)).trans (add_halves ε).le

theorem extension (ha : UI U A) (hc : UI U C)
    (h : ∀ᶠ i in U.f, ∃ (f : Mor (A i).obj (B i).obj) (g : Mor (B i).obj (C i).obj),
      ShortExactA f g) : UI U B := by
  apply of_le_add ha hc
  filter_upwards [h] with i hi
  obtain ⟨f, g, he⟩ := hi
  refine ⟨?_, (A i).escape_short (B i) (C i) he⟩
  simp only [Bundle.rank_eq_rk, (R i).rk_exact he, le_refl]

theorem bip (ha : UI U A) (hb : UI U B) :
    UI U (fun i => (A i).bip (B i)) :=
  extension ha hb (Eventually.of_forall fun _ => ⟨_, _, bip.short_inl ..⟩)

theorem sandwich (ha : UI U A) (hc : UI U C)
    (h : ∀ᶠ i in U.f, ∃ (f : Mor (A i).obj (B i).obj) (g : Mor (B i).obj (C i).obj),
      ((R i).η.map f).Epic ∧ g.Monic) : UI U B := by
  apply of_le_add ha hc
  filter_upwards [h] with i hi
  obtain ⟨f, g, hf, hg⟩ := hi
  exact ⟨((B i).rank_le_of_monic (C i) hg).trans (le_add_of_nonneg_left ((R i).rank_nonneg _)),
    (A i).escape_sandwich (B i) (C i) hf hg⟩

theorem of_iso (ha : UI U A)
    (h : ∀ᶠ i in U.f, Nonempty (IsoA (A i).obj (B i).obj)) : UI U B := by
  apply sandwich ha ha
  filter_upwards [h] with i hi
  obtain ⟨e⟩ := hi
  exact ⟨e.hom, e.inv, (R i).exact.map_epic e.hom_epic, e.inv_monic⟩

end UI

section

variable {T : Arith} [Coherent T]

namespace Bundle

theorem dAbs_zero_le (B : T.Bundle) {t : ℝ} (ht : 0 ≤ t) :
    B.dAbs 0 ≤ B.escape t + 2 * t * B.rank := by
  have hn := B.dNeg_monotone ht
  have hp := B.dPlus_antitone (neg_nonpos.mpr ht)
  unfold dNeg at hn
  unfold dAbs escape dNeg
  linarith

theorem abs_deg_le (B : T.Bundle) : |B.deg| ≤ B.dAbs 0 := by
  simpa using B.abs_le_dAbs 0

theorem d_le_dAbs (B : T.Bundle) (X : B.Cut) : B.d X ≤ B.dAbs 0 := by
  have h : B.d X ≤ B.dPlus 0 := by simpa using B.net_le_dPlus 0 X
  exact h.trans (EReal.coe_le_coe_iff.mpr (B.dPlus_le_dAbs 0))

end Bundle
end

namespace UI

theorem bound_dAbs (ha : UI U A) : ∃ K : ℝ, ∀ᶠ i in U.f, (A i).dAbs 0 ≤ K := by
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and (ha.eventually_escape 1 one_pos)).exists
  obtain ⟨r, hr⟩ := ha.rank
  refine ⟨1 + 2 * t * r, ?_⟩
  filter_upwards [hr, h] with i hr h
  exact ((A i).dAbs_zero_le ht).trans
    (add_le_add h (mul_le_mul_of_nonneg_left hr (by positivity)))


theorem bound_degree (ha : UI U A) : ∃ K : ℝ, ∀ᶠ i in U.f, |(A i).deg| ≤ K := by
  obtain ⟨K, h⟩ := ha.bound_dAbs
  exact ⟨K, h.mono fun i hi => (A i).abs_deg_le.trans hi⟩

theorem bound_d (ha : UI U A) : ∃ K : ℝ, ∀ᶠ i in U.f, ∀ X, (A i).d X ≤ K := by
  obtain ⟨K, h⟩ := ha.bound_dAbs
  exact ⟨K, h.mono fun i hi X => ((A i).d_le_dAbs X).trans (EReal.coe_le_coe_iff.mpr hi)⟩

end UI

open scoped Topology

namespace Bundle

variable {T : Arith} [Coherent T] (L : T.Bundle)

theorem tendsto_dPlus : Tendsto L.dPlus atTop (𝓝 0) := by
  rw [funext L.dPlus_eq_profit]
  exact L.degree.tendsto_profit_atTop

theorem tendsto_dNeg : Tendsto L.dNeg atBot (𝓝 0) := by
  have hr : Ranked.rk (⊤ : L.Cut) = L.rank := (len _).sb_top _
  have hd : L.degree.total = L.deg := by
    change (L.d ⊤).toReal = _
    simp
  have h := L.degree.tendsto_profit_atBot.sub_const L.deg
  rw [hd, sub_self] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  rw [dNeg, dPlus_eq_profit, hr]
  ring

theorem tendsto_escape : Tendsto L.escape atTop (𝓝 0) := by
  unfold escape
  simpa using L.tendsto_dPlus.add (L.tendsto_dNeg.comp tendsto_neg_atTop_atBot)

end Bundle

theorem UI.const {T : Arith} [Coherent T] (U : UFrame I) (L : T.Bundle) :
    UI U (R := fun _ => T) (fun _ => L) :=
  of_escape ⟨_, Eventually.of_forall fun _ => le_rfl⟩ fun _ hε =>
    let ⟨t, ht⟩ := (L.tendsto_escape.eventually_le_const hε).exists
    ⟨t, Eventually.of_forall fun _ => ht⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
