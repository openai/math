module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Characterization of attainment by UI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

section

variable {S : Arith}

private def rkLen (S : Arith) : Length S.C ℝ where
  toFun := S.rk
  zero := (S.rank_iso S.η.zeroIso).trans S.rank_zero
  add h := S.rk_exact h
  nonneg := S.rk_nonneg

namespace Bundle

variable (A B C : S.Bundle) {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}

private theorem d_fiber_range_short (h : ShortExactA f g) :
    B.d (B.fiber f.range) = A.deg := by
  have : IsBundle f.range.quot := h.exact.range.symm ▸ S.isBundle_quot_ker g
  rw [d_fiber_eq_iff.mpr this, S.deg_range_of_monic h.monic]
  rfl

private def down (t : ℝ) (U : Sb A.obj) : ℝ :=
  S.deg U.obj - A.deg - t * (A.rank - S.rk U.obj)

/-- Testing the upper support at a subobject along a short exact sequence.
The premium splits into a lower and an upper tail objective. -/
private theorem premium (h : ShortExactA f g) (t : ℝ) (U : Sb B.obj) :
    S.deg U.obj - A.deg - t * dist (B.fiber f.range) (B.fiber U) =
      down A t (f.pull U) + (S.deg (g.push U).obj - t * S.rk (g.push U).obj) := by
  have l : dist (B.fiber f.range) (B.fiber U) =
      A.rank - S.rk (f.pull U).obj + S.rk (g.push U).obj := by
    have he : S.rk (f.push (f.pull U)).obj = S.rk (f.pull U).obj :=
      (rkLen S).sb_push_monic h.monic _
    have hi : S.rk f.range.obj = S.rk A.obj := (rkLen S).rk_monic h.monic
    have hs : S.rk (g.push U).obj + S.rk (U ⊓ g.ker).obj = S.rk U.obj := (rkLen S).sb_push_add ..
    have hr (V) : Ranked.rk (B.fiber V) = S.rk V.obj := B.rank_fiber V
    rw [Mor.push_pull] at he
    rw [← h.exact.range] at hs
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm, ← B.fiber_inf, hr, hr, hr,
      A.rank_eq_rk, hi, ← hs, he]
    ring
  rw [l, down, S.deg_push, ← S.deg_push_of_monic h.monic (f.pull U),
    Mor.push_pull, h.exact.range]
  ring

variable [Coherent S]

private theorem plus_le {t z}
    (h : ∀ V : Sb A.obj, S.deg V.obj - t * S.rk V.obj ≤ z) : A.dPlus t ≤ z := by
  apply A.dPlus_le_of_monic
  intro X f hf
  have hr : S.rk f.range.obj = S.rk X := (rkLen S).rk_monic hf
  simpa only [S.deg_range_of_monic hf, hr] using h f.range

private theorem down_le (t) (V : Sb A.obj) : down A t V ≤ A.dNeg (-t) := by
  unfold down dNeg
  linarith [A.sb_le_dPlus (-t) V]


private theorem support_of_deviation (h : ShortExactA f g) {ε t : ℝ}
    (he : A.dNeg (-t) + C.dPlus t ≤ ε) (Y : B.Cut) :
    B.d Y ≤ B.d (B.fiber f.range) + (ε + t * dist (B.fiber f.range) Y : ℝ) := by
  rw [d_fiber_range_short A B C h, ← EReal.coe_add]
  apply B.d_le
  rintro U rfl
  rw [EReal.coe_le_coe_iff, ← sub_le_iff_le_add', ← sub_le_iff_le_add,
    premium A B C h]
  exact (add_le_add (down_le A _ _) (C.sb_le_dPlus _ _)).trans he

private theorem deviation_of_support (h : ShortExactA f g) {ε t : ℝ}
    (he : ∀ Y, B.d Y ≤ B.d (B.fiber f.range) + (ε + t * dist (B.fiber f.range) Y : ℝ)) :
    A.dNeg (-t) ≤ ε ∧ C.dPlus t ≤ ε := by
  have hd (U : Sb B.obj) :
      down A t (f.pull U) + (S.deg (g.push U).obj - t * S.rk (g.push U).obj) ≤ ε := by
    have hh := (B.deg_le_d_fiber U).trans (he _)
    rwa [d_fiber_range_short A B C h, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← sub_le_iff_le_add', ← sub_le_iff_le_add, premium A B C h] at hh
  have hz : f ≫ₐ g = 0 := Mor.range_le_ker_iff.mp h.exact.range.le
  constructor
  · rw [dNeg, sub_le_iff_le_add]
    apply plus_le
    intro V
    have hbot : S.rk (⊥ : Sb C.obj).obj = 0 := (rkLen S).sb_bot _
    have hh := hd (f.push V)
    rw [h.monic.pull_push, ← Mor.seq_push, hz, Mor.zero_push, S.deg_bot, hbot, down] at hh
    linarith
  · apply plus_le
    intro V
    have htop : S.rk (⊤ : Sb A.obj).obj = S.rk A.obj := (rkLen S).sb_top _
    have hh := hd (g.pull V)
    rwa [h.epic.push_pull, ← Mor.seq_pull, hz, Mor.zero_pull, down, A.rank_eq_rk, htop,
      S.deg_top, deg, sub_self, sub_self, mul_zero, sub_zero, zero_add] at hh

end Bundle
end

open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {A B C : ∀ i, (R i).Bundle}
  {X : ∀ i, (B i).Cut}

/-- Witness condition for a subdivision along the family. -/
def Presents (U : UFrame I) (A B C : ∀ i, (R i).Bundle)
    (X : ∀ i, (B i).Cut) : Prop :=
  ∀ᶠ i in U.f, ∃ (f : Mor (A i).obj (B i).obj) (g : Mor (B i).obj (C i).obj),
    ShortExactA f g ∧ X i = (B i).fiber f.range

theorem Presents.eventually_d (h : Presents U A B C X) :
    ∀ᶠ i in U.f, (B i).d (X i) = (A i).deg := by
  filter_upwards [h] with i hi
  obtain ⟨_, _, he, hx⟩ := hi
  rw [hx, Bundle.d_fiber_range_short (A i) (B i) (C i) he]

theorem Stable.rational (hs : Stable U B X) :
    ∀ᶠ i in U.f, (B i).Rational (X i) := by
  obtain ⟨t, ht⟩ := hs 1 one_pos
  filter_upwards [ht] with i hi
  rw [← Bundle.d_ne_bot]
  intro he
  have h := hi ⊥
  rw [he, Bundle.d_bot] at h
  simp at h

theorem presents_sat (hr : ∀ᶠ i in U.f, (B i).Rational (X i)) :
    Presents U (fun i => Bundle.of ((B i).sat (X i)).obj) B
      (fun i => (B i).drop (X i)) X :=
  hr.mono fun i hi => ⟨_, _, ((B i).sat (X i)).short, by rw [Sb.range_incl, hi.fiber_sat]⟩

variable [∀ i, Coherent (R i)]

theorem Presents.stable (h : Presents U A B C X) (ha : UI U A) (hc : UI U C) :
    Stable U B X := by
  intro ε he
  obtain ⟨x, hx⟩ := ha.lower' _ (half_pos he)
  obtain ⟨y, hy⟩ := hc.upper' _ (half_pos he)
  let t := max (-x) y
  have h1 : -t ≤ x := by dsimp [t]; linarith [le_max_left (-x) y]
  have h2 : y ≤ t := le_max_right ..
  refine ⟨t, ?_⟩
  filter_upwards [h, hx, hy] with i hi hx hy
  obtain ⟨_, _, he, eq⟩ := hi
  rw [eq]
  exact Bundle.support_of_deviation (A i) (B i) (C i) he
    ((add_le_add (((A i).dNeg_monotone h1).trans hx)
      (((C i).dPlus_antitone h2).trans hy)).trans (add_halves ε).le)

theorem Presents.ui (h : Presents U A B C X) (hb : UI U B) (hs : Stable U B X) :
    UI U A ∧ UI U C := by
  obtain ⟨b, hr⟩ := hb.rank
  have hr' : ∀ᶠ i in U.f, (A i).rank ≤ b ∧ (C i).rank ≤ b := by
    filter_upwards [hr, h] with i hr hi
    obtain ⟨_, _, he, _⟩ := hi
    simp only [Bundle.rank_eq_rk] at hr ⊢
    rw [(R i).rk_exact he] at hr
    exact ⟨(le_add_of_nonneg_right ((R i).rk_nonneg _)).trans hr,
      (le_add_of_nonneg_left ((R i).rk_nonneg _)).trans hr⟩
  have hh (ε : ℝ) (he : 0 < ε) :
      ∃ t, ∀ᶠ i in U.f, (A i).dNeg (-t) ≤ ε ∧ (C i).dPlus t ≤ ε := by
    obtain ⟨t, ht⟩ := hs ε he
    refine ⟨t, ?_⟩
    filter_upwards [ht, h] with i ht hi
    obtain ⟨_, _, he, hx⟩ := hi
    rw [hx] at ht
    exact Bundle.deviation_of_support (A i) (B i) (C i) he ht
  rw [ui_iff_deviation, ui_iff_deviation]
  refine ⟨⟨⟨b, hr'.mono fun _ => And.left⟩, ?_, ?_⟩,
    ⟨b, hr'.mono fun _ => And.right⟩, ?_, ?_⟩ <;> intro ε he
  · obtain ⟨t, ht⟩ := hb.upper' ε he
    refine ⟨t, ?_⟩
    filter_upwards [ht, h] with i ht hi
    obtain ⟨_, _, he, _⟩ := hi
    exact ((A i).dPlus_monic (B i) he.monic t).trans ht
  · obtain ⟨t, ht⟩ := hh ε he
    exact ⟨-t, ht.mono fun _ => And.left⟩
  · obtain ⟨t, ht⟩ := hh ε he
    exact ⟨t, ht.mono fun _ => And.right⟩
  · obtain ⟨t, ht⟩ := hb.lower' ε he
    refine ⟨t, ?_⟩
    filter_upwards [ht, h] with i ht hi
    obtain ⟨_, _, he, _⟩ := hi
    exact ((B i).dNeg_epic (C i) he.epic t).trans ht

theorem stable_iff (hb : UI U B) :
    Stable U B X ↔
    (∀ᶠ i in U.f, (B i).Rational (X i)) ∧
    UI U (fun i => Bundle.of ((B i).sat (X i)).obj) ∧
    UI U (fun i => (B i).drop (X i)) :=
  ⟨fun h => ⟨h.rational, (presents_sat h.rational).ui hb h⟩,
    fun ⟨hr, ha, hc⟩ => (presents_sat hr).stable ha hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
