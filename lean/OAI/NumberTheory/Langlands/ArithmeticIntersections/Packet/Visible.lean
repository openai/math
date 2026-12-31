module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.Local

/-!
# Visible corner estimate

For a local ratio strip f and active micro-strip X, an edge corner of a
divisor J on the second packet is bounded by the visible term
|X|·deg(J ∧ Z), Z the prescribed active strip, plus the excess increment
costing o(deg J) at large width, uniformly for bounded degree.

Proof: Lossless gives the upward move, then localize on first packet.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {N : Profile G → ℝ → ℝ → ℝ} {f : Profile G} {d e : ℝ}

lemma Market.left_tail (m : Market N) (hf : f.Jordan)
    (he : 0 ≤ e) (B : ℝ) {s : ℝ} (hs : f.mass < s) :
    ∀ᶠ d in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ B →
      N f d e - N f (d-x) e ≤ s*x := by
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (m.eventually_lt_line hf he hs)).exists
  filter_upwards [eventually_ge_atTop (a+B)] with d hd
  intro x hx hb
  have h := m.slope_base hf e ha (show a ≤ d-x by linarith) (sub_le_self _ hx)
  rw [sub_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mpr ha').le hx)

lemma Market.right_tail (m : Market N) (hf : f.Jordan)
    (hd : 0 ≤ d) (B : ℝ) {s : ℝ} (hs : f.moment < s) :
    ∀ᶠ e in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ B →
      N f d e - N f d (e-x) ≤ s*x := by
  simpa only [m.dual] using m.left_tail hf.dual hd B (by rwa [Profile.mass_dual])

/-- Geometry needed for local tests. -/
structure LitBy (f X Z : Profile G) : Prop where
  tests {w : ℝ} (hw : w < f.mass) :
    ∃ s t, Test f s t ∧ w < t.mass
  visible {s t} (test : Test f s t) {u : Profile G}
    (hu : u ≤ X) (hs : u ≤ s.profile) (pos : 0 < u.mass) :
    t.profile ≤ Z

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}

variable [T2Space G] [SecondCountableTopology G]
  [Zoom] [ZoomGeometry] [A.DivisorAlgebra]

variable [A.DetectionLaws] [A.DivisorLaws] [Uncountable ι]
  {i : ι} {X Z : Profile G} {J : A.Divisor}

namespace GainReady

variable (h : A.GainReady)

include h

lemma eventual_light (i : ι) (hf : f.Jordan) (l : LitBy f X Z)
    (he : J.deg + Z.mass ≤ e) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d in atTop, A.readCell f i d e X J ≤
      ((J ⊓ A.patchD i Z).deg + δ) * X.mass := by
  obtain ⟨s, t, test, ht⟩ := l.tests (show f.mass - δ/2 < f.mass by linarith)
  have he0 : 0 ≤ e := (add_nonneg J.nonneg Z.mass_nonneg).trans he
  obtain ⟨c, ⟨cs, cx⟩, edge⟩ := (((eventually_ge_atTop s.mass).and
    (eventually_gt_atTop X.mass)).and
      (h.market.left_tail hf he0 X.mass
        (show f.mass < f.mass + δ/2 by linarith))).exists
  filter_upwards [eventually_ge_atTop (X.mass+c)] with d hd
  by_contra! hr
  obtain ⟨u, ux, pos, high, s', t', test', us, _, ht'⟩ :=
    h.toScene.local_test (J.invariant e) (X.mass_nonneg.trans_lt cx)
      ((le_sub_iff_add_le).mpr hd) hr test cs
  have um := Profile.mass_le_mass ux
  have val := h.test_upper i (um.trans_lt cx) he test' us (l.visible test' ux us pos)
  rw [ht'] at val
  have ratio := mul_lt_mul_of_pos_left ht pos
  change _ < A.readCell f i c e u J at high
  linarith only [edge u.mass pos.le um, ratio, high, val]

variable [A.SecantLaws]

lemma visible_corner (i : ι) (hf : f.Jordan) (l : LitBy f X Z)
    {b t : ℝ} (hw : Wide A.number f b t)
    (hd : b + X.mass < d) (he : t + 2 * J.deg < e) (hz : J.deg + Z.mass ≤ e) :
    A.readCell f i d e X J ≤
      (J ⊓ A.patchD i Z).deg * X.mass +
        (excess A.number f d e - excess A.number f d (e-J.deg)) := by
  let r (δ : ℝ) := ((J ⊓ A.patchD i Z).deg + δ) * X.mass +
    (excess A.number f d e - excess A.number f d (e-J.deg))
  suffices A.readCell f i d e X J ≤ r 0 by simpa [r]
  have ct : Continuous r := by unfold r; fun_prop
  refine ge_of_tendsto (ct.continuousWithinAt (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨c, dc, light⟩ := ((eventually_gt_atTop d).and
    (h.eventual_light i hf l hz hδ)).exists
  have bd := (le_add_of_nonneg_right X.mass_nonneg).trans_lt hd
  have je : J.deg < e := by linarith [hw.right, J.nonneg]
  have up := ((h.climb (h.lossless hf hw) hw.left hw.right J bd dc he).2
    (A.patchD i X) (by simpa)).2
  rw [h.edge_right h.market _ d _ _ je, h.edge_right h.market _ c _ _ je] at up
  have ex := h.market.excess_right hf
    (((h.market.wide_left hf hw).trans bd).trans dc).le
    (sub_nonneg.mpr je.le) (sub_le_self _ J.nonneg)
  unfold patchD at up
  rw [← cell_eq_divisor] at up
  unfold r
  unfold readCell at light ⊢
  unfold excess at ex ⊢
  linarith only [up, ex, light]

lemma visible (i : ι) (hf : f.Jordan) (l : LitBy f X Z)
    (hd : f.moment + X.mass < d) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in atTop, ∀ J : A.Divisor, J.deg ≤ B →
      A.readCell f i d e X J ≤
        (J ⊓ A.patchD i Z).deg * X.mass + δ * J.deg := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_sub_iff_add_lt.mpr hd)
  obtain ⟨t, hw⟩ := (h.market.eventually_wide hf hb).exists
  have bd := lt_sub_iff_add_lt.mp hb'
  have d0 := (add_nonneg hw.left.le X.mass_nonneg).trans bd.le
  filter_upwards [eventually_gt_atTop (t + 2 * B),
    eventually_ge_atTop (B + Z.mass),
    h.market.right_tail hf d0 B (show f.moment < f.moment + δ by linarith)]
      with e he hz tail
  intro J hj
  refine (h.visible_corner i hf l hw bd (by linarith) (by linarith)).trans ?_
  unfold excess
  linarith only [tail J.deg J.nonneg hj]

end GainReady
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
