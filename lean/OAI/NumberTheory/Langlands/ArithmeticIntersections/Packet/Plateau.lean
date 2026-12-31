module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Scalar

/-!
# If decaying secants fail
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- In a left-width strip Icc b d, second width ≥ t, all secant slopes belong
to [L,U]. Stubborn if the slope interval length is less than the gap L-mass. -/
structure Plateau (N : Profile G → ℝ → ℝ → ℝ) (f : Profile G)
    (b d t L U : ℝ) : Prop where
  wide : Wide N f b t
  lt : b < d
  high : f.mass < L
  stubborn : U - L < L - f.mass
  bounds {u v e : ℝ} (hu : b ≤ u) (huv : u < v) (hv : v ≤ d) (he : t ≤ e) :
    L * (v-u) ≤ N f v e - N f u e ∧ N f v e - N f u e ≤ U * (v-u)

def Drops (N : Profile G → ℝ → ℝ → ℝ) (f : Profile G) : Prop :=
  ∀ ⦃d d' e e'⦄, Wide N f d e → d ≤ d' → e ≤ e' →
    N f d' e' - N f d e' ≤ N f d' e - N f d e

variable {N : Profile G → ℝ → ℝ → ℝ} {f : Profile G}

namespace Market
variable (m : Market N)
include m

lemma tail_of_no_plateau
    (hd : ∀ f, f.Jordan → Drops N f)
    (hn : ∀ f, f.Jordan → ∀ b d t L U, ¬Plateau N f b d t L U) :
    Tail N := by
  refine ⟨fun {f} hf {_ _ _ _} h => hd f hf h, ?_⟩
  intro f hf a c ha hac
  apply tendsto_order.2
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop f.mass] with e he
    exact hx.trans_le (sub_nonneg.mpr (m.excess_left hf he
      (f.moment_nonneg.trans ha.le) hac.le))
  intro ε hε
  by_contra h
  obtain ⟨s, hs⟩ := (m.eventually_wide hf ha).exists
  obtain ⟨a₀, ha₀, t₀, _, hw⟩ := m.wide_small hs
  let S := {x | ∃ u v e, a₀ ≤ u ∧ u < v ∧ v < a ∧ t₀ ≤ e ∧
                     x = (N f v e - N f u e) / (v-u)}
  have hne : S.Nonempty := by
    obtain ⟨v, hv, hv'⟩ := exists_between ha₀
    exact ⟨_, a₀, v, t₀, le_rfl, hv, hv', le_rfl, rfl⟩
  have hl : f.mass + ε / (c-a) ∈ lowerBounds S := by
    rintro _ ⟨u, v, e, hu, huv, hv, he, rfl⟩
    obtain ⟨e', he', hbig⟩ := ((not_eventually.mp h).mp
      ((eventually_ge_atTop e).mono fun _ h₁ h₂ => And.intro h₁ h₂)).exists
    apply le_trans _ (m.slope_cmp hf e (hw.left.le.trans hu) huv hv.le hac)
    rw [le_div_iff₀ (sub_pos.mpr hac), add_mul, div_mul_cancel₀ _ (sub_pos.mpr hac).ne']
    apply le_trans _ (hd f hf (m.wide_mono hw ha₀.le he) hac.le he')
    push Not at hbig
    unfold excess at hbig
    linarith
  let L := sInf S
  have hL : f.mass < L := lt_of_lt_of_le
    (lt_add_of_pos_right _ (div_pos hε (sub_pos.mpr hac))) (le_csInf hne hl)
  obtain ⟨U, hU, hU'⟩ := exists_lt_of_csInf_lt hne
    (show L < L + (L-f.mass) by linarith)
  obtain ⟨u, b, t, hu, hub, hb, ht, hU⟩ := hU
  obtain ⟨d, hbd, hda⟩ := exists_between hb
  apply hn f hf b d t L U
  refine ⟨m.wide_mono hw (hu.trans hub.le) ht, hbd, hL, by linarith, ?_⟩
  intro x y e hx hxy hy he
  have hx' := hu.trans (hub.le.trans hx)
  constructor
  · rw [← le_div_iff₀ (sub_pos.mpr hxy)]
    exact csInf_le ⟨_, hl⟩
      ⟨x, y, e, hx', hxy, hy.trans_lt hda, ht.trans he, rfl⟩
  · apply (hd f hf (m.wide_mono hw hx' ht) hxy.le he).trans
    rw [← div_le_iff₀ (sub_pos.mpr hxy), hU]
    exact m.slope_cmp hf t (hw.left.le.trans hu) hub hx hxy

lemma drops_of_thin (h : ∀ {d₀ e₀ d d' e y : ℝ}, Wide N f d₀ e₀ →
    d₀ < d → d < d' → 0 < y → e₀ + 2*y < e →
      N f d' e - N f d' (e-y) ≤ N f d e - N f d (e-y)) :
    Drops N f := by
  intro d d' e e' hw hd he
  rcases hd.eq_or_lt with rfl | hd
  · simp
  obtain ⟨d₀, hd₀, e₀, he₀, hw₀⟩ := m.wide_small hw
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr he₀)
  obtain ⟨n, hn⟩ := exists_nat_gt ((e'-e)/δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing e' with
  | zero => simp at hn; linarith
  | succ n ih =>
    push_cast at hn
    rcases le_total δ (e'-e) with hle | hle
    · have h₁ := h (e := e') hw₀ hd₀ hd hδ (by linarith)
      have h₂ := ih (e' := e'-δ) (by linarith) (by linarith)
      linarith
    · rcases he.eq_or_lt with rfl | he
      · exact le_rfl
      have h₁ := h (e := e') hw₀ hd₀ hd (sub_pos.mpr he) (by linarith)
      rw [sub_sub_cancel] at h₁
      linarith

end Market

/-- Corner ascent inequalities in one quadrant.
This bundle is only used to separate the tail asymptotic argument. -/
structure Stair (N : Profile G → ℝ → ℝ → ℝ) (f : Profile G)
    (d e x y : ℝ) (R : ℝ → ℝ → ℝ) : Prop where
  bw : f.moment ≤ d
  ew : f.mass ≤ e
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  edge {a b : ℝ} (ha : d < a) (hb : e < b) :
    R a b ≤ N f a b - N f (a-x) b
  left {a b : ℝ} (ha : d < a) (hb : e < b) :
    R d b - R a b ≤ N f d b - N f d (b-y) - (N f a b - N f a (b-y))
  right {b : ℝ} (hb : e < b) :
    R d e - R d b ≤ N f d e - N f (d-x) e - (N f d b - N f (d-x) b)

namespace Market
variable (m : Market N)
include m

lemma stair_bound (hf : f.Jordan) {d e x y L : ℝ} {R}
    (h : Stair N f d e x y R)
    (hl : ∀ b, e < b → L ≤ N f d b - N f (d-x) b) :
    R d e ≤ f.mass*x + (N f d e - N f (d-x) e - L) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (div_pos hε (show 0 < x+y+1 by linarith [h.x0, h.y0]))
  rw [lt_div_iff₀ (by linarith [h.x0, h.y0])] at hδ'
  obtain ⟨b, hb, hby, hb'⟩ := ((eventually_gt_atTop e).and ((eventually_ge_atTop y).and
    (m.eventually_inc_right hf (f.moment_nonneg.trans h.bw) h.y0
      (lt_add_of_pos_right _ hδ)))).exists
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop d).and (m.eventually_inc hf
    (f.mass_nonneg.trans (h.ew.trans hb.le)) h.x0 (lt_add_of_pos_right _ hδ))).exists
  have he := m.excess_right hf (h.bw.trans ha.le) (sub_nonneg.mpr hby)
    (sub_le_self _ h.y0)
  unfold excess at he
  linarith [h.edge ha hb, h.left ha hb, h.right hb, hl b hb]

end Market

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
