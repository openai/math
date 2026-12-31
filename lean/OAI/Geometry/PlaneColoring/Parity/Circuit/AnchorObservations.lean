module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.Static
public import OAI.Geometry.PlaneColoring.Parity.Stripes

import OAI.Geometry.PlaneColoring.Fan.RailClusters
import OAI.Geometry.PlaneColoring.Cover.WordsResidual

/-!
# Realization: anchor observations

Second layer of the interpretation. Uses firm and striped phases, the
eight tags grouping words by stripe positions, and the secondary word
witness from a firm side.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Words Fan Fan.Schema

variable {H : Cover} {s : Stage} {x y : ℂ} {w : Word}
variable {t u b : Bool} {k z : J} {p : Mask}

/-! ### Tags -/

def HasTag (w : Word) (z : J) : Prop :=
  ∀ k, k < 6 → (5 ∈ w (hex k) ↔ Hit z k)

lemma exists_tag (hs : Stripe b w) : ∃ z, HasTag w z := by
  by_cases hf : FullStripe b w
  · obtain ⟨z,hz,hb⟩ : ∃ z, ¬ z < 6 ∧ odd z = b := by
      cases b
      · exact ⟨6,by decide,rfl⟩
      · exact ⟨7,by decide,rfl⟩
    refine ⟨z,fun k hk => ?_⟩
    have ne : z ≠ k := by rintro rfl; contradiction
    rw [Hit,and_iff_left ne,hb,← parity_hex,eq_comm]
    exact ⟨hs.at_mem,hf _⟩
  · unfold FullStripe at hf
    push Not at hf
    obtain ⟨j,hj,hn⟩ := hf
    refine ⟨idx j,fun k hk => ?_⟩
    rw [Hit,odd_idx,hj,← parity_hex]
    constructor
    · intro h
      exact ⟨(hs.at_mem h).symm, by rintro rfl; rw [hex_idx] at h; contradiction⟩
    · rintro ⟨e,ne⟩
      exact (hs.one_of hj e.symm (by rintro rfl; exact ne (idx_hex hk))).resolve_left hn

lemma tagged [H.Good] {m : Model H s} (hf : Five H m.base)
    {θ} (hw : w ∈ (H.plot m.base).cl θ t) (ht : HasTag w z) (hk : k < 6)
    (hp : w (hex k) = palette p) : Tagged s.lot z k p := by
  have hl : H.Letter m.base (palette p) := by
    rw [← hp]
    obtain ⟨_,hw'⟩ := (H.plot _).exists_of_mem_cl hw
    exact Cover.plot_letter hw' _
  have hb := ht k hk
  rw [hp] at hb
  rcases hl.singleton_or_blocker with ⟨a,ha,he⟩ | h
  · rw [hf.center] at ha
    obtain rfl := (by decide : ∀ a, a ∉ centerFive → a = 5) a ha
    left
    refine ⟨hb.mp (by rw [he]; simp), palette_injective ?_⟩
    rw [palette_single (by decide),he]
    rfl
  · have hn : 5 ∉ palette p := by
      intro h5
      have := h.subset h5
      rw [hf.center] at this
      exact (by decide : 5 ∉ centerFive) this
    right
    exact ⟨mt hb.mpr hn,multi_blocker m h,fun h => hn ((Mask.has_iff ..).mp h).2⟩

/-! ### Adjacent and opposite positions -/

lemma adjacent_disjoint {q : Mask} {θ} (hw : w ∈ (H.plot x).cl θ t)
    (hk : k < 6) (hp : w (hex k) = palette p) (hq : w (hex (adj k u)) = palette q) :
    p.disj q := by
  obtain ⟨_,hw'⟩ := (H.plot _).exists_of_mem_cl hw
  rw [Mask.disj_iff,← hp,← hq,hex_adj hk]
  split
  · simpa using (Cover.plot_adjacent hw' (hex k - 1)).symm
  · exact Cover.plot_adjacent hw' _

lemma opposite_card [H.Good] (hf : Five H x)
    {q : Mask} {θ} (hw : w ∈ (H.plot x).cl θ t)
    (hk : k < 6) (hp : w (hex k) = palette p) (hq : w (hex (opp k)) = palette q) :
    ((p ||| q) &&& 31).card ≤ 3 := by
  have hc : (H.M x).card = 5 := by rw [hf.center]; decide
  obtain ⟨_,hb⟩ := hf.blockers x (by omega)
  rw [BitVec.le_def,← palette_card,palette_and,palette_thirtyOne,← hf.center,
    palette_or,← hp,← hq,hex_opp hk,Finset.inter_comm]
  change _ ≤ 3
  obtain ⟨_,hw'⟩ := (H.plot _).exists_of_mem_cl hw
  have := (Cover.plot_residual hw' hb.hard (hex k)).1
  have := Finset.card_sdiff_add_card_inter (H.M x) (w (hex k) ∪ w (hex k + 3))
  omega

/-! ### A firm side constrains secondary letters at a unit neighbor -/

lemma translated_disjoint (a : Phase H) (hxy : dist x y = 1) (t : Bool) (k : J) :
    Disjoint (a.word t x (hex k)) (a.word t y (hex k)) := by
  -- Use a frame with no constraints to apply the Fan lemma
  let f : Frame H 0 :=
    ⟨fun _ => a, fun {_ j} _ h => (Nat.not_lt_zero j.toNat h).elim, fun _ => lt_add_one _⟩
  have := f.sample_translated hxy (dir k 0) t
  rw [Frame.sample_eq_word,Frame.sample_eq_word,dir_k] at this
  exact this

lemma exists_phase {α} (h : Cluster H y (α + k.toNat) t (palette p)) :
    ∃ a : Phase H, a.α = α ∧ a.word t y (hex k) = palette p := by
  simpa only [hex,Int.cast_natCast] using
    Phase.exists_letter (H := H) (x := y) (θ := α) (t := t) (a := palette p)
      k.toNat (by simpa)

lemma storm [H.Good] {m : Model H s} {r : Shot}
    (hf : Firm H m.base r t b) (hy : dist m.base y = 1) (hk : k < 6) (hne : odd k ≠ b)
    (h : Cluster H y (r.α + k.toNat) t (palette p)) :
    ∃ z : Bool × Mask, (pal s.lot z.2 ∧ ¬ z.2.has 5 ∧ p.disj z.2) ∧
      Cluster H y (r.α + (adj k z.1).toNat) t (palette z.2) := by
  obtain ⟨a,ha,hp⟩ := exists_phase h
  have hs : Stripe b (a.word t m.base) := (hf _ (by rw [← ha]; exact a.word_mem _ _)).1
  -- Choose a neighbor seeing F in the primary word
  obtain ⟨u,hu⟩ : ∃ u, 5 ∈ a.word t m.base (hex (adj k u)) := by
    simp only [hex_adj hk]
    exact (hs (hex k) (by rwa [parity_hex])).2.elim
      (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  let q := mask (a.word t y (hex (adj k u)))
  have hq : a.word t y (hex (adj k u)) = palette q := (palette_mask _).symm
  have hw := a.word_mem t y
  refine ⟨(u,q),⟨?_,?_,adjacent_disjoint hw hk hp hq⟩,?_⟩
  · obtain ⟨_,hw'⟩ := (H.plot _).exists_of_mem_cl hw
    exact m.letter_pal (hq ▸ Cover.plot_letter hw' _)
  · intro h5
    exact Finset.disjoint_left.mp (translated_disjoint a hy t (adj k u)) hu
      (by rw [hq]; exact ((Mask.has_iff ..).mp h5).2)
  · rw [← ha,cluster_iff_nat]
    exact ⟨_,hw,hq⟩

/-! ### Sorting -/

lemma column {a b : C} {p : Shot} (ho : Ordered p)
    (hab : a < b) (hb : b < 5) (hk : k < 6)
    (h₁ : has (p.w t) k b) (h₂ : ¬ has (p.w t) k a) :
    ∃ z : Bool × J, (z.2 < 6 ∧ Before z.1 z.2 t k) ∧
      has (p.w z.1) z.2 a ∧ ¬ has (p.w z.1) z.2 b := by
  have lt : ∀ a b, a < b → b < 5 → color a < color b ∧ color b < 5 := by decide
  obtain ⟨u,l,he,h⟩ := ho.columns _ _ _ _ (lt a b hab hb).1 (lt a b hab hb).2 h₁ h₂
  refine ⟨(u,idx l),⟨idx_lt _,?_⟩,by simpa only [has,hex_idx]⟩
  rcases he with he|⟨he,hl⟩
  · left; exact (by decide : ∀ u t : Bool, u < t → u = false ∧ t = true) u t he
  · right
    refine ⟨he,?_⟩
    rw [hex_val hk] at hl
    change (idx l).toNat < k.toNat
    rwa [← hex_val (idx_lt l),hex_idx]

/-! ### Interpreting the rules -/

variable [H.Good]

def atFlip (m : Model H s) : AtFlip s where
  toStatic := static m
  mark i j t z k p := ∃ w ∈ wordsAt m i j t, HasTag w z ∧ w (hex k) = palette p
  firm i j := Firm H m.base (pic m i j)

lemma atFlipRules {m : Model H s} (sc : Scene m) : AtFlipRules (atFlip m) := by
  have hf (hr : s.In 5 8) : Five H m.base :=
    sc.five ⟨Nat.le_trans (by decide) hr.1,hr.2⟩
  constructor
  case prev => exact staticRules sc
  all_goals simp only [atFlip,staticView,observeA,observeB,observeH,observeY,
    uniform_iff,full_iff]

  case sample_unif => exact fun _ _ hr _ _ => (sc.stripes hr).cluster (valid_pic _ _ _ _)
  case anchor_unif =>
    rintro (_|_) hr i
    · exact (sc.anchor hr i).left.sample (valid_pic _ _ _)
    · exact (sc.anchor hr i).right
  case anchor_rot => exact fun hr i => (sc.ordered hr i).rotated
  case anchor_full => exact fun hr i => (sc.anchor hr i).full
  case columns =>
    rintro _ _ _ _ hr ⟨hab,hb,hk⟩ i
    exact column (sc.ordered hr i) hab hb hk
  case test_split =>
    intro hr i
    split
    · exact (sc.test hr i).mp ‹_›
    · exact mt (sc.test hr i).mpr ‹_›

  case mark_cover =>
    rintro _ _ _ _ hr ⟨_,hk⟩ i
    constructor
    · rintro ⟨w,hw,hp⟩
      obtain ⟨_,hs⟩ := (sc.stripes hr).cluster hw
      obtain ⟨z,ht⟩ := exists_tag hs
      exact ⟨z,tagged (hf hr) hw ht hk hp,w,hw,ht,hp⟩
    · rintro ⟨_,_,w,hw,_,hp⟩
      exact ⟨w,hw,hp⟩
  case mark_adj =>
    rintro _ _ _ k _ u hr ⟨_,hk⟩ _ i ⟨w,hw,ht,hp⟩
    have hq := (palette_mask (w (hex (adj k u)))).symm
    exact ⟨_,⟨tagged (hf hr) hw ht (adj_lt hk u) hq,adjacent_disjoint hw hk hp hq⟩,
      w,hw,ht,hq⟩
  case mark_opp =>
    rintro _ _ _ k _ hr ⟨_,hk⟩ _ i ⟨w,hw,ht,hp⟩
    have hq := (palette_mask (w (hex (opp k)))).symm
    exact ⟨_,⟨tagged (hf hr) hw ht (opp_lt hk) hq,opposite_card (hf hr) hw hk hp hq⟩,
      w,hw,ht,hq⟩

  case firm_anchor => exact fun hr i => (sc.anchor hr i).left
  case firm_isolated => exact sc.isolated
  case firm_off =>
    rintro _ _ _ k _ ⟨_,_,hn⟩ _ hf ⟨w,hw,h⟩
    exact ((hf w hw).1 (hex k) (by rwa [parity_hex])).1 h
  case firm_on =>
    rintro _ _ _ k _ ⟨_,_,he⟩ _ hf h w hw
    exact (hf w hw).2 h (hex k) (by rwa [parity_hex])
  case firm_storm =>
    rintro j _ _ l _ _ _ ⟨hj,hl,hk,hne⟩ i hf
    simp only [Model.view,Model.rail,Frame.angle,dir_k,dir_j]
    have hd : dist m.base (m.point i (rim l j)) = 1 := by
      rw [point_rim m i hl hj]
      simp [tip]
    exact storm hf hd hk hne

end OAI.Geometry.PlaneColoring.Parity.Circuit
