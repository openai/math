module

public import OAI.Geometry.PlaneColoring.Pipes.Sample.KnotsSwitch
import OAI.Geometry.PlaneColoring.Cover.BeamHull

/-!
# Visibility lemma

At a transverse intersection of unit circles, each letter at one junction contains a
color present at the other. If it did not, the letter would lie in the color pair of
a live edge. Synchronization gives opposite tangent directions, so the two contacts
have opposite signs. A seam at the other junction resolves the case where the two
singleton letters exchange places.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Pipes

structure Facing (H : Cover) (x y : ℂ) : Prop where
  left : H.Crown x
  right : H.Crown y
  forward : ∃ a b, H.Edge x a b ∧ (H.M y)ᶜ ⊆ {a,b}
  backward : ∃ a b, H.Edge y a b ∧ (H.M x)ᶜ ⊆ {a,b}

variable {H : Cover} {x y : ℂ} {t : ℝ} {p : Palette} {a b : Color}

lemma Facing.symm (h : H.Facing x y) : H.Facing y x :=
  ⟨h.right, h.left, h.backward, h.forward⟩

lemma Facing.ne (h : H.Facing x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_, _, he, hs⟩ := h.forward
  have hu : H.M x = Finset.univ :=
    Finset.eq_univ_of_forall fun c => by
      by_contra hn
      exact hn (he.live.subset (hs (Finset.mem_compl.mpr hn)))
  have := h.left.card
  rw [hu] at this
  revert this; decide

lemma Facing.letter (h : H.Facing x y) (hp : H.Letter x p) :
    ∃ a ∈ p, a ∈ H.M y := by
  obtain ⟨_, _, he, hs⟩ := h.forward
  by_contra! hn
  exact hp.not_live (he.live.mono (fun _ ha => hs (Finset.mem_compl.mpr (hn _ ha))))

private lemma Facing.edge (h : H.Facing x y) (ha : a ∉ H.M x) (hb : b ∉ H.M x)
    (hne : a ≠ b) : H.Edge y a b := by
  obtain ⟨c,d,he,hs⟩ := h.backward
  exact Ledge.edge ⟨_, _, he, (Palette.eq_pair (Finset.card_pair he.ne)
    (hs (Finset.mem_compl.mpr ha)) (hs (Finset.mem_compl.mpr hb)) hne).symm⟩

private lemma Facing.transverse (h : H.Facing x y) (hlt : dist x y < 2)
    (hd : dist y (x + ray t) = 1) :
    ⟪ray (t+3/2), y-(x+ray t)⟫_ℝ ≠ 0 := by
  rw [dist_eq_norm] at hd
  obtain ⟨s,hs⟩ := exists_ray_eq hd
  rw [← hs, real_inner_comm]
  intro h0
  rcases parallel_of_orth (norm_ray _) h0
      ((real_inner_comm _ _).trans (inner_ray_quarter _)) with e|e
  · have ht : y-x = ray t + ray t := by linear_combination e - hs
    rw [dist_comm, dist_eq_norm, ht, ← two_smul ℝ, norm_smul, norm_ray] at hlt
    norm_num at hlt
  · rw [e] at hs
    exact h.ne (by linear_combination hs)

variable [H.Good] [H.HasParity]

lemma Crown.blocker_of_near_far (hx : H.Crown x) (he : H.Edge x a b)
    (hn : H.Near x y a) (hf : H.Far x y b) :
    H.Blocker y {a,b} := by
  obtain ⟨K,hK⟩ := hx.seam he
  suffices ∃ t ∈ univ, H.Reading y t {a,b} by
    obtain ⟨_, -, hr⟩ := this
    exact hr.blocker (Finset.card_pair he.ne).ge
  apply small_arc_pair_reading isOpen_univ he.ne hK.preconnected hK.nontrivial hK.subset
  intro z hz
  have hd : dist y z = 1 := by
    rw [dist_comm]
    exact le_antisymm
      (hn.component <| hK.preconnected.subset_connectedComponentIn hK.mem
        (fun _ hm => (hK.subset hm).1) hz)
      (hf.component <| hK.preconnected.subset_connectedComponentIn hK.mem
        (fun _ hm => (hK.subset hm).2) hz)
  obtain ⟨_,rfl⟩ := exists_add_ray_eq hd
  exact mem_image_of_mem _ (mem_univ _)

private lemma Facing.signs (h : H.Facing x y) (hlt : dist x y < 2) (s : Sample H)
    (hd : dist y (x+ray t) = 1) {a b : Color} (al : a ∈ s.letter x t false) (ay : a ∈ H.M y)
    (br : b ∈ s.letter x t true) (by' : b ∈ H.M y) :
    H.Near y (x+ray t) a ∧ H.Far y (x+ray t) b ∨
      H.Near y (x+ray t) b ∧ H.Far y (x+ray t) a := by
  have ta := s.tangent_false al
  have tb := s.tangent_true br
  have e : ray (t-3/2) = -ray (t+3/2) := by
    rw [show t-3/2 = t+3/2-3 by ring, ray_sub_three]
  have ne := h.transverse hlt hd
  rcases h.right.signed ⟨hd,ay,ta.mem⟩ with ha|ha <;>
    rcases h.right.signed ⟨hd,by',tb.mem⟩ with hb|hb
  · have hs := ha.dot_other ta
    rw [e, inner_neg_left, neg_nonneg] at hs
    exact (ne (le_antisymm hs (hb.dot_other tb))).elim
  · exact .inl ⟨ha,hb⟩
  · exact .inr ⟨hb,ha⟩
  · have hs := ha.dot_other ta
    rw [e, inner_neg_left, neg_nonpos] at hs
    exact (ne (le_antisymm (hb.dot_other tb) hs)).elim

lemma Facing.fires (h : H.Facing x y) (hlt : dist x y < 2) (s : Score H)
    {a : Ang} (hd : dist y (x+dir a) = 1) : s.fires x a := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    have hl := s.letter_mem x t false
    have hr := s.letter_mem x t true
    obtain ⟨a,al,ay⟩ := h.letter hl
    have ne : s.letter x t false ≠ s.letter x t true := by
      intro e
      have ar : a ∈ s.letter x t true := e ▸ al
      rcases h.signs hlt _ hd al ay ar ay with ha|ha <;> exact ha.1.not_far ha.2
    refine ⟨h.left, ne, ?_⟩
    obtain ⟨b,br,by'⟩ := h.letter hr
    rcases hl.singleton_or_blocker with ⟨c,hc,ec⟩ | hl
    case inr => exact .inl ⟨_,hl⟩
    rcases hr.singleton_or_blocker with ⟨d,hd',ed⟩ | hr
    case inr => exact .inl ⟨_,hr⟩
    right
    obtain rfl : a = c := Finset.mem_singleton.mp (ec ▸ al)
    obtain rfl : b = d := Finset.mem_singleton.mp (ed ▸ br)
    rw [ec, ed, Finset.singleton_union]
    have he := h.edge hc hd' (by simpa [ec,ed] using ne)
    rcases h.signs hlt _ hd al ay br by' with hh|hh
    · exact h.right.blocker_of_near_far he hh.1 hh.2
    · rw [Finset.pair_comm]
      exact h.right.blocker_of_near_far he.symm hh.1 hh.2

open NormedSpace
private lemma pair_dir {z : ℂ} (hz : z ≠ 0) (hlt : ‖z‖ ≤ 2) :
    ∃ a b : Ang, z = dir a + dir b := by
  obtain ⟨t,ht⟩ := exists_ray_eq (norm_normalize hz)
  have he : ‖z‖ • ray t = z := ht.symm ▸ norm_smul_normalize z
  let f (v : ℝ) := ‖z - ray v‖
  have hc : Continuous f := by unfold f; fun_prop
  have h : 1 ∈ Icc (f t) (f (t+3)) := by
    dsimp [f]
    rw [← he, ray_add_three, sub_neg_eq_add]
    constructor
    · rw [show _ - ray t = (‖z‖ - 1) • ray t by rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, norm_ray, mul_one]
      exact abs_le.mpr ⟨by linarith [norm_nonneg z], by linarith⟩
    · rw [show _ + ray t = (‖z‖ + 1) • ray t by rw [add_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, norm_ray, mul_one]
      exact le_trans (by simp) (le_abs_self _)
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by linarith) hc.continuousOn h
  obtain ⟨b,hb⟩ := exists_ray_eq ha
  exact ⟨a,b, by simp [hb]⟩

lemma Facing.visibility (h : H.Facing x y) (hlt : dist x y < 2) (s : Score H) :
    ∃ a b : Ang, y = x + dir a + dir b ∧ a ≠ b ∧ a + 3 ≠ b ∧
      s.active x a ∧ s.active x b ∧ s.active y (a+3) ∧ s.active y (b+3) := by
  have hd : ‖y-x‖ < 2 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨a,b,he⟩ := pair_dir (sub_ne_zero.mpr h.ne.symm) hd.le
  have hlt' : dist y x < 2 := by rwa [dist_comm]
  have e : y = x + dir a + dir b := by rw [add_assoc, ← he, add_sub_cancel]
  have e' : y = x + dir b + dir a := e.trans (add_right_comm ..)
  refine ⟨a,b,e, ?_, ?_, .inl (h.fires hlt _ ?_), .inl (h.fires hlt _ ?_),
    .inl (h.symm.fires hlt' _ ?_), .inl (h.symm.fires hlt' _ ?_)⟩
  · rintro rfl
    rw [he, ← two_smul ℝ, norm_smul, norm_dir] at hd
    norm_num at hd
  · rintro rfl
    exact h.ne (by rw [e]; simp)
  · simp [e, dist_eq_norm]
  · simp [e', dist_eq_norm]
  · simp [e', dist_eq_norm]
  · simp [e, dist_eq_norm]

end OAI.Geometry.PlaneColoring.Cover
