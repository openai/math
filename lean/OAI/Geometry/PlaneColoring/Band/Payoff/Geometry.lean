module

public import OAI.Geometry.PlaneColoring.Band.Payoff.Obstructions
public import OAI.Geometry.PlaneColoring.Cover.Tag.CrownTagging
public import OAI.Geometry.PlaneColoring.Book.View.PaletteReadings
public import OAI.Geometry.PlaneColoring.Cover.StraddleRule
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Payoff tests: geometry

Reading masks, markers, tips and gaps to interpret the local tests.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Payoff
open Pipes Book SIMD
open Cover

variable {H : Cover} {s : Score H}

section Gap

variable (v : View s) {x : ℂ} {a b : Ang}

private theorem chord :
    ∃ t : ℝ, b = a+t ∧
      (dist (x + dir a) (x + dir b) = 1 ↔ |t| = 1) ∧
      (dist (x + dir a) (x + dir b) < 1 ↔ |t| < 1) := by
  let : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, a = u := ⟨AddCircle.equivIco _ 0 a, by rw [AddCircle.coe_equivIco]⟩
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, |t| ≤ 3 ∧ b = (u : Ang)+t := by
    refine ⟨AddCircle.equivIco _ (-3) (b-(u:Ang)), ?_, ?_⟩
    · have h := (AddCircle.equivIco _ (-3) (b-(u:Ang))).prop
      refine abs_le.mpr ⟨h.1, le_trans h.2.le ?_⟩
      norm_num
    · rw [AddCircle.coe_equivIco, add_sub_cancel]
  refine ⟨t,e,?_⟩
  have et : |u - (u + t)| = |t| := by simp
  rw [e, ← AddCircle.coe_add, dist_add_left, dir_coe, dir_coe,
    dist_ray_eq_one (et.le.trans ht), dist_ray_lt_one (et.le.trans ht), et]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem gap_unit (h : dist (x + dir a) (x + dir b) = 1) :
    v.gap a b = 2 ∨ v.gap a b = 10 := by
  obtain ⟨t,rfl,h₁,_⟩ := chord (a := a) (b := b) (x := x)
  rw [View.gap, Pipes.gap_add_coe]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h₁.mp h) with rfl|rfl <;>
    norm_num <;> unfold Frame.sgn <;> split <;> decide

end Gap

variable {v : View s} (hv : v.ty = 0) {a : Ang}

include hv

lemma vpal : v.pal 15 = H.M v.x := by
  simpa only [hv, show (0:Ty).pal = 15 from rfl] using v.pal_ty

lemma vcrown : H.Crown v.x :=
  v.crown.mp (hv ▸ (by decide : (0:Ty).crown))

lemma vnarrow (b : Bias) :
    v.pal b.nar = Tag.other H v.x (v.pal b.wide) := by
  rw [Bias.nar, v.pal_and, v.pal_not, vpal hv, Tag.other, Finset.sdiff_eq_inter_compl]

lemma vblocker [H.Good] [H.HasParity] (b : Bias) :
    H.Blocker v.x (v.pal b.wide) := by
  have card : (v.pal b.wide).card = 2 := by
    rw [v.pal_card,Bias.wide]; split <;> decide
  have ss : v.pal b.wide ⊆ H.M v.x := by
    rw [← vpal hv, v.pal_subset, Bias.wide]; split <;> decide
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp card
  rw [e, (v.d hv).blocker_iff ne (ss (by simp [e])) (ss (by simp [e]))]
  let S := s.sectors v.x (vcrown hv)
  rw [S.edge_iff,← e]
  rintro ⟨n,h⟩
  have m : s.next v.x (S.color n) (S.color (n+1)) := ⟨_,n,rfl,rfl⟩
  rw [v.next_rel,hv] at m
  have hn : S.color n ∈ v.pal b.wide := by simp [h]
  have hn' : S.color (n+1) ∈ v.pal b.wide := by simp [h]
  have test : ∀ i j : Color, b.wide.getLsbD i.val → b.wide.getLsbD j.val →
      ¬(0:Ty).sig.next i j := by
    unfold Ty.sig Bias.wide; cases b.flip <;> decide
  split at m
  · exact test _ _ (v.mem_pal.mp hn') (v.mem_pal.mp hn) m
  · exact test _ _ (v.mem_pal.mp hn) (v.mem_pal.mp hn') m

lemma vouter {i : Color} (hi : i ∉ H.M v.x) :
    ∃ x, i ∈ v.pal (outer x) := by
  rw [← vpal hv, v.mem_pal] at hi
  simp only [v.mem_pal]
  have test : ∀ j : Color, ¬(15:Mask).getLsbD j.val → ∃ x, (outer x).getLsbD j.val := by decide
  exact test _ hi

variable [Census s]

lemma vtip (b : Bias) :
    tip (v.pipe a) b.nar ↔ Tag.Tip s v.x (v.pal b.wide) a := by
  have d (x : Bool) :
      ((v.pipe a).letter x = b.nar) ↔ s.letter v.x a (v.f.frame.side x) = v.pal b.nar := by
    rw [← v.pal_injective.eq_iff, v.pal_letter]
  change (((v.pipe a).letter false = _ ∨ (v.pipe a).letter true = _) ∧
    (v.pipe a).letter false ≠ (v.pipe a).letter true) ↔ _
  rw [d,d, vnarrow hv, Ne, ← v.pal_injective.eq_iff, v.pal_letter,v.pal_letter]
  unfold Frame.side Tag.Tip
  cases v.f.frame.rev <;> simp [or_comm,eq_comm]

omit hv in
lemma vheat (h : s.active v.x a) :
    ((v.pipe a).heat false ∨ (v.pipe a).heat true) ↔ ∃ b, s.heat v.x a b := by
  rw [v.pipe_heat,v.pipe_heat]
  unfold Frame.side
  cases v.f.frame.rev <;> simp [h,or_comm]

variable [H.Good] [H.HasParity]

lemma vhit [Sound] {i : Color} {x : Bool} {b : Bias}
    (hi : i ∈ v.pal (outer x)) (hit : Hit b (v.pipe a) x) :
    s.active v.x a ∧ H.M v.x ∩ H.M (v.x+dir a) = v.pal b.wide ∧
    i ∈ H.M (v.x+dir a) ∧
    (¬H.Crown (v.x+dir a) → H.Live (v.x+dir a) (insert i (v.pal b.wide))) := by
  obtain ⟨ha,he,ss,c⟩ := hit
  have he' : H.M v.x ∩ H.M (v.x+dir a) = v.pal b.wide := by
    rw [← vpal hv,← v.pal_pipe a ha,← v.pal_and, he]
  have hi' : i ∈ H.M (v.x+dir a) :=
    v.pal_pipe a ha ▸ v.pal_subset.mpr ss hi
  refine ⟨(v.pipe_on a).mp ha,he',hi',?_⟩
  intro hn
  have c' : (maskCount _).toNat < 2 := BitVec.ult_iff_lt.mp c
  rw [← v.pal_card,v.pal_and,v.pal_or,← v.pal_next a ha,
    ← v.ty_next a ha, (v.next a ha).pal_mark] at c'
  apply (H.live_iff (Finset.insert_subset hi' (he' ▸ Finset.inter_subset_right))).mpr
  intro q hq sq
  apply (not_le.mpr c')
  rw [← hq.card]
  apply Finset.card_le_card
  classical
  exact Finset.subset_inter (sq.trans <| Finset.insert_subset
    (Finset.mem_union_right _ hi) Finset.subset_union_left) fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j,hn,q,hq,hj⟩

end OAI.Geometry.PlaneColoring.Band.Payoff
