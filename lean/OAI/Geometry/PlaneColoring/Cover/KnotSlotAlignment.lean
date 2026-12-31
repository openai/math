module

public import OAI.Geometry.PlaneColoring.Cover.Tag.KnotFormation

/-!
# Alignment of knots with slots

Every knot is in one of the two slots by the contacts and
connectedness. Its endpoints are N neighbors and therefore
must be the endpoints of this very slot.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open Pipes

variable {H : Cover} [H.Good] [H.HasParity] [H.SignatureRules]
  {x y : ℂ} {s : Score H}

namespace Knot
variable (k : H.Knot)

/-- A knot with both tips N ties (as all knots turn out to be). -/
abbrev GoodTips := ∀ b, H.NTie k.x (k.tip b)

theorem sample_tip (s : Score H) (b : Bool) :
    s.letter k.x (k.arc.ends b) (!b) = k.P := by
  apply s.letter_of_arc _ k.crown.narrow_card
  have h (t) (ht : t ∈ Ioo k.arc.start k.arc.stop) : k.P ⊆ H.M (k.x + ray t) :=
    k.covers ⟨_, Ioo_subset_Icc_self ht, rfl⟩
  cases b
  · filter_upwards [Ioo_mem_nhdsGT k.arc.lt] using h
  · filter_upwards [Ioo_mem_nhdsLT k.arc.lt] using h

theorem good_tips (v : Tag.Valid s H.wide) : k.GoodTips :=
  fun b => v.ntie_of_tip (a := k.arc.ends b) k.crown
    ⟨⟨_,k.sample_tip s b⟩,s.ne_of_crown (k.tips b)⟩

private theorem sample_body (s : Score H) {t : ℝ} (ht : t ∈ Ioo k.arc.start k.arc.stop) :
    ∀ b, s.letter k.x t b = k.P := by
  apply s.letters_of_arc k.crown.narrow_card
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact k.covers ⟨_, Ioo_subset_Icc_self hu, rfl⟩

private theorem body_exclude (s : Score H) (hy : y ∈ k.body) : ¬ H.Crown y := by
  obtain ⟨t,ht,rfl⟩ := hy
  have h := k.sample_body s ht
  exact fun hc => s.ne_of_crown (a := t) hc ((h false).trans (h true).symm)

theorem sample_on (s : Score H) {a : Ang} (hy : k.x + dir a ∈ k.trace) :
    ∃ b, s.letter k.x a b = k.P := by
  rcases k.arc.body_or_tip hy with ⟨t,ht,e⟩|⟨b,e⟩
  · have eq : (t : Ang) = a := dir_injective (add_left_cancel e)
    rw [← eq]
    exact ⟨_,k.sample_body s ht true⟩
  · have eq : a = k.arc.ends b := dir_injective (add_left_cancel e)
    rw [eq]
    exact ⟨_,k.sample_tip s b⟩

variable [H.TieRules]

private theorem model_of_subset (c : H.Seat k.x) (g : k.GoodTips)
    (h : k.trace ⊆ {y | y - k.x ∈ c.slot.ran}) : c.slot.Models k.arc := by
  apply c.slot.models_of_tips
  intro b
  obtain ⟨b',hp⟩ := c.pin (g b) (h (k.arc.tip_mem _ _))
  exact ⟨b',hp.at_tip.trans (add_sub_cancel_left ..)⟩

theorem alignment (c : H.Seat x) (hx : k.x = x) (g : k.GoodTips) :
    c.slot.Models k.arc ∨ c.flip.slot.Models k.arc := by
  subst x
  have cont : Continuous (fun y => y - k.x) := continuous_id.sub continuous_const
  let T := {y | y - k.x ∈ c.slot.ran}
  let U := {y | y - k.x ∈ c.flip.slot.ran}
  have hun : k.trace ⊆ T ∪ U := fun _ hy =>
    (c.slots (k.arc.dist_mem hy) (k.covers hy)).imp_right c.opposite.ran.mpr
  by_cases ht : k.trace ⊆ T
  · exact .inl (k.model_of_subset c g ht)
  right
  apply k.model_of_subset _ g
  intro y hy
  change y ∈ U
  apply (hun hy).resolve_left
  intro hy'
  obtain ⟨z,hz,hz'⟩ := not_subset.mp ht
  obtain ⟨_,_,hu,hv⟩ := isPreconnected_closed_iff.mp
    (k.arc.isConnected_trace k.x).isPreconnected T U
    (c.slot.closed.preimage cont) (c.flip.slot.closed.preimage cont)
    hun ⟨y,hy,hy'⟩ ⟨z,hz,(hun hz).resolve_left hz'⟩
  exact c.slot.not_neg hu (c.opposite.ran.mp hv)

theorem exists_model (g : k.GoodTips) : ∃ c : H.Seat k.x, c.slot.Models k.arc := by
  obtain ⟨c⟩ := k.crown.seated
  rcases k.alignment c rfl g with h|h <;> exact ⟨_,h⟩

end Knot

namespace Tag.Valid
variable [H.TieRules] (v : Valid s H.wide)
include v

theorem arcs : ArcRules H where
  exists_knot hx := by
    obtain ⟨t,ht⟩ := hx.narrow_blocker.letter
    obtain ⟨k,hk,_⟩ := v.form hx ht.eventually.frequently
    exact ⟨k,hk⟩
  read_narrow_iff hx := by
    refine ⟨v.form hx,?_⟩
    rename_i t
    rintro ⟨k,rfl,hm⟩
    obtain ⟨b,hb⟩ := k.sample_on s (a := t) hm
    unfold Knot.P at hb
    rw [← hb]
    exact s.frequently_letter _ _ _
  body_not_crown k := k.body_exclude s
  arc_eq_antipode k l he ne := by
    obtain ⟨c,hc⟩ := l.exists_model (l.good_tips v)
    rcases k.alignment c he (k.good_tips v) with h|h
    · exact (ne (Knot.ext he (h.unique hc))).elim
    · exact h.unique (c.opposite.models hc)
  ntie_tip k := k.good_tips v

  exists_tip {x y} nt := by
    obtain ⟨t,rfl⟩ := exists_add_ray_eq nt.dist_eq
    obtain ⟨b,hb⟩ := (v.of_ntie nt (a := t) rfl).t.1
    have hr := s.frequently_letter x t b
    rw [hb] at hr
    obtain ⟨k,hk,hm⟩ := v.form nt.leftC hr
    obtain ⟨c,hc⟩ := (k.arc.body_or_tip hm).resolve_left
      (fun h => k.body_exclude s h nt.rightC)
    exact ⟨k,c,hk,hc.symm⟩

/-- At a noncrown, legal means live; at a crown the shaft case is illegal. -/
theorem arc_rule (hx : H.Crown x) (hd : dist x y = 1)
    (hl : H.Legal y (H.narrow x)) :
    ∃ k : H.Knot, k.x = x ∧ y ∈ k.trace := by
  by_cases hy : H.Crown y
  · let := v.arcs
    rcases CTie.narrow_cases ⟨hx,hy,hd⟩ hl.subset with n|c
    · obtain ⟨k,b,rfl,rfl⟩ := n.exists_tip
      exact ⟨k,rfl,k.arc.tip_mem ..⟩
    · exact ((hy.legal_iff.mp hl).2 c.match_eq.ge).elim
  · obtain ⟨t,rfl⟩ := exists_add_ray_eq hd
    have hb := (v.at_noncrown hx hy
      (hl.resolve_right (fun h => hy h.1))).self_of_nhds false
    have hr := s.frequently_letter x t false
    rw [hb] at hr
    exact v.form hx hr

end Tag.Valid
end OAI.Geometry.PlaneColoring.Cover
