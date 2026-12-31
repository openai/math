module

public import OAI.Geometry.PlaneColoring.Pipes.Sample.KnotsSwitch
public import OAI.Geometry.PlaneColoring.Cover.Tag.CrownTagging

/-!
# Arc rule at noncrowns

If the tag at a crown is valid, its complementary diagonal, when
live at a noncrown neighbor, occurs on a whole arc near that neighbor.
The proof uses the fourfold splitting analysis and interpolation.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x : ℂ} {p q k : Palette} {t : ℝ}

theorem no_arc_color (hp : H.Letter (x+ray t) p)
    {a : Color} (ha : a ∈ p) : ¬ (∀ᶠ u in 𝓝 t, a ∈ H.M (x+ray u)) := by
  intro h
  obtain ⟨v,hv⟩ := hp
  have few : ∀ᶠ u in 𝓝 v, x + ray t + ray u ∈ ({x,x+(2:ℝ) • ray t} : Set ℂ) := by
    filter_upwards [hv.eventually] with u hu
    rw [mem_insert_iff,mem_singleton_iff]
    exact H.arc_radial h (hu.eq.symm ▸ ha) (dist_add_ray _ _)
  suffices ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] v, x + ray t + ray u ≠ z by
    obtain ⟨_,h,ne,ne'⟩ := ((few.filter_mono nhdsWithin_le_nhds).and
      ((this x).and (this (x+(2:ℝ) • ray t)))).exists
    rw [mem_insert_iff,mem_singleton_iff] at h
    exact h.elim ne ne'

  intro z
  by_cases hz : x + ray t + ray v = z
  · subst z
    filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v (by norm_num : (0:ℝ)<6))]
      with u (hu : u ≠ v) hd he
    exact hu (ray_inj hd (add_left_cancel he))
  · exact (continuous_const.add continuous_ray).continuousWithinAt.eventually
      (eventually_ne_nhds hz)

private theorem union_letter {l r : Palette} (hl : H.Letter x l) (hr : H.Letter x r)
    (ne : l ≠ r) (hc : q.card = 2) (hlq : l ⊆ q) (hrq : r ⊆ q) :
    l ∪ r = q := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset hlq hrq)
  by_contra! h
  rw [hc] at h
  have le : (l ∪ r).card ≤ 1 := by omega
  exact ne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (le.trans (Finset.card_pos.mpr hl.nonempty))).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (le.trans (Finset.card_pos.mpr hr.nonempty))).symm)

variable [H.Good] [H.HasParity]

theorem no_crown_near (hx : ¬H.Crown x) : ∀ᶠ y in 𝓝 x, ¬H.Crown y := by
  have hc := (Crown.finite H (isCompact_closedBall x 1)).isClosed
  filter_upwards [hc.isOpen_compl.eventually_mem (show x ∈ _ from fun h => hx h.1),
    Metric.closedBall_mem_nhds x zero_lt_one] with y hn hb hy
  exact hn ⟨hy,hb⟩

omit [H.HasParity] in
/-- If both blocker colors occur sufficiently close, the whole
fourfold palette is present and the pair remains a blocker. -/
theorem Split.blocker_near (s : H.Split x k p) :
    ∀ᶠ y in 𝓝 x, p ⊆ H.M y → H.Blocker y p ∧ H.M y = H.M x := by
  have hn : ∀ᶠ y in 𝓝 x, ¬ H.Live y p :=
    (H.isClosed_live p).isOpen_compl.eventually_mem s.blocker.not_live
  filter_upwards [hn,H.eventually_M_subset x] with y h hs hy
  have bl : H.Blocker y p :=
    not_not.mp (mt (live_iff_of_card_two s.cardP hy).mpr h)
  exact ⟨bl,Finset.eq_of_subset_of_card_le hs (by
    rw [s.four]
    simpa [s.cardP] using bl.two_more)⟩

namespace Tag

open Pipes

variable {s : Score H}

private theorem not_all_miss
    (sx : H.Split x k p) (hx : H.Crown x)
    (sy : H.Split (x+ray t) k q)
    (hn : ∀ᶠ u in 𝓝 t, k ⊆ H.M (x + ray u) → ¬ s.active x (u : ℝ))
    (hm : ∀ᶠ u : ℝ in 𝓝 t, ∀ b, s.letter x u b ≠ k) : False := by
  have tend : Tendsto (fun u => x+ray u) (𝓝 t) (𝓝 (x+ray t)) :=
    (continuous_const.add continuous_ray).continuousAt

  have sub : ∀ᶠ u : ℝ in 𝓝 t, ∀ b, s.letter x u b ⊆ q := by
    filter_upwards [hm,tend.eventually (H.eventually_M_subset _)] with u hu hs b
    rw [← sy.eqP]
    exact Finset.subset_sdiff.mpr
      ⟨(s.letter_subset ..).trans hs,
        (sx.letter_disjoint (s.letter_mem ..) (hu b)).symm⟩
  have same : ∀ᶠ u : ℝ in 𝓝 t, s.letter x u false = s.letter x u true := by
    filter_upwards [sub,tend.eventually sy.blocker_near,hn] with u h hp hn
    by_contra ne
    have eq := union_letter (s.letter_mem ..) (s.letter_mem ..) ne sy.cardP (h _) (h _)
    obtain ⟨bl,eqM⟩ := hp (by
      rw [← eq]; exact Finset.union_subset (s.letter_subset ..) (s.letter_subset ..))
    exact hn (eqM.symm ▸ sy.subK) (.inl ⟨hx,ne,.inr (eq.symm ▸ bl)⟩)
  obtain ⟨a,ha⟩ := (s.letter_mem x (t : Ang) false).nonempty
  apply no_arc_color sy.blocker.letter (sub.self_of_nhds false ha)
  filter_upwards [s.locally_constant (fun p => p) same] with u hu
  exact s.letter_subset x u false ((hu false).symm ▸ ha)

omit [H.Good] [H.HasParity] in
theorem Tip.subset {a : Ang} (tip : Tip s x p a) :
    other H x p ⊆ H.M (x + dir a) := by
  obtain ⟨b,hb⟩ := tip.1
  rw [← hb]
  exact s.letter_subset ..

omit [H.Good] [H.HasParity] in
theorem not_tip_switch {a : Ang} (h : ¬Tip s x p a) :
    (s.letter x a false = other H x p) = (s.letter x a true = other H x p) := by
  by_cases eq : s.letter x a false = s.letter x a true
  · rw [eq]
  · exact propext (iff_of_false (fun h' => h ⟨⟨false,h'⟩,eq⟩) (fun h' => h ⟨⟨true,h'⟩,eq⟩))

namespace Valid
variable {w : ℂ → Palette} (v : Valid s w)
include v

omit [H.Good] [H.HasParity] in
theorem four_eq (hx : H.Crown x) : (H.M x).card = 4 := by
  rcases hx with h|h
  · exact h.1
  · have := v.four x; omega

theorem split (hx : H.Crown x) : H.Split x (other H x (w x)) (w x) :=
  (v.node x hx).block.split (v.four_eq hx)

theorem tip_active {a : Ang} (hx : H.Crown x) (tip : Tip s x (w x) a) :
    s.active x a := by
  obtain ⟨b,hb⟩ := tip.1
  exact .inl ⟨hx,tip.2,.inl ⟨b,hb.symm ▸ (v.split hx).crown_iff.mp hx⟩⟩

theorem at_noncrown (hx : H.Crown x) (hy : ¬H.Crown (x + ray t))
    (hk : H.Live (x + ray t) (other H x (w x))) :
    ∀ᶠ u : ℝ in 𝓝 t, ∀ b, s.letter x u b = other H x (w x) := by
  let k := other H x (w x)
  have sx := v.split hx
  have tend : Tendsto (fun u => x+ray u) (𝓝 t) (𝓝 (x+ray t)) :=
    (continuous_const.add continuous_ray).continuousAt
  -- An active tie sharing k would produce a crown. This excludes all
  -- narrow switches; the stronger assertion is for not_all_miss.
  have hn : ∀ᶠ u : ℝ in 𝓝 t, k ⊆ H.M (x + ray u) → ¬ s.active x u :=
    (tend.eventually (no_crown_near hy)).mono fun u h hs ha =>
      h ((v.node x hx).to_crown u ha hs)
  have same := s.locally_constant (x := x) (fun p => p = k)
    (hn.mono (fun _ hn => not_tip_switch (fun tip =>
      hn tip.subset (v.tip_active hx tip))))
  by_cases h : s.letter x t false = k
  · exact same.mono fun u hu b => (hu b).mpr h
  exfalso
  have hm : ∀ᶠ u : ℝ in 𝓝 t, ∀ b, s.letter x u b ≠ k :=
    same.mono fun u hu b => mt (hu b).mp h
  have nf : ∀ᶠ u in 𝓝 t, ¬H.Reading x u k :=
    hm.mono fun u hu hr => hu false (s.letter_reading _ hr)
  rcases lt_or_eq_of_le (v.four (x+ray t)) with lt|eq
  · exact sx.arcs_small (by omega) hk.subset nf

  · obtain ⟨_,sy⟩ := hk.split sx.cardK eq (fun he => sx.arcs he nf)
    exact not_all_miss sx hx sy hn hm

end Valid
end Tag
end OAI.Geometry.PlaneColoring.Cover
