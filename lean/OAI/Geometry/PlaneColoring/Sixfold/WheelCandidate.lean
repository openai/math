module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelWorld
import OAI.Geometry.PlaneColoring.Cover.WordsResidual
import OAI.Geometry.PlaneColoring.Cover.LiveGraphConnectivity
import OAI.Geometry.PlaneColoring.Cover.FourfoldDust
import OAI.Geometry.PlaneColoring.Cover.BeamTransversal

/-!
# Producing a World; word restrictions
-/

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open Words

private lemma choose_subletter (H : Cover) (x : ℂ) (p : Palette) :
    ∃ q, H.Letter x p → q ⊆ p ∧ IsMin H x q := by
  classical
  by_cases hp : H.Letter x p
  · let s : Finset Palette := Finset.univ.filter (fun r => H.Letter x r ∧ r ⊆ p)
    obtain ⟨q,hq,h⟩ := s.exists_min_image Finset.card ⟨p, by simp [s, hp]⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq h
    exact ⟨q, fun _ => ⟨hq.2, hq.1, fun r hr hsub =>
      Finset.eq_of_subset_of_card_le hsub (h r ⟨hr, hsub.trans hq.2⟩)⟩⟩
  · exact ⟨p, fun h => (hp h).elim⟩

theorem of_no_world (h : World → False)
    (H : Cover) [H.Good] (x : ℂ) : (H.M x).card ≤ 5 := by
  by_contra! large
  have full : H.M x = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) large
  choose proj law using choose_subletter H x
  exact h { H := H, x := x, full := full, proj := proj, law := law }

namespace World

variable (W : World) {p q : Palette} {w : Word}

lemma blocker (hp : W.H.Letter W.x p) : W.H.Blocker W.x p :=
  hp.singleton_or_blocker.resolve_left (by simp [W.full])

lemma hard : W.H.Hard W.x :=
  (W.H.exists_blocker (by rw [W.full]; decide)).choose_spec.hard

lemma letter_at (hw : w ∈ W.actual) (k) : w k ∈ W.letters := ⟨w, hw, k, rfl⟩

lemma proj_min (hp : IsMin W.H W.x p) : W.proj p = p :=
  hp.2 _ (W.law p hp.1).2.1 (W.law p hp.1).1

lemma mem_letters : p ∈ W.letters ↔ IsMin W.H W.x p := by
  constructor
  · rintro ⟨w,⟨θ,v,hv,rfl⟩,k,rfl⟩
    exact (W.law _ (Cover.plot_letter hv k)).2
  · intro hp
    obtain ⟨θ,v,hv,rfl⟩ := hp.1.exists_plot
    exact ⟨W.project v, ⟨θ,v,hv,rfl⟩, 0, W.proj_min hp⟩

lemma letter_size (hp : p ∈ W.letters) : 2 ≤ p.card ∧ p.card ≤ 3 := by
  have hb := W.blocker (W.mem_letters.mp hp).1
  exact ⟨hb.card_ge, hb.card_le⟩

lemma letter_antichain (hp : p ∈ W.letters) (hq : q ∈ W.letters)
    (sub : p ⊆ q) : p = q :=
  (W.mem_letters.mp hq).2 _ (W.mem_letters.mp hp).1 sub

lemma letter_not_union (hp : p ∈ W.letters) (hq : q ∈ W.letters) :
    p ∪ q ≠ Finset.univ :=
  (W.mem_letters.mp hp).1.not_union (W.mem_letters.mp hq).1

lemma adjacent (hw : w ∈ W.actual) (k) : Disjoint (w k) (w (k+1)) := by
  obtain ⟨θ,v,hv,rfl⟩ := hw
  have sub j := (W.law _ (Cover.plot_letter hv j)).1
  exact Finset.disjoint_of_subset_left (sub k)
    (Finset.disjoint_of_subset_right (sub _) (Cover.plot_adjacent hv k))

lemma rho_ne (hw : w ∈ W.actual) : rho 1 w ≠ w := by
  have hd := W.adjacent hw 0
  have hn := (W.letter_size (W.letter_at hw 0)).1
  intro e
  rw [← rho_apply 1 w 0, e] at hd
  rw [Finset.disjoint_self_iff_empty] at hd
  simp [hd] at hn

lemma opposite (hw : w ∈ W.actual) (k) : (w k ∪ w (k+3)).card ≤ 4 := by
  obtain ⟨θ,v,hv,rfl⟩ := hw
  have sub j := (W.law _ (Cover.plot_letter hv j)).1
  refine le_trans (Finset.card_le_card (Finset.union_subset_union (sub k) (sub _))) ?_
  have hk := (Cover.plot_residual hv W.hard k).1
  rw [W.full, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    show (Finset.univ : Palette).card = 6 from rfl] at hk
  omega

/-- The set of g-neighbors misses at least two besides the color itself. -/
lemma live_degree (a : Color) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a,b} : Palette) ∉ W.letters ∧ ({a,c} : Palette) ∉ W.letters := by
  obtain ⟨b,c,h1,h2,h3,hb,hc⟩ := W.H.live_degree (x := W.x) (a := a)
    (by rw [W.full]; decide) (by simp [W.full])
  exact ⟨b,c,h1,h2,h3,fun h => (W.mem_letters.mp h).1.not_live hb,
    fun h => (W.mem_letters.mp h).1.not_live hc⟩

lemma degree (a : Color) (p : Palette) (hp : ∀ d ∈ p, ({a,d} : Palette) ∈ W.letters) :
    p.card ≤ 3 := by
  obtain ⟨b,c,h1,h2,h3,hb,hc⟩ := W.live_degree a
  have sub : p ⊆ ({a,b,c} : Palette)ᶜ := by
    intro d hd
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · simpa using (W.letter_size (hp _ hd)).1
    · exact hb (hp _ hd)
    · exact hc (hp _ hd)
  refine (Finset.card_le_card sub).trans ?_
  simp [Finset.card_compl, h1,h2,h3, show Fintype.card Color = 6 from rfl]

lemma actual_nonempty : W.actual.Nonempty := by
  obtain ⟨θ,v,hv⟩ := W.plot.dense.nonempty
  exact ⟨v, θ, hv⟩

lemma actual_ord (hw : w ∈ W.actual) : ∃ θ, W.ord θ ∧ W.plot θ w := by
  obtain ⟨_,v,hv,rfl⟩ := hw
  obtain ⟨θ,ho,hv⟩ := W.H.plot_exists_ordinary W.x hv
  exact ⟨θ,ho,v,hv,rfl⟩

lemma eventually_ord (θ t) : ∀ᶠ y in germ θ t, W.ord y :=
  W.H.eventually_ordinary_germ W.x θ t
