module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.FinalPalette
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Palette
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Dust

/-!
# Palette rules on the final carrier

Each site is either ordinary, thin (over a shape outside the corner
disks) or in a corner disk. Ordinary sites use live sets and always
have occurrences at their projection; all other sites only see special
edges. Tricolor palettes project to legal exposed triples on the ground.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post} {G : H.Surgery P} {δ : ℝ}

lemma legal_down [H.SignatureRules] {v} (hv : H.Crown v) {q q'}
    (h : H.Legal v q) (hs : q' ⊆ q) : H.Legal v q' :=
  hv.legal_iff.mpr ⟨hs.trans h.subset,fun h' => (hv.legal_iff.mp h).2 (h'.trans hs)⟩

lemma legal_card [H.SignatureRules] {v} (hv : H.Crown v) {q}
    (h : H.Legal v q) : q.card ≤ 3 := by
  have lt : q.card < (H.M v).card :=
    Finset.card_lt_card ⟨h.subset,fun h' => (hv.legal_iff.mp h).2 (hv.wide_subset.trans h')⟩
  rw [hv.card_four] at lt
  exact Nat.le_of_lt_succ lt

namespace ThinSite
variable {x : ℂ} {A : Set P.Token}

lemma no_tri (h : ThinSite G x A) {q : Palette} (hq : q.card = 3) :
    ¬P.HasColors A q := by
  intro ht
  have le : q.card ≤ 2 :=
    (Finset.card_le_card (hasColors_iff.mp ht)).trans (card_colors_le h.bound)
  omega

lemma no_three (h : ThinSite G x A) {s t u}
    (hs : s ∈ A) (ht : t ∈ A) (hu : u ∈ A)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) : False := by
  have lt : (2 : ℕ∞) < 3 := by decide
  exact lt.not_ge ((triple_ge hs ht hu hst hsu htu).trans h.bound)
end ThinSite

namespace Final

variable (F : Final G δ) {x y : ℂ} {s t u : P.Token}

def envelope : Set ℂ := F.radial.proj ⁻¹' F.middle.plain

def ordinary : Set ℂ := F.envelope \ F.radial.proj ⁻¹' corners H

lemma plain (hx : x ∈ F.ordinary) : PlainSite H P (F.proj x) (F.pal x) :=
  F.off hx.2 ▸ F.middle.ordinary hx.1 hx.2

lemma coarse_cases (hx : x ∉ F.ordinary) :
    ThinSite G (F.proj x) (F.pal x) ∨ F.radial.proj x ∈ corners H := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  rw [F.off h]
  exact F.middle.thin (fun h' => hx ⟨h',h⟩) h

lemma cases_site (x) :
    PlainSite H P (F.proj x) (F.pal x) ∨
    ThinSite G (F.proj x) (F.pal x) ∨ F.radial.proj x ∈ corners H :=
  (em (x ∈ F.ordinary)).imp F.plain F.coarse_cases

lemma fresh (hx : x ∈ F.ordinary) : ∀ᶠ y in 𝓝 x, InjOn P.color (F.pal y) := by
  filter_upwards [F.eventually_off hx.2,
    (F.radial.continuous.tendsto x).eventually (F.middle.fresh hx.1 hx.2)] with y hy hy'
  rwa [F.off hy]

lemma triple_center (hs : s ∈ F.pal x) (ht : t ∈ F.pal x) (hu : u ∈ F.pal x)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hc : P.Center s) : F.radial.proj x ∈ corners H := by
  rcases F.cases_site x with h | h | h
  · exact (G.center_not_occ hc (h.has_occ hs)).elim
  · exact (h.no_three hs ht hu hst hsu htu).elim
  · exact h

lemma card [H.SignatureRules] (x) : (F.pal x).encard ≤ 3 := by
  rcases F.cases_site x with h | h | h
  · exact h.bound
  · exact h.bound.trans (by decide)
  · rw [F.on_disk h rfl]
    refine (encard_image_le _ _).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast legal_card h.2 ((F.disk h).legal x)

lemma special [H.SignatureRules] (hx : x ∉ F.ordinary)
    (hs : s ∈ F.pal x) (ht : t ∈ F.pal x) (hne : s ≠ t) : G.Special s t := by
  rcases F.coarse_cases hx with h | h
  · exact h.special hs ht hne
  · rw [F.on_disk h rfl] at hs ht
    obtain ⟨a,ha,rfl⟩ := hs
    obtain ⟨b,hb,rfl⟩ := ht
    exact G.corner_special h.2 h.1 (legal_down h.2 ((F.disk h).legal x)
      (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))) hne

lemma aa [H.SignatureRules] (hs : s ∈ F.pal x) (ht : t ∈ F.pal x) (hu : u ∈ F.pal x)
    (hne : s ≠ t) (hst : P.color s = P.color t) (hsu : P.color s ≠ P.color u) :
    ∃ J, P.AA s t J ∧ P.color u ∈ J := by
  rcases F.cases_site x with h | h | h
  · exact (hne (P.occ_unique (h.has_occ hs) (h.has_occ ht) hst)).elim
  · exact (h.no_three hs ht hu hne (fun e => hsu (by rw [e]))
      (fun e => hsu (by rw [hst,e]))).elim
  · rw [F.on_disk h rfl] at hs ht hu
    obtain ⟨a,ha,rfl⟩ := hs
    obtain ⟨b,hb,rfl⟩ := ht
    obtain ⟨c,hc,rfl⟩ := hu
    exact G.corner_aa h.2 h.1 (legal_down h.2 ((F.disk h).legal x)
      (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))))
      hne hst hsu

def traces [H.SignatureRules] : Traces G F.proj F.pal where
  proper := F.proper
  closed := F.closed
  pos := fun _ _ => F.position
  ordinary := F.ordinary
  envelope := F.envelope
  sub := sdiff_subset
  closed_env := F.middle.closed_plain.preimage F.radial.continuous
  base := fun _ => F.plain
  fresh := fun _ => F.fresh
  special := fun _ hx _ _ => F.special hx
  not_crown := by
    intro x hx h
    refine ⟨hx,?_⟩
    intro hv
    rw [F.proj_disk hv rfl] at h
    exact h hv.2
  unique := by
    intro x y a b z hx hy e he hx' hy'
    rw [F.off hx.2] at hx'
    rw [F.off hy.2] at hy'
    exact F.radial.unique (F.middle.unique hx.1 hy.1 e he hx' hy') hx.2

variable [H.Knots] [H.Shapes]

lemma co_live (hfull : (P.exPal (F.proj x)).card = 4)
    (hs : s ∈ F.pal x) (ht : t ∈ F.pal x) (hd : dist y (F.proj x) = 1) :
    ¬P.raw y ⊆ {P.color s, P.color t} := by
  rcases F.cases_site x with h | h | h
  · rw [G.raw]
    exact (h.live (hasColors_pair hs ht)).2 y ((dist_comm _ _).trans hd)
  · exact (h.not_full hfull).elim
  · rw [F.proj_disk h rfl] at hfull
    exact (corner_not_full G h hfull).elim

lemma tri {q : Palette} (hq : q.card = 3) (hc : P.HasColors (F.pal x) q) :
    F.proj x ∈ H.ground ∧ H.Legal (F.proj x) q ∧ H.Exposed (F.proj x) q ∧
    (P.Tame → ∀ s ∈ F.pal x, P.Occ s (F.proj x)) := by
  rcases F.cases_site x with h | h | h
  · refine ⟨h.exterior, Or.inl (h.live hc), exposed_exterior h.exterior ?_,
      fun _ _ hs => h.has_occ hs⟩
    intro a ha
    obtain ⟨_,hs,rfl⟩ := hc _ ha
    exact G.exterior (h.has_occ hs)
  · exact (h.no_tri hq hc).elim
  · rw [F.on_disk h rfl] at hc ⊢
    rw [F.proj_disk h rfl]
    have hl := (F.disk h).legal x
    have e : q = ((F.disk h).pal x).image (P.color ∘ G.corner (F.radial.proj x)) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro a ha
        obtain ⟨_,⟨_,hb,rfl⟩,rfl⟩ := hc _ ha
        exact Finset.mem_image.mpr ⟨_,hb,rfl⟩
      · exact Finset.card_image_le.trans (hq ▸ legal_card h.2 hl)
    subst q
    obtain ⟨hl',ho⟩ := G.corner_tri h.2 h.1 hl hq
    refine ⟨h.1,hl',exposed_crown h.2 _,?_⟩
    rintro ht _ ⟨_,ha,rfl⟩
    exact ho ht _ ha

lemma tame_tri (ht : P.Tame) {q : Palette} (hq : q.card = 3)
    (hc : P.HasColors (F.pal x) q) :
    F.proj x ∈ P.Outside ∧ ∀ s ∈ F.pal x, P.Occ s (F.proj x) := by
  obtain ⟨hg,_,_,ho⟩ := F.tri hq hc
  exact ⟨G.outside ▸ hg,ho ht⟩

end Final
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
