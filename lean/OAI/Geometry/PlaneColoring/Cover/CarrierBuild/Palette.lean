module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Middle

/-! Counting colors of palettes. -/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post} (G : H.Surgery P)
  {s : Set P.Token} {I J : Palette}

def colors (P : Post) (s : Set P.Token) : Palette :=
  (toFinite (P.color '' s)).toFinset

lemma coe_colors (P : Post) (s : Set P.Token) : (colors P s : Set Color) = P.color '' s :=
  Finite.coe_toFinset _

lemma mem_colors {a} : a ∈ colors P s ↔ ∃ t ∈ s, P.color t = a :=
  Finite.mem_toFinset _

lemma hasColors_iff : P.HasColors s I ↔ I ⊆ colors P s := by
  simp [Post.HasColors,Finset.subset_iff,mem_colors]

lemma card_colors_le {n : ℕ} (h : s.encard ≤ n) : (colors P s).card ≤ n := by
  have : ((colors P s).card : ℕ∞) ≤ n := by
    rw [← encard_coe_eq_coe_finsetCard, coe_colors]
    exact (encard_image_le _ _).trans h
  exact_mod_cast this

lemma encard_of_inj (hi : InjOn P.color s) : s.encard = (colors P s).card := by
  rw [← encard_coe_eq_coe_finsetCard, coe_colors, hi.encard_image]

lemma pair_le {α : Type*} (a b : α) : ({a,b} : Set α).encard ≤ 2 := by
  have := encard_insert_le ({b} : Set α) a
  rw [encard_singleton] at this
  exact this

lemma triple_ge {α : Type*} {T : Set α} {a b c}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ T.encard := by
  have := encard_le_encard (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
  rw [encard_insert_of_notMem (by simpa using And.intro hab hac),encard_pair hbc] at this
  exact this

include G

lemma shape_not_full [H.Shapes] {S : Shape H} {x} (hx : x ∈ S.K) :
    (P.exPal x).card ≠ 4 := by
  intro h
  have he := Finset.eq_of_subset_of_card_le (P.exPal_subset x) (by rw [h]; exact P.raw_card x)
  rw [G.raw] at he
  have ext (a) (ha : a ∈ P.exPal x) : H.Exterior x a := by
    obtain ⟨t,ht,rfl⟩ := P.mem_exPal.mp ha
    exact G.exterior ht
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (P.exPal x).card by omega)
  have hg := (ext a ha).ground
  have hc : S.center ∈ P.exPal x := he.symm ▸ ground_center hg hx
  exact (ext _ hc).ne S (kept_of_ground hg hx) hx rfl

lemma corner_not_full [H.Shapes] [H.Knots] {x} (hx : x ∈ corners H) :
    (P.exPal x).card ≠ 4 := by
  obtain ⟨S,_,h⟩ := corner_shape hx
  exact shape_not_full G h

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
