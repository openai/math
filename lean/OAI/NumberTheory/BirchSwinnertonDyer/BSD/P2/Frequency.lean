module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Boxes and anchor poles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Classical

namespace BSD.P2

variable {F : Level}

lemma Sector.pole_nonneg (s : Sector) : 0 ≤ s.pole := by
  cases s
  · exact Pole.atBase_nonneg _
  · exact Cell.pole_nonneg _

@[simp] lemma Sector.isPin_pole (s : Sector) : s.pole.IsPin := by
  cases s <;> simp [Sector.pole]

lemma Route.atLevel_target (a : Route) (h : a.tint.Good F) : a.target.pole.AtLevel F := by
  cases a
  · exact Pole.atLevel_atBase _ _
  · exact (Cell.atLevel _).mono h

namespace FreqBox

variable (B : FreqBox)

lemma strip_eq : B.strip = Pole.band B.x B.y := by
  apply Pole.ofFun_eq
  rintro (x|z)
  · simp
  · simp [Pole.band_inr, Set.indicator, band]

lemma atLevel_pole {t : Tint} (ht : t.Good F) : (B.pole t).AtLevel F := by
  cases t with
  | all =>
    simp only [pole, strip_eq]
    exact (Pole.atLevel_band ..).smul _
  | single L g => exact ((B.cell L g).atLevel.mono ht).smul _

@[simp] lemma pole_inl (t : Tint) (x) : B.pole t (.inl x) = 0 := by
  cases t <;> simp [pole, strip_eq]

@[simp] lemma isAnchor_pole (t) : (B.pole t).IsAnchor := B.pole_inl t

lemma pole_inr (t : Tint) (z) :
    B.pole t (.inr z) = if z.t ∈ B.band ∧ z.g ∈ t.colors then B.h else 0 := by
  cases t with
  | all => simp [pole, strip_eq, Pole.band_inr, band, Tint.colors]
  | single L g =>
    simp [pole, TimeCell.pole_inr, TimeCell.mem_set, cell, band, Tint.colors]

lemma pole_all_inr (z) :
    B.pole .all (.inr z) = if z.t ∈ B.band then B.h else 0 := by simp [pole_inr, Tint.colors]

lemma pole_single_inr (F : Level) (g : F.G) (z) :
    B.pole (.single F g) (.inr z) = if z.t ∈ B.band ∧ F.res z.g = g then B.h else 0 := by
  simp [pole_inr, Tint.colors]

lemma pole_nonneg (t : Tint) : 0 ≤ B.pole t := by
  rintro (x|z)
  · simp
  · rw [pole_inr]
    split
    · exact B.pos.le
    · exact le_rfl

lemma width_pole_all : (B.pole .all).width = B.μ := by
  simp only [pole, strip_eq, Pole.width_smul, Pole.width_band,
    posPart_eq_self.mpr (sub_nonneg.mpr B.xy.le)]
  rfl

lemma width_pole_single (F : Level) (g : F.G) :
    (B.pole (.single F g)).width = B.μ / F.degree := by
  simp [pole, TimeCell.mass, TimeCell.dur, cell, μ, len, mul_div_assoc]

lemma width_pole (t : Tint) : (B.pole t).width = B.μ / t.deg := by
  cases t
  · simp [width_pole_all, Tint.deg]
  · exact B.width_pole_single ..

lemma width_pole_pos (t : Tint) : 0 < (B.pole t).width := by
  rw [width_pole]
  exact div_pos B.μ_pos t.cast_deg_pos

variable {B} {C : FreqBox} {t u : Tint}

lemma pole_le (h : B ≤ C) (htu : t.colors ⊆ u.colors) : B.pole t ≤ C.pole u := by
  rintro (x|z)
  · simp
  rw [pole_inr]
  split
  · rename_i hz
    rw [pole_inr, _root_.ite_eq_left ⟨h.1 hz.1, htu hz.2⟩]
    exact h.2
  · exact C.pole_nonneg u _

lemma pole_mono (h : B ≤ C) (t : Tint) : B.pole t ≤ C.pole t := pole_le h Set.Subset.rfl

lemma pole_le_all (B : FreqBox) (t : Tint) : B.pole t ≤ B.pole .all :=
  pole_le le_rfl (Set.subset_univ _)

lemma pole_le_iff : B.pole t ≤ C.pole u ↔ B ≤ C ∧ t.colors ⊆ u.colors := by
  refine ⟨fun h => ?_, fun h => pole_le h.1 h.2⟩
  have aux {a g} (ha : a ∈ B.band) (hg : g ∈ t.colors) :
      (a ∈ C.band ∧ g ∈ u.colors) ∧ B.h ≤ C.h := by
    have h' := h (.inr ⟨a,g⟩)
    rw [pole_inr, _root_.ite_eq_left ⟨ha,hg⟩, pole_inr] at h'
    split at h'
    · exact ⟨‹_ ∧ _›, h'⟩
    · exact False.elim (B.pos.not_ge h')
  obtain ⟨_,ha⟩ := B.band_nonempty
  obtain ⟨_,hg⟩ := t.colors_nonempty
  exact ⟨⟨fun _ h => (aux h hg).1.1, (aux ha hg).2⟩, fun _ h => (aux ha h).1.2⟩

lemma smul_pole (B : FreqBox) (t : Tint) {a : ℝ} (h : 0 < a) :
    a • B.pole t = (B.resize _ (mul_pos h B.pos)).pole t := by
  ext (x|z)
  · simp
  · simp [pole_inr]

namespace Tile

variable (i j : Tile F)

lemma pole_nonneg : 0 ≤ i.pole := i.slot.pole_nonneg _

lemma width_pole : i.pole.width = i.slot.μ / F.degree := i.slot.width_pole_single ..

lemma atLevel_pole : i.pole.AtLevel F := i.slot.atLevel_pole (le_refl F)

lemma isAnchor_pole : i.pole.IsAnchor := i.slot.isAnchor_pole _

def cell : Cell := .time (i.slot.cell F i.g)

lemma pole_eq : i.pole = i.slot.h • i.cell.pole := rfl

lemma pole_le_iff : i.pole ≤ j.pole ↔ i ≤ j := by
  rw [pole, pole, FreqBox.pole_le_iff]
  constructor
  · rintro ⟨h,hg⟩
    refine ⟨?_, h⟩
    obtain ⟨z,hz⟩ := F.surjective_res i.g
    exact hz.symm.trans (hg (a := z) hz)
  · rintro ⟨he,h⟩
    rw [he]
    exact ⟨h, Set.Subset.rfl⟩

lemma apart_iff : i.Apart j ↔ Disjoint i.cell.set j.cell.set := by
  constructor
  · intro ha
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    obtain rfl := Sum.inr.inj he
    exact Set.disjoint_left.mp (ha (hz.2.symm.trans hw.2)) hz.1 hw.1
  · intro hd he
    refine Set.disjoint_left.mpr ?_
    intro t hit hjt
    obtain ⟨z,hz⟩ := F.surjective_res i.g
    have bad : Sum.inr ⟨t,z⟩ ∈ i.cell.set → Sum.inr ⟨t,z⟩ ∉ j.cell.set :=
      fun hi => Set.disjoint_left.mp hd hi
    apply bad
    · exact ⟨⟨t,z⟩, ⟨hit,hz⟩, rfl⟩
    · exact ⟨⟨t,z⟩, ⟨hjt,hz.trans he⟩, rfl⟩

lemma pole_zero {x} (hx : x ∉ i.cell.set) : i.pole x = 0 := by simp [pole_eq, hx]

end Tile

namespace Tiling

variable {s : Finset (Tile F)} {P : Pole} (h : Tiling s P)

include h

lemma tile_le {i : Tile F} (hi : i ∈ s) : i.pole ≤ P := by
  rw [h.eq_sum]
  exact Finset.single_le_sum (fun j _ => j.pole_nonneg) hi

lemma nonempty (hne : P ≠ 0) : s.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hs => hne (by rw [h.eq_sum, hs]; simp)

lemma atLevel : P.AtLevel F := by
  rw [h.eq_sum]
  exact Pole.AtLevel.sum (fun i _ => i.atLevel_pole)

lemma nonneg : 0 ≤ P := by
  rw [h.eq_sum]
  exact Finset.sum_nonneg fun i _ => i.pole_nonneg

lemma at_point {x} (hx : P x ≠ 0) : ∃ i ∈ s, P x = i.pole x := by
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ s, x ∈ i.cell.set := by
    by_contra! bad
    apply hx
    rw [h.eq_sum, Pole.sum_apply]
    exact Finset.sum_eq_zero fun i hi => i.pole_zero (bad i hi)
  refine ⟨i,hi,?_⟩
  rw [h.eq_sum, Pole.sum_apply]
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hne
  exact j.pole_zero (Set.disjoint_left.mp ((i.apart_iff j).mp (h.apart hi hj hne.symm)) hix)

lemma le {Q : Pole} (hQ : 0 ≤ Q) (hle : ∀ i ∈ s, i.pole ≤ Q) : P ≤ Q := by
  intro x
  by_cases hx : P x = 0
  · exact hx.trans_le (hQ x)
  obtain ⟨i,hi,he⟩ := h.at_point hx
  exact he.trans_le (hle i hi x)

lemma eq_sup' (hne : s.Nonempty) : P = s.sup' hne Tile.pole := by
  refine (h.le ?_ (fun _ hi => Finset.le_sup' _ hi)).antisymm ?_
  · obtain ⟨i,hi⟩ := hne
    exact i.pole_nonneg.trans (Finset.le_sup' _ hi)
  · exact Finset.sup'_le _ _ fun _ hi => h.tile_le hi

end Tiling
end FreqBox

namespace Tint

open FreqBox

lemma tiling_tiles {t : Tint} (ht : t.Good F) (B : FreqBox) :
    Tiling (t.tiles B F) (B.pole t) where
  apart := by
    intro i hi j hj hne he
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hj
    exact False.elim (hne (Tile.ext rfl he))
  eq_sum := by
    rw [tiles, Finset.sum_image]
    swap
    · intro a _ b _ h; exact congrArg Tile.g h
    ext (x|z)
    · simp [Tile.pole]
    rw [pole_inr, ← res_mem_fiber ht, Pole.sum_apply]
    simp_rw [Tile.pole, pole_single_inr]
    by_cases hz : z.t ∈ B.band
    · simp [hz]
    · simp [hz]

lemma pole_eq_sup' {t : Tint} (ht : t.Good F) (B : FreqBox) :
    B.pole t = (t.fiber F).sup' (t.fiber_nonempty F)
      (fun g => B.pole (.single F g)) := by
  have hn : (t.tiles B F).Nonempty := (t.fiber_nonempty F).image _
  convert (tiling_tiles ht B).eq_sup' hn using 1
  unfold tiles
  rw [Finset.sup'_image]
  rfl

end Tint
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
