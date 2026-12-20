module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Rank defect estimates for candidate relations

This linear-algebra part of the diagonal transfer uses lengths and gap contraction only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} {X Y U V : C.Obj}

/-- The candidate relation is equality in a common target. -/
def Presents (r : (X ×ₒ Y).Cut) (a : X ⟶ₒ V) (g : Y ⟶ₒ V) : Prop :=
  ∀ x y, (x, y) ∈ r ↔ a x = g y

private theorem gap_map_eq (f : X ⟶ₒ U) {r : X.Cut} (hr : f.ker ≤ r) :
    gap ⊤ r = gap f.range (f.map r) := by
  rw [← Hom.map_top, f.gap_map, f.comap_map, sup_of_le_right hr]

namespace Presents

variable {r : (X ×ₒ Y).Cut} {a : X ⟶ₒ V} {g : Y ⟶ₒ V} (h : Presents r a g)
include h

theorem dom :
    (X.fst Y).map r = a.comap g.range := by
  ext x
  rw [Hom.mem_map, Hom.mem_comap, Hom.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, hr, rfl⟩
    exact ⟨y, ((h x y).mp hr).symm⟩
  · rintro ⟨y, e⟩
    exact ⟨(x,y), (h x y).mpr e.symm, rfl⟩

/-- Totality defect bounded by codimension of the denominator map. -/
theorem gap_dom :
    gap ⊤ ((X.fst Y).map r) ≤ gap ⊤ g.range := by
  rw [h.dom, ← a.gap_map]
  exact gap_mono_left le_top _

theorem gap_total :
    gap ⊤ (r ⊔ (X.fst Y).ker) ≤ gap ⊤ g.range := by
  rw [sup_comm, ← Hom.comap_map, ← Hom.gap_map]
  exact (gap_mono_left le_top _).trans h.gap_dom

/-- Indeterminacy bounded by kernel length. -/
theorem gap_indet :
    gap (r ⊓ (X.fst Y).ker) ⊥ ≤ len g.ker := by
  suffices hi : r ⊓ (X.fst Y).ker ≤ (X.inr Y).map g.ker by
    apply (gap_mono_left hi _).trans
    rw [Hom.gap_map, gap_eq]
    exact sub_le_self _ (Cut.len_nonneg _)
  rintro ⟨x, y⟩ hm
  obtain ⟨hr, hk⟩ := Cut.mem_inf.mp hm
  obtain rfl : x = 0 := Hom.mem_ker.mp hk
  exact Hom.mem_map.mpr ⟨y, Hom.mem_ker.mpr (((h 0 y).mp hr).symm.trans (map_zero a)), rfl⟩

theorem ran :
    (X.snd Y).map r = g.comap a.range := by
  ext y
  rw [Hom.mem_map, Hom.mem_comap, Hom.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, hr, rfl⟩
    exact ⟨x, (h x y).mp hr⟩
  · rintro ⟨x, e⟩
    exact ⟨(x,y), (h x y).mpr e, rfl⟩

omit h in
private theorem gap_part (g : Y ⟶ₒ V) (f : X ⟶ₒ U) (m : U ⟶ₒ V) :
    gap m.range (g.range ⊓ (m.comp f).range) ≤ gap ⊤ f.range + gap ⊤ g.range := by
  refine (gap_triangle _ (m.comp f).range _).trans (add_le_add ?_ ?_)
  · rw [← Hom.map_top, ← Hom.map_top, Hom.comp_map, Hom.gap_map, Hom.comap_map]
    exact gap_anti_right _ le_sup_right
  · rw [gap_inf']
    exact gap_mono_left le_top _

omit h in
/-- Two relations present the pullbacks of two maps under `f` and `g`.
Estimate the cover defect if the maps jointly cover. -/
theorem gap_cover {f : X ⟶ₒ U} {m n : U ⟶ₒ V} {s : (X ×ₒ Y).Cut}
    (hr : Presents r (m.comp f) g) (hs : Presents s (n.comp f) g)
    (hc : m.range ⊔ n.range = ⊤) :
    gap ⊤ (r ⊔ s ⊔ (X.snd Y).ker) ≤ 2 * (gap ⊤ f.range + gap ⊤ g.range) := by
  rw [sup_comm, ← Hom.comap_map, ← Hom.gap_map]
  apply le_trans (gap_mono_left le_top _)
  rw [Hom.map_sup, hr.ran, hs.ran, gap_map_eq g ((g.comap_mono bot_le).trans le_sup_left),
    g.map_sup, g.map_comap, g.map_comap, two_mul]
  apply le_trans (gap_mono_left (show g.range ≤ m.range ⊔ n.range from hc.symm ▸ le_top) _)
  exact (gap_sup_le ..).trans (add_le_add (gap_part ..) (gap_part ..))

end Presents
end OAI.NumberTheory.BSD.C06.Diagonal
