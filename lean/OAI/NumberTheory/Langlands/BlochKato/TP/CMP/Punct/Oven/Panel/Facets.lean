module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Panel

/-!
# Face mounting and projection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Oven.Panel

open Function
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} {J : Finset ℕ} {C : Type} {h : ℝ}
  {d : Dial C h} (P : F.Panel J d)
  (u : Tape C) {s : Finset ℕ} (m : Mode) (hs : s ⊆ J)

include hs

theorem onto {y} (hy : y ∈ (P.art u).B.form m s) :
    ∃ x ∈ F.folio m s,
      P.sector s (baseColor u) x = x ∧
      (P.art u).photo x = (P.art u).incl y := by
  obtain ⟨x,hx,e⟩ := (P.shape u hs m).ge ⟨y,hy,rfl⟩
  exact ⟨_, P.stable hs _ _ hx, P.select le_rfl hs _ _, (P.through u hs x).trans e⟩

omit hs in
theorem sector_empty (x) : P.sector ∅ (baseColor u) x = x := by
  apply P.ext (Finset.empty_subset _)
  intro a
  rw [P.matchSector (Finset.empty_subset _) (show Match ∅ a (baseColor u) from by
    simp [Match])]
  exact P.select le_rfl (Finset.empty_subset _) _ _

theorem sector_title {x} (hx : x ∈ F.box ∅ 0) (n : P.sector s (baseColor u) x = 0) :
    x = 0 := by
  rw [← P.sector_empty u x]
  refine P.sharp u (Finset.empty_subset _) (F.box_le hx) ?_
  rw [← P.through u hs, n, map_zero]

private theorem entry (x : F.folio m s) :
    ∃ y ∈ (P.art u).B.form m s, (P.art u).incl y = (P.art u).photo x :=
  (P.shape u hs m).le ⟨x,x.prop,rfl⟩

@[no_expose] def facet : F.folio m s →ₗ[F.target.R] (P.art u).X where
  toFun x := (P.entry u m hs x).choose
  map_add' x y := (P.art u).inj (by
    rw [(P.entry u m hs _).choose_spec.2,map_add,(P.entry u m hs _).choose_spec.2,(P.entry u m hs _).choose_spec.2]
    exact map_add _ x.val y.val)
  map_smul' c x := (P.art u).inj (by
    rw [(P.entry u m hs _).choose_spec.2,map_smul,(P.entry u m hs _).choose_spec.2]
    exact map_smul _ _ x.val)

theorem shoot (x) : (P.art u).incl (P.facet u m hs x) = (P.art u).photo x :=
  (P.entry u m hs _).choose_spec.2

theorem fits (x) : P.facet u m hs x ∈ (P.art u).B.form m s :=
  (P.entry u m hs _).choose_spec.1

omit hs in
theorem weight : wt ((P.art u).D.part (bed (P.art u).B.b ∅)) ≤ wt (F.box ∅ 0) := by
  have h := P.shape u (Finset.empty_subset _) .laurent
  change _ = ((P.art u).B.row ∅).map _ at h
  have w : wt ((P.art u).B.row ∅) ≤ wt (F.folio .laurent ∅) := by
    rw [← wt_map _ (P.art u).incl (by simp [LinearMap.ker_eq_bot.mpr (P.art u).inj]),← h]
    exact wt_map_le ..
  simpa [Board.row,Board.seat,Board.axes,F.laurent_page,page] using w

theorem cover {y} (hy : y ∈ (P.art u).B.form m s) :
    ∃ x, P.facet u m hs x = y ∧ P.sector s (baseColor u) x = x.val := by
  obtain ⟨x,hx,e,v⟩ := P.onto u m hs hy
  refine ⟨⟨x,hx⟩,(P.art u).inj ?_,e⟩
  rw [P.shoot]; exact v

theorem clear {x} (h : P.facet u m hs x = 0) : P.sector s (baseColor u) x = 0 := by
  apply P.sharp u hs (F.laurent x.prop)
  rw [← P.shoot u m hs,h,map_zero]

theorem natural {t : Finset ℕ} (ht : t ⊆ J) {x y}
    (e : y.val = P.sector t (baseColor u) x.val) :
    P.facet u m hs x = P.facet u m ht y := by
  apply (P.art u).inj
  rw [P.shoot,P.shoot,e,P.through u ht]

end Oven.Panel
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
