module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.BoxRank

/-!
Mass of a bounded zone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

namespace Geometry
section
variable [Fintype I] (D : Geometry I X) {s t : Zone I} {S : Finset (Cell I)}

lemma prod_pos : 0 < ∏ i, D.c i := Finset.prod_pos (fun _ _ => D.pos _)

lemma density_nonneg : 0 ≤ D.density := div_nonneg (len_nonneg _) D.prod_pos.le

lemma density_pos (h : 0 < len X) : 0 < D.density := div_pos h D.prod_pos

lemma proj_zero_of_notMem {m} (h : m ∉ cells D.c s) : D.proj m s = 0 := by
  have e : s ⊓ cell D.c m = ⊥ :=
    eq_bot_iff.mpr (fun _ hx => (h ⟨_, hx⟩).elim)
  rw [← D.proj_local, e, D.proj_bot]

lemma crop_cut (h : cells D.c s ⊆ S) : LM.crop S * D.cut s = D.cut s := by
  ext i j
  rw [LM.entry_crop_mul]
  split
  · rfl
  · rw [D.entry_cut, D.proj_zero_of_notMem (mt (@h i) ‹_›)]
    simp

lemma cut_crop (h : cells D.c s ⊆ S) : D.cut s * LM.crop S = D.cut s := by
  ext i j
  rw [LM.entry_mul_crop]
  split
  · rfl
  rw [D.entry_cut]
  split
  · subst j
    exact (D.proj_zero_of_notMem (mt (@h i) ‹_›)).symm
  · rfl


lemma boxRank_cut (h : cells D.c s ⊆ S) :
    (D.cut s).boxRank S S = D.density * vol s := by
  rw [(D.cut_diagonal s).boxRank, vol_cells D.pos h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => D.mass ..)

lemma rank_cut (h : s.Bdd) : RankEq (D.cut s).act (D.density * vol s) := by
  obtain ⟨S, hS⟩ := cells_finset D.pos h
  rw [← D.boxRank_cut hS]
  exact LM.rankEq_of_box _ _ _ (by rw [D.crop_cut hS, D.cut_crop hS])

lemma rank_rect (a b : I → ℝ) :
    RankEq (D.cut (rect a b)).act (D.density * ∏ i, max (b i - a i) 0) := by
  rw [← vol_rect]
  exact D.rank_cut (bdd_rect _ _)

lemma rank_rect_of_le {a b : I → ℝ} (h : a ≤ b) :
    RankEq (D.cut (rect a b)).act (D.density * ∏ i, (b i - a i)) := by
  rw [← vol_rect_of_le h]
  exact D.rank_cut (bdd_rect _ _)

lemma rank_window (r : I) (a b : I → ℝ) :
    RankEq (D.cut (window r a b)).act (D.density * ∏ i, max (b i - a i) 0) := by
  rw [← vol_window r]
  exact D.rank_cut (bdd_window _ _ _)

lemma rank_window_of_le (r : I) {a b : I → ℝ} (h : a ≤ b) :
    RankEq (D.cut (window r a b)).act (D.density * ∏ i, (b i - a i)) := by
  rw [← vol_window_of_le r h]
  exact D.rank_cut (bdd_window _ _ _)


lemma mem_cut_range (u : Series I X) :
    u ∈ LinearMap.range (D.cut s).act ↔ ∀ᶠ x in D.supp u, x ∈ s := by
  constructor
  · rintro ⟨v, rfl⟩
    exact D.supp_cut ..
  · intro h
    exact ⟨u, D.zone.mp h⟩

lemma range_cut_mono (h : s ≤ t) :
    LinearMap.range (D.cut s).act ≤ LinearMap.range (D.cut t).act :=
  fun u hu => (D.mem_cut_range u).mpr (((D.mem_cut_range u).mp hu).mono h)

lemma ker_cut : LinearMap.ker (D.cut s).act = LinearMap.range (D.cut sᶜ).act :=
  Submodule.ext (fun u => by rw [LinearMap.mem_ker, D.mem_cut_range]; exact D.outside.symm)

lemma range_inf : LinearMap.range (D.cut (s ⊓ t)).act =
    LinearMap.range (D.cut s).act ⊓ LinearMap.range (D.cut t).act :=
  le_antisymm (le_inf (D.range_cut_mono inf_le_left) (D.range_cut_mono inf_le_right))
    (fun u h => (D.mem_cut_range u).mpr
      (((D.mem_cut_range u).mp h.1).and ((D.mem_cut_range u).mp h.2)))

end

variable (D : Geometry Bool X)

lemma rank_band (i : Bool) (a b t u : ℝ) :
    RankEq (D.cut (slab (ax i) a b ⊓ slab total t u)).act
      (D.density * (max (b-a) 0 * max (u-t) 0)) := by
  rw [← vol_band i]
  exact D.rank_cut (bdd_band _ _ _ _ _)


lemma rank_band_of_le (i : Bool) {a b t u : ℝ} (h : a ≤ b) (k : t ≤ u) :
    RankEq (D.cut (slab (ax i) a b ⊓ slab total t u)).act
      (D.density * (b-a) * (u-t)) := by
  have q := D.rank_band i a b t u
  rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr k), ← mul_assoc] at q
  exact q

lemma density_eq {G : Grid (End X)} (P : G.Pair)
    (h : ∀ i, (P.track i).scale = D.c i) :
    D.density = Comb.density len P := by
  simp [density, Comb.density, h, mul_comm]

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
