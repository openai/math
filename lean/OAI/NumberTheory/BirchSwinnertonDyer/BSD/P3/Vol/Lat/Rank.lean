module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ArrowRank

/-!
# Rank and the rank distance

For lattice maps, by archimedean arrow ranks. In particular,
the cost rank theorem applies to `f.rank`.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} [P.Saturated] {X Y Z : Lat P}

omit [P.Saturated] in
theorem rank_eq (f : X ⟶ Y) : f.rank = Ban.arrowRank f.arch := rfl

theorem Hom.costRank (f : X ⟶ Y) : IsCostRank f.arch f.rank :=
  Ban.costRank X.finite _

@[simp]
theorem rank_eq_zero_iff (f : X ⟶ Y) : f.rank = 0 ↔ f = 0 :=
  (Ban.arrowRank_eq_zero_iff X.finite f.arch).trans
    ⟨fun h => hom_ext h, by rintro rfl; rfl⟩

@[simp] theorem rank_id (X : Lat P) : Hom.rank (𝟙 X) = X.dim := Ban.arrowRank_id X.finite

@[simp] theorem rank_zero : (0 : X ⟶ Y).rank = 0 := (rank_eq_zero_iff _).mpr rfl

@[simp] theorem rank_neg (f : X ⟶ Y) : (-f).rank = f.rank := Ban.arrowRank_neg X.finite f.arch

theorem rank_add (f g : X ⟶ Y) : (f + g).rank ≤ f.rank + g.rank :=
  Ban.arrowRank_add X.finite f.arch g.arch

theorem rank_sub (f g : X ⟶ Y) : (f - g).rank ≤ f.rank + g.rank :=
  Ban.arrowRank_sub X.finite f.arch g.arch

theorem rank_sub_comm (f g : X ⟶ Y) : (f - g).rank = (g - f).rank :=
  Ban.arrowRank_sub_comm X.finite f.arch g.arch

theorem rank_triangle (f g h : X ⟶ Y) :
    (f - h).rank ≤ (f - g).rank + (g - h).rank :=
  Ban.arrowRank_triangle X.finite f.arch g.arch h.arch

theorem abs_sub_rank (f g : X ⟶ Y) : |f.rank - g.rank| ≤ (f - g).rank :=
  Ban.abs_sub_arrowRank X.finite f.arch g.arch

theorem rank_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  simp only [rank_eq, sum_arch]
  exact Ban.arrowRank_sum X.finite ..

theorem rank_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).rank ≤ f.rank :=
  Ban.arrowRank_comp_le_left X.finite f.arch g.arch

theorem rank_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).rank ≤ g.rank :=
  Ban.arrowRank_comp_le_right X.finite Y.finite f.arch g.arch

theorem rank_sub_comp (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    (f ≫ g - f' ≫ g').rank ≤ (f - f').rank + (g - g').rank :=
  Ban.arrowRank_sub_comp X.finite Y.finite f.arch f'.arch g.arch g'.arch

theorem Hom.rank_le_source (f : X ⟶ Y) : f.rank ≤ X.dim :=
  Ban.arrowRank_le_source X.finite f.arch

theorem Hom.rank_le_target (f : X ⟶ Y) : f.rank ≤ Y.dim :=
  Ban.arrowRank_le_target X.finite Y.finite f.arch

theorem rank_post_retract (f : X ⟶ Y) (i : Y ⟶ Z) (p : Z ⟶ Y) (ip : i ≫ p = 𝟙 _) :
    (f ≫ i).rank = f.rank :=
  Ban.arrowRank_post_retract X.finite f.arch i.arch p.arch (congrArg Hom.arch ip)

theorem rank_pre_retract (i : Y ⟶ X) (p : X ⟶ Y) (ip : i ≫ p = 𝟙 _) (f : Y ⟶ Z) :
    (p ≫ f).rank = f.rank :=
  Ban.arrowRank_pre_retract X.finite Y.finite i.arch p.arch (congrArg Hom.arch ip) f.arch

theorem rank_post_iso (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] : (f ≫ g).rank = f.rank :=
  rank_post_retract _ _ _ (IsIso.hom_inv_id g)

theorem rank_pre_iso (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) : (f ≫ g).rank = g.rank :=
  rank_pre_retract _ _ (IsIso.inv_hom_id f) _

open Filter Topology

theorem rank_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : X ⟶ Y} {F : ι → (X ⟶ Y)} (h : Tendsto (fun i => (F i).arch) l (𝓝 f.arch))
    {r : ℝ} (le : ∀ᶠ i in l, (F i).rank ≤ r) : f.rank ≤ r :=
  Ban.arrowRank_le_of_tendsto X.finite h le

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
