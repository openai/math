module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Root
public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
import OAI.NumberTheory.Langlands.BlochKato.SR.Venue.SeedPrice

/-!
# Choosing centers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Venue.Booked
variable {A : Venue T} (h : A.Booked)
include h

private lemma compare_meter (i x o) :
    A.nectar i o x radii ≤ A.s.force * A.probe o (A.seed i o) x 0 +
      ∑ j ∈ Finset.range (A.s.K+1), stakeW A.s.C j * dist (T.rule i o (radii j)) 0 := by
  rw [Stakes.force,Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp (le_of_abs_le (h.toGood.probe_z ..))) (stakeW.pos A.s.cpos j).le

variable [Engine.PrefixAPI]

lemma pressure_bdd (i) : BddAbove ((fun x => A.pressure i x radii) '' (T.pot i).dom) := by
  refine ⟨∑ o, ∑ j ∈ Finset.range (A.s.K+1),
    stakeW A.s.C j * dist (T.rule i o (radii j)) 0, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have c := Finset.sum_le_sum (s := Finset.univ) (fun o _ => h.compare_meter i x o)
  rw [Finset.sum_add_distrib] at c
  change A.pressure i x radii ≤ _
  unfold pressure
  linear_combination c + h.bud_price i hx

private lemma hot (i) :
    ∃ y ∈ (T.pot i).dom, ∀ x ∈ (T.pot i).dom,
      A.pressure i x radii ≤ A.pressure i y radii + T.dust i := by
  have s := (T.pot i).nonempty.image (fun x => A.pressure i x radii)
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ :=
    exists_lt_of_lt_csSup s (sub_lt_self _ (show 0 < T.dust i by unfold Screen.dust; positivity))
  exact ⟨y,hy, fun x hx =>
    (le_csSup (h.pressure_bdd i) ⟨x,hx,rfl⟩).trans (sub_lt_iff_lt_add.mp e).le⟩

theorem root : Nonempty (Root A) := by
  choose y m u using h.hot
  exact ⟨⟨h,y,m,u⟩⟩

end Venue.Booked
end OAI.NumberTheory.Langlands.BlochKato.SR
