module

public import OAI.Combinatorics.Langlands.GradeLimit.GradeSpot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Local graded presentation
Construction of `localGrade` under the relative presentation criterion.
The criterion suffices even with variable numbers of bins along
the ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.GradeLimit

open NumberTheory.Langlands

open Filter hiding map_sup

namespace Spot

variable {L S : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice S] [Ranked S]
  {n : ℕ} {c m : ℝ} {f : RankStair n L} {a : RankStair n S} {r : S → L}
  (h : Spot c m f a r)
include h

theorem monotone : Monotone r := fun _ _ hxy => by
  rw [← sup_eq_right, ← h.sup, sup_eq_right.mpr hxy]

omit h in
/-- Send a slot layer into the corresponding ambient layer by
the same restriction-projection as for cuts. -/
def layer (f : RankStair n L) (a : RankStair n S) (r : S → L) (u : a.Gr) : f.Gr :=
  fun j => RankIcc.cut _ (r (u j).val)

theorem layer_val (u : a.Gr) (j) :
    (layer f a r u j).val = r (u j).val ⊔ f j.castSucc := by
  rw [layer, RankIcc.val_cut,
    inf_eq_left.mpr ((h.monotone (u j).upper).trans (h.le _))]

theorem layer_sup (u v : a.Gr) :
    layer f a r (u ⊔ v) = layer f a r u ⊔ layer f a r v := by
  funext j
  apply RankIcc.ext
  simp only [Pi.sup_apply, RankIcc.val_sup, h.layer_val, h.sup]
  rw [sup_sup_sup_comm _ _ (r (v j).val), sup_idem]

theorem layer_grade [CutOK L] [CutOK S] (y : S) :
    layer f a r (a.grade y) ≤ f.grade (r y) := by
  intro j
  rw [RankIcc.le_def, h.layer_val, a.grade_val, f.grade_val, grCut, h.sup, sup_assoc,
    sup_eq_right.mpr (h.le _)]
  exact sup_le_sup (le_inf (h.monotone inf_le_left)
    ((h.monotone inf_le_right).trans (h.le _))) le_rfl

/-- Sending the layers loses rank, but only by the excess: the loss
is the failure of the slot upper layer to be clean of the ambient lower
endpoint. -/
theorem layer_rk (hc : 0 ≤ c) (u : a.Gr) :
    c * rk (layer f a r u) ≤ m * rk u ∧
    m * rk u ≤ c * rk (layer f a r u) + c * excess f a r := by
  let d j := rk (r ⊤ ⊓ f j) - rk (r (a j))
  have ex : excess f a r = ∑ j : Fin n, d j.castSucc := by
    rw [excess, Fin.sum_univ_castSucc, a.last, f.last, inf_top_eq, sub_self, add_zero]
  let l (j : Fin n) := rk (r (u j).val ⊓ f j.castSucc) - rk (r (a j.castSucc))
  have cost : m * rk u = c * rk (layer f a r u) + c * ∑ j, l j := by
    rw [rk_pi, rk_pi, ← mul_add, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RankIcc.rk_eq, RankIcc.rk_eq, h.layer_val, mul_sub, ← h.rank, ← h.rank,
      ← mul_sub]
    congr 1
    dsimp [l]
    linarith [rk_sup_add_rk_inf (r (u j).val) (f j.castSucc)]
  rw [cost, ex]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hc (Finset.sum_nonneg ?_)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hc)⟩
  · exact fun j _ => sub_nonneg.mpr (rk_mono (le_inf (h.monotone (u j).lower) (h.le _)))
  · exact fun j _ => sub_le_sub_right (rk_mono
      (inf_le_inf (h.monotone le_top) le_rfl)) _

end Spot

namespace Local

variable {I : Type*} {U : UFrame I} {n : I → ℕ}
  {L S : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
  [CompleteLattice M] [Ranked M]
  {G : GradeLimit U n L c M} {x : M}
  {a : ∀ i, RankStair (n i) (S i)} {r : ∀ i, S i → L i}
  (h : Local G x a r)

/-- Send family of layers into the ambient graded target. -/
def image (_h : Local G x a r) (u : ∀ i, (a i).Gr) : M :=
  G.lim (fun i => Spot.layer (G.stair i) (a i) (r i) (u i))

theorem image_sup (u v : ∀ i, (a i).Gr) :
    h.image (u ⊔ v) = h.image u ⊔ h.image v := by
  unfold image
  rw [← map_sup]
  apply G.lim.congr
  filter_upwards [h.spot] with i hi
  exact hi.layer_sup (u i) (v i)

theorem image_mono : Monotone h.image := fun _ _ huv => by
  rw [← sup_eq_right, ← h.image_sup, sup_eq_right.mpr huv]

theorem image_rk (u : ∀ i, (a i).Gr) :
    Tendsto (fun i => rk x * rk (u i)) U.f (nhds (rk (h.image u))) := by
  have l := G.lim.tendsto_rk (fun i => Spot.layer (G.stair i) (a i) (r i) (u i))

  have l' := l.add h.vanishes
  rw [add_zero] at l'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l l'
  · filter_upwards [h.spot, G.lim.nonneg] with i hi hc
    exact (hi.layer_rk hc (u i)).1
  · filter_upwards [h.spot, G.lim.nonneg] with i hi hc
    exact (hi.layer_rk hc (u i)).2

/-- Meets are also preserved, because rank is. -/
theorem image_inf (u v : ∀ i, (a i).Gr) :
    h.image (u ⊓ v) = h.image u ⊓ h.image v := by
  have hh : rk (h.image (u ⊔ v)) + rk (h.image (u ⊓ v)) =
      rk (h.image u) + rk (h.image v) :=
    tendsto_nhds_unique ((h.image_rk _).add (h.image_rk _))
      (((h.image_rk _).add (h.image_rk _)).congr fun i => by
        rw [← mul_add, ← mul_add, Pi.sup_apply, Pi.inf_apply, rk_sup_add_rk_inf])
  apply eq_of_le_of_rk_ge (le_inf (h.image_mono inf_le_left) (h.image_mono inf_le_right))
  rw [h.image_sup, ← rk_sup_add_rk_inf (h.image u)] at hh
  exact (add_left_cancel hh).ge

variable [∀ i, CutOK (S i)]

theorem image_grade (y : ∀ i, S i) :
    h.image (fun i => (a i).grade (y i)) = G.cut (fun i => r i (y i)) := by
  apply eq_of_le_of_rk_ge
  · apply G.lim.mono
    filter_upwards [h.spot] with i hi
    exact hi.layer_grade (y i)
  · apply le_of_tendsto_of_tendsto (G.tendsto_rk _) (h.image_rk _)
    filter_upwards [h.spot] with i hi
    rw [hi.rank, RankMono.rk_apply, RankStair.grade_scale, one_mul]

theorem image_top : h.image ⊤ = x := by
  simpa using! (h.image_grade ⊤).trans h.top

theorem image_bot [CutOK M] : h.image ⊥ = ⊥ := by
  apply Eq.symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [rk_bot]
  exact (tendsto_nhds_unique (h.image_rk ⊥) (by simp)).le

variable [CutOK M]

/-- Graded limit on a slot directly, with normalized length. -/
def localGrade : GradeLimit U n S (fun _ => 1) (RankUnit x) where
  stair := a
  lim := {
    toFun := fun u => ⟨h.image u, (h.image_mono le_top).trans_eq h.image_top⟩
    map_sup' := fun u v => RankUnit.ext (h.image_sup u v)
    map_inf' := fun u v => RankUnit.ext (h.image_inf u v)
    map_top' := RankUnit.ext h.image_top
    map_bot' := RankUnit.ext h.image_bot
    nonneg := Eventually.of_forall fun _ => zero_le_one
    tendsto_rk' := fun u => by
      rw [RankUnit.rk_eq]
      apply ((h.image_rk u).div_const (rk x)).congr
      intro i
      rw [one_mul]
      exact (div_eq_iff h.nz).mpr (mul_comm ..)
  }

/-- Tie of the velocity/cut presentations, in particular on every layer computation
with slots and subslots. -/
theorem localGrade_cut : h.localGrade.cut = G.slot x r := by
  funext y
  apply RankUnit.ext
  change h.image _ = G.cut _ ⊓ x
  rw [← h.image_grade, inf_eq_left.mpr ((h.image_mono le_top).trans_eq h.image_top)]
  rfl

include h in
theorem slot_val (y : ∀ i, S i) :
    (G.slot x r y).val = G.cut (fun i => r i (y i)) := by
  rw [← h.localGrade_cut]
  exact h.image_grade _

end Local

end OAI.Combinatorics.Langlands.GradeLimit
