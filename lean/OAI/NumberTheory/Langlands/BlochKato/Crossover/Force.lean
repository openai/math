module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Reading
public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Tickets
import OAI.NumberTheory.Langlands.BlochKato.Crossover.Rail
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
public import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Saturation forces the entire HN score in each product cell

The reading energies are bounded above by the sum of input energies;
the same sum is exactly the energy predicted by tensoring HN scores.
Given also the correct charges on reading cells, test one input at
a time to obtain a matching lower bound on pairing of actual with
predicted scores. Thus they have distance zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open scoped ENNReal

variable {n m p : ℕ} {L M N : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

variable (r : Reading n m p) (P : IndepPair L M N)
variable {D : Degree L} {A : FlagChain L n} {E : Degree M} {B : FlagChain M m}
variable {H : Degree N}

local notation "C" => r.loom P A B

variable [Degree.EnergyAPI.{0}]

theorem energy_eq (a : Cash D A) : energy D A = (D.gridEnergy A).toReal := by
  rw [Degree.gridEnergy_eq _ _ (fun i => (a.2 i).finite), ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ =>
      ((Degree.EnergyAPI.ef _).energy_eq_pair (slope_l2 a i)).symm
  · exact fun i _ => ((Degree.energy_lt_top _).mpr (slope_l2 a i)).ne

lemma pair_cost_sum (a : Cash D A) (b : Cash E B)
    (one : rk (⊤ : L) = 1) (one' : rk (⊤ : M) = 1) :
    let u := fun k => (r.tooth P A B k).tensor (slope D A (r.i k)) (slope E B (r.j k))
    ∑ k, (u k).pair (u k) = energy D A + energy E B := by
  intro u
  have e k : (u k).pair (u k) = _ :=
    (r.tooth P A B k).pair_tensor_self (slope_l2 a _) (slope_l2 b _)
  simp_rw [e, FlagChain.rk_top_cell]
  rw [r.sum (fun i j =>
    B.mass j * (slope D A i).pair (slope D A i) + A.mass i *
    (slope E B j).pair (slope E B j) + 2 * ((slope D A i).mean * (slope E B j).mean))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    mean_sum b, mul_zero, add_zero, A.sum_mass, B.sum_mass, one, one', one_mul]
  rfl

variable [Degree.GridAPI.{0}]

lemma force (a : Cash D A) (b : Cash E B) (c : Cash H C)
    (one : rk (⊤ : L) = 1) (one' : rk (⊤ : M) = 1)
    (dl : ∀ x, H (P.left x) = D x) (dr : ∀ y, H (P.right y) = E y)
    (add : ∀ s t, quote H C (r.cost s t) = quote D A s + quote E B t)
    (bound : energy H C ≤ energy D A + energy E B) (k) :
    slope H C k = (r.tooth P A B k).tensor (slope D A (r.i k)) (slope E B (r.j k)) := by
  let i k := (r.tooth P A B k).leftHom
  let j k := (r.tooth P A B k).rightHom
  let x := arm D A r.i i
  let y := arm E B r.j j
  let z := slope H C
  have lef := rail a c r.i i P.left (r.crop_left P A B) dl (fun s => by
    simpa [quote, Reading.cost] using add s 0)
  have rig := rail b c r.j j P.right (r.crop_right P A B) dr (fun t => by
    simpa [quote, Reading.cost] using add 0 t)
  have lx k : (x k).L2 := (slope_l2 a _).mapScore _
  have ly k : (y k).L2 := (slope_l2 b _).mapScore _
  have lz k : (z k).L2 := slope_l2 c k
  have lb : energy D A + energy E B ≤ ∑ k, (z k).pair (x k + y k) := by
    refine (add_le_add lef rig).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [← Score.pair_comm (z k)] using Score.pair_add_le (lx k) (ly k) (lz k)
  have xy : ∑ k, (x k + y k).pair (x k + y k) = energy D A + energy E B :=
    pair_cost_sum r P a b one one'
  have dd k := Score.d2_sq (lz k) ((lx k).add (ly k))
  have zero : ∑ k, (z k).d2 (x k + y k) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [dd]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, xy]
    change energy H C + _ - _ ≤ _
    linarith
  exact Score.eq_of_d2_eq_zero (lz k) ((lx k).add (ly k)) (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero k (Finset.mem_univ k)))

theorem light {s e} (hs : StrictAnti s) (h0 : D.total = 0) (hD : D.hn.L2)
    (q : D.potential.SlopeLe (A.point s) e) :
    Cash D A ∧ energy D A ≤ e^2 := by
  have le := ((Degree.GridAPI.sf D hD).point_iff A hs q.nonneg).mp q
  have gt := lt_of_le_of_lt le ENNReal.ofReal_lt_top
  have a : Cash D A := ⟨h0, ((Degree.EnergyAPI.ef D).grid_finite A).mp gt⟩
  refine ⟨a, ?_⟩
  rw [energy_eq a]
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using
    (ENNReal.toReal_le_toReal gt.ne ENNReal.ofReal_ne_top).mpr le

omit [Degree.GridAPI] [Degree.EnergyAPI] in
lemma loom_point {s t} (hs : StrictAnti s) (ht : StrictAnti t)
    (hc : Antitone (r.cost s t)) :
    ((C).point (r.cost s t)).toScore = P.tensor (A.point s) (B.point t) := by
  apply Score.ext_gt
  intro z
  rw [FlagChain.gt_point]
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun h => ?_
    have high := (FlagChain.succ_le_index_iff (fun _ _ h => fun a => a.trans_le (hc h)) k).mp h
    change z < s (r.i k) + t (r.j k) at high
    have le := P.rect_le_gt_tensor (A.point s) (B.point t) high
    rw [FlagChain.ge_point_hi _ hs, FlagChain.ge_point_hi _ ht] at le
    exact le
  · rw [P.gt_tensor]
    refine iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
    rw [FlagChain.ge_point, FlagChain.ge_point, FlagChain.cut_index, FlagChain.cut_index]
    simp_rw [IndepPair.iSup_rect, IndepPair.rect_iSup]
    refine iSup_le fun i => iSup_le fun hi => iSup_le fun j => iSup_le fun hj => ?_
    have v : z < r.cost s t (r.e.symm (i,j)) := by
      unfold Reading.cost Reading.i Reading.j
      rw [Equiv.apply_symm_apply]
      exact h.trans_le (add_le_add hi hj)
    rw [← r.patch_at]
    exact le_iSup₂_of_le _ (FlagChain.succ_le_index v) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.Crossover
