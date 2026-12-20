module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

/-!
# Tilt stability

A tuple of flag pairings added to a degree. Preserves full-domain
goodness, calls and slope measure vary continuously.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology DistRank

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {ι κ : Type*}
  [Fintype ι] [Fintype κ]

variable (D : Deg C.Cut ℝ) (x y : ι → U.Flag)

@[simp] lemma tilt_zero : D.tilt (fun _ : ι => (0 : U.Flag)) = D := by
  ext
  · rfl
  · simp [deg_tilt]

lemma tilt_equiv (e : κ ≃ ι) : D.tilt (fun j => x (e j)) = D.tilt x := by
  ext X
  · rfl
  · simp only [deg_tilt]
    exact congrArg _ (e.sum_comp (fun i => pair (x i) (indic (U.bound X))))

lemma tilt_sum (z : κ → U.Flag) :
    D.tilt (Sum.elim x z) = (D.tilt x).tilt z := by
  ext
  · rfl
  · simp [deg_tilt, Fintype.sum_sum_type, add_assoc]

lemma deg_tilt_of_le {X : C.Cut} (h : X ≤ U) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic ⟨X,h⟩) := by
  have e : U.bound X = ⟨X,h⟩ := Subtype.ext (inf_eq_left.mpr h)
  simp only [deg_tilt, e]

lemma deg_tilt_host :
    (D.tilt x).deg U = D.deg U + ∑ i, len (x i) := by
  rw [deg_tilt_of_le _ _ le_rfl]
  change _ + ∑ i, pair (x i) (indic ⊤) = _
  simp [indic_top]

lemma dist_deg_tilt (X : C.Cut) :
    dist ((D.tilt x).deg X) ((D.tilt y).deg X) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, deg_tilt, deg_tilt, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun i _ =>
    (abs_pair_sub_left ..).trans <| mul_le_mul_of_nonneg_left (size_indic_le _) dist_nonneg

private lemma continuous_pair_apply {L X : Type*} [TopologicalSpace L] [MetricSpace X] [Zero X]
    {f g : L → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => pair (f u) (g u)) :=
  continuous_pair.comp (hf.prodMk hg)

lemma continuous_deg_tilt (X : C.Cut) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).deg X) := by
  simp only [deg_tilt]
  exact continuous_const.add <| continuous_finsetSum _ fun i _ =>
    continuous_pair_apply (continuous_apply i) continuous_const

variable {D x y}

lemma Same.tilt {D' : Deg C.Cut ℝ} (h : D.Same D') (x : ι → U.Flag) :
    (D.tilt x).Same (D'.tilt x) := h.plus _

lemma Law.tilt (h : D.Law) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Law where
  bot := h.bot
  deg_bot := by
    rw [deg_tilt_of_le _ _ bot_le, h.deg_bot]
    change _ + ∑ i, pair (x i) (indic ⊥) = _
    simp [indic_bot]
  inf := h.inf
  sup := h.sup
  supermod {X Y} hx hy := by
    let p : Set.Iic U := ⟨X, le hx⟩
    let q : Set.Iic U := ⟨Y, le hy⟩
    rw [deg_tilt_of_le _ _ p.property, deg_tilt_of_le _ _ q.property,
      deg_tilt_of_le _ _ (le (h.inf hx hy)), deg_tilt_of_le _ _ (le (h.sup hx hy)),
      add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    simp only [← Finset.sum_add_distrib]
    refine add_le_add (h.supermod hx hy) (Finset.sum_le_sum fun i _ => ?_)
    change pair (x i) (indic p) + pair (x i) (indic q) ≤
      pair (x i) (indic (p ⊓ q)) + pair (x i) (indic (p ⊔ q))
    simp only [indic_inf, indic_sup, pair_comm (x i)]
    exact pair_supermod ..

lemma Good.tilt (h : D.Good) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Good where
  toLaw := h.toLaw.tilt le x
  host := h.host
  closed := by
    have hcont : Continuous U.bound := by unfold Cut.bound; fun_prop
    exact h.usc.plus <| continuous_finsetSum _ fun i _ =>
      continuous_pair_apply continuous_const (continuous_indic.comp hcont)
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    refine ⟨c + (∑ i, dist (x i) 0) * √(len U), fun X hx => ?_⟩
    have H := D.dist_deg_tilt x (fun _ => 0) X
    rw [tilt_zero, Real.dist_eq] at H
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans H)).trans
      (add_le_add_left (hc hx) _)

namespace FullOn
variable (h : D.FullOn U)
include h

lemma tilt (x : ι → U.Flag) : (D.tilt x).FullOn U :=
  ⟨h.toGood.tilt (fun _ => h.le) x, h.top, h.le⟩

private lemma H_tilt_le (x y : ι → U.Flag) (t : ℝ) :
    (D.tilt x).H t - (D.tilt y).H t ≤ (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [sub_le_iff_le_add, (h.tilt x).H_le_iff]
  intro X hx
  refine le_trans ?_ (add_le_add_right ((h.tilt y).score_le_H t hx) _)
  rw [← sub_le_iff_le_add, score, score, sub_sub_sub_cancel_right]
  exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact D.dist_deg_tilt x y X)

lemma dist_H_tilt (x y : ι → U.Flag) (t : ℝ) :
    dist ((D.tilt x).H t) ((D.tilt y).H t) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨H_tilt_le h x y t, by simpa only [dist_comm] using H_tilt_le h y x t⟩

lemma continuous_H_tilt (t : ℝ) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).H t) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun y => h.dist_H_tilt y x t) ?_)
  have hc : Continuous (fun y : ι → U.Flag =>
      (∑ i, dist (y i) (x i)) * √(len U)) := by fun_prop
  simpa using hc.tendsto x

lemma continuous_slope_tilt :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply SLaw.tendsto_of_call
  · simp only [(h.tilt _).mass]
    exact tendsto_const_nhds
  · simp only [(h.tilt _).moment]
    exact (D.continuous_deg_tilt U).tendsto x
  · intro t
    simp only [(h.tilt _).call]
    exact (h.continuous_H_tilt t).tendsto x

end FullOn
end OAI.NumberTheory.BSD.RADCOM.Deg
