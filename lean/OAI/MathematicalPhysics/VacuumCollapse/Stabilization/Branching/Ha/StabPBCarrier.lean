module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Exact uniqueness with delay

A dependence method for chamber arguments in Ha. This combines ordinary
wave uniqueness on compact domains of dependence with the strict temporal
lag of the feedback. The domain must also carry the signals: to evaluate a
channel where that channel sends, all its active sensor locations in the
same reading window must belong to the domain.

We compare two fields directly. Thus we need no integrability hypothesis
or even regularity at sensors for manipulating readings (other than the
regularity already required everywhere in the domain).
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Set Filter SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]
local notation "E" => I → ℝ

namespace Delay

@[expose] public section

def plus (d : Delay I) (l : Ground (LC I ℝ)) (u : Ground E) : Ground E :=
  fun t x => (l t x).resid (u.j2 t x) + d.act u t x

def Carries (d : Delay I) (K : Set (V 4)) : Prop :=
  ∀ z ∈ K, ∀ i < d.count, (d.sender i).uncurry z ≠ 0 →
    ∀ t ∈ first d.span (slabNo d.span (z 0)), ∀ x ∈ cube,
      d.sensor i t x ≠ 0 → tx t x ∈ K

end

private lemma jet_sub {u v : V 4 → E} {x : V 4} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    j1 (fun y => u y - v y) x = j1 u x - j1 v x := by
  unfold j1 grad pd
  rw [fderiv_fun_sub (hu.differentiableAt (by decide))
    (hv.differentiableAt (by decide))]
  rfl

private lemma low_resid (l : LC I ℝ) (j : Jet1 E) :
    LC.residL I ℝ l (j, 0) = -l.lower j := by
  rw [LC.residL_apply, LC.resid]
  have hz : boxJet l.a (0 : Hess E) = 0 := by
    simp [boxJet]
  exact congrArg Neg.neg ((congrArg (· + l.lower j) hz).trans (zero_add _))

private lemma wave_bound {u v : V 4 → E} {x : V 4} {l : LC I ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : l.resid (j2 u x) = l.resid (j2 v x)) :
    ‖wavePrincipal l.a (fun y => u y - v y) x‖ ≤
      ‖LC.residL I ℝ l‖ * ‖j1 (fun y => u y - v y) x‖ := by
  rw [wavePrincipal_sub l.a hu hv, jet_sub hu hv]
  change -(wavePrincipal l.a u x + l.lower (j1 u x)) =
    -(wavePrincipal l.a v x + l.lower (j1 v x)) at he
  rw [neg_inj, add_comm (wavePrincipal _ v _), ← sub_eq_sub_iff_add_eq_add] at he
  rw [he, ← neg_sub_neg (l.lower (j1 u x)), ← low_resid, ← low_resid,
      ← map_sub, Prod.mk_sub_mk, sub_zero]
  refine ((LC.residL I ℝ l).le_opNorm _).trans ?_
  rw [Prod.norm_def]
  simpa only [norm_zero, max_eq_left (norm_nonneg _)] using le_refl
    (‖LC.residL I ℝ l‖ * ‖j1 u x - j1 v x‖)

omit [Fintype I] in
private lemma det_inv {l : LC I ℝ} (h : l.good) : l.a⁻¹⁻¹ = l.a :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1.det_ne)

omit [Fintype I] in
private lemma sliced {l : LC I ℝ} (h : l.good) : Sliced l.a⁻¹ := by
  refine ⟨h.1.inv, ?_⟩
  rw [det_inv h, h.2]
  exact neg_one_lt_zero

end Delay
open Delay

/-- Domain-of-dependence uniqueness for local LC equations. -/
public theorem lc_unique [PDE.FinitePropagation]
    {l : V 4 → LC I ℝ} {u v : V 4 → E} {K B : Set (V 4)}
    (h : PDE.Depends (fun z => (l z).a⁻¹) K B)
    (hg : ∀ z ∈ K, (l z).good) (hl : ContinuousOn l K)
    (hm : ∀ z ∈ K, ContDiffAt ℝ 1 (fun z => (l z).a⁻¹) z)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ K, ContDiffAt ℝ 2 v z)
    (he : ∀ z ∈ K, (l z).resid (j2 u z) = (l z).resid (j2 v z))
    (hb : EqOn (j1 u) (j1 v) (K ∩ B)) :
    EqOn (j1 u) (j1 v) K := by
  have hc : ContinuousOn (fun z => ‖LC.residL I ℝ (l z)‖) K :=
    ((LC.residL I ℝ).continuous.comp_continuousOn hl).norm
  intro z hz
  rw [← sub_eq_zero, ← jet_sub (hu z hz) (hv z hz)]
  exact Prod.ext_iff.mpr (h.zero (u := fun x => u x - v x) hm
    (fun _ hx => sliced (hg _ hx)) (fun _ hx => (hu _ hx).sub (hv _ hx)) hc
    (fun x hx => by
      rw [det_inv (hg x hx)]
      exact wave_bound (hu x hx) (hv x hx) (he x hx))
    (fun x hx => Prod.ext_iff.mp
      ((jet_sub (hu x hx.1) (hv x hx.1)).trans (sub_eq_zero.mpr (hb hx)))) z hz)

namespace Delay

variable {d : Delay I} {u v : Ground (I → ℝ)} {K B : Set (V 4)}

private lemma dot_zero (j : Jet1 E) : dot 0 j = 0 := by
  simp [dot]

open MeasureTheory in
private lemma readings_eq {n i}
    (h : ∀ t ∈ first d.span n, ∀ x ∈ cube, d.sensor i t x ≠ 0 →
      u.j1 t x = v.j1 t x) :
    d.readings u n i = d.readings v n i := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (first d.span n) from measurableSet_Icc)]
    with t ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem
    (show MeasurableSet cube from Metric.isClosed_closedBall.measurableSet)] with x hx
  by_cases hz : d.sensor i t x = 0
  · rw [hz, dot_zero, dot_zero]
  · rw [h t ht x hx hz]

private lemma act_eq
    (h : d.Carries K) {p a : ℝ} (ht : d.count ≠ 0 → d.Timed p)
    (he : ∀ y ∈ K, y 0 ≤ a → u.j1.uncurry y = v.j1.uncurry y)
    (z : V 4) (hz : z ∈ K) (hza : z 0 ≤ a + p) :
    (d.act u).uncurry z = (d.act v).uncurry z := by
  simp only [Ground.uncurry, act, push]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hz' : d.sender i (z 0) (sp z) = 0
  · rw [hz', smul_zero, smul_zero]
  have hlate := ((ht ((Nat.zero_le _).trans_lt hi).ne').sender i _ _ hz').1
  congr 1
  refine readings_eq fun t hmem x hx hne => ?_
  rw [← Ground.uncurry_tx u.j1, ← Ground.uncurry_tx v.j1]
  apply he _ (h z hz i hi hz' t hmem x hx hne)
  change t ≤ a
  exact hmem.2.trans (by linarith only [hlate, hza])

/-- Causal carrier uniqueness with delay. -/
public theorem unique [PDE.FinitePropagation]
    {l : Ground (LC I ℝ)}
    (hc : IsCompact K)
    (hg : ∀ z ∈ K, (l.uncurry z).good) (hl : ContinuousOn l.uncurry K)
    (hm : ∀ z ∈ K, ContDiffAt ℝ 1 (fun z => (l.uncurry z).a⁻¹) z)
    (hd : d.count ≠ 0 → ∃ p > 0, d.Timed p)
    (hcar : d.Carries K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 2 u.uncurry z)
    (hv : ∀ z ∈ K, ContDiffAt ℝ 2 v.uncurry z)
    (hpast : ∀ z ∈ K, PDE.PastStep (fun z => (l.uncurry z).a⁻¹) K z ∨ z ∈ B)
    (he : EqOn (d.plus l u).uncurry (d.plus l v).uncurry K)
    (hb : EqOn u.j1.uncurry v.j1.uncurry (K ∩ B)) :
    EqOn u.j1.uncurry v.j1.uncurry K := by
  obtain ⟨p, hp, ht⟩ : ∃ p > 0, d.count ≠ 0 → d.Timed p := by
    by_cases hz : d.count ≠ 0
    · obtain ⟨p, hp, ht⟩ := hd hz
      exact ⟨p, hp, fun _ => ht⟩
    · exact ⟨1, one_pos, fun h => False.elim (hz h)⟩

  -- Propagate uniqueness in increments of the signal lag.
  let P (a : ℝ) := ∀ y ∈ K, y 0 ≤ a → u.j1.uncurry y = v.j1.uncurry y
  have step (a : ℝ) (ih : P a) : P (a + p) := by
    have dep : PDE.Depends (fun z => (l.uncurry z).a⁻¹) (K ∩ {z | z 0 ≤ a + p}) B := by
      apply PDE.Depends.forward (hc.inter_right (isClosed_le (continuous_apply _) continuous_const))
      intro z hz
      apply (hpast z hz.1).imp_left
      intro hzK
      apply hzK.inter
      intro v hv _
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (sub_le_self (z 0) (mul_nonneg (le_of_lt ht') hv.le)).trans hz.2
    intro y hy hya
    rw [Ground.uncurry_j1, Ground.uncurry_j1] at hb ⊢
    refine lc_unique dep (fun _ hz => hg _ hz.1)
      (hl.mono inter_subset_left) (fun _ hz => hm _ hz.1)
      (fun _ hz => hu _ hz.1) (fun _ hz => hv _ hz.1) ?_
      (hb.mono (inter_subset_inter_left _ inter_subset_left)) ⟨hy, hya⟩
    intro z hz
    rw [← Ground.uncurry_j2, ← Ground.uncurry_j2]
    apply add_right_cancel (b := (d.act v).uncurry z)
    conv =>
      lhs; rhs; rw [← act_eq hcar ht ih z hz.1 hz.2]
    exact he hz.1

  obtain ⟨b, hbK⟩ := (hc.image (continuous_apply 0)).bddBelow
  obtain ⟨a, hab⟩ := exists_lt b
  have all (n : ℕ) : P (a + n * p) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      intro y hy hya
      exact False.elim (not_le.mpr hab ((hbK (mem_image_of_mem _ hy)).trans hya))
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ ih
  intro y hy
  obtain ⟨n, hn⟩ := exists_nat_ge ((y 0 - a) / p)
  exact all n y hy (sub_le_iff_le_add'.mp ((div_le_iff₀ hp).mp hn))

end Delay

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
