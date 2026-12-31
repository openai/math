module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Weakly tiny fields

These are used for four-wave interaction tests in Mc, in particular to
manage the nonlocal terms: weak smallness suffices against smooth sensors,
whereas pointwise errors must typically be strongly tiny in order to absorb
any finite regularity losses downstream.

Weak smallness here is on one space-time period, to all polynomial orders.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

section
open Stabilization.Branching

open SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Zoom]

structure Faint (P : Hy ℝ) (f : Hy (Ground E)) : Prop where
  fast : Fast P f
  test {l : Hy (Ground (E →L[ℝ] ℝ))} : Slack P l →
    (∫ x in brick 0 P, l.uncurry x (f.uncurry x)) ≺₀[poly] 1

end

/-!
## Elementary integral identities on a brick

Boundary cancellation for periodic fields.
-/

section
namespace Sweep
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_dir {n : ℕ} {a b v : V (n + 1)} {f : V (n + 1) → E}
    (hf : ContDiff ℝ 1 f)
    (hp : ∀ i, Function.Periodic f (Pi.single i (b i - a i))) :
    (∫ x in Icc a b, fderiv ℝ f x v) = 0 := by
  by_cases h : a ≤ b
  swap
  · rw [Icc_eq_empty h, setIntegral_empty]
  let D (i : Fin (n + 1)) (x) := v i • fderiv ℝ f x
  have hd x : ∑ i, D i x (Pi.single i 1) = fderiv ℝ f x v := by
    have hv : ∑ i, v i • (Pi.single i 1 : V (n + 1)) = v := by
      ext j
      simp [← Pi.single_smul, Pi.single_apply]
    simpa only [D, smul_apply, map_sum, map_smul] using congrArg (fderiv ℝ f x) hv
  simp only [← hd]
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b h
    (fun i x => v i • f x) D ∅ countable_empty]
  · apply Finset.sum_eq_zero
    intro i _
    have he (x : V n) : f (i.insertNth (b i) x) = f (i.insertNth (a i) x) := by
      refine Eq.trans (congrArg f ?_) (hp i _)
      ext j
      cases j using Fin.succAboveCases i with
      | _ => simp
    simp only [he, sub_self]
  · exact fun i => (continuous_const.smul hf.continuous).continuousOn
  · exact fun x _ i => (hf.differentiable one_ne_zero x).hasFDerivAt.const_smul _
  · simp only [hd]
    exact ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc

def brickLo : V 4 := tx 0 (fun _ => -(1 / 2))
def brickHi (P : ℝ) : V 4 := tx P (fun _ => 1 / 2)

lemma brick_eq (P : ℝ) : brick 0 P = Icc brickLo (brickHi P) := by
  ext x
  simp only [brick, cube, mem_ofPred, mem_Icc, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num), Real.norm_eq_abs, abs_le,
    forall_and, sp]
  rw [Pi.le_def (x := brickLo), Pi.le_def (y := brickHi P),
    Fin.forall_fin_succ (n := 3), Fin.forall_fin_succ (n := 3)]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

lemma brick_zero_compact (P : ℝ) : IsCompact (brick 0 P) := brick_eq P ▸ isCompact_Icc

lemma brick_volume (P : ℝ) : volume (brick 0 P) = ENNReal.ofReal P := by
  rw [brick_eq, Real.volume_Icc_pi, Fin.prod_univ_succ]
  norm_num [brickLo, brickHi]

variable {P : ℝ} {u : Ground E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma uncurry_periods (ht : Function.Periodic u P) (hs : u.Per univ) (i : Fin 4) :
    Function.Periodic u.uncurry (Pi.single i (brickHi P i - brickLo i)) := by
  intro x
  rw [← tx_sp x]
  cases i using Fin.cases with
  | zero =>
    have : Pi.single 0 (brickHi P 0 - brickLo 0) = (tx P 0 : V 4) := by
      ext j; cases j using Fin.cases <;> simp [brickHi, brickLo]
    rw [this, ← tx_add, add_zero, Ground.uncurry_tx, Ground.uncurry_tx, ht]
  | succ i =>
    have : Pi.single i.succ (brickHi P i.succ - brickLo i.succ) =
        (tx 0 (grid (Pi.single i 1)) : V 4) := by
      ext j; cases j using Fin.cases with
      | zero => simp
      | succ j =>
        by_cases h : j = i
        · subst j; norm_num [brickHi, brickLo, grid]
        · simp [h, grid]
    rw [this, ← tx_add, add_zero, Ground.uncurry_tx, Ground.uncurry_tx]
    exact hs _ trivial _ _

lemma integral_brick_pd_eq_zero (i : Fin 4) (ht : Function.Periodic u P) (hs : u.Per univ)
    (hc : u.Class 1 univ) : (∫ x in brick 0 P, pd i u.uncurry x) = 0 := by
  rw [brick_eq]
  have : ContDiff ℝ 1 u.uncurry :=
    contDiff_iff_contDiffAt.mpr (fun _ => hc.at trivial)
  exact integral_dir this (uncurry_periods ht hs)

variable {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma brick_ibp {v : Ground F}
    (hut : Function.Periodic u P) (hus : u.Per univ) (hu : ContDiff ℝ 1 u.uncurry)
    (hvt : Function.Periodic v P) (hvs : v.Per univ) (hv : ContDiff ℝ 1 v.uncurry)
    (L : E →L[ℝ] F →L[ℝ] G) (i : Fin 4) :
    (∫ x in brick 0 P, L (u.uncurry x) (pd i v.uncurry x))
      = -(∫ x in brick 0 P, L (pd i u.uncurry x) (v.uncurry x)) := by
  let w : Ground G := fun t x => L (u t x) (v t x)
  have hwt : Function.Periodic w P := fun t => by simp only [w, hut t, hvt t]
  have hws : w.Per univ := fun t ht x k => by
    simp only [w, hus t ht x k, hvs t ht x k]
  have hw : w.Class 1 univ := fun _ _ _ =>
    ((L.contDiff.comp hu).clm_apply hv).contDiffAt
  have d x : pd i w.uncurry x =
      L (pd i u.uncurry x) (v.uncurry x) + L (u.uncurry x) (pd i v.uncurry x) :=
    pd_bilinear L (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
  have eq := integral_brick_pd_eq_zero i hwt hws hw
  simp only [d] at eq
  rw [integral_add] at eq
  · exact eq_neg_of_add_eq_zero_right eq
  all_goals
    apply ContinuousOn.integrableOn_compact (brick_zero_compact P)
  · have hd : Continuous (pd i u.uncurry) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((L.continuous.comp hd).clm_apply hv.continuous).continuousOn
  · have hd : Continuous (pd i v.uncurry) :=
      (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((L.continuous.comp hu.continuous).clm_apply hd).continuousOn

end Sweep
end

/-!
## Calculus of weakly tiny fields
-/

section
open scoped SmoothBranching.Ultra.Grow
open Stabilization.Branching

open SmoothBranching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set MeasureTheory
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable [Zoom]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Hy ℝ} {u v : Hy (Ground E)} {w : Hy (Ground F)}

namespace Faint
open scoped SmoothBranching.FilterAll

lemma congr (h : Faint P u) (e : Ev (u = v)) : Faint P v where
  fast := h.fast.congr e
  test {l} g := by
    have a := h.test g
    have : Ev ((∫ x in brick 0 P, l.uncurry x (v.uncurry x)) =
        ∫ x in brick 0 P, l.uncurry x (u.uncurry x)) :=
      filter_all _i => by rw [¡e]
    ugrow [a, this]

theorem zero : Faint P (fun _ _ => (0 : E)) where
  fast := .zero
  test {l} _ := by
    change (∫ x in brick 0 P, l.uncurry x (0 : E)) ≺₀[poly] 1
    simp only [map_zero, integral_zero]
    ugrow []

theorem add (h : Faint P u) (h' : Faint P v) : Faint P (u + v) where
  fast := h.fast.add h'.fast
  test {l} g := by
    have e : Ev ((∫ x in brick 0 P, l.uncurry x ((u + v).uncurry x)) =
        (∫ x in brick 0 P, l.uncurry x (u.uncurry x)) +
          ∫ x in brick 0 P, l.uncurry x (v.uncurry x)) := by
      filter_upwards [g.fast.contDiff 0, h.fast.contDiff 0, h'.fast.contDiff 0] with i b hu hv
      change (∫ x in brick 0 P, l.uncurry x (u.uncurry x + v.uncurry x)) = _
      simp only [map_add]
      exact integral_add
        ((b.continuous.clm_apply hu.continuous).continuousOn.integrableOn_compact
          (Sweep.brick_zero_compact P))
        ((b.continuous.clm_apply hv.continuous).continuousOn.integrableOn_compact
          (Sweep.brick_zero_compact P))
    ugrow [e, h.test g, h'.test g]

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → Ground E)}
    (h : ∀ i ∈ s, Faint P (f i)) : Faint P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem map (h : Faint P u) (L : E →L[ℝ] F) : Faint P (fun t x => L (u t x)) where
  fast := h.fast.map L
  test g := h.test (g.map ((ContinuousLinearMap.compL ℝ E F ℝ).flip L))

theorem apply (h : Faint P u) {a : Hy (Ground (E →L[ℝ] F))} (g : Slack P a) :
    Faint P (fun t x => a t x (u t x)) where
  fast := g.fast.bilinear_one h.fast (.id ..)
  test e := h.test (e.bilinear g (ContinuousLinearMap.compL ℝ E F ℝ))

theorem bilinear (h : Faint P u) (g : Slack P w) (L : E →L[ℝ] F →L[ℝ] G) :
    Faint P (fun t x => L (u t x) (w t x)) :=
  h.apply (g.map L.flip)

theorem const_smul {a : Hy ℝ} (h : Faint P u) (g : a ≲[poly] 1) :
    Faint P (a • u) :=
  h.bilinear (show Slack P (fun _ _ => a) from ⟨a, g, Cycle.const (by ugrow [])⟩)
    (.flip (.lsmul ℝ ℝ))

theorem neg (h : Faint P u) : Faint P (-u) :=
  h.map (-.id ℝ E)

theorem sub (h : Faint P u) (g : Faint P v) : Faint P (u - v) :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem prodMk (h : Faint P u) (g : Faint P w) : Faint P (fun t x => (u t x, w t x)) :=
  ((h.map (.inl ℝ E F)).add (g.map (.inr ℝ E F))).congr (.of_forall (by
    intro i; funext t x; exact Prod.ext (add_zero _) (zero_add _)))

theorem pi {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℝ (H i)] {z : Hy (Ground ((i : ι) → H i))}
    (h : ∀ i, Faint P (fun t x => z t x i)) : Faint P z := by
  classical
  apply (sum (s := Finset.univ) (fun i _ => (h i).map (.single ℝ H i))).congr
  apply Ev.of_forall
  intro i
  funext t x j
  simp

theorem pd (h : Faint P u) (i : Fin 4) :
    Faint P (Ground.curry (SmoothBranching.pd i u.uncurry)) where
  fast := h.fast.pd i
  test {l} g := by
    have e : Ev ((∫ x in brick 0 P, l.uncurry x (SmoothBranching.pd i u.uncurry x))
        = -(∫ x in brick 0 P, SmoothBranching.pd i l.uncurry x (u.uncurry x))) :=
      filter_all _i => Sweep.brick_ibp (¡g.fast.time) (¡g.fast.space)
        (¡(g.fast.contDiff 1)) (¡h.fast.time) (¡h.fast.space) (¡(h.fast.contDiff 1)) (.id ..) i
    have a := h.test (g.pd i)
    simp only [Ground.uncurry_curry] at a ⊢
    ugrow [e, a]

theorem j1 (h : Faint P u) : Faint P u.j1 :=
  h.prodMk (pi fun i => h.pd i)

theorem j2 (h : Faint P u) : Faint P u.j2 := by
  refine h.j1.prodMk (pi fun i => pi fun j => ?_)
  have hs := (h.pd j).pd i
  simp only [Ground.uncurry_curry] at hs
  exact hs

theorem pair {ι : Type} [Fintype ι] {u v : Hy (Ground (ι → ℝ))}
    (h : Faint P u) (g : Slack P v) : brickPair 0 P u v ≺₀[poly] 1 := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
  exact h.test (g.map L.flip)

end Faint

lemma Tiny.faint (h : Tiny P u) (hp : P ≲[poly] 1) : Faint P u where
  fast := h.fast
  test {l} g := by
    obtain ⟨A, ha, hu⟩ := h
    have b : ‖∫ x in brick 0 P, l.uncurry x (u.uncurry x)‖ ≲[poly] A := by
      apply Budget.Bound.norm_setIntegral (.of_forall (Sweep.brick_zero_compact P).measure_lt_top)
      intro x _
      simp only [measureReal_def, Sweep.brick_volume, ENNReal.toReal_ofReal']
      have : ‖l.uncurry x (u.uncurry x)‖ ≲[poly] (1 : ℝ) * A := (g.fast.clm hu).bound x
      have hm : Ev (|max P 0| ≤ |P|) := .of_forall
        ((abs_of_nonneg (le_max_right P 0)).le.trans (max_le (le_abs_self _) (abs_nonneg _)))
      ugrow [hp, this, hm]
    ugrow [b, ha]

end

/-!
## Cycle estimate on transpose coefficients
-/

namespace Cycle
open scoped Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.WJ SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {P A : Hy ℝ} {B : Budget}

private theorem sum' {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (I → Ground E)}
    (h : ∀ i, Cycle B A P (f i)) : Cycle B A P (fun t x => ∑ i, f i t x) :=
  (sum (s := Finset.univ) (fun i _ => h i)).congr
    (.of_forall (by intro; funext t x; simp))

variable {I : Type} [Fintype I] {l : Hy (Ground (LC I ℝ))}

private theorem flip {f : Hy (Ground (Matrix I I ℝ))} (h : Cycle B A P f) :
    Cycle B A P (fun t x => (f t x)ᵀ) := by
  refine pi fun i => .pi fun j => (h.apply j).apply i

theorem formal [DecidableEq I] (h : Cycle B A P l) :
    Cycle B A P (LC.formal l) := by
  have a := h.map (.fst ..)
  have b := (h.map (.snd ..)).map (.fst ..)
  have c := (h.map (.snd ..)).map (.snd ..)
  have da : Cycle B A P (LC.divAg l) := by
    unfold LC.divAg
    refine pi fun j => sum' fun i => ((a.pd i).apply i).apply j
  have d (i) := (da.apply i).map (.toSpanSingleton ℝ (1 : Matrix I I ℝ))
  have r : Cycle B A P (LC.remainder l) :=
    .pi fun i => (b.apply i).sub (d i)
  exact a.prodMk ((pi fun i => ((d i).sub (r.apply i)).flip).prodMk
    (c.sub (sum' fun i => (r.pd i).apply i)).flip)

end Cycle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
