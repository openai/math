module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Recognizing jets by differentiation on lines

* `of_line_jet`: continuous field of candidate partials, compatible
  with differentiation on lines ⟹ actual partials (and regularity).
  Main ingredient: continuous partials give the total derivative;
  sum first-order expansions along one axis at a time.
* Used for jet convergence; also step-by-step
  recognition in other calculus applications.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped EO

open Filter Topology Metric Asymptotics
open scoped FastAdditive

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem line_shift {f : E → F} {y v : E} {t : ℝ} {d : F}
    (h : HasLineDerivAt ℝ f d (y + t • v) v) :
    HasDerivAt (fun s => f (y + s • v)) d t := by
  have h' : HasDerivAt (fun s : ℝ => f (y + t • v + s • v)) d (t - t) := by
    rw [sub_self]; exact h
  simpa [Function.comp_def, add_assoc, ← add_smul] using
    h'.scomp t (h := fun z => z-t) ((hasDerivAt_id' t).sub_const t)

private theorem line_small {f d : E → F} {x v : E} {g : E → E}
    (h : ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (d y) y v)
    (hc : ContinuousAt d x) (hg : Tendsto g (𝓝 0) (𝓝 x)) (l : E →L[ℝ] ℝ) :
    (fun z => f (g z + l z • v) - f (g z) - l z • d x) =o[𝓝 0] (fun z => z) := by
  apply IsLittleO.trans_isBigO _ (l.isBigO_comp ..)
  rw [isLittleO_iff]
  intro ε hε
  let P y := HasLineDerivAt ℝ f (d y) y v ∧ ‖d y - d x‖ ≤ ε
  have ht : Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝 0) (𝓝 x) := by
    simpa using (tendsto_fst (f := 𝓝 x)).add
      ((tendsto_snd (g := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := v)))
  have hp : ∀ᶠ y in 𝓝 x, P y :=
    h.and ((hc.eventually (closedBall_mem_nhds _ hε)).mono fun _ hi => by
      rw [← dist_eq_norm]; exact hi)
  obtain ⟨s, hs, u, hu, hsu⟩ := mem_prod_iff.mp (ht.eventually hp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  have hl : Tendsto l (𝓝 0) (𝓝 0) := by simpa using l.continuous.tendsto 0
  filter_upwards [hg hs, hl (ball_mem_nhds _ hr)] with z hz hz'
  have hd (t : ℝ) (ht : t ∈ ball 0 r) : P (g z + t • v) :=
    hsu (a := (g z, t)) ⟨hz, hru ht⟩
  have hb := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f (g z + t • v) - t • d x) (f' := fun t => d (g z + t • v) - (1 : ℝ) • d x)
    (fun t ht => ((line_shift (hd t ht).1).sub
      ((hasDerivAt_id' t).smul_const _)).hasDerivWithinAt)
    (C := ε) (fun t ht => by simpa using (hd t ht).2) (mem_ball_self hr) hz'
  rw [sub_right_comm]
  simpa using hb

variable [Axes E ι] [Fintype ι]

theorem hasFDeriv_of_line {f : E → F} {d : ι → E → F} {x : E}
    (h : ∀ i, ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (d i y) y (axis E i))
    (hc : ∀ i, ContinuousAt (d i) x) :
    HasFDerivAt f (∑ i, (Axes.coord i).smulRight (d i x)) x := by
  classical
  have aux (s : Finset ι) :
      (fun (z : E) => f (x + ∑ i ∈ s, Axes.coord i z • axis E i) - f x -
        ∑ i ∈ s, Axes.coord i z • d i x) =o[𝓝 0] (fun (z : E) => z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have ht : Tendsto (fun (z : E) => x + ∑ i ∈ s, Axes.coord i z • axis E i)
          (𝓝 0) (𝓝 x) := by
        have cd : Continuous (fun (z : E) => x + ∑ i ∈ s, Axes.coord i z • axis E i) := by fun_prop
        simpa using cd.tendsto 0
      refine ((line_small (h i) (hc i) ht (Axes.coord i)).add ih).congr_left fun (z : E) => ?_
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_assoc x,
        add_comm (∑ _ ∈ _, _) (Axes.coord i z • axis E i)]
      abel
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa [sum_apply, Axes.expansion] using aux Finset.univ

variable {s : Set E} {k : ℕ∞}

theorem of_line_jet (hs : IsOpen s) (d : List ι → E → F)
    (hc : ∀ w, w.length ≤ k → ContinuousOn (d w) s)
    (hd : ∀ i w, w.length + (1 : ℕ∞) ≤ k →
      ∀ x ∈ s, HasLineDerivAt ℝ (d w) (d (i :: w) x) x (axis E i)) :
    COn k (d []) s ∧ ∀ w : List ι, w.length ≤ k → Set.EqOn (pds w (d [])) (d w) s := by
  have hf w (hw : w.length + (1 : ℕ∞) ≤ k) x (hx : x ∈ s) :
      HasFDerivAt (d w) (∑ i, columnL E F i (d (i :: w) x)) x :=
    hasFDeriv_of_line
      (fun i => eventually_of_mem (hs.mem_nhds hx) fun y hy => hd i w hw y hy)
      (fun i => (hc (i :: w) (by simpa)).continuousAt (hs.mem_nhds hx))
  constructor
  · intro x hx
    have h (n : ℕ) (w : List ι) (hn : (n : ℕ∞) + w.length ≤ k) : CAt n (d w) x := by
      induction n generalizing w with
      | zero => exact contDiffAt_zero.mpr ⟨_, hs.mem_nhds hx, hc w (by simpa using hn)⟩
      | succ n ih =>
        rw [Nat.cast_succ]
        apply CAt.succ_of_hasFDerivAt
          (eventually_of_mem (hs.mem_nhds hx) (hf w (by enat_omega)))
        exact ContDiffAt.sum fun i _ => (ih (i :: w) (by rw [List.length_cons]; enat_omega)).clm _
    exact CAt.of_nat fun n hn => h n [] (by simpa)
  · intro w hw
    induction w with
    | nil => intro; exact fun _ => rfl
    | cons i w ih =>
      intro x hx
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hw
      rw [pds_cons, pd_congr i ((ih (by enat_omega)).eventuallyEq_of_mem
        (hs.mem_nhds hx)), pd_of i (hf w hw x hx)]
      exact ((hf w hw x hx).hasLineDerivAt _).unique (hd i w hw x hx)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
