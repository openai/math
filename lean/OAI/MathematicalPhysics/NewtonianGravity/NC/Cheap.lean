module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Physical
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Drift
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge

/-!
# Laboratory prediction interface

The realization spec includes small-rate prediction (`SlotSpec.predict`).
Here we provide helpers for using the lab in the `Late` calculus. The
laboratory configuration, knobs, etc. may vary with outer parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Three Two Final Filter
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {κ α : Type} {S : Late κ α}
section
variable {D : Dim} {a : α → D.Args}

/-! ## Actual slots -/

variable {A : CB.Alphabet D.d} {E : CB.Engine A}

/-- Cheap evaluation of actual slots with variable tags.

Assume rank 28500 is free (its high knob tends to infinity) and the
rate unit is 1. Use the lab's slot prediction with frozen tag (allowed
to vary with the outer parameter), then unfreeze this finite choice.
-/
lemma Cheap.slot {l : κ → Lab E} {p : (k : κ) → Lab.Physical D (l k)}
    {u : κ → Setup D} {w : κ → Knobs} {c : Bool} {t : α → Lab.Tag E}
    (hp : ∀ᶠ k in S.outer, ∃ M, (p k).Good (u k) (w k) M)
    (hr : S.rate = 1)
    (hw : Tendsto (fun k => (w k).hi 28500) S.outer atTop)
    (ha : Cheap S a) (ht : Free S t)
    (hv : ∀ᶠ k in S.outer, ∃ K, D.Bounded (u k).idx K ∧ ∀ᶠ i in S.fiber k,
      Slot.Valid (u k).idx K (S.L i ^ (-Lab.cost (w k) (t i)))
        ((l k).move c (t i) (S.n i)) (a i)) :
    Cheap S (fun i => let r := (p (S.proj i)).realize c (t i) (S.n i)
                      (r.F (a i), r.G (a i))) := by
  have hl : Tendsto (fun k => (w k).lo 28500) S.outer (𝓝 0) := by
    simp only [Knobs.lo_eq_inv]
    exact tendsto_inv_atTop_zero.comp hw
  obtain ⟨K, hK⟩ := Filter.skolem.mp hv
  refine Cheap.freeze ht (Eventually.of_forall fun _ =>
    ⟨Set.univ, Set.finite_univ, Eventually.of_forall fun _ => Set.mem_univ _⟩) ?_
  intro j
  have pred : ∀ᶠ k in S.outer, Predict ((w k).lo 28500) ((w k).hi 28500) 100
      (Slot.Query (Lab.cost (w k) (j k)) (u k).idx (K k)
        ((l k).move c (j k)) ((p k).realize c (j k))) := by
    filter_upwards [hK, hp] with k hk g
    obtain ⟨_, g⟩ := g
    exact (g.slot ..).predict hk.1
  refine cheap_of_predict pred ?_ hw (.const ()) (ha.on _) ?_
  · intro ε hε
    refine (hl.eventually (gt_mem_nhds hε)).mono fun k hk => ?_
    change _ ≤ ε * S.rate k
    rw [hr, Pi.one_apply, mul_one]
    exact hk.le
  · rw [Late.l_on, eventually_inf_principal]
    simp only [Late.on, Set.mem_ofPred_eq]
    refine S.eventually_l.mpr (hK.mono fun k hk => ?_)
    filter_upwards [hk.2, S.proj_ok k] with i hi eq
    intro hj
    rw [← hj, eq]
    exact ⟨hi, rfl⟩

end

/-! ## Scale of the working section -/

/-- Predict an analytic family and its first derivative from NC access
and estimates with power margins. -/
lemma Cheap.of_parallel {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {s : κ → ℕ → Set E} {f : κ → ℕ → E → F}
    (hf : ∀ᶠ k in S.outer, Lab.Parallel (s k) (f k))
    {x : α → E} (hx : Cheap S x) {d : ℝ} {w : α → ℝ}
    (hw : S.Moderate w)
    (he : AEst S.l x (fun i => S.L i ^ d) (fun i => f (S.proj i) (S.n i)) w)
    (hs : ∀ᶠ i in S.l, Metric.ball (x i) (S.L i ^ d) ⊆ s (S.proj i) (S.n i)) :
    Cheap S (fun i => f (S.proj i) (S.n i) (x i)) ∧
    Cheap S (fun i => fderiv ℝ (f (S.proj i) (S.n i)) (x i)) := by
  suffices h : ∀ y, Cheap S y →
      (∀ᶠ i in S.l, dist (y i) (x i) ≤ S.L i ^ (d - 1)) →
      Cheap S (fun i => f (S.proj i) (S.n i) (y i)) from
    ⟨h x hx (Eventually.of_forall fun _ => (dist_self _).trans_le (S.pow_pos ..).le),
     hx.fderiv he (.rpow _) hw _ h⟩
  intro y hy hb
  have he' := he.move (y := y) (by growth [hb, S.tendsto_L])
  refine hy.transfer (.const ()) (hw.of_isBigO he'.isBigO) ?_
  intro z hz
  have hd : ∀ᶠ i in S.l, dist (z i) (x i) < S.L i ^ d := by
    have hs : ∀ᶠ i in S.l, S.L i ^ (d - 1) + S.L i ^ (d - 1) < S.L i ^ d := by
      growth [S.tendsto_L]
    filter_upwards [hs, hb, hz.symm.le_safe (.rpow (d - 1))] with _ h hi hj
    exact (dist_triangle ..).trans_lt ((add_le_add hj hi).trans_lt h)
  refine ⟨_, hz.aEst he' (.rpow _) hw, ?_⟩
  filter_upwards [hf, S.eventually_l.mp (hs.and hd)] with k hk hv v h C _ hr
  refine (hk (C := C) (S.big k) hr ?_).congr ?_
  · filter_upwards [hv, S.proj_ok k] with i hi eq
    rw [← eq]
    exact hi.1 hi.2
  · exact (S.proj_ok k).mono fun i eq => congrArg (fun k => f k (S.n i) (z i)) eq.symm

open CE
variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}
variable {l : κ → Lab E} {w : κ → Knobs}

/-- Scale and spin derivative. -/
lemma Cheap.scale
    (hl : ∀ᶠ k in S.outer, (l k).Good (w k))
    {p : α → Param} (hp : Cheap S p)
    (hi : ∀ᶠ i in S.l, dist (p i) (l (S.proj i)).ref ≤ (l (S.proj i)).rad / 2) :
    Cheap S (fun i => (l (S.proj i)).s (S.n i) (p i)) ∧
    Cheap S (fun i => sj (l (S.proj i)) (S.n i) (p i)) := by
  let r i := S.L i ^ (-1 : ℝ)
  have he : ∀ᶠ i in S.l,
      ABound (r i) ((l (S.proj i)).s (S.n i)) (p i) 1 ∧
      Metric.ball (p i) (r i) ⊆ (l (S.proj i)).params := by
    refine S.eventually_l.mpr ?_
    filter_upwards [hl, S.eventually_l.mp hi] with k hk hi
    have hlt : ∀ᶠ i in S.fiber k, r i ≤ (l k).rad / 4 := by
      unfold r
      growth [S.tendsto_L_fiber k, hk.rad]
    filter_upwards [hi, hlt, (S.big k).eventually hk.calm, S.proj_ok k] with i hi hlt hc eq
    rw [eq] at hi ⊢
    exact ⟨hc.scale.move (by linarith),
      (Metric.ball_subset_ball' (by linarith [hk.rad])).trans Metric.ball_subset_closedBall⟩
  have je : AEst S.l p r (fun i => (l (S.proj i)).s (S.n i)) (fun _ => 1) := by
    refine ⟨Eventually.of_forall fun _ => S.pow_pos ..,
      1, zero_lt_one, 1, zero_lt_one, he.mono fun i h => ?_⟩
    simp only [one_mul, abs_one]
    exact h.1
  obtain ⟨hs, hd⟩ := hp.of_parallel (s := fun k _ => (l k).params) (f := fun k => (l k).s)
    (hl.mono fun _ h => h.predict.scale) (.const _) je (he.mono fun _ h => h.2)
  exact ⟨hs, hd.clm_apply (.pair .one .zero)⟩

lemma Cheap.pau {x : α → PC d} (hx : Cheap S x) :
    Cheap S (fun i => CE.pau (x i)) := by
  simp only [CE.pau, Prim.bil_apply, Pi.zero_apply,
    zero_mul, sub_zero, one_mul]
  exact Cheap.mul (.div_const .one (.ofNat _))
    (.sum fun i _ => (hx.snd.apply i).mul (hx.fst.apply i))

/-- Readout at unit change. -/
lemma Cheap.unit
    (hl : ∀ᶠ k in S.outer, (l k).Good (w k))
    {x : α → Loc d} (hx : Cheap S x)
    (hi : ∀ᶠ i in S.l, dist (x i).1 (l (S.proj i)).ref ≤ (l (S.proj i)).rad / 2)
    {h} (hh : Cheap S h) (hp : ∀ᶠ i in S.l, h i ≠ 0) :
    Cheap S (fun i =>
      readout ((l (S.proj i)).g (S.n i)) (CE.unit d ((l (S.proj i)).s (S.n i)) (h i)) (x i)) := by
  obtain ⟨hs, hj⟩ := hx.fst.scale hl hi
  have hc : ∀ᶠ i in S.l, Calm (l (S.proj i)) (w (S.proj i)) (S.n i) := by
    refine S.eventually_l.mpr (hl.mono fun k hk => ?_)
    filter_upwards [S.proj_ok k, (S.big k).eventually hk.calm] with i eq hc
    rwa [eq]
  have hu := hh.smul hx.snd
  refine (hu.pair ((hs.mul hu.pau).pair (hj.neg.mul hu.pau))).congr ?_
  filter_upwards [hi, hp, hc] with i hi hp hc
  rw [readout, unit_f _ hp, unit_K, unit_yaw hp (hc.scale_diff hi), sj]

end OAI.MathematicalPhysics.NewtonianGravity.NC
