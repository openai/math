module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Eclipse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Breeze
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Mixed fees

For persistence of darkness (Hj1), distributional mixed bounds on
the adjoint tester of unstable return.

Take a grid of stations, frames, row vectors, under cube hypotheses.
Evaluate the cube of unstable returns on a common, compact-in-time
smooth drive. This has polynomial bounds (including mixed coefficients)
by the Green cube estimates; one can use just the Green operator because
we can extract the return at a slice to the past of the excitation
(`Pod.B_early`). The bounds transfer directly to the testers.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra MeasureTheory SmoothBranching.Distr SmoothBranching.Stab.Port.Beat Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped SmoothBranching.FastInstances.Normed SendFast

open SmoothBranching.Generic (poly box)
open Branching.Stab.Port.Grid SmoothBranching.Stab.Port.Grid

/-! ## Testing grids -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]

def onAir (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) : Submodule ℝ (RIdx → E → F) where
  carrier := {u | ∀ x ∈ s, Weak (fun [i : RIdx] => u i) x}
  add_mem' hf hg x hx := (hf x hx).add (hg x hx)
  zero_mem' _ _ := .zero
  smul_mem' c _ hf x hx := (hf x hx).clm (c • ContinuousLinearMap.id ℝ F)

variable {s : Set E} {φ : E → F →L[ℝ] ℝ}

lemma charge_smul {u : Sq (E → F)} (h : ∀ x ∈ s, Weak u x) (test : Test φ s) (c : ℝ) :
    pair (c • u) φ = c • pair u φ := by
  refine (clm_apply_pair u (fun _ => c • ContinuousLinearMap.id ℝ F) φ).trans ?_
  rw [← pair_smul h test]
  congr 1
  ext x v
  simp

def chargeTest (test : Test φ s) : (onAir F s) →ₗ[ℝ] ℝ where
  toFun u := pair (fun [i : RIdx] => u.val i) φ
  map_add' u v := (add_pair u.property v.property test :)
  map_smul' c u := (charge_smul u.property test c :)

lemma fee_coef [UIdx] {u : Grid (Sq (E → F))}
    (h : ∀ i j, ∀ x ∈ s, Weak (u i j) x) (d b c) :
    (∀ x ∈ s, Weak (coef d b c (fun i j => u i j)) x) ∧
    (∀ φ : E → F →L[ℝ] ℝ, Test φ s →
      pair (coef d b c (fun i j => u i j)) φ = coef d b c (fun i j => pair (u i j) φ)) := by
  let v : Grid (onAir F s) := fun i j => ⟨fun k => @u i j k, h i j⟩
  have eq [k : RIdx] : coef d b c (fun i j => u i j) = (coef d b c v).val k :=
    coef_map d b c ((LinearMap.proj k).comp (onAir F s).subtype) v
  simp only [eq]
  exact ⟨(coef d b c v).property, fun φ t => (coef_map d b c (chargeTest t) v).symm⟩

variable {u : Hy (Grid (Sq (E → F)))}

lemma regular_fee (h : ∀ x ∈ s, Mild u x)
    (g : Ev (∀ i j, ∀ x ∈ s, Weak (u i j) x)) (t : Test φ s) (b c) :
    Generic.Regular axes (Grid.cube b c (fun i j => pair (u i j) φ)) := by
  intro d le
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (DB.pair_btest (fun x m => h x m d le b c) t.btest)
  exact g.mono fun p => congrArg norm ((fee_coef p d b c).2 φ t).symm

lemma mild_fee (g : Ev (∀ i j, ∀ x, Weak (u i j) x)) {x}
    (h : ∀ ψ : Hy (E → F →L[ℝ] ℝ), HaloTest ψ x →
      ∀ b c, Generic.Regular axes (Grid.cube b c (fun i j => pair (u i j) ψ))) :
    Mild u x := by
  intro d le b c
  have w : Ev (∀ i j, ∀ t ∈ univ, Weak (u i j) t) :=
    g.mono fun p i j t _ => p i j t
  refine .of_halo .poly (.of_ev fun _ _ => w.mono fun p => (fee_coef p ..).1 _ trivial)
    fun ψ q => .trans (.of_ev_eq ?_) (h ψ q b c d le)
  exact (w.and q.ev_test).mono fun p =>
    congrArg norm ((fee_coef p.1 d b c).2 _ (p.2.mono (subset_univ _)))

end

/-! ## Fees via early return -/

local notation "G" => Ten ℝ
variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
  [Cal.SiteCore] [Tracks] [Stage] [Cusp.Engine]

namespace Weave
open scoped SmoothBranching.Ultra.UPar

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h

lemma ok : b.OK := (h.refit none none).ok
lemma pod : b.Pod := (h.refit none none).pod
lemma oks : Ev (∀ i j, (σ i j).OK) :=
  ev_all fun i => ev_all fun j => (h.refit i j).ok'

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Ground.RegAPI] [MotionAPI]

lemma regular_B {f : Hy (Ground G)} (hf : TameBrief .base f) (i j) :
    Generic.Regular axes ((Grid.cube i j σ).B f) := by
  obtain ⟨s,lo⟩ := hf.past
  obtain ⟨k,hk⟩ := exists_int_lt (s / b.P)
  let m := e.θ.S + 800
  have slice := ((h.deform.organ i j).green_box h.pod.deck.rate h.ok.gap one_pos
    (j := m) (by unfold m; omega) (by unfold m; upar at h.pod.valid.tower)
    ((((hf.full b.r).loud h.pod.pos m).mono (Budget.base_le _)).const_box
      (.of_forall Take.loud_valid) (box axes))).1
  let π : (ℤ → State e.θ) →ₗ[ℝ] State e.θ := -LinearMap.proj k

  -- Project to the early slice and use deck estimates for action and extraction.
  have deck := h.deck i j
  refine Generic.regular_iff_N.mpr <| GBound.box_N
    ((deck.action (deck.get (slice.box_map (.of_forall st_valid) π ?_)) (-k)).box_congr ?_)
    (.const axes.card)
  · rintro z ⟨d,p,q⟩
    refine ⟨d * Green.weight (b.r * b.P) k, p.mono (fun y =>
      st_valid.neg (st_down (Green.full_at y k) (by unfold m; push_cast; linarith))), ?_⟩
    simpa using q.mul (poly.of_bound (.const (Green.weight (b.r * b.P) k)))
  filter_upwards [h.legs i j, hf.brief, lo] with _ leg brief past
  intro _ e'
  obtain ⟨sp, _, per, rate⟩ := leg e'
  symm
  rw [sp.pod.B_early brief k (by rw [per]; exact past.mono ((lt_div_iff₀ h.pod.pos).mp hk).le),
    sp.pod.green_slice_shift (brief.full _), ← map_neg, zpow_neg, ← rate]
  rfl

variable [DawnAPI] [Calculus]

lemma tester {v : V n} {u : Hy (Grid (V n))} (tame : Filament v u) (x) :
    Mild (fun i j => (σ i j).testerB (u i j)) x := by
  have signals := h.oks.mono fun ok i j => DawnAPI.signal (ok i j)
  refine mild_fee (signals.mono fun p i j => ((p i j).rep_B _).weak) (fun φ test i j => ?_)
  obtain ⟨w⟩ := Bib.exists_bib
  have g := h.regular_B (w.tame_halo test.undual) i j
  refine ((g.map dotDual.toContinuousLinearMap).app (tame.reg i j)).congr ?_
  filter_upwards [signals, test.undual.ev_test] with _ p ht
  have eq (k l) := ((p k l).rep_B (u k l)).repeat_pair (p k l).hut w (ht.mono (subset_univ _))
  simp only [dotPair_undual] at eq
  exact fun _ _ => (eq _ _).symm

end Weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
