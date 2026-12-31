module

public import OAI.AlgebraicGeometry.Langlands.Betti.Run.Cartan
public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Subst

/-! Cylinder plot coordinates. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Run

open scoped ContDiff
open Blade

variable {m n : ℕ}

def cyl (n : ℕ) : (ℂ × V n) ≃L[ℂ] V (n+1) :=
  .ofFinrankEq (by simp [V, Module.finrank_prod, add_comm])

def lane (t : ℂ) (z : V n) := cyl n (t,z)

def up (n : ℕ) := lane 1 (0 : V n)

def time : V (n+1) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ..).comp (cyl n).symm.toContinuousLinearMap

def space : V (n+1) →L[ℂ] V n :=
  (ContinuousLinearMap.snd ..).comp (cyl n).symm.toContinuousLinearMap

@[simp] lemma time_lane (t : ℂ) (z : V n) : time (lane t z) = t :=
  congrArg Prod.fst ((cyl n).symm_apply_apply _)
@[simp] lemma space_lane (t : ℂ) (z : V n) : space (lane t z) = z :=
  congrArg Prod.snd ((cyl n).symm_apply_apply _)

lemma advance (t : ℝ) (z : V n) :
    lane 0 z + t • up n = lane t z := by
  rw [up, lane, lane, lane, ← Complex.coe_smul, ← map_smul, ← map_add]
  simp

lemma lane_analytic (t : ℂ) (z : V n) : AnalyticAt ℂ (lane t) z :=
  ((cyl n).toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod analyticAt_id)

def edge (n : ℕ) : V n →L[ℝ] V (n+1) :=
  ((cyl n).toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.inr ..)

lemma lane_deriv (t : ℂ) (z : V n) : fderiv ℝ (lane t) z = edge n :=
  ((((cyl n).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv

def switch (g : V m → V n) (x : V (m+1)) :=
  lane (time x) (g (space x))

def rail (L : V m →L[ℝ] V n) : V (m+1) →L[ℝ] V (n+1) :=
  ((cyl n).toContinuousLinearMap.restrictScalars ℝ).comp
    ((time.restrictScalars ℝ).prod (L.comp (space.restrictScalars ℝ)))

lemma rail_up (L : V m →L[ℝ] V n) : rail L (up m) = up n := by
  change lane (time (lane 1 _)) (L (space (lane 1 0))) = _
  rw [time_lane, space_lane, map_zero]; rfl

lemma rail_edge (L : V m →L[ℝ] V n) :
    (rail L).comp (edge m) = (edge n).comp L := by
  ext x : 1
  change lane (time (lane 0 x)) (L (space (lane 0 x))) = _
  rw [time_lane, space_lane]; rfl

variable {g : V m → V n} {x : V m}

lemma switch_lane (g : V m → V n) (t : ℂ) (x : V m) :
    switch g (lane t x) = lane t (g x) := by simp [switch]

lemma switch_analytic (hg : AnalyticAt ℂ g x) (t : ℂ) :
    AnalyticAt ℂ (switch g) (lane t x) :=
  ((cyl n).toContinuousLinearMap.analyticAt _).comp
    ((time.analyticAt _).prod
      ((show AnalyticAt ℂ g (space (lane t x)) by rwa [space_lane]).comp (space.analyticAt _)))

lemma switch_deriv (hg : AnalyticAt ℂ g x) (t : ℂ) :
    fderiv ℝ (switch g) (lane t x) = rail (fderiv ℝ g x) := by
  have h : HasFDerivAt g (fderiv ℝ g x) ((space.restrictScalars ℝ) (lane t x)) := by
    change HasFDerivAt _ _ (space _)
    rw [space_lane]
    exact hg.restrictScalars.differentiableAt.hasFDerivAt
  exact (((cyl n).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp (lane t x)
    ((time.restrictScalars ℝ).hasFDerivAt.prodMk
      (h.comp _ (space.restrictScalars ℝ).hasFDerivAt))).fderiv

abbrev OnLane (f : V (n+1) → Blade (n+1)) (y : V n) :=
  OnTrack (up n) f (lane 0 y)

def sprint (f : V (n+1) → Blade (n+1)) :=
  Blade.subst (lane 0) (shadow (up n) f)

variable {f : V (n+1) → Blade (n+1)} {y : V n}

lemma sprint_cd (h : OnLane f y) :
    ContDiffAt ℝ ∞ (sprint f) y :=
  subst_cd (lane_analytic ..).restrictScalars.contDiffAt (shadow_cd h)

lemma sprint_rule (hg : AnalyticAt ℂ g x) (h : OnLane f (g x)) {a : V (m+1) → Blade (m+1)}
    (c : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      a (lane t x) = Blade.subst (switch g) f (lane t x)) :
    sprint a x = pull (fderiv ℝ g x) (sprint f (g x)) := by
  rw [sprint, sprint, Blade.subst, Blade.subst, lane_deriv, lane_deriv,
    shadow_pull (rail (fderiv ℝ g x)) (rail_up _) h]
  · rw [← pull_comp, ← pull_comp, rail_edge]
  · intro t ht
    rw [advance, advance, c t ht, Blade.subst, switch_lane, switch_deriv hg]

lemma d_sprint (h : OnLane f y)
    (c : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → δ .id f (lane t y) = 0) :
    δ .id (sprint f) y = Blade.subst (lane 1) f y - Blade.subst (lane 0) f y := by
  have e : lane 0 y + up n = lane 1 y := by simpa using advance 1 y
  rw [sprint, d_subst _ (shadow_cd h), Blade.subst, d_shadow h,
    e,map_sub,Blade.subst,Blade.subst,lane_deriv,lane_deriv]
  · intro t ht
    rw [advance, c t ht]
  · exact Filter.Eventually.of_forall fun _ => (lane_analytic ..).restrictScalars.contDiffAt

end OAI.AlgebraicGeometry.Langlands.Betti.Run
