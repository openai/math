module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.BeatGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Bounded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Estimates on beat grids

Soft/Mild polynomial bounds on smooth/distributional grids.
We give their differential algebra. Slot products are computed
modulo negligible errors. Also helpers for working with demodulation
and complexifications. Main lemmas:

* Soft/Mild properties and Mild.bilinear
* Convolution (also mode_convolution)
* mode derivative and pure modes
* smooth composition preserves Soft near a limit
* Soft.chain_estimate: chain rule for a demodulated mode,
  with the Hessian pairing for a mixed mode
* Soft.mode_limit, Rooted, Colored for tracking bounds and convergence.

Work with grid coefficients pointwise (inside a lambda over
the underlying domain); modeC/modeD and slotC/slotD are shorthands
for this. Through j k means mode k is needed to get mode j.

For Cx-valued modes, open the Probes scope to enable norms (the
real action through complex scalars wouldn't be definitionally
equal to the Cx real action; we need this original one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Stab.Port.Beat
open scoped Ultra.Grow

open Filter Set Topology MeasureTheory
open Ultra Distr
open Generic (K K_poly poly step step_tiny)
open scoped FastInstances FastInstances.Normed

open Grid
open Complex (I)

/-! ## Neighborhoods -/

lemma ev_all {ι : Type*} [Finite ι] {P : Hy (ι → Prop)}
    (h : ∀ i, Ev (P i)) : Ev (∀ i, P i) :=
  eventually_all.mpr h

namespace Nearby

variable {E : Type} [TopologicalSpace E]
  {x : E} {p : Hy (E → Prop)} {y : Hy E}

lemma eventually (h : Nearby x p) : ∀ᶠ z in 𝓝 x, Nearby z p :=
  local_eventually h

lemma ev (h : Nearby x p) (hy : Near (𝓝 x) y) : Ev (p y) :=
  local_ev h hy

lemma here (h : Nearby x p) : Ev (p x) := h.ev (.const _)

variable [(𝓝 x).IsCountablyGenerated]

lemma of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (p y)) : Nearby x p :=
  exists_set_of_near p h

lemma ev_nhds (h : Nearby x p) (hy : Near (𝓝 x) y) : Ev (∀ᶠ z in 𝓝 y, p z) :=
  ev_nhds_of_near p (fun _ => h.ev) hy

end Nearby

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {x : E} {y : Hy E} {b : Budget} {r : Hy ℝ}

/-! ## Oscillations -/

lemma osc_plus (s t : ℝ) : osc (s + t) = osc s * osc t := by
  simp only [osc, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]

lemma osc_abs (t : ℝ) : ‖osc t‖ = 1 := by simp [osc, Complex.norm_exp]

lemma sm_osc {t : ℝ} : Sm osc t :=
  .of_forall fun _ => (Complex.ofRealCLM.contDiff.contDiffAt.neg.mul contDiffAt_const).cexp

variable [FiniteDimensional ℝ E]

lemma osc_cb {p : Hy (E → ℝ)} (h : CB b p x 1) :
    CB b (fun t => osc (p t)) x 1 := by
  refine h.lift fun z hz => ?_
  have h₀ : SmoothJetAt b 1 osc (p z - p z) := by
    simpa only [sub_self] using (sm_osc.cb.mono_budget b.base_le).sjet (.const 0)
  have hr : ‖osc (p z)‖ ≲[b] 1 := by
    simpa only [osc_abs] using b.of_bound (Bound.const 1)
  have h₁ := (hz.sub (.const hz.val)).comp_left h₀
  have h₂ := h₁.mul (.const hr)
  simpa only [← osc_plus, sub_add_cancel, one_mul] using h₂

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.grid_const {c : Hy ℝ} (hc : c ≲[b] r) :
    CB b (fun _ => c) x r :=
  .const (by ugrow [hc])

variable {a : E → Bool → ℝ} {j : Option Bool}

lemma demod_cb (ha : Sm (carrier a j) x) :
    CB poly (fun t => demod (a t) j) x 1 :=
  osc_cb ((CB.grid_const K_poly).smul (ha.cb.mono_budget poly.base_le)).mul_one

/-! ## Grid bounds

Soft and Mild have parallel closure properties, via CB and DB
respectively. To make estimates, use coefficient bounds on pointwise
expressions. Their openness also follows.
-/

lemma one_const [UIdx] (i b : Bool) (w : F) : one i b (fun _ _ => w) = 0 := by
  cases i <;> simp [one_eq, Grid.single, base]

lemma two_const [UIdx] (b c : Bool) (w : F) : two b c (fun _ _ => w) = 0 := by
  simp [two_eq, Grid.single, one_const]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.grid_eq {f g : Hy (E → F)}
    (h : CB b f x r) (e : ∀ [UIdx], ∀ t, g t = f t) : CB b g x r :=
  h.congr fun _ _ => .of_forall (e _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.grid_eq
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f g : Hy (Sq (E → F))}
    (h : DB b f x r) (e : ∀ [UIdx] [RIdx], ∀ t, g t = f t) : DB b g x r :=
  h.congr fun _ _ => .of_forall (e _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.grid_step {f : Hy (E → F)} (h : CB poly f x 1) :
    CB poly (fun t => step • f t) x step :=
  ((CB.grid_const .rfl).smul h).mul_one

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.grid_step
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f : Hy (Sq (E → F))} (h : DB poly f x 1) :
    DB poly (fun t => step • f t) x step :=
  (h.const_smul .rfl).mul_one

namespace Soft

variable {u v : Hy (Grid (E → F))}

lemma point (h : Soft u x) (s) (hs : s ⊆ axes) (b c) :
    CB poly (fun t => coef s b c (fun i j => u i j t)) x 1 :=
  (h s hs b c).grid_eq fun _ => (coef_apply ..).symm

lemma of_point
    (h : ∀ s ⊆ axes, ∀ b c, CB poly (fun t => coef s b c (fun i j => u i j t)) x 1) :
    Soft u x :=
  fun s hs b c => (h s hs b c).grid_eq fun _ => coef_apply ..

lemma base (h : Soft u x) : CB poly (Grid.base u) x 1 :=
  (h _ (Finset.empty_subset _) false false).grid_eq fun t =>
    congrFun (coef_base ..).symm t

lemma first (h : Soft u x) (k b) :
    CB poly (fun t => one k b (fun i j => u i j t)) x 1 :=
  h.point _ (spoke_subset k) b b

lemma both (h : Soft u x) (b c) :
    CB poly (fun t => two b c (fun i j => u i j t)) x 1 :=
  h.point _ le_rfl b c

lemma by_face (h : CB poly (Grid.base u) x 1)
    (h₁ : ∀ k b, CB poly (fun t => one k b (fun i j => u i j t)) x 1)
    (h₂ : ∀ b c, CB poly (fun t => two b c (fun i j => u i j t)) x 1) :
    Soft u x := by
  refine of_point fun s hs b c => ?_
  rcases cases_axes hs with rfl | ⟨k,rfl⟩ | rfl
  · exact h.grid_eq fun _ => coef_base ..
  · exact (h₁ k (if k then c else b)).grid_eq fun _ => coef_spoke ..
  · exact h₂ b c

lemma eventually (h : Soft u x) : ∀ᶠ y in 𝓝 x, Soft u y :=
  (h.base.eventually.and ((eventually_all.mpr fun k => eventually_all.mpr fun b =>
    (h.first k b).eventually).and (eventually_all.mpr fun b => eventually_all.mpr fun c =>
    (h.both b c).eventually))).mono fun _ p => by_face p.1 p.2.1 p.2.2

lemma const {f : Hy (E → F)} (h : CB poly f x 1) : Soft (fun _ _ => f) x :=
  by_face h (fun _ _ => CB.zero.grid_eq fun _ => one_const ..)
    (fun _ _ => CB.zero.grid_eq fun _ => two_const ..)

lemma add (h : Soft u x) (g : Soft v x) :
    Soft (fun i j t => u i j t + v i j t) x :=
  of_point fun s hs b c => ((h.point s hs b c).add (g.point s hs b c)).grid_eq fun t =>
    map_add (coefL ..) (fun i j => u i j t) (fun i j => v i j t)

lemma sub (h : Soft u x) (g : Soft v x) :
    Soft (fun i j t => u i j t - v i j t) x :=
  of_point fun s hs b c => ((h.point s hs b c).sub (g.point s hs b c)).grid_eq fun t =>
    map_sub (coefL ..) (fun i j => u i j t) (fun i j => v i j t)

lemma clm (h : Soft u x) (L : F →L[ℝ] G) : Soft (fun i j t => L (u i j t)) x :=
  of_point fun s hs b c => ((h.point s hs b c).clm L).grid_eq fun _ => coef_map ..

lemma prodMk {w : Hy (Grid (E → G))} (h : Soft u x) (g : Soft w x) :
    Soft (fun i j t => (u i j t, w i j t)) x :=
  of_point fun s hs b c => ((h.point s hs b c).prodMk (g.point s hs b c)).grid_eq fun _ =>
    Prod.ext (coef_map _ _ _ (LinearMap.fst ℝ F G) _).symm
      (coef_map _ _ _ (LinearMap.snd ℝ F G) _).symm

lemma vertex_sub (h : Soft u x) (i j) :
    CB poly (fun t => u i j t - Grid.base u t) x step := by
  have s (k b) : CB poly (fun t => single k b u t - Grid.base u t) x step :=
    (h.first k b).grid_step.grid_eq fun t => by
      rw [single_eq, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, one_apply]
  cases i <;> cases j
  · exact CB.zero.grid_eq fun _ => sub_self _
  · exact s true _
  · exact s false _
  · rename_i b c
    refine ((h.first false b).grid_step.add ((h.first true c).add
      ((h.both b c).grid_step.mono step_tiny.bound)).grid_step).grid_eq fun t => ?_
    rw [sub_eq_iff_eq_add', Pi.add_apply, ← add_assoc]
    exact pair_eq b c (fun i j => u i j t)

lemma vertex (h : Soft u x) (i j) : CB poly (u i j) x 1 :=
  (h.base.add ((h.vertex_sub i j).mono step_tiny.bound)).grid_eq fun _ =>
    (add_sub_cancel ..).symm

end Soft

namespace Mild

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {u v : Hy (Grid (Sq (E → F)))}

lemma point (h : Mild u x) (s) (hs : s ⊆ axes) (b c) :
    DB poly (fun t => coef s b c (fun i j => u i j t)) x 1 :=
  (h s hs b c).grid_eq fun _ => (coef_apply ..).symm

lemma of_point
    (h : ∀ s ⊆ axes, ∀ b c, DB poly (fun t => coef s b c (fun i j => u i j t)) x 1) :
    Mild u x :=
  fun s hs b c => (h s hs b c).grid_eq fun _ => coef_apply ..

lemma base (h : Mild u x) : DB poly (fun t => Grid.base u t) x 1 :=
  (h _ (Finset.empty_subset _) false false).grid_eq fun t =>
    congrFun (coef_base (fun i j => u i j) _ _).symm t

lemma first (h : Mild u x) (k b) :
    DB poly (fun t => one k b (fun i j => u i j t)) x 1 :=
  h.point _ (spoke_subset k) b b

lemma both (h : Mild u x) (b c) :
    DB poly (fun t => two b c (fun i j => u i j t)) x 1 :=
  h.point _ le_rfl b c

lemma by_face (h : DB poly (fun t => Grid.base u t) x 1)
    (h₁ : ∀ k b, DB poly (fun t => one k b (fun i j => u i j t)) x 1)
    (h₂ : ∀ b c, DB poly (fun t => two b c (fun i j => u i j t)) x 1) :
    Mild u x := by
  refine of_point fun s hs b c => ?_
  rcases cases_axes hs with rfl | ⟨k,rfl⟩ | rfl
  · exact h.grid_eq fun _ => coef_base ..
  · exact (h₁ k (if k then c else b)).grid_eq fun _ => coef_spoke ..
  · exact h₂ b c

lemma eventually (h : Mild u x) : ∀ᶠ y in 𝓝 x, Mild u y :=
  (h.base.eventually.and ((eventually_all.mpr fun k => eventually_all.mpr fun b =>
    (h.first k b).eventually).and (eventually_all.mpr fun b => eventually_all.mpr fun c =>
    (h.both b c).eventually))).mono fun _ p => by_face p.1 p.2.1 p.2.2

lemma const {f : Hy (Sq (E → F))} (h : DB poly f x 1) : Mild (fun _ _ => f) x :=
  by_face h (fun _ _ => DB.zero.grid_eq fun _ => one_const ..)
    (fun _ _ => DB.zero.grid_eq fun _ => two_const ..)

lemma add (h : Mild u x) (g : Mild v x) :
    Mild (fun i j => fun t => u i j t + v i j t) x :=
  of_point fun s hs b c => ((h.point s hs b c).add (g.point s hs b c)).grid_eq fun t =>
    map_add (coefL ..) (fun i j => u i j t) (fun i j => v i j t)

lemma sub (h : Mild u x) (g : Mild v x) :
    Mild (fun i j => fun t => u i j t - v i j t) x :=
  of_point fun s hs b c => ((h.point s hs b c).sub (g.point s hs b c)).grid_eq fun t =>
    map_sub (coefL ..) (fun i j => u i j t) (fun i j => v i j t)

lemma clm (h : Mild u x) (L : F →L[ℝ] G) : Mild (fun i j => fun t => L (u i j t)) x :=
  of_point fun s hs b c => ((h.point s hs b c).clm L).grid_eq fun _ => coef_map ..

lemma prodMk {w : Hy (Grid (Sq (E → G)))} (h : Mild u x) (g : Mild w x) :
    Mild (fun i j => fun t => (u i j t, w i j t)) x :=
  of_point fun s hs b c => ((h.point s hs b c).prodMk (g.point s hs b c)).grid_eq fun _ =>
    Prod.ext (coef_map _ _ _ (LinearMap.fst ℝ F G) _).symm
      (coef_map _ _ _ (LinearMap.snd ℝ F G) _).symm

lemma vertex_sub (h : Mild u x) (i j) :
    DB poly (fun t => u i j t - Grid.base u t) x step := by
  have s (k b) : DB poly
      (fun t => single k b (fun i j => u i j) t - Grid.base (fun i j => u i j) t) x step :=
    (h.first k b).grid_step.grid_eq fun t => by
      rw [single_eq, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, one_apply]
  cases i <;> cases j
  · exact DB.zero.grid_eq fun _ => sub_self _
  · exact s true _
  · exact s false _
  · rename_i b c
    refine ((h.first false b).grid_step.add ((h.first true c).add
      ((h.both b c).grid_step.mono step_tiny.bound)).grid_step).grid_eq fun t => ?_
    rw [sub_eq_iff_eq_add', Pi.add_apply, ← add_assoc]
    exact pair_eq b c (fun i j => u i j t)

lemma vertex (h : Mild u x) (i j) : DB poly (u i j) x 1 :=
  (h.base.add ((h.vertex_sub i j).mono step_tiny.bound)).grid_eq fun _ =>
    (add_sub_cancel ..).symm

end Mild

/-! ## Locality and differentiation -/

lemma Soft.mild [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {u : Hy (Grid (E → F))} (h : Soft u x) : Mild (fun i j => u i j) x :=
  fun s hs b c => (h s hs b c).db

namespace Soft

variable {u v : Hy (Grid (E → F))}

lemma congr (h : Soft u x)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ i j, v i j y = u i j y)) :
    Soft v x :=
  of_point fun s hs b c => (h.point s hs b c).congr fun y hy =>
    (e y hy).mono fun p => congrArg _ (funext fun i => funext (p i))

lemma ev_sm (h : Soft u x) (hy : Near (𝓝 x) y) :
    Ev (∀ i j, Sm (u i j) y) :=
  ev_all fun i => ev_all fun j => (h.vertex i j).hsm.ev hy

lemma fderiv [FiniteDimensional ℝ F] (h : Soft u x) :
    Soft (fun i j => fderiv ℝ (u i j)) x :=
  of_point fun s hs b c => (h s hs b c).fderiv.congr fun _ hy =>
    (h.ev_sm hy).mono fun p => (fderiv_coef (fun i j => (p i j).diff) ..).symm

lemma pull [FiniteDimensional ℝ G] {p : Hy (G → E)} {p₀ : G → E} {z : G}
    (h : Soft u (p₀ z)) (hp : CNear p p₀ z) :
    Soft (fun i j => u i j ∘ p) z :=
  of_point fun s hs b c => (h.point s hs b c).comp hp

end Soft

section

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {u v : Hy (Grid (Sq (E → F)))}

lemma hsame_pi {ι : Type} [Fintype ι] {f g : Hy (Sq (E → ι → F))}
    (h : ∀ i, HSame x (fun t => f t i) (fun t => g t i)) :
    HSame x f g :=
  .of_ev fun _ hy => (ev_all fun i => (h i).ev hy).mono fun p => .pi p

lemma hsame_grid [FiniteDimensional ℝ F] (h : ∀ i j, HSame x (u i j) (v i j))
    (L : Hy (Grid F →ₗ[ℝ] G)) :
    HSame x (fun t => L (fun i j => u i j t)) (fun t => L (fun i j => v i j t)) := by
  have p : HSame x (fun t i j => u i j t) (fun t i j => v i j t) :=
    hsame_pi fun i => hsame_pi (h i)
  exact .of_ev fun _ hy => (p.ev hy).mono fun q => q.clm L.toContinuousLinearMap

namespace Mild

lemma of_same [FiniteDimensional ℝ F] (e : ∀ i j, HSame x (v i j) (u i j))
    (h : Mild u x) : Mild v x :=
  of_point fun s hs b c => (hsame_grid e (coefL s b c)).db (h.point s hs b c)

lemma congr (h : Mild u x)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ i j, ∀ [RIdx], v i j y = u i j y)) :
    Mild v x :=
  of_point fun s hs b c => (h.point s hs b c).congr fun y hy =>
    (e y hy).mono fun p => congrArg _ (funext fun i => funext fun j => p i j)

lemma ev_weak (h : Mild u x) (hy : Near (𝓝 x) y) :
    Ev (∀ i j, Weak (u i j) y) :=
  ev_all fun i => ev_all fun j => (h.vertex i j).hweak.ev hy

variable [FiniteDimensional ℝ F]

lemma fderiv (h : Mild u x) :
    Mild (fun i j => fderiv ℝ (u i j)) x :=
  of_point fun s hs b c => (h s hs b c).fderiv.congr fun _ hy =>
    (h.ev_weak hy).mono fun p =>
      (fderiv_coef (fun i j => (p i j).reps.cd.differentiableAt (by simp)) ..).symm

variable [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)] [Calculus]

lemma pull {p : Hy (G → E)} {p₀ : G → E} {z : G}
    (h : Mild u (p₀ z)) (hp : CNear p p₀ z)
    (hs : Function.Surjective (_root_.fderiv ℝ p₀ z)) :
    Mild (fun i j => u i j ∘ p) z :=
  of_point fun s he b c => (h.point s he b c).pull_submersion hp hs

end Mild

end

/-! ## Products -/

section
omit [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace 𝕜 H]

def linBL (B : F →L[𝕜] G →L[𝕜] H) : F →ₗ[𝕜] G →ₗ[𝕜] H :=
  (ContinuousLinearMap.coeLM 𝕜).comp B.toLinearMap

@[simp]
lemma linBL_apply (B : F →L[𝕜] G →L[𝕜] H) (v : F) (w : G) :
    linBL B v w = B v w := rfl
end

def contBL [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : F →ₗ[ℝ] G →ₗ[ℝ] H) : F →L[ℝ] G →L[ℝ] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

section
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private lemma db_cross (B : F →L[ℝ] G →L[ℝ] H)
    {f : Hy (E → F)} {g : Hy (Sq (E → G))}
    (h : CB poly f x 1) (k : DB poly g x 1) :
    DB poly (fun t => B (f t) (g t)) x 1 :=
  (k.bilinear h B).mul_one

variable {u : Hy (Grid (E → F))} {v : Hy (Grid (Sq (E → G)))}

private lemma db_spill (h : Soft u x) (k : Mild v x)
    (B : F →L[ℝ] G →L[ℝ] H) (b c : Bool) :
    DB poly (fun t => spill (linBL B) (fun i j => u i j t) (fun i j => v i j t) b c) x 1 :=
  (db_cross B ((h.first false b).add (h.first true c)) (k.both b c)).add
    (db_cross B (h.both b c) (((k.first false b).add (k.first true c)).add
      ((k.both b c).grid_step.mono step_tiny.bound)))

lemma Mild.bilinear (k : Mild v x) (h : Soft u x) (B : F →L[ℝ] G →L[ℝ] H) :
    Mild (fun i j => fun t => B (u i j t) (v i j t)) x :=
  Mild.by_face (db_cross B h.base k.base)
    (fun p b =>
      let t := db_cross B (h.first p b) (k.first p b)
      (((db_cross B h.base (k.first p b)).add (db_cross B (h.first p b) k.base)).add
        (t.grid_step.mono step_tiny.bound)).grid_eq fun _ => one_bilin (linBL B) ..)
    (fun b c =>
      let t := (db_cross B h.base (k.both b c)).add (db_cross B (h.both b c) k.base)
      let d := (db_cross B (h.first false b) (k.first true c)).add
        (db_cross B (h.first true c) (k.first false b))
      ((t.add d).add ((db_spill h k B b c).grid_step.mono step_tiny.bound)).grid_eq fun _ =>
        two_bilin (linBL B) ..)

lemma Mild.clm_apply {L : Hy (Grid (E → G →L[ℝ] H))}
    (k : Mild v x) (h : Soft L x) :
    Mild (fun i j => fun t => L i j t (v i j t)) x :=
  k.bilinear h (.id ℝ _)

end

/-! ## Demodulated slots -/

section
variable [UIdx] (a : E → Bool → ℝ) (j : Option Bool)

abbrev modeC (u : Grid (E → F)) (t : E) : Cx F :=
  mode (a t) j (fun i k => u i k t)

abbrev modeD (u : Grid (Sq (E → F))) [RIdx] (t : E) : Cx F :=
  mode (a t) j (fun i k => u i k t)

variable [NormedSpace ℂ F]

abbrev slotC (u : Grid (E → F)) (t : E) : F :=
  slot (a t) j (fun i k => u i k t)

abbrev slotD (u : Grid (Sq (E → F))) [RIdx] (t : E) : F :=
  slot (a t) j (fun i k => u i k t)
end

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

lemma cb_combine {f : Hy (E → Bool → F)} (h : ∀ i, CB b (fun t => f t i) x r) :
    CB b (fun t => combine (f t)) x r :=
  (h false).add ((h true).clm (.lsmul ℝ ℂ I))

lemma Soft.coeff {u : Hy (Grid (E → F))} (h : Soft u x) (j) :
    CB poly (fun t => Beat.coeff j (fun i k => u i k t)) x 1 := by
  cases j
  · simp only [coeff_none, combine₂]
    exact cb_combine fun b => cb_combine (h.both b)
  · exact cb_combine (h.first _)

lemma Soft.slot {u : Hy (Grid (E → F))} (h : Soft u x) (ha : Sm (carrier a j) x) :
    CB poly (slotC a j u) x 1 :=
  ((demod_cb ha).bilinear (.lsmul ℝ ℂ) (h.coeff j)).mul_one

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma db_combine {f : Hy (Sq (E → Bool → F))} (h : ∀ i, DB b (fun t => f t i) x r) :
    DB b (fun t => combine (f t)) x r :=
  (h false).add ((h true).clm (.lsmul ℝ ℂ I))

variable {u : Hy (Grid (Sq (E → F)))}

lemma Mild.coeff (h : Mild u x) (j) :
    DB poly (fun t => Beat.coeff j (fun i k => u i k t)) x 1 := by
  cases j
  · simp only [coeff_none, combine₂]
    exact db_combine fun b => db_combine (h.both b)
  · exact db_combine (h.first _)

lemma Mild.slot (h : Mild u x) (ha : Sm (carrier a j) x) :
    DB poly (slotD a j u) x 1 :=
  ((h.coeff j).bilinear (demod_cb ha) (.lsmul ℝ ℂ)).mul_one

lemma hsame_slot [FiniteDimensional ℝ F] {v : Hy (Grid (Sq (E → F)))}
    (ha : Sm (carrier a j) x) (h : ∀ i k, HSame x (u i k) (v i k)) :
    HSame x (slotD a j u) (slotD a j v) :=
  (hsame_grid h ((coeffL j).restrictScalars ℝ)).clm_apply
    ((demod_cb ha).clm (.lsmul ℝ ℂ)).hsm

lemma slot_zero [UIdx] (r : Bool → ℝ) (j) : slot r j (0 : Grid F) = 0 := by
  rw [slot, show coeff j (0 : Grid F) = 0 from map_zero (coeffL j), smul_zero]
end

/-! ## Convolution -/

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private lemma db_rem {f : Hy (Sq (E → H))}
    (ha : Sm (carrier a j) x) (h : DB poly f x 1) :
    DB poly (fun t => demod (a t) j • step • f t) x step :=
  (h.grid_step.bilinear (demod_cb ha) (.lsmul ℝ ℂ)).one_mul

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {u : Hy (Grid (E → F))} {v : Hy (Grid (Sq (E → G)))}

lemma convolution_some {k : Bool} (ha : Sm (carrier a (some k)) x)
    (h : Soft u x) (g : Mild v x) (B : F →ₗ[ℂ] G →ₗ[ℂ] H) :
    (fun t => slot (a t) (some k) (fun i j => B (u i j t) (v i j t))) ≈ᵈ[poly, x]
      (fun t => B (base u t) (slotD a (some k) v t) +
        B (slotC a (some k) u t) (base v t)) := by
  have e : DB poly (fun t => combine (fun b =>
      B (one k b (fun i j => u i j t)) (one k b (fun i j => v i j t)))) x 1 :=
    db_combine fun b => db_cross (contBL (B.restrictScalars₁₂ ℝ ℝ)) (h.first k b) (g.first k b)
  exact ⟨step, step_tiny, (db_rem ha e).grid_eq fun _ =>
    sub_eq_iff_eq_add'.mpr (slot_some_bilin ..)⟩

lemma convolution_none (ha : Sm (carrier a none) x)
    (h : Soft u x) (g : Mild v x) (B : F →ₗ[ℂ] G →ₗ[ℂ] H) :
    (fun t => slot (a t) none (fun i j => B (u i j t) (v i j t))) ≈ᵈ[poly, x]
      (fun t => B (base u t) (slotD a none v t) +
        B (slotC a none u t) (base v t) +
        (B (slotC a (some false) u t) (slotD a (some true) v t) +
         B (slotC a (some true) u t) (slotD a (some false) v t))) := by
  have e : DB poly (fun t => combine₂
      (spill (B.restrictScalars₁₂ ℝ ℝ) (fun i j => u i j t) (fun i j => v i j t))) x 1 :=
    db_combine fun b => db_combine (db_spill h g (contBL (B.restrictScalars₁₂ ℝ ℝ)) b)
  exact ⟨step, step_tiny, (db_rem ha e).grid_eq fun _ =>
    sub_eq_iff_eq_add'.mpr (slot_none_bilin ..)⟩

end

/-! ## Real modes -/

-- Like the Cx scope; select the *original* real action,
-- not the one through complex scalars.

namespace Probes
attribute [scoped instance 3000] Cx.normed Cx.instNormedSpaceReal Cx.instNormedSpaceComplex
end Probes
open scoped Probes

def probeCLM (τ : ℂ) : Cx F →L[ℝ] F :=
  (Cx.probe τ).mkContinuous ‖τ‖ fun z => (Cx.norm_probe_le z τ).trans (mul_comm ..).le

def singleCLM : F →L[ℝ] Cx F :=
  Cx.single.mkContinuous 1 (fun z : F => by rw [Cx.norm_single, one_mul])

@[simp]
lemma probeCLM_apply (τ : ℂ) (z : Cx F) : probeCLM τ z = z τ := rfl

@[simp]
lemma singleCLM_apply (z : F) : singleCLM z = Cx.single z := rfl

lemma cb_cx {f : Hy (E → Cx F)} :
    CB b f x r ↔ ∀ τ : ℂ, CB b (fun t => f t τ) x r :=
  ⟨fun h τ => h.clm (probeCLM τ), fun h =>
    (((h 1).clm singleCLM).add (((h (-I)).clm singleCLM).clm (.lsmul ℝ ℂ I))).grid_eq fun _ =>
      Cx.split _⟩

lemma Soft.mode {u : Hy (Grid (E → F))} (h : Soft u x) (ha : Sm (carrier a j) x) :
    CB poly (modeC a j u) x 1 :=
  (h.clm singleCLM).slot ha

section
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma db_cx {f : Hy (Sq (E → Cx F))} :
    DB b f x r ↔ ∀ τ : ℂ, DB b (fun t => f t τ) x r :=
  ⟨fun h τ => h.clm (probeCLM τ), fun h =>
    (((h 1).clm singleCLM).add (((h (-I)).clm singleCLM).clm (.lsmul ℝ ℂ I))).grid_eq fun _ =>
      Cx.split _⟩

lemma Mild.mode {u : Hy (Grid (Sq (E → F)))} (h : Mild u x) (ha : Sm (carrier a j) x) :
    DB poly (modeD a j u) x 1 :=
  (h.clm singleCLM).slot ha

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.HSame.grid_clm {f g : Hy (Sq (E → F))} (h : HSame x f g)
    (L : F →L[ℝ] G) : HSame x (fun t => L (f t)) (fun t => L (g t)) :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.clm L

lemma hsame_mode [FiniteDimensional ℝ F] {u v : Hy (Grid (Sq (E → F)))}
    (ha : Sm (carrier a j) x) (h : ∀ i k, HSame x (u i k) (v i k)) :
    HSame x (modeD a j u) (modeD a j v) :=
  hsame_slot ha (fun i k => (h i k).grid_clm singleCLM)

end

section
variable [UIdx] (A : Bool → ℝ) (k : Option Bool)

lemma mode_add (u v : Grid F) :
    mode A k (u + v) = mode A k u + mode A k v := by
  simp only [mode, Pi.add_apply, map_add, slot]
  exact (congrArg (demod A k • ·) (coeff_add k _ _)).trans (smul_add ..)

lemma mode_const (w : F) : mode A k (fun _ _ => w) = 0 := by
  cases k
  · simp [mode_none, two_const, combine₂, combine]
  · simp [mode_some, one_const, combine]

lemma mode_sub (u v : Grid F) :
    mode A k (u - v) = mode A k u - mode A k v :=
  eq_sub_of_add_eq (by rw [← mode_add, sub_add_cancel])
end

lemma hsame_mode_zero
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [FiniteDimensional ℝ F] {u : Hy (Grid (Sq (E → F)))}
    (ha : Sm (carrier a j) x) (h : ∀ i k, HSame x (u i k) 0) (τ : ℂ) :
    HSame x (fun t => modeD a j u t τ) 0 :=
  ((hsame_mode ha h).grid_clm (probeCLM τ)).trans
    (.of_forall (.of_forall fun _ => congrArg (probeCLM τ) (mode_const ..)))

lemma liftTwo_left (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (z : F) (w : Cx G) (τ : ℂ) :
    liftTwo B (Cx.single z) w τ = B z (w τ) := by
  simp

lemma liftTwo_right (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (z : Cx F) (w : G) (τ : ℂ) :
    liftTwo B z (Cx.single w) τ = B (z τ) w := by
  rw [liftTwo_apply, z.formula τ]
  simp [sub_eq_add_neg]

lemma mode_convolution
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {u : Hy (Grid (E → F))} {v : Hy (Grid (Sq (E → G)))}
    (ha : Sm (carrier a j) x) (h : Soft u x) (g : Mild v x)
    (B : F →L[ℝ] G →L[ℝ] H) (τ : ℂ) :
    (fun t => mode (a t) j (fun i k => B (u i k t) (v i k t)) τ) ≈ᵈ[poly, x]
      (fun t => B (base u t) (modeD a j v t τ) +
        B (modeC a j u t τ) (base v t) +
        if j = none then
          liftTwo (linBL B) (modeC a (some false) u t) (modeD a (some true) v t) τ +
          liftTwo (linBL B) (modeC a (some true) u t) (modeD a (some false) v t) τ
        else 0) := by
  have h₁ := h.clm singleCLM
  have h₂ := g.clm singleCLM
  cases j
  · have e := (convolution_none ha h₁ h₂ (liftTwo (linBL B))).clm (probeCLM τ)
    simp only [base, singleCLM_apply, probeCLM_apply, liftTwo_single, Cx.add_apply, liftTwo_left,
      liftTwo_right] at e
    exact e
  · have e := (convolution_some ha h₁ h₂ (liftTwo (linBL B))).clm (probeCLM τ)
    simp only [base, singleCLM_apply, probeCLM_apply, liftTwo_single, Cx.add_apply, liftTwo_left,
      liftTwo_right] at e
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    exact e

/-! ## Differentiating a mode -/

lemma mode_map_probe [UIdx] (A : Bool → ℝ) (k) (L : F →L[ℝ] G) (u : Grid F) (τ : ℂ) :
    mode A k (fun i j => L (u i j)) τ = L (mode A k u τ) :=
  congrArg (fun w : Cx G => w τ) (mode_map A k L.toLinearMap u)

lemma k_pos [UIdx] : 0 < K := lt_max_of_lt_left (by norm_num)

section
omit [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ F] [UIdx] {u : Grid (E → F)}

lemma sm_slot [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (ha : Sm (carrier a j) x) (h : ∀ b c, Sm (u b c) x) :
    Sm (slotC a j u) x := by
  have hs := eventually_all.mpr fun b => eventually_all.mpr (h b)
  exact ((sm_osc.comp (ha.clm (.lsmul ℝ ℝ K))).and hs).mono fun _ p =>
    p.1.smul (cd_lin p.2 ((coeffL j).restrictScalars ℝ))

lemma sm_mode (ha : Sm (carrier a j) x) (h : ∀ b c, Sm (u b c) x) :
    Sm (modeC a j u) x :=
  sm_slot ha (fun b c => (h b c).clm singleCLM)

lemma d_mode (ha : Sm (carrier a j) x) (h : ∀ b c, Sm (u b c) x) (v : E) (τ : ℂ) :
    mode (a x) j (fun b c => fderiv ℝ (u b c) x v) τ =
      fderiv ℝ (fun t => modeC a j u t τ) x v +
        K • fderiv ℝ (carrier a j) x v • modeC a j u x (τ * I) := by
  have e := congrArg (fun z : Cx F => z τ) (d_slot j
    (fun b c => ((h b c).clm singleCLM).diff) ha.diff v)
  have e₁ (b c) :
      fderiv ℝ (fun t => singleCLM (u b c t)) x v = Cx.single (fderiv ℝ (u b c) x v) :=
    DFunLike.congr_fun (singleCLM.hasFDerivAt.comp _ (h b c).diff.hasFDerivAt).fderiv v
  have e₂ : fderiv ℝ (fun t => modeC a j u t τ) x v =
      fderiv ℝ (modeC a j u) x v τ :=
    DFunLike.congr_fun
      ((probeCLM τ).hasFDerivAt.comp _ (sm_mode ha h).diff.hasFDerivAt).fderiv v
  have e₃ (r : ℝ) : τ * (I * (K : ℂ) * r) = K • r • (τ * I) := by
    simp only [Complex.real_smul]
    ring
  rw [e₂]
  simp only [e₁, Cx.add_apply, Cx.smul_apply, e₃, map_smul] at e
  exact e

lemma semi_d_mode (ha : Sm (carrier a j) x) (h : ∀ b c, Sm (u b c) x) (v : E) (τ : ℂ) :
    mode (a x) j (fun b c => K⁻¹ • fderiv ℝ (u b c) x v) τ =
      K⁻¹ • fderiv ℝ (fun t => modeC a j u t τ) x v +
        fderiv ℝ (carrier a j) x v • modeC a j u x (τ * I) := by
  refine (mode_map_probe _ _ (.lsmul ℝ ℝ K⁻¹)
    (fun b c => fderiv ℝ (u b c) x v) τ).trans ?_
  change K⁻¹ • (_ : F) = _
  rw [d_mode ha h, smul_add, inv_smul_smul₀ k_pos.ne']

end

/-! ## Pure distribution modes -/

/-- Indices where a correction for slot j is kept at zero:
base and any other single. -/
inductive Mask (j : Option Bool) : Option Bool → Option Bool → Prop
  | base : Mask j none none
  | row {b : Bool} (h : some false ≠ j) : Mask j (some b) none
  | col {c : Bool} (h : some true ≠ j) : Mask j none (some c)

section
variable [UIdx]

lemma mask_mode (A : Bool → ℝ) {u v : Grid F} (h : ∀ b c, Mask j b c → u b c = v b c)
    (p : Bool) (hp : some p ≠ j) :
    mode A (some p) u = mode A (some p) v := by
  have e₁ : base u = base v := h _ _ .base
  have e₂ (b) : single p b u = single p b v := by
    cases p
    · exact h _ _ (.row hp)
    · exact h _ _ (.col hp)
  simp only [mode_some, one_eq, e₁, e₂]

lemma mask_mode_zero (A : Bool → ℝ) {u : Grid F} (h : ∀ b c, Mask j b c → u b c = 0)
    (p : Bool) (hp : some p ≠ j) :
    mode A (some p) u = 0 :=
  (mask_mode A h p hp).trans (mode_const ..)

lemma mask_stamp {b c} (h : Mask j b c) (z : Cx F) : stamp j z b c = 0 := by
  cases h with
  | base => rfl
  | row h | col h => simp [stamp, pack, h]

/-- Make a mode with real corners. -/
def paint (A : Bool → ℝ) (j : Option Bool) (z : Cx F) : Grid F :=
  stamp j ((demod A j)⁻¹ • z)

lemma mode_paint (A : Bool → ℝ) (j : Option Bool) (z : Cx F) :
    mode A j (paint A j z) = z := by
  rw [paint, mode_stamp, ite_eq_left rfl, smul_inv_smul₀ (demod_ne A j)]

lemma mask_paint (A : Bool → ℝ) {b c} (h : Mask j b c) (z : Cx F) :
    paint A j z b c = 0 :=
  mask_stamp h _
end

lemma inv_demod_cb (ha : Sm (carrier a j) x) :
    CB poly (fun t => (demod (a t) j)⁻¹) x 1 := by
  have e : carrier (-a) j = -carrier a j := by
    funext t
    cases j <;> simp [carrier, angle, add_comm]
  exact (demod_cb (a := -a) (j := j) (e.symm ▸ ha.neg)).grid_eq fun _ => (demod_opp ..).symm

section
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private lemma stamp_mild {f : Hy (Sq (E → Cx F))} (h : DB poly f x 1) (j) :
    Mild (fun b c => fun t => stamp j (f t) b c) x := by
  have hp (b) : DB poly (fun t => part (f t) b) x 1 := by
    cases b
    · exact h.clm (probeCLM 1)
    · exact h.clm (probeCLM (-I))
  refine Mild.by_face DB.zero (fun i b => ?_) (fun b c => ?_)
  · simp only [stamp, one_pack]
    by_cases e : some i = j
    · simpa only [ite_eq_left e] using hp b
    · simp only [ite_eq_right e]
      exact DB.zero
  · simp only [stamp, two_pack]
    by_cases e : none = j ∧ b = false
    · simpa only [ite_eq_left e] using hp c
    · simp only [ite_eq_right e]
      exact DB.zero

lemma paint_mild (ha : Sm (carrier a j) x) {f : Hy (Sq (E → Cx F))} (h : DB poly f x 1) :
    Mild (fun b c => fun t => paint (a t) j (f t) b c) x :=
  stamp_mild (h.bilinear (inv_demod_cb ha) (.lsmul ℝ ℂ)).mul_one j

end

/-! ## Smooth convergence helpers -/

section
variable {f g : Hy (E → F)} {f₀ g₀ : E → F}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_base {s : Hy ℝ} (h : CB b f x r) (hr : r ≺[b] s) :
    CB .base f x s :=
  h.lift fun _ hy => smoothJet (hy.sm_if trivial) fun k =>
    Budget.of_bound _ (Budget.StrictBound.strict
      (fun hg => hr (hg.trans (hy.jet k).bound))).bound

variable [FiniteDimensional ℝ F]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_small (h : CB b f x r) (hr : r ≺[b] 1) :
    CNear f 0 x := by
  refine .of_pointwise (h.beat_base hr) (h.eventually.mono fun z hz =>
    near_nhds_iff.mpr ?_)
  simp only [Pi.zero_apply, dist_zero_right]
  exact Budget.StrictBound.strict fun hg => hr (hg.trans (hz.val (.const z)))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_congr (h : CNear f f₀ x)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (g y = f y))
    (e₀ : g₀ =ᶠ[𝓝 x] f₀) :
    CNear g g₀ x := by
  have he := eventually_near_of_near (fun y => g y = f y) e
  refine .of_pointwise (h.cb.congr e) ?_
  filter_upwards [h.eventually, he, e₀] with z hz he e₀
  rw [e₀]
  exact (hz.near (.const z)).congr ((he _ (.const z)).mono fun h => h.symm)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_adjust (h : CNear g f₀ x)
    (e : CB b (fun t => f t - g t) x r) (hr : r ≺[b] 1) :
    CNear f f₀ x :=
  (h.add (e.beat_small hr)).beat_congr
    (fun _ _ => .of_forall (add_sub_cancel ..).symm)
    (.of_forall fun _ => (add_zero _).symm)

end

omit [FiniteDimensional ℝ E] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_apply
    {f : Hy (E → F →L[ℝ] G)} {f₀ : E → F →L[ℝ] G}
    {g : Hy (E → F)} {g₀ : E → F}
    (h : CNear f f₀ x) (k : CNear g g₀ x) :
    CNear (fun t => f t (g t)) (fun t => f₀ t (g₀ t)) x := by
  have ha : Sm (fun p : (F →L[ℝ] G) × F => p.1 p.2) (f₀ x, g₀ x) :=
    .of_forall fun _ => contDiffAt_fst.clm_apply contDiffAt_snd
  exact ha.cnear.comp (f₀ := fun t => (f₀ t, g₀ t)) (h.prodMk k)

omit [FiniteDimensional ℝ E] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_bin {f : Hy (E → F)} {f₀ : E → F}
    {g : Hy (E → G)} {g₀ : E → G}
    (h : CNear f f₀ x) (k : CNear g g₀ x) (B : F →L[ℝ] G →L[ℝ] H) :
    CNear (fun t => B (f t) (g t)) (fun t => B (f₀ t) (g₀ t)) x :=
  (h.clm B).beat_apply k

/-! ## Chords -/

section
omit [FiniteDimensional ℝ E]
open scoped ContDiff
variable {f : E → F}

lemma sm_chord (hf : Sm f x) : Sm (chord f) (x, x) := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hf
  change ∀ ⦃z⦄, z ∈ Metric.ball x r → ContDiffAt ℝ ∞ f z at hs
  have he := Metric.ball_mem_nhds x hr
  filter_upwards [prod_mem_nhds he he] with p hp
  exact contDiffAt_chord' (fun _ hz =>
    (hs ((convex_ball x r).segment_subset hp.1 hp.2 hz)).fderiv_right (by simp)) (by decide)

variable [CompleteSpace F]

lemma ev_chord {u v : Hy E} (hf : Sm f x) (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    Ev (chord f (u,v) (u-v) = f u - f v) :=
  (hu.prodMk hv).ev (eventually_chord_apply_sub (by
    simpa using hf.cd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)))

lemma chord_second (hf : Sm f x) (w : E) :
    chord (chord f) ((x,x),(x,x)) (w,w) = fderiv ℝ (fderiv ℝ f) x w := by
  have hx := (sm_chord hf).diff.hasFDerivAt.comp (f := fun t => (t,t)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))
  have he : fderiv ℝ f = chord f ∘ (fun t => (t,t)) :=
    funext fun _ => (chord_diag f _).symm
  rw [chord_diag, he]
  exact DFunLike.congr_fun hx.fderiv.symm w

end

/-! ## Raw chain rule

Smooth errors cost one step in the polynomial budget. To compute
with them we temporarily package closeness (CB of difference) and
polynomial boundedness.
-/

private structure Twin (x : E) (p q : Hy (E → F)) : Prop where
  right : CB poly q x 1
  err : CB poly (fun t => p t - q t) x step

namespace Twin

variable {p q : Hy (E → F)}

private lemma refl (h : CB poly p x 1) : Twin x p p :=
  ⟨h, CB.zero.grid_eq fun _ => sub_self _⟩

private lemma left (h : Twin x p q) : CB poly p x 1 :=
  (h.right.add (h.err.mono step_tiny.bound)).grid_eq fun _ => (add_sub_cancel ..).symm

private lemma congr {p' q' : Hy (E → F)} (h : Twin x p q)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (p' y = p y ∧ q' y = q y)) :
    Twin x p' q' :=
  ⟨h.right.congr fun y hy => (e y hy).mono fun he => he.2,
   h.err.congr fun y hy => (e y hy).mono fun he => congrArg₂ _ he.1 he.2⟩

private lemma add {v w : Hy (E → F)} (h : Twin x p q) (g : Twin x v w) :
    Twin x (p + v) (q + w) :=
  ⟨h.right.add g.right, (h.err.add g.err).grid_eq fun _ => add_sub_add_comm ..⟩

private lemma bump {v : Hy (E → F)} (h : CB poly p x 1) (g : CB poly v x step) :
    Twin x (p + v) p :=
  ⟨h, g.grid_eq fun _ => add_sub_cancel_left ..⟩

private lemma prodMk {v w : Hy (E → G)} (h : Twin x p q) (g : Twin x v w) :
    Twin x (fun t => (p t, v t)) (fun t => (q t, w t)) :=
  ⟨h.right.prodMk g.right, h.err.prodMk g.err⟩

private lemma apply {L M : Hy (E → F →L[ℝ] G)} (h : Twin x L M) (g : Twin x p q) :
    Twin x (fun t => L t (p t)) (fun t => M t (q t)) := by
  refine ⟨(h.right.clm_apply g.right).mul_one,
    ((h.err.clm_apply g.left).mul_one.add (h.right.clm_apply g.err).one_mul).grid_eq fun t => ?_⟩
  rw [Pi.add_apply, sub_apply, map_sub, sub_add_sub_cancel]

private lemma comp [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {w : E → F} {f : F → G} (h : Twin x p q)
    (hq : CNear q w x) (hf : Sm f (w x)) :
    Twin x (f ∘ p) (f ∘ q) := by
  have hp := hq.beat_adjust h.err step_tiny
  have hc := (sm_chord hf).cnear.comp (f₀ := fun t => (w t, w t)) (hp.prodMk hq)
  exact ⟨(hf.cnear.comp hq).cb.mono_budget poly.base_le,
    ((hc.cb.mono_budget poly.base_le).clm_apply h.err).one_mul.congr fun _ hy =>
      (ev_chord hf (hp.near hy) (hq.near hy)).mono fun e => e.symm⟩

end Twin

section

variable [FiniteDimensional ℝ F]
  {u : Hy (Grid (E → F))} {w : E → F}
  (hu : Soft u x) (hb : CNear (Grid.base u) w x)
include hu

omit [FiniteDimensional ℝ F] in
private lemma vertex_twin (i k) : Twin x (u i k) (Grid.base u) :=
  ⟨hu.base, hu.vertex_sub i k⟩

include hb

lemma Soft.vertex_near (i k) : CNear (u i k) w x :=
  hb.beat_adjust (hu.vertex_sub i k) step_tiny

variable [FiniteDimensional ℝ G] {f : F → G} (hf : Sm f (w x))
include hf

private lemma one_twin (i b : Bool) :
    Twin x (fun t => one i b (fun c d => f (u c d t)))
      (fun t => fderiv ℝ f (base u t) (one i b (fun c d => u c d t))) := by
  have hv : Twin x (fun t => single i b (fun c d => u c d t)) (base u) := by
    cases i
    · exact vertex_twin hu (some b) none
    · exact vertex_twin hu none (some b)
  have hd := (hv.prodMk (.refl hu.base)).comp (hb.prodMk hb) (sm_chord hf)
  refine (hd.apply (.refl (hu.first i b))).congr fun y hy => ?_
  have he := ev_chord hf ((hb.beat_adjust hv.err step_tiny).near hy) (hb.near hy)
  exact he.mono fun e => ⟨one_secant i b f (fun c d => u c d y) _ e,
    DFunLike.congr_fun (chord_diag f _).symm _⟩

private lemma two_twin (b c : Bool) :
    Twin x (fun t => two b c (fun i j => f (u i j t)))
      (fun t => fderiv ℝ f (base u t) (two b c (fun i j => u i j t)) +
        fderiv ℝ (fderiv ℝ f) (base u t) (one false b (fun i j => u i j t))
          (one true c (fun i j => u i j t))) := by
  have h₁ := (vertex_twin hu (some b) (some c)).prodMk (vertex_twin hu (some b) none)
  have h₀ := (vertex_twin hu none (some c)).prodMk (.refl hu.base)
  have hp := hb.prodMk hb
  have hc := sm_chord hf
  have hd := h₁.comp hp hc
  have hH := (h₁.prodMk h₀).comp (hp.prodMk hp) (sm_chord hc)
  have hr := hu.first false b
  have ht := hu.both b c
  have hv := (Twin.bump hr ht.grid_step).prodMk (.refl hr)
  have t₁ := hd.apply (.refl ht)
  have t₂ := (hH.apply hv).apply (.refl (hu.first true c))
  refine (t₁.add t₂).congr fun y hy => ?_
  have hh := (hu.vertex_near hb (some b) (some c)).near hy
  have hl := (hu.vertex_near hb (some b) none).near hy
  have lh := (hu.vertex_near hb none (some c)).near hy
  have ll := hb.near hy
  filter_upwards [ev_chord hf lh ll, ev_chord hf hh hl,
    ev_chord hc (hh.prodMk hl) (lh.prodMk ll), ll.ev hf.eventually] with _ e₀ e₁ e hf
  exact ⟨two_secant b c f (fun i j => u i j y) _ _ _ e₀ e₁ e,
    congrArg₂ _ (DFunLike.congr_fun (chord_diag f _).symm _)
      (DFunLike.congr_fun (chord_second hf _).symm _)⟩

/-- Closure of Soft under smooth composition near the limit of the base. -/
lemma Soft.map :
    Soft (fun i k t => f (u i k t)) x :=
  .by_face ((hf.cnear.comp hb).cb.mono_budget poly.base_le)
    (fun i b => (one_twin hu hb hf i b).left)
    (fun b c => (two_twin hu hb hf b c).left)

end

/-! ## Chain rule for modes -/

/-- At value z, feed in a list of modes and get the modes predicted
after applying a smooth function. -/
def chain (f : F → G) (z : F) (v : Option Bool → Cx F) (j : Option Bool) : Cx G :=
  liftOne (fderiv ℝ f z).toLinearMap (v j) +
    if j = none then
      liftTwo (linBL (fderiv ℝ (fderiv ℝ f) z)) (v (some false)) (v (some true))
    else 0

lemma chain_some (f : F → G) (z : F) (v : Option Bool → Cx F) (i : Bool) (τ : ℂ) :
    chain f z v (some i) τ = fderiv ℝ f z (v (some i) τ) := by
  rw [chain, ite_eq_right (by simp), add_zero]; rfl

section
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {u : Hy (Grid (E → F))} {w : E → F}
  (hu : Soft u x) (hb : CNear (Grid.base u) w x)
  {f : F → G} (hf : Sm f (w x))
  (ha : Sm (carrier a j) x)
include hu hb hf ha

/-- Actual mode minus prediction is negligible. Needn't assume
bounded leading amplitudes. -/
lemma Soft.chain_estimate :
    CB poly (fun t => Beat.mode (a t) j (fun i k => f (u i k t)) -
      chain f (Grid.base u t) (fun k => Beat.mode (a t) k (fun i i' => u i i' t)) j) x step := by
  cases j
  · simp only [chain, ↓reduceIte, mode_mixed]
    refine ((demod_cb ha).bilinear (.lsmul ℝ ℂ) ?_).one_mul
    exact cb_combine fun b => cb_combine fun c => (two_twin hu hb hf b c).err.clm singleCLM
  · rename_i i
    simp only [chain, reduceCtorEq, ↓reduceIte, add_zero, mode_single]
    refine ((demod_cb ha).bilinear (.lsmul ℝ ℂ) ?_).one_mul
    exact cb_combine fun b => (one_twin hu hb hf i b).err.clm singleCLM

end

lemma cnear_cx [FiniteDimensional ℝ F] {f : Hy (E → Cx F)} {f₀ : E → Cx F} :
    CNear f f₀ x ↔ ∀ τ : ℂ, CNear (fun t => f t τ) (fun t => f₀ t τ) x :=
  ⟨fun h τ => h.clm (probeCLM τ), fun h =>
    (((h 1).clm singleCLM).add (((h (-I)).clm singleCLM).clm (.lsmul ℝ ℂ I))).beat_congr
      (fun _ _ => .of_forall (Cx.split _)) (.of_forall fun _ => Cx.split _)⟩

lemma liftTwo_near [FiniteDimensional ℝ H]
    {L : Hy (E → F →L[ℝ] G →L[ℝ] H)} {u : Hy (E → Cx F)} {v : Hy (E → Cx G)}
    {L₀ : E → F →L[ℝ] G →L[ℝ] H} {u₀ : E → Cx F} {v₀ : E → Cx G}
    (hL : CNear L L₀ x) (hu : CNear u u₀ x) (hv : CNear v v₀ x) :
    CNear (fun t => liftTwo (linBL (L t)) (u t) (v t))
      (fun t => liftTwo (linBL (L₀ t)) (u₀ t) (v₀ t)) x := by
  have op (τ σ) := (hL.beat_apply (hu.clm (probeCLM τ))).beat_apply (hv.clm (probeCLM σ))
  exact cnear_cx.mpr fun τ => (op 1 τ).add (op (-I) (τ * I))

/-- Inputs needed for a mode: Through j k means k is j or j is mixed. -/
def Through (j k : Option Bool) : Prop := k = j ∨ j = none

lemma Through.refl (j) : Through j j := .inl rfl
lemma Through.full (k) : Through none k := .inr rfl

lemma Through.trans {j k l} (h : Through j k) (g : Through k l) : Through j l := by
  rcases h with rfl | rfl
  · exact g
  · exact .full _

lemma chain_near [FiniteDimensional ℝ G]
    {f : F → G} {z : Hy (E → F)} {z₀ : E → F}
    {v : Hy (E → Option Bool → Cx F)} {v₀ : E → Option Bool → Cx F}
    (hf : Sm f (z₀ x)) (hz : CNear z z₀ x)
    (hv : ∀ k, Through j k → CNear (fun t => v t k) (fun t => v₀ t k) x) :
    CNear (fun t => chain f (z t) (v t) j)
      (fun t => chain f (z₀ t) (v₀ t) j) x := by
  have h₁ : CNear (fun t => liftOne (fderiv ℝ f (z t)).toLinearMap (v t j))
      (fun t => liftOne (fderiv ℝ f (z₀ t)).toLinearMap (v₀ t j)) x :=
    cnear_cx.mpr fun τ =>
      (hf.cnear.fderiv.comp hz).beat_apply ((hv j (.refl j)).clm (probeCLM τ))
  cases j
  · exact h₁.add (liftTwo_near (hf.cnear.fderiv.fderiv.comp hz)
      (hv _ (.full _)) (hv _ (.full _)))
  · simpa only [chain, reduceCtorEq, ↓reduceIte, add_zero] using h₁

lemma Soft.mode_limit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {u : Hy (Grid (E → F))} {w : E → F} {f : F → G}
    (hu : Soft u x) (hb : CNear (Grid.base u) w x)
    (hf : Sm f (w x)) (ha : Sm (carrier a j) x)
    {v : E → Option Bool → Cx F}
    (hv : ∀ k, Through j k → CNear (modeC a k u) (fun t => v t k) x) :
    CNear (modeC a j (fun i l t => f (u i l t))) (fun t => chain f (w t) (v t) j) x :=
  (chain_near (v := fun t k => modeC a k u t) hf hb hv).beat_adjust
    (hu.chain_estimate hb hf ha) step_tiny

/-! ## Packages for applying the chain rule

A Soft grid with a specified smooth limit of the base. Optionally,
we include estimates of order 1 on demodulated modes with respect to
fixed phase functions.
-/

structure Rooted (u : Hy (Grid (E → F))) (w : E → F) (x : E) : Prop where
  soft : Soft u x
  limit : CNear (Grid.base u) w x

structure Colored (a : E → Bool → ℝ) (j : Option Bool)
    (u : Hy (Grid (E → F))) (w : E → F) (x : E) : Prop extends Rooted u w x where
  mode_bound (k : Option Bool) : Through j k → CB .base (modeC a k u) x 1

def Tint (a : E → Bool → ℝ) (j : Option Bool) (x : E) : Prop :=
  ∀ k, Through j k → Sm (carrier a k) x

variable {u : Hy (Grid (E → F))} {v : Hy (Grid (E → G))}
  {w : E → F} {z : E → G}

lemma Soft.rooted [FiniteDimensional ℝ F] (h : Soft u x)
    (he : Ev (Grid.base u = w)) (hw : Sm w x) :
    Rooted u w x :=
  ⟨h, hw.cnear.beat_congr (fun _ _ => he.mono fun p => congrFun p _) .rfl⟩

namespace Rooted

lemma const {p : Hy (E → F)} (hp : CNear p w x) :
    Rooted (fun _ _ => p) w x :=
  ⟨.const (hp.cb.mono_budget poly.base_le), hp⟩

lemma clm (h : Rooted u w x) (L : F →L[ℝ] G) :
    Rooted (fun i j t => L (u i j t)) (fun t => L (w t)) x :=
  ⟨h.soft.clm L, h.limit.clm L⟩

lemma prodMk (h : Rooted u w x) (g : Rooted v z x) :
    Rooted (fun i j t => (u i j t, v i j t)) (fun t => (w t, z t)) x :=
  ⟨h.soft.prodMk g.soft, h.limit.prodMk g.limit⟩

lemma pull [FiniteDimensional ℝ G] {p : Hy (G → E)} {p₀ : G → E} {t : G}
    (h : Rooted u w (p₀ t)) (hp : CNear p p₀ t) :
    Rooted (fun i j => u i j ∘ p) (w ∘ p₀) t :=
  ⟨h.soft.pull hp, h.limit.comp hp⟩

variable [FiniteDimensional ℝ F]

lemma map [FiniteDimensional ℝ G] (h : Rooted u w x)
    {f : F → G} (hf : Sm f (w x)) :
    Rooted (fun i j t => f (u i j t)) (fun t => f (w t)) x :=
  ⟨h.soft.map h.limit hf, hf.cnear.comp h.limit⟩

lemma fderiv (h : Rooted u w x) :
    Rooted (fun i j => fderiv ℝ (u i j)) (fderiv ℝ w) x :=
  ⟨h.soft.fderiv, h.limit.fderiv⟩

end Rooted

namespace Colored

lemma const {p : Hy (E → F)} (hp : CNear p w x) :
    Colored a j (fun _ _ => p) w x :=
  ⟨.const hp, fun _ _ => CB.zero.grid_eq fun t => mode_const _ _ (p t)⟩

lemma probe (h : Colored a j u w x) {k} (hk : Through j k) (τ : ℂ) :
    CB .base (fun t => modeC a k u t τ) x 1 :=
  (h.mode_bound k hk).clm (probeCLM τ)

lemma clm (h : Colored a j u w x) (L : F →L[ℝ] G) :
    Colored a j (fun i k t => L (u i k t)) (fun t => L (w t)) x :=
  ⟨h.toRooted.clm L, fun _ hk => cb_cx.mpr fun τ =>
    ((h.probe hk τ).clm L).grid_eq fun _ => mode_map_probe ..⟩

lemma prodMk (h : Colored a j u w x) (g : Colored a j v z x) :
    Colored a j (fun i k t => (u i k t, v i k t)) (fun t => (w t, z t)) x :=
  ⟨h.toRooted.prodMk g.toRooted, fun _ hk => cb_cx.mpr fun τ =>
    ((h.probe hk τ).prodMk (g.probe hk τ)).grid_eq fun _ => Prod.ext
      (mode_map_probe _ _ (.fst ℝ F G) _ τ).symm (mode_map_probe _ _ (.snd ℝ F G) _ τ).symm⟩

lemma pull [FiniteDimensional ℝ G] {p : G → E} {t : G}
    (h : Colored a j u w (p t)) (hp : Sm p t) :
    Colored (a ∘ p) j (fun i k => u i k ∘ p) (w ∘ p) t :=
  ⟨h.toRooted.pull hp.cnear, fun _ hk => (h.mode_bound _ hk).comp hp.cnear⟩

lemma map [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : Colored a j u w x) (ha : Tint a j x) {f : F → G} (hf : Sm f (w x)) :
    Colored a j (fun i k t => f (u i k t)) (fun t => f (w t)) x :=
  ⟨h.toRooted.map hf, fun _ hk =>
    (h.soft.mode_limit h.limit hf (ha _ hk)
      (v := fun t k => cshadow (modeC a k u) t)
      (fun _ hl => (h.mode_bound _ (hk.trans hl)).cnear)).cb⟩

end Colored

end Stab.Port.Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
