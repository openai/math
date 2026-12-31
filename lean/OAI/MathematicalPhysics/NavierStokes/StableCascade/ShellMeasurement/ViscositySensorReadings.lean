module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ShellMeasurement.Pocket
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Viscosity sensor readings

Paper IV GR. Define the signal of a velocity report: pair in space
with the shell probe and integrate in time against one of three fixed,
spaced bumps (the Glass tips). These three readings must be effective
both on ordinary reports and on model ones.

* `delta_represents`: model signal is given by literal readings on representatives.
* `echo`: one shell point controls the signal even after time-averaging,
  by the size of its *time-averaged* trace (no absolute values inside).
* `Vine` (last section): the detector property, proved in `Cabin` using
  `delta_represents` and the adjoint coupon identity of `Pocket`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ShellMeasurement

open Analysis.AsymptoticField MemoryGeometry CapsuleExposure _root_.MeasureTheory Filter Set Metric
open scoped BoundedContinuousFunction ContDiff Topology FastNormed FastCol FastVector

/-! ## Time bumps -/

@[expose] section

structure Bump (j : Fin 3) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg (t) : 0 ≤ f t
  supp : Function.support f ⊆ LocalizedVorticity.Glass.tips j
  mass : (∫ t in (0 : ℝ)..1, f t) = 1

/-- Unit bump at a tip. -/
def phi (j : Fin 3) := Classical.epsilon (Bump j)

end

section
open LocalizedVorticity.Glass

lemma phi_bump (j : Fin 3) : Bump j (phi j) := by
  let i := atTip j
  let x := (tick i + tick (i + 1)) / 2
  have hx : middle i ∈ 𝓝 x := by
    apply Icc_mem_nhds <;> unfold x <;> linarith only [tick_lt i]
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hx
  let f : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hs : Function.support (f.normed volume) ⊆ tips j :=
    f.support_normed_eq (μ := volume) ▸ sub
  apply Classical.epsilon_spec
  refine ⟨_, f.contDiff_normed, f.nonneg_normed, hs, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero, f.integral_normed]
  intro t ht
  by_contra he
  obtain ⟨ha, hb⟩ := tips_subset j (hs he)
  exact ht ⟨lt_trans (by norm_num) ha, hb.le.trans (by norm_num)⟩

variable (j : Fin 3)

lemma phi_inside : Function.support (phi j) ⊆ Ioo 0.137 0.143 :=
  (phi_bump j).supp.trans (tips_subset j)

lemma compact_phi : HasCompactSupport (phi j) :=
  .of_support_subset_isCompact isCompact_Icc (phi_bump j).supp

lemma cad_phi : IsCad (phi j) := by
  have hc := (phi_bump j).smooth.continuous
  have hh := compact_phi j
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hh
  have hl : Tendsto (phi j) (cocompact ℝ) (𝓝 0) := hh.tendsto
  exact .ofContinuous hc ⟨_, hl.mono_left atTop_le_cocompact⟩ ⟨_, hl.mono_left atBot_le_cocompact⟩

end

/-! ## Ordinary readings -/

@[expose] section
abbrev Leaf (a : Root) := Sol 1000200 a.L
abbrev Paper (a : Root) := SmTime 1000200 a.L

/-- Reading on an ordinary report. -/
def read (a : Root) (j : Fin 3) (u : Paper a) : ℝ :=
  ∫ t in (0 : ℝ)..1, phi j t * sample a (u t)
end

section
variable (a : Root)

/- We exchange spatial and temporal probes in a Banach space. -/
private abbrev B := R3 →ᵇ R3

private lemma sample_le {v : B} {m : ℝ} (bound : ∀ x ∈ perBox a.L, ‖pocket a x‖ * ‖v x‖ ≤ m) :
    ‖sample a v‖ ≤ m * volume.real (perBox (d := 3) a.L) :=
  norm_setIntegral_le_of_norm_le_const (volume_perBox_lt_top _) fun x hx =>
    (norm_dot_le ..).trans (bound x hx)

private def space : B →L[ℝ] ℝ :=
  let hi (v : B) := dot_integrable a.L (pocket_smooth a).continuous v.continuous
  let l : B →ₗ[ℝ] ℝ := {
    toFun := fun v => sample a v
    map_add' := fun v w => by
      simp only [sample, BoundedContinuousFunction.add_apply, dot_add_right]
      exact integral_add (hi v) (hi w)
    map_smul' := fun c v => by
      simp only [sample, BoundedContinuousFunction.smul_apply, dot_smul_right]
      exact integral_const_mul _ _
  }
  l.mkContinuousOfExistsBound <| by
    obtain ⟨m, b⟩ := (isCompact_closure_perBox a.L).exists_bound_of_continuousOn
      (pocket_smooth a).continuous.continuousOn
    refine ⟨_, fun v => (sample_le a (m := m * ‖v‖) ?_).trans_eq (mul_right_comm ..)⟩
    intro x hx
    exact mul_le_mul_of_nonneg (b x (subset_closure hx)) (v.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _)

private def forget : Leaf a →L[ℝ] B :=
  LinearMap.mkContinuous {
    toFun := fun f => .ofNormedAddCommGroup f f.smooth.continuous ‖f‖ f.norm_apply_le
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } 1 fun f => (BoundedContinuousFunction.norm_le_of_nonempty.mpr f.norm_apply_le).trans_eq
    (one_mul _).symm

/-- Spatial reading on snapshots of a raw fax, as a CLM. -/
def touch : Leaf a →L[ℝ] ℝ := (space a).comp (forget a)

lemma touch_apply (f : Leaf a) : touch a f = sample a f := by rfl

variable (j : Fin 3)
variable {a} in
private def path (u : Paper a) : Cad B :=
  Cad.mk (fun t => phi j t • forget a (u t))
    (((cad_phi j).prod (u.isCad.map (forget a).continuous)).map continuous_smul)

private def average : Paper a →ₗ[ℝ] B :=
  (Cad.ii 0 1).toLinearMap.comp ({
    toFun := path j
    map_add' := fun _ _ => Cad.ext fun _ => by simp [path, smul_add]
    map_smul' := fun c u => Cad.ext fun t => by
      change phi j t • forget a (c • u t) = c • phi j t • forget a (u t)
      rw [map_smul, smul_comm]
  } : Paper a →ₗ[ℝ] Cad B)

/- The signal can be computed on the temporal average field. -/

private lemma average_eq (u : Paper a) :
    average a j u = ∫ t in (0 : ℝ)..1, path j u t :=
  Cad.ii_apply 0 1 (path j u)

private lemma norm_average (u : Paper a) : ‖average a j u‖ ≤ ‖u‖ := by
  have h := phi_bump j
  rw [average_eq]
  change ‖∫ t in (0 : ℝ)..1, phi j t • forget a (u t)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall ?_)
    ((h.smooth.continuous.mul (continuous_const (y := ‖u‖))).intervalIntegrable _ _)).trans ?_
  · intro t _
    rw [norm_smul, Real.norm_of_nonneg (h.nonneg t)]
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x =>
        ((u t).norm_apply_le x).trans (u.norm_apply_le t)) (h.nonneg _)
  · simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_mul_const, h.mass, one_mul]

private def signal : Paper a →L[ℝ] ℝ :=
  (space a).comp ((average a j).mkContinuous 1
    (fun u => (norm_average a j u).trans_eq (one_mul _).symm))

variable {a} (u : Paper a)

private lemma commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : B →L[ℝ] E) :
    g (average a j u) = ∫ t in (0 : ℝ)..1, g (path j u t) := by
  rw [average_eq]
  exact (g.intervalIntegral_comp_comm ((path j u).intervalIntegrable ..)).symm

private lemma signal_eq : signal a j u = read a j u := by
  refine (commute j u (space a)).trans (intervalIntegral.integral_congr ?_)
  exact fun t _ => map_smul (space a) _ _

/- `point`: sample the path at any one point, in coordinate form. -/
private def atCoord (x : R3) : B →L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv ..).toContinuousLinearMap.comp
    (BoundedContinuousFunction.evalCLM _ x)

private def point (x : R3) :=
  (path j u).map _ (atCoord x).continuous

private lemma point_int (x : R3) :
    (∫ t in (0 : ℝ)..1, point j u x t) = (average a j u x).ofLp :=
  (commute j u (atCoord x)).symm

private def band (a : Root) := {x : R3 | ‖x‖ ∈ Icc (a.ρ / 2) a.ρ}

/-- Witness bound on a finite paper. -/
private lemma witness (h : Ready a)
    (hp : JetBoundOn 0 1 1 (pocket a) univ (a.L ^ 3)) :
    ∃ x ∈ band a, ‖signal a j u‖ ≤ a.L ^ 6 * ‖average a j u x‖ := by
  let v := average a j u
  have hc : IsCompact (band a) :=
    (isCompact_closedBall 0 a.ρ).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have filled : (band a).Nonempty := by
    refine ⟨a.ρ • unitVec 0, ?_⟩
    change ‖_‖ ∈ Icc _ _
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg h.pos.le]
    exact ⟨half_le_self h.pos.le, le_rfl⟩
  obtain ⟨x, hx, high⟩ := hc.exists_isMaxOn filled v.continuous.norm.continuousOn
  refine ⟨x, hx, (sample_le a (v := v) (m := a.L ^ 3 * ‖v x‖) ?_).trans_eq ?_⟩
  · intro y _
    by_cases he : pocket a y = 0
    · rw [he, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg h.L.le _) (norm_nonneg _)
    exact mul_le_mul (hp y trivial).norm_le (high (h.shell he)) (norm_nonneg _) (pow_nonneg h.L.le _)
  · rw [real_volume_perBox h.L, mul_right_comm, ← pow_add]

end

/-! ## Bumps in the model -/

variable [Scale]

/-- Time bump in the model. -/
def tip (j : Fin 3) : MCad 𝓡 :=
  MCad.lift fun _ => Cad.mk _ (cad_phi j)

lemma tip_represents (j : Fin 3) : Represents (fun _ => Cad.mk _ (cad_phi j)) (tip j) :=
  MCad.represents_lift (PolyGrowth.const _)

lemma tip_inside {j} {t} (ht : tip j t ≠ 0) : t ∈ Ioo 0.137 0.143 := by
  have hn := (Rep.atSeq (tip_represents j) t).ev_ne_zero ht
  have hp := hn.mono fun _ he => phi_inside j he
  rw [← Hyper.std_ofScientific, ← Hyper.std_ofScientific 143]
  exact ⟨Hyper.mk_lt_iff.mpr (hp.mono fun _ e => e.1),
    (Hyper.Transfer.form_lt _ _ _ _ t.mk_seq rfl).mpr (hp.mono fun _ e => e.2)⟩

/-! ## Model readings -/

variable [p : Params]
open HarmonicTransfer

/-- Signal functionals on model reports. Nothing here includes the detector gain. -/
def delta (j : Fin 3) : Fax.X →L[𝓡] 𝓡 :=
  cLin _ _ (fun i => signal (Root.system i) j)

variable [Separated p]

abbrev sideFee := ‖(cpowN (p.S 218)) ^ 6‖

private lemma delta_desc (j) :
    LinDesc (delta j) (fun i => signal (Root.system i) j) sideFee := by
  refine cLin_desc _ _ _ ((represents_cpowN _).pow 6) ?_
  filter_upwards [eventually_ready, eventually_pocket 0] with i h hp
  have hpos := pow_nonneg h.L.le 6
  refine ContinuousLinearMap.opNorm_le_bound _ hpos (fun u => ?_)
  obtain ⟨x, _, hx⟩ := witness j u h hp
  exact hx.trans (mul_le_mul_of_nonneg_left
    (((average _ _ _).norm_coe_le_norm _).trans (norm_average ..)) hpos)

theorem delta_represents (j) {f : Fax.X} {u} (h : Represents u f) :
    Represents (fun i => read (Root.system i) j (u i)) (delta j f) :=
  ((delta_desc j).rep h).congr (holds_of_all fun _ => signal_eq ..)

omit [Separated p] in
private lemma locate {x : RepresentativeSequence R3} (h : Ev i, x i ∈ band (Root.system i)) :
    ∃ y, VRep x y ∧ ‖y‖ = ‖TwoRegionControl.rSide‖ := by
  have r : Represents (fun i => (Root.system i).ρ) TwoRegionControl.rSide := represents_cpowN _
  obtain ⟨y, hy⟩ := VRep.of_poly (r.poly.mono
    (h.mono fun _ hx => hx.2.trans (le_abs_self _)))
  have hi := hy.clen.le r (h.mono fun _ hx => hx.2)
  have lo := r.le ((Represents.ofNat ..).mul hy.clen)
    (h.mono fun _ hx => (div_le_iff₀' (by norm_num)).mp hx.1)
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · rw [← norm_clen]; exact norm_mono (clen_nonneg _) hi
  · refine (norm_mono (cpowN_pos _).le lo).trans_eq ?_
    rw [norm_mul, show ‖(2 : 𝓡)‖ = 1 by trop [], one_mul, norm_clen]

/-- Echo bound: one shell point controls the reading. -/
lemma echo (j : Fin 3) (f : Fax.X) :
    ∃ (y : AsymptoticVector3) (w : MCad AsymptoticVector3), ‖y‖ = ‖TwoRegionControl.rSide‖ ∧
      (∀ t, w t = tip j t • SolX.evalLift (SmTime.trace f t) y) ∧
      ‖delta j f‖ ≤ sideFee * ‖MCad.ii 0 1 w‖ := by
  obtain ⟨u, hu⟩ : ∃ u : ∀ i, Paper (Root.system i), Represents u f := exists_represents f
  obtain ⟨x, pick⟩ := holds_exists.mp <|
    (eventually_ready.and (eventually_pocket 0)).mono fun i h => witness j (u i) h.1 h.2
  obtain ⟨y, hy, yn⟩ := locate (pick.mono fun _ h => h.1)
  have ht {t : Hyper ℝ} {s : RepresentativeSequence ℝ} (ht : Hyper.mk s = t) :
      Represents (fun i => point j (u i) (x i) (s i))
        (tip j t • SolX.evalLift (SmTime.trace f t) y) :=
    (Rep.atCad (tip_represents j) ht).smul
      (SolX.evalLift_represents (by decide) (Rep.atCad (SmTime.trace_represents hu) ht) hy)

  -- So the tested path at this point descends as a model history.
  -- The reps. act on its time-integral via the average field.
  obtain ⟨w, hw⟩ : ∃ w : MCad AsymptoticVector3, Represents (fun i => point j (u i) (x i)) w :=
    poly_iff_represents.mp (MCad.poly_iff.mpr fun _ => (ht rfl).poly)
  have av : VRep (fun i => average _ j (u i) (x i)) (MCad.ii 0 1 w) :=
    (MCad.represents_ii Represents.zero Represents.one hw).congr (holds_of_all fun _ => point_int ..)

  refine ⟨y, w, yn, fun t => ?_, ?_⟩
  · exact (Rep.atSeq hw t).eq (ht t.mk_seq)
  · have bound := ((delta_desc j).rep hu).cmag.le
      (((represents_cpowN (p.S 218)).pow 6).mul av.clen) (pick.mono fun i hx => hx.2)
    simpa only [norm_mul, norm_clen] using norm_mono_cmag bound

theorem delta_congr {f g : Fax.X}
    (e : EqOn (SmTime.trace f) (SmTime.trace g) (Ioo 0.137 0.143)) (j) :
    delta j f = delta j g := by
  obtain ⟨_, w, _, hw, bound⟩ := echo j (f - g)
  have zw : w = 0 := by
    refine MCad.ext fun t => ?_
    rw [hw, MCad.zero_apply]
    by_cases hs : tip j t = 0
    · rw [hs, zero_smul]
    rw [map_sub, MCad.sub_apply, e (tip_inside hs), sub_self,
      ← SolX.evalMap_apply (by decide), map_zero, smul_zero]
  rw [zw, map_zero, norm_zero, mul_zero, map_sub] at bound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp bound)

end StableCascade.ShellMeasurement

end

/-!
## Detector signal criterion

`Vine`: viscosity identifiability request at the main entrance. This is
a tangent criterion. We will use it after eliminating high temporal
frequencies of the environmental input.
-/

@[expose] public noncomputable section

namespace StableCascade.ShellMeasurement

open Analysis.AsymptoticField MemoryGeometry CapsuleExposure RegularStages Set
open scoped FastCol FastVector

variable [Scale] [Params]

abbrev gain (e : ℝ) := Real.exp (Expo.visc * e)
abbrev Faint (u : Fax.X) := ∀ j, ‖delta j u‖ ≤ gain (-1.085)

/-- Velocity diagnostic interval. -/
abbrev session := Ico (0.13425 : Hyper ℝ) 0.143

def Clear (w : Sky.X) : Prop :=
  w.2.1 = 1 ∧ ∀ t ∈ session, SmTime.trace w.1 t = 0

def Quiet (b : Bell.X) : Prop :=
  ∀ t ∈ session, ‖SmTime.trace b t‖ ≤ gain (-1.085)

class Vine [Width] [Gates] : Prop where
  injective {w : Dot Sky.X} {seed u} :
    (Gates.enter .early).At ⦗w, seed⦘ u →
    Clear w.val → Quiet w.vel.1 → Faint u.vel → ‖w.vel.2.1‖ ≤ gain (-0.05)

end StableCascade.ShellMeasurement

end

end OAI.MathematicalPhysics.NavierStokes
