module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.ExperimentBounds
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CriterionAtFixedViscosity
import OAI.Analysis.Harmonic.SolidHarmonic.Projection
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicChord
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Weight
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Tags.Lattice
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Endgame of the pressure experiment

Having proved a qualitative criterion at actual viscosity,
verify it in the prepared chamber of a factory. We can actually
choose the mesh tweak such that this works for **any** factory
(so we get calibration, preparation, and the experiments simultaneously).

First `Crossing` for the main verification at full degree,
then lowering the degree, and lastly the power budgets and conclusion.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter _root_.MeasureTheory

namespace PressureFeedback
open scoped FastNormed FastVector FastRealJet FastVorticity

/-!
## Tracking responses in one chamber

* Use of the pressure and persistence laws of the factory to obtain
  launch directions and actual response derivatives.
* Reading estimates; parsing the spikes and the low-pass error in
  child time.

This checks the experiment criterion at full port degree. Here the
prices are assumed (a few explicit inequalities); also the requested
signals should fit the pressure law as targets.
-/

namespace Experiment.Crossing

open LocalControl Analysis.AsymptoticField

variable [Params] {u : Index} {R : Rig u} {β : ℝ → Port} {g : ℝ → Ports₂}

/-! ### Price sheet -/

open Age

abbrev ε (u : Index) := (u.P 575)⁻¹

abbrev high (u : Index) := u.F ^ (0.61 : ℝ)

abbrev peak (u : Index) := u.F ^ (0.6 : ℝ)

abbrev old (u : Index) := u.P 556.5

abbrev short (u : Index) := u.F ^ (-0.99 : ℝ)

abbrev cap (u : Index) := high u + u.P 547 + u.n ^ (-0.9 : ℝ)

structure Rates (u : Index) : Prop where
  knob : 1 ≤ u.P 856
  input : 1 ≤ u.F ^ (0.65 : ℝ)
  outer : u.old + u.leakageBudget ≤ old u
  outerErr : u.tol + u.leakageBudget ≤ ε u
  height : peak u + u.leakageBudget ≤ high u
  pulse : short u ≤ ε u / u.n ^ 2 / high u
  primitive : u.n ^ 2 * ((u.tol + u.leakageBudget + cap u * short u) + u.tol) ≤ ε u
  precision : high u + u.P 547 ≤ ε u * u.F ^ (0.74 : ℝ)

/-- Envelope covering all pulses. -/
structure Covers (u : Index) (κ : ℝ → ℝ) : Prop where
  one : ∀ s, 1 ≤ κ s
  pulse : ∀ s, IV.Age.Clock.dn u.n s ∈ u.tags → u.F ^ (0.74 : ℝ) ≤ κ s

lemma err_nonneg (u : Index) : 0 ≤ u.leakageBudget :=
  (inv_pos.mpr (Real.rpow_pos_of_pos u.T_pos _)).le

omit [Params] in
lemma norm_le {E : Type} [SeminormedAddCommGroup E] {x y : E} {A δ : ℝ}
    (hy : ‖y‖ ≤ A) (h : dist x y ≤ δ) :
    ‖x‖ ≤ A + δ :=
  (norm_le_norm_add_const_of_dist_le h).trans (add_le_add_left hy _)

/-! ### Inner reading in parent time -/

open PhysicalTransfer

variable {w : ℝ → VF}

def inner (R : Rig u) (w : ℝ → VF) (c : Bool) : ℝ → Port :=
  R.inward (ChamberPersistence.selfField R.B.L w) c

lemma inner_child (R : Rig u) (c : Bool) :
    (inner R w c) ∘ R.B.down = R.B.inside c w := rfl

lemma inner_cont [KernelTheory] [HarmFrame] (h : R.ResponseEstimate β g w)
    {D : ℝ} (size : R.B.Size D) (c) :
    ContinuousOn (inner R w c) R.B.obs := by
  have cont := Bench.continuousOn_inside size h.regular c
  have maps : MapsTo u.psi R.B.obs R.B.child := by
    have k : IV.Age.Clock.Good u.n := size.clock
    simpa only [IV.Age.Clock.up_one, k.up_last] using!
      (k.up_strict.monotone.mapsTo_Icc (a := 1) (b := IV.Age.Clock.last u.n))
  rw [← inner_child] at cont
  refine (cont.comp u.psi_cd.continuous.continuousOn maps).congr (fun t _ => ?_)
  exact congrArg _ (u.phi_psi t).symm

lemma inward_peak (r : Rates u) (h : R.ResponseEstimate β g w)
    (c) {t} (ht : t ∈ R.B.obs) :
    ‖inner R w c t‖ ≤ high u := by
  obtain ⟨_, score, cl⟩ := h.model
  exact (norm_le (score.through _ ht c) (cl.toward _ ht c)).trans r.height

lemma toward (h : R.ResponseEstimate β g w) (c) {t} (ht : t ∈ R.B.obs \ u.tags) :
    ‖inner R w c t - β t + R.lp g t‖ ≤ u.tol + u.leakageBudget := by
  obtain ⟨_, score, cl⟩ := h.model
  apply norm_le (score.toward _ ht c)
  rw [dist_add_right, dist_sub_right]
  exact cl.toward _ ht.1 c

/-! ### Primitive estimate

Add direct term and subtract target from the inward reading. All
terms are assembled first in *parent* time:

1. using the low pass in place of the direct term: pointwise small
   away from tags, plus spikes of small mass,
2. undoing this substitution: a primitive bound for the difference.

Finally change variables on each subinterval.
-/

omit [Params] in
lemma spikes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b A H δ : ℝ} {Z : Set ℝ}
    (ab : a ≤ b) (len : b - a ≤ 1)
    (int : IntervalIntegrable f volume a b)
    (meas : MeasurableSet Z) (vol : volume Z ≤ ENNReal.ofReal δ)
    (ha : 0 ≤ A) (hh : 0 ≤ H) (hd : 0 ≤ δ)
    (low : ∀ t ∈ Icc a b \ Z, ‖f t‖ ≤ A)
    (all : ∀ t ∈ Icc a b, ‖f t‖ ≤ H) :
    ‖∫ t in a..b, f t‖ ≤ A + H * δ := by
  have finite {S : Set ℝ} (sub : S ⊆ Ioc a b) : volume S < ⊤ :=
    (measure_mono sub).trans_lt measure_Ioc_lt_top
  rw [intervalIntegral.integral_of_le ab, ← integral_inter_add_sdiff meas int.1, add_comm]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_setIntegral_le_of_norm_le_const (finite sdiff_subset)
      (fun t ht => low t ⟨Ioc_subset_Icc_self ht.1, ht.2⟩)).trans ?_
    apply mul_le_of_le_one_right ha
    apply (measureReal_mono sdiff_subset measure_Ioc_lt_top.ne).trans
    simpa [Real.volume_real_Ioc_of_le ab] using len
  · refine (norm_setIntegral_le_of_norm_le_const (finite inter_subset_left)
      (fun t ht => all t (Ioc_subset_Icc_self ht.1))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hh
    exact ENNReal.toReal_le_of_le_ofReal hd ((measure_mono inter_subset_right).trans vol)

lemma primitive [KernelTheory] [HarmTheory] [HarmFrame]
    (r : Rates u) (h : R.ResponseEstimate β g w)
    {D : ℝ} (size : R.B.Size D) (windows : u.Windows) (q : R.QuietLP g)
    (target : Target u β) (cont : Continuous β) (input : R.Inputs g) (c) :
    Primitive R.B.E (R.B.inside c w + (R.B.direct g - β ∘ R.B.down)) (ε u) := by
  let x := inner R w c - β + R.lp g
  let y := R.lp g - R.direct g
  have xi : ContinuousOn x R.B.obs :=
    ((inner_cont h size c).sub cont.continuousOn).add q.continuous
  have charge {a b : ℝ} (ab : a ≤ b) (sub : Icc a b ⊆ R.B.obs) :
      IntervalIntegrable (x - y) volume a b ∧
      ‖∫ t in a..b, (x - y) t‖ ≤ u.tol + u.leakageBudget + cap u * short u + u.tol := by
    have hx : IntervalIntegrable x volume a b := (xi.mono sub).intervalIntegrable_of_Icc ab
    have hy : IntervalIntegrable y volume a b :=
      ((q.continuous.mono sub).intervalIntegrable_of_Icc ab).sub (input.direct_integrable a b)
    have l := sub (left_mem_Icc.mpr ab)
    have v := sub (right_mem_Icc.mpr ab)
    refine ⟨hx.sub hy, ?_⟩
    change ‖∫ t in a..b, x t - y t‖ ≤ _
    rw [intervalIntegral.integral_sub hx hy]
    refine (norm_sub_le ..).trans (add_le_add ?_ (q.primitive a l b v))
    refine spikes ab ((sub_le_sub (v.2.trans u.E_lt_two.le) l.1).trans (by norm_num))
      hx u.measurableSet_tags windows.volume_tags
      (add_nonneg u.tol_pos.le (err_nonneg _)) ?_ (Real.rpow_nonneg u.F_pos.le _)
      (fun t ht => toward h c ⟨sub ht.1, ht.2⟩) (fun t ht => ?_)
    · exact add_nonneg (add_nonneg (Real.rpow_nonneg u.F_pos.le _) (u.P_pos _).le)
        (Real.rpow_nonneg u.n_pos.le _)
    · exact (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans
        (add_le_add (inward_peak r h c (sub ht)) (target.size t (Rig.obs_span (sub ht)))))
        (q.sup t (sub ht)))
  have eq : R.B.inside c w + (R.B.direct g - β ∘ R.B.down) = (x - y) ∘ u.phi := by
    funext s
    change inner R w c (u.phi s) + (R.direct g (u.phi s) - β (u.phi s)) =
      inner R w c (u.phi s) - β (u.phi s) + R.lp g (u.phi s) -
        (R.lp g (u.phi s) - R.direct g (u.phi s))
    abel
  rw [eq]
  let h := size
  refine ⟨Clock.integrable_dn ?_ u.n_pos.ne', fun s hs t ht => ?_⟩
  · rw [IV.Age.Clock.dn_zero, show IV.Age.Clock.dn u.n R.B.E = _ from h.clock.dn_last]
    exact (charge h.E Subset.rfl).1
  change ‖∫ t in s..t, (x - y) (IV.Age.Clock.dn u.n t)‖ ≤ _
  rw [Clock.integral_dn (x - y) u.n_pos.ne', norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (charge (u.phi_strictMono.monotone ht.1)
    (Icc_subset_Icc (h.maps hs).1 (h.maps ⟨hs.1.trans ht.1, ht.2⟩).2)).2
    (sq_nonneg _)).trans r.primitive

/-! ### Applying the response

Disturbances and signals both need the primitive estimate. The
pointwise fit (against the envelope) is for pure signals and in
that case the low pass term disappears. The special return fee
is only for disturbances of exterior type.
-/

lemma direct_zero (R : Rig u) (t) : R.direct 0 t = 0 := by
  simp [Rig.direct, Bench.transfer]

variable {κ : ℝ → ℝ}

lemma err_le (r : Rates u) : u.leakageBudget ≤ ε u :=
  (le_add_of_nonneg_left u.tol_pos.le).trans r.outerErr

lemma travels [KernelTheory] [HarmTheory] [HarmFrame]
    (r : Rates u) (cv : Covers u κ) (h : R.ResponseEstimate β g w)
    {D : ℝ} (size : R.B.Size D) (windows : u.Windows) (q : R.QuietLP g)
    (target : Target u β) (cont : Continuous β) (input : R.Inputs g)
    {sharp : Prop} (pure : sharp → g = 0) :
    R.B.Travels κ w (R.B.direct g - β ∘ R.B.down) (ε u) (old u) (high u) sharp := by
  obtain ⟨_, score, cl⟩ := h.model
  exact {
    regular := h.regular
    leak := h.leak.mono (err_le r)
    inner := primitive r h size windows q target cont input
    outer := fun t ht =>
      (norm_le (score.away _ ⟨Rig.obs_span ht.1, ht.2⟩)
        (cl.away _ (Rig.obs_span ht.1))).trans r.outer
    peak_in := fun c s hs => inward_peak r h c (size.maps hs)
    peak_out := fun t ht =>
      (norm_le (score.peak _ (Rig.obs_span ht)) (cl.away _ (Rig.obs_span ht))).trans r.height
    precise := by
      intro yes c s hs
      obtain rfl := pure yes
      let t := R.B.down s
      have ht := size.maps (size.unit (Ioo_subset_Icc_self hs))
      change ‖inner R w c t + (R.direct 0 t - β t)‖ ≤ _
      rw [direct_zero, zero_sub, ← sub_eq_add_neg]
      have pos : 0 ≤ ε u := (err_nonneg _).trans (err_le r)
      by_cases tag : t ∈ u.tags
      · exact (norm_sub_le ..).trans ((add_le_add (inward_peak r h c ht)
          (target.size _ (Rig.obs_span ht))).trans (r.precision.trans
            (mul_le_mul_of_nonneg_left (cv.pulse s tag) pos)))
      · have lp : R.lp 0 t = 0 := by simp [Rig.lp, direct_zero]
        rw [← add_zero (inner R w c t - β t), ← lp]
        exact (toward h c ⟨ht, tag⟩).trans
          (r.outerErr.trans (le_mul_of_one_le_right pos (cv.one s)))
  }

lemma input (r : Rates u) (hg : R.B.Admissible g) : R.Inputs g where
  measurable := hg.measurable
  start t ht := hg.zero t (ht.trans u.start_lt)
  singular t ht := by rw [hg.zero t ht]; rfl
  gauge t ht := by
    rcases lt_or_ge t 1 with l | l
    · rw [hg.zero t l]
      simp [Bench.regular, VJet.eval]
    · exact hg.gauge _ ⟨l, ht.2⟩
  bound t := (hg.bounded t).trans r.input
  tag t _ := hg.bounded t
  quiet := by
    have em : {t | 1 < ‖g t‖} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t => not_lt.mpr (hg.bounded t)
    simp [em]

lemma zero_target : Target u 0 where
  size _ _ := by simp [(u.P_pos _).le]
  lip _ _ _ _ := by simp [mul_nonneg (u.P_pos _).le dist_nonneg]

lemma calm : R.B.Admissible 0 where
  measurable := aestronglyMeasurable_const
  bounded _ := by simp
  zero _ _ := rfl
  gauge _ _ := by simp [Bench.regular, VJet.eval]

lemma disturbance (r : Rates u) (est : R.ExperimentBounds) (hg : R.B.Admissible g) :
    R.ResponseEstimate 0 g (R.B.response 0 g) := by
  obtain ⟨_, _, z, a⟩ := est.response zero_target
  exact z rfl ▸ a g (input r hg)

/-- Criterion at full port degree. Every requested signal,
read in parent time, should fit the target allowance. -/
theorem passes [KernelTheory] [HarmTheory] [HarmFrame]
    (r : Rates u) (cv : Covers u κ) (windows : u.Windows) (est : R.ExperimentBounds)
    {count : ℕ} {signals : Fin count → ℝ → Port}
    (cont : ∀ i, Continuous (signals i))
    (target : ∀ i, Target u (signals i ∘ u.psi)) :
    R.B.Passes κ signals (ε u) (old u) (high u) where
  reference := (disturbance r est calm).reference
  leak := (disturbance r est calm).baseline_leak.mono (err_le r)
  pulses := Brief.mono (windows.duration.mono u.tags_subset_padded le_rfl) Subset.rfl r.pulse
  disturbance g hg := by
    rw [← sub_zero (R.B.direct g)]
    exact travels r cv (disturbance r est hg) est.setup.toSize windows
      (est.quiet (input r hg)) zero_target continuous_const
      (input r hg) False.elim
  exterior g hg z t ht := by
    have mass : ∫ s in u.start..t, ‖(g s).2‖ = ∫ s in (1 : ℝ)..t, ‖(g s).2‖ := by
      rw [intervalIntegral.integral_of_le (u.start_lt.le.trans ht.1.1),
        intervalIntegral.integral_of_le ht.1.1,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
        (Icc_subset_Icc_left u.start_lt.le)
      intro s hs
      simp [hg.zero s (lt_of_not_ge (fun h => hs.2 ⟨h, hs.1.2⟩))]
    obtain ⟨_, score, cl⟩ := (disturbance r est hg).model
    have mem := Rig.obs_span ht.1
    apply (norm_le (score.return_fee rfl z t ⟨mem, ht.2⟩) (cl.away t mem)).trans
    rw [add_assoc, mass]
    apply add_le_add _ r.outerErr
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (err_nonneg u)).trans r.outer)
      (intervalIntegral.integral_nonneg ht.1.1 (fun _ _ => norm_nonneg _))
  signal i := by
    have in0 : R.Inputs 0 := input r calm
    obtain ⟨v, seed, _, response⟩ := est.response (target i)
    have h := response 0 in0
    refine ⟨v, seed, ?_⟩
    have eq : R.B.direct 0 - (signals i ∘ u.psi) ∘ R.B.down = - signals i := by
      funext s
      change R.direct 0 (u.phi s) - signals i (u.psi (u.phi s)) = - signals i s
      rw [direct_zero, u.psi_phi, zero_sub]
    rw [← eq]
    exact travels r cv h est.setup.toSize windows (est.quiet in0)
      (target i) ((cont i).comp u.psi_cd.continuous) in0 (fun _ => rfl)

end Experiment.Crossing

/-!
## Restricting the criterion to fewer coefficients

This lets us work with the full slot port degree until applying
the criterion. In particular, we still have actual readings with
the weighting and fit at the requested degrees.
-/

section Restrict

variable {d D : ℕ}

namespace VJet

lemma undo_cut (hd : d ≤ D) (j : VJet d) :
    VJet.cut d (VJet.cut D j) = j := by
  rw [VJet.cut_cut _ ((min_le_left _ _).trans hd), VJet.cut_self]

lemma norm_extend (hd : d ≤ D) (j : VJet d) :
    ‖VJet.cut D j‖ = ‖j‖ :=
  le_antisymm (VJet.norm_cut_le ..)
    (by simpa only [undo_cut hd] using VJet.norm_cut_le (VJet.cut D j) d)

lemma translate_extend [HarmTheory] (hd : d ≤ D) (p : R3) (j : VJet d) :
    VJet.translate p (VJet.cut D j) = VJet.cut D (VJet.translate p j) := by
  apply VJet.eval_injective
  funext x
  rw [VJet.eval_translate, VJet.eval_cut _ hd, VJet.eval_cut _ hd, VJet.eval_translate]

-- The fits truly are degree by degree.
open HarmProof
variable [HarmTheory] {v : R3 → R3}

lemma cut_coeff (r : Region) (hd : d ≤ D) (hv : Continuous v) :
    VJet.cut d (r.coeff D v) = r.coeff d v := by
  refine ((r.coeff_iff d hv.continuousOn _).mpr ?_).symm
  intro i m
  rw [VJet.cut_apply, dite_eq_left (by omega)]
  exact (r.coeff_iff D hv.continuousOn _).mp rfl ⟨i, by omega⟩ m

lemma cut_fit (hd : d ≤ D) (hv : Continuous v) :
    VJet.cut d (VJet.fit D v) = VJet.fit d v :=
  cut_coeff .ball hd hv

lemma cut_readOut (hd : d ≤ D) (hv : Continuous v) :
    VJet.cut d (VJet.readOut D v) = VJet.readOut d v :=
  cut_coeff .shell hd hv

lemma cut_read (hd : d ≤ D) (hv : Continuous v) (c) :
    VJet.cut d (VJet.read D c v) = VJet.read d c v := by
  cases c
  · exact cut_fit hd hv
  funext i
  rw [VJet.read_true, ← cut_fit hd hv, VJet.cut_apply, VJet.cut_apply,
    dite_eq_left (by omega), dite_eq_left (by omega)]
  rfl

end VJet

namespace Experiment
open VJet

variable {M N ε : ℝ}

lemma Primitive.project {E} {a : ℝ → VJet D} (ha : Primitive E a ε) (d : ℕ) :
    Primitive E (fun s => VJet.cut d (a s)) ε := by
  refine ⟨⟨(VJet.cut d).integrable_comp ha.1.1,
    (VJet.cut d).integrable_comp ha.1.2⟩, fun s hs t ht => ?_⟩
  dsimp only
  rw [(VJet.cut d).intervalIntegral_comp_comm (Primitive.part ha.1 hs ht)]
  exact (VJet.norm_cut_le ..).trans (ha.2 s hs t ht)

namespace Bench
variable {B : Bench D}

/-! ### Geometry, inputs and responses -/

def pad (D) : Input d →L[ℝ] Input D :=
  (VJet.cut D).prodMap (VJet.cut D)

lemma norm_pad (hd : d ≤ D) (z : Input d) :
    ‖pad D z‖ = ‖z‖ := by
  change max ‖VJet.cut D z.1‖ ‖VJet.cut D z.2‖ = max ‖z.1‖ ‖z.2‖
  rw [norm_extend hd, norm_extend hd]

lemma regular_pad (hd : d ≤ D) (j : VJet d) :
    B.regular (VJet.cut D j) = (B.restrict d).regular j := by
  unfold regular
  rw [VJet.eval_cut _ hd]
  rfl

lemma exterior_pad (hd : d ≤ D) (j : VJet d) (t) :
    B.exterior (VJet.cut D j) t = (B.restrict d).exterior j t := by
  unfold exterior
  rw [VJet.outer_cut _ hd]
  rfl

lemma Setup.restrict (hd : d ≤ D) (h : B.Setup M) (le : M ≤ N) :
    (B.restrict d).Setup N :=
  { h with
    box := ⟨h.box.1, h.box.2.trans le⟩
    aperture := ⟨(inv_anti₀ (h.L.trans_le h.box.2) le).trans h.aperture.1, h.aperture.2⟩
    ext_smooth t ht z := h.ext_smooth t ht (pad D z)
    ext z := h.ext (pad D z)
    ext_sol t ht z := h.ext_sol t ht (pad D z)
    ext_size t ht z := (h.ext_size t ht (pad D z)).trans (by
      rw [norm_pad hd]
      exact mul_le_mul_of_nonneg_right le (norm_nonneg _))
    ext_layer t ht z x hx := by
      rw [← regular_pad hd, ← exterior_pad hd]
      exact h.ext_layer t ht (pad D z) x hx
    ext_ball t ht z x hx := by
      rw [← regular_pad hd]
      exact h.ext_ball t ht (pad D z) x hx }

variable {g : ℝ → Input d}

lemma Admissible.extendsTo (hd : d ≤ D) (hg : (B.restrict d).Admissible g) :
    B.Admissible ((pad D) ∘ g) where
  measurable := (pad D).continuous.comp_aestronglyMeasurable hg.measurable
  bounded t := (norm_pad hd (g t)).trans_le (hg.bounded t)
  zero t ht := by rw [Function.comp_apply, hg.zero t ht, map_zero]
  gauge t ht := by
    change B.regular (VJet.cut D (g t).1) _ = _
    rw [regular_pad hd]
    exact hg.gauge t ht

lemma response_pad (B : Bench D) (g : ℝ → Input d) (f : VF) :
    B.response f ((pad D) ∘ g) = (B.restrict d).response f g := by
  have h (r : ℝ) :
      B.incoming (r • ((pad D) ∘ g)) = (B.restrict d).incoming (r • g) := by
    funext t
    change B.H t + B.extend t (r • pad D (g t)) = _
    rw [← map_smul]
    rfl
  unfold response run
  simp_rw [h]
  rfl

lemma pad_zero (D) : (pad D) ∘ (0 : ℝ → Input d) = 0 :=
  funext fun _ => map_zero (pad D)

lemma baseline_restrict (B : Bench D) (d) :
    (B.restrict d).baseline = B.baseline := by
  have r : (B.restrict d).baseline = B.run B.omega ((pad D) ∘ (0 : ℝ → Input d)) := rfl
  rwa [pad_zero] at r

lemma direct_pad [HarmTheory] (hd : d ≤ D) (g : ℝ → Input d) (s) :
    VJet.cut d (B.direct ((pad D) ∘ g) s) = (B.restrict d).direct g s := by
  change VJet.cut d (B.transfer (B.down s) (VJet.cut D _)) = _
  rw [transfer, translate_extend hd, map_smul, VJet.cut_scale, undo_cut hd]
  rfl

/-! ### Restricting tracks -/

variable [KernelTheory]
variable {w : ℝ → VF}

lemma velocity_continuous (h : B.Size N) (hw : CxPer 2 B.L w B.times)
    {t} (ht : t ∈ B.obs) :
    Continuous (biotSavart B.L (w t)) :=
  (BUC.bsCLM (𝕜 := ℝ) h.L ((hw.slice t (h.observe ht)).buc h.L)).contDiff.continuous

variable [HarmTheory]

lemma cut_inside (hd : d ≤ D) (h : B.Size N) (hw : CxPer 2 B.L w B.times)
    (c) {s} (hs : s ∈ B.child) :
    VJet.cut d (B.inside c w s) = (B.restrict d).inside c w s := by
  rw [inside, innerRead, VJet.cut_scale, cut_read hd]
  · rfl
  · exact ((velocity_continuous h hw (h.maps hs)).comp
      ((continuous_const (y := B.o (B.down s))).add
        (continuous_id.const_smul B.aperture))).const_smul B.n⁻¹

lemma restrict_outside (hd : d ≤ D) (h : B.Size N) (hw : CxPer 2 B.L w B.times)
    {t} (ht : t ∈ B.obs) :
    ‖(B.restrict d).outside w t‖ ≤ ‖B.outside w t‖ := by
  have e : VJet.cut d (B.outside w t) = (B.restrict d).outside w t :=
    cut_readOut hd ((velocity_continuous h hw ht).comp (continuous_id.const_smul B.R))
  rw [← e]
  exact VJet.norm_cut_le ..

variable {κ : ℝ → ℝ} {H : ℝ}

lemma Travels.restrict (hd : d ≤ D) (h : B.Size N)
    {net} {net' : ℝ → VJet d} {sharp}
    (tw : B.Travels κ w net ε M H sharp)
    (eq : ∀ s, VJet.cut d (net s) = net' s) :
    (B.restrict d).Travels κ w net' ε M H sharp where
  regular := tw.regular
  leak := tw.leak
  inner c := ((tw.inner c).project d).congr h.E₀ (by
    intro s hs
    simp only [Pi.add_apply, map_add, cut_inside hd h tw.regular c hs, eq])
  precise p c s hs := by
    rw [← cut_inside hd h tw.regular c (h.unit (Ioo_subset_Icc_self hs)), ← eq, ← map_add]
    exact (VJet.norm_cut_le ..).trans (tw.precise p c s hs)
  outer t ht := (restrict_outside hd h tw.regular ht.1).trans (tw.outer t ht)
  peak_out t ht := (restrict_outside hd h tw.regular ht).trans (tw.peak_out t ht)
  peak_in c s hs := by
    rw [← cut_inside hd h tw.regular c hs]
    exact (VJet.norm_cut_le ..).trans (tw.peak_in c s hs)

theorem Passes.restrict (hd : d ≤ D) (h : B.Size N)
    {count : ℕ} {a : Fin count → ℝ → VJet d}
    (p : B.Passes κ (fun i s => VJet.cut D (a i s)) ε M H) :
    (B.restrict d).Passes κ a ε M H where
  reference := p.reference
  leak := by rw [baseline_restrict]; exact p.leak
  pulses := p.pulses
  disturbance g hg := by
    rw [← response_pad]
    exact (p.disturbance _ (hg.extendsTo hd)).restrict hd h (direct_pad hd g)
  exterior g hg z t ht := by
    rw [← response_pad]
    have ok := hg.extendsTo hd
    have z' t : (pad D (g t)).1 = 0 := (congrArg (VJet.cut D) (z t)).trans (map_zero _)
    apply (restrict_outside hd h (p.disturbance _ ok).regular ht.1).trans
    have step v : ‖(((pad D) ∘ g) v).2‖ = ‖(g v).2‖ := norm_extend hd _
    simpa only [step] using p.exterior _ ok z' t ht
  signal i := by
    obtain ⟨f, hf, tw⟩ := p.signal i
    refine ⟨f, hf, ?_⟩
    rw [← response_pad, pad_zero]
    exact tw.restrict hd h (by simp [undo_cut hd])

end Bench
end Experiment
end Restrict

/-! ## Power budgets and conclusion -/

namespace Experiment

open Analysis.AsymptoticField LocalControl Crossing

section Estimates

variable [p : Params]

open PhysicalTransfer PressureFeedback

-- Room by large powers between each pair of slots we use.
omit [Params] in
lemma gap {a b : ℝ} (u : Index) (h : a * 100 ≤ b) :
    (u.T ^ a) ^ 100 ≤ u.T ^ b := by
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans u.two) h)
  rw [Real.rpow_mul u.T_pos.le, Real.rpow_ofNat]

variable [sep : Separated p]
include sep

lemma ladder (u : Index) :
    2 ≤ u.n ∧
    u.n ^ 100 ≤ u.P 547 ∧
    u.P 547 ^ 100 ≤ u.P 556 ∧
    u.P 556 ^ 100 ≤ u.P 556.5 ∧
    u.P 556.5 ^ 100 ≤ u.P 557 ∧
    u.P 557 ^ 100 ≤ u.P 575 ∧
    u.P 575 ^ 100 ≤ u.P 580 ∧
    u.P 580 ^ 100 ≤ u.P 690 ∧
    u.P 690 ^ 100 ≤ u.P 856 ∧
    u.P 856 ^ 100 ≤ u.bank.small 990 := by
  refine ⟨u.two_n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply gap u; separate

attribute [local trop_rule] Index.F.eq_1 Index.old.eq_1 Index.tol.eq_1

lemma rates (u : Index) : Rates u := by
  constructor <;> pay [ladder u]

lemma slack (u : Index) : u.old ≤ u.P 557 := by
  pay [ladder u]

lemma budget (u : Index) {b : ℝ} (hb : b ≤ p.B 570) :
    Budget (ε u) (old u) (high u) (u.n ^ (-b)) (u.P 557) := by
  have back : u.P 574 ≥ u.n ^ b := by
    refine (Real.rpow_le_rpow_of_exponent_le u.one_lt_n.le hb).trans ?_
    rw [Regime.n, ← Real.rpow_mul u.T_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans u.two) (by separate)
  have g : u.P 574 ^ 100 ≤ u.P 575 := gap u (by separate)
  rw [Real.rpow_neg u.n_pos.le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    pay [ladder u, g, back, Real.rpow_pos_of_pos u.n_pos b]

lemma small (u : Index) {S : ℝ}
    (hs : 0 ≤ S) (s : S ≤ u.n) :
    ε u * (1 + S) < 1 / 2 := by
  pay [ladder u, hs, s]

end Estimates

open PhysicalTransfer

lemma large (C : ℝ) :
    ∀ᶠ u in comap Regime.T atTop, C ≤ u.n :=
  ((tendsto_rpow_atTop (show 0 < Ex.N by norm_num [Ex.N])).comp
    (tendsto_comap : Tendsto Regime.T (comap _ atTop) atTop)).eventually (eventually_ge_atTop C)

lemma signal_fits [p : Params] [Separated p] {d : ℕ} {a : ℝ → VJet d} (sig : Signal a) :
    ∀ᶠ u in comap Regime.T atTop, ∀ bonus,
      Target ⟨u, bonus⟩ ((fun s => VJet.cut degree (a s)) ∘ u.psi) := by
  have compact : HasCompactSupport a :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport a) (sig.2.trans Ioo_subset_Icc_self)
  obtain ⟨C, bound⟩ := compact.exists_bound_of_continuous sig.1.continuous
  obtain ⟨L, hl⟩ := sig.1.lipschitzWith_of_hasCompactSupport compact (by simp)
  filter_upwards [large C, large L] with u c l bonus
  have two : 2 ≤ u.n := (ladder ⟨u, bonus⟩).1
  have step : u.n ^ 100 ≤ u.P 547 := (ladder ⟨u, bonus⟩).2.1
  refine ⟨fun _ _ => (VJet.norm_cut_le ..).trans ((bound _).trans
    (c.trans (by pay [two, step]))), ?_⟩
  intro s _ t _
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
  apply (VJet.norm_cut_le ..).trans
  rw [← dist_eq_norm]
  apply (hl.dist_le_mul ..).trans
  rw [dist_eq_norm, Regime.psi, Regime.psi, ← sub_mul, sub_sub_sub_cancel_right, norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  pay [two, step, l, L.coe_nonneg]

lemma regimes [Params] (make : Manufactures) {P : PhysicalTransfer.Regime → Prop}
    (hp : ∀ᶠ u in comap Regime.T atTop, P u) :
    ∀ᶠ n : ℕ in atTop, ∃ u : PhysicalTransfer.Regime, u.n = n ∧
      (∀ bonus, ∃ R : Rig ⟨u, bonus⟩, R.Factory) ∧ P u := by
  obtain ⟨_, hs, use⟩ := hp
  obtain ⟨c, hc⟩ := mem_atTop_sets.mp hs
  filter_upwards [make, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c ^ Ex.N))]
  rintro n ⟨u, eqn, factory⟩ hn
  refine ⟨u, eqn, factory, use (hc u.T ?_)⟩
  by_contra! small
  exact hn.not_ge (eqn ▸ Real.rpow_le_rpow u.T_pos.le small.le (by norm_num [Ex.N]))

/-- Choose a mesh where a factory exists. At this mesh, every rig with
`Rig.ExperimentBounds` performs both experiments on the given tests. -/
public theorem exhibitsFor_experimentBounds [KernelTheory] [HarmTheory] [HarmFrame] [Criterion]
    [p : Params] [Separated p] (make : Manufactures) :
    ExhibitsFor (fun R => R.ExperimentBounds) := by
  intro d hd b hb F _ _ _ β hβ m μ hμ hli
  obtain ⟨_, signals, σ, sig, _, useCriterion⟩ := Criterion.qualify hβ hμ hli
  filter_upwards [regimes make ((eventually_all.mpr (fun i => signal_fits (sig i))).and
    ((large (σ.real univ)).and (Tags.exists_bonus σ)))]
  rintro n ⟨u, eqn, factory, fit, s, bonus, κ, env, big⟩
  refine ⟨⟨u, bonus⟩, eqn, factory bonus, fun R est => ?_⟩
  obtain ⟨_, hfactory⟩ := factory bonus
  let v : Index := ⟨u, bonus⟩
  apply useCriterion _ (budget v hb.2) (small v MeasureTheory.measureReal_nonneg s)
    (est.setup.restrict hd (slack v)) env
  apply Bench.Passes.restrict hd est.setup.toSize
  exact passes (rates v) ⟨env.ge, big⟩ hfactory.windows est
    (fun i => (VJet.cut degree).continuous.comp (sig i).1.continuous) (fun i => fit i bonus)

public theorem endpoint [KernelTheory] [HarmTheory] [HarmFrame] [Criterion] :
    Endpoint where
  endgame make d hd b hb F _ _ _ β hβ m μ hμ hli := by
    filter_upwards [exhibitsFor_experimentBounds make d hd b hb F β hβ m μ hμ hli] with n h
    obtain ⟨u, hu, exists_factory, performs⟩ := h
    exact ⟨u, hu, exists_factory, fun R fac => performs R fac.experimentBounds⟩

end Experiment
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
