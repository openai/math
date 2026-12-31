module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportGainDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Convergence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# HF correction on long slabs

* Compare physical and torus-scale norms.
* Lifted equation, approximate in physical residual, suffices for HF.
* Terminal estimate by testing arbitrarily many late periods.
* `Finisher.terminal`: application to supported cylindrical fields at
  frequency scale S. Use `d` spatial derivatives to reach level
  `d + 1`; the `d`-fold lifted-equation errors can be paid simply
  with L² bounds o(S^d) when `d ≥ 1`. The base level itself
  (`d = 0`) is treated separately by retarded control.

Part of the proof of the correction theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

noncomputable section
open scoped Dominance
set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

section
open scoped EvRW
open Robust Wave Set Filter MeasureTheory Torus
open scoped Matrix.Norms.Elementwise Topology

/-! ### Input for the terminal estimate -/

@[expose] public section

/-- Spatial periodicity at every time, also when regularity is local in time. -/
def Wrap {E : Type} (u : X 4 → E) : Prop := ∀ t, Per (slice u t)

variable {ι : Type} [Fintype ι]

/-- Close everywhere, including at nonstandard times. -/
structure GlobalClose (K : Scale) (I : ℋ (Set ℝ)) (A : ℋ (LinearEq ι)) (L : LinearEq ι) :
    Prop extends Cost K 6 I A where
  wrap : Ev (Wrap A)
  wp (x : ℋ (X 4)) : Ev (x 0 ∈ I) → ¬ K.Lo 0 ((A x).p - (L x).p)
  rest (x : ℋ (X 4)) : Ev (x 0 ∈ I) →
    ¬ K.Lo 0 (fderiv ℝ A.wp x - fderiv ℝ L.wp x, (A x).low - (L x).low)

variable [DecidableEq ι]

/-- The HF decay input for the endpoint lemma. -/
structure Damped (d : ℕ) (D : Set (X 3)) (p : ℝ) (L : LinearEq ι) : Prop where
  ref : Reference 102 L
  pos : 0 < p
  periodic : Function.Periodic L (X.cons p 0)
  decay (ε : ℝ) (h : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ z : Ray.Phase 3, z.2 ≠ 0 → z.1 ∈ closure (cell D) →
      HF.gain L (d + 1) 0 (n * p) z ≤ ε

/-- Scaled version of `Run` on a cylinder, for applying the terminal
estimate at each level with its own normalization. Low energy is
bounded on the slab and small at terminal time. -/
structure Finisher (S : Scale) (k : ℕ) (D : Set (X 3)) (L : LinearEq ι) (T : ℋ ℝ)
    (A : ℋ (LinearEq ι)) (u : ℋ (X 4 → ι → ℝ)) : Prop where
  pos : Ev (0 < T)
  close : GlobalClose S (Icc 0 T) A L
  start : ordinary.Dom T 1 → Ev (ydata u 0 = 0)
  smooth : Ev (COn (k+2) u (slab (Icc 0 T)))
  supp : Ev (Supported D u)
  energy : Ev (∀ t ∈ Icc 0 T, Energy k S.val u t 1)
  low : Cv (bill u T []) 0
  forcing : ∀ d, 1 ≤ d → d ≤ k → ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) →
    Cv (billEq D A u d t / S.val^d) 0

end

/-! ### Normalized problem on the torus -/

section
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]

/-- HF input. Already normalized for the level d+1 under consideration;
e.g. on application u has been divided by S^d. -/
structure Run (K : Scale) (d : ℕ) (D : Set (X 3)) (L : LinearEq ι) (T : ℋ ℝ)
    (A : ℋ (LinearEq ι)) (u : ℋ (X 4 → ι → ℝ)) : Prop where
  pos : Ev (0 < T)
  close : GlobalClose K (Icc 0 T) A L
  smooth : Ev (COn (d+2) u (slab (Icc 0 T)))
  wrap : Ev (Wrap u)
  support : Ev (∀ t ∈ Icc 0 T, ∀ x ∈ cell (outside D), (ydata u t).1 x = 0 ∧ (ydata u t).2 x = 0)
  start : ordinary.Dom T 1 → Ev (ydata u 0 = 0)
  energy : Ev (∀ t ∈ Icc 0 T, ∀ w : List (Fin 3), w.length ≤ d →
    norm2 cubeVol (beam u t w) ≤ 1)
  low (t : ℋ ℝ) : Ev (t ∈ Icc 0 T) → Cv (norm2 cubeVol (slice (J u) t)) 0
  forcing (t : ℋ ℝ) : Ev (t ∈ Icc 0 T) →
    Cv (norm2 cubeVol (slice (err (liftN d A) (nabN u d)) t)) 0

end

/-! ### Wrap: spatial periodicity -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wrap_iff {F : Type} {u : X 4 → F} :
    Wrap u ↔ ∀ k, slide (X.cons 0 (step k)) u = u := by
  have h (t : ℝ) (x : X 3) k :
      X.cons t x + X.cons 0 (step k) = X.cons t (x + step k) := by
    ext i; cases i using Fin.cases <;> simp
  constructor
  · intro g k
    funext z
    rw [← X.cons_tail z, slide, h]
    exact g _ _ k
  · intro g t x k
    unfold slice
    rw [← h]
    exact congrFun (g k) _

lemma Wrap.pd {u : X 4 → E} (h : Wrap u) (i : Fin 4) : Wrap (pd i u) := by
  refine wrap_iff.mpr fun k => ?_
  rw [← pd_slide, wrap_iff.mp h k]

lemma Wrap.slide {F : Type} {u : X 4 → F} (h : Wrap u) (z : X 4) :
    Wrap (slide z u) := by
  refine wrap_iff.mpr fun k => ?_
  funext x
  unfold Correct.slide
  rw [add_right_comm]
  exact congrFun (wrap_iff.mp h k) _

/-! ### Torus norm comparison -/

omit [NormedSpace ℝ E] in
lemma cube_lp {f : X 3 → E} (hf : Continuous f) : MemLp f 2 cubeVol :=
  (memLp_compact (μ := volume) (isBounded_cube 3).isCompact_closure hf.continuousOn).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

omit [NormedSpace ℝ E] in
lemma norm2_pi_le {ι : Type} [Fintype ι] {μ : Measure (X 3)}
    {f : X 3 → ι → E} (hf : ∀ i, MemLp (fun x => f x i) 2 μ)
    {C : ℝ} (h : ∀ i, norm2 μ (fun x => f x i) ≤ C) :
    norm2 μ f ≤ Fintype.card ι * C := by
  refine n2_components _ hf h fun x => ?_
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  exact fun i => Finset.single_le_sum (f := fun i => ‖f x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- At-slice regularity. -/
structure Snap (n : ℕ) (u : X 4 → E) (t : ℝ) : Prop where
  wrap : Wrap u
  reg : Across n u t

variable {d : ℕ}

namespace Snap

variable {u : X 4 → E} {t : ℝ} {n : ℕ}

lemma lower (h : Snap n u t) (hle : d ≤ n) : Snap d u t :=
  ⟨h.wrap, h.reg.lower hle⟩

lemma pd (h : Snap (n+1) u t) (i : Fin 4) : Snap n (pd i u) t :=
  ⟨h.wrap.pd _, h.reg.pd_reg i⟩

variable [FiniteDimensional ℝ E]

lemma has (h : Snap n u t) : Has n (slice u t) :=
  has_torus (h.wrap _) h.reg.cont

lemma data (h : Snap (n+1) u t) : YHas (n+1) (ydata u t) :=
  ⟨h.has, (h.pd 0).has⟩

end Snap

variable {ι : Type} [Fintype ι]

def state (u : X 4 → ι → ℝ) (t : ℝ) : State ι := (ydata u t).realState

section
variable (ι d)

lemma state_in :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : X 4 → ι → ℝ} {t r : ℝ}, Snap (d+1) u t →
      (∀ w : List (Fin 3), w.length ≤ d → norm2 cubeVol (beam u t w) ≤ r) →
      (Y ι).Bd (d+1) (state u t) (C * r) := by
  obtain ⟨a, ha, h1⟩ := hnorm_in (ι → ℝ) (d+1)
  obtain ⟨e, _, h2⟩ := hnorm_in (ι → ℝ) d
  obtain ⟨b, hb, h3⟩ := ynorm_real_comparison ι
  refine ⟨b * max a e, mul_nonneg hb.le (ha.trans (le_max_left ..)), ?_⟩
  intro u t r hu hr
  rw [← Nat.cast_add_one, mul_assoc]
  refine (hu.data.realState (by omega)).bd.mono (
    (h3 _ (by omega) hu.data).1.trans (mul_le_mul_of_nonneg_left ?_ hb.le))
  have hr0 : 0 ≤ r := (norm2_nonneg ..).trans (hr [] (by simp))
  rw [ynorm, Nat.add_sub_cancel, max_mul_of_nonneg _ _ hr0]
  obtain ⟨hp, hq⟩ := hu.reg.bounds (fun _ h => cube_lp (hu.reg.beam_cont h)) hr
  exact max_le_max (h1 hu.has hu.reg.cont hp) (h2 (hu.pd 0).has (hu.pd 0).reg.cont hq)

lemma state_out :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : X 4 → ι → ℝ} {t}, Snap (d+1) u t →
      ∀ w : List (Fin 3), w.length ≤ d →
        norm2 cubeVol (beam u t w) ≤ C * (Y ι).norm (d+1) (state u t) := by
  obtain ⟨a, ha, h1⟩ := hnorm_out (ι → ℝ) (d+1)
  obtain ⟨e, _, h2⟩ := hnorm_out (ι → ℝ) d
  obtain ⟨b, hb, h3⟩ := ynorm_real_comparison ι
  have hp := ha.trans (le_max_left a e)
  let c : ℝ := Fintype.card (Option (Fin 4)) * max a e
  have hc : 0 ≤ c := mul_nonneg (by positivity) hp
  refine ⟨c * b, mul_nonneg hc hb.le, ?_⟩
  intro u t hu w hw
  rw [← Nat.cast_add_one, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h3 _ (by omega) hu.data).2 hc)
  unfold c
  rw [mul_assoc, ynorm, Nat.add_sub_cancel]
  apply norm2_pi_le (f := beam u t w)
    (fun i => cube_lp ((continuous_apply i).comp (hu.reg.beam_cont hw)))
  have bd (v : List (Fin 3)) (hv : v.length ≤ d+1) :=
    (h1 hu.has hu.reg.cont v hv).trans (mul_le_mul (le_max_left a e)
      (le_max_left _ (hnorm d (slice (pd 0 u) t))) (hnorm_nonneg ..) hp)
  rintro (_ | i)
  · rw [hu.reg.none_proj hw]
    exact bd _ (by omega)
  cases i using Fin.cases with
  | zero =>
    rw [hu.reg.time_proj hw]
    exact (h2 (hu.pd 0).has (hu.pd 0).reg.cont w hw).trans
      (mul_le_mul (le_max_right ..) (le_max_right ..) (hnorm_nonneg ..) hp)
  | succ i =>
    rw [hu.reg.space_proj hw]
    exact bd _ (by simpa)

end

/-! ### Classical lifts -/

section
variable {u : X 4 → ι → ℝ} {x : X 4} {n : ℕ∞} {t : ℝ}

lemma nab_slide (z : X 4) (u : X 4 → ι → ℝ) :
    nab (slide z u) = slide z (nab u) := by
  funext x i
  rw [nab, pd_slide]
  rfl

lemma Wrap.nab (h : Wrap u) : Wrap (nab u) := by
  refine wrap_iff.mpr fun k => ?_
  rw [← nab_slide, wrap_iff.mp h k]

lemma Snap.dp (h : Snap 1 u t) (i : Fin 3) (r : ι) :
    fc (fun x => (slice (nab u) t x (i, r) : ℂ)) =
      dp i (fc fun x => (slice u t x r : ℂ)) :=
  fcr_slice_probe (h.wrap t) (fun x => by simpa using h.reg x) i (ContinuousLinearMap.proj r)

lemma state_nab (h : Snap 2 u t) : state (nab u) t = grad (state u t) := by
  apply Prod.ext
  · exact funext (fun (i, r) => (h.lower (by decide)).dp i r)
  · funext ⟨i, r⟩
    refine Eq.trans ?_ ((h.pd 0).dp i r)
    change fc (fun x => (pd 0 (nab u) (X.cons t x) (i, r) : ℂ)) = _
    refine congrArg fc (funext fun x => ?_)
    rw [pd_nab (by simpa using h.reg x)]
    rfl

lemma cAt_nabN (d : ℕ) (h : CAt (n + d) u x) : CAt n (nabN u d) x := by
  induction d generalizing n with
  | zero => simpa [nabN] using! h
  | succ d ih =>
    exact cAt_nab (ih (h.lower (by rw [Nat.cast_succ, ← add_assoc, add_right_comm])))

lemma Wrap.nabN (h : Wrap u) (d : ℕ) : Wrap (nabN u d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.nab

lemma state_nabN (h : Snap (d+1) u t) : state (nabN u d) t = gradN d (state u t) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Eq.trans ?_ (congrArg grad (ih (h.lower (by omega))))
    exact state_nab ⟨h.wrap.nabN _, fun x => cAt_nabN _
      ((h.reg x).of_le (by exact_mod_cast (by omega : 2 + d ≤ d + 1 + 1)))⟩

end

lemma cAt_err {A : LinearEq ι} {u : X 4 → ι → ℝ} {x : X 4} {n : ℕ∞}
    (ha : CAt n A x) (hu : CAt (n+2) u x) : CAt n (err A u) x :=
  (hu.pds [0, 0] (by simp)).sub (ha.acc hu)

lemma err_slide (z : X 4) (A : LinearEq ι) (u : X 4 → ι → ℝ) :
    err (slide z A) (slide z u) = slide z (err A u) := by
  funext x
  rw [err, Coeff.lhs, pds_slide, Coeff.acc, Coeff.vel, WP.vel, ← J, J_slide]
  simp only [pd_slide z u, pds_slide z u,
    pd_slide z (pd 0 u)]
  rfl

lemma Wrap.err {A : LinearEq ι} {u : X 4 → ι → ℝ} (ha : Wrap A) (hu : Wrap u) :
    Wrap (err A u) := by
  refine wrap_iff.mpr fun k => ?_
  rw [← err_slide, wrap_iff.mp ha k, wrap_iff.mp hu k]

section
variable [DecidableEq ι]

omit [Fintype ι] in
lemma lift_slide (z : X 4) (A : LinearEq ι) :
    Robust.lift (slide z A) = slide z (Robust.lift A) := by
  funext x
  rw [slide, lift, lift]
  congr 1
  funext b i j
  have e (k l) : extra (LinearEq.wp (slide z A)) x b k l = extra A.wp (x+z) b k l := by
    simp only [extra, show (LinearEq.wp (slide z A)) = slide z A.wp from rfl]
    rw [pd_slide]
    rfl
  rcases i with ⟨k, r⟩; rcases j with ⟨l, s⟩
  dsimp only
  rw [e]
  rfl

omit [Fintype ι] in
lemma liftN_slide (z : X 4) (A : LinearEq ι) (d : ℕ) :
    liftN d (slide z A) = slide z (liftN d A) := by
  induction d with
  | zero => rfl
  | succ d ih => exact (congrArg Robust.lift ih).trans (lift_slide ..)

omit [Fintype ι] in
lemma Wrap.liftN {A : LinearEq ι} (ha : Wrap A) (d : ℕ) : Wrap (liftN d A) := by
  refine wrap_iff.mpr fun k => ?_
  rw [← liftN_slide, wrap_iff.mp ha k]

end

/-! ### Forced waves: small residual -/

def injection (f : X 3 → ι → ℝ) : State ι := ofRealFields 0 f

variable (ι) in
lemma injection_bd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : X 4 → ι → ℝ} {t : ℝ}, Snap 0 u t →
      (Y ι).Bd 1 (injection (slice u t)) (C * norm2 cubeVol (slice u t)) := by
  obtain ⟨a, ha, h1⟩ := hnorm_in (ι → ℝ) 0
  obtain ⟨b, hb, h2⟩ := ynorm_real_comparison ι
  refine ⟨b * a, mul_nonneg hb.le ha, ?_⟩
  intro u t hu
  have h : YHas 1 (0, slice u t) := ⟨has_zero _, hu.has⟩
  rw [← Nat.cast_one (R := ℝ), mul_assoc]
  refine (h.realState le_rfl).bd.mono (((h2 _ le_rfl h).1).trans
    (mul_le_mul_of_nonneg_left ?_ hb.le))
  refine max_le ?_ (h1 hu.has hu.reg.cont (by rintro (_|_) hw; exact le_rfl; simp at hw))
  dsimp only
  rw [hnorm_zero]
  positivity

lemma injection_cont {u : X 4 → ι → ℝ} {I : Set ℝ} (hu : COn 0 u (slab I)) (hp : Wrap u) :
    (Y ι).ContOn 1 (fun t => injection (slice u t)) I := by
  have h : YPath 1 I (fun t => (0, slice u t)) :=
    .mk' (.const (has_zero _)) (hPath_slice (by simpa using hu) (fun _ _ => hp _))
  simpa only [Nat.cast_one] using! h.realState le_rfl

variable (ι) in
lemma duhamel_err :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : LinearEq ι} {u : X 4 → ι → ℝ} {T B M : ℝ}, 0 < T →
      Wrap A → Wrap u → COn 0 A (slab (Icc 0 T)) → COn 2 u (slab (Icc 0 T)) →
      A.Valid .raw (Icc 0 T) 1 →
      (∀ s ∈ Icc 0 T, (Y ι).Op 1 (Y ι) 1 (A.U .raw T s) B) →
      (∀ t ∈ Icc 0 T, norm2 cubeVol (slice (err A u) t) ≤ M) →
      (Y ι).Bd 1 (state u T - A.U .raw T 0 (state u 0)) (B * (T * (C * M))) := by
  obtain ⟨C, hc, hi⟩ := injection_bd ι
  refine ⟨C, hc, ?_⟩
  intro A u T B M hT hAp hp hA hu hv hb hm
  let f t := injection (slice (err A u) t)
  have herr : COn 0 (err A u) (slab (Icc 0 T)) := fun x hx =>
    cAt_err (hA x hx) (by simpa using hu x hx)
  have hf : (Y ι).Intble 1 f (volume.restrict (Icc 0 T)) :=
    (injection_cont herr (hAp.err hp)).intble isCompact_Icc
  have he : A.Solves .raw (Icc 0 T) (state u) f :=
    LinearEq.solves_real_of_classical hT hA.continuousOn (fun _ _ => hAp _) hu
      (fun _ _ => hp _) (fun _ _ => (add_sub_cancel ..).symm)
  have hs := left_mem_Icc.mpr hT.le
  have ht := right_mem_Icc.mpr hT.le
  have hc' : (Y ι).ContOn 1 (state u) (Icc 0 T) := by
    rw [← Nat.cast_one (R := ℝ)]
    exact (yPath_ydata hT le_rfl (fun x hx => (hu x hx).of_le (by norm_num))
      (fun _ _ => hp _)).realState le_rfl
  have hd : state u T - A.U .raw T 0 (state u 0) = A.run .raw 0 0 f T := by
    rw [hv.duhamel hc' he hf hs ht, LinearEq.run, LinearEq.run, add_sub_cancel_left,
      (hb _ hs).zero, zero_add]
  rw [hd, ← zero_add (T * _)]
  refine hv.bd_run hs ht (by rwa [uIcc_of_le hT.le]) ((Y ι).bd_zero _) ?_
  rw [uIcc_of_le hT.le]
  refine ⟨hf, le_trans (integral_mono_of_nonneg (.of_forall fun _ => (Y ι).norm_nonneg ..)
    (integrable_const (C * M)) ?_) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h : Snap 0 (err A u) t :=
      ⟨hAp.err hp, fun x => by simpa using herr (X.cons t x) (by simpa [slab] using ht)⟩
    exact (hi h).norm_le.trans (mul_le_mul_of_nonneg_left (hm _ ht) hc)
  · simp [Real.volume_real_Icc, hT.le]

/-! ### HF on a bounded interval -/

open Wave.HF hiding Small

variable [DecidableEq ι] {K : Scale} {L : LinearEq ι}
  {T : ℋ ℝ} {A : ℋ (LinearEq ι)} {u : ℋ (X 4 → ι → ℝ)}

lemma hf_err {r : ℝ} (h : Singular K (Icc 0 T) A L)
    (hT : Ev (0 < T)) (hc : Cv T r)
    (hu : Ev (COn 2 u (slab (Icc 0 T)))) (hp : Ev (Wrap u)) (ha : Ev (Wrap A))
    (hx : Weak (Y ι) 1 (state u 0))
    (he : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) → Cv (norm2 cubeVol (slice (err A u) t)) 0) :
    HF L 1 0 r (state u 0) (state u T) := by
  refine (h.hf (hT.mono (fun h => left_mem_Icc.mpr h.le))
    (hT.mono (fun h => right_mem_Icc.mpr h.le))
    tendsto_const_nhds hc hx).congr ?_ ?_
  · simpa only [sub_self] using HF.Small.zero (Y ι) 1
  obtain ⟨B, hb, ho⟩ := h.op
  obtain ⟨C, hc0, hC⟩ := duhamel_err ι
  refine HF.Small.iff_bd.mpr fun ε hε => ?_
  obtain ⟨M, hM, hb⟩ := exists_pos_mul_lt hε (B*(r*C))
  simp only [mul_assoc] at hb
  have hcost : Ev (B * (T * (C * M)) ≤ ε) :=
    hc.post (f := fun x => B * (x * (C * M))) (by fun_prop) (Iic_mem_nhds hb)
  have he' : Ev (∀ t ∈ Icc 0 T, norm2 cubeVol (slice (err A u) t) ≤ M) :=
    Ev.forall_imp.mpr fun t ht => he t ht (Iic_mem_nhds hM)
  evt [ha, hp, h.cost.smooth, hu, h.valid, hT, ho, hcost, he'] with ha hp hA hu hv hT ho hc he
  exact (hC hT ha hp (fun x hx => (hA x hx).of_le (by simp)) hu hv
    (fun s hs => ho s hs T (right_mem_Icc.mpr hT.le)) he).mono hc

omit [DecidableEq ι] in
lemma small_of_std {j : ℝ} {x : ℋ (State ι)} (hx : Weak (Y ι) j x)
    (h : std ((Y ι).norm j x) ≤ 0) : HF.Small (Y ι) j x := by
  refine ⟨hx.has, ?_⟩
  have he := le_antisymm h (ge_of_tendsto hx.cv_norm (.of_forall fun _ => (Y ι).norm_nonneg ..))
  rw [← he]
  exact hx.cv_norm

/-- A null HF input has null output. Use the support estimate
with zero input and empty support. -/
lemma hf_null {j s t : ℝ} {x y : ℋ (State ι)} (h : HF L j s t x y)
    (hx : HF.Small (Y ι) j x) : HF.Small (Y ι) j y := by
  have hz := HF.Small.zero (Y ι) j
  have hf : HF L j s t 0 y :=
    h.congr (hz.sub hx) (by simpa using hz)
  apply small_of_std h.right
  simpa only [zero_mul] using hf.supp (d := ∅) (b := 0) le_rfl
    (by rw [cluster_const]; simp) (Ev.all ⟨fun _ => .refl _ _, fun _ => .refl _ _⟩)

/-! ### Localizing the coefficient hypothesis -/

omit [DecidableEq ι] in
lemma GlobalClose.contrast {I : ℋ (Set ℝ)} (h : GlobalClose K I A L) :
    Contrast K (slab I) A L := by
  refine ⟨fun _ x hx _ => h.wp x hx, fun p => ?_⟩
  obtain ⟨z, hz⟩ := exists_spine p (-(L p).p.d)
  refine ⟨z, hz, fun x hx hc => ?_⟩
  dominance only [hz.bounded hc K, h.rest x hx]

variable {l : ℕ∞}

lemma slide_smooth {I I' : Set ℝ} (s : ℝ) {f : X 4 → E}
    (hi : ∀ t ∈ I', t+s ∈ I) (hf : COn l f (slab I)) :
    COn l (slide (X.cons s 0) f) (slab I') := by
  intro x hx
  have h : x + X.cons s 0 ∈ slab I := by simpa [slab] using hi (x 0) hx
  exact (hf _ h).comp x (contDiffAt_id.add contDiffAt_const)

omit [Fintype ι] [DecidableEq ι] in
lemma rest_slide (z : X 4) (A : LinearEq ι) (x : X 4) :
    fderiv ℝ (LinearEq.wp (slide z A)) x = fderiv ℝ A.wp (x+z) :=
  fderiv_comp_add_right (f := A.wp) (x := x) (𝕜 := ℝ) z

omit [DecidableEq ι] in
lemma GlobalClose.slide_time {I I' : ℋ (Set ℝ)} (h : GlobalClose K I A L) {s : ℋ ℝ}
    (hi : Ev (∀ t ∈ I', t+s ∈ I)) (hp : Ev (slide (X.cons s 0) L = L)) :
    GlobalClose K I' (slide (X.cons s 0) A) L := by
  have hs (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I')) : Ev ((x + X.cons s 0 : X 4) 0 ∈ I) := by
    evt [hx, hi]
    simpa using hi _ hx
  have hw : Ev (Wrap (slide (X.cons s 0) A)) := h.wrap.mono fun h => h.slide _
  refine ⟨⟨hi.mp (h.smooth.mono (fun h hi => slide_smooth _ hi h)),
    hw.mono (fun h t _ => h t), ?_, ?_⟩, hw, ?_, ?_⟩
  · exact Ev.forall_imp.mpr fun x hx => (hs x hx).mp (h.symm.mono fun h => h _)
  · intro x hx w hlen
    simp only [pds_slide, slide]
    exact h.poly _ (hs x hx) w hlen
  · intro x hx
    evrw [← hp]
    exact h.wp _ (hs x hx)
  · intro x hx
    evrw [← hp]
    simp only [rest_slide]
    exact h.rest _ (hs x hx)

lemma window_Icc {r : ℝ} (hc : Cv T r) : Window (Icc 0 T) := by
  have h : Ev (T ≤ r+1) := hc (Iic_mem_nhds (by linarith))
  refine ⟨Ev.all (by intro; exact isCompact_Icc), Ev.all ordConnected_Icc, r+1,
    h.mono (fun h x hx => ?_)⟩
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans h

/-! ### Late segments -/

variable {D : Set (X 3)} {p : ℝ}

namespace Run
variable (h : Run K d D L T A u)
include h

lemma snap {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 T)) : Ev (Snap (d+1) u t) := by
  evt [ht, h.smooth, h.wrap] with ht hu hp
  exact ⟨hp, fun x => (hu _ (by simpa [slab] using ht)).of_le (by push_cast; gcongr; norm_num)⟩

lemma bd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) → Ev ((Y ι).Bd (d+1) (state u t) C) := by
  obtain ⟨C, hc, hC⟩ := state_in (ι := ι) (d := d)
  refine ⟨C, hc, fun t ht => ?_⟩
  evt [ht, h.snap ht, h.energy] with ht hs he
  simpa only [mul_one] using hC hs (he _ ht)

lemma weak {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 T)) : Weak (Y ι) (d+1) (state u t) := by
  obtain ⟨B, _, hb⟩ := h.bd
  refine Weak.of_small ⟨B, hb t ht⟩ (t := (0:ℕ)+1) ?_
  obtain ⟨C, _, hC⟩ := state_in (ι := ι) (d := 0)
  have hc : Cv (C * norm2 cubeVol (slice (J u) t)) 0 := by
    simpa using (h.low t ht).const_mul C
  refine HF.Small.of_bd ?_ hc
  evt [h.snap ht] with hs
  apply hC (hs.lower (by omega))
  rintro (_|_) hw
  · exact le_rfl
  · simp at hw

variable (hd : Damped d D p L)
include hd

/-- HF propagation through a bounded segment starting at a seam, at full level
d+1. Lift d times, use `hf_err`, then descend. -/
lemma segment {s t : ℋ ℝ} {r : ℝ}
    (hs : Ev (s ∈ Icc 0 T)) (ht : Ev (t ∈ Icc 0 T)) (hst : Ev (s < t))
    (hp : Ev (slide (X.cons s 0) L = L)) (hc : Cv (t-s) r) :
    HF L (d+1) 0 r (state u s) (state u t) := by
  apply hd.ref.hf_of_gradN d (h.weak hs) (h.weak ht)
  let v : ℋ (X 4 → Aux ι d → ℝ) := slide (X.cons s 0) (nabN u d)
  let a : ℋ (LinearEq (Aux ι d)) := liftN d (slide (X.cons s 0) A)
  have hi : Ev (∀ b ∈ Icc 0 (t-s), b+s ∈ Icc 0 T) := by
    evt [hs, ht]
    rintro b ⟨h1, h2⟩
    exact ⟨add_nonneg h1 hs.1, (le_sub_iff_add_le.mp h2).trans ht.2⟩
  have he {b : ℋ ℝ} (hb : Ev (b+s ∈ Icc 0 T)) :
      Ev (state v b = gradN d (state u (b+s))) := by
    evt [h.snap hb] with hx
    rw [← state_nabN hx]
    unfold v state ydata
    rw [slice_slide, pd_slide, slice_slide]
  have he0 : Ev (state v 0 = gradN d (state u s)) := by simpa using he (b := 0) (by simpa)
  have he1 : Ev (state v (t-s) = gradN d (state u t)) := by
    simpa using he (b := t-s) (by simpa)
  suffices HF (liftN d L) 1 0 r (state v 0) (state v (t-s)) by
    exact this.congr
      ((HF.Small.zero _ _).congr (he0.mono (fun h => by rw [h, sub_self])))
      ((HF.Small.zero _ _).congr (he1.mono (fun h => by rw [h, sub_self])))
  have cg := h.close.slide_time hi hp
  have hj : SingularTop K (Icc 0 (t-s)) (slide (X.cons s 0) A) L :=
    ⟨window_Icc hc, hd.ref, cg.toCost, cg.contrast⟩
  refine hf_err (A := a) (hj.liftN_singular d) (hst.mono (fun h => sub_pos.mpr h)) hc ?_
    (h.wrap.mono (fun hu => (hu.nabN d).slide _)) (cg.wrap.mono (fun hw => hw.liftN d))
    ((weak_gradN d (h.weak hs)).congr (he0.mono (fun h => h.symm))) ?_
  · evt [hi, h.smooth] with hi hu
    exact slide_smooth _ hi (fun x hx =>
      cAt_nabN _ ((hu x hx).of_le (by push_cast; exact le_of_eq (add_comm ..))))
  · intro b hb
    unfold a v
    simp only [liftN_slide, err_slide, slice_slide]
    exact h.forcing _ (hb.mp (hi.mono (fun h => h b)))

end Run

omit [DecidableEq ι] in
lemma Snap.supp {f : X 4 → ι → ℝ} {t : ℝ} (h : Snap d f t)
    (hz : ∀ x ∈ cell D, slice f t x = 0) (i : ι) :
    EqIn (fc (fun x => (slice f t x i : ℂ))) 0 D := by
  rw [← fc_zero]
  refine (eqIn_fc_cont_iff (f := fun x => (slice f t x i : ℂ))
    (fun x k => by simp only [h.wrap t x k])
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp h.reg.cont.continuous))
    (fun _ _ => rfl) continuous_const).mpr ?_
  intro x hx
  simp [hz x (interior_subset_cell _ hx)]

namespace Run
variable (h : Run K d D L T A u)
include h

lemma supp {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 T)) : Ev ((state u t).SuppIn D) := by
  evt [ht, h.snap ht, h.support] with ht hs hp
  exact ⟨hs.supp (fun x hx => (hp _ ht x hx).1),
    (hs.pd 0).supp (fun x hx => (hp _ ht x hx).2)⟩

variable (hd : Damped d D p L)
include hd

omit h in
lemma phase (j : ℤ) : slide (X.cons (j * p) 0) L = L := by
  have e : X.cons (j * p) 0 = j • X.cons p (0 : X 3) := by
    ext i
    cases i using Fin.cases <;> simp
  rw [e]
  exact funext (hd.periodic.zsmul j)

/-- At a late seam, a nonvanishing norm would contradict
transport decay starting from n periods earlier. -/
lemma late (j : ℋ ℤ) (ht : Ev ((j : ℝ)*p ∈ Icc 0 T))
    (hl : ∀ r : ℝ, Ev (r ≤ j*p)) :
    HF.Small (Y ι) (d+1) (state u (j * p)) := by
  obtain ⟨C, hC, hbd⟩ := h.bd
  apply small_of_std (h.weak ht)
  by_contra! ha
  obtain ⟨ε, he, hlt⟩ := exists_pos_mul_lt ha C
  rw [mul_comm] at hlt
  obtain ⟨n, hn, hg⟩ := hd.decay _ he
  let s : ℋ ℝ := j*p - n*p
  have hp : Ev (slide (X.cons s 0) L = L) :=
    Ev.all (by intro; simpa [sub_mul] using phase hd (j-n))
  have hst : Ev (s < j*p) := Ev.all (sub_lt_self _ (mul_pos (by positivity) hd.pos))
  have hs : Ev (s ∈ Icc 0 T) := by
    evt [ht, hst, hl (n*p)] with ht hst hj
    exact ⟨sub_nonneg.mpr hj, hst.le.trans ht.2⟩
  have hc : Cv (j*p - s) (n*p) := by
    simp only [s, sub_sub_cancel]
    exact tendsto_const_nhds
  have hf := h.segment hd hs ht hst hp hc
  have hz := hf.supp he.le (by rw [cluster_const]; exact hg) (h.supp hs)
  have hle := le_of_tendsto hf.left.cv_norm ((hbd s hs).mono (fun hb => hb.norm_le))
  exact ((hz.trans (mul_le_mul_of_nonneg_left hle he.le)).trans_lt hlt).false

lemma final_state : HF.Small (Y ι) (d+1) (state u T) := by
  have hl := h.pos.mono (fun ht => left_mem_Icc.mpr ht.le)
  have hr := h.pos.mono (fun ht => right_mem_Icc.mpr ht.le)
  by_cases hlim : ordinary.Dom T 1
  · obtain ⟨r, hc⟩ := hlim.exists_cv
    have he : Ev (slide (X.cons 0 0) L = L) := by
      simpa using Ev.all (phase hd 0)
    apply hf_null (h.segment hd hl hr h.pos he (r := r) (by simpa))
    apply (HF.Small.zero _ _).congr
    evt [h.start hlim] with hz
    rw [state, hz]
    ext i <;> simp [YData.realState, ofRealFields, ofFields]
  obtain ⟨j, hj⟩ : ∃ j : ℋ ℤ, Ev (T-j*p ∈ Ioc 0 p) :=
    Ev.exists_iff.mp <| Ev.all (by
      intro
      simpa only [zsmul_eq_mul, zero_add] using (existsUnique_sub_zsmul_mem_Ioc hd.pos T 0).exists)
  obtain ⟨_, _, hc⟩ := exists_cv_mem isCompact_Icc (hj.mono fun ht => Ioc_subset_Icc_self ht)
  have hl (r : ℝ) : Ev (r ≤ j*p) := by
    have ht : Ev (r+p ≤ T) := by dominance only [h.pos, hlim]
    evt [ht, hj]
    linarith only [ht, hj.2]
  have hlt : Ev (j*p < T) := hj.mono fun ht => sub_pos.mp ht.1
  have hs : Ev (j*p ∈ Icc 0 T) := by
    evt [hl 0, hlt] with hs hlt
    exact ⟨hs, hlt.le⟩
  exact hf_null (h.segment hd hs hr hlt (Ev.all (phase hd _)) hc) (h.late hd j hs hl)

/-- Terminal estimate from a lifted forcing estimate.
No uniform control in d or through windows whose lengths have
no standard part is required. -/
theorem terminal (w : List (Fin 3)) (hw : w.length ≤ d) :
    Cv (norm2 cubeVol (beam u T w)) 0 := by
  obtain ⟨C, _, hC⟩ := state_out (ι := ι) (d := d)
  refine squeeze_zero' (.of_forall (fun _ => norm2_nonneg ..))
    ((h.snap (h.pos.mono (fun h => right_mem_Icc.mpr h.le))).mono (fun hs => hC hs w hw)) ?_
  simpa using (h.final_state hd).norm.const_mul C

end Run

end

open Robust Wave Set Filter MeasureTheory Torus
open scoped Topology

/-! ### From the cylinder to the torus

All fields assumed globally supported for simplicity, even on a finite
slab. The equation is tested with coefficients which have already been
extended.
-/

variable {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Homogeneity -/

variable {D : Set (X 3)}

lemma nab_smul (u : X 4 → ι → ℝ) (c : ℝ) : nab (c • u) = c • nab u := by
  funext x i
  rw [nab, pd_const_real_smul]
  rfl

lemma nabN_smul (u : X 4 → ι → ℝ) (c : ℝ) (d : ℕ) :
    nabN (c • u) d = c • nabN u d := by
  induction d with
  | zero => rfl
  | succ d ih => exact (congrArg nab ih).trans (nab_smul ..)

lemma billEq_smul [DecidableEq ι] {A : LinearEq ι} {u : X 4 → ι → ℝ} {d : ℕ} {t : ℝ}
    (hu : ∀ x : X 3, CAt (d+2) u (X.cons t x)) (c : ℝ) :
    billEq D A (c • u) d t = ‖c‖ * billEq D A u d t := by
  unfold billEq
  rw [nabN_smul, ← norm2_smul]
  congr 1; funext x
  exact Coeff.lhs_smul _ _ (cAt_nabN d ((hu x).of_le (by rw [add_comm])))

/-! ### Locality -/

lemma err_zero (A : LinearEq ι) : err A 0 = 0 := by
  funext x
  exact Coeff.lhs_zero ..

lemma nabN_zero (d : ℕ) : nabN (0 : X 4 → ι → ℝ) d = 0 := by
  simpa using nabN_smul (0 : X 4 → ι → ℝ) 0 d

lemma nab_germ {u v : X 4 → ι → ℝ} {x : X 4} (h : u =ᶠ[𝓝 x] v) :
    nab u =ᶠ[𝓝 x] nab v :=
  h.eventually_nhds.mono fun _ hy => funext fun i => congrFun (pd_congr i.1.succ hy) _

lemma nabN_germ {u v : X 4 → ι → ℝ} {x : X 4} (h : u =ᶠ[𝓝 x] v) (d : ℕ) :
    nabN u d =ᶠ[𝓝 x] nabN v d := by
  induction d with
  | zero => exact h
  | succ d ih => exact nab_germ ih

public lemma err_congr {A B : LinearEq ι} {u v : X 4 → ι → ℝ} {x : X 4}
    (ha : A x = B x) (hu : u =ᶠ[𝓝 x] v) : err A u x = err B v x := by
  rw [err, err, ha, Coeff.lhs_congr _ hu]

/-! ### Rolling supported fields -/

/-- Tile by rolling in space. -/
def tile (u : X 4 → E) (x : X 4) : E :=
  roll (slice u (x 0)) x.tail

omit [NormedSpace ℝ E] in
lemma tile_slice (u : X 4 → E) (t : ℝ) :
    slice (tile u) t = roll (slice u t) :=
  funext fun x => by simp [slice, tile]

omit [NormedSpace ℝ E] in
lemma wrap_tile (u : X 4 → E) : Wrap (tile u) := by
  intro t
  rw [tile_slice]
  exact per_roll _

variable {u : X 4 → E}

omit [NormedSpace ℝ E] in
lemma Supported.tile (h : Supported D u) : Supported (orbit D) (tile u) := by
  intro x hx
  by_contra hn
  obtain ⟨k, hk⟩ := support_roll (Wave.slice u (x 0)) (show x.tail ∈ _ from hn)
  exact hx ⟨k, h.slice _ hk⟩

omit [NormedSpace ℝ E] in
lemma tile_germ (h : Supported D u) (hd : CylDomain D)
    {x : X 4} (hx : x.tail ∈ cube 3) : tile u =ᶠ[𝓝 x] u := by
  by_cases hm : x.tail ∈ D
  · have hi := mem_interior_iff_mem_nhds.mp (hd.cube hm)
    filter_upwards [X.continuous_tail.continuousAt hi] with y hy
    rw [tile, roll_eqOn_cube ((h.slice _).trans (hd.cube.trans interior_subset)) hy,
      slice, X.cons_tail]
  · have ho : x.tail ∉ orbit D := fun ho =>
      hm ((orbit_inter_cube (hd.cube.trans interior_subset)) ▸
        show x.tail ∈ orbit D ∩ cube 3 from ⟨ho, hx⟩)
    exact (h.tile.germ (isClosed_orbit hd.compact) ho).trans (h.germ hd.compact.isClosed hm).symm

lemma cube_bring (x : X 4) : ∃ k, X.tail (x + X.cons 0 (step k) : X 4) ∈ cube 3 := by
  obtain ⟨k, hk⟩ := (existsUnique_cube x.tail).exists
  exact ⟨k, by simpa using hk⟩

lemma Wrap.reg {n : ℕ∞} {u : X 4 → E} (h : Wrap u) {x : X 4}
    (hc : ∀ y, y 0 = x 0 → y.tail ∈ cube 3 → CAt n u y) : CAt n u x := by
  obtain ⟨k, hk⟩ := cube_bring x
  rw [← wrap_iff.mp h k]
  exact (hc _ (by simp) hk).comp x (contDiffAt_id.add contDiffAt_const)

lemma tile_smooth {n : ℕ∞} {I : Set ℝ} (h : Supported D u) (hd : CylDomain D)
    (hc : COn n u (slab I)) : COn n (tile u) (slab I) :=
  fun _ hx => (wrap_tile u).reg (fun y he hy =>
    (hc y (by simpa [slab, he] using hx)).congr_of_eventuallyEq (tile_germ h hd hy))

lemma tile_zero (h : Supported D u) (hd : CylDomain D) {t : ℝ} (hz : ydata u t = 0) :
    ydata (tile u) t = 0 := by
  have hz₁ : slice u t = 0 := congrArg Prod.fst hz
  have hz₂ : slice (pd 0 u) t = 0 := congrArg Prod.snd hz
  apply Prod.ext
  · change slice (tile u) t = 0
    rw [tile_slice, hz₁]
    funext x
    simp [roll]
  · funext x
    obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
    change slice (pd 0 (tile u)) t x = 0
    rw [← (wrap_tile u).pd 0 t x k, slice, pd_congr _ (tile_germ h hd (by simpa using hk))]
    exact congrFun hz₂ _

lemma tile_out (h : Supported D u) (hd : CylDomain D) (t : ℝ)
    (x : X 3) (hx : x ∈ cell (outside D)) :
    (ydata (tile u) t).1 x = 0 ∧ (ydata (tile u) t).2 x = 0 := by
  rw [cell_outside, cell, closure_orbit (hd.compact.isBounded.subset interior_subset),
    hd.lip.closure_interior, hd.compact.isClosed.closure_eq] at hx
  change x ∉ orbit D at hx
  have he : tile u =ᶠ[𝓝 (X.cons t x)] 0 :=
    h.tile.germ (isClosed_orbit hd.compact) (by simpa using hx)
  exact ⟨he.self_of_nhds, (pd_congr 0 he).trans (pds_zero [0])⟩

lemma cube_bill (h : Supported D u) (hd : CylDomain D) (t : ℝ) (w : List (Fin 3)) :
    norm2 cubeVol (beam (tile u) t w) = bill u t w :=
  cube_eq hd (fun _ hx => beam_congr (tile_germ h hd (by simpa using hx)) _)
    (fun _ hx => h.beam hd.compact.isClosed _ _ hx)

variable [DecidableEq ι]

lemma cube_err {u : X 4 → ι → ℝ} (h : Supported D u) (hd : CylDomain D)
    (A : LinearEq ι) (d : ℕ) (t : ℝ) :
    norm2 cubeVol (slice (err (liftN d A) (nabN (tile u) d)) t) = billEq D A u d t := by
  have hz : ∀ x, x ∉ D → slice (err (liftN d A) (nabN u d)) t x = 0 := by
    intro x hx
    rw [slice, err_congr rfl (nabN_germ (h.germ hd.compact.isClosed (by simpa using hx)) _),
      nabN_zero, err_zero]; rfl
  exact (cube_eq hd (fun _ hx =>
    err_congr rfl (nabN_germ (tile_germ h hd (by simpa using hx)) _)) hz).trans
      (n2_region hz hd.compact.measurableSet)

section
variable {S : Scale} {k : ℕ} {L : LinearEq ι} {T : ℋ ℝ}
  {A : ℋ (LinearEq ι)} {u : ℋ (X 4 → ι → ℝ)}

/-! ### Conclusion

Normalize to level d+1 by dividing by S^d. For d positive this
already ensures small low energy uniformly in t (`Run.low`).
-/

lemma Finisher.cv (h : Finisher S k D L T A u) (hd : CylDomain D)
    (w : List (Fin 3)) (hw : w.length ≤ k)
    {p : ℝ} (hg : ∀ d, 1 ≤ d → d ≤ k → Damped d D p L) :
    Cv (bill u T w / S.val ^ w.length) 0 := by
  by_cases hlen : 1 ≤ w.length
  case neg =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [this] using h.low
  let d := w.length
  let r : ℋ ℝ := (S.val ^ d)⁻¹
  let v : ℋ (X 4 → ι → ℝ) := r • u
  have hs : Ev (1 ≤ S.val) := by dominance only
  have hr : Ev (0 < r) := hs.mono (fun hs => by unfold r; positivity)
  have hz : Ev (Supported D v) := h.supp.mono (fun h => h.smul _)
  have hb : Ev (∀ t ∈ Icc 0 T, Energy d S.val v t r) := by
    evt [hs, h.energy] with hs he
    intro t ht
    have hp : 0 < S.val ^ d := by positivity
    rw [Energy.rescale hp, mul_inv_cancel₀ hp.ne']
    exact (he t ht).lower hw
  suffices Run S d D L T A (tile v) by
    refine (this.terminal (hg _ hlen hw) w le_rfl).congr' ?_
    change Ev (_ = _)
    evt [hr, hz]
    rw [cube_bill hz hd, bill_smul, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  have hu : Ev (COn (d+2) u (slab (Icc 0 T))) := h.smooth.mono fun hc x hx =>
    (hc _ hx).of_le (by push_cast; gcongr)
  refine ⟨h.pos, h.close, ?_, Ev.all (wrap_tile _),
    hz.mono (fun hz t _ => tile_out hz hd t), ?_, ?_, ?_, ?_⟩
  · evt [hz, hu]
    exact tile_smooth hz hd (fun x hx => contDiffAt_const.smul (hu _ hx))
  · intro hT
    evt [hz, h.start hT] with hz he
    apply tile_zero hz hd
    rw [ydata_smul, he, smul_zero]
  · evt [hs, hr, hz, hb]
    intro t ht l hl
    rw [cube_bill hz hd]
    refine (hb _ ht _ hl).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hl) hr.le).trans ?_
    exact (inv_mul_cancel₀ (by positivity)).le
  · intro t ht
    have hc : Cv r 0 := cv_zero_iff.mpr (by unfold r; dominance only [show 1 ≤ d from hlen])
    refine squeeze_zero' (.of_forall (fun _ => norm2_nonneg ..)) ?_ hc
    change Ev (_ ≤ _)
    evt [hz, hb, ht]
    exact (cube_bill hz hd t []).le.trans (hb t ht).low
  · intro t ht
    refine (h.forcing d hlen hw t ht).congr' ?_
    change Ev (_ = _)
    evt [hr, hz, hu, ht]
    rw [cube_err hz hd, billEq_smul (fun x => hu _ (by simpa [slab] using ht)),
      Real.norm_of_nonneg hr.le, div_eq_inv_mul]

/-- From HF decay for the lifted systems and the low-energy estimate
(the latter needed only at terminal time), the terminal scaled energy
tends to zero. Internally: it is eventually bounded by any fixed b. -/
public theorem Finisher.terminal (h : Finisher S k D L T A u) (hd : CylDomain D)
    {p : ℝ} (hg : ∀ d, 1 ≤ d → d ≤ k → Damped d D p L)
    {b : ℝ} (hb : 0 < b) : Ev (Energy k S.val u T b) := by
  unfold Energy
  refine Ev.forall_words fun w hw => ?_
  have hc := h.cv hd w hw hg
  have ht : Ev (bill u T w / S.val ^ w.length ≤ b) := hc (Iic_mem_nhds hb)
  evt [ht, show Ev (0 < S.val) by dominance only] with ht hs
  exact (div_le_iff₀ (pow_pos hs _)).mp ht

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
