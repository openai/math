module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer.APIMixerDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Reading the quartic through the angular integral

For the packet analysis in ADS qpack we need the resonant quartic on
effective profiles. The tree calculation (ADS qquartic; here via the
compact angular operator, `Tree.Quartet`) gives a real-variable identity.
This file handles passing that identity to the zoom calculus:

* The quartic with Schwartz representatives is well-defined.
* The compressed two-angle kernel pairing on packets reads the real
  pairing.
* Likewise for the integrand of the radial operator. The radial origin
  and the angular second derivatives here both need care.

The spin-fiber calculation lets the later estimates stay entirely on
helicity pairs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix ZoomCalc.ZRead

open Ultra ZoomCalc Mixer ADS.Tree Tree.Spec
open scoped ComplexConjugate Real

-- Match instance paths in Tree

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise CartVolume
sb_fix_matrix
open scoped Tree.FastComplex

/-! ## Representative independence -/

variable [SchAPI]

theorem rapFormula (q d : ℝ) : RapOp (pairFormula q d) :=
  (mainAPI.mainOp_tame.toRapOp.op_smul (q : ℂ)).op_add
    (tame_project.toRapOp.op_smul (d : ℂ))

section
variable [Zoom]

def tw (x y : WallOsc) (p : Duo) : KC := x p.1 * y p.2

theorem tensorLift {x y : WallOsc} {a b : Hy GravOsc}
    (hx : RapLift x a) (hy : RapLift y b) : RapLift (tw x y) (tensor a b) where
  rapid := (hx.rapid.and hy.rapid).mono (fun h ↦ rapid_tensor h.1 h.2)
  mod n := (((Moderate.const (2 ^ n)).mul (hx.mod n)).mul (hy.mod n)).of_bound
    (.of_le (.of_forall (spn_nonneg ..))
      ((hx.rapid.and hy.rapid).mono (fun h ↦ spn_tensor h.1 h.2 n)))
  models := fun _ _ _ h ↦ (hx.reads h.fst).mul (hy.reads h.snd)

theorem tameObs_ip2 {F : Hy PairFn} (hf : TameRap F) : TameObs (ip2 F) where
  obs := hf.rapid.mono fun h ↦ h.rapObs_ip2
  bound := by
    obtain ⟨C, hC, H⟩ := norm2_est (E := Pr)
    let n := Module.finrank ℝ Pr + 1
    refine ⟨n, _, ((Moderate.const C).mul (hf.mod n)).mul (.const C), hf.rapid.mono ?_⟩
    intro _ h g hg
    refine (h.ip2_le hg).trans ?_
    rw [mul_assoc (_ * _) C]
    exact mul_le_mul (H h) (H hg) (norm2_nonneg _) ((norm2_nonneg _).trans (H h))

variable [BridgeTheory]

def repIp (f g : Duo → KC) : KC := ofZ KC (ip2 (rapRep f) (rapRep g))

theorem repIp_reads {F G : Hy PairFn} {f g : Duo → KC} (hf : RapLift f F) (hg : RapLift g G) :
    Reads (repIp f g) (ip2 F G) := by
  -- Switch to arbitrary representative in the bra via conjugation
  have o := tameObs_ip2 hg.rep.toTameRap
  have H : Reads (conj (repIp g f)) (ip2 F (rapRep g)) :=
    (o.reads hf).conj.congr (.of_forall (ip2_conj ..))
  have H' : Reads (conj (repIp g f)) (ip2 (rapRep f) (rapRep g)) :=
    (o.reads hf.rep).conj.congr (.of_forall (ip2_conj ..))
  rw [repIp, H'.ofZ_eq, ← H.ofZ_eq]
  exact (tameObs_ip2 hf.toTameRap).reads hg

variable [SecNorm] [OptNorm] [Quartet]

def act (x y : WallOsc) : Duo → KC :=
  shadowZ Duo KC (pairFormula qOpt Quartet.dShift (rapRep (tw x y)))

theorem act_reads {x y z w : WallOsc} {a b c d : Hy GravOsc}
    (hx : RapLift x a) (hy : RapLift y b) (hz : RapLift z c) (hw : RapLift w d) :
    Reads (repIp (tw z w) (act x y)) (actualB a b c d) :=
  (repIp_reads (tensorLift hz hw) ((tensorLift hx hy).map (rapFormula ..))).congr
    (((hx.rapid.and hy.rapid).and (hz.rapid.and hw.rapid)).mono
      fun ⟨⟨e, f⟩, g, h⟩ ↦ (Quartet.formula e f g h).symm)

/-- Representative independence, even without the softness assumption. -/
theorem reads_action {x y z w : WallOsc} {a b c d : Hy GravOsc}
    (hx : RapLift x a) (hy : RapLift y b) (hz : RapLift z c) (hw : RapLift w d) :
    Reads (B x y z w) (actualB a b c d / (2*qOpt : ℂ)) := by
  have h := Reads.complex ((2*qOpt : ℂ)⁻¹)
  simp only [B, div_eq_mul_inv]
  rw [((act_reads hx.rep hy.rep hz.rep hw.rep).mul h).ofZ_eq]
  exact (act_reads hx hy hz hw).mul h

end

/-! ## Azimuth and real regularity -/

open MeasureTheory
open scoped ContDiff

section
variable {F G : FibFn}

-- The meridian identity from the weight-zero sector, with the weight hypothesis
-- on the ket required only in one color.

theorem meridian (h : WeightZero G) (hG : Rapid G) (hF : Rapid F)
    (d) (k : ∀ r, R d (turn r) F = F) (s r) :
    ip G (A d s F) = ip G (R d (arc s r) F) := by
  have e u : ip G (R d (arc s u) F) = ip G (R d (arc s r) F) := by
    obtain ⟨a, b, eqn⟩ := exists_turn_of_height
      (show height (arc s u) = height (arc s r) by rw [height_arc, height_arc])
    rw [eqn, R_mul, k, R_mul]
    conv_lhs => enter [1]; rw [← h d a]
    exact ip_R_R ..
  rw [obs_A (obs_ip hG).toRapObs d s hF]
  simp [e]

/-- On the invariant sector we can choose either azimuth freely, simultaneously. -/
theorem biArc_rot (hG : Rapid G) (hF : Rapid F)
    (g : WeightZero G) (f : WeightZero F) (x y r s) :
    biArc (ip G) F false x y = ip G (R true (arc y s) (R false (arc x r) F)) := by
  have k := f.avg hF true y
  refine (g.ip_meridian k hG (rapid_A _ _ hF) false x r).trans ?_
  refine (congrArg (ip G) (R_A true (arc x r) y hF)).trans ?_
  refine meridian g hG (rapid_R false _ hF) true ?_ y s
  intro t
  exact (R_comm F true _ _).trans (congrArg _ (f true t))

end

section
variable [Zoom] {F G : Hy FibFn}

omit [SchAPI] in
theorem tame_apply {I : Type} {k} {T : I → FibOp} (h : UTame k T) (i : Hy I)
    (hf : TameRap F) : TameRap (T i F) where
  rapid := hf.rapid.mono fun f ↦ h.rapid _ f
  mod n :=
    let ⟨A, _, b⟩ := h.tame n
    ((Moderate.const A).mul (hf.mod _)).of_bound (.of_le (.of_forall (spn_nonneg ..))
      (hf.rapid.mono fun f ↦ b i f))

theorem tame_size (hf : TameRap F) : Moderate (size F) :=
  let ⟨A, _, b⟩ := size_est
  ((Moderate.const A).mul (hf.mod _)).of_bound (.of_le (.of_forall (size_nonneg _))
    (hf.rapid.mono fun f ↦ b f))

theorem tame_ip (hf : TameRap F) (hg : TameRap G) : Moderate ‖ip F G‖ :=
  ((tame_size hf).mul (tame_size hg)).of_bound (.of_le (.of_forall (norm_nonneg _))
    ((hf.rapid.and hg.rapid).mono fun h ↦ ip_le h.1 h.2))

/-- Uniform derivative control of meridian matrix elements, in the
only sense needed for transferring derivatives. -/
theorem tameZ_rot (hf : TameRap F) (hg : TameRap G) (d : Bool) :
    TameZ (fun t => ip G (R d (arc t 0) F)) (Set.univ : Set K) := by
  intro _ _ x _ n
  refine ⟨(hf.rapid.and hg.rapid).mono (fun h ↦
    ((smooth_arc (obs_ip h.2).toRapObs d 0 h.1).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt), ?_⟩
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction n generalizing F with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact tame_ip hg (tame_apply (uTame_R d) _ hf)
  | succ n ih =>
    refine (ih (hf.map (tame_gen d 0).toRapOp)).congr ((hf.rapid.and hg.rapid).mono ?_)
    intro _ h
    rw [iteratedDeriv_succ', deriv_obs_arc (obs_ip h.2).toRapObs d 0 h.1]

/-- A zoom model of a single-angle scalar pairing. -/
structure Axis (F G : Hy FibFn) (d : Bool) (g : K → KC) : Prop where
  ket : TameRap F
  bra : TameRap G
  ket_w : Ev (WeightZero F)
  bra_w : Ev (WeightZero G)
  models : ModelsOn g (fun t => ip G (A d t F)) Set.univ

namespace Axis
variable [TransferTheory] {g : K → KC} {d : Bool}

theorem cas (h : Axis F G d g) :
    Reads ((-2 : K) • iterZ 2 g 0 1) (ip G (Cas d F)) := by
  have e : Ev ((fun t ↦ ip G (A d t F)) = fun t ↦ ip G (R d (arc t 0) F)) :=
    ((h.bra_w.and h.ket_w).and (h.bra.rapid.and h.ket.rapid)).mono
      fun ⟨⟨gw, fw⟩, gr, fr⟩ ↦ funext fun _ ↦ gw.ip_meridian fw gr fr ..
  have m : ModelsOn g (fun t => ip G (R d (arc t 0) F)) Set.univ :=
    fun _ hu _ hx ↦ (h.models hu hx).congr (e.mono fun e ↦ congrFun e _)
  have v : Reads (1 : Fin 2 → K) (fun _ ↦ 1) := fun _ ↦ .one
  have r := m.reads_iterZ (tameZ_rot h.ket h.bra d) .univ .zero v
  refine ((show Reads (-2 : K) (-2) by zread).smul r).congr
    ((e.and (h.bra.rapid.and h.ket.rapid)).mono ?_)
  rintro _ ⟨e', gr, fr⟩
  rw [cas_eq (obs_ip gr).toRapObs d fr, e', iteratedDeriv_eq_iteratedFDeriv]

def rem (g : K → KC) (t : K) : KC :=
  g t - g 0 + (K.sin t ^ 2 / 4) • ((-2 : K) • iterZ 2 g 0 1)

theorem rem_reads (h : Axis F G d g) {t : K} {u : Hy ℝ} (ht : Reads t u) :
    Reads (rem g t) (ip G (remainderOp d u F)) := by
  have a := h.models (Set.mem_univ _) ht
  have b := h.models (Set.mem_univ _) .zero
  simp only [A_zero] at b
  have c : Reads (K.sin t ^ 2 / 4) (Real.sin u ^ 2 / 4) := by zread [ht]; norm_num
  refine ((a.sub b).add (c.smul h.cas)).congr ((h.bra.rapid.and h.ket.rapid).mono ?_)
  rintro _ ⟨gr, fr⟩
  have o := (obs_ip gr).toRapObs
  have f := rapid_A d u fr
  have j := rapid_Cas d fr
  rw [remainderOp, o.add (f.sub fr) (j.smul _), o.sub f fr, o.smul _ j]

omit [SchAPI] [TransferTheory] in
theorem koFog_rem (g : K → K → KC) (t : K) (ht : K.sin t ≠ 0) :
    koFog g t = (4 / K.sin t ^ 3) • rem (g t) t := by
  unfold koFog rem
  match_scalars <;> field_simp

end Axis

/-- Read biArc through a two-angle model. -/
structure Shell (F G : Hy FibFn) (d : Bool) (g : K → K → KC) : Prop where
  ket : TameRap F
  bra : TameRap G
  ket_w : Ev (WeightZero F)
  bra_w : Ev (WeightZero G)
  reads {t s : K} {u v : Hy ℝ} : Reads t u → Reads s v →
    Reads (g t s) (biArc (ip G) F d u v)

namespace Shell
variable {g : K → K → KC} {d : Bool}

theorem swap (h : Shell F G d g) : Shell F G (!d) (Function.swap g) where
  ket := h.ket
  bra := h.bra
  ket_w := h.ket_w
  bra_w := h.bra_w
  reads ht hs := (h.reads hs ht).congr (h.ket.rapid.mono fun f ↦ by
    unfold biArc
    rw [Bool.not_not, A_comm d _ _ f])

theorem axis (h : Shell F G d g) {t : K} {u : Hy ℝ} (ht : Reads t u) :
    Axis F (A d u G) (!d) (g t) where
  ket := h.ket
  bra := tame_apply (uTame_A d) _ h.bra
  ket_w := h.ket_w
  bra_w := (h.bra_w.and h.bra.rapid).mono fun ⟨gw, gr⟩ ↦ gw.avg gr _ _
  models := fun _ _ _ hs ↦ (h.reads ht hs).congr ((h.bra.rapid.and h.ket.rapid).mono
    fun ⟨gr, fr⟩ ↦ (ip_A d _ gr (rapid_A _ _ fr)).symm)

omit [SchAPI] in
theorem kip_origin (h : Shell F G d g) :
    Reads (g 0 0) (ip G F) := by
  simpa only [biArc, A_zero] using h.reads .zero .zero

theorem density_regular [TransferTheory] (h : Shell F G false g)
    {t : K} {u : Hy ℝ} (ht : Reads t u) (hne : K.sin t ≠ 0) :
    Reads (koOp g t) ((2⁻¹ : ℝ) • ip G (mainDensity u F)) := by
  have a : Reads (4 / K.sin t ^ 3) (4 / Real.sin u ^ 3) := by
    zread [ht]
    exact pow_ne_zero _ hne
  have b : Reads (2⁻¹ : K) (2⁻¹) := by zread; norm_num
  rw [koOp, Axis.koFog_rem _ _ hne, Axis.koFog_rem _ _ hne, ← smul_add]
  apply b.smul
  refine (a.smul (((h.axis ht).rem_reads ht).add ((h.swap.axis ht).rem_reads ht))).congr
    ((h.bra.rapid.and h.ket.rapid).mono ?_)
  rintro _ ⟨gr, fr⟩
  rw [obs_main_density (obs_ip gr).toRapObs fr]
  simp only [ip_A _ _ gr (rapid_rem _ _ fr), Bool.not_false, Bool.not_true]

theorem density_flat (h : Shell F G d g)
    {u : Hy ℝ} (hu : Ev (u ∈ Set.Icc 0 (π/2))) (hf : Flat u) :
    Flat ‖ip G (mainDensity u F)‖ := by
  have rapid := h.ket.rapid.mono fun f ↦ mainAPI.rapid_density u f
  have s (n) : Flat (spn n (mainDensity u F)) := by
    obtain ⟨C, _, b⟩ := mainAPI.density_bound n
    refine ((hf.mul_left (.const C)).mul_left (h.ket.mod (n+8))).of_bound (.of_le
      (.of_forall (spn_nonneg ..)) ((hu.and h.ket.rapid).mono ?_))
    rintro _ ⟨ut, f⟩
    exact (b ut f).trans (mul_comm _ _).le
  have q : Flat (size (mainDensity u F)) := by
    obtain ⟨C, _, b⟩ := size_est
    exact ((s _).mul_left (.const C)).of_bound (.of_le (.of_forall (size_nonneg _))
      (rapid.mono fun r ↦ b r))
  exact (q.mul_left (tame_size h.bra)).of_bound (.of_le (.of_forall (norm_nonneg _))
    ((h.bra.rapid.and rapid).mono fun ⟨r, s⟩ ↦ ip_le r s))

/-- Density identity, including at zero (flat angle). -/
theorem density [TransferTheory] (h : Shell F G false g)
    {t : K} {u : Hy ℝ} (ht : Reads t u) (hu : Ev (u ∈ Set.Icc 0 (π/2))) :
    Reads (koOp g t) ((2⁻¹ : ℝ) • ip G (mainDensity u F)) := by
  by_cases e : K.sin t = 0
  · rw [koOp]
    apply (show Reads (2⁻¹ : K) 2⁻¹ by zread; norm_num).smul
    simp only [koFog, e, inv_zero, zero_smul, add_zero]
    apply reads_zero_iff_flat_norm.mpr
    apply h.density_flat hu
    refine ((ht.sin.flat_iff.mpr e).mul_left (.const ((2 / π)⁻¹))).of_bound
      (.of_le (hu.mono fun h ↦ h.1) (hu.mono ?_))
    intro _ ht
    exact (le_inv_mul_iff₀ (by positivity : 0 < 2 / π)).mpr (Real.mul_le_sin ht.1 ht.2)
  · exact h.density_regular ht e

end Shell

end

/-! ## Putting back the optical normalization -/

def density (G F : FibFn) (u : ℝ) : ℂ := (2⁻¹ : ℝ) • ip G (mainDensity u F)

theorem integrable_density {G F : FibFn} (hg : Rapid G) (hf : Rapid F) :
    IntervalIntegrable (density G F) volume 0 (π / 2) := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le (show 0 ≤ π / 2 by positivity)]
  exact ((obs_ip hg).toRapObs.integrable (Vanish.main.integral hf)).smul (2⁻¹ : ℝ)

def fullRaw (k : ℝ) (G F : FibFn) : ℂ :=
  k • ip G F + ∫ u in (0:ℝ)..π / 2, density G F u

theorem fullRaw_eq {q d : ℝ} (hq : 0 < q) {f g : PairFn} (hf : Rapid f) (hg : Rapid g) :
    fullRaw (d / (2*q)) (liftPair g) (liftPair f) =
      form (pairFormula q d) f g / (2*q : ℂ) := by
  have em : ip2 g (mainOp f) = ip (liftPair g) (Main (liftPair f)) :=
    admissible_main.form_eq hf hg
  unfold form pairFormula fullRaw density
  rw [ip_lift hg hf, intervalIntegral.integral_smul,
    ← obs_main (obs_ip (rapid_lift hg)).toRapObs (rapid_lift hf), ← em]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hg.ip2_add_right
    ((mainAPI.mainOp_tame.rapid hf).smul _) ((rapid_project hf).smul _),
    ip2_smul_right, ip2_smul_right]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

section
variable [SecNorm] [OptNorm] [Quartet]

def shift : ℝ := Quartet.dShift / (2*qOpt)

def embedRaw (a b : GravOsc) : FibFn := liftPair (tensor a b)

theorem reads_full [Zoom] [BridgeTheory] {x y z w : WallOsc} {a b c d : Hy GravOsc}
    (hx : RapLift x a) (hy : RapLift y b) (hz : RapLift z c) (hw : RapLift w d) :
    Reads (B x y z w) (fullRaw shift (embedRaw c d) (embedRaw a b)) := by
  refine (reads_action hx hy hz hw).congr
    (((hx.rapid.and hy.rapid).and (hz.rapid.and hw.rapid)).mono ?_)
  rintro _ ⟨⟨a, b⟩, c, d⟩
  rw [Quartet.formula a b c d]
  exact (fullRaw_eq OptNorm.pos (rapid_tensor a b) (rapid_tensor c d)).symm

end

/-! ## Compressing the spin fiber -/

open scoped Matrix
open Spin

section
omit [SchAPI]

def CornerOnly (F : FibFn) : Prop :=
  ∀ i ∉ Set.range corner, ∀ p, F p i = 0

theorem cornerOnly_lift (f) : CornerOnly (liftPair f) := by
  intro i hi p
  have e : ∀ s, i ≠ corner s := fun s h ↦ hi ⟨s, h.symm⟩
  simp [liftPair, embed, e]

def pick {α : Type} (s : Signs) (x y : α) := if sector s then x else y

theorem product_corner (x y) (s t) :
    (Spec.rep true y * Spec.rep false x) (corner s) (corner t) =
      if sector s = sector t then qmat (pick s x y).1 (pole s) (pole t) ^ 8 else 0 := by
  unfold Spec.rep
  rw [← blocks_mul, blocks_apply]
  have b (p : Bool) :
      block true y p * block false x p = S3.spin 8 (if p then x else y) := by
    cases p <;> simp only [block, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, one_mul, mul_one]
  rw [b, spin_corner]
  rfl

theorem sum_sector (s : Signs) (f : Signs → ℂ) :
    (∑ t, if sector s = sector t then f t else 0) = f s + f (signsCompl s) := by
  rw [signs_sum]
  rcases s with ⟨_|_, _|_⟩ <;> simp [sector, signsCompl, add_comm]

theorem product_corner_apply (x y) (s) (v : Fib)
    (h : ∀ i ∉ Set.range corner, v i = 0) :
    ((Spec.rep true y * Spec.rep false x) *ᵥ v) (corner s) =
      qmat (pick s x y).1 (pole s) (pole s) ^ 8 * v (corner s) +
      qmat (pick s x y).1 (pole s) (pole (signsCompl s)) ^ 8 * v (corner (signsCompl s)) := by
  unfold Matrix.mulVec dotProduct
  refine Eq.trans ?_ (sum_sector s (fun t ↦ qmat (pick s x y).1 (pole s) (pole t)^8 * v (corner t)))
  symm
  refine Fintype.sum_of_injective _ corner_injective _ _ (fun i hi ↦ ?_) (fun t ↦ ?_)
  · rw [h i hi, mul_zero]
  · beta_reduce
    rw [product_corner, ite_mul, zero_mul]

theorem diagArc (s : Signs) (t r) :
    qmat (arc t r).1 (pole s) (pole s) = qa (arc t r) := by
  rw [qmat_ab, qa_arc]
  unfold pole
  split <;> simp only [mat2_00, mat2_11, Complex.conj_ofReal]

theorem offArc (s : Signs) (p : S3) :
    qmat p.1 (pole s) (pole (signsCompl s)) ^ 8 =
      if s.1 then conj (qb p ^ 8) else qb p ^ 8 := by
  rw [qmat_ab]
  rcases s with ⟨_|_, _⟩ <;>
    simp [pole, signsCompl, mat2_01, mat2_10, (by decide : Even 8).neg_pow]

def bit (i : Bool) : Fin 2 := if i then 1 else 0

variable [Zoom]

def spot (v : HH) (s : Signs) : KC := v (bit s.1) (bit s.2)

theorem spot_both (θ φ τ ψ : K) (s : Signs) (v : HH) :
    spot (bothHel θ φ τ ψ v) s =
      let a := pick s θ τ
      let b := pick s φ (-ψ)
      let c := mixB a b ^ 8
      (K.cos (a/2) ^ 8) • spot v s +
        (if s.1 then conj c else c) * spot v (signsCompl s) := by
  rcases s with ⟨_|_, _|_⟩ <;> rfl

omit [Zoom] in
theorem pick_arc (s : Signs) (θ φ τ ψ : ℝ) :
    pick s (arc θ φ) (arc τ ψ) = arc (pick s θ τ) (pick s φ ψ) := by
  unfold pick
  split <;> rfl

theorem pick_read (s : Signs) {x y : K} {a b : Hy ℝ} (hx : Reads x a) (hy : Reads y b) :
    Reads (pick s x y) (pick s a b) := by
  by_cases h : sector s = true <;> simp only [pick, h, ↓reduceIte]
  · exact hx
  · exact hy

theorem reads_cis {θ : K} {t : Hy ℝ} (h : Reads θ t) :
    Reads (KC.phase θ) (cis t) :=
  h.phase.congr (.of_forall (congrArg Complex.exp (mul_comm ..)))

variable {θ φ τ ψ : K} {t r u l : Hy ℝ}

theorem reads_mixB (ht : Reads θ t) (hr : Reads φ r) :
    Reads (mixB θ φ) (qb (arc t r)) := by
  have h : Reads (K.sin (θ/2)) (Real.sin (t/2)) := by zread [ht]; norm_num
  exact (h.smul (reads_cis hr)).congr (.of_forall fun [_] ↦ by rw [qb_arc, Complex.real_smul])

theorem reads_flipRight {p : Duo} {z : Hy Pr} (h : Reads p z) :
    Reads (flipRight p) (flipB z) :=
  h.fst.pair h.snd.spinFlip

theorem reads_mixPt (ht : Reads θ t) (hr : Reads φ r)
    {p : Duo} {z : Hy Pr} (hp : Reads p z) :
    Reads (mixPt θ φ p) (Spec.rot false (arc t r) z) := by
  have c : Reads (K.cos (θ/2)) (Real.cos (t/2)) := by zread [ht]; norm_num
  have b := reads_mixB ht hr
  have x := hp.fst.asSpin
  have y := hp.snd.asSpin
  have a := ((c.smul x).sub (b.conj.smul y)).asReal
  have d := ((b.smul x).add (c.smul y)).asReal
  refine (a.pair d).congr (.of_forall ?_)
  intro _
  refine Prod.ext ?_ ?_
  · exact Eq.trans (congrArg asReal (by rw [rot_x_fst, qa_arc, neg_smul,
      Complex.coe_smul, sub_eq_add_neg])) (asReal_asSpin _)
  · exact Eq.trans (congrArg asReal (by rw [rot_x_snd, qa_arc, Complex.conj_ofReal,
      Complex.coe_smul])) (asReal_asSpin _)

def rawPt (t r u l : ℝ) (z : Pr) : Pr :=
  Spec.rot false (arc t r) (Spec.rot true (arc u (-l)) z)

theorem reads_point (ht : Reads θ t) (hr : Reads φ r) (hu : Reads τ u) (hl : Reads ψ l)
    {p : Duo} {z : Hy Pr} (hp : Reads p z) :
    Reads (bothPt θ φ τ ψ p) (rawPt t r u l z) := by
  have y : Reads (rotPt true τ ψ p) (Spec.rot true (arc u (-l)) z) :=
    (reads_flipRight (reads_mixPt hu hl.neg (reads_flipRight hp))).congr
      (.of_forall (rot_y ..).symm)
  exact reads_mixPt ht hr y

def rise (a b : ℝ) (s : Signs) (v : Fib) : ℂ :=
  let c := qb (arc a b) ^ 8
  (Real.cos (a/2) ^ 8) • v (corner s) +
    (if s.1 then conj c else c) * v (corner (signsCompl s))

theorem reads_spot (ht : Reads θ t) (hr : Reads φ r) (hu : Reads τ u) (hl : Reads ψ l)
    {p : HH} {v : Hy Fib} (hv : ∀ s, Reads (spot p s) (v (corner s))) (s : Signs) :
    Reads (spot (bothHel θ φ τ ψ p) s)
      (rise (pick s t u) (pick s r (-l)) s v) := by
  rw [spot_both]
  have a := pick_read s ht hu
  have b := pick_read s hr hl.neg
  have c := reads_mixB a b
  simp only [rise]
  zread [a, c, hv]
  norm_num

def burst (t r u l : ℝ) (F : FibFn) : FibFn :=
  R true (arc u (-l)) (R false (arc t r) F)

omit [Zoom] in
theorem burst_corner {F : FibFn} (hf : CornerOnly F) (t r u l : ℝ) (z : Pr) (s : Signs) :
    burst t r u l F z (corner s) =
      rise (pick s t u) (pick s r (-l)) s (F (rawPt t r u l z)) := by
  unfold burst R
  rw [Matrix.mulVec_mulVec, product_corner_apply _ _ _ _ (fun i hi ↦ hf i hi _), pick_arc,
    diagArc, qa_arc, offArc]
  unfold rise rawPt
  rw [← Complex.ofReal_pow, Complex.real_smul]

def cell (s : Signs) (a : Twin) : Duo → KC :=
  fun p ↦ spot (a p) s

/-- Read the four extreme components of a real compact-sector state.
No condition on the remaining spin components. -/
structure Cut (a : Twin) (F : Hy FibFn) : Prop where
  soft : SoftZ a
  tame : TameRap F
  reads {p : Duo} {z : Hy Pr} : Reads p z → ∀ s,
    Reads (spot (a p) s) (F z (corner s))

variable {F : Hy FibFn} {a : Twin}

theorem Cut.rap (h : Cut a F) (s) :
    RapLift (cell s a) (coord (corner s) F) where
  toTameRap := h.tame.map (tame_coord _).toRapOp
  models := fun _ _ _ hx ↦ h.reads hx s

/-- The corner reading for a real invariant state supported on the corners. -/
structure Stage (a : Twin) (F : Hy FibFn) : Prop extends Cut a F where
  only : Ev (CornerOnly F)
  weight : Ev (WeightZero F)

end

theorem ip_corner {F G : FibFn} (hg : Rapid G) (hf : Rapid F) (go : CornerOnly G) :
    ip G F = ∑ s, ip2 (coord (corner s) G) (coord (corner s) F) := by
  rw [ip_sum hg hf]
  symm
  refine Fintype.sum_of_injective _ corner_injective _ _ ?_ (fun i ↦ rfl)
  intro i hi
  simp [ip2, coord, go i hi]

section
variable [Zoom] {a b : Twin} {F G : Hy FibFn}

omit [SchAPI] in
theorem kip_cell (a b : Twin) :
    kip2 b a = ∑ s, kip2 (cell s b) (cell s a) := by
  simp only [kip2_pi]
  simp only [Fin.sum_univ_two, signs_sum, add_assoc]
  rfl

theorem Stage.read_ip [BridgeTheory] (hb : Stage b G) (ha : Cut a F) :
    Reads (kip2 b a) (ip G F) := by
  have h (s) : Reads (kip2 (cell s b) (cell s a))
      (ip2 (coord (corner s) G) (coord (corner s) F)) :=
    (hb.toCut.rap s).reads_kip2 (ha.rap s) ((hb.soft.apply _).apply _) ((ha.soft.apply _).apply _)
  rw [kip_cell]
  exact (Reads.sum (fun s _ ↦ h s)).congr
    (((hb.tame.rapid.and ha.tame.rapid).and hb.only).mono fun ⟨⟨g, f⟩, go⟩ ↦
      (ip_corner g f go).symm)

theorem Stage.turn (ha : Stage a F)
    {θ φ τ ψ : K} {t r u l : Hy ℝ}
    (ht : Reads θ t) (hr : Reads φ r) (hu : Reads τ u) (hl : Reads ψ l)
    (soft : SoftZ (rotBoth θ φ τ ψ a)) :
    Cut (rotBoth θ φ τ ψ a) (burst t r u l F) where
  soft := soft
  tame := tame_apply (uTame_R true) (arc u (-l))
    (tame_apply (uTame_R false) (arc t r) ha.tame)
  reads hp s :=
    (reads_spot ht hr hu hl (ha.reads (reads_point ht hr hu hl hp)) s).congr
      (ha.only.mono fun h ↦ (burst_corner h ..).symm)

theorem Stage.shell [BridgeTheory] (ha : Stage a F) (hb : Stage b G)
    (soft : ∀ θ φ τ ψ, SoftZ (rotBoth θ φ τ ψ a)) :
    Shell F G false (mixShell a b) where
  ket := ha.tame
  bra := hb.tame
  ket_w := ha.weight
  bra_w := hb.weight
  reads {t s u v} ht hs := by
    have h (φ ψ : K) : Reads (raw a b t φ s ψ) (biArc (ip G) F false u v) :=
      (hb.read_ip (ha.turn ht (.rep φ) hs (.rep ψ) (soft ..))).congr
        (((hb.tame.rapid.and ha.tame.rapid).and (hb.weight.and ha.weight)).mono
          fun ⟨⟨g, f⟩, gw, fw⟩ ↦ (biArc_rot g f gw fw ..).symm)
    let a₀ := raw a b t 0 s 0
    have e (φ ψ) : raw a b t φ s ψ = a₀ := (h _ _).uniq (h 0 0)
    simp only [mixShell, e, circleZ_const]
    exact h 0 0

end

/-! ## Matching on simple tensors -/

variable [Zoom]

def reflect (i : Bool) : Sp → Sp :=
  if i then KSpin.flip else id

omit [SchAPI] in
theorem reads_reflect {p : Sp} {z : Hy (V 4)} (h : Reads p z) (i : Bool) :
    Reads (reflect i p) (Tree.mirror i z) := by
  cases i
  · exact h
  · exact h.spinFlip

omit [SchAPI] in
theorem double_bit (x z i) :
    double x z (bit i) = (K.sqrt 2)⁻¹ • x (reflect i z) := by
  cases i <;> rfl

omit [SchAPI] in
theorem pair_double_bit (x y p i j) :
    pair (double x) (double y) p (bit i) (bit j) =
      (2 : KC)⁻¹ * (x (reflect i p.1) * y (reflect j p.2)) := by
  rw [pair, double_bit, double_bit, smul_mul_smul_comm, ← sq, inv_pow,
    K.sq_sqrt (by norm_num), KC.smul_def, KC.ofK_inv]
  norm_num

omit [SchAPI] in
theorem spot_pairS (x y p s) :
    spot (pairS (double x) (double y) p) s =
      let z := reflect s.1 p.1
      let w := reflect s.2 p.2
      (2⁻¹ * (x z * y w + x w * y z)) / 2 := by
  simp only [spot, pairS, twSym, Pi.smul_apply, Pi.add_apply, twSwap,
    pair_double_bit, smul_eq_mul, Prod.fst_swap, Prod.snd_swap]
  ring

omit [SchAPI] [Zoom] in
theorem embed_corner_raw (a b : GravOsc) (p s) :
    embedRaw a b p (corner s) =
      let x := Grav.proj a
      let y := Grav.proj b
      let z := Tree.mirror s.1 p.1
      let w := Tree.mirror s.2 p.2
      (2⁻¹ * (x z * y w + x w * y z)) / 2 := by
  rw [embedRaw, liftPair, embed_corner, project_tensor]
  rfl

theorem stage_embed
    {x y x' y' : WallOsc} {a b : Hy GravOsc}
    (hx : RapLift x a) (hy : RapLift y b)
    (mx : ModelsOn x' (Grav.proj a) Set.univ)
    (my : ModelsOn y' (Grav.proj b) Set.univ)
    (s : SoftZ (pairS (double x') (double y'))) :
    Stage (pairS (double x') (double y')) (embedRaw a b) := by
  have t := (tensorLift hx hy).toTameRap
  refine { soft := s
           tame := t.map tame_lift.toRapOp
           only := .of_forall (cornerOnly_lift _)
           weight := t.rapid.mono fun h ↦ (invariant_lift h).weight
           reads := ?_ }
  intro p z hp s
  simp only [spot_pairS, embed_corner_raw]
  have h := reads_reflect hp.fst s.1
  have j := reads_reflect hp.snd s.2
  zread [mx, my, h, j] <;> norm_num

/-! ## Radial integration -/

variable [RenderIntegrationTheory]

theorem radial [TransferTheory] {F G : Hy FibFn} {g : K → K → KC}
    (h : Shell F G false g) :
    Reads (∫ᶻ t in 0..K.pi/2, koOp g t) (∫ t in (0:ℝ)..π/2, density G F t) := by
  -- Clip on the real side: readings required on *all* representatives,
  -- including endpoints.
  let d : Hy (ℝ → ℂ) := fun t ↦ density G F (min (π/2) (max 0 t))
  have e : Ev (Set.EqOn (density G F) d (Set.uIcc 0 (π/2))) := .of_forall (by
    intro _ t ht
    rw [Set.uIcc_of_le (by positivity : 0 ≤ π / 2)] at ht
    simp only [d, max_eq_right ht.1, min_eq_right ht.2])
  have i : Ev (IntervalIntegrable d volume 0 (π/2)) :=
    ((h.bra.rapid.and h.ket.rapid).and e).mono fun ⟨⟨g, f⟩, e⟩ ↦
      (integrable_density g f).congr (e.mono Set.uIoc_subset_uIcc)
  have b : Reads (K.pi / 2) (π / 2) := by zread; norm_num
  refine (reads_boxZ_k .zero b ?_ i).congr (e.mono fun e ↦ (intervalIntegral.integral_congr e).symm)
  rw [boxZ_set_k, Set.uIcc_of_le (half_pos K.pi_pos).le]
  intro t ht u hu
  have r := b.min (Reads.zero.max hu)
  rw [max_eq_right ht.1, min_eq_right ht.2] at r
  exact h.density r (.of_forall
    ⟨le_min (by positivity) (le_max_left ..), min_le_left ..⟩)

theorem Stage.read_koKip [TransferTheory] [BridgeTheory] {a b : Twin} {F G : Hy FibFn}
    (ha : Stage a F) (hb : Stage b G) (soft : ∀ θ φ τ ψ, SoftZ (rotBoth θ φ τ ψ a)) (k : ℝ) :
    Reads (koKip (K.real k) a b) (fullRaw k G F) :=
  ((Reads.real k).smul (hb.read_ip ha.toCut)).add (radial (ha.shell hb soft))

/-! ## One-leg projection -/

def tone (x : WallOsc) : WallOsc :=
  fun z ↦ ∫ᶻ t, KC.phase (4*t) * x (KSpin.phase t z) ∂circleZ

omit [RenderIntegrationTheory] [SchAPI] in
theorem tone_fix {x : WallOsc} (hx : chiral x) : tone x = x := by
  funext z
  unfold chiral at hx
  simp only [tone, hx, ← mul_assoc, ← KC.phase_add, neg_mul, add_neg_cancel,
    KC.phase_zero, one_mul, circleZ_const]

omit [RenderIntegrationTheory] [SchAPI] in
theorem reads_factor {θ : K} {t : Hy ℝ} (ht : Reads θ t) :
    Reads (KC.phase (4*θ)) (cis t ^ 4) := by
  simp only [Grav.cis_pow_four]
  refine ((Reads.mul (by zread : Reads (4 : K) 4) ht).phase).congr (.of_forall ?_)
  intro _
  congr 1
  push_cast
  ring

theorem tone_rap {x : WallOsc} {a : Hy GravOsc} (hx : RapLift x a) :
    RapLift (tone x) (Grav.proj a) where
  toTameRap := hx.toTameRap.map Grav.tame_proj.toRapOp
  models := by
    intro z _ p hp
    simp only [tone, circleZ_eq_boxZ, Grav.proj_apply_angle,
      integral_angle_zero (Grav.periodic_twist_apply _ _)]
    have h : Reads (2*K.pi) (2*π) := by zread
    refine (h.inv (mul_ne_zero two_ne_zero K.pi_pos.ne')).smul ?_
    refine reads_boxZ_k .zero h ?_ (hx.rapid.mono fun r ↦
      (Grav.continuous_twist r.continuous p).intervalIntegrable ..)
    intro θ _ t ht
    exact (reads_factor ht).mul (hx.reads (ht.spinPhase hp))

variable [BridgeTheory] {x y : WallOsc}

theorem tone_chiral (hx : SoftZ x) : chiral (tone x) := by
  have m := tone_rap hx.rapLift
  intro θ z
  have t := Reads.rep θ
  have r := Reads.rep z
  have e := ((reads_factor t).mul (m.reads (t.spinPhase r))).eq (m.reads r) (.of_forall
    (congrFun (Grav.twist_proj _ _) _))
  rw [← e, ← mul_assoc, ← KC.phase_add, neg_mul, neg_add_cancel, KC.phase_zero, one_mul]

theorem tone_symm_of_soft (hx : SoftZ x) (hy : SoftZ y)
    (sx : SoftZ (tone x)) (sy : SoftZ (tone y)) :
    kip2 (tone x) y = kip2 x (tone y) :=
  ((tone_rap hx.rapLift).reads_kip2 hy.rapLift sx hy).eq
    (hx.rapLift.reads_kip2 (tone_rap hy.rapLift) hx sy)
    ((hx.rapLift.rapid.and hy.rapLift.rapid).mono fun h ↦ Grav.ip2_proj h.1 h.2)

def chord (x y : WallOsc) : Twin :=
  pairS (double (tone x)) (double (tone y))

theorem stage_chord (hx : SoftZ x) (hy : SoftZ y) (s : SoftZ (chord x y)) :
    Stage (chord x y) (embedRaw (rapRep x) (rapRep y)) :=
  stage_embed hx.rapLift hy.rapLift (tone_rap hx.rapLift).models
    (tone_rap hy.rapLift).models s

variable [SecNorm] [OptNorm] [Quartet]

theorem formula_of_soft [TransferTheory] {z w : WallOsc}
    (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w)
    (s : SoftZ (chord x y)) (s' : SoftZ (chord z w))
    (soft : ∀ θ φ τ ψ, SoftZ (rotBoth θ φ τ ψ (chord x y))) :
    B x y z w = koKip (K.real shift) (chord x y) (chord z w) :=
  (reads_full hx.rapLift hy.rapLift hz.rapLift hw.rapLift).uniq
    ((stage_chord hx hy s).read_koKip (stage_chord hz hw s') soft shift)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator
