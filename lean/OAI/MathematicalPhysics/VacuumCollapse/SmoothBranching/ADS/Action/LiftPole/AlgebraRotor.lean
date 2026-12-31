module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole.AlgebraChassis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralCasimir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The Maxwell tower and signed waves

Auxiliary results for the pole reduction in ADS `xlocal` §6.

* Spin matrices. A Weitzenböck identity (`disk_id`) for the norm
  square of divergence applied to the STF part of a field.
* Joint blocks. Use the Casimir difference formula, so the right
  hand side is governed by a scalar spectral multiplier. The
  transverse-traceless sections are exactly the image of the spectral
  projection on degree gap 4; spurious blocks are excluded by positive
  sum-of-squares tests (`check_exclude`).
* Maxwell-Weyl. The closedness and algebraic constraint from Chassis
  reduce to an advection equation on two TT copies. Change these
  coordinates to obtain a scalar dispersion relation.

Notation landmarks:

* `Sector` (sign, cylinder time label and pair of spatial degrees),
  `Weighting` (real multipliers);
* `shine`: reconstruct the Weyl field from the two copies;
* `rotor`: from signed amplitudes to those two copies (off TT
  its definition has some arbitrariness);
* `lamp`: combining them, including TT projection.
* `wire`: spatial one-form read from the temporal components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RM.Charge RM.Matcalc VRing
open CEFE Matrix Reflection RM Micro
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## Spin matrices
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

/-! ### Frame jets -/

abbrev Jet (E : Type) := E × (Fin 4 → E)

def onJet {E F : Type} (L : E → F) (v : Jet E) : Jet F :=
  (L v.1, fun i => L (v.2 i))

section
variable {E F I : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {f : ESU → E}

def jet (f : ESU → E) (p : ESU) : Jet E :=
  (f p, fun i => Ederiv i f p)

lemma smooth_frame (h : Cm ESU ∞ f) (i : Fin 4) :
    Cm ESU ∞ (Ederiv i f) :=
  h.frD ESU.isDFrame i (by simp)

lemma en_frame [Period] [BaseAPI] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (i : Fin 4) :
    Enacts d d (Ederiv i) (frameOp i) where
  rigid := rigid_frameOp i
  smooth _ h := smooth_frame h i
  per hp h := hp.ederiv (h.of_le (by simp)) i
  cf hp h := by
    have h1 := h.of_le (show 1 ≤ _ by simp)
    rw [cf_def, cf_def, ← coeff_Ederiv (hp.map _) (h1.postcomp (contDiff_enc d))]
    apply congrArg coeff
    have := d.symm.finiteDimensional
    exact funext fun p => frD_clm _ (h1 p) (asCLM (enc d)) i

lemma smooth_jet (h : Cm ESU ∞ f) : Cm ESU ∞ (jet f) :=
  h.prodMk (cm_pi.mpr (smooth_frame h))

lemma jet_post [FiniteDimensional ℝ E] {L : E → F} (lin : IsLinearMap ℝ L)
    (h : Cm ESU ∞ f) (p : ESU) :
    jet (fun p => L (f p)) p = onJet L (jet f p) :=
  Prod.ext rfl (funext fun i =>
    frD_clm _ (h.of_le (by simp) p) (asCLM (lin.mk' L)) i)

/-- Values of frame second derivatives subject to the bracket relation. -/
def correct (v : Jet E) (t : Fin 4 → Fin 4 → E) : Jet (Jet E) :=
  (v, fun i => (v.2 i, fun j =>
    if i ≤ j then t i j else sum4 (fun k => bracketE i j k • v.2 k) + t j i))

def second (f : ESU → E) (p : ESU) (i j : Fin 4) :=
  Ederiv i (Ederiv j f) p

lemma jet_correct (h : Cm ESU ∞ f) (p : ESU) :
    jet (jet f) p = correct (jet f p) (second f p) := by
  have h1 := h.of_le (show 1 ≤ _ by simp)
  have hg : Cm ESU 1 (fun p i => Ederiv i f p) :=
    cm_pi.mpr fun i => (smooth_frame h i).of_le (by simp)
  unfold correct jet
  refine Prod.ext rfl ?_
  dsimp only
  funext i
  rw [Ederiv, frD_prodMk _ (h1 p) (hg p)]
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only
  rw [← frD_apply _ (hg p), sum4_eq, ← Ederiv_bracket (h.of_le (by decide) p)]
  split
  · rfl
  · exact (sub_add_cancel (second f p i j) (second f p j i)).symm

end

/-! ### Spin matrices -/

abbrev Duo := Sense → Fin 3 → Fin 3 → ℝ
abbrev Short := Sense → Fin 3 → ℝ
abbrev ShortIx := Sense × Fin 3
abbrev WOp := COp WaveIx WaveIx

def duet : Duo ≃ₗ[ℝ] (WaveIx → ℝ) :=
  pi Sense (pi (Fin 3) (LinearEquiv.refl _ _))

def solo : Short ≃ₗ[ℝ] (ShortIx → ℝ) :=
  pi Sense (LinearEquiv.refl _ _)

lemma dot_duet (x y : Duo) :
    duet x ⬝ᵥ duet y = ∑ s, sum3 (fun i => sum3 (fun j => x s i j * y s i j)) := by
  simp only [duet, dot_pi, LinearEquiv.refl_apply, sum3_eq]
  rfl

lemma dot_solo (x y : Short) :
    solo x ⬝ᵥ solo y = ∑ s, sum3 (fun i => x s i * y s i) := by
  simp only [solo, dot_pi, LinearEquiv.refl_apply, sum3_eq]
  rfl

inductive Spin
  | ball | axial | stf

open LiftPole.Spin

def sqm : Spin → ℝ
  | ball => 0
  | axial => 2
  | stf => 6

def roundPart (x : Duo) : Duo :=
  fun s i j => (if i = j then 1 / 3 else 0) * sum3 (fun k => x s k k)

def part : Spin → Duo → Duo
  | ball => roundPart
  | axial => fun x s i j => (x s i j - x s j i) / 2
  | stf => fun x s i j => (x s i j + x s j i) / 2 - roundPart x s i j

def skew3 (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match i with
  | 0 => ![0, -x 2, x 1]
  | 1 => ![x 2, 0, -x 0]
  | _ => ![-x 1, x 0, 0]

lemma skew3_eq (i j) (x) : skew3 i x j = sum3 (fun l => eps3 i l j * x l) := by
  revert j
  rw [← funext_iff]
  fin_cases i <;> vring

def rotAxis (i : Fin 3) (x : Duo) : Duo :=
  fun s j k => skew3 i (fun l => x s l k) j + skew3 i (x s j) k

def takeRow (i : Fin 3) (x : Duo) : Short :=
  fun s j => part stf x s i j

def giveRow (i : Fin 3) (x : Short) : Duo :=
  part stf (fun s j k => (if i = j then 1 else 0) * x s k)

lemma lin_part (b) : IsLinearMap ℝ (part b) := by
  cases b <;> constructor <;> intro x y <;> funext s i j <;> vring

lemma lin_rotAxis (i) : IsLinearMap ℝ (rotAxis i) := by
  constructor <;> intro x y <;> funext s j k <;>
    simp only [rotAxis, Pi.add_apply, Pi.smul_apply, skew3_eq] <;> vring

lemma lin_takeRow (i) : IsLinearMap ℝ (takeRow i) := by
  constructor <;> intro x y <;> funext s j <;> vring

lemma lin_giveRow (i) : IsLinearMap ℝ (giveRow i) := by
  constructor <;> intro x y <;> funext s j k <;> vring

def patch (b : Spin) : WOp := fixMat duet duet (part b)
def axis (i : Fin 3) : WOp := fixMat duet duet (rotAxis i)
def grab (i : Fin 3) := fixMat duet solo (takeRow i)
def put (i : Fin 3) := fixMat solo duet (giveRow i)

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_patch (b) :
    Enacts duet duet (fun x p => part b (x p)) (patch b) :=
  en_fix _ _ (lin_part b)

@[scoped charge_rule]
lemma en_axis (i) :
    Enacts duet duet (fun x p => rotAxis i (x p)) (axis i) :=
  en_fix _ _ (lin_rotAxis i)

@[scoped charge_rule]
lemma en_grab (i) :
    Enacts duet solo (fun x p => takeRow i (x p)) (grab i) :=
  en_fix _ _ (lin_takeRow i)

@[scoped charge_rule]
lemma en_put (i) :
    Enacts solo duet (fun x p => giveRow i (x p)) (put i) :=
  en_fix _ _ (lin_giveRow i)

lemma patch_dag (b) : (patch b)† = patch b := by
  refine dag_of (en_patch b) (en_patch b) fun x y p => ?_
  rw [dot_duet, dot_duet]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases b <;> vring

lemma axis_dag (i) : (axis i)† = -axis i := by
  refine dag_of (en_axis i) (en_axis i).neg fun x y p => ?_
  rw [dot_duet, dot_duet]
  refine Finset.sum_congr rfl fun s _ => ?_
  fin_cases i <;> vring

lemma grab_dag (i) : (grab i)† = put i := by
  refine dag_of (en_grab i) (en_put i) fun x y p => ?_
  rw [dot_solo, dot_duet]
  refine Finset.sum_congr rfl fun s _ => ?_
  fin_cases i <;> vring

lemma patch_sum : patch ball + patch axial + patch stf = 1 := by
  physical
  intro f _ _
  funext p s i j
  vring

lemma patch_square : patch stf ⊚ patch stf = patch stf := by
  physical
  intro f _ _
  funext p s
  vring

end

lemma duet_apply (x) (i) : duet x i = x i.1 i.2.1 i.2.2 := rfl

lemma duet_vector (j) (s k l) :
    vector duet j s k l = if (s, k, l) = j then 1 else 0 := by
  change duet (vector duet j) (s, k, l) = _
  rw [vector_eq, LinearEquiv.apply_symm_apply, Pi.single_apply]

lemma axis_mat (i) : matrix duet duet (rotAxis i) = waveCross i := by
  apply Matrix.ext
  rintro ⟨s, k, l⟩ ⟨t, m, n⟩
  rw [matrix_apply, duet_apply]
  simp only [rotAxis, skew3_eq, sum3_eq, duet_vector, waveCross, of_apply]
  rw [Finset.sum_eq_single m, Finset.sum_eq_single n]
  · by_cases h : s = t <;> simp [h, apply_ite Complex.ofReal]
  · intro j _ hj; simp [hj]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-! ### Differential operators -/

def twist (v : Jet Duo) : Duo :=
  sum3 fun i => rotAxis i (v.2 i.succ - rotAxis i v.1)

def compress (v : Jet Duo) : Short :=
  sum3 fun i => takeRow i (v.2 i.succ)

def stretch (v : Jet Short) : Duo :=
  -sum3 fun i => giveRow i (v.2 i.succ)

def lap [Period] : WOp :=
  -∑ i : Fin 3, frameOp i.succ ⊚ frameOp i.succ

def twisting [Period] : WOp :=
  ∑ i : Fin 3, axis i ⊚ (frameOp i.succ - axis i)

def compressor [Period] : COp WaveIx ShortIx :=
  ∑ i : Fin 3, grab i ⊚ frameOp i.succ

def disk [Period] : WOp :=
  lap + (2 : ℝ) • twisting - (3 : ℝ) • 1 - (1 / 4 : ℝ) • (twisting ⊚ twisting)

lemma lin_twist : IsLinearMap ℝ twist := by
  constructor
  · intro a b
    unfold twist
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, (lin_rotAxis _).map_add,
      add_sub_add_comm, sum3]
    abel
  · intro a b
    unfold twist
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, (lin_rotAxis _).map_smul,
      ← smul_sub, sum3, smul_add]

lemma lin_compress : IsLinearMap ℝ compress := by
  constructor
  · intro a b
    unfold compress
    simp only [Prod.snd_add, Pi.add_apply, (lin_takeRow _).map_add, sum3]
    abel
  · intro a b
    unfold compress
    simp only [Prod.smul_snd, Pi.smul_apply, (lin_takeRow _).map_smul, sum3, smul_add]

section
variable [Period]

lemma en_triple {E F I J : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [Fintype I]
    {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
    {L : Fin 3 → (ESU → E) → ESU → F} {A : Fin 3 → COp I J}
    (h : ∀ i, Enacts d e (L i) (A i)) :
    Enacts d e (fun x p => sum3 (fun i => L i x p)) (∑ i, A i) := by
  rw [← sum3_eq]
  exact ((h 0).add (h 1)).add (h 2)

variable [BaseAPI]

@[scoped charge_rule]
lemma en_lap :
    Enacts duet duet (fun x p => -sum3 (fun i => second x p i.succ i.succ)) lap :=
  (en_triple (fun i => (en_frame duet i.succ).comp (en_frame duet i.succ))).neg

@[scoped charge_rule]
lemma en_twisting :
    Enacts duet duet (fun x p => twist (jet x p)) twisting :=
  en_triple (fun i => (en_axis i).comp ((en_frame duet i.succ).sub (en_axis i)))

@[scoped charge_rule]
lemma en_compressor :
    Enacts duet solo (fun x p => compress (jet x p)) compressor :=
  en_triple (fun i => (en_grab i).comp (en_frame duet i.succ))

@[scoped charge_rule]
lemma en_stretch :
    Enacts solo duet (fun x p => stretch (jet x p)) compressor† := by
  have e : compressor† = -∑ i : Fin 3, put i ⊚ frameOp i.succ := by
    rw [compressor, MatOp.dag_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have q : frameOp i.succ ⊚ put i = put i ⊚ frameOp i.succ :=
      frameOp_mmul _ _ fun _ _ _ _ => rfl
    rw [MatOp.dag_mul, dag_frameOp, grab_dag]
    matcalc [q]
  rw [e]
  exact (en_triple (fun i => (en_put i).comp (en_frame solo i.succ))).neg

@[scoped charge_rule]
lemma rigid_disk : Rigid disk := by unfold disk; charge

end

lemma finite_disk (v : Jet Duo) (t : Fin 4 → Fin 4 → Duo) :
    part stf
      (-sum3 (fun i => t i.succ i.succ) + (2 : ℝ) • twist v - (3 : ℝ) • v.1 -
        (1 / 4 : ℝ) • twist (onJet twist (correct v t))) =
    (3 / 2 : ℝ) • stretch (onJet compress (correct v t)) := by
  funext s
  vring

lemma disk_id [Period] [BaseAPI] :
    patch stf ⊚ disk = (3 / 2 : ℝ) • (compressor† ⊚ compressor) := by
  rw [disk]
  physical
  intro f _ hf
  funext p
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
  rw [jet_post lin_twist (smooth_jet hf), jet_post lin_compress (smooth_jet hf),
    jet_correct hf]
  exact finite_disk _ _

/-! ### A sum of squares -/

def chip := ∑ i, -(axis i ⊚ axis i)

def checkAxis [Period] (a : ℝ) (i : Fin 3) : WOp :=
  frameOp i.succ + a • axis i

def checkEnergy [Period] (a : ℝ) :=
  ∑ i, (checkAxis a i)† ⊚ checkAxis a i

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_chip :
    Enacts duet duet (fun x p => sum3 (fun i => -rotAxis i (rotAxis i (x p)))) chip :=
  en_triple (fun i => ((en_axis i).comp (en_axis i)).neg)

lemma patch_chip (b) : patch b ⊚ chip = sqm b • patch b := by
  physical
  intro f _ _
  funext p s
  cases b <;> vring

@[scoped charge_rule]
lemma rigid_checkAxis (a i) : Rigid (checkAxis a i) := by unfold checkAxis; charge

lemma check_eq (a) :
    checkEnergy a = lap - (2 * a) • twisting + (a ^ 2 + 2 * a) • chip := by
  rw [lap, twisting, chip, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q : frameOp i.succ ⊚ axis i = axis i ⊚ frameOp i.succ :=
    frameOp_mmul _ _ fun _ _ _ _ => rfl
  have d : (frameOp i.succ : WOp)† = -frameOp i.succ := dag_frameOp i.succ
  rw [checkAxis]
  matcalc [d, axis_dag i, q]

@[scoped charge_rule]
lemma rigid_energy (a) : Rigid (checkEnergy a) := by rw [check_eq]; charge

lemma check_patch (a b) :
    checkEnergy a ⊚ patch b = patch b ⊚ checkEnergy a := by
  rw [checkEnergy, MatOp.sum_mul, MatOp.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : checkAxis a i ⊚ patch b = patch b ⊚ checkAxis a i := by
    have q : frameOp i.succ ⊚ patch b = patch b ⊚ frameOp i.succ :=
      frameOp_mmul _ _ fun _ _ _ _ => rfl
    have t : axis i ⊚ patch b = patch b ⊚ axis i := by
      physical
      intro f _ _
      funext p s
      cases b <;> fin_cases i <;> vring
    rw [checkAxis]
    matcalc [q, t]
  have d : (checkAxis a i)† ⊚ patch b = patch b ⊚ (checkAxis a i)† := by
    simpa only [MatOp.dag_mul, patch_dag] using congrArg MatOp.dag e.symm
  matrigid [e, d]

end

lemma strict {I : Type} [Period] {x : CField I}
    (h : SwiftC x) (hne : x ≠ 0) : 0 < (pair x x).re := by
  rw [h.fits_one.pair_self, Complex.ofReal_re]
  have hp : 0 < wnorm 1 x :=
    lt_of_not_ge fun q => hne (h.fits_one.ball_iff.mpr q).eq_zero
  exact sq_pos_of_pos hp

lemma check_exclude [Period] [BaseAPI] {P : WOp} (h : Rigid P)
    {a u v : ℝ} {b : Spin} (hu : lap ⊚ P = u • P) (hv : twisting ⊚ P = v • P)
    (hneg : u - 2 * a * v + (a ^ 2 + 2 * a) * sqm b < 0) :
    patch b ⊚ P = 0 := by
  let c := u - 2 * a * v + (a ^ 2 + 2 * a) * sqm b
  refine ext_swiftC fun x hx => ?_
  rw [MatOp.zero_ap]
  let y := (patch b ⊚ P) x
  change y = 0
  have hy : SwiftC y := by unfold y; charge [hx, h]
  have he : checkEnergy a y = c • y := by
    unfold y c
    matrigid [check_patch a b, check_eq a, patch_chip b, hu, hv] using [hx, h]
  by_contra hne
  have : 0 ≤ (pair y (checkEnergy a y)).re := by
    rw [checkEnergy, MatOp.sum_ap, pair_sum_right, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have t := (rigid_checkAxis a i).ap hy
    rw [show pair y _ = pair (checkAxis a i y) (checkAxis a i y) from ?_,
      t.fits_one.pair_self, Complex.ofReal_re]
    · exact sq_nonneg _
    matrigid using [hy]
  have eq : (pair y (checkEnergy a y)).re = c * (pair y y).re := by rw [he]; matcalc
  exact (not_lt_of_ge (this.trans_eq eq)) (mul_neg_of_neg_of_pos hneg (strict hy hne))

end

/-!
## The spectral side
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

/-! ### Joint-block arithmetic -/

open LiftPole.Spin

@[ext] structure Sector where
  s : Sense
  l : ℤ
  m : ℕ
  k : ℕ
  ok : degreeOK m k
deriving DecidableEq

namespace Sector

variable (b : Sector)

def proj := cjointProj b.s b.l b.m b.k

abbrev gap := b.m + 4 = b.k ∨ b.k + 4 = b.m

def n := waveFreq b.m b.k
def hand : ℝ := if b.m + 4 = b.k then 1 else -1
def signum := b.s.val
def freq : ℝ := b.signum * b.n

def shell : ℝ := ((b.m : ℝ) + 1) ^ 2 - 1
def curl : ℝ := (((b.k : ℝ) + 1) ^ 2 - ((b.m : ℝ) + 1) ^ 2) / 8
def excess := b.shell - 3 + 4 * b.curl - b.curl ^ 2

lemma sign_sq : b.signum ^ 2 = 1 := by
  rw [signum, ← sq_abs, Sense.abs_val, one_pow]

lemma hand_sq : b.hand ^ 2 = 1 := by unfold hand; split <;> norm_num

lemma freq_sq : b.freq ^ 2 = (b.n : ℝ) ^ 2 := by rw [freq, mul_pow, sign_sq, one_mul]

lemma freq_ne : b.freq ≠ 0 := by
  rw [← sq_pos_iff, freq_sq]
  exact sq_pos_of_pos (waveFreq_pos _ _)

lemma n_doubled : 2 * b.n = b.m + b.k + 2 := (degreeOK_waveFreq b.ok).1

lemma excess_factor :
    b.excess = (4 + b.k - b.m : ℝ) * (4 + b.m - b.k : ℝ) *
      (b.m + b.k - 2 : ℝ) * (b.m + b.k + 6 : ℝ) / 64 := by
  unfold excess shell curl
  vring

lemma excess_zero : b.excess = 0 ↔ b.gap ∨ b.m + b.k = 2 := by
  rw [excess_factor, div_eq_zero_iff]
  simp only [mul_eq_zero, sub_eq_zero]
  norm_cast
  rw [or_false, or_false, gap, add_comm 4, add_comm 4, or_comm (a := _ = b.m)]

lemma n_big (h : b.gap) : 3 ≤ (b.n : ℝ) := by
  norm_cast
  have := b.n_doubled
  unfold gap at h
  omega

lemma curl_gap (h : b.gap) : b.curl = b.hand * b.n := by
  have hn : 2 * (b.n : ℝ) = (b.m + b.k + 2 : ℝ) := by exact_mod_cast b.n_doubled
  unfold curl hand
  rcases h with h | h
  · rw [ite_eq_left h]
    rw [← h] at hn ⊢
    push_cast at hn ⊢
    linear_combination -hn / 2
  · rw [ite_eq_right (by omega)]
    rw [← h] at hn ⊢
    push_cast at hn ⊢
    linear_combination hn / 2

lemma curl_big (h : b.gap) : 1 < b.curl ^ 2 := by
  rw [curl_gap _ h, mul_pow, hand_sq, one_mul]
  exact one_lt_pow₀ (lt_of_lt_of_le (by norm_num) (b.n_big h)) (by decide)

lemma low_neg (h : b.m + b.k = 2) :
    b.shell + 4 * b.curl - 6 < 0 := by
  unfold shell curl
  have hm : b.m ≤ 2 := by omega
  have hk : b.k = 2 - b.m := by omega
  rw [hk]
  interval_cases b.m <;> norm_num

end Sector

/-! ### Calculus of sector multipliers -/

@[scoped charge_key 1]
def Weighting (A : WOp) (f : Sector → ℝ) : Prop :=
  ∃ F, A = cjoint F ∧ ∀ b : Sector, F b.s b.l b.m b.k = f b

namespace Weighting

variable {A B : WOp} {f g : Sector → ℝ}

lemma congr (a : Weighting A f) (h : ∀ b, f b = g b) :
    Weighting A g :=
  (funext h) ▸ a

variable [JointAPI]

lemma zero : Weighting 0 (fun _ => 0) :=
  ⟨_, cjoint_zero.symm, fun _ => Complex.ofReal_zero.symm⟩

lemma one : Weighting 1 (fun _ => 1) :=
  ⟨_, cjoint_one.symm, fun _ => Complex.ofReal_one.symm⟩

lemma add (a : Weighting A f) (c : Weighting B g) :
    Weighting (A + B) (fun b => f b + g b) := by
  obtain ⟨_, rfl, ha⟩ := a
  obtain ⟨_, rfl, hc⟩ := c
  exact ⟨_, cjoint_add _ _, fun b => by rw [ha, hc, Complex.ofReal_add]⟩

lemma sub (a : Weighting A f) (c : Weighting B g) :
    Weighting (A - B) (fun b => f b - g b) := by
  obtain ⟨_, rfl, ha⟩ := a
  obtain ⟨_, rfl, hc⟩ := c
  exact ⟨_, cjoint_sub _ _, fun b => by rw [ha, hc, Complex.ofReal_sub]⟩

lemma mul (a : Weighting A f) (c : Weighting B g) :
    Weighting (A ⊚ B) (fun b => f b * g b) := by
  obtain ⟨_, rfl, ha⟩ := a
  obtain ⟨_, rfl, hc⟩ := c
  exact ⟨_, cjoint_mul _ _, fun b => by rw [ha, hc, Complex.ofReal_mul]⟩

lemma smul (a : Weighting A f) (x : ℝ) :
    Weighting (x • A) (fun b => x * f b) := by
  obtain ⟨_, rfl, ha⟩ := a
  rw [← Complex.coe_smul]
  exact ⟨_, cjoint_smul _ _, fun b => by rw [ha, Complex.ofReal_mul]⟩

lemma neg (a : Weighting A f) :
    Weighting (-A) (fun b => -f b) := by
  rw [← zero_sub]
  exact (zero.sub a).congr fun _ => zero_sub _

lemma eq (a : Weighting A f) (c : Weighting B g) (h : ∀ b, f b = g b) : A = B := by
  obtain ⟨_, rfl, ha⟩ := a
  obtain ⟨_, rfl, hc⟩ := c
  refine cjoint_congr fun s l m k ok => ?_
  let b : Sector := ⟨s, l, m, k, ok⟩
  exact (ha b).trans ((congrArg Complex.ofReal (h b)).trans (hc b).symm)

lemma comm (a : Weighting A f) (c : Weighting B g) : A ⊚ B = B ⊚ A :=
  (a.mul c).eq (c.mul a) fun _ => mul_comm _ _

lemma dag (a : Weighting A f) : A† = A := by
  obtain ⟨F, rfl, ha⟩ := a
  rw [dag_cjoint]
  refine cjoint_congr fun s l m k ok => ?_
  let b : Sector := ⟨s, l, m, k, ok⟩
  have h : F s l m k = f b := ha b
  rw [h, Complex.conj_ofReal]

lemma rigid_one [Period] (a : Weighting A f) (h : ∀ b, |f b| ≤ 1) : Rigid A := by
  obtain ⟨F, rfl, ha⟩ := a
  refine .of_maps_zero fun t => (mbd_cjoint_full ?_ t).maps
  intro s l m k ok
  let b : Sector := ⟨s, l, m, k, ok⟩
  have e : F s l m k = f b := ha b
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact h b

end Weighting

attribute [scoped charge_rule] Weighting.zero Weighting.one Weighting.add Weighting.sub
  Weighting.neg Weighting.mul Weighting.smul

@[scoped charge_rule]
lemma weight_proj (b : Sector) :
    Weighting b.proj (fun b' => if b' = b then 1 else 0) := by
  refine ⟨_, rfl, fun b' => ?_⟩
  simp only [Prod.mk.injEq, Sector.ext_iff]
  split <;> simp

@[scoped charge_rule]
lemma weight_TT : Weighting projectTT (fun b => if b.gap then 1 else 0) := by
  refine ⟨_, projectTT_eq, fun b => ?_⟩
  unfold Sector.gap
  split <;> rename_i h <;> simp [h]

section
variable [JointAPI]

@[scoped charge_rule]
lemma rigid_proj [Period] (b : Sector) : Rigid b.proj :=
  (weight_proj b).rigid_one fun _ => by split <;> simp

@[scoped charge_rule]
lemma rigid_TT [Period] : Rigid projectTT :=
  weight_TT.rigid_one fun _ => by split <;> simp

lemma Weighting.right {A f} (a : Weighting A f) (b : Sector) :
    A ⊚ b.proj = f b • b.proj := by
  refine (a.mul (weight_proj b)).eq ((weight_proj b).smul _) fun b' => ?_
  split
  · subst b'; rfl
  · rw [mul_zero, mul_zero]

lemma Weighting.left {A f} (a : Weighting A f) (b : Sector) :
    b.proj ⊚ A = f b • b.proj :=
  ((weight_proj b).comm a).trans (a.right b)

lemma proj_dag (b : Sector) : b.proj† = b.proj := (weight_proj b).dag

lemma proj_square (b : Sector) : b.proj ⊚ b.proj = b.proj := by
  rw [(weight_proj b).right, ite_eq_left rfl, one_smul]

lemma vector_test {x y : Wave} (h : ∀ b : Sector, b.proj x = b.proj y) : x = y :=
  cjointProj_ext fun s l m k ok => h ⟨s, l, m, k, ok⟩

lemma left_test {I} {A B : COp I WaveIx} (h : ∀ b : Sector, b.proj ⊚ A = b.proj ⊚ B) :
    A = B := by
  refine MatOp.ext_col fun i => vector_test fun b => ?_
  rw [← MatOp.mul_col, ← MatOp.mul_col, h]

lemma right_test {I} {A B : COp WaveIx I} (h : ∀ b : Sector, A ⊚ b.proj = B ⊚ b.proj) :
    A = B := by
  have d : A† = B† := by
    refine left_test fun b => ?_
    simpa only [MatOp.dag_mul, proj_dag] using congrArg MatOp.dag (h b)
  rw [← MatOp.dag_dag A, d, MatOp.dag_dag]

variable [Period]

omit [JointAPI] in
@[scoped charge_rule]
lemma weight_twisting [CasimirAPI] :
    Weighting twisting (fun b => 2 * b.curl) := by
  refine ⟨fun _ _ m k => (((k : ℂ) + 1) ^ 2 - ((m : ℂ) + 1) ^ 2) / 4, ?_, ?_⟩
  · unfold twisting axis fixMat
    simp only [axis_mat]
    exact cjoint_casimir.symm
  · intro b
    unfold Sector.curl
    push_cast
    ring

@[scoped charge_rule]
lemma weight_lap [BaseAPI] : Weighting lap Sector.shell := by
  refine ⟨fun _ _ m _ => ((m : ℂ) + 1) ^ 2 - 1, ?_, fun b => ?_⟩
  · have e : lap =
        MatOp.weight (full 2) + frameOp 0 ⊚ frameOp 0 - (1 : WOp) := by
      rw [← frameOp_lap, Fin.sum_univ_succ, lap]
      abel
    rw [e, frameOp_zero, MatOp.diag_mul_diag, MatOp.weight_eq, ← MatOp.diag_one,
      ← map_add, ← map_sub,
      cjoint_right (fun _ _ m => ((m : ℂ) + 1) ^ 2 - 1)]
    refine congrArg MatOp.diag (funext fun p => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply, full_apply,
      Real.rpow_two, lam_sq, slam]
    push_cast
    matcalc
  · unfold Sector.shell
    push_cast
    rfl

variable [BaseAPI] [CasimirAPI]

@[scoped charge_rule]
lemma weight_disk : Weighting disk Sector.excess := by
  unfold disk
  apply Weighting.congr
  · charge
  · intro b
    unfold Sector.excess
    vring

scoped macro "weights" : tactic => `(tactic|
  (apply Weighting.eq
   · charge
   · charge))

/-! ### The TT criterion -/

lemma gap_spin (b : Sector) (h : b.gap) : patch stf ⊚ b.proj = b.proj := by
  have q (d : Spin)
      (hneg : b.shell - 2 * (b.curl - 1) * (2 * b.curl) +
        ((b.curl - 1) ^ 2 + 2 * (b.curl - 1)) * sqm d < 0) :
      patch d ⊚ b.proj = 0 :=
    check_exclude (rigid_proj b) (weight_lap.right b) (weight_twisting.right b) hneg
  have hc := b.curl_big h
  have he := b.excess_zero.mpr (.inl h)
  unfold Sector.excess at he
  have hs := q ball (by rw [sqm]; linarith only [hc, he])
  have ha := q axial (by rw [sqm]; linarith only [hc, he])
  matcalc [hs, ha] subtracting [congrArg (· ⊚ b.proj) patch_sum]

lemma low_spin (b : Sector) (h : b.m + b.k = 2) : b.proj ⊚ patch stf = 0 := by
  have e : patch stf ⊚ b.proj = 0 := by
    refine check_exclude (a := -1) (rigid_proj b)
      (weight_lap.right b) (weight_twisting.right b) ?_
    rw [sqm]
    linear_combination b.low_neg h
  matcalc [patch_dag stf, proj_dag b] subtracting [congrArg MatOp.dag e]

lemma stf_TT : patch stf ⊚ projectTT = projectTT := by
  apply right_test
  intro b
  by_cases h : b.gap
  · have ht := weight_TT.right b; rw [ite_eq_left h, one_smul] at ht
    matrigid [ht, gap_spin b h]
  · have ht := weight_TT.right b; rw [ite_eq_right h, zero_smul] at ht
    matrigid [ht]

lemma compress_TT : compressor ⊚ projectTT = 0 := by
  have hz : disk ⊚ projectTT = 0 := by
    weights
    intro b
    split
    · rename_i hb
      rw [b.excess_zero.mpr (.inl hb), zero_mul]
    · rw [mul_zero]
  refine ext_swiftC fun x hx => ?_
  rw [MatOp.zero_ap]
  by_contra hne
  have h := strict (by charge [hx]) hne
  have h0 : pair ((compressor ⊚ projectTT) x) ((compressor ⊚ projectTT) x) = 0 := by
    matrigid [disk_id.symm, hz] using [hx]
  rw [h0] at h
  exact (lt_irrefl _ h)

lemma tt_of_compress {x : Wave} (hx : SwiftC x)
    (hb : patch stf x = x) (hc : compressor x = 0) : projectTT x = x := by
  have e : disk x = 0 := by
    have da : disk ⊚ patch stf = (3 / 2 : ℝ) • (compressor† ⊚ compressor) := by
      matcalc [patch_dag stf, weight_disk.dag] subtracting [congrArg MatOp.dag disk_id]
    rw [← hb]
    matrigid [da, hc] using [hx]
  refine vector_test fun b => ?_
  have t := weight_TT.left b
  by_cases h : b.gap
  · rw [ite_eq_left h, one_smul] at t
    matrigid [t] using [hx]
  rw [ite_eq_right h, zero_smul] at t
  have z : b.proj x = 0 := by
    by_cases hl : b.m + b.k = 2
    · rw [← hb]
      matrigid [low_spin b hl] using [hx]
    have ne : b.excess ≠ 0 := mt b.excess_zero.mp (not_or.mpr ⟨h, hl⟩)
    have ez : b.excess • b.proj x = 0 := by
      matrigid [e] subtracting [congrArg (fun T : WOp => T x)
        (weight_disk.left b).symm] using [hx]
    exact (smul_eq_zero.mp ez).resolve_left ne
  matrigid [t, z] using [hx]

end

end

/-!
## Maxwell-Weyl and polarization
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open LiftPole.Spin Pencil RM.Icon

/-! ### Two polarizations -/

def exchangeMatrix : Matrix WaveIx WaveIx ℂ :=
  .of fun i j => if j = Swap.rev i then 1 else 0

def signMatrix : Matrix WaveIx WaveIx ℂ :=
  .diagonal fun i => i.1.val

def swapSlots (x : Duo) : Duo := fun s => x (-s)
def signSlots (x : Duo) : Duo := fun s => s.val • x s
def starSlots (x : Duo) : Duo := swapSlots (signSlots x)

def exchange : WOp := MatOp.mmul fun _ => exchangeMatrix
def starPair : WOp := exchange ⊚ senseOp

lemma exchange_left {I} (T : COp I WaveIx) (q p) :
    (exchange ⊚ T).get q p = T.get (q.1, Swap.rev q.2) p := by
  obtain ⟨q, i⟩ := q
  simp [exchange, MatOp.mmul_mul_get, exchangeMatrix]

lemma exchange_right {I} (T : COp WaveIx I) (q p) :
    (T ⊚ exchange).get q p = T.get q (p.1, Swap.rev p.2) := by
  obtain ⟨p, i⟩ := p
  simp only [exchange, MatOp.mul_mmul_get, exchangeMatrix, of_apply]
  rw [Finset.sum_eq_single (Swap.rev i)]
  · rw [Swap.involutive, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [ite_eq_right (show i ≠ Swap.rev j from fun e => hj (by rw [e, Swap.involutive])), mul_zero]
  · simp

lemma exchange_dag : exchange† = exchange := by
  have e : exchangeMatrixᴴ = exchangeMatrix := by
    apply Matrix.ext
    intro i j
    have : (i = Swap.rev j) = (j = Swap.rev i) := by
      apply propext
      constructor <;> rintro rfl <;> rw [Swap.involutive]
    simp [exchangeMatrix, this]
  rw [exchange, MatOp.dag_mmul, e]

lemma exchange_bar (T : WOp) :
    exchange ⊚ barMat T = cbarMat T ⊚ exchange := by
  refine MatOp.ext fun q p => ?_
  rw [exchange_left, exchange_right, cbarMat_get]
  simp only [Swap.involutive, Prod.mk.eta]

lemma cbar_phase (T : COp WaveIx Ix.Phase) :
    cbarMat T = barMat T ⊚ exchange := by
  refine MatOp.ext fun q p => ?_
  rw [exchange_right, cbarMat_get]
  rfl

@[scoped charge_rule]
lemma weight_sign :
    Weighting senseOp Sector.signum :=
  ⟨_, csp_eq _, fun _ => rfl⟩

lemma sign_mat [Period] [JointAPI] :
    senseOp = MatOp.mmul fun _ => signMatrix := by
  rw [senseOp, csp_eq, cjoint_right (fun s _ _ => (s.val : ℂ))]
  refine ext_swiftC fun x _ => ?_
  funext ⟨k, i⟩
  rw [MatOp.diag_ap, MatOp.mmul_ap]
  simp [signMatrix, Matrix.diagonal_apply]

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_exchange :
    Enacts duet duet (fun x p => swapSlots (x p)) exchange := by
  refine en_matrix _ _ (L := swapSlots) (by constructor <;> intros <;> rfl) fun x => ?_
  funext i
  rw [mulVec, dotProduct, Finset.sum_eq_single (Swap.rev i)]
  · simp only [exchangeMatrix, of_apply, ite_eq_left, one_mul, enc_apply]
    rfl
  · intro j _ hj; simp [exchangeMatrix, hj]
  · simp

lemma exchange_sq : exchange ⊚ exchange = 1 := by
  physical
  intro x _ _
  funext p s
  cases s <;> rfl

variable [JointAPI]

@[scoped charge_rule]
lemma en_sign :
    Enacts duet duet (fun x p => signSlots (x p)) senseOp := by
  rw [sign_mat]
  refine en_matrix _ _ (L := signSlots)
    (by constructor <;> intro x y <;> funext s i j <;> vring) fun x => ?_
  funext i
  rw [signMatrix, mulVec_diagonal, enc_apply, enc_apply, duet_apply, duet_apply]
  exact (Complex.ofReal_mul _ _).symm

@[scoped charge_rule]
lemma en_star :
    Enacts duet duet (fun x p => starSlots (x p)) starPair :=
  en_exchange.comp en_sign

lemma sign_exchange : senseOp ⊚ exchange = -starPair := by
  physical
  intro x _ _
  funext p s i j
  cases s <;> vring

lemma star_dag : starPair† = -starPair := by
  rw [starPair, MatOp.dag_mul, exchange_dag, weight_sign.dag]
  exact sign_exchange

lemma star_sq : starPair ⊚ starPair = -1 := by
  physical
  intro x _ _
  funext p s i j
  cases s <;> vring

end

/-! ### Maxwell algebra -/

def lorShort (x : Short) : LorAlg := (x .pos, x .neg)

def beams (x : Duo) (i : Fin 3) : LorAlg := (x .pos i, x .neg i)

def unpairLor (x : LorAlg) : Short
  | .pos => x.1
  | .neg => x.2

def injectDuo (x : Duo) : Two LorAlg :=
  (beams x, fun i => -(beams x i).dual)

def viewDuo (x : Two LorAlg) : Duo := fun s i => unpairLor (x.1 i) s

/-- Leakage from divergence onto the time leg and antisymmetric curls. -/
def ripple (x : Short) : Tri LorAlg :=
  Fin.cases (-(lorShort x).dual)
    (fun i => lorShort (fun s => (-1 / 2 : ℝ) • skew3 i (x s)))

lemma lin_inject : IsLinearMap ℝ injectDuo := by
  constructor <;> intro x y <;> vring

lemma lin_view : IsLinearMap ℝ viewDuo := by
  constructor <;> intro x y <;> funext s <;> cases s <;> rfl

lemma lin_ripple : IsLinearMap ℝ ripple := by
  constructor <;> intro x y <;> vring

lemma constraint_inject (x) : constraint (injectDuo (part stf x)) = 0 := by vring

lemma of_constraint {y} (h : constraint y = 0) :
    injectDuo (part stf (viewDuo y)) = y := by vring_mod [h]

lemma dt_inj {x y}
    (h : w₂ (ESU.leg 0) (injectDuo x) + ripple y = 0) : x = 0 ∧ y = 0 := by
  constructor <;> funext s <;> cases s <;> vring_mod [h]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ej₁ (v : Jet (Frm E)) :=
  d₁ (fun i j => v.2 i j - sum4 fun k => ESU.gamma i j k • v.1 k)

def ej₂ (v : Jet (Two E)) :=
  d₂ (fun i => v.2 i - CEFE.two fun j k => sum4 fun l =>
    ESU.gamma i j l • v.1.get l k + ESU.gamma i k l • v.1.get j l)

lemma ej₁_eq (x : ESU → Frm E) (p) : Ed₁ x p = ej₁ (jet x p) := by
  unfold Ed₁ ej₁
  rfl

lemma ej₂_eq (x : ESU → Two E) (p) : Ed₂ x p = ej₂ (jet x p) := by
  unfold Ed₂ ej₂
  rfl

end

def high₂ (v : Jet (Two LorAlg)) :=
  ej₂ v + w12 TAlg.op ESU.A₀ v.1

lemma high₂_eq (x) (p) : highDiff₂ x p = high₂ (jet x p) := by
  rw [highDiff₂, ej₂_eq, high₂]; rfl

def advect (v : Jet Duo) : Duo :=
  v.2 0 - (1 / 2 : ℝ) • starSlots (twist v)

lemma finite_evolved (v : Jet Duo) :
    high₂ (onJet injectDuo (onJet (part stf) v)) =
      w₂ (ESU.leg 0) (injectDuo (advect (onJet (part stf) v))) +
      ripple (compress (onJet (part stf) v)) := by
  vring

/-! ### Advection and the Maxwell kernel -/

def shine := fixMat duet packF injectDuo
def gaze := fixMat packF duet viewDuo
def leak := fixMat solo packC ripple
def advection [Period] : WOp :=
  frameOp 0 - (1 / 2 : ℝ) • (starPair ⊚ twisting)

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_shine : Enacts duet packF (fun x p => injectDuo (x p)) shine :=
  en_fix _ _ lin_inject

@[scoped charge_rule]
lemma en_gaze : Enacts packF duet (fun x p => viewDuo (x p)) gaze :=
  en_fix _ _ lin_view

@[scoped charge_rule]
lemma en_leak : Enacts solo packC (fun x p => ripple (x p)) leak :=
  en_fix _ _ lin_ripple

lemma shine_constraint :
    constrain ⊚ (shine ⊚ patch stf) = 0 := by
  physical_at f hp hf p
  exact constraint_inject _

lemma via_shine {x : CField Ix.F} (hx : SwiftC x) (hc : constrain x = 0) :
    shine (patch stf (gaze x)) = x := by
  apply real_ext packF (by charge [hx]) hx
  intro c
  rw [real_ap en_shine (by charge [hx]), real_ap (en_patch stf) (by charge [hx]),
    real_ap en_gaze hx]
  exact funext fun p => of_constraint (congrFun ((ap_zero_iff en_constrain hx).mp hc c) p)

lemma leakage {x : Wave} {y : CField ShortIx} (hx : SwiftC x) (hy : SwiftC y)
    (h : dtF (shine x) + leak y = 0) : x = 0 ∧ y = 0 := by
  have both (c) (p) : realAt c duet x p = 0 ∧ realAt c solo y p = 0 := by
    have e := congrArg (realAt c packC) h
    rw [real_add (by charge [hx]) (by charge [hy]), real_zero,
      real_ap en_dtF (by charge [hx]), real_ap en_shine hx, real_ap en_leak hy] at e
    exact dt_inj (congrFun e p)
  refine ⟨real_ext duet hx .zero ?_, real_ext solo hy .zero ?_⟩
  · intro c
    rw [real_zero]
    exact funext fun p => (both c p).1
  · intro c
    rw [real_zero]
    exact funext fun p => (both c p).2

variable [JointAPI]

@[scoped charge_rule]
lemma en_advection :
    Enacts duet duet (fun x p => advect (jet x p)) advection :=
  (en_frame duet 0).sub ((en_star.comp en_twisting).smul (1 / 2))

variable [StationAPI] [ExtOpAPI]

lemma evolved :
    highDiff₂Op ⊚ (shine ⊚ patch stf) =
      ((dtF ⊚ (shine ⊚ advection)) + leak ⊚ compressor) ⊚ patch stf := by
  physical_at f hp hf p
  rw [high₂_eq, jet_post lin_inject ((en_patch stf).smooth hp hf),
    jet_post (lin_part stf) hf]
  exact finite_evolved _

variable [CasimirAPI]

lemma maxwell_TT {z : CField Ix.F} (hz : SwiftC z) (hc : constrain z = 0)
    (hd : highDiff₂Op z = 0) :
    ∃ y : Wave, SwiftC y ∧ shine y = z ∧ projectTT y = y ∧ advection y = 0 := by
  let y := patch stf (gaze z)
  have hy : SwiftC y := by unfold y; charge [hz]
  have hs : shine y = z := via_shine hz hc
  have hp : patch stf y = y := by unfold y; matrigid [patch_square] using [hz]
  have e : dtF (shine (advection y)) + leak (compressor y) = 0 := by
    matrigid [hp, hs, hd] subtracting
      [congrArg (fun T : COp WaveIx Ix.c => T y) evolved.symm] using [hz, hy]
  obtain ⟨ha, hc⟩ := leakage (by charge [hy]) (by charge [hy]) e
  exact ⟨y, hy, hs, tt_of_compress hy hp hc, ha⟩

end

/-! ### Symmetries of multipliers -/

def Sector.rev (b : Sector) : Sector := { b with s := - b.s }
def Sector.back (b : Sector) : Sector := { b with l := - b.l }
def Sector.other (b : Sector) : Sector := ⟨b.s, b.l, b.k, b.m, degreeOK_symm b.ok⟩

section
variable [JointAPI] {A B : WOp} {f g : Sector → ℝ}

@[scoped charge_rule]
lemma Weighting.bar (a : Weighting A f) :
    Weighting (barMat A) (fun b => f b.back) := by
  obtain ⟨F, rfl, h⟩ := a
  exact ⟨_, barMat_cjoint _, fun b =>
    (congrArg (starRingEnd ℂ) (h b.back)).trans (Complex.conj_ofReal _)⟩

@[scoped charge_rule]
lemma Weighting.cbar (a : Weighting A f) :
    Weighting (cbarMat A) (fun b => f b.back.rev) := by
  obtain ⟨F, rfl, h⟩ := a
  exact ⟨_, cbarMat_cjoint _, fun b =>
    (congrArg (starRingEnd ℂ) (h b.back.rev)).trans (Complex.conj_ofReal _)⟩

lemma Weighting.unlike (a : Weighting A f) (c : Weighting B g)
    (h : ∀ b, f b.rev = g b) : exchange ⊚ A = B ⊚ exchange := by
  have hd := exchange_bar (barMat A)
  have rev (b : Sector) : b.back.back = b := by simp [Sector.back]
  have rev' (b : Sector) : b.back.rev.back = b.rev := by simp [Sector.rev, Sector.back]
  rwa [a.bar.bar.eq a (fun b => by rw [rev]),
    a.bar.cbar.eq c (fun b => by rw [rev', h])] at hd

lemma Weighting.mirror (a : Weighting A f) (c : Weighting B g)
    (h : ∀ b, f b.other = g b) (r) : reflectWave r ⊚ A = B ⊚ reflectWave r := by
  obtain ⟨F, rfl, hF⟩ := a
  rw [reflectWave_mul_cjoint]
  have d : Weighting (cjoint fun s l m k => F s l k m) (fun b => f b.other) :=
    ⟨_, rfl, fun b => hF b.other⟩
  rw [d.eq c h]

end

/-! ### Helicity rotation

We extend helicity off TT nonsymmetrically, so it still squares to 1.
`phaseSpin` is sign × helicity. `rotor` changes from the two signs
to electric & magnetic. It's unitary up to the norm factor √2.

Matrix algebra just uses a few Pauli generators and the feed column.
-/

def Sector.spin (b : Sector) := b.signum * b.hand

lemma Sector.spin_sq (b : Sector) : b.spin ^ 2 = 1 := by
  rw [Sector.spin, mul_pow, b.sign_sq, b.hand_sq, mul_one]

def phaseSpin : WOp :=
  senseOp ⊚ ((2 : ℝ) • helOp .pos - 1)

def feed : WOp :=
  (1 / 2 : ℝ) • ((1 + senseOp) ⊚ (1 + exchange))

def rotor : WOp :=
  feed + Complex.I • (starPair ⊚ (feed ⊚ phaseSpin))

def feedSlots (x : Duo) : Duo
  | .pos => x .pos + x .neg
  | .neg => 0

@[scoped charge_rule]
lemma weight_hel :
    Weighting (helOp .pos) (fun b => if b.m + 4 = b.k then 1 else 0) := by
  refine ⟨_, helOp_eq _, fun b => ?_⟩
  by_cases h : b.m + 4 = b.k <;> simp [h]

section
variable [JointAPI]

@[scoped charge_rule]
lemma weight_spin : Weighting phaseSpin Sector.spin := by
  unfold phaseSpin
  apply Weighting.congr
  · charge
  intro b
  unfold Sector.spin Sector.hand
  split <;> ring

lemma sense_sq : senseOp ⊚ senseOp = 1 := by
  weights
  exact fun b => by rw [← sq, b.sign_sq]

lemma spin_sq : phaseSpin ⊚ phaseSpin = 1 := by
  weights
  exact fun b => by rw [← sq, b.spin_sq]

lemma spin_flip : exchange ⊚ phaseSpin = -(phaseSpin ⊚ exchange) := by
  have e := weight_spin.unlike weight_spin.neg fun b => by
    by_cases h : b.m + 4 = b.k <;>
      simp [h, Sector.spin, Sector.signum, Sector.rev, Sector.hand, Sense.val_neg]
  matcalc [e]

variable [Period]

@[scoped charge_rule]
lemma rigid_spin : Rigid phaseSpin :=
  weight_spin.rigid_one fun b => by
    have h := b.spin_sq
    rcases sq_eq_one_iff.mp h with e | e <;> simp [e]

variable [BaseAPI]

@[scoped charge_rule]
lemma en_feed :
    Enacts duet duet (fun x p => feedSlots (x p)) feed := by
  unfold feed
  apply Enacts.congr
  · charge
  intro x _ _
  funext p s i j
  cases s <;> vring

@[scoped charge_rule]
lemma rigid_rotor : Rigid rotor := by unfold rotor; charge

lemma feed_plus : feed ⊚ exchange = feed := by
  physical
  intro x _ _
  funext p s i j
  cases s <;> vring

lemma feed_sign : senseOp ⊚ feed = feed := by
  physical
  intro x _ _
  funext p s i j
  cases s <;> vring

@[scoped charge_rule]
lemma en_feed_dag :
    Enacts duet duet (fun x p _ => x p .pos) feed† := by
  unfold feed
  rw [MatOp.dag_rsmul, MatOp.dag_mul, MatOp.dag_add, MatOp.dag_add, MatOp.dag_one,
    exchange_dag, weight_sign.dag]
  apply Enacts.congr
  · charge
  intro x _ _
  funext p s i j
  cases s <;> vring

lemma rotor_star : starPair ⊚ rotor = (-Complex.I) • (rotor ⊚ phaseSpin) := by
  rw [rotor]
  matrigid [star_sq, spin_sq]

lemma rotor_isometry : rotor† ⊚ rotor = (2 : ℝ) • 1 := by
  have ff : feed† ⊚ feed = 1 + exchange := by
    physical
    intro x _ _
    funext p s i j
    cases s <;> vring
  have fj : feed† ⊚ (starPair ⊚ feed) = 0 := by
    physical
    intro x _ _
    funext p s i j
    cases s <;> vring
  rw [rotor]
  matrigid [weight_spin.dag, star_dag, star_sq, fj, ff, spin_flip, spin_sq]

lemma rotor_onto : rotor ⊚ rotor† = (2 : ℝ) • 1 := by
  have ff : feed ⊚ feed† - starPair ⊚ (feed ⊚ (feed† ⊚ starPair)) =
      (2 : ℝ) • 1 := by
    physical
    intro x _ _
    funext p s i j
    cases s <;> vring
  have fx : exchange ⊚ feed† = feed† := by
    simpa only [MatOp.dag_mul, exchange_dag] using congrArg MatOp.dag feed_plus
  have fs : feed ⊚ (phaseSpin ⊚ feed†) = 0 := by
    matrigid [feed_plus, fx] subtracting [congrArg
      (fun T => (1 / 2 : ℝ) • (feed ⊚ (T ⊚ feed†))) spin_flip]
  rw [rotor]
  matrigid [weight_spin.dag, star_dag, spin_sq, fs] subtracting [ff]

lemma Weighting.rotates {A f} (a : Weighting A f) (ha : Rigid A)
    (h : ∀ b, f b.rev = f b) : A ⊚ rotor = rotor ⊚ A := by
  have asg := a.comm weight_sign
  have ax := (a.unlike a h).symm
  have af : A ⊚ feed = feed ⊚ A := by
    rw [feed]
    matrigid [asg, ax] using [ha]
  have aj : A ⊚ starPair = starPair ⊚ A := by
    rw [starPair]
    matrigid [asg, ax] using [ha]
  rw [rotor]
  matrigid [a.comm weight_spin, af, aj] using [ha]

lemma rotor_TT : projectTT ⊚ rotor = rotor ⊚ projectTT :=
  weight_TT.rotates rigid_TT fun _ => rfl

end

/-! ### Signed transport -/

def tempo [Period] : WOp := Complex.I • frameOp 0
def tune [Period] := (1 / 2 : ℝ) • (twisting ⊚ phaseSpin)
def detuning [Period] := tempo - tune

def Sector.pitch (b : Sector) := b.curl * b.spin

lemma Sector.pitch_gap (b : Sector) (h : b.gap) : b.pitch = b.freq := by
  rw [Sector.pitch, b.curl_gap h, Sector.spin, Sector.freq]
  linear_combination b.signum * (b.n : ℝ) * b.hand_sq

section
variable [Period] [JointAPI]

@[scoped charge_rule]
lemma weight_tempo : Weighting tempo (fun b => tau b.l) := by
  refine ⟨fun _ l _ _ => tau l, ?_, fun _ => rfl⟩
  rw [tempo, frameOp_zero, cjoint_right (fun _ l _ => tau l), ← map_smul]
  refine congrArg MatOp.diag (funext fun p => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  matcalc

variable [CasimirAPI]

@[scoped charge_rule]
lemma weight_tune : Weighting tune Sector.pitch := by
  unfold tune
  apply Weighting.congr
  · charge
  intro b
  unfold Sector.pitch
  ring

@[scoped charge_rule]
lemma weight_detuning : Weighting detuning (fun b => tau b.l - b.pitch) :=
  weight_tempo.sub weight_tune

end

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma rigid_tempo : Rigid tempo := by unfold tempo; charge

variable [JointAPI]

@[scoped charge_rule]
lemma rigid_tune : Rigid tune := by unfold tune; charge

@[scoped charge_rule]
lemma rigid_detuning : Rigid detuning := by unfold detuning; charge

variable [CasimirAPI]

lemma adv_rotor :
    advection ⊚ rotor = (-Complex.I) • (rotor ⊚ detuning) := by
  have da : (frameOp 0 : WOp) = (-Complex.I) • tempo := by rw [tempo]; matcalc
  have ct := weight_tempo.rotates rigid_tempo (fun _ => rfl)
  have cw := weight_twisting.rotates en_twisting.rigid (fun _ => rfl)
  rw [advection, da, detuning, tune]
  matrigid [ct, cw, rotor_star, weight_spin.comm weight_twisting]

def lamp := shine ⊚ (rotor ⊚ projectTT)

omit [CasimirAPI] in
@[scoped charge_rule]
lemma rigid_lamp : Rigid lamp := by unfold lamp; charge

lemma rotor_stf : patch stf ⊚ (rotor ⊚ projectTT) = rotor ⊚ projectTT := by
  matrigid [rotor_TT.symm, stf_TT]

lemma lamp_constraint : constrain ⊚ lamp = 0 := by
  rw [lamp, ← rotor_stf]
  matrigid [shine_constraint]

variable [StationAPI] [ExtOpAPI]

lemma lamp_closed :
    highDiff₂Op ⊚ lamp = (-Complex.I) • (dtF ⊚ (lamp ⊚ detuning)) := by
  unfold lamp
  nth_rw 1 [← rotor_stf]
  matrigid [evolved, rotor_stf, adv_rotor, rotor_TT.symm, compress_TT,
    weight_detuning.comm weight_TT]

lemma lamp_maxwell {z : CField Ix.F} (hz : SwiftC z) (hc : constrain z = 0)
    (hd : highDiff₂Op z = 0) :
    ∃ x : Wave, SwiftC x ∧ lamp x = z ∧ projectTT x = x ∧ detuning x = 0 := by
  obtain ⟨y, hy, hs, ht, ha⟩ := maxwell_TT hz hc hd
  let x := (1 / 2 : ℝ) • rotor† y
  have hx : SwiftC x := by unfold x; charge [hy]
  have xy : rotor x = y := by unfold x; matrigid [rotor_onto] using [hy]
  have hx' : projectTT x = x := by
    have t : projectTT ⊚ rotor† = rotor† ⊚ projectTT := by
      simpa only [MatOp.dag_mul, weight_TT.dag] using congrArg MatOp.dag rotor_TT.symm
    unfold x
    matrigid [t, ht] using [hy]
  refine ⟨x, hx, ?_, hx', ?_⟩
  · unfold lamp
    matrigid [hx', xy, hs] using [hx, hy, hz]
  · matrigid [rotor_isometry, xy, ha] subtracting [congrArg
      (fun T : WOp => (Complex.I / 2) • rotor† (T x)) adv_rotor.symm] using [hx, hy]

end

/-! ### The electric readout -/

abbrev Grid := Fin 3 × Fin 3
def grid : (Grid → ℝ) ≃ₗ[ℝ] (Grid → ℝ) := LinearEquiv.refl _ _

lemma sum_sides {E : Type} [AddCommMonoid E] (f : Sense → E) :
    ∑ s, f s = f .pos + f .neg := by
  have e : (Finset.univ : Finset Sense) = {.pos, .neg} := by
    ext i; cases i <;> simp
  rw [e]
  simp

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_electric :
    Enacts packF grid (fun x p (i : Grid) => -((x p).1 i.1).1 i.2) electricRead := by
  refine en_matrix packF grid (L := fun x (i : Grid) => -(x.1 i.1).1 i.2)
    ?_ (fun y => ?_)
  · constructor <;> intro x y <;> funext i <;> vring
  · funext i
    simp only [mulVec, dotProduct, of_apply]
    let j : Ix.F := Sum.inl (i.1, Sum.inl i.2)
    change (∑ x : Ix.F, (if x = j then -1 else 0) * enc packF y x) = _
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, neg_one_mul, enc_apply, enc_apply, ← Complex.ofReal_neg]
      rfl
    · intro j _ hj
      rw [ite_eq_right hj, zero_mul]
    · simp

@[scoped charge_rule]
lemma en_sumSigns :
    Enacts duet grid (fun x p (i : Grid) => x p .pos i.1 i.2 + x p .neg i.1 i.2)
      sumSigns := by
  refine en_matrix duet grid (L := fun x (i : Grid) => x .pos i.1 i.2 + x .neg i.1 i.2)
    ?_ (fun y => ?_)
  · constructor <;> intro x y <;> funext i <;> vring
  · funext i
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sum_sides, enc_apply, duet_apply, ← Complex.ofReal_add]
    rfl

lemma electric_lamp [JointAPI] :
    electricRead ⊚ lamp = -(sumSigns ⊚ projectTT) := by
  have f : electricRead ⊚ (shine ⊚ feed) = -sumSigns := by
    physical; intros; rfl
  have z : electricRead ⊚ (shine ⊚ (starPair ⊚ feed)) = 0 := by
    physical
    intro x _ _
    funext p i
    vring
  rw [lamp, rotor]
  matrigid [z, f]

end

/-! ### Mirror on the spatial pair -/

def rotateDuo (q : S3) (x : Duo) : Duo :=
  fun s i j => ∑ k, rot q k i * ∑ l, rot q l j * x s k l

lemma rotate_lin (q) : IsLinearMap ℝ (rotateDuo q) := by
  constructor
  · intro x y
    funext s i j
    simp [rotateDuo, mul_add, Finset.sum_add_distrib]
  · intro c x
    funext s i j
    simp [rotateDuo, mul_left_comm _ c, ← Finset.mul_sum]

lemma rotate_smooth (x) : Cm S3 ∞ (fun q => rotateDuo q x) := by
  have h (i j) : Cm S3 ∞ (fun q => rot q i j) :=
    makeReflectionAPI.rot_smooth.matrix_elem i j
  exact cm_pi.mpr fun _ => cm_pi.mpr fun _ => cm_pi.mpr fun _ =>
    Cm.sum fun _ _ => (h _ _).mul (Cm.sum fun _ _ => (h _ _).mul cm_const)

lemma rotate_mat (q) :
    viaWave q = matrix duet duet (rotateDuo q) := by
  apply Matrix.ext
  rintro ⟨s, i, j⟩ ⟨t, k, l⟩
  rw [viaWave_apply, matrix_apply, duet_apply]
  congr 1
  simp only [rotateDuo, duet_vector, Prod.mk.injEq]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · by_cases h : s = t <;> simp [h]
    · intro i _ hi; simp [hi]
    · simp
  · intro i _ hi; simp [hi]
  · simp

def emb (x : Duo) : Frm LorAlg :=
  Fin.cases 0 (beams x)

lemma emb_lin : IsLinearMap ℝ emb := by
  constructor <;> intro x y <;> vring

set_option backward.isDefEq.respectTransparency.types false in
lemma emb_turn (q x) :
    turnOne turnLor q (emb x) = emb (signSlots (rotateDuo q x)) := by
  rw [Sym.turnOne_row]
  funext i
  unfold Sym.row
  rw [Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp only [rot4, emb, ESU.spatialBlock_succ_zero, zero_smul, Finset.sum_const_zero,
      add_zero, turnLor]
    vring
  | succ i =>
    simp only [rot4, ESU.spatialBlock_zero_succ, zero_smul, zero_add,
      ESU.spatialBlock_succ_succ, turnLor, emb, beams, Fin.cases_succ]
    simp only [signSlots, ← sum3_eq]
    vring

def wire := fixMat duet packC emb

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_wire : Enacts duet packC (fun x p => emb (x p)) wire :=
  en_fix _ _ emb_lin

@[scoped charge_rule]
lemma en_reflect (r : Reflection) :
    Enacts duet duet (r.pull rotateDuo) (reflectWave r) := by
  rw [reflectWave_eq, funext rotate_mat]
  have hm := memLp_area3 (p := 2) (Pack.cm_matrix duet duet rotate_smooth).continuous
  rw [pullOp_eq (hm.integrable one_le_two)]
  exact (Enacts.stationary _ _ rotate_lin rotate_smooth).comp (Enacts.flipOp _ _)

variable [JointAPI]

lemma wire_mirror (r) :
    flipC r ⊚ wire = wire ⊚ (senseOp ⊚ reflectWave r) := by
  physical_at f hp hf p
  exact emb_turn _ _

omit [Period] [BaseAPI] in
lemma exchange_mirror (r) :
    exchange ⊚ reflectWave r = reflectWave r ⊚ exchange := by
  have h := exchange_bar (reflectWave r)
  rwa [barMat_reflectWave, cbarMat_reflectWave] at h

omit [Period] [BaseAPI] [JointAPI] in
lemma Sector.gap_other (b : Sector) : b.other.gap ↔ b.gap := or_comm

set_option backward.isDefEq.respectTransparency.types false in
lemma rotor_mirror (r) :
    senseOp ⊚ (reflectWave r ⊚ (rotor ⊚ projectTT)) =
      (rotor ⊚ projectTT) ⊚ reflectWave r := by
  have rs := weight_sign.mirror weight_sign (fun _ => rfl) r
  have rx := (exchange_mirror r).symm
  have rf : reflectWave r ⊚ feed = feed ⊚ reflectWave r := by
    unfold feed
    matrigid [rs, rx]
  have rj : reflectWave r ⊚ starPair = starPair ⊚ reflectWave r := by
    unfold starPair
    matrigid [rs, rx]
  have sj : senseOp ⊚ starPair = -(starPair ⊚ senseOp) := by
    physical
    intro x _ _
    funext p s i j
    cases s <;> vring
  have rp : reflectWave r ⊚ (phaseSpin ⊚ projectTT) =
      -(phaseSpin ⊚ projectTT) ⊚ reflectWave r := by
    apply Weighting.mirror
    · charge
    · charge
    intro b
    simp only [Sector.gap_other]
    split
    · rename_i h
      simp only [mul_one, Sector.spin, Sector.signum, Sector.hand, Sector.other]
      unfold Sector.gap at h
      split <;> split <;> first | omega | ring
    · rw [mul_zero, mul_zero, neg_zero]
  unfold rotor
  matrigid [rf, rj, sj, feed_sign, rp, reflectWave_mul_projectTT r]

scoped macro "bar_split" : tactic => `(tactic|
  simp (disch := (apply Rigid.compOK <;> charge)) only
    [map_add, map_sub, map_neg, map_smulₛₗ, Complex.conj_I, barMat_mul])

lemma rotor_bar : barMat rotor ⊚ exchange = rotor := by
  have p : barMat phaseSpin = phaseSpin :=
    weight_spin.bar.eq weight_spin fun _ => rfl
  unfold rotor
  bar_split
  rw [p, en_feed.bar, en_star.bar]
  have q : phaseSpin ⊚ exchange = -(exchange ⊚ phaseSpin) := by matcalc [spin_flip]
  matrigid [q, feed_plus]

end

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole
