module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Broadcast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovFidelity
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Meet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

/-!
# Local noise rotation for the radiation comparator

Exact jet and detector formulas after unitary rotation—the core Egorov
device. At center x pick one representative patch per echo class
(patches that could contribute near x have distinct class). At nearby y
(comparable radius), encode jets via these patches. The unitary rotation absorbs all phases,
including propagation; so calculation of local stress and equation
defects reduces to reading beam symbols at the event. This includes
a prescription for the mass part, allowing for a mass-reading error.

Then precision criteria to transfer to the actual corrected waves.

* `Airplay.playing`: wavelength jets on channels (real noise labels) by
  sending a complex array on wires (patch class × slot). Sending noise
  coefficients means: double with conjugates; change basis unitarily.
* `Reception`: exact jet formula through second order; hence
  stress and equation defect from `meter` and `glitch`.
* Filters used for slice and row estimates.
* `Tuned`: criteria on comparator to ensure a very accurate comparison
  for the correction; stress transfer by bilinear gain.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance

open Torus Beam Gauge Filter Stat Roll
open Propagator (evolve)
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr slot_nonempty finite_mat4

/-! ## Finite unitary algebra -/

section
variable {I : Type} [Fintype I]

-- Avoid Nonempty searches during simp on the abstract finite sums.

attribute [-simp] Finset.univ_eq_empty

/-- Add negative frequencies. -/
def doublet (f : I → ℂ) : I × Bool → ℂ :=
  fun k => if k.2 then conj (f k.1) else f k.1

lemma doublet_pair (f g : I → ℂ) :
    ∑ j, doublet f j * conj (doublet g j) =
      ((2 * (∑ i, f i * conj (g i)).re : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, doublet, Bool.false_eq_true, ↓reduceIte]
  rw [← map_mul, add_comm, Complex.add_conj]

/-- Stereo mixer (coefficients for sending positive frequencies). Think
i for a wire (positive-frequency input), j for a real channel (output). -/
abbrev Mixer (I : Type) := I × Bool → I → ℂ

/-- Complex unitary decoder when stereo, in `act` (row-times-matrix) convention. -/
def decoder (m : Mixer I) (j : I × Bool) := doublet (fun i => conj (m j i))

def Stereo (m : Mixer I) : Prop := Fidelity (decoder m)

/-- Output to real channels. -/
def send (m : Mixer I) : (I → ℂ) →ₗ[ℝ] (I × Bool → ℝ) where
  toFun f j := 2 * (∑ i, m j i * f i).re
  map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intros; ext
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply]
    simp [smul_eq_mul, mul_left_comm]

lemma send_spec (m : Mixer I) (f : I → ℂ) :
    (Complex.ofReal ∘ send m f) =
    act (fun k j => conj (decoder m j k)) (doublet f) := by
  funext j
  change ((2 * (∑ i, m j i * f i).re : ℝ) : ℂ) = _
  rw [act, decoder, doublet_pair]
  simp only [starRingEnd_self_apply, mul_comm]

namespace Stereo

variable {m : Mixer I} (h : Stereo m)
include h

lemma fidelity : Fidelity (decoder m) := h

lemma circular : Circular (decoder m) :=
  ⟨fun _ _ b => by cases b <;> simp [decoder, doublet], fun i j => by rw [h.fidelity]; congr⟩

lemma decode (f : I → ℂ) :
    act (decoder m) (Complex.ofReal ∘ send m f) = doublet f := by
  rw [send_spec, h.fidelity.back]

lemma pair (f g : I → ℂ) :
    ∑ j, send m f j * send m g j = ∑ i, 2 * (f i * conj (g i)).re := by
  have h₀ := h.fidelity.pair (Complex.ofReal ∘ send m f) (Complex.ofReal ∘ send m g)
  rw [h.decode, h.decode, doublet_pair] at h₀
  simpa [Finset.mul_sum] using congrArg Complex.re h₀.symm

lemma loud (f : I → ℂ) :
    rss (send m f) = Real.sqrt 2 * rss f := by
  apply (sq_eq_sq₀ (rss_nonneg _) (mul_nonneg (by positivity) (rss_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), rss_sq, rss_sq]
  simpa [Complex.mul_conj, Complex.sq_norm, Finset.mul_sum, ← sq] using h.pair f f

end Stereo

/-- Mixer from a positive-frequency unitary, with the quadrature factors
for the pairs of Gaussian channels. -/
def amplify (U : I → I → ℂ) : Mixer I :=
  fun j i => (Real.sqrt 2 / 2 : ℝ) • (turn j.2 * U j.1 i)

lemma Fidelity.stereo {U : I → I → ℂ} (h : Fidelity U) :
    Stereo (amplify U) := by
  classical
  rintro ⟨i, b⟩ ⟨j, c⟩
  let r := Real.sqrt 2 / 2
  have hr : r ^ 2 = 1/2 := by
    unfold r
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hm :
      ∑ k, conj (amplify U (i, b) k) * amplify U (j, c) k =
      ((r ^ 2 : ℝ) : ℂ) * (turn c * conj (turn b)) * ∑ k, U j k * conj (U i k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [amplify, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow, r]
    ring
  unfold decoder
  rw [doublet_pair]
  simp only [starRingEnd_self_apply]
  rw [hm, hr, h.row]
  by_cases e : j = i
  · subst j
    simp only [↓reduceIte, mul_one, Prod.mk.injEq, true_and]
    cases b <;> cases c <;> norm_num [turn]
  · simp [e, Ne.symm e]

lemma Fidelity.phase {U : I → I → ℂ} (h : Fidelity U) (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Fidelity (fun i j => U i j * z j) := by
  intro i j
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  have hu : z k * conj (z k) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  rw [map_mul, mul_mul_mul_comm, hu, mul_one]

lemma blocks {K : Type} [Fintype K] [DecidableEq K]
    (U : K → I → I → ℂ) (h : ∀ k, Fidelity (U k)) :
    Fidelity (fun (i j : K × I) => if i.1 = j.1 then U i.1 i.2 j.2 else 0) := by
  classical
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases e : k = l
  · simp [Fintype.sum_prod_type, e, (h _).row]
  · simp [Fintype.sum_prod_type, e, Ne.symm e]

open Tay (MX)
variable (m : Mixer I)

lemma send_sum {J : Type} [Fintype J] (f : J → I → ℂ) (j : I × Bool) :
    send m (fun i => ∑ k, f k i) j = ∑ k, send m (f k) j := by
  rw [← Finset.sum_apply, ← map_sum]
  simp [← Finset.sum_apply]

lemma send_mul (f : I → ℂ) (c : ℝ) (j : I × Bool) :
    send m (fun i => f i * (c : ℂ)) j = send m f j * c := by
  rw [show (fun i => f i * (c : ℂ)) = c • f from
    funext fun i => (mul_comm ..).trans (Complex.real_smul ..).symm]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Send entrywise. -/
def sendMat (a : I → MX ℂ) (j : I × Bool) : Mat 4 :=
  fun k l => send m (fun i => a i k l) j

lemma send_shift (a b : I → MX ℂ) (c : ℝ) (j : I × Bool) :
    sendMat m (fun i => a i + c • b i) j =
      sendMat m a j + c • sendMat m b j := by
  funext r s
  change send m ((fun i => a i r s) + c • fun i => b i r s) j = _
  rw [map_add, map_smul]; rfl

lemma send_sym (a : I → MX ℂ) (j : I × Bool) :
    sendMat m (Tay.sym ∘ a) j = Tay.sym (sendMat m a j) := by
  funext r s
  change send m (fun i => (a i r s + a i s r) / 2) j =
    (send m (fun i => a i r s) j + send m (fun i => a i s r) j) / 2
  rw [← Pi.add_apply, ← map_add, div_eq_mul_inv, ← send_mul]
  simp [div_eq_mul_inv]

lemma send_readout (a : I → MX ℂ) (j : I × Bool) :
    sendMat m (Tay.sym ∘ a) j =
      ∑ i, readout ((2 : ℝ) • m j i • a i) := by
  rw [send_sym, ← map_sum]
  change _ = Tay.sym (down _)
  apply congrArg Tay.sym
  funext k l
  change 2 * (∑ i, m j i * a i k l).re = ((_ : MX ℂ) k l).re
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, ← Finset.smul_sum, Complex.smul_re, smul_eq_mul]

end

/-! ## Patch representatives -/

section
variable [Trial]

open Classical in
/-- Representative for calculating at the given center. -/
def pick (x : X 4) (c : ClassId) : ℤ :=
  if h : ∃ i ∈ patches x, label i = c then h.choose else c.val

lemma pick_label {x : X 4} {i : ℤ} (hi : i ∈ patches x) : pick x (label i) = i := by
  have h : ∃ j ∈ patches x, label j = label i := ⟨i, hi, rfl⟩
  rw [pick, dite_eq_left h]
  apply patches_inj h.choose_spec.1 hi
  rw [← label_val, ← label_val i, h.choose_spec.2]

lemma label_pick (x : X 4) (c : ClassId) : label (pick x c) = c := by
  unfold pick
  split
  · rename_i h; exact h.choose_spec.2
  · apply Fin.ext
    exact_mod_cast (label_val c.val).trans (Int.emod_eq_of_lt (by omega) (by omega))

lemma sum_pick {E : Type} [AddCommMonoid E] (f : ℤ → E) (x : X 4)
    (hf : ∀ i, f i ≠ 0 → i ∈ patches x) :
    ∑ i ∈ patches x, f i = ∑ c, f (pick x c) := by
  classical
  rw [← Finset.sum_image (f := f) (g := pick x)]
  · refine Finset.sum_subset (fun i hi => ?_) (fun i _ hn => not_ne_iff.mp fun h => hn (hf i h))
    exact Finset.mem_image.mpr ⟨label i, Finset.mem_univ _, pick_label hi⟩
  · exact ((show Function.LeftInverse label (pick x) from label_pick x).injective).injOn

def spot (x y : X 4) (c : ClassId) := atPatch (pick x c) y

/-! ## Event-dependent noise rotation -/

lemma fidelity_evolve {D : Spool} (h : Continuous (drive D)) (t : ℝ) :
    Fidelity (evolve (drive D) 0 t) := by
  intro i j
  rw [Propagator.unitary h (drive_skew D)]
  congr

/-- Cylinder time on support, masked for the short flight argument:
remains slow even as an unused cylinder gets far out of range. -/
def runtime (z : X 4) := zone 2 z * z 0

def dial (D : ℤ → Spool) (x y : X 4) (p q : Wire) : ℂ :=
  if p.1 = q.1 then
    evolve (drive (D (pick x p.1))) 0 (runtime (spot x y p.1)) p.2 q.2 else 0

def carrier (x y : X 4) (p : Wire) : ℂ :=
  phase p.2 (spot x y p.1)

lemma phase_one (j : Port) (z : X 4) : ‖phase j z‖ = 1 := by
  simp [phase, wave]

lemma phase_mul_conj (j : Port) (z : X 4) :
    phase j z * conj (phase j z) = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, phase_one, one_pow, Complex.ofReal_one]

/-- Modulation at y in this patch identification: first, on each patch,
the master evolution; also the spatial phase. -/
def drum (D : ℤ → Spool) (x y : X 4) : Mixer Wire :=
  amplify (fun p q => dial D x y p q * carrier x y q)

lemma master_dial (D : ℤ → Spool) (x y : X 4) (j : Channel) (c : ClassId) (i : Port) :
    master (D (pick x c)) c j (runtime (spot x y c)) i =
    (Real.sqrt 2 * tick * dust : ℝ) • (turn j.2 * dial D x y j.1 (c, i)) := by
  rcases j with ⟨⟨c', p⟩, b⟩
  by_cases e : c' = c <;> simp [dial, master, act, onset, e, mul_assoc]

lemma drum_formula (D : ℤ → Spool) (x y : X 4) (j : Channel)
    (c : ClassId) (i : Port) :
    drum D x y j (c, i) *
      (dust • conj (phase i (spot x y c))) =
    (freq / 2) • master (D (pick x c)) c j (runtime (spot x y c)) i := by
  rw [master_dial]
  change ((Real.sqrt 2 / 2 : ℝ) • (turn j.2 *
      (dial D x y j.1 (c, i) * phase i (spot x y c)))) * _ = _
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, phase_mul_conj, mul_one,
    smul_smul, smul_smul]
  congr 1
  unfold tick
  have := zero_lt_one.trans one_lt_freq
  field_simp

/-! ## Window support -/

/-- Supported on `tsupport (zone 1)`. -/
def Framed {E : Type} [Zero E] (f : X 4 → E) : Prop :=
  ∀ ⦃z⦄, z ∉ tsupport (zone 1) → f z = 0

/-- Good support setting. -/
structure FrameOK : Prop where
  inner : ∀ z ∈ tsupport (zone 1), Large z
  outer : ∀ z ∈ tsupport (zone 2), Large z
  overlap : ∀ z ∈ tsupport (zone 1), zone 2 =ᶠ[𝓝 z] 1

lemma Large_lt {z : X 4} (hz : Large z) : ‖z‖ < Real.pi := by
  linarith [hz.norm_le, Real.pi_gt_three]

lemma Large_tile {z : X 4} (hz : Large z) : torCell z = z := by
  apply torCell_eq
  intro i
  have h := abs_lt.mp ((norm_le_pi_norm z i).trans_lt (Large_lt hz))
  exact ⟨h.1, h.2.le⟩

namespace Framed

variable {E : Type} [NormedAddCommGroup E]
variable {f : X 4 → E} (h : Framed f)
include h

lemma support : tsupport f ⊆ tsupport (zone 1) :=
  closure_minimal (fun _ hx => by by_contra hn; exact hx (h hn)) (isClosed_tsupport _)

lemma okTile (hh : FrameOK) : ∀ z ∈ tsupport f, ‖z‖ < Real.pi :=
  fun _ hz => Large_lt (hh.inner _ (h.support hz))

lemma zone_two (hh : FrameOK) : InZone 2 f :=
  fun z hf => (hh.overlap z (h.support (subset_tsupport _ hf))).self_of_nhds

end Framed

/-- Raw stamp. Generator via the linear extension in `Bill`. -/
def scan (D : Spool) (w : List (Fin 4)) : Port → RollOut :=
  stamp tick (drive D) w (row tick D.b)

lemma scan_start (D : Spool) : scan D [] = row tick D.b := by
  simp [scan, stamp]

lemma scan_next (D : Spool) (a : Fin 4) (w : List (Fin 4)) (i : Port) (z : X 4) :
    scan D (a :: w) i z = ink tick a w.length (scan D w i) z +
      (tick * dir a z 0) • ∑ j, drive D (z 0) i j • scan D w j z := by
  simp [scan, stamp]

lemma Woven.scanned {D : Spool} (h : Woven D) (w : List (Fin 4)) (i : Port) :
    Framed (scan D w i) :=
  fun _ hz => stamp_quiet (isClosed_tsupport _) (fun _ hp => (h _ hp).1) _ _ w i hz

lemma tile_scan (D : Spool) (i : Port) : tile (scan D [] i) = emitterRow D i := by
  funext z
  change scan _ _ _ (torCell z) = _
  rw [scan_start, row, show phase i (torCell z) = phase i z from (phase_cper i).2 ..]
  rfl

/-! ## Casting stamps into channel readings

`cast` starts at the empty word with the actual formula in a patch
up to unfolding the master's time (same on support). Thus it assembles
to normalized comparator. For general w it gives the stroke: local
scaled derivative in punctured coordinates. This is the reason for
the stamp recursion with generator action.

The `Pad` conditions record sufficient support/smoothness for this
calculation at any given order. -/

/-- Normalized, symmetrized local reading. -/
def cast (D : Spool) (w : List (Fin 4)) (c : ClassId) (j : Channel) (z : X 4) : Mat 4 :=
  (freq • readout) (castRow (scan D w) (master D c j) z)

lemma Woven.air {D : Spool} (h : Woven D) (w : List (Fin 4)) (c : ClassId) (j : Channel) :
    Framed (cast D w c j) := by
  intro z hz
  simp [cast, castRow_run, fun i => h.scanned w i hz]

lemma signal_cast (D : ℤ → Spool) (j : Channel) (hh : FrameOK) :
    freq • signal D j = assemble 2 (fun i => cast (D i) [] (label i) j) := by
  funext x
  change (freq • readout) (∑ i ∈ patches x,
      zone 2 (atPatch i x) • takeout D j i (atPatch i x)) = ∑ i ∈ patches x, _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  by_cases hz : zone 2 (atPatch i x) = 0
  · simp [hz]
  · have hL := hh.outer _ (subset_tsupport _ hz)
    have he (k : Port) :
        emitterRow (D i) k (atPatch i x) = scan (D i) [] k (atPatch i x) := by
      rw [← tile_scan]
      exact congrArg (scan (D i) [] k) (Large_tile hL)
    have hr := reel_eq ((norm_le_pi_norm _ 0).trans (hL.norm_le.trans (by norm_num)))
    simp only [cast, takeout, emit_apply, album, castRow_run, hr, he]

lemma stroke_clm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (w : List (Fin 4)) {f : X 4 → E}
    (hf : ContDiff ℝ w.length f) (z : X 4) :
    stroke tick w (fun y => T (f y)) z = T (stroke tick w f z) := by
  have h : CAt w.length (f ∘ back) (pun z) :=
    (hf.comp (back_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffAt
  exact (congrArg (_ • ·) (pds_clm T w h)).trans (map_smul ..).symm

structure Pad (D : Spool) (n : ℕ) : Prop where
  woven : Woven D
  gen : ContDiff ℝ n (drive D)
  start (i : Port) : ContDiff ℝ n (scan D [] i)

namespace Pad

variable {D : Spool} {n : ℕ}

lemma smooth_master (h : Pad D n) (c : ClassId) (j : Channel) :
    ContDiff ℝ n (master D c j) := by
  refine contDiff_driven (f := fun _ => 0) h.gen contDiff_const fun t => ?_
  rw [add_zero]
  exact master_deriv h.gen.continuous c j t

lemma castRow_cd (h : Pad D n) (c : ClassId) (j : Channel) :
    ContDiff ℝ n (castRow (scan D []) (master D c j)) :=
  contDiff_cast h.start (h.smooth_master c j)

lemma cast_cd (h : Pad D n) (c : ClassId) (j : Channel) :
    ContDiff ℝ n (cast D [] c j) :=
  (freq • readout).contDiff.comp (h.castRow_cd c j)

lemma stamp_eq (w : List (Fin 4)) (h : Pad D w.length)
    (c : ClassId) (j : Channel) (z : X 4) :
    stroke tick w (cast D [] c j) z = cast D w c j z := by
  unfold cast
  rw [stroke_clm _ _ (h.castRow_cd _ _)]
  rw [stroke_cast _ _ h.gen h.start (h.smooth_master c j) (master_deriv h.gen.continuous c j)]
  rw [scan_start]
  rfl

end Pad

/-! ## Decoded message -/

/-- Demodulated stamp converted to punctured-scale jets. -/
def demod (D : Spool) (w : List (Fin 4)) (i : Port) (z : X 4) : Tay.MX ℂ :=
  conj (phase i z) • u z ^ w.length • scan D w i z

lemma Woven.demodulated {D : Spool} (h : Woven D) (w : List (Fin 4)) (i : Port) :
    Framed (demod D w i) := by
  intro z hz
  simp [demod, h.scanned w i hz]

/-- Positive-frequency reading: local wavelength jet, in demodulated
coordinates (and before symmetrizing). Exact formula: `Airplay.playing`. -/
def message (D : ℤ → Spool) (w : List (Fin 4)) (x y : X 4) (i : Wire) : Tay.MX ℂ :=
  dust • demod (D (pick x i.1)) w i.2 (spot x y i.1)

def report (D : ℤ → Spool) (x : X 4) (i : Wire) : Tay.Jt ℂ :=
  fun s => message D s.1.word x x i s.2.1 s.2.2

/-- Normalized comparator wave. -/
def music (D : ℤ → Spool) (j : Channel) : Met :=
  freq • signal D j

lemma send_message {D : ℤ → Spool} (hw : ∀ i, Woven (D i)) (hs : FrameOK)
    (w : List (Fin 4)) (x y : X 4) (j : Channel) :
    sendMat (drum D x y) (Tay.sym ∘ message D w x y) j =
      ∑ c : ClassId, u (spot x y c) ^ w.length •
        cast (D (pick x c)) w c j (spot x y c) := by
  rw [send_readout, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [cast, smul_apply, castRow_run]
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_smul, ← map_smul]
  simp only [message, demod]
  rw [← smul_assoc dust, ← mul_smul, drum_formula,
    smul_assoc, smul_comm (master _ _ _ _ _)]
  apply congrArg readout
  by_cases hz : spot x y c ∈ tsupport (zone 1)
  · have ht : runtime (spot x y c) = spot x y c 0 := by
      rw [runtime, (hs.overlap _ hz).eq_of_nhds]; exact one_mul _
    rw [ht]; module
  · rw [(hw _).scanned _ _ hz]; simp

end

/-! ## Exact reading -/

/-- Local wavelength jet of a field. -/
def note [Trial] (w : List (Fin 4)) (a : Met) (y : X 4) : Mat 4 :=
  (tick * len y)^w.length • pds w a y

section
variable [Run]

lemma frame_ok : Ev FrameOK := by
  evt [zone_spec 1, zone_spec 2] with h g
  exact ⟨h.2.1, g.2.1, g.2.2.2 1 (by decide)⟩

/-- Supported affordable spools, repeating over patch classes. -/
structure Airplay (D : ℋ (ℤ → Spool)) : Prop where
  woven (i : ℋ ℤ) : Ev (Woven (D i))
  echo : Ev (∀ i, D (i+per) = D i)
  cheap (i : ℋ ℤ) : Cheap 0 (fun _ : Unit => D i)

lemma Ticket.airplay [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input}
    (hx : Ticket s x) : Airplay (whole s x) := by
  refine ⟨hx.fabric x, ?_, hx.party.full⟩
  evt [hx.echo, hx.ready.steady] with he h
  intro i
  unfold whole
  rw [he, h.dye]

namespace Airplay

variable {D : ℋ (ℤ → Spool)} (h : Airplay D)
include h

lemma pads (n : ℕ) : Ev (∀ i, Pad (D i) n) := by
  refine Ev.forall_dep.mpr fun i => ?_
  have he : Ev (∀ k, ContDiff ℝ n (emitterRow (D i) k)) :=
    Ev.forall_dep.mpr fun k => ((h.cheap i).carrier.band () k ()).reg.contDiff n
  have hp := (h.cheap i).active ()
  evt [hp.pulse.uc n, h.woven i, frame_ok, he] with hg hw hh he
  refine ⟨hw, hg, fun k => (contDiff_tile ((hw.scanned [] k).okTile hh) n).mp ?_⟩
  rw [tile_scan]; exact he k

lemma stereo : Ev (∀ x y, Stereo (drum D x y)) := by
  evt [h.pads 0] with h0
  intro x y
  have hd : Fidelity (dial D x y) :=
    blocks (fun c => evolve (drive (D (pick x c))) 0 (runtime (spot x y c)))
      fun c => fidelity_evolve (h0 (pick x c)).gen.continuous _
  exact (hd.phase _ fun _ => phase_one ..).stereo

/-- Exact reading: normalized field jets by sending the message. -/
lemma playing (w : List (Fin 4)) : Ev (∀ x y : X 4,
    len y ∈ Set.Ioo (len x / 10) (len x * 10) → ∀ j,
    note w (music D j) y =
      sendMat (drum D x y) (Tay.sym ∘ message D w x y) j) := by
  evt [h.pads w.length, frame_ok, mem_patches, pds_assemble (E := Mat 4) 2] with h hh hm ha
  intro x y hy j
  rw [note, music, signal_cast D j hh,
    ha _ (fun i => ((h i).woven.air [] _ _).zone_two hh) _ _ (fun i => (h i).cast_cd ..) x y hy]
  simp_rw [fun i => (h i).stamp_eq w]
  rw [sum_pick, send_message (fun i => (h i).woven) hh]
  · simp only [label_pick, spot]
  · intro i hi
    refine hm x y ⟨hy.1.le, hy.2.le⟩ i (hh.inner _ ?_)
    by_contra hn
    exact hi (by rw [(h i).woven.air _ _ _ hn, smul_zero])

lemma sup_signal :
    Price 1 1 .sup (-1) (fun (_ : Unit) j (_ : Unit) => signal D j) :=
  (((cables Unit).1.signal_price h.cheap h.echo).bernPos channel_few (by norm_num)).up
    (by norm_num)

lemma loud :
    Price 1 1 .sup 0 (fun (_ : Unit) j (_ : Unit) => music D j) :=
  (h.sup_signal.smul (show N.Bd 1 freq by dominance only [nfreq])).up (by norm_num)

end Airplay
end

/-! ## Detector algebra on jets

Vertices on scaled jets, including the insertion updates.
The linear vertex (`sharp`, local part of the equation)
commutes with sending; the quadratic stress preserves its pairing
sum (with appropriate positive-frequency convention) by unitarity.
-/

open Tay

section
variable {R : Type} [RCLike R]
variable (g w : Jt ℝ)

/-- Linearized operator including metric updates, without mass. -/
def sharp (a : Jt R) : MX R :=
  lin g g a + (2 : ℝ) • quad g (cxj w) a + (3 : ℝ) • cub g (cxj w) (cxj w) a

/-- Stress vertex including metric update. -/
def mixQ (a b : Jt R) : MX R :=
  quad g a b + (3 : ℝ) • cub g (cxj w) a b

/-- Per-slot stress reading on complex noise. -/
def watt (a : Jt ℂ) : Mat 4 :=
  (2 : ℝ) • down (mixQ g w a (conj ∘ a))

/-- Stress coefficients. Expose also matrix indices. -/
def beta (j k : Tay.Slot) (r s : Fin 4) : ℝ :=
  Tay.q g j k r s + 3 * ∑ i, w i * t g i j k r s

/-- Equation coefficients; sharp uses both the initial
and updated quadratics. -/
def alpha (k : Tay.Slot) (r s : Fin 4) : ℝ :=
  l g g k r s + ∑ j, w j * (Tay.q g j k r s + beta g w j k r s)

lemma mixQ_entry (a b : Jt R) (r s : Fin 4) :
    mixQ g w a b r s = ∑ j, ∑ k, a j * b k * (beta g w j k r s : R) := by
  simp only [mixQ, beta, quad, cub, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, cx, cxj,
    smul_eq_mul]
  rw [Algebra.smul_def]
  simp only [map_mul, map_add, map_sum, mul_add, Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sharp_entry (a : Jt R) (r s : Fin 4) :
    sharp g w a r s = ∑ j, a j * (alpha g w j r s : R) := by
  have he : sharp g w a =
      lin g g a + (quad g (cxj w) a + mixQ g w (cxj w) a) := by
    rw [sharp, mixQ, two_smul ℝ, add_assoc, add_assoc]
  rw [he]
  simp only [Pi.add_apply, mixQ_entry, lin, quad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    cx, cxj, alpha, map_mul, map_add, map_sum]
  conv_rhs =>
    enter [2, k]
    rw [mul_add, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, mul_comm _ (a k), mul_assoc]

lemma scale_pair (z : ℂ) (b : ℝ) : 2 * (z * b).re = 2 * z.re * b := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]

lemma watt_entry (a : Jt ℂ) (r s : Fin 4) :
    watt g w a r s = ∑ j, ∑ k,
      (2 * (a j * conj (a k)).re) * beta g w j k r s := by
  change 2 * (mixQ _ _ a _ _ _).re = _
  rw [mixQ_entry]
  simp only [Complex.re_sum, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact scale_pair ..

lemma sharp_linear : Tay.Linear R (sharp (R := R) g w) := by
  constructor
  · intro a b
    funext r s
    simp only [Pi.add_apply, sharp_entry, add_mul, Finset.sum_add_distrib]
  · intro c a
    funext r s
    simp only [Pi.smul_apply, sharp_entry, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma watt_smul (c : ℝ) (a : Jt ℂ) :
    watt g w (c • a) = (c^2) • watt g w a := by
  funext r s
  simp only [watt_entry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp; ring

lemma watt_mid (a : Jt ℂ) :
    watt g (symj w) a = watt g w a := by
  simp only [watt, mixQ, ← symj_cxj, cub_symj₁]

variable {g} (hg : (met g).det ≠ 0)
include hg

lemma quad_end (a b : Jt R) :
    quad g a (symj b) = quad g a b := by
  rw [quad_comm hg, quad_symj₁, quad_comm hg]

lemma cub_center (a b c : Jt R) :
    cub g a (symj b) c = cub g a b c := by
  rw [cub_left_comm hg, cub_symj₁, cub_left_comm hg]

lemma cub_end (a b c : Jt R) :
    cub g a b (symj c) = cub g a b c := by
  rw [cub_right_comm hg, cub_center hg, cub_right_comm hg]

lemma mixQ_end (a b : Jt R) :
    mixQ g w (symj a) (symj b) = mixQ g w a b := by
  simp only [mixQ, quad_end hg, quad_symj₁, cub_end hg, cub_center hg]

lemma sharp_mid (a : Jt R) :
    sharp g (symj w) a = sharp g w a := by
  simp only [sharp, ← symj_cxj, quad_symj₁, cub_symj₁, cub_center hg]

lemma sharp_end (a : Jt R) :
    sharp g w (symj a) = Tay.sym (sharp g w a) := by
  rw [sharp, lin_symj, quad_end hg, cub_end hg, sharp,
    sym_linear.map_add, sym_linear.map_add,
    Tay.Linear.real sym_linear, Tay.Linear.real sym_linear, sym_quad, sym_cub]

end

section
variable {I : Type} [Fintype I] (m : Mixer I)

def sendJet (a : I → Jt ℂ) (j : I × Bool) : Jt ℝ :=
  fun s => send m (fun i => a i s) j

lemma send_sharp (g w : Jt ℝ) (a : I → Jt ℂ) (j : I × Bool) :
    sendMat m (fun i => sharp g w (a i)) j = sharp g w (sendJet m a j) := by
  funext r s
  simp only [sendMat, sharp_entry, Algebra.algebraMap_self_apply, send_sum]
  exact Finset.sum_congr rfl fun k _ => send_mul m (fun i => a i k) _ j

lemma Stereo.watts {m : Mixer I} (h : Stereo m)
    (g w : Jt ℝ) (a : I → Jt ℂ) :
    ∑ j, mixQ g w (sendJet m a j) (sendJet m a j) =
    ∑ i, watt g w (a i) := by
  funext r s
  simp only [Finset.sum_apply, mixQ_entry, Algebra.algebraMap_self_apply, watt_entry, sendJet]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, h.pair]

end

/-! ## Detector identities -/

section
variable [Trial]

/-- Scaled background jet. -/
def panel (g : Met) (x : X 4) : Jt ℝ := scale tick (atx g x)

/-- Scaled metric input jet. -/
def tap (x : X 4) : Met →ₗ[ℝ] Jt ℝ :=
  ((scale_linear tick).mk' _).comp (jetop x)

lemma tap_apply (x : X 4) (w : Met) :
    tap x w = scale tick (jetop x w) := rfl

lemma tap_eq {x : X 4} (hx : x ≠ 0) {w : Met} (hw : CAt 2 w x) :
    tap x w = panel w x := by
  rw [tap_apply, panel, jetop_eq hx hw]

/-- Decoded local-operator row. -/
def alarm (g w : Met) (D : ℤ → Spool) (x : X 4) (i : Wire) : MX ℂ :=
  sharp (panel g x) (tap x w) (report D x i)

/-- Base mass row. -/
def sendWeight (s : Stage) (x : X 4) (i : Wire) : MX ℂ :=
  dust • toCX (source s (pick x i.1) (spot x x i.1, η tick i.2)) i.2.2

/-- Decoded defect with base mass action. -/
def glitch (s : Stage) (w : Met) (D : ℤ → Spool) (x : X 4) (i : Wire) : MX ℂ :=
  alarm s.b.g w D x i + tick^2 • sendWeight s x i

/-- Detector stress, directly on messages. -/
def meter (g w : Met) (D : ℤ → Spool) (x : X 4) : Mat 4 :=
  ∑ i, watt (panel g x) (tap x w) (report D x i)

/-- Actual stress of the comparator. -/
def gauge (g w : Met) (D : ℤ → Spool) : Met :=
  ∑ j, Qw g w (signal D j) (signal D j)

lemma sharp_local {g : Met} {x : X 4} (hg : (met (atx g x)).det ≠ 0)
    (w a : Met) :
    sharp (panel g x) (tap x w) (tap x a) =
    tick^2 • ((Lop g g + KOp g 0 w) a x) := by
  simp only [sharp, panel, tap_apply, cxj_real, lin_scale hg, quad_scale hg, cub_scale hg,
    LinearMap.add_apply, KOp_apply, LinearMap.zero_apply, add_zero, Pi.add_apply, Pi.smul_apply,
    Lop_apply, Qop_apply, Top_apply]
  module

lemma stress_local {g : Met} {x : X 4} (hg : (met (atx g x)).det ≠ 0)
    (w : Met) (a b : Met) :
    mixQ (panel g x) (tap x w) (tap x a) (tap x b) =
    tick^2 • Qw g w a b x := by
  simp only [mixQ, panel, tap_apply, cxj_real, quad_scale hg, cub_scale hg,
    Qw_apply, Pi.add_apply, Pi.smul_apply, Qop_apply, Top_apply]
  module

lemma tick_mul_freq : tick * freq = 1 :=
  inv_mul_cancel₀ (zero_lt_one.trans one_lt_freq).ne'

lemma signal_eq (D : ℤ → Spool) (j : Channel) :
    signal D j = tick • music D j := by
  rw [music, smul_smul, tick_mul_freq, one_smul]

/-- Conditions at a point to read the equation and stress.
`exactJet` through second order. -/
structure Reception (g : Met) (D : ℤ → Spool) (x : X 4) : Prop where
  det : (met (atx g x)).det ≠ 0
  stereo : Stereo (drum D x x)
  exactJet (j : Channel) :
    tap x (music D j) = symj (sendJet (drum D x x) (report D x) j)

namespace Reception

variable {g : Met} {D : ℤ → Spool} {x : X 4}
    (h : Reception g D x)
include h

lemma panel_det : (met (panel g x)).det ≠ 0 := by
  rw [panel, met_scale]; exact h.det

/-- Actual stress equals detector stress. -/
lemma reading (w : Met) :
    gauge g w D x = meter g w D x := by
  rw [gauge, Finset.sum_apply, meter, ← h.stereo.watts]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mixQ_end _ h.panel_det, ← h.exactJet, stress_local h.det,
    signal_eq, map_smul, map_smul, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_smul, sq]

/-- Actual local part of defect by sending alarm. -/
lemma alert (w : Met) (j : Channel) :
    tick • (Lop g g + KOp g 0 w) (signal D j) x =
      projection (sendMat (drum D x x) (alarm g w D x) j) := by
  rw [signal_eq, map_smul, Pi.smul_apply, smul_smul, ← sq, ← sharp_local h.det,
    h.exactJet, sharp_end _ h.panel_det, ← send_sharp]
  rfl

end Reception

/-- Equation defects in the comparator. -/
def residue (s : Stage) (w : Met) (D : ℤ → Spool) (j : Channel) : Met :=
  (Lop s.b.g s.b.g + KOp s.b.g s.op w) (signal D j)

/-- Predicted mass action on normalized wave. -/
def prediction (s : Stage) (D : ℤ → Spool) (x : X 4) (j : Channel) : Mat 4 :=
  sendMat (drum D x x) (sendWeight s x) j

/-- Discrepancy with projected mass prediction. -/
def crackle (s : Stage) (D : ℤ → Spool) (x : X 4) (j : Channel) : Mat 4 :=
  s.op (music D j) x - projection (prediction s D x j)

lemma Reception.residue_eq {s : Stage} {D : ℤ → Spool} {x : X 4}
    (h : Reception s.b.g D x) (w : Met) (j : Channel) :
    tick • residue s w D j x =
      projection (sendMat (drum D x x) (glitch s w D x) j) +
      tick^2 • crackle s D x j := by
  have he : KOp s.b.g s.op w = KOp s.b.g 0 w + s.op := by simp [KOp]
  rw [residue, he, ← add_assoc, LinearMap.add_apply, Pi.add_apply, smul_add, h.alert,
    signal_eq, map_smul, Pi.smul_apply, smul_smul, ← sq, crackle, prediction]
  unfold glitch
  rw [send_shift, map_add, map_smul, smul_sub]
  abel

end

section
variable [Run]

lemma Airplay.reception {g : ℋ Met} {D : ℋ (ℤ → Spool)}
    (h : Airplay D) (hg : Climate g) :
    Ev (∀ x, x ≠ 0 → Reception g D x) := by
  have ht : Ev (∀ j x, jetop x (music D j) = atx (music D j) x) :=
    Ev.forall_dep.mpr fun j => (h.loud.packet () j ()).jetop_eq
  have hn := Ev.forall_finite.mpr (fun d : Tay.Dr => h.playing d.word)
  evt [hg.temporal, h.stereo, ht, hn] with hg hs ht hn
  intro x hx
  refine ⟨?_, hs x x, fun j => ?_⟩
  · have hv := (hg x hx).1.lorentz
    rw [atx, met_jet hv.symm]
    exact hv.det
  · rw [tap_apply, ht, atx, scale_jet]
    funext s
    change note s.1.word _ x _ _ = _
    have hp := len_pos.mpr hx
    rw [hn s.1 x x ⟨by linarith only [hp], by linarith only [hp]⟩, send_sym]
    rfl

end

/-! ## Pointwise format for L² estimates

Test pointwise at a spacetime event, charging for a scalar loss budget:
use a generic such request in a filter built from the spatial L² probe
(`lProbe`). First on the torus (`mic`), per time; then for global
slice estimates, accounting for annulus localization (`antenna`). -/

section
variable [Run]

/-- When listening for slice estimates, require a budget of at least one (in dominance). -/
structure Listener where
  x : ℋ (X 4)
  b : ℋ ℝ
  ok : N.g.Dom (fun [Cur] => (1 : ℝ)) b

/-- Sample listeners: for any setting, for a generic reading,
if admissible, form a request. -/
def sampling {S R : Type} (L : Filter R) {ok : R → Prop}
    (f : S → (r : R) → ok r → Listener) : Filter Listener where
  sets := {u | ∀ s, ∀ᶠ r in L, ∀ h, f s r h ∈ u}
  univ_sets _ := Eventually.of_forall fun _ _ => trivial
  sets_of_superset h hs s := (h s).mono fun _ h hr => hs (h hr)
  inter_sets h k s := ((h s).and (k s)).mono fun _ hu hr => ⟨hu.1 hr, hu.2 hr⟩

/-- Slice listener filter on cylinder coordinates. -/
@[no_expose] def mic : Filter Listener :=
  sampling (lProbe (μ 3)) fun (t : ℋ ℝ) r h => ⟨X.cons t r.x, r.b, h⟩

lemma mic_test {f : ℋ (X 4 → ℝ)} (q : ℝ) (hf : Ev (Continuous f)) :
    (∀ᶠ r in mic, N.g.Dom (f r.x) (N.val^q * r.b)) ↔
    (∀ t : ℋ ℝ, N.Bd q (mass (fun y => f (X.cons t y)))) := by
  simp only [Scale.bd_iff_dom]
  constructor
  · intro h t
    apply LTwo.norm2 (μ := μ 3) (f := fun y => f (X.cons t y))
    exact ((h t).and (LProbe.one_le _)).mono fun _ hp => hp.1 (by dominance only [hp.2])
  · intro h t
    have hr : N.g.LTwo (μ 3) (fun y => f (X.cons t y)) (N.val ^ q) :=
      LTwo.of_norm2 (hf.mono fun hh =>
        integrable_μ ((hh.comp (continuous_fixed t)).norm.pow _)) (h t)
    exact Eventually.mono hr (fun _ hz _ => hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : ℋ Type} [∀ [Cur], Fintype I]
variable {q : ℝ} {f : ℋ (I → X 4 → E)}

def Heard (q : ℝ) (f : ℋ (I → X 4 → E)) (r : Listener) : Prop :=
  N.g.Dom (rss (fun i => f i r.x)) (N.val ^ q * r.b)

omit [NormedSpace ℝ E] in
lemma heard_one {u : ℋ (X 4 → E)} (r : Listener) :
    Heard q (fun (_ : Unit) => u) r ↔ N.g.Dom (u r.x) (N.val^q * r.b) := by
  simp [Heard, Gauge.Dom, Scale.g]

lemma mic_tone (hf : Ev (∀ i, CPer (f i))) :
    (∀ᶠ r in mic, Heard q f r) ↔
    ToneT N .slice q (fun (_ : Unit) i (_ : Unit) => f i) := by
  have he (t : ℋ ℝ) : Ev (
      rss (fun i : I × Unit => mass (fun y => f i.1 (X.cons t y))) =
      mass (fun y => rss (fun i => f i (X.cons t y)))) := by
    evt [hf] with h
    simp only [rss_prod, rss_unique, rss_norm]
    exact rss_mass (fun i => ((h i).slice t).1)
  refine (mic_test (f := fun x => rss (fun i => f i x)) q
    (hf.mono fun h => rss_continuous fun i => (h i).1)).trans ?_
  rw [ToneT.slice_iff]
  constructor
  · exact fun h => ⟨hf.mono (fun h _ i _ => h i), fun _ t =>
      (h t).congr ((he t).mono fun h => h.symm)⟩
  · exact fun h t => (h.2 () t).congr (he t)

/-- A one-label price, e.g. for a single noise row: torus version. -/
abbrev VoiceT (a b : ℝ) (m : Mode) (q : ℝ) (f : ℋ (I → X 4 → E)) :=
  PriceT N a b m q (fun (_ : Unit) i (_ : Unit) => f i)

variable {a b : ℝ}

lemma mic_heard
    (h : ToneT N .slice q (fun (_ : Unit) i (_ : Unit) => f i)) :
    ∀ᶠ r in mic, Heard q f r :=
  (mic_tone (h.cper.mono fun h i => h () i ())).mpr h

lemma VoiceT.heard (h : VoiceT a b .slice q f) : ∀ᶠ r in mic, Heard q f r :=
  mic_heard h.tone

lemma voiceT [∀ [Cur], Nonempty I] (hf : ∀ i : ℋ I, N.BandT a b (f i))
    (h : ∀ᶠ r in mic, Heard q f r) :
    VoiceT a b .slice q f :=
  ⟨fun _ i _ => hf i,
    (mic_tone (Ev.forall_dep.mpr fun i =>
      ((hf i).reg.contDiff 0 |>.mono fun h => h.continuous).and (hf i).reg.per)).mp h⟩

/-! ### Global slice version

The `antenna` filter transports listeners to punctured spacetime:
each cylinder reading (torus localization on a scaled annulus)
tunes to the corresponding physical point whenever the cutoff is active,
charging for the reciprocal gain. -/

namespace Listener

def gain (r : Listener) : ℋ ℝ := DSS.χ (torCell r.x)

def tune (r : Listener) (s : ℋ ℤ) (h : Ev (r.gain ≠ 0)) : Listener where
  x := (2 ^ s : ℝ) • torCell r.x
  b := r.b / r.gain
  ok := by
    have hmem : Ev (‖r.gain‖ ≤ 1) := Ev.all <|
      (Real.norm_of_nonneg (DSS.χ_mem _).1).trans_le (DSS.χ_mem _).2
    dominance only [r.ok, hmem, h]

end Listener

@[no_expose] def antenna : Filter Listener :=
  sampling mic fun s r h => r.tune s h

lemma on_air : ∀ᶠ r in antenna, Ev (r.x ≠ 0) := by
  refine fun s => Eventually.of_forall fun r h => ?_
  change Ev ((2^s : ℝ) • torCell r.x ≠ 0)
  evt [h] with hr
  exact smul_ne_zero (by positivity)
    (DSS.window_χ.supp (subset_tsupport _ hr)).2

lemma heard_loc (s : ℋ ℤ) (r : Listener) :
    Heard q (fun i => DSS.loc DSS.χ s (f i)) r ↔
      ∀ h : Ev (r.gain ≠ 0), Heard q f (r.tune s h) := by
  let z : ℋ (X 4) := (2^s : ℝ) • torCell r.x
  have he : Ev (
      rss (fun i => DSS.loc DSS.χ s (f i) r.x) = ‖r.gain‖ * rss (fun i => f i z)) := by
    evt []
    have h (i : I) :
        DSS.loc DSS.χ s (f i) r.x = r.gain • f i z :=
      (DSS.per_loc _ _ _ _ _).symm.trans
        (DSS.window_χ.loc_apply _ _ (torCell_cube _))
    simp_rw [h]
    exact rss_smul _ (fun i => f i z)
  unfold Heard
  change _ ↔ (Ev (r.gain ≠ 0) → N.g.Dom (rss (fun i => f i z)) (N.val ^ q * (r.b / r.gain)))
  constructor
  · intro h hr
    dominance only [h, hr, he]
  · intro h
    by_cases hz : Ev (r.gain = 0)
    · dominance only [he, hz]
    · have hr := Ev.not_iff.mpr hz
      dominance only [h hr, hr, he]

/-- One-label price: global version. -/
abbrev VoiceD (a b : ℝ) (m : Mode) (q : ℝ) (f : ℋ (I → X 4 → E)) :=
  Price a b m q (fun (_ : Unit) i (_ : Unit) => f i)

lemma antenna_heard
    (h : ∀ s : ℋ ℤ, ToneT N .slice q
      (fun (_ : Unit) i (_ : Unit) => DSS.loc DSS.χ s (f i))) :
    ∀ᶠ r in antenna, Heard q f r :=
  fun s => (mic_heard (h s)).mono fun r hr => (heard_loc s r).mp hr

lemma voiceD [∀ [Cur], Nonempty I] (hf : ∀ i : ℋ I, Packet a b (f i))
    (h : ∀ᶠ r in antenna, Heard q f r) :
    VoiceD a b .slice q f := by
  refine ⟨fun _ i _ => hf i, fun s =>
    (voiceT (fun i => (hf i).band s) ?_).tone⟩
  exact (h s).mono fun r hr => (heard_loc s r).mpr hr

lemma antenna_cost {u : ℋ (X 4 → E)} :
    Cost a b .slice q u ↔ Packet a b u ∧
      ∀ᶠ r in antenna, N.g.Dom (u r.x) (N.val^q * r.b) := by
  simp only [← heard_one]
  exact ⟨fun h => ⟨Price.packet h () () (), antenna_heard h.tone⟩, fun h => voiceD (fun _ => h.1) h.2⟩

/-! ### Also, sup prices for voices -/

variable [∀ [Cur], Nonempty I]

lemma VoiceT.level (h : VoiceT a b .sup q f) (x : ℋ (X 4)) :
    N.Bd q (rss (fun i => f i x)) := by
  simpa only [rss_prod, rss_unique, rss_norm] using (PriceT.sup_iff.mp h).2 () x

lemma voiceT_sup (hf : ∀ i : ℋ I, N.BandT a b (f i))
    (h : ∀ x : ℋ (X 4), N.Bd q (rss (fun i => f i x))) :
    VoiceT a b .sup q f := by
  refine PriceT.sup_iff.mpr ⟨fun _ i _ => hf i, fun _ x => ?_⟩
  simp only [rss_prod, rss_unique, rss_norm]
  exact h x

lemma voiceD_sup [FiniteDimensional ℝ E] (hf : ∀ i : ℋ I, Packet a b (f i))
    (h : ∀ x : ℋ (X 4), Ev (x ≠ 0) → N.Bd q (rss (fun i => f i x))) :
    VoiceD a b .sup q f := by
  refine Price.sup_iff.mpr ⟨fun _ i _ => hf i, fun _ x => ?_⟩
  simp only [rss_prod, rss_unique, rss_norm]
  by_cases hx : Ev (x = 0)
  · refine Scale.Bd.zero.congr ?_
    evt [hx, show Ev (∀ i, f i 0 = 0) from Ev.forall_dep.mpr fun i => (hf i).zero] with hx hz
    simp [hx, hz, rss]
  exact h x (Ev.not_iff.mpr hx)

end

/-! ## Likewise, a filter for ℓ² budgets on noise slots -/

section
variable [Run]

structure Bit (I : ℋ Type) where
  i : ℋ I
  b : ℋ ℝ

/-- Listen in ℓ², on varying index types. Eventually in the filter means:
works for requests paying for some subpower-cost envelope. -/
@[no_expose] def bits (I : ℋ Type) [∀ [Cur], Fintype I] : Filter (Bit I) where
  sets := {s | ∃ e : ℋ (I → ℝ), N.Bd 0 (rss e) ∧
    ∀ r : Bit I, N.g.Dom (e r.i) r.b → r ∈ s}
  univ_sets := ⟨0, by simp only [rss_zero]; exact .zero, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨e, he, h⟩ hs
    exact ⟨e, he, fun r hr => hs (h r hr)⟩
  inter_sets := by
    rintro _ _ ⟨e, he, h⟩ ⟨g, hg, k⟩
    refine ⟨fun i => ‖e i‖ + ‖g i‖, ?_, fun r hr =>
      ⟨h r (by dominance only [hr]), k r (by dominance only [hr])⟩⟩
    refine fit_cost (he.add hg) (Ev.all ⟨rss_nonneg _, ?_⟩)
    refine (rss_add (fun i => ‖e i‖) (fun i => ‖g i‖)).trans ?_
    rw [rss_norm, rss_norm]

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
variable {E : Type} [NormedAddCommGroup E]

/-- ℓ² cost bound across a field of labels ("row"). `row` and `Row.play`
let us check or use this bit-by-bit, paying one budget factor. -/
def Row (f : ℋ (I → E)) (c : ℋ ℝ) : Prop :=
  N.g.Dom (rss f) c

variable {f g : ℋ (I → E)} {c d : ℋ ℝ}

lemma row (h : ∀ᶠ r in bits I, N.g.Dom (f r.i) (c * r.b)) : Row f c := by
  obtain ⟨e, he, h⟩ := h
  have ht : N.g.Dom (rss f) (c * rss e) :=
    Coh.Freeze.rss_dom fun i => h ⟨i, e i⟩ .refl
  unfold Row
  dominance only [ht, he]

omit [∀ [Cur], Nonempty I] in
lemma Row.play (h : Row f c) :
    ∀ᶠ r in bits I, N.g.Dom (f r.i) (c * r.b) := by
  unfold Row at h
  refine ⟨fun i => c⁻¹ * ‖f i‖, ?_, fun r hr => ?_⟩
  · simp only [rss_mul, rss_norm]
    dominance! only [h]
  · change N.g.Dom (f r.i) _
    have hi : Ev (‖f r.i‖ ≤ rss f) := Ev.all (le_rss ..)
    dominance only [hr, hi, h]

/-- Summed estimates: charge a squared bit budget. -/
lemma bit_sum (h : ∀ᶠ r in bits I, N.g.Dom (f r.i) (c * r.b^2)) :
    N.g.Dom (∑ i, f i) c := by
  obtain ⟨e, he, h⟩ := h
  have hi (i : ℋ I) : N.g.Dom (f i) (c * e i^2) := h ⟨i, e i⟩ .refl
  have hh : N.g.Dom (∑ i, f i) (c * rss e ^ 2) := by
    intro ε hp
    have h : Ev (∀ i, ‖f i‖ ≤ N.val^ε * |c * e i ^ 2|) :=
      Ev.forall_dep.mpr fun i => hi i ε hp
    evt [h] with h
    refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (rss e)), rss_sq, Finset.mul_sum, Finset.mul_sum]
    simp [abs_mul]
  dominance only [hh, he]

namespace Row

omit [∀ [Cur], Nonempty I] in
lemma cong (h : Row f c) (he : Ev (f = g)) : Row g c :=
  Dom.congr h (he.mono fun h => congrArg rss h)

omit [∀ [Cur], Nonempty I] in
lemma up (h : Row f c) (he : N.g.Dom c d) : Row f d :=
  Dom.trans h he

lemma add (h : Row f c) (k : Row g c) : Row (f + g) c :=
  row ((h.play.and k.play).mono fun _ e => e.1.add e.2)

lemma sub (h : Row f c) (k : Row g c) : Row (f - g) c :=
  row ((h.play.and k.play).mono fun _ e => e.1.sub e.2)

lemma mul [NormedSpace ℝ E] (h : Row f c)
    {z : ℋ ℝ} (k : N.g.Dom z d) : Row (z • f) (d * c) := by
  apply row
  filter_upwards [h.play] with r hr
  change N.g.Dom (z • f r.i) _
  dominance only [k, hr]

lemma clm [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Row f c) (T : E →L[ℝ] F) : Row (T ∘ f) c :=
  row (h.play.mono fun _ hr => hr.clm T)

variable {K : Type} [Fintype K] {u : ℋ (I → K → E)}

lemma entry (h : Row u c) (k : K) : Row (fun i => u i k) c :=
  row (h.play.mono fun _ hr => hr.mono_left (Ev.all (norm_le_pi_norm _ _)))

lemma pi (h : ∀ k, Row (fun i => u i k) c) : Row u c :=
  row ((eventually_all.mpr (fun k => (h k).play)).mono fun _ => Dom.pi)

omit [∀ [Cur], Nonempty I] in
lemma send {z : ℋ (I → ℂ)} (h : Row z c) {m : ℋ (Mixer I)} (hm : Ev (Stereo m)) :
    Row (send m z) c := by
  have he := hm.mono (fun h => h.loud z)
  unfold Row at h ⊢
  dominance only [he, h]

lemma mat {z : ℋ (I → MX ℂ)} (h : Row z c) {m : ℋ (Mixer I)} (hm : Ev (Stereo m)) :
    Row (sendMat m z) c :=
  pi fun i => pi fun j => ((h.entry i).entry j).send hm

end Row

end

/-! ## Detector criteria

These are the precise targets for the symbol analysis.

* `Short`: short-distance plane test and mass read.
* `Calibrated`: sup and slice bounds for glitches (detector defect).
  The precision exponent q is strictly less than `radExp - 1`; in the
  zero-insertion case we'll take q = -3.

From these criteria, the finite-iteration, corrected wave (`release`) agrees
with the exact comparator wave (`signal`) well enough for the stress, plane,
and line tests. This lets us work with pure beam symbols for those, safely
ignoring all iterative corrections.
-/

section
variable [Run]

structure Short (s : ℋ Stage) (D : ℋ (ℤ → Spool)) : Prop where
  picture (x : ℋ (X 4)) : Ev (x ≠ 0) → ∃ ps,
    PlaneList.Test N (spectrum s.b) x (music D) (decoder (drum D x x)) ps
  crack (x : ℋ (X 4)) : Ev (x ≠ 0) → Row (crackle s D x) tick

structure Calibrated (s : ℋ Stage) (w : ℋ Met) (D : ℋ (ℤ → Spool)) (q : ℝ) : Prop where
  rough (x : ℋ (X 4)) : Ev (x ≠ 0) → Row (glitch s w D x) tick
  fine : ∀ᶠ r in antenna, Row (glitch s w D r.x) (N.val ^ q * r.b)

variable {s : ℋ Stage} {D : ℋ (ℤ → Spool)} (w : ℋ Met)

lemma Short.balance (hp : Airplay D) (hs : Ready s) (h : Short s D)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) {c : ℋ ℝ}
    (hc : N.g.Dom (tick ^ 3) c) (hg : Row (glitch s w D x) c) :
    Row (fun j => residue s w D j x) (freq * c) := by
  have hp' := hg.mat (hp.stereo.mono fun e => e x x)
  have hc' := (h.crack x hx).mul (z := tick^2) .refl
  have hm := (hp'.clm projection).add (hc'.up (hc.congr (Ev.all (pow_succ _ _))))
  refine (hm.mul .refl).cong ?_
  evt [hp.reception hs.bg.climate, hx] with hr hx
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply]
  rw [← (hr x hx).residue_eq, smul_smul, mul_comm, tick_mul_freq, one_smul]

end

section
open scoped StableAttractors.Price
variable [Run] [Cut] {τ : ℝ}

/-- Ticket meeting short and defect criteria. -/
structure Tuned (s : ℋ (Studio τ)) (z : ℋ Input) (q : ℝ) : Prop extends Ticket s z where
  short : Short s.toStage (whole s z)
  calibrated : Calibrated s.toStage (material z) (whole s z) q
  lo : -3 ≤ q
  hi : q < radExp - 1

namespace Tuned

variable {s : ℋ (Studio τ)} {z : ℋ Input} {q : ℝ} (h : Tuned s z q)
include h

lemma quietK : VoiceD 1 1 .sup 0 (fun j => s.K z (model s z j)) :=
  (h.party.light.price channel_few (Few.const _) h.airplay.sup_signal).up (by price)

lemma residual_packet (j : ℋ Channel) :
    Packet 1 1 (s.D z (model s z j)) :=
  ((h.airplay.sup_signal.Lop h.ready.bg channel_few (Few.const _)).add
    (h.quietK.up (by price))).packet () j ()

lemma rough : VoiceD 1 1 .sup 0 (fun j => s.D z (model s z j)) := by
  apply voiceD_sup h.residual_packet
  intro x hx
  have he := h.short.balance (material z) h.airplay h.ready hx
    (by dominance only [tick_mag]) (h.calibrated.rough x hx)
  exact Scale.bd_iff_dom.mpr (he.up (by dominance only [tick_mag, nfreq]))

lemma fine : VoiceD 1 1 .slice (q + 1) (fun j => s.D z (model s z j)) := by
  refine voiceD h.residual_packet ?_
  filter_upwards [on_air, h.calibrated.fine] with r hr hg
  have he := h.short.balance (material z) h.airplay h.ready hr
    (by dominance only [tick_mag, r.ok, h.lo]) hg
  exact he.up (by dominance only [nfreq])

/-! ### Transfer to the release wave

Now apply `Ticket.compare_model` and pay for the change of stress. For
the unperturbed quadratic use the bilinear gain on a graph-priced cross
term, dyad by dyad. The cubic update has more room.
-/

lemma difference : GraphPrice s .slice q
    (fun (_ : Unit) j (_ : Unit) => release s j z - model s z j) :=
  h.compare_model (by price [h.lo]) h.fine

lemma modelled : GraphPrice s .sup (-1)
    (fun (_ : Unit) j (_ : Unit) => model s z j) := by
  refine ⟨h.airplay.sup_signal, ((h.rough.sub h.quietK).up (by price)).congr ?_⟩
  evt []
  simp [Studio.D]

lemma corrected : GraphPrice s .sup (-1)
    (fun (_ : Unit) j (_ : Unit) => release s j z) := by
  have hc := h.party.released (cables Unit).1
  exact ⟨(hc.field.bernPos channel_few zero_le_one).up (by price),
    (hc.wave.bernPos channel_few zero_le_one).up (by price)⟩

lemma pass_cross {a b : ℋ (Channel → Met)}
    (ha : GraphPrice s .sup (-1) (fun (_ : Unit) j (_ : Unit) => a j))
    (hb : GraphPrice s .slice q (fun (_ : Unit) j (_ : Unit) => b j)) :
    Pass s.b.g (∑ j, s.W z (a j) (b j)) := by
  have hc := h.ready.bg
  have hQ := Coh.normal_contraction hc channel_few ha.field hb.field ha.wave hb.wave.toSlab
    (Coh.meet_hard (by price [h.hi]))
  have hi : Iexp ≤ 1 := by norm_num [Iexp]
  have ht := Price.Top_boost hc .slice (Few.const _) (Few.const _) channel_few
    zero_le_one zero_le_one (.inl le_rfl) h.party.boost ha.field (hb.field.swap trivial)
  rw [max_self, max_eq_right hi] at ht
  have hT : Pass s.b.g (∑ j, Tay.Top s.b.g (material z) (a j) (b j)) :=
    Pass.direct _ zero_le_one ht.toSlab (by price! [h.hi, show radExp = -1 - 1e-12 from rfl])
  refine (hQ.add (hT.smul (show N.Bd 0 (3 : ℋ ℝ) by dominance only))).congr ?_
  evt []
  simp_rw [Studio.W, Qw_apply, Finset.sum_add_distrib, Finset.smul_sum]

/-- If the model mean passes, then so does the release mean. -/
lemma mean
    (hm : Pass s.b.g (gauge s.b.g (material z) (whole s z) +
        Red.G s.b + Red.dG s.b (Inlet.cell z.1))) :
    Pass s.b.g (loadMean s z) := by
  have h1 := h.pass_cross h.corrected h.difference
  have h2 := h.pass_cross h.modelled h.difference
  refine ((h1.add h2).add hm).congr ?_
  evt [h.ready.bg.sym_verts] with hc
  change _ + ((∑ j, s.W z (model s z j) (model s z j)) + _ + _) = _
  rw [loadMean, stress, ← add_assoc, ← add_assoc]
  congr 1
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sub, map_sub, s.W_comm z hc (release s j z) (model s z j)]
  abel

end Tuned

lemma Ticket.gauge_packet {s : ℋ (Studio τ)} {z : ℋ Input}
    (hz : Ticket s z) :
    Packet 0 1 (gauge s.b.g (Cov.material z) (whole s z)) := by
  have ha := hz.airplay.sup_signal
  have hp := Price.Qw hz.ready.bg hz.party.boost .slice
    (Few.const _) (Few.const _) channel_few zero_le_one zero_le_one
    (by unfold Iexp; price) (.inl le_rfl) ha (ha.toSlice.swap trivial)
  rw [max_self] at hp
  exact hp.packet () () ()

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
