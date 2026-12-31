module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PartnerControlsForJetPrescription
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Pattern
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Solving the jet targeting problem

Paper II A11.2, inversion for jet prescription (which also participates in
the larger fixed point scheme). See `solve`. We need to handle a whole time
signal, not just achieve the jet at a given instant.

Strategy:

1. Invert the ideal beat response: see `invert`. It's triangular in the
   order of transverse differentiation; the diagonal blocks are Vandermonde
   (in axial frequency), up to coefficient and phase factors. Thus we can
   linearly parameterize partners by the *desired* response; call this a
   command.
2. After the ramp we have (reading real parts, suppressing free parameters)

   `T * obs (partner q) = T * q + error`,

   where q is any admissible command, T a units conversion, and the error
   has norm at most 1 (much smaller than the norm cap on `T * q`).
3. Take the correction

   `d := cutoff * (q - obs (partner q))`.

   Its norm times ‖T‖ is at most 1 on the whole slab; it is also a slow
   signal. We needn't estimate differences — rigidity and mapping into
   a shrunken box already suffice to solve

   `q = p + d`

   for any admissible goal p. This meets the goal exactly where the cutoff
   is one; it also gives rigid dependence on the free parameters.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.RetargetLaw

open Set Cap Analysis.AsymptoticField IsUltrametricDist
open scoped FastPack

/-! ## Interpolation -/

variable [Scale]

/-- Block-triangular inversion on a disk. -/
private theorem triangular {E I : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [Fintype I] [DecidableEq I] {D : Set E} (disk : IsDisk D)
    (F : I → E →ₗ[𝓡] 𝓡) (m : I → ℕ)
    (bound : ∀ x ∈ D, ∀ i, ‖F i x‖ ≤ 1)
    (diag : ∀ i, ∃ x ∈ D, ∀ j, m j ≤ m i → F j x = if j = i then 1 else 0) (k : I) :
    ∃ x ∈ D, ∀ j, F j x = if j = k then 1 else 0 := by
  let y j : 𝓡 := if j = k then 1 else 0
  suffices ∀ s : Finset I, ∃ x ∈ D, ∀ j ∈ s, F j x = y j by
    obtain ⟨x, hx, h⟩ := this Finset.univ
    exact ⟨x, hx, fun j => h j (Finset.mem_univ _)⟩
  apply Finset.strongInduction
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, disk.zero, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  -- Add the last row; we can adjust it freely while preserving all earlier rows.
  obtain ⟨i, hi, top⟩ := s.exists_max_image m hn
  obtain ⟨x, hx, fx⟩ := ih _ (Finset.erase_ssubset hi)
  obtain ⟨u, hu, fu⟩ := diag i
  have h := um_sub (show ‖y i‖ ≤ 1 by unfold y; split <;> simp) (bound x hx i)
  refine ⟨_, disk.add hx (disk.smul h hu), fun j hj => ?_⟩
  rw [map_add, map_smul, fu j (top j hj)]
  split
  · subst j
    simp
  · rw [smul_zero, add_zero, fx j (Finset.mem_erase.mpr ⟨‹_›, hj⟩)]

open Finset in
/-- Vandermonde inversion. Even an expensive inverse over ℂ is cheap
over 𝓒 by the trivial valuation on scalars. -/
private theorem vandermonde_scaled {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (z : Fin (d + 1) → ℂ) (hz : Function.Injective z)
    (A : ℝ) (a : Fin (d + 1) → 𝓒) (ha : ∀ j, ‖a j‖ = Real.exp A)
    (c : 𝓒) (hc : ‖c‖ = 1) :
    ∃ w : Fin (d + 1) → 𝓒, (∀ j, ‖w j‖ ≤ Real.exp (-A)) ∧
      ∀ l ≤ d, (∑ j, w j * (a j * fixed (z j) ^ l)) = if k = l then c else 0 := by
  let V := Matrix.vandermonde z
  let s : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let v := V⁻¹ s
  have hV : V⁻¹ * V = 1 := V.nonsing_inv_mul
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz))
  refine ⟨fun j => (c * fixedHom (v j)) / a j, fun j => ?_, fun l hl => ?_⟩
  · rw [norm_div, norm_mul, hc, ha, one_mul, Real.exp_neg, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (norm_fixed_le _)
  · let t : Fin (d + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    calc
      _ = c * fixedHom ((V⁻¹ * V) s t) := by
        rw [Matrix.mul_apply, map_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have h : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact Real.exp_ne_zero _)
        change _ = c * fixedHom (v j * z j ^ l)
        rw [← mul_assoc, div_mul_cancel₀ _ h, map_mul, map_pow, mul_assoc]
        rfl
      _ = _ := by
        rw [hV, Matrix.one_apply]
        simp only [Fin.ext_iff, s, t]
        split <;> simp

/-- Separating the two polarizations (or just one in transverse degree zero). -/
private theorem lane_phase {d : ℕ} (l t : ObsKey d) (hm : l.mode = t.mode) (hk : t.k = l.k) :
    cre ((if t.i = 1 then -cI else 1) * (if l.i = 1 then cI else 1)) =
      if l = t then 1 else 0 := by
  have eq (h : l.i = 1 ↔ t.i = 1) : l = t := by
    unfold ObsKey.mode at hm
    have := l.axial
    have := t.axial
    refine ObsKey.ext ?_ ?_ hk.symm <;> split_ifs at hm <;> omega
  have e : l = t ↔ (l.i = 1 ↔ t.i = 1) := ⟨by rintro rfl; rfl, eq⟩
  by_cases h : l.i = 1 <;> by_cases h' : t.i = 1 <;> simp [e, h, h', cI_mul_cI]

variable [Capacity]

/-- Weights on partner slots: small and supported on roots. -/
private def kit : Set (trios.Idx → 𝓒) :=
  {x | (∀ i, ‖x i‖ ≤ Real.exp (-(Ex.g / 2))) ∧ ∀ i, i.2 ≠ 0 → x i = 0}

private theorem disk : IsDisk kit where
  zero := ⟨fun _ => by simp; positivity, fun _ _ => rfl⟩
  add _ _ hx hy :=
    ⟨fun i => um_add (hx.1 i) (hy.1 i), fun i hi => by
      rw [Pi.add_apply, hx.2 i hi, hy.2 i hi, add_zero]⟩
  smul _ _ ha hx := by
    refine ⟨fun i => ?_, fun i hi => by rw [Pi.smul_apply, hx.2 i hi, smul_zero]⟩
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hx.1 i)

section Matrix

open Rectification

private abbrev mode (i : trios.Idx) := Label.m (beat i)
private abbrev freq (i : trios.Idx) := Label.h (beat i)

private def amplitude (i : trios.Idx) : 𝓒 :=
  (beatWeight i * carrierAmp * 2 : 𝓡) •
    (if mode i = 0 then 1 else cI * (fixed (freq i) : 𝓡))

private theorem norm_amp (i) : ‖amplitude i‖ = Real.exp (Ex.g / 2) := by
  have h := (beat_low i).h_ne (sub_ne_zero.mpr (trios.primary_ne_partner i i))
  rw [amplitude, norm_smul, norm_mul, norm_mul, norm_beatWeight, norm_cpowN,
    norm_ofNat_col]
  split <;> simp [freq, norm_fixed h]

variable [Meters]

private def tap (l : ObsKey degree) (i : trios.Idx) : 𝓒 :=
  amplitude i * probeSym l (mode i) (fixed (freq i))

/-- Beat response matrix, with one complex column per slot and the phase
for observing a particular coordinate already included. This is exactly
`trios.cross`, but bundled as real-linear. -/
private def hit (l : ObsKey degree) : (trios.Idx → 𝓒) →ₗ[𝓡] 𝓡 where
  toFun x := cre (∑ i, star (x i) * tap l i)
  map_add' _ _ := by simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, map_add]
  map_smul' t x := by
    rw [RingHom.id_apply, ← map_smul, Finset.smul_sum]
    refine congrArg cre (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Pi.smul_apply, star_smul, star_trivial, smul_mul_assoc]

private theorem cross (l) (x) : trios.cross l x = hit l x := by
  rw [FrequencyGraph.cross, hit, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tap, amplitude, smul_mul_assoc, mul_smul_comm, map_smul]
  rfl

variable [MetersLaw]

private theorem hit_bound (x) (hx : x ∈ kit) (l) : ‖hit l x‖ ≤ 1 := by
  refine (norm_cre_le _).trans (norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_)
  intro i _
  rw [norm_mul, norm_star, tap, norm_mul, norm_amp, ← mul_assoc]
  exact ProductBound.le_one ((mul_le_mul_of_nonneg_right (hx.1 i) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]))
    (norm_nonneg _) (norm_probeSym_le ..)

/-- The interpolation bank: a root for each angular mode and frequency
index; no two such choices within one mode have the same axial frequency. -/
private def root (m : Fin (degree + 2)) (j : Fin (degree + 1)) : trios.Idx :=
  ((.inl (m, j), false), 0)

omit [Scale] [Meters] [MetersLaw] in
private theorem mode_root (m) (j) : mode (root m j) = m.val := by
  change (m.val : ℤ) - 0 = _
  rw [sub_zero]

omit [Scale] [Meters] [MetersLaw] in
private theorem distinct (m) : Function.Injective (fun j => freq (root m j)) := by
  intro i j h
  change ((0 - -(i.val + 1) : ℚ) : ℝ) + Real.sqrt 2 * mode (root m i) =
    ((0 - -(j.val + 1) : ℚ) : ℝ) + Real.sqrt 2 * mode (root m j) at h
  simpa [mode_root, Fin.ext_iff] using h

omit [MetersLaw] in
private theorem single (m j) (w : 𝓒) (hw : ‖w‖ ≤ Real.exp (-(Ex.g / 2))) :
    ∃ x ∈ kit, ∀ l, hit l x = cre (w * tap l (root m j)) := by
  classical
  refine ⟨fun i => if i = root m j then star w else 0, ⟨fun i => ?_, fun i hi => ?_⟩, fun l => ?_⟩
  · beta_reduce
    split
    · rwa [norm_star]
    · simpa only [norm_zero] using (Real.exp_pos _).le
  · exact ite_eq_right (fun e => hi (congrArg Prod.snd e))
  · refine congrArg cre ?_
    simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

/-- Hit one coordinate, leaving only higher transverse orders unspecified. -/
private theorem column (t : ObsKey degree) :
    ∃ x ∈ kit, ∀ l : ObsKey degree, l.mode ≤ t.mode →
      hit l x = if l = t then 1 else 0 := by
  let m := (⟨t.mode, Nat.lt_succ_of_le t.mode_le⟩ : Fin (degree + 2))
  let k j := freq (root m j)
  obtain ⟨w, bw, hw⟩ := vandermonde_scaled t.k ((Nat.le_add_left ..).trans t.le)
    (fun j => Complex.I * k j) (fun _ _ h =>
      distinct m (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h))) (Ex.g / 2)
    (fun j => amplitude (root m j) * probeDiag m (fixed (k j)))
    (fun j => by rw [norm_mul, norm_amp, norm_probeDiag, mul_one])
    (if t.i = 1 then -cI else 1) (by split <;> simp)
  choose x bx hx using fun j => single m j _ (bw j)
  refine ⟨∑ j, x j, disk.sum (fun j _ => bx j), fun l hl => ?_⟩
  rw [map_sum]
  simp_rw [hx, tap, mode_root, ← map_sum]
  rcases hl.lt_or_eq with h | h
  · simp only [probeSym_tri l (show l.mode < (m.val : ℤ).natAbs by simpa using h),
      mul_zero, Finset.sum_const_zero, map_zero]
    exact (ite_eq_right (ne_of_apply_ne _ h.ne)).symm
  -- Diagonal block: the power matrix, scaled columnwise, times a row phase.
  let φ : 𝓒 := if l.i = 1 then cI else 1
  have step j :
      amplitude (root m j) * probeSym l m.val (fixed (k j)) =
        amplitude (root m j) * probeDiag m (fixed (k j)) *
          fixed (Complex.I * k j) ^ l.k * φ := by
    rw [show m.val = l.mode from h.symm, probeSym_diag, fixed_mul, ofReal_fixed,
      ← mul_assoc, ← mul_assoc]
    rfl
  unfold k at step hw
  simp_rw [step, ← mul_assoc (w _) _ φ, ← Finset.sum_mul,
    hw l.k ((Nat.le_add_left ..).trans l.le)]
  split
  · exact lane_phase l t h ‹_›
  · rw [zero_mul, map_zero]
    exact (ite_eq_right (ne_of_apply_ne _ (Ne.symm ‹_›))).symm

/-- A bounded right inverse for the beat response. -/
private theorem invert :
    ∃ c : ObsKey degree → trios.Idx → 𝓒, (∀ k, c k ∈ kit) ∧
      ∀ y : Command degree, ∀ l, trios.cross l (∑ k, y k • c k) = y l := by
  choose c bc hc using triangular disk hit ObsKey.mode hit_bound column
  refine ⟨c, bc, fun y l => ?_⟩
  simp only [cross, map_sum, map_smul, hc, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Matrix

/-! ## Time signals -/

open scoped Pointwise
variable {w : Width}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {s : Set E}

section
omit [Capacity]

private def reF (f : TrigonometricField timeTile) := (2 : 𝓒)⁻¹ • (f + star f)

private theorem reF_slow {f : TrigonometricField timeTile} (hf : Slow w f) : Slow w (reF f) :=
  (hf.add hf.star).smul _

private theorem reF_apply (f : TrigonometricField timeTile) (t : 𝓡) :
    reF f t = (cre (f t) : 𝓒) := by
  rw [reF, TrigonometricField.smul_apply, TrigonometricField.add_apply,
    TrigonometricField.star_apply, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : 𝓒) ≠ 0), two_mul]
  apply cext
  · rw [map_add, map_add, cre_ofReal, cre_star]
  · rw [map_add, map_add, cim_star, cim_ofReal, add_neg_cancel, add_zero]

private theorem reF_rig {f : E → TrigonometricField timeTile} (hf : RigOn f s) :
    RigOn (fun x => reF (f x)) s :=
  (RigOn.const (2 : 𝓒)⁻¹).smul (hf.add hf.star)

end

variable {c : ObsKey degree → trios.Idx → 𝓒}

/-- Time signal encoding a partner chosen by the command q. -/
private def partner (c : ObsKey degree → trios.Idx → 𝓒) (q : Goal) : Partner trios :=
  fun i => ∑ k, c k i • reF (emissionTimescale • q k)

private theorem rig_partner {q : E → Goal} (rq : RigOn q s) (c) :
    RigOn (fun x => partner c (q x)) s := by
  refine RigOn.pi fun i =>
    RigOn.sum (f := fun k x => c k i • reF (emissionTimescale • q x k)) _ fun k _ => ?_
  exact (RigOn.const (c k i)).smul (reF_rig ((RigOn.const emissionTimescale).smul (rq.apply k)))

private theorem partner_apply (q : Goal) (t) (i) :
    partner c q i t = (∑ k, (emissionTimescale * cre (q k t)) • c k) i := by
  rw [partner, TrigonometricField.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TrigonometricField.smul_apply, reF_apply, TrigonometricField.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm, Pi.smul_apply, Algebra.smul_def]

private theorem bound_partner (hc : ∀ k, c k ∈ kit) (q : Goal) (t) (i)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ l, ‖emissionTimescale * cre (q l t)‖ ≤ r) :
    ‖partner c q i t‖ ≤ Real.exp (-(Ex.g / 2)) * r := by
  rw [partner_apply, Finset.sum_apply]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun k _ => ?_)
  rw [Pi.smul_apply, norm_smul, mul_comm]
  exact mul_le_mul ((hc k).1 i) (h k) (norm_nonneg _) (Real.exp_pos _).le

private theorem price (q : Goal) (l t) :
    ‖emissionTimescale * cre (q l t)‖ ≤ ‖emissionTimescale‖ * ‖q‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_cre_le _).trans ((TrigonometricField.norm_apply_le _ _).trans
    (norm_le_pi_norm q l))) (norm_nonneg _)

private theorem partner_mem (hc : ∀ k, c k ∈ kit) {q} (hq : q ∈ goalBox w) :
    partner c q ∈ trios.partnerBox w := by
  refine ⟨(pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    (fun i => TrigonometricField.norm_le fun t _ => ?_), ?_, ?_⟩
  · refine (bound_partner hc q t i (by positivity) (price q · t)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq.1 (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [norm_cpowN, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    exact (by unfold Ex.T; ring : _ = _).le
  · exact fun i => (slow_disk w).sum
      (fun k _ => (reF_slow ((hq.2 k).smul_real emissionTimescale)).smul _)
  · intro i hi
    simp [partner, fun k => (hc k).2 i hi]

private theorem small (hc : ∀ k, c k ∈ kit)
    (p d : Goal) (h : ‖emissionTimescale‖ * ‖d‖ ≤ Real.exp (-0.7 * Ex.g)) :
    PartnerSmall (partner c (p + d)) p := by
  intro t _ r hr hp i
  refine bound_partner hc _ _ _ ((Real.exp_pos _).le.trans hr) fun l => ?_
  rw [Pi.add_apply, TrigonometricField.add_apply, map_add, mul_add]
  exact um_add (hp l) ((price _ _ _).trans (h.trans hr))

/-! ## Correction -/

private def correction (q y : Goal) : Goal :=
  fun l => Time.ramp (-emissionTimescale / 2) * reF (q l - y l)

private theorem rig_correction {f g : E → Goal} (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun x => correction (f x) (g x)) s :=
  RigOn.pi fun l => (RigOn.const (Time.ramp (-emissionTimescale / 2))).mul
    (reF_rig ((hf.apply l).sub (hg.apply l)))

private theorem correction_apply (q y : Goal) (l) (t) :
    correction q y l t =
      Time.ramp (-emissionTimescale / 2) t * (↑(cre (q l t) - cre (y l t)) : 𝓒) := by
  rw [correction, TrigonometricField.mul_apply, reF_apply, TrigonometricField.sub_apply, map_sub]

private def shrink := cpowN (-(0.701 * Ex.g))

omit [Capacity] in
private theorem norm_shrink : ‖shrink‖ < 1 := by
  rw [shrink, norm_cpowN, Real.exp_lt_one_iff]
  norm_num [Ex.g]

private theorem shrink_mem {d : Goal} :
    d ∈ shrink • goalBox w ↔
      ‖emissionTimescale‖ * ‖d‖ ≤ Real.exp (-0.7 * Ex.g) ∧ ∀ l, Slow w (d l) := by
  rw [mem_smul_set_iff_inv_smul_mem₀ (show shrink ≠ 0 from (cpowN_pos _).ne'),
    goalBox, mem_ofPred]
  apply and_congr
  · rw [norm_smul, norm_inv, shrink, emissionTimescale, norm_cpowN, norm_cpowN,
      inv_mul_le_iff₀ (Real.exp_pos _), ← le_inv_mul_iff₀ (Real.exp_pos (Ex.T)),
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    have h : -(0.701 * Ex.g) + (0.001 * Ex.g - 1) = -Ex.T + -0.7 * Ex.g := by
      unfold Ex.T; ring
    rw [h]
  · refine ⟨fun h l => ?_, fun h l => (h l).smul_real _⟩
    have := (h l).smul_real shrink
    rwa [Pi.smul_apply, shrink, smul_inv_smul₀ (cpowN_pos _).ne'] at this

private theorem correction_mem {q y : Goal} (hq : q ∈ goalBox w)
    (slow : ∀ l, Slow w (y l))
    (approx : ∀ l t, t ∈ timeTile.dom → -emissionTimescale ≤ t →
      ‖emissionTimescale * cre (y l t) - emissionTimescale * cre (q l t)‖ ≤ Real.exp (-0.7 * Ex.g)) :
    correction q y ∈ shrink • goalBox w := by
  rw [shrink_mem]
  constructor
  · rw [← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun l => ?_)
    refine TrigonometricField.norm_le fun t ht => ?_
    rw [Pi.smul_apply, TrigonometricField.smul_apply, norm_smul, correction_apply]
    rcases le_total t (-emissionTimescale) with h | h
    · have ht' : t ≤ -emissionTimescale / 2 - emissionTimescale / 4 := h.trans
        (by linarith only [show 0 < emissionTimescale from cpowN_pos _])
      rw [Time.ramp_zero ht ht', zero_mul, norm_zero, mul_zero]
      exact (Real.exp_pos _).le
    · rw [norm_mul, norm_algebraMap', norm_sub_rev, mul_left_comm, ← norm_mul, mul_sub]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((TrigonometricField.norm_apply_le _ _).trans (Time.norm_ramp _))).trans (approx l t ht h)
  · intro l
    exact (Slow.of_macro w (Time.rate_ramp (-emissionTimescale / 2))).mul
      (reF_slow ((hq.2 l).sub (slow l)))

/-- Solve for partner controls achieving a prescribed observation.

For each parameter `x ∈ s`, the goal `p x` specifies a desired observation.
Given a response `obs` (depending on `x` and the partner signal), rigid and
approximated by the primary/partner beats, we choose partner controls to attain
the goal exactly in real part. Here the approximation need only hold after
time `-T`, and we ask to meet the goal after `-T/2`.

This also preserves narrow width when possible, and gives a pointwise size
estimate (`PartnerSmall`) useful when the goal is tiny at some times.
-/
public theorem solve [IsUltrametricDist E] [Meters] [MetersLaw]
    (w : Width) (s : Set E) (p : E → Goal)
    (goal : MapsTo p s (goalBox w))
    (rig_p : RigOn p s)
    (obs : E × Partner trios → Goal)
    (rig : RigOn obs (s ×ˢ trios.partnerBox w))
    (rate : ∀ x ∈ s ×ˢ trios.partnerBox w, ∀ l, Slow w (obs x l))
    (approx : ∀ x ∈ s ×ˢ trios.partnerBox w, ∀ l t, t ∈ timeTile.dom → -emissionTimescale ≤ t →
      ‖emissionTimescale * cre (obs x l t) - trios.cross l
        (fun i => x.2 i t)‖ ≤ Real.exp (-0.7 * Ex.g)) :
    ∃ f, RigOn f s ∧ MapsTo f s (trios.partnerBox w) ∧ ∀ x ∈ s,
      (∀ l, ∀ t ∈ timeTile.dom, -emissionTimescale / 2 ≤ t → cre (obs (x, f x) l t) = cre (p x l t)) ∧
      PartnerSmall (f x) (p x) ∧
      (p x ∈ goalBox .narrow →
        (∀ b ∈ trios.partnerBox .narrow, ∀ l, Slow .narrow (obs (x, b) l)) →
        f x ∈ trios.partnerBox .narrow) := by
  obtain ⟨c, bc, hc⟩ := invert
  let F (x : E) (d : Goal) := correction (p x + d) (obs (x, partner c (p x + d)))
  have b := goal_box w
  have r : RigOn (Function.uncurry F) (s ×ˢ goalBox w) := by
    have h : RigOn (fun x => p x.1 + x.2) (s ×ˢ goalBox w) :=
      (rig_p.comp RigOn.id.fst (fun _ hx => hx.1)).add RigOn.id.snd
    exact rig_correction h (rig.comp (RigOn.id.fst.prodMk (rig_partner h c))
      (fun _ hx => ⟨hx.1, partner_mem bc (b.add (goal hx.1) hx.2)⟩))
  have err x (hx : x ∈ s) q (hq : q ∈ goalBox w) l t (ht : t ∈ timeTile.dom)
      (ht' : -emissionTimescale ≤ t) :
      ‖emissionTimescale * cre (obs (x, partner c q) l t) -
        emissionTimescale * cre (q l t)‖ ≤ Real.exp (-0.7 * Ex.g) := by
    have h := approx (x, partner c q) ⟨hx, partner_mem bc hq⟩ l t ht ht'
    simp only [partner_apply] at h
    rwa [hc (fun k => emissionTimescale * cre (q k t))] at h
  -- Solve d = F x d (q = p x + d), obtaining partners rigid in x.
  obtain ⟨d, rd, hd⟩ := b.solve' F r norm_shrink (fun x hx d hd =>
    let h := b.add (goal hx) hd
    correction_mem h (rate (x, _) ⟨hx, partner_mem bc h⟩) (err x hx _ h))
  refine ⟨_, rig_partner (rig_p.add rd) c,
    fun x hx => partner_mem bc (b.add (goal hx)
      (b.smul_subset norm_shrink.le (hd x hx).1)),
    fun x hx => ⟨?_, small bc (p x) (d x) (shrink_mem.mp (hd x hx).1).1, ?_⟩⟩
  · -- Where the ramp equals 1 we get exact targeting by the fixed point identity.
    intro l t ht ht'
    have h := congrArg (fun y : Goal => cre (y l t)) (hd x hx).2.1
    dsimp only [F] at h
    rw [correction_apply, Time.ramp_one ht ht', one_mul, cre_ofReal, Pi.add_apply,
      TrigonometricField.add_apply, map_add, sub_eq_iff_eq_add', add_left_inj] at h
    exact h.symm
  · -- Preserve narrow width by iterate convergence.
    intro px narrow
    have b' := goal_box .narrow
    have m : MapsTo (F x) (goalBox .narrow) (goalBox .narrow) := by
      intro y hy
      have h := b'.add px hy
      exact b'.smul_subset norm_shrink.le (correction_mem h
        (narrow _ (partner_mem bc h)) (err x hx _ (goalBox_narrow _ h)))
    exact partner_mem bc (b'.add px (b'.isClosed.mem_of_tendsto ((hd x hx).2.2 _ b.zero)
      (Filter.Eventually.of_forall fun n => m.iterate n b'.zero)))

end HarmonicTransfer.RetargetLaw

end

end OAI.MathematicalPhysics.NavierStokes
