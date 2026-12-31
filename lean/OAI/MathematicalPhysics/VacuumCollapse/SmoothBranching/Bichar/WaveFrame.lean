module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Phase transport between conformal frames

A `WaveFrame G H F` is a time-oriented linear conformal map between
sliced metrics. It transports spatial momentum by lifting to the wave
cone, applying covector transport, then restricting to the new slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix

structure WaveFrame (G H F : Mat 4 4) : Prop where
  source : Sliced G
  target : Sliced H
  conformal : ∃ c : ℝ, 0 < c ∧ pull H F = c • G
  positive : ∃ v : V 4, (Cone.ofSlice G).time v ∧ 0 < (F *ᵥ v) 0

namespace WaveFrame
open SmoothBranching.Extensions

def push (G F : Mat 4 4) (p : V 3) : V 3 :=
  sp ((F⁻¹)ᵀ *ᵥ wav G p)

def back (H F : Mat 4 4) (q : V 3) : V 3 :=
  sp (Fᵀ *ᵥ wav H q)

variable {G H F : Mat 4 4} {c : ℝ} (h : WaveFrame G H F)
include h

/-! ## Causal isomorphism -/

theorem det_ne : F.det ≠ 0 := by
  obtain ⟨_, hc, e⟩ := h.conformal
  exact (pull_det_ne_iff.mp (by rw [e]; exact (h.source.smul hc).det_ne)).2

theorem cone (hc : 0 < c) (e : pull H F = c • G) :
    (Cone.ofSlice H).pull F = (Cone.ofSlice G).scale c := by
  obtain ⟨u, hu, hp⟩ := h.positive
  refine (h.target.good.pull h.det_ne).eq_of_time (h.source.good.scale hc) e ?_ hu
  refine ⟨?_, hp⟩
  rw [← bil_pull, e, smul_bil]
  exact mul_neg_of_pos_of_neg hc hu.1

theorem time_iff (v : V 4) :
    (Cone.ofSlice H).time (F *ᵥ v) ↔ (Cone.ofSlice G).time v := by
  obtain ⟨_, hc, e⟩ := h.conformal
  rw [← Cone.pull_time, h.cone hc e, Cone.scale_time]

theorem causal_iff (v : V 4) :
    (Cone.ofSlice H).causal (F *ᵥ v) ↔ (Cone.ofSlice G).causal v := by
  obtain ⟨_, hc, e⟩ := h.conformal
  rw [← Cone.pull_causal _ h.det_ne, h.cone hc e, Cone.scale_causal _ hc]

theorem inverse : WaveFrame H G F⁻¹ := by
  obtain ⟨c, hc, e⟩ := h.conformal
  refine ⟨h.target, h.source, ⟨c⁻¹, inv_pos.mpr hc, ?_⟩, ?_⟩
  · apply smul_right_injective _ hc.ne'
    dsimp only
    rw [← smul_pull, ← e, pull_pull_inv H h.det_ne, smul_inv_smul₀ hc.ne']
  · obtain ⟨u, hu⟩ := h.source.good.exists_time
    exact ⟨F *ᵥ u, (h.time_iff _).mpr hu, by rw [inv_mulVec_mulVec₀ h.det_ne]; exact hu.2⟩

theorem oriented {v : V 4} (hv : bil G v v ≤ 0) (ht : 0 < v 0) :
    0 < (F *ᵥ v) 0 :=
  h.target.causal_pos
    ((h.causal_iff _).mpr (h.source.causal_iff.mpr ⟨hv, ht.le⟩))
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det_ne)
      fun e => ht.ne' (congrFun e 0))

theorem raise_cov (e : pull H F = c • G) (k : V 4) :
    H⁻¹ *ᵥ ((F⁻¹)ᵀ *ᵥ k) = c⁻¹ • (F *ᵥ (G⁻¹ *ᵥ k)) := by
  rw [← raise_pull H h.det_ne, mulVec_mulVec k, ← transpose_mul, mat_inv_mul h.det_ne,
    transpose_one, one_mulVec, e, mat_inv_real_smul, smul_mulVec, mulVec_smul]

theorem bil_cov (e : pull H F = c • G) (k l : V 4) :
    bil H⁻¹ ((F⁻¹)ᵀ *ᵥ k) ((F⁻¹)ᵀ *ᵥ l) = c⁻¹ * bil G⁻¹ k l := by
  rw [bil, h.raise_cov e, dotProduct_smul, transpose_mulVec_dot,
    inv_mulVec_mulVec₀ h.det_ne, smul_eq_mul, bil]

/-! ## Wave covectors -/

theorem map {k : V 4} (hk : Wav G k) : Wav H ((F⁻¹)ᵀ *ᵥ k) := by
  obtain ⟨_, hc, e⟩ := h.conformal
  have hv : bil G (-(G⁻¹ *ᵥ k)) (-(G⁻¹ *ᵥ k)) = 0 := by
    rw [bil_neg_neg, bil_raise h.source.isSymm h.source.det_ne, hk.null]
  have ht := h.oriented hv.le (neg_pos.mpr hk.neg)
  rw [mulVec_neg, Pi.neg_apply, neg_pos] at ht
  refine ⟨?_, ?_⟩
  · rw [h.bil_cov e, hk.null, mul_zero]
  · rw [h.raise_cov e]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hc) ht

theorem comap {l : V 4} (hl : Wav H l) : Wav G (Fᵀ *ᵥ l) := by
  have := h.inverse.map hl
  rwa [mat_inv_inv h.det_ne] at this

theorem wav_push (p : V 3) :
    wav H (push G F p) = (F⁻¹)ᵀ *ᵥ wav G p := by
  obtain rfl | hp := eq_or_ne p 0
  · rw [push, wav_zero, mulVec_zero, sp_zero, wav_zero]
  · exact ((h.map (wav_spec h.source hp)).eq h.target).symm

theorem wav_back (q : V 3) :
    wav G (back H F q) = Fᵀ *ᵥ wav H q := by
  have := h.inverse.wav_push q
  rwa [push, mat_inv_inv h.det_ne] at this

theorem raise_push (e : pull H F = c • G) (p : V 3) :
    H⁻¹ *ᵥ wav H (push G F p) = c⁻¹ • (F *ᵥ (G⁻¹ *ᵥ wav G p)) := by
  rw [h.wav_push, h.raise_cov e]

theorem back_push (p : V 3) : back H F (push G F p) = p := by
  rw [back, h.wav_push, mulVec_mulVec, ← transpose_mul, mat_inv_mul h.det_ne,
    transpose_one, one_mulVec, sp_wav]

theorem push_back (q : V 3) : push G F (back H F q) = q := by
  rw [push, h.wav_back, mulVec_mulVec, ← transpose_mul, mat_mul_inv h.det_ne,
    transpose_one, one_mulVec, sp_wav]

theorem push_ne {p : V 3} (hp : p ≠ 0) : push G F p ≠ 0 :=
  (h.map (wav_spec h.source hp)).sp_ne h.target

theorem back_ne {q : V 3} (hq : q ≠ 0) : back H F q ≠ 0 :=
  (h.comap (wav_spec h.target hq)).sp_ne h.source

omit h

theorem push_smul (G F : Mat 4 4) (p : V 3) {r : ℝ} (hr : 0 ≤ r) :
    push G F (r • p) = r • push G F p := by
  rw [push, push, wav_smul _ _ hr, mulVec_smul, sp_smul]

theorem back_smul (H F : Mat 4 4) (q : V 3) {r : ℝ} (hr : 0 ≤ r) :
    back H F (r • q) = r • back H F q := by
  rw [back, back, wav_smul _ _ hr, mulVec_smul, sp_smul]

include h

theorem tang_pos {p : V 3} (hp : p ≠ 0) : 0 < (F *ᵥ tang G p) 0 :=
  h.oriented (tang_null h.source hp).le zero_lt_one

theorem aff_push (e : pull H F = c • G) {p : V 3} (hp : p ≠ 0) :
    aff H (push G F p) = c⁻¹ * aff G p * (F *ᵥ tang G p) 0 := by
  rw [aff, h.raise_push e, raise_wav h.source hp, mulVec_smul, smul_smul, Pi.smul_apply,
    smul_eq_mul]

theorem tang_push {p : V 3} (hp : p ≠ 0) :
    F *ᵥ tang G p = ((F *ᵥ tang G p) 0) • tang H (push G F p) := by
  obtain ⟨_, hc, e⟩ := h.conformal
  apply smul_right_injective _ (mul_ne_zero (inv_ne_zero hc.ne') (aff_neg h.source hp).ne)
  dsimp only
  rw [smul_smul, ← h.aff_push e hp, ← raise_wav h.target (h.push_ne hp), h.raise_push e,
    raise_wav h.source hp, mulVec_smul, smul_smul]

/-! ## Regularity off zero -/

omit h
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {n : ℕ∞ω}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {g f : E → Mat 4 4} {p : E → V 3}

theorem cd_wave (hg : ContDiffAt ℝ n g x) (hp : ContDiffAt ℝ n p x)
    (hs : Sliced (g x)) (hne : p x ≠ 0) :
    ContDiffAt ℝ n (fun t => wav (g t) (p t)) x := by
  change ContDiffAt ℝ n ((fun z : Mat 4 4 × V 3 => wav z.1 z.2) ∘
    (fun t => (g t, p t))) x
  apply ContDiffAt.comp
  · exact cd_wav hs hne
  · exact hg.prodMk hp

theorem cd_push (hg : ContDiffAt ℝ n g x) (hf : ContDiffAt ℝ n f x)
    (hp : ContDiffAt ℝ n p x) (hs : Sliced (g x)) (hd : (f x).det ≠ 0) (hne : p x ≠ 0) :
    ContDiffAt ℝ n (fun t => push (g t) (f t) (p t)) x :=
  ((hf.matrix_inv hd).matrix_transpose.matrix_mulVec (cd_wave hg hp hs hne)).sp

theorem cd_back (hg : ContDiffAt ℝ n g x) (hf : ContDiffAt ℝ n f x)
    (hp : ContDiffAt ℝ n p x) (hs : Sliced (g x)) (hne : p x ≠ 0) :
    ContDiffAt ℝ n (fun t => back (g t) (f t) (p t)) x :=
  (hf.matrix_transpose.matrix_mulVec (cd_wave hg hp hs hne)).sp

/-! ## The Minkowski frame -/

theorem of_eta (hh : Sliced H) (hc : 0 < c) (e : pull H F = c • eta 4) (ht : 0 < F 0 0) :
    WaveFrame (eta 4) H F :=
  ⟨sliced_eta _, hh, ⟨_, hc, e⟩, _, Cone.minkowski_time_single_zero _,
    by rw [mulVec_single_one]; exact ht⟩

theorem wav_eta (p : V 3) : wav (eta 4) p = tx (rad p) p := by
  obtain rfl | hp := eq_or_ne p 0
  · rw [wav_zero, rad_zero, tx_zero_zero]
  have hw : Wav (eta 4) (tx (rad p) p) := by
    constructor
    · rw [inv_eta, bil_eta_tx, ← sq, rad_sq, neg_add_cancel]
    · rw [inv_eta, eta_mulVec_apply, ite_eq_left rfl, tx_zero]
      exact neg_neg_of_pos (rad_pos_iff.mpr hp)
  exact (hw.eq (sliced_eta _)).symm

end WaveFrame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
