module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Prism.Design
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Central

/-!
# Focus schedule: geometry and budgets

Choose the designs, compute heat targets, budget for noise during
connectors and for the background motion, and give the combinatorial
criterion for success (`schedule`). Planning the actual schedule
and realizing all visits is in Layout.

## Focusing designs

Each focus case gets its own perturbed axis and covector. The design
connects to a particular maneuver realizing a squeeze along that axis
and expansion along that covector; it also supplies the curvature in
the covector when viewed in the unsqueezed frame.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture.Prism

open AsymptoticField StableCascade TwoRegionControl Set Metric Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale] [p : Params]

section
open MaterialKernel.Dwell

variable (c k : Case)

/-! ## Axis and covector -/

def code : Case ↪ ℕ := (Finite.equivFin Case).toEmbedding.trans Fin.valEmbedding

def bias := η * code c

def axis := c.X + bias c • asymptoticUnitVec 2
def ray := c.ξ - bias c • asymptoticUnitVec 1

lemma axis_normal : axis c 1 = 1 := by
  simp [axis, asymptoticUnitVec]; rfl

lemma ray_vertical : ray c 2 = 1 := by
  simp [ray, asymptoticUnitVec]; rfl

lemma axis_close : ‖axis c - c.X‖ ≤ ‖η‖ := by
  rw [axis, add_sub_cancel_left, bias]
  trop [AsymptoticField.norm_asymptoticUnitVec (2 : Fin 3)]

lemma ray_close : ‖ray c - c.ξ‖ ≤ ‖η‖ := by
  rw [norm_sub_rev, ray, sub_sub_cancel, bias]
  trop [AsymptoticField.norm_asymptoticUnitVec (1 : Fin 3)]

lemma pair : ray c ⬝ᵥ axis k = c.ξ ⬝ᵥ k.X + η * (code k - code c : 𝓡) := by
  rw [ray, sub_dotProduct, smul_dotProduct, asymptoticUnitVec, single_dotProduct, axis_normal,
    axis, dotProduct_add, dotProduct_smul, asymptoticUnitVec,
      dotProduct_single, show c.ξ 2 = 1 from rfl]
  simp [bias, mul_add, sub_eq_add_neg, add_assoc]

lemma orthog : ray c ⬝ᵥ axis c = 0 := by
  rw [pair, sub_self, mul_zero, add_zero]
  simp [dotProduct, Fin.sum_univ_succ, Case.ξ, Case.X, direction, freq]

omit p in
private lemma integral_dot : ∃ z : ℤ, c.ξ ⬝ᵥ k.X = z := by
  let s : ℤ := if k.side = 2 then -1 else k.side.val
  have hs : slope k.side = (s : 𝓡) := by unfold MaterialKernel.Dwell.slope s; split <;> simp
  refine ⟨c.node.val * s + (c.node.val : ℤ) ^ 6 +
    -(k.node.val * s + (k.node.val : ℤ) ^ 6), ?_⟩
  simp [dotProduct, Fin.sum_univ_succ, Case.ξ, Case.X, direction, freq, hs, add_assoc]

variable [FarApart]

lemma separate_pair (ne : c ≠ k) : ‖η‖ ≤ ‖ray c ⬝ᵥ axis k‖ := by
  obtain ⟨z, hz⟩ := integral_dot c k
  have n : (code k - code c : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast code.injective.ne (Ne.symm ne))
  have h : ‖((code k - code c : ℤ) : 𝓡)‖ = 1 := norm_intCast_col n
  push_cast at h
  rw [pair, hz]
  by_cases z0 : z = 0
  · rw [z0, Int.cast_zero, zero_add]
    trop [h]
  · trop [h, show ‖(z : 𝓡)‖ = 1 from norm_intCast_col z0]

lemma norm_axis : ‖axis c‖ = 1 := by trop [axis_close c, c.norm_X]

lemma norm_ray : ‖ray c‖ ≤ 1 := by trop [ray_close c, c.norm_ξ]

/-! ## Bridges via shears -/

section
omit p [FarApart]

instance : Mul Bridge := ⟨fun r s =>
  { B := fun t => r.B t * s.B t
    b0 := by rw [r.b0, s.b0, mul_one]
    det := fun t => by rw [Matrix.det_mul, r.det, s.det, mul_one]
    reg := r.reg.matMul s.reg
    jet := fun t => ((r.jet t).matMul (s.jet t)).mono (one_mul _).le }⟩

lemma Bridge.mul_B (r s : Bridge) (t) : (r * s).B t = r.B t * s.B t := rfl

def shear (i j : Fin 3) (a : 𝓡) (ha : ‖a‖ ≤ 1) (ne : i ≠ j := by decide) : Bridge where
  B t := 1 + cstep t • Matrix.single i j a
  b0 := by simp
  det t := by
    rw [Matrix.smul_single]
    exact Matrix.det_transvection_of_ne i j ne _
  reg := (RegularOn.const 1).add (regular_cstep.smul (.const _))
  jet t := by
    have h : ‖Matrix.single i j a‖ ≤ 1 := by
      refine (Matrix.norm_le_iff zero_le_one).mpr fun i' j' => ?_
      rw [Matrix.single_apply]
      split <;> simp [ha]
    rw [← um_box_eq]
    exact ((JetBound.const 1).add ((cjet_cstep t).smul (.const _))).mono (by trop [h])

lemma shear_one (i j a ha ne) : (shear i j a ha ne).B 1 = Matrix.transvection i j a := by
  simp [shear, Matrix.transvection]

lemma transvection_action (i j : Fin 3) (a : 𝓡) (v : AsymptoticVector3) (l : Fin 3) :
    (Matrix.transvection i j a *ᵥ v) l = v l + if l = i then a * v j else 0 := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  simp [Function.update_apply]

end

/-! ## Focusing bridge -/

def focus : Design where
  toBridge :=
    shear 2 0 1 (by simp) *
    shear 1 2 1 (by simp) *
    shear 0 1 (1 - axis c 0) (by trop [norm_le_pi_norm (axis c) 0, norm_axis c]) *
    shear 2 1 (ray c 1 - 1) (by trop [norm_le_pi_norm (ray c) 1, norm_ray c]) *
    shear 2 0 (ray c 0) ((norm_le_pi_norm _ _).trans (norm_ray c))
  h := c.h
  norm_h := c.norm_h
  s := ε
  squeeze := ⟨le_rfl, ε_le_one⟩

private lemma pose (x : AsymptoticVector3) :
    (focus c).B 1 *ᵥ x =
      ![x 0 + (1 - axis c 0) * x 1, ray c ⬝ᵥ x,
        ray c ⬝ᵥ x + x 0 - axis c 0 * x 1] := by
  simp only [focus, Bridge.mul_B, shear_one, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
    simp [-Matrix.mulVec_mulVec, transvection_action, dotProduct, Fin.sum_univ_succ,
      ray_vertical] <;> ring

lemma aim : (focus c).B 1 *ᵥ axis c = asymptoticUnitVec 0 := by
  rw [pose, orthog, axis_normal]
  ext i; fin_cases i <;> simp [asymptoticUnitVec]

lemma readout (x) : ((focus c).B 1 *ᵥ x) 1 = ray c ⬝ᵥ x := by rw [pose]; rfl

lemma short : (focus c).map *ᵥ axis c = ε • asymptoticUnitVec 0 := by
  rw [Design.map, ← Matrix.mulVec_mulVec, aim, diagonal_act, inv_inv]
  change ![ε * _, ε⁻¹ * _, _] = _
  ext i; fin_cases i <;> simp [asymptoticUnitVec]

lemma long_pair (ne : c ≠ k) : 1 ≤ ‖(focus c).map *ᵥ axis k‖ := by
  refine le_trans ?_ (norm_le_pi_norm _ 1)
  rw [Design.map, ← Matrix.mulVec_mulVec, diagonal_act]
  change 1 ≤ ‖ε⁻¹ * ((focus c).B 1 *ᵥ axis k) 1‖
  rw [readout]
  trop [separate_pair c k ne]

omit [FarApart] in
private lemma rankOne {A : AsymptoticMatrix3} {u v : AsymptoticVector3}
    (h : ∀ i, ‖ε • (A *ᵥ asymptoticUnitVec i) - v i • u‖ ≤ ‖η‖) :
    ‖ε • A - Matrix.vecMulVec u v‖ ≤ ‖η‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg η)).mpr fun i j => ?_
  have l := (norm_le_pi_norm _ i).trans (h j)
  rw [asymptoticUnitVec, Matrix.mulVec_single_one] at l
  change ‖ε * A i j - u i * v j‖ ≤ _
  rw [mul_comm (u i)]
  exact l

lemma long : ‖ε • (focus c).map - Matrix.vecMulVec (asymptoticUnitVec 1) c.ξ‖ ≤ ‖η‖ := by
  apply rankOne
  intro i
  let z := (focus c).B 1 *ᵥ asymptoticUnitVec i
  have zn j : ‖z j‖ ≤ 1 :=
    (norm_le_pi_norm _ _).trans
      (by unfold z; trop [(focus c).norm_B 1, AsymptoticField.norm_asymptoticUnitVec i])
  have r : z 1 = ray c i := (readout c _).trans (by simp [asymptoticUnitVec])
  rw [Design.map, ← Matrix.mulVec_mulVec, diagonal_act, inv_inv]
  change ‖ε • ![ε * z 0, ε⁻¹ * z 1, z 2] - _‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg η)).mpr fun j => ?_
  fin_cases j <;> simp [asymptoticUnitVec, ε_pos.ne']
  · trop [zn 0]
  · rw [r]; simpa using (norm_le_pi_norm (ray c - c.ξ) i).trans (ray_close c)
  · trop [zn 2]

lemma edge : ‖ε • (focus c).map⁻¹ - Matrix.vecMulVec c.X (asymptoticUnitVec 0)‖ ≤ ‖η‖ := by
  apply rankOne
  intro i
  rcases eq_or_ne i 0 with rfl | n
  · rw [← Matrix.mulVec_smul, ← short c, inv_mulVec _ (SL.unit (focus c).det_map),
      show asymptoticUnitVec 0 (0 : Fin 3) = 1 from rfl, one_smul]
    exact axis_close c
  · rw [show asymptoticUnitVec 0 i = 0 by simp [asymptoticUnitVec, n], zero_smul, sub_zero,
      Design.map, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec]
    change ‖ε • ((focus c).B 1)⁻¹.mulVec ((diagonal ε⁻¹)⁻¹ *ᵥ asymptoticUnitVec i)‖ ≤ _
    rw [diagonal_inv (inv_ne_zero ε_pos.ne'), inv_inv]
    have h : ‖diagonal ε *ᵥ asymptoticUnitVec i‖ ≤ 1 := by
      rw [diagonal_act, show asymptoticUnitVec i 0 =
        0 by simp [asymptoticUnitVec, Ne.symm n], mul_zero]
      have k (j : Fin 3) := (norm_le_pi_norm (asymptoticUnitVec i) j).trans
        (AsymptoticField.norm_asymptoticUnitVec i).le
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      fin_cases j
      · exact show ‖(0 : 𝓡)‖ ≤ 1 by simp
      · exact show ‖ε * asymptoticUnitVec i 1‖ ≤ 1 by trop [k 1]
      · exact k 2
    trop [h, (focus c).norm_B_inv 1]

lemma signal (v) :
    ray c ⬝ᵥ ((focus c).memory v *ᵥ axis c) = c.h * (ray c ⬝ᵥ v) := by
  rw [← readout, Design.memory_eq,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_inv _ (SL.unit ((focus c).det 1)), aim,
    asymptoticUnitVec, Matrix.mulVec_single_one]
  exact (lag_entry _ _).trans (congrArg (c.h * ·) (readout c v))

end

/-!
## Heating

Six ordinary dwells with independent heat increments, interleaved
with groups of focus visits, so that entering these groups the
cumulative heats will affinely span.
-/

section

def heat (A : AsymptoticMatrix3) := A⁻¹ * (A⁻¹)ᵀ

/-! ## Heat designs -/

def wheel : Fin 6 ≃ (Fin 3 × Bool) := Classical.choice (Fintype.card_eq.mp (by simp))

def sign (b : Bool) : 𝓡 := if b then 1 else -1
def nextAxis (i : Fin 3) := i + 1

omit [Scale] p in
lemma different (i) : i ≠ nextAxis i := by fin_cases i <;> decide

omit p in
lemma sign_norm (b) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

omit p in
lemma sign_square (b) : sign b * sign b = 1 := by cases b <;> simp [sign]
variable [FarApart]

def flat (b : Bridge) : Design where
  toBridge := b
  h := 0
  norm_h := by simp
  s := 1
  squeeze := ⟨ε_le_one, le_rfl⟩

def warm (i : Fin 3) (b : Bool) : Bridge :=
  shear i (nextAxis i) (- sign b) (by rw [norm_neg, sign_norm]) (different i)

def lamp (k : Fin 6) := warm (wheel k).1 (wheel k).2
def idle : Bridge := shear 0 1 0 (by simp)

lemma flat_map (b) : (flat b).map = b.B 1 := by
  change diagonal (1 : 𝓡)⁻¹ * b.B 1 = _
  rw [inv_one, diagonal_one, one_mul]

lemma flat_norm (b) : ‖(flat b).map‖ ≤ 1 := by
  rw [flat_map]; exact (b.jet 1).norm

lemma flat_inv (b) : ‖(flat b).map⁻¹‖ ≤ 1 :=
  SL.inv_norm (flat b).det_map (flat_norm b)

lemma idle_final (x) : (flat idle).Y 1 x = x := by
  rw [Design.Y, maneuver, Design.D_one]
  simp [flat, idle, shear_one, diagonal_one, Matrix.transvection]

lemma warm_heat (i b) :
    heat (flat (warm i b)).map =
      1 + Matrix.single (nextAxis i) i (sign b) +
        (Matrix.single i (nextAxis i) (sign b) + Matrix.single i i 1) := by
  rw [heat, flat_map, warm, shear_one]
  have e : (Matrix.transvection i (nextAxis i) (-(sign b)))⁻¹ =
      Matrix.transvection i (nextAxis i) (sign b) :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.transvection_mul_transvection_same _ _ (different i), add_neg_cancel]
      simp [Matrix.transvection])
  rw [e, Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_single, add_mul, one_mul, mul_add, mul_one,
    Matrix.single_mul_single_same, sign_square]

def duration : 𝓡 := 0.001

omit p [FarApart] in
lemma duration_norm : ‖duration‖ = 1 := by norm_num [duration]

def target : Fin 7 → AsymptoticMatrix3 :=
  Fin.induction 0 fun k g => g + duration • heat (flat (lamp k)).map

lemma target_zero : target 0 = 0 := by simp [target]

lemma target_succ (k : Fin 6) :
    target k.succ = target k.castSucc + duration • heat (flat (lamp k)).map := by simp [target]

lemma norm_target (k) : ‖target k‖ ≤ 1 := by
  induction k using Fin.induction with
  | zero => rw [target_zero, norm_zero]; exact zero_le_one
  | succ k ih =>
    rw [target_succ, heat]
    trop [ih, duration_norm, flat_inv (lamp k)]

/-! ## Spanning -/

section Form
omit p [FarApart]

variable (T : AsymptoticMatrix3)

def read : AsymptoticMatrix3 →ₗ[𝓡] 𝓡 where
  toFun A := ∑ i, ∑ j, A i j * T i j
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

lemma read_one : read T 1 = T 0 0 + T 1 1 + T 2 2 := by
  simp [read, Matrix.one_apply]
  simp [Fin.sum_univ_succ, add_assoc]

lemma read_single (i j s) : read T (Matrix.single i j s) = s * T i j := by
  simp [read, Matrix.single, ite_and, ite_mul]

lemma halves {x y : 𝓡} {R : ℝ} (p : ‖x + y‖ ≤ R) (m : ‖x - y‖ ≤ R) :
    ‖x‖ ≤ R ∧ ‖y‖ ≤ R := by
  have h : ‖x‖ ≤ R := by
    rw [show x = (x + y + (x - y)) / 2 by ring]
    trop [p, m]
  exact ⟨h, by trop [h, p]⟩

omit [Scale] in
lemma cases_edge (i j : Fin 3) : i = j ∨ j = nextAxis i ∨ i = nextAxis j := by
  fin_cases i <;> fin_cases j <;> decide

lemma recover {R : ℝ} (r0 : 0 ≤ R) (ht : ∀ i j, j < i → T i j = 0)
    (diag : ∀ i, ‖read T 1 + T i i‖ ≤ R)
    (sym : ∀ i, ‖T i (nextAxis i) + T (nextAxis i) i‖ ≤ R) : ‖T‖ ≤ R := by
  have tr : ‖read T 1‖ ≤ R := by
    rw [show read T 1 = ((read T 1 + T 0 0) + (read T 1 + T 1 1) + (read T 1 + T 2 2)) / 4 by
      rw [read_one]; ring]
    trop [diag 0, diag 1, diag 2]
  refine (Matrix.norm_le_iff r0).mpr fun i j => ?_
  rcases lt_trichotomy i j with l | rfl | l
  · have s : ‖T i j + T j i‖ ≤ R := by
      rcases cases_edge i j with e | rfl | rfl
      · exact (l.ne e).elim
      · exact sym _
      · rw [add_comm]; exact sym _
    simpa [ht _ _ l] using s
  · trop [diag i, tr]
  · rwa [ht _ _ l, norm_zero]

end Form

lemma span (r : 𝓡) (T : AsymptoticMatrix3) (ht : ∀ i j, j < i → T i j = 0) :
    ∃ k, ‖(r, T)‖ ≤ ‖r + read T (target k)‖ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖r + read T (target i)‖) Finset.univ_nonempty
  let R := ‖r + read T (target k)‖
  have obs i : ‖r + read T (target i)‖ ≤ R := hk i (Finset.mem_univ _)
  have inc (n : Fin 6) : ‖read T (heat (flat (lamp n)).map)‖ ≤ R := by
    have h := obs n.succ
    rw [target_succ, map_add, map_smul, ← add_assoc] at h
    trop [h, obs n.castSucc, duration_norm]
  have test (i : Fin 3) b :
      ‖read T 1 + T i i + sign b * (T i (nextAxis i) + T (nextAxis i) i)‖ ≤ R := by
    have h := inc (wheel.symm (i, b))
    rw [lamp, Equiv.apply_symm_apply, warm_heat, map_add, map_add, map_add,
      read_single, read_single, read_single] at h
    convert h using 2
    ring
  have pair (i) : ‖read T 1 + T i i‖ ≤ R ∧ ‖T i (nextAxis i) + T (nextAxis i) i‖ ≤ R :=
    halves (by simpa [sign] using test i true)
      (by simpa [sign, sub_eq_add_neg] using test i false)
  exact ⟨k, max_le (by simpa [target_zero] using obs 0)
    (recover T (norm_nonneg _) ht (fun i => (pair i).1) (fun i => (pair i).2))⟩

abbrev setup : MaterialKernel.Dwell.Setup where
  η := η
  positive := η_pos
  small := η_small
  axis := axis
  axis_close := axis_close
  axis_normal := axis_normal
  g := target
  norm_g := norm_target
  span := span
  B := Q 100
  B_one := by trop []

end

/-!
## Paying for background

Control cumulative heat and backgrounds, for inspection at any
fixed material label. On short connectors and low-stretch parts
of the outer legs we can pay much less than the global fee, so
that these really are short backgrounds for CO. High stretch
and shear are broad.
-/

open MaterialKernel.Dwell Relation

variable [FarApart] [Capacity]

structure Watch where
  scene : Scene
  r : Reel scene
  x : AsymptoticVector3
  hx : x ∈ a.domain

namespace Watch
variable (w : Watch)

abbrev A (t) := w.r.A t w.x
abbrev cum (t) := w.r.motion.cum t w.x
abbrev totals (t) := heat (w.A t)
abbrev bendAt (t) := pulled w.r.motion t w.x
abbrev Spot (c t) := Focus setup c w.r.motion t w.x
abbrev Bg (c) := Background setup c w.r.motion w.x
abbrev Back (c) := ReflTransGen (w.Bg c)

lemma ni : NearlyInternalOn w.totals times :=
  let j := w.r.ok.inv_joint.curve w.hx
  j.matMul j.transpose

lemma zero : w.cum TwoRegionControl.tDwell = 0 := by
  change intervalIntegral TwoRegionControl.tDwell TwoRegionControl.tDwell w.totals = _; simp

variable {s t : 𝓡}

/-- Heat increment sent through a target. -/
lemma add (hs : s ∈ times) (ht : t ∈ times) {g f : AsymptoticMatrix3} {M : ℝ}
    (h : ∀ z ∈ uIcc s t, ‖w.totals z - f‖ ≤ M)
    (fee : ‖t - s‖ * M ≤ ‖η‖)
    (enter : ‖w.cum s - g‖ ≤ ‖η‖) :
    ‖w.cum t - (g + (t - s) • f)‖ ≤ ‖η‖ := by
  have n := w.ni.mono (times_sub hs ht)
  have e : w.cum t - (g + (t - s) • f) =
      (w.cum s - g) + intervalIntegral s t (fun z => w.totals z - f) := by
    change intervalIntegral TwoRegionControl.tDwell t w.totals - _ =
      (intervalIntegral TwoRegionControl.tDwell s w.totals - g) + _
    rw [intervalIntegral_sub n (.const f), intervalIntegral_const,
      ← intervalIntegral_add_adjacent (w.ni.mono (times_sub dwell_mem_times hs)) n]
    abel
  rw [e]
  trop [enter, (norm_intervalIntegral_le (n.sub (.const f)) h).trans fee]

lemma hold (hs : s ∈ times) (ht : t ∈ times) {g} {M}
    (h : ∀ z ∈ uIcc s t, ‖w.totals z‖ ≤ M)
    (fee : ‖t - s‖ * M ≤ ‖η‖)
    (enter : ‖w.cum s - g‖ ≤ ‖η‖) :
    ‖w.cum t - g‖ ≤ ‖η‖ := by
  simpa only [smul_zero, add_zero] using
    w.add hs ht (f := 0) (by simpa only [sub_zero]) fee enter

abbrev K (t) := ‖w.scene.k t‖

lemma bounds (ht : t ∈ times) :
    1 ≤ w.K t ∧
    ‖w.A t‖ ≤ toll t * w.K t ∧
    ‖(w.A t)⁻¹‖ ≤ toll t ^ 2 * w.K t :=
  ⟨w.r.script.k_one ht,
    (w.r.ok.jac_shape ht).norm w.hx, (w.r.ok.inv_shape ht).norm w.hx⟩

lemma norm_totals (ht : t ∈ times) :
    ‖w.totals t‖ ≤ TwoRegionControl.e 195 ^ 20 * w.K t ^ 2 := by
  unfold totals heat
  trop [w.bounds ht]

lemma norm_cum (ht : t ∈ times) :
    ‖w.cum t‖ ≤ TwoRegionControl.e 195 ^ 20 * w.K t ^ 2 := by
  have sub := times_sub dwell_mem_times ht
  apply norm_intervalIntegral_le_short (w.ni.mono sub) (times_diff ht dwell_mem_times)
  intro z hz
  exact (w.norm_totals (sub hz)).trans (by trop [w.r.script.k_mono ht hz])

lemma bounded (ht : t ∈ times) {B} (fee : TwoRegionControl.e 195 ^ 30 * w.K t ^ 3 ≤ B) :
    BoundedBy w.r.motion B t w.x := by
  have h := w.bounds ht
  refine ⟨(w.bounds ht).2.1.trans (by trop [fee, h]),
    h.2.2.trans (by trop [fee, h]), fun v hv => ?_,
    (w.norm_cum ht).trans (by trop [fee, h])⟩
  change ‖(w.A t)⁻¹ * dirDerivWithin univ v (w.r.A t) w.x‖ ≤ _
  have j := ((w.r.ok.jac_shape ht).jet _ w.hx).dirDerivWithin_of_ball_subset (Real.exp_pos _)
    (um_box_eq.ge.trans (w.r.script.scout_disk ht)) v
  trop [fee, h, j.norm, hv, w.r.script.exp_κ ht]

def OpenRay (c t) := ‖ε‖ * ‖w.A t‖ ≤ ‖w.A t *ᵥ axis c‖

variable {c : Case}

lemma broad (hs : s ∈ times) (ht : t ∈ times) (st : s ≤ t)
    (h : ∀ z ∈ Icc s t, w.OpenRay c z) : w.Back c s t :=
  .single ⟨hs, ht, st, .inl fun z hz =>
    ⟨w.bounded (times_sub hs ht (Icc_subset_uIcc hz)) (by
      change _ ≤ Q 100
      trop [w.r.script.k_le (times_sub hs ht (Icc_subset_uIcc hz))]),
      h z hz⟩⟩

lemma brief (hs : s ∈ times) (ht : t ∈ times) (st : s ≤ t)
    (speed : ‖t - s‖ ≤ (TwoRegionControl.e 185)⁻¹)
    (h : ∀ z ∈ Icc s t, w.K z ≤ TwoRegionControl.e 195 ^ 10) :
    w.Back c s t :=
  .single ⟨hs, ht, st, .inr ⟨TwoRegionControl.e 195 ^ 100, by trop [], by trop [speed], fun z hz =>
    w.bounded (times_sub hs ht (Icc_subset_uIcc hz)) (by trop [h z hz])⟩⟩

private lemma deep (hs : s ∈ times) (ht : t ∈ times) (st : s ≤ t)
    (h : ∀ z ∈ Icc s t, TwoRegionControl.e 195 ^ 10 ≤ w.K z) : w.Back c s t :=
  w.broad hs ht st fun z hz =>
    le_trans (mul_le_of_le_one_left (norm_nonneg _) (by trop []))
      (w.r.broad_k (times_sub hs ht (Icc_subset_uIcc hz)) w.hx
        (by trop [h z hz]) (norm_axis c).le (axis_normal _))

lemma shear : w.Back c TwoRegionControl.tTurn TwoRegionControl.tDepart :=
  w.broad turn_mem_times (depart_times depart_left) turn_depart.le fun z hz =>
    le_trans (mul_le_of_le_one_left (norm_nonneg _) (by trop []))
      (w.r.broad hz w.hx (norm_axis c).le (axis_normal _))

lemma approach : w.Back c TwoRegionControl.tApproach TwoRegionControl.tDwell := by
  have n : NearlyInternalOn w.scene.toScript.k
    (uIcc TwoRegionControl.tDwell TwoRegionControl.tApproach) := by
    rw [uIcc_of_ge TwoRegionControl.approach_lt_dwell.le]
    exact w.r.script.ramps.down_ni.congr fun _ h => w.r.script.k_down h
  obtain ⟨s, hs, k, h⟩ := n.norm_hit (R := TwoRegionControl.e 195 ^ 10)
    (by rw [w.scene.toScript.k_middle (dwell_middle dwell_left)]; trop [])
    (by
      rw [w.r.script.k_down approach_left, w.r.script.ramps.down_start, w.r.script.norm_Q]
      trop [])
  rw [uIcc_of_ge TwoRegionControl.approach_lt_dwell.le] at hs
  rw [uIcc_of_ge hs.2] at h
  have a := approach_times hs
  refine (w.deep approach_mem_times a hs.1 ?_).trans
    (w.brief a dwell_mem_times hs.2 ?_ h)
  · intro z hz
    exact k.ge.trans (w.r.script.k_mono
      (approach_times ⟨hz.1, hz.2.trans hs.2⟩)
      (mem_uIcc.mpr (.inr ⟨hz.2, hs.2⟩)))
  · rw [← TwoRegionControl.norm_apTime, ← TwoRegionControl.dwell_sub_approach]
    exact AsymptoticField.norm_mono (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 _)

lemma depart : w.Back c TwoRegionControl.tDepart TwoRegionControl.tPack := by
  have n : NearlyInternalOn w.scene.toScript.k
    (uIcc TwoRegionControl.tDepart TwoRegionControl.tPack) := by
    rw [uIcc_of_le TwoRegionControl.depart_lt_pack.le]
    exact w.r.script.ramps.up_ni.congr fun _ h => w.r.script.k_up h
  obtain ⟨s, hs, k, h⟩ := n.norm_hit (R := TwoRegionControl.e 195 ^ 10)
    (by rw [w.r.script.k_up depart_left, w.r.script.ramps.up_start]; trop [])
    (by rw [w.r.script.k_up depart_right, w.r.script.ramps.up_finish, w.r.script.norm_Q]; trop [])
  rw [uIcc_of_le TwoRegionControl.depart_lt_pack.le] at hs
  rw [uIcc_of_le hs.1] at h
  have a := depart_times hs
  refine (w.brief (depart_times depart_left) a hs.1 ?_ h).trans
    (w.deep a pack_mem_times hs.2 ?_)
  · rw [← TwoRegionControl.norm_apTime, ← TwoRegionControl.pack_sub_depart]
    exact AsymptoticField.norm_mono (sub_nonneg.mpr hs.1) (sub_le_sub_right hs.2 _)
  · intro z hz
    exact k.ge.trans (w.r.script.k_mono
      (depart_times ⟨hs.1.trans hz.1, hz.2⟩)
      (mem_uIcc.mpr (.inl ⟨dwell_depart.le.trans hs.1, hz.1⟩)))

/-! ## Scheduling -/

def Hit (c : Case) (s t : 𝓡) : Prop :=
  ∃ l ∈ times, ∃ r ∈ times, r - l = ε ^ 3 ∧ (∀ z ∈ Icc l r, w.Spot c z) ∧
    w.Back c s l ∧ w.Back c r t

variable {w} {u : 𝓡}

lemma Hit.left (h : w.Hit c t u) (g : w.Back c s t) : w.Hit c s u := by
  obtain ⟨l, a, r, b, d, f, h, k⟩ := h
  exact ⟨l, a, r, b, d, f, g.trans h, k⟩

lemma Hit.right (h : w.Hit c s t) (g : w.Back c t u) : w.Hit c s u := by
  obtain ⟨l, a, r, b, d, f, h, k⟩ := h
  exact ⟨l, a, r, b, d, f, h, k.trans g⟩

lemma schedule (h : w.Hit c TwoRegionControl.tDwell TwoRegionControl.tTurn) :
    Schedule setup c w.r.motion w.x :=
  (h.left w.approach).right (w.shear.trans w.depart)

structure Shows (w : Watch) (s t : 𝓡) (S : Set Case) : Prop where
  hit {c : Case} : c ∈ S → w.Hit c s t
  back {c : Case} : c ∉ S → w.Back c s t

variable {S T : Set Case}

lemma Shows.blank (h : ∀ c, w.Back c s t) : w.Shows s t ∅ where
  hit hc := hc.elim
  back _ := h _

lemma Shows.union (h : w.Shows s t S) (k : w.Shows t u T) (d : Disjoint S T) :
    w.Shows s u (S ∪ T) where
  hit hc := by
    rcases hc with a | a
    · exact (h.hit a).right (k.back (disjoint_left.mp d a))
    · exact (k.hit a).left (h.back (disjoint_left.mp d.symm a))
  back hc := (h.back fun a => hc (.inl a)).trans (k.back fun a => hc (.inr a))

/-- A transition between target heats, covering a set of focus cases. -/
def Passage (w : Watch) (s t : 𝓡) (g k : AsymptoticMatrix3) (S : Set Case) :=
  ‖w.cum s - g‖ ≤ ‖η‖ → ‖w.cum t - k‖ ≤ ‖η‖ ∧ w.Shows s t S

variable {g k m : AsymptoticMatrix3}

lemma Passage.union (h : w.Passage s t g k S) (j : w.Passage t u k m T) (d : Disjoint S T) :
    w.Passage s u g m (S ∪ T) := by
  intro h0
  obtain ⟨h1, a⟩ := h h0
  obtain ⟨h2, b⟩ := j h1
  exact ⟨h2, a.union b d⟩

end Watch

/-- A subinterval in which to schedule visits. -/
def Range (s t : 𝓡) := Icc s t ⊆ Dwell.window

variable {s t : 𝓡}

omit [Capacity] [FarApart] p in
lemma Range.sub {u v} (h : Range s t) (l : s ≤ u) (r : v ≤ t) : Range u v :=
  (Icc_subset_Icc l r).trans h

omit [Capacity] [FarApart] in
lemma Range.times (h : Range s t) : Icc s t ⊆ SensingAperture.times :=
  h.trans (dwell_middle.trans middle_times)

lemma Watch.connector (w : Watch) (gap : t - s = TwoRegionControl.apTime) (range : Range s t) (g) :
    w.Passage s t g g ∅ := by
  intro h
  have st : s ≤ t := sub_nonneg.mp (gap.symm ▸ TwoRegionControl.apTime_pos.le)
  have a := range.times (left_mem_Icc.mpr st)
  have b := range.times (right_mem_Icc.mpr st)
  have k z (hz : z ∈ Icc s t) : w.K z = 1 := by
    rw [K, w.scene.toScript.k_middle (dwell_middle (range hz)), norm_one]
  refine ⟨w.hold a b (M := TwoRegionControl.e 195 ^ 20) ?_ (by rw [gap]; trop []) h,
    Shows.blank fun c => w.brief a b st (by rw [gap]; trop []) (fun z hz => by trop [k z hz])⟩
  rw [uIcc_of_le st]
  intro z hz
  simpa [k z hz] using w.norm_totals (range.times hz)

end StableCascade.SensingAperture.Prism

end

end OAI.MathematicalPhysics.NavierStokes
