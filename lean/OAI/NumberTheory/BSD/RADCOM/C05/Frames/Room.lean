module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Pleasant

/-!
# The finite-stage geometry

Basic facts about a `Room` — metric cone and orthogonal central factor.
And their preservation in refinement moves.
-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss

universe u v w

scoped notation:72 x:73 " ⬝ " y:73 => Room.dot _ x y


theorem cancel_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y * x) : x ≤ y := by
  by_contra! g
  exact not_lt_of_ge h (by rw [sq]; exact mul_lt_mul_of_pos_right g (hy.trans_lt g))

theorem ip_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x,y⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, sub_add_eq_add_sub]

namespace Room

variable {R : Room}

theorem nn (a : R.F) : 0 ≤ ‖a‖ := dist_nonneg

theorem dist_zero (a : R.F) : dist a 0 = ‖a‖ := rfl

@[simp] theorem norm_zero (R : Room) : ‖(0 : R.F)‖ = 0 := dist_self _

@[simp] theorem norm_eq_zero {a : R.F} : ‖a‖ = 0 ↔ a = 0 := dist_eq_zero

theorem tri (a b : R.F) : ‖a‖ ≤ dist a b + ‖b‖ := dist_triangle _ _ _

theorem dist_le (a b : R.F) : dist a b ≤ ‖a‖ + ‖b‖ :=
  dist_triangle_right a b 0

theorem self (a : R.F) : a ⬝ a = ‖a‖ ^ 2 := R.dot_self a

theorem symm (a b : R.F) : a ⬝ b = b ⬝ a := R.dot_symm a b

theorem sqdist (a b : R.F) :
    dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a ⬝ b) :=
  (R.dist_sq a b).trans (by rw [dot_self, dot_self]; rfl)

theorem formula (a b : R.F) :
    a ⬝ b = (‖a‖^2 + ‖b‖^2 - dist a b ^ 2) / 2 := by
  rw [sqdist]
  ring

@[simp] theorem zeroR (a : R.F) : a ⬝ (0 : R.F) = 0 := by
  rw [formula, norm_zero, dist_zero]
  ring

@[simp] theorem zeroL (a : R.F) : (0 : R.F) ⬝ a = 0 := by rw [symm, zeroR]

theorem ext {a b : R.F} (h : ∀ c, a ⬝ c = b ⬝ c) : a = b := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq]
  rw [← symm b a, ← h b, h a, symm a b]
  ring

theorem diff (a b c : R.F) : a ⬝ c - b ⬝ c ≤ dist a b * ‖c‖ := by
  simpa only [dist_zero, zeroR, sub_zero, add_zero] using R.cs4 a b c 0

theorem diffR (a b c : R.F) : a ⬝ b - a ⬝ c ≤ ‖a‖ * dist b c := by
  rw [symm a b, symm a c, mul_comm]
  exact diff ..

theorem cs (a b : R.F) : a ⬝ b ≤ ‖a‖ * ‖b‖ := by
  simpa only [dist_zero, zeroL, sub_zero] using diff a 0 b

theorem abs_diff (a b c : R.F) : |a ⬝ c - b ⬝ c| ≤ dist a b * ‖c‖ := by
  rw [abs_sub_le_iff]
  exact ⟨diff .., dist_comm b a ▸ diff b a c⟩

theorem abs_cs (a b : R.F) : |a ⬝ b| ≤ ‖a‖ * ‖b‖ := by
  simpa only [dist_zero, zeroL, sub_zero] using abs_diff a 0 b

variable {t : ℝ}

theorem scaleR (ht : 0 ≤ t) (a b : R.F) :
    a ⬝ R.scale t b = t * (a ⬝ b) := by
  rw [symm, R.dot_scale ht, symm]

theorem norm_scale (ht : 0 ≤ t) (a : R.F) :
    ‖R.scale t a‖ = t * ‖a‖ := by
  rw [← sq_eq_sq₀ (nn _) (mul_nonneg ht (nn a)), ← self, R.dot_scale ht,
    scaleR ht, self, mul_pow, ← mul_assoc, ← sq]

theorem dist_scale (ht : 0 ≤ t) (a b : R.F) :
    dist (R.scale t a) (R.scale t b) = t * dist a b := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg),
    mul_pow, sqdist, sqdist, norm_scale ht, norm_scale ht, R.dot_scale ht, scaleR ht]
  ring

theorem scale_zero (a : R.F) : R.scale 0 a = 0 :=
  norm_eq_zero.mp (by rw [norm_scale le_rfl, zero_mul])

/-! ## The center -/

attribute [simp] proj_embed

theorem embedR (a : R.F) (z : R.Z) :
    a ⬝ R.embed z = ⟪R.proj a, z⟫ := by
  rw [symm, dot_embed, real_inner_comm]

@[simp] theorem norm_embed (z : R.Z) : ‖R.embed z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (nn _) (norm_nonneg _), ← self, dot_embed, proj_embed,
    real_inner_self_eq_norm_sq]

@[simp] theorem dist_embed (z w : R.Z) : dist (R.embed z) (R.embed w) = dist z w := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sqdist, dot_embed,
    norm_embed, norm_embed, proj_embed, ip_dist_sq]

@[simp] theorem embed_zero (R : Room) : R.embed 0 = 0 :=
  norm_eq_zero.mp (by simp)

theorem embed_scale (ht : 0 ≤ t) (z : R.Z) : R.embed (t • z) = R.scale t (R.embed z) :=
  ext fun _ => by rw [dot_embed, real_inner_smul_left, R.dot_scale ht, dot_embed]

@[simp] theorem proj_zero (R : Room) : R.proj 0 = 0 := by
  simpa only [embed_zero] using R.proj_embed 0

theorem proj_scale (ht : 0 ≤ t) (a : R.F) :
    R.proj (R.scale t a) = t • R.proj a :=
  ext_inner_left ℝ fun _ => by rw [← dot_embed, scaleR ht, dot_embed, real_inner_smul_right]

theorem dist_proj (a b : R.F) : dist (R.proj a) (R.proj b) ≤ dist a b := by
  rw [dist_eq_norm]
  apply cancel_sq dist_nonneg
  have h := diff a b (R.embed (R.proj a - R.proj b))
  rwa [embedR, embedR, ← inner_sub_left, real_inner_self_eq_norm_sq, norm_embed] at h

theorem norm_proj (a : R.F) : ‖R.proj a‖ ≤ ‖a‖ := by
  simpa only [proj_zero, dist_zero_right, dist_zero] using dist_proj a 0

/-- Distance to the center. -/
def off (R : Room) (a : R.F) : ℝ := dist a (R.embed (R.proj a))

theorem off_nn (a : R.F) : 0 ≤ R.off a := dist_nonneg

theorem off_sq (a : R.F) : R.off a ^ 2 = ‖a‖ ^ 2 - ‖R.proj a‖ ^ 2 := by
  rw [off, sqdist, norm_embed, embedR, real_inner_self_eq_norm_sq]
  ring

theorem off_dist (a : R.F) (z : R.Z) : R.off a ≤ dist a (R.embed z) := by
  rw [← sq_le_sq₀ (off_nn _) dist_nonneg, off_sq, sqdist, norm_embed, embedR]
  linear_combination (sq_nonneg (dist (R.proj a) z)) + ip_dist_sq (R.proj a) z

theorem off_tri (a b : R.F) : R.off a ≤ dist a b + R.off b :=
  (off_dist a (R.proj b)).trans (dist_triangle _ _ _)

theorem norm_unshift (z : R.Z) (a : R.F) :
    ‖R.shift (-z) a‖ = dist a (R.embed z) := by
  rw [← sq_eq_sq₀ (nn _) dist_nonneg, ← self, dot_shift, symm a, dot_shift,
    ← dot_embed _ _ (R.shift ..), symm (R.embed _), dot_shift]
  rw [self, embedR, proj_embed, real_inner_self_eq_norm_sq,
    sqdist, norm_embed, embedR, norm_neg, inner_neg_left, inner_neg_right,
    real_inner_comm z]
  ring

theorem shift_zero (z : R.Z) : R.shift z 0 = R.embed z :=
  ext fun _ => by rw [dot_shift, dot_embed, zeroL, zero_add]

/-! ## Regularity -/

theorem lip_proj (R : Room) : LipschitzWith 1 R.proj :=
  LipschitzWith.of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul]; exact dist_proj ..

theorem lip_embed (R : Room) : LipschitzWith 1 R.embed :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp

@[fun_prop] theorem cont_proj (R : Room) : Continuous R.proj := R.lip_proj.continuous
@[fun_prop] theorem cont_embed (R : Room) : Continuous R.embed := R.lip_embed.continuous
@[fun_prop] theorem cont_norm (R : Room) : Continuous (fun x : R.F => ‖x‖) :=
  continuous_id'.dist continuous_const

@[fun_prop] theorem cont_dot (R : Room) :
    Continuous (fun x : R.F × R.F => x.1 ⬝ x.2) := by
  simp only [formula, ← dist_zero]
  fun_prop

@[fun_prop] theorem cont_off (R : Room) : Continuous R.off := by unfold off; fun_prop

@[fun_prop] theorem ple_proj (R : Room) : Pleasant R.proj := .of_lipschitz R.lip_proj
@[fun_prop] theorem ple_embed (R : Room) : Pleasant R.embed := .of_lipschitz R.lip_embed

@[fun_prop] theorem ple_norm {X : Type*} [PseudoMetricSpace X] [Zero X] {f : X → R.F}
    (hf : Pleasant f) : Pleasant (fun x => ‖f x‖) :=
  hf.dist (Pleasant.const 0)

@[fun_prop] theorem ple_dot (R : Room) :
    Pleasant (fun x : R.F × R.F => x.1 ⬝ x.2) := by
  simp only [formula, ← dist_zero]
  fun_prop

@[fun_prop] theorem ple_off (R : Room) : Pleasant R.off := by unfold off; fun_prop

end Room

/-! ## Refinement moves -/

namespace Arena.Move

open Room

variable {κ : Bool → ℝ} {A : Arena κ} {h h' h'' : A.Grade}

attribute [simp] norm_tr tr_p tr_embed

def refl (h : A.Grade) : A.Move h h where
  tr x := x
  inc := .id
  norm_tr _ := rfl
  dot_tr _ _ := le_rfl
  tr_embed _ := rfl
  tr_p _ := rfl
  d_tr _ _ := le_rfl

def trans (m : A.Move h h') (n : A.Move h' h'') : A.Move h h'' where
  tr x := n.tr (m.tr x)
  inc := n.inc.comp m.inc
  norm_tr _ := by simp
  dot_tr _ _ := (m.dot_tr ..).trans (n.dot_tr ..)
  tr_embed _ := by simp
  tr_p _ := by simp
  d_tr hx _ := (m.d_tr hx ..).trans (n.d_tr hx ..)

variable (m : A.Move h h')

local notation "R" => (A.room h)
local notation "R'" => (A.room h')

@[simp] theorem tr_zero : m.tr 0 = 0 :=
  Room.norm_eq_zero.mp (by simp)

theorem dist_tr (a b : (R).F) : dist (m.tr a) (m.tr b) ≤ dist a b := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sqdist, sqdist, norm_tr, norm_tr]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (m.dot_tr ..) zero_le_two) _

theorem off_tr (a : (R).F) : (R').off (m.tr a) ≤ (R).off a := by
  apply (off_dist _ (m.inc ((R).proj a))).trans
  rw [← tr_embed]
  exact m.dist_tr ..

@[simp] theorem norm_inc (z : (R).Z) : ‖m.inc z‖ = ‖z‖ := by
  rw [← norm_embed, ← tr_embed, norm_tr, norm_embed]

@[simp] theorem inner_proj (z : (R).Z) (a : (R).F) :
    ⟪(R').proj (m.tr a), m.inc z⟫ = ⟪(R).proj a, z⟫ := by
  have ge (w) : ⟪(R).proj a, w⟫ ≤ ⟪(R').proj (m.tr a), m.inc w⟫ := by
    rw [← embedR, ← embedR, ← tr_embed]
    exact m.dot_tr ..
  exact le_antisymm (by simpa using ge (-z)) (ge z)

theorem proj_dist (a : (R).F) :
    dist ((R').proj (m.tr a)) (m.inc ((R).proj a)) ^ 2 =
      ‖(R').proj (m.tr a)‖ ^ 2 - ‖(R).proj a‖ ^ 2 := by
  rw [ip_dist_sq, inner_proj, real_inner_self_eq_norm_sq, norm_inc]
  ring

end Arena.Move

/-! ## The comparison flags -/

namespace Arena

open Room

variable {κ : Bool → ℝ} (A : Arena κ) [A.Valid] (h : A.Grade)

attribute [simp] Valid.norm_p

theorem dot_p (v w : A.U) : ⟪v, w⟫ ≤ A.p h v ⬝ A.p h w := by
  have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (Valid.dist_p h v w)
  rw [sqdist, ip_dist_sq, Valid.norm_p, Valid.norm_p] at hd
  linear_combination hd / 2

theorem p_scale {t : ℝ} (ht : 0 ≤ t) (v : A.U) :
    A.p h (t • v) = (A.room h).scale t (A.p h v) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [sqdist, Valid.norm_p, norm_scale ht, Valid.norm_p,
    norm_smul, Real.norm_of_nonneg ht, scaleR ht]
  have h' := mul_le_mul_of_nonneg_left (A.dot_p h (t • v) v) ht
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h'
  linear_combination 2*h'

theorem lip_p : LipschitzWith 1 (A.p h) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul]; exact Valid.dist_p ..

@[fun_prop] theorem cont_p : Continuous (A.p h) := (A.lip_p h).continuous
@[fun_prop] theorem ple_p : Pleasant (A.p h) := .of_lipschitz (A.lip_p h)

end Arena

end OAI.NumberTheory.BSD.RADCOM.Frames
