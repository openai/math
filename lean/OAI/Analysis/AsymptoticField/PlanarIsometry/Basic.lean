module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.NormEstimates.Triangle

/-!
# The horizontal plane and its symmetry group

We split Vc3 as Vc2 × 𝓡 (third coordinate vertical). O2 models
the orthogonal group on Vc2; more precisely we use angles in Col
measured in turns, but do *not* identify modulo one. The sharp max norm
is invariant, as is the Euclidean quadratic form over Col.

* Horizontal and vertical coordinates
* Rotation/reflection action; infinitesimal rotation (spin)
* Representative model for O2

See Calculus for regularity and jets, Symmetry for reflection tests,
matrices and covariance.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace PlanarIsometry

variable [Scale]

/-! ## Coordinates -/

/-- Combine horizontal and vertical coordinates. -/
def mk3 (x : AsymptoticVector2) (z : 𝓡) : AsymptoticVector3 := ![x 0, x 1, z]

@[simp] theorem mk3_zero (x : AsymptoticVector2) (z : 𝓡) : mk3 x z 0 = x 0 := rfl
@[simp] theorem mk3_one (x : AsymptoticVector2) (z : 𝓡) : mk3 x z 1 = x 1 := rfl
@[simp] theorem mk3_two (x : AsymptoticVector2) (z : 𝓡) : mk3 x z 2 = z := rfl

def pair3 : (AsymptoticVector2 × 𝓡) ≃L[𝓡] AsymptoticVector3 where
  toFun x := mk3 x.1 x.2
  invFun x := (![x 0, x 1], x 2)
  left_inv x := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  right_inv x := funext fun i => by fin_cases i <;> rfl
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  continuous_invFun := (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).prodMk
    (continuous_apply 2)

def hor : AsymptoticVector3 →L[𝓡] AsymptoticVector2 :=
    (ContinuousLinearMap.fst ..).comp pair3.symm.toContinuousLinearMap

def inj2 : AsymptoticVector2 →L[𝓡] AsymptoticVector3 :=
    pair3.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)

theorem hor_apply (x : AsymptoticVector3) : hor x = ![x 0, x 1] := rfl
@[simp] theorem hor_zero (x : AsymptoticVector3) : hor x 0 = x 0 := rfl
@[simp] theorem hor_one (x : AsymptoticVector3) : hor x 1 = x 1 := rfl
@[simp] theorem hor_mk3 (x : AsymptoticVector2) (z : 𝓡) : hor (mk3 x z) = x :=
  congrArg Prod.fst (pair3.symm_apply_apply (x, z))
@[simp] theorem mk3_hor (x : AsymptoticVector3) : mk3 (hor x) (x 2) = x :=
  pair3.apply_symm_apply x
@[simp] theorem pair3_apply (x : AsymptoticVector2 × 𝓡) : pair3 x = mk3 x.1 x.2 := rfl
@[simp] theorem pair3_symm_apply (x : AsymptoticVector3) : pair3.symm x = (hor x, x 2) := rfl

theorem inj2_apply (x : AsymptoticVector2) : inj2 x = mk3 x 0 := rfl
@[simp] theorem hor_inj2 (x : AsymptoticVector2) : hor (inj2 x) = x := hor_mk3 x _
@[simp] theorem inj2_zero (x : AsymptoticVector2) : inj2 x 0 = x 0 := rfl
@[simp] theorem inj2_one (x : AsymptoticVector2) : inj2 x 1 = x 1 := rfl
@[simp] theorem inj2_two (x : AsymptoticVector2) : inj2 x 2 = 0 := rfl

theorem ext_hor {x y : AsymptoticVector3} (h : hor x = hor y) (z : x 2 = y 2) : x = y := by
  rw [← mk3_hor x, h, z, mk3_hor]

@[simp] theorem mk3_zero_zero : mk3 0 0 = 0 := map_zero pair3

theorem mk3_add (x y : AsymptoticVector2) (z w : 𝓡) :
    mk3 (x + y) (z + w) = mk3 x z + mk3 y w := map_add pair3 (x, z) (y, w)

theorem mk3_sub (x y : AsymptoticVector2) (z w : 𝓡) :
    mk3 (x - y) (z - w) = mk3 x z - mk3 y w := map_sub pair3 (x, z) (y, w)

theorem mk3_smul (c : 𝓡) (x : AsymptoticVector2) (z : 𝓡) :
    mk3 (c • x) (c * z) = c • mk3 x z := map_smul pair3 c (x, z)

theorem norm_asymptoticVector2 (x : AsymptoticVector2) : ‖x‖ = max ‖x 0‖ ‖x 1‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).mpr ?_)
    (max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..))
  · positivity
  · intro i; fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..

theorem norm_hor_le (x : AsymptoticVector3) : ‖hor x‖ ≤ ‖x‖ := by
  rw [norm_asymptoticVector2, hor_zero, hor_one]
  exact max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..)

theorem norm_asymptoticVector3 (x : AsymptoticVector3) : ‖x‖ = max ‖hor x‖ ‖x 2‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).mpr ?_)
    (max_le (norm_hor_le x) (norm_le_pi_norm ..))
  · positivity
  · intro i; fin_cases i
    · exact le_max_of_le_left (norm_le_pi_norm (hor x) 0)
    · exact le_max_of_le_left (norm_le_pi_norm (hor x) 1)
    · exact le_max_right ..

@[simp] theorem norm_mk3 (x : AsymptoticVector2) (z : 𝓡) : ‖mk3 x z‖ = max ‖x‖ ‖z‖ := by
  rw [norm_asymptoticVector3, hor_mk3, mk3_two]

theorem norm_pair3 (x : AsymptoticVector2 × 𝓡) : ‖pair3 x‖ = ‖x‖ := norm_mk3 x.1 x.2

@[simp] theorem norm_inj2 (x : AsymptoticVector2) : ‖inj2 x‖ = ‖x‖ := by
  rw [inj2_apply, norm_mk3, norm_zero, max_eq_left (norm_nonneg _)]

theorem opNorm_hor_le : ‖hor‖ ≤ 1 := opNorm_le_one_iff.mpr norm_hor_le

theorem opNorm_inj2_le : ‖inj2‖ ≤ 1 := opNorm_le_one_iff.mpr fun x => (norm_inj2 x).le

theorem dotProduct_hor (x y : AsymptoticVector3) : x ⬝ᵥ y = hor x ⬝ᵥ hor y + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_succ, add_assoc]

@[simp] theorem dotProduct_mk3 (x y : AsymptoticVector2) (z w : 𝓡) :
    mk3 x z ⬝ᵥ mk3 y w = x ⬝ᵥ y + z * w := by simp [dotProduct_hor]

theorem asymptoticUnitVec_two : (asymptoticUnitVec 2 : AsymptoticVector3) = mk3 0 1 := by
  ext i; fin_cases i <;> rfl

theorem hor_asymptoticUnitVec_two : hor (asymptoticUnitVec 2) = 0 := by
  rw [asymptoticUnitVec_two, hor_mk3]

theorem smul_asymptoticUnitVec_two (c : 𝓡) :
    c • (asymptoticUnitVec 2 : AsymptoticVector3) = mk3 0 c := by
  rw [asymptoticUnitVec_two, ← mk3_smul, smul_zero, mul_one]

theorem mk3_add_height (x : AsymptoticVector2) (z w : 𝓡) :
    mk3 x (z + w) = mk3 x z + mk3 0 w := by
  rw [← mk3_add, add_zero]

theorem mk3_add_asymptoticUnitVec_two (x : AsymptoticVector2) (z : 𝓡) :
    mk3 x z + asymptoticUnitVec 2 = mk3 x (z + 1) := by
  rw [asymptoticUnitVec_two, mk3_add_height]

/-! ## Symmetry group -/

/-- Reflect (optional), then rotate. -/
@[ext] structure O2 where
  turn : 𝓡
  flip : Bool

namespace O2

def proper (t : 𝓡) : O2 := ⟨t, false⟩

def sign (g : O2) : 𝓡 := if g.flip then -1 else 1

instance : One O2 := ⟨proper 0⟩
instance : Mul O2 := ⟨fun g h => ⟨g.turn + g.sign * h.turn, xor g.flip h.flip⟩⟩
instance : Inv O2 := ⟨fun g => ⟨-g.sign * g.turn, g.flip⟩⟩

variable (g h : O2) (t : 𝓡)

@[simp] theorem turn_proper : (proper t).turn = t := rfl
@[simp] theorem flip_proper : (proper t).flip = false := rfl
@[simp] theorem turn_one : (1 : O2).turn = 0 := rfl
@[simp] theorem flip_one : (1 : O2).flip = false := rfl
@[simp] theorem turn_mul : (g * h).turn = g.turn + g.sign * h.turn := rfl
@[simp] theorem flip_mul : (g * h).flip = xor g.flip h.flip := rfl
@[simp] theorem turn_inv : g⁻¹.turn = -g.sign * g.turn := rfl
@[simp] theorem flip_inv : g⁻¹.flip = g.flip := rfl
@[simp] theorem sign_proper : (proper t).sign = 1 := rfl
@[simp] theorem sign_one : (1 : O2).sign = 1 := rfl
@[simp] theorem sign_mul : (g * h).sign = g.sign * h.sign := by
  unfold sign
  rw [flip_mul]
  cases g.flip <;> cases h.flip <;> simp
@[simp] theorem sign_inv : g⁻¹.sign = g.sign := rfl

instance : Group O2 where
  mul_assoc g h k := by ext <;> simp [mul_add, mul_assoc, add_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

def cos := ccos (2 * cpi * g.turn)
def sin := csin (2 * cpi * g.turn)

/-- On horizontal coordinates. -/
def act2 : AsymptoticVector2 →L[𝓡] AsymptoticVector2 where
  toFun x := ![g.cos * x 0 - g.sin * g.sign * x 1, g.sin * x 0 + g.cos * g.sign * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  cont := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- On (horizontal, vertical). -/
def act : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := pair3.toContinuousLinearMap.comp
  (((g.act2.prodMap (.id ..))).comp pair3.symm.toContinuousLinearMap)

theorem act_apply (x : AsymptoticVector3) : g.act x = mk3 (g.act2 (hor x)) (x 2) := rfl

@[simp] theorem hor_act (x : AsymptoticVector3) : hor (g.act x) = g.act2 (hor x) := hor_mk3 _ _
@[simp] theorem act_two (x : AsymptoticVector3) : g.act x 2 = x 2 := rfl

theorem act2_zero (x : AsymptoticVector2) :
    g.act2 x 0 = g.cos * x 0 - g.sin * g.sign * x 1 := rfl
theorem act2_one (x : AsymptoticVector2) :
    g.act2 x 1 = g.sin * x 0 + g.cos * g.sign * x 1 := rfl

def spin2 : AsymptoticVector2 →L[𝓡] AsymptoticVector2 where
  toFun x := ![-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  cont := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- Infinitesimal rotation (derivative per radian, not per turn). -/
def spin : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := inj2.comp (spin2.comp hor)

@[simp] theorem spin2_zero (x : AsymptoticVector2) : spin2 x 0 = -x 1 := rfl
@[simp] theorem spin2_one (x : AsymptoticVector2) : spin2 x 1 = x 0 := rfl

theorem spin_apply (x : AsymptoticVector3) : spin x = inj2 (spin2 (hor x)) := rfl
@[simp] theorem hor_spin (x : AsymptoticVector3) : hor (spin x) = spin2 (hor x) := hor_inj2 _
@[simp] theorem spin_zero (x : AsymptoticVector3) : spin x 0 = -x 1 := rfl
@[simp] theorem spin_one (x : AsymptoticVector3) : spin x 1 = x 0 := rfl
@[simp] theorem spin_two (x : AsymptoticVector3) : spin x 2 = 0 := rfl

@[simp] abbrev rotate := (proper t).act
@[simp] abbrev rotate2 := (proper t).act2

/-! ## Group action -/

theorem sign_cases : g.sign = 1 ∨ g.sign = -1 := by unfold sign; split <;> simp

@[simp] theorem sign_sq : g.sign ^ 2 = 1 := by
  rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem sign_mul_sign : g.sign * g.sign = 1 := by rw [← sq, sign_sq]

@[simp] theorem sign_ne_zero : g.sign ≠ 0 := by rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem norm_sign : ‖g.sign‖ = 1 := by rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem sign_smul_sign {M : Type*} [MulAction 𝓡 M] (x : M) :
    g.sign • g.sign • x = x := by rw [smul_smul, sign_mul_sign, one_smul]

@[simp] theorem sign_mul_sign_mul (x : 𝓡) : g.sign * (g.sign * x) = x := sign_smul_sign ..

@[simp] theorem proper_zero : proper 0 = 1 := rfl

theorem proper_add (s t : 𝓡) : proper (s + t) = proper s * proper t := by ext <;> simp

theorem proper_neg (t : 𝓡) : proper (-t) = (proper t)⁻¹ := by ext <;> simp

theorem mul_proper (t : 𝓡) : g * proper t = proper (g.sign * t) * g := by
  ext <;> simp [add_comm]

@[simp] theorem sin_one : (1 : O2).sin = 0 := by simp [sin]

@[simp] theorem cos_one : (1 : O2).cos = 1 := by simp [cos]

theorem sin_sq_add_cos_sq : g.sin ^ 2 + g.cos ^ 2 = 1 := csin_sq_add_ccos_sq _

theorem sin_mul : (g * h).sin = g.sin * h.cos + g.sign * g.cos * h.sin := by
  unfold sin cos
  rw [turn_mul, mul_add, csin_add]
  rcases g.sign_cases with e | e <;> simp [e]

theorem cos_mul : (g * h).cos = g.cos * h.cos - g.sign * g.sin * h.sin := by
  unfold cos sin
  rw [turn_mul, mul_add, ccos_add]
  rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem sin_inv : g⁻¹.sin = -g.sign * g.sin := by
  unfold sin
  rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem cos_inv : g⁻¹.cos = g.cos := by
  unfold cos
  rcases g.sign_cases with e | e <;> simp [e]

@[simp] theorem act_mk3 (x : AsymptoticVector2) (z : 𝓡) : g.act (mk3 x z) = mk3 (g.act2 x) z := by
  simp [act_apply]

@[simp] theorem act_inj2 (x : AsymptoticVector2) : g.act (inj2 x) = inj2 (g.act2 x) :=
  g.act_mk3 ..

@[simp] theorem one_act2 (x : AsymptoticVector2) : (1 : O2).act2 x = x := by
  ext i; fin_cases i <;> simp [act2_zero, act2_one]

@[simp] theorem one_act (x : AsymptoticVector3) : (1 : O2).act x = x := by simp [act_apply]

theorem mul_act2 (x : AsymptoticVector2) : (g * h).act2 x = g.act2 (h.act2 x) := by
  ext i; fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, act2_zero, act2_one, sign_mul, sin_mul, cos_mul]
    rcases g.sign_cases with e | e <;> rw [e] <;> ring

theorem mul_act (x : AsymptoticVector3) : (g * h).act x = g.act (h.act x) := by
  exact ext_hor (by simp [mul_act2]) (by simp)

@[simp] theorem act2_inv_cancel (x : AsymptoticVector2) : g.act2 (g⁻¹.act2 x) = x := by
  rw [← mul_act2, mul_inv_cancel, one_act2]

@[simp] theorem inv_act2_cancel (x : AsymptoticVector2) : g⁻¹.act2 (g.act2 x) = x := by
  rw [← mul_act2, inv_mul_cancel, one_act2]

@[simp] theorem act_inv_cancel (x : AsymptoticVector3) : g.act (g⁻¹.act x) = x := by
  rw [← mul_act, mul_inv_cancel, one_act]

@[simp] theorem inv_act_cancel (x : AsymptoticVector3) : g⁻¹.act (g.act x) = x := by
  rw [← mul_act, inv_mul_cancel, one_act]

theorem act2_proper_int {t : 𝓡} (ht : t ∈ cInt) (x : AsymptoticVector2) : (proper t).act2 x = x := by
  have h := wave_two_pi_mul ht
  ext i; fin_cases i <;> simp [act2_zero, act2_one, cos, sin, csin, ccos, h]

theorem act_proper_int {t : 𝓡} (ht : t ∈ cInt) (x : AsymptoticVector3) : (proper t).act x = x := by
  rw [act_apply, act2_proper_int ht, mk3_hor]

theorem act_rotate (g : O2) (t : 𝓡) (x : AsymptoticVector3) :
    g.act (rotate t x) = rotate (g.sign * t) (g.act x) := by
  rw [rotate, ← mul_act, mul_proper, mul_act]

/-! ## Norms and inner products -/

@[simp] theorem norm_spin2 (x : AsymptoticVector2) :
    ‖spin2 x‖ = ‖x‖ := by simp [norm_asymptoticVector2, max_comm]

@[simp] theorem norm_spin (x : AsymptoticVector3) : ‖spin x‖ = ‖hor x‖ := by simp [spin_apply]

private theorem norm_act2_le (x : AsymptoticVector2) : ‖g.act2 x‖ ≤ ‖x‖ := by
  have hc : ‖g.cos‖ ≤ 1 := norm_ccos_le_one _
  have hs : ‖g.sin‖ ≤ 1 := norm_csin_le_one _
  have p {a : 𝓡} {i : Fin 2} (h : ‖a‖ ≤ 1) : ‖a * x i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_le_pi_norm ..)
  rw [norm_asymptoticVector2, act2_zero, act2_one]
  refine max_le (um_sub (p hc) (p ?_)) (um_add (p hs) (p ?_))
  · simpa [norm_mul] using hs
  · simpa [norm_mul] using hc

@[simp] theorem norm_act2 (x : AsymptoticVector2) : ‖g.act2 x‖ = ‖x‖ :=
  (g.norm_act2_le x).antisymm (by simpa using g⁻¹.norm_act2_le (g.act2 x))

@[simp] theorem norm_act (x : AsymptoticVector3) : ‖g.act x‖ = ‖x‖ := by simp [norm_asymptoticVector3]

theorem norm_sub_act (g : O2) (x y : AsymptoticVector3) : ‖g.act x - g.act y‖ = ‖x - y‖ := by
  rw [← map_sub, norm_act]

@[simp] theorem dist_act2 (x y : AsymptoticVector2) : dist (g.act2 x) (g.act2 y) = dist x y := by
  simp [dist_eq_norm, ← map_sub]

@[simp] theorem dist_act (x y : AsymptoticVector3) : dist (g.act x) (g.act y) = dist x y := by
  simp [dist_eq_norm, norm_sub_act]

theorem surjective_act2 : Function.Surjective g.act2 :=
  fun _ => ⟨_, act2_inv_cancel ..⟩

theorem surjective_act : Function.Surjective g.act :=
  fun _ => ⟨_, act_inv_cancel ..⟩

theorem injective_act2 : Function.Injective g.act2 :=
  Function.LeftInverse.injective (g := ⇑g⁻¹.act2) (inv_act2_cancel g)

theorem injective_act : Function.Injective g.act :=
  Function.LeftInverse.injective (g := ⇑g⁻¹.act) (inv_act_cancel g)

theorem opNorm_act2_le : ‖g.act2‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x => (g.norm_act2 x).le

theorem opNorm_act_le : ‖g.act‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x => (g.norm_act x).le

theorem opNorm_spin2_le : ‖spin2‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x => (norm_spin2 x).le

theorem opNorm_spin_le : ‖spin‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x => (norm_spin x).trans_le (norm_hor_le x)

theorem spin2_act2 (x : AsymptoticVector2) :
    spin2 (g.act2 x) = g.sign • g.act2 (spin2 x) := by
  ext i; fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, spin2_zero, spin2_one, act2_zero, act2_one,
      Pi.smul_apply, smul_eq_mul]
    rcases g.sign_cases with e | e <;> rw [e] <;> ring

theorem spin_act (x : AsymptoticVector3) : spin (g.act x) = g.sign • g.act (spin x) := by
  exact ext_hor (by simp [spin2_act2]) (by simp)

@[simp high] theorem dotProduct_act2 (x y : AsymptoticVector2) :
    g.act2 x ⬝ᵥ g.act2 y = x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_two, act2_zero, act2_one]
  rcases g.sign_cases with e | e <;> rw [e]
  all_goals
    linear_combination (x 0 * y 0 + x 1 * y 1) * g.sin_sq_add_cos_sq

@[simp high] theorem dotProduct_act (x y : AsymptoticVector3) :
    g.act x ⬝ᵥ g.act y = x ⬝ᵥ y := by simp [dotProduct_hor]

theorem act2_dotProduct (x y : AsymptoticVector2) :
    g.act2 x ⬝ᵥ y = x ⬝ᵥ g⁻¹.act2 y := by
  rw [← dotProduct_act2 g x, act2_inv_cancel]

theorem act_dotProduct (x y : AsymptoticVector3) :
    g.act x ⬝ᵥ y = x ⬝ᵥ g⁻¹.act y := by
  rw [← dotProduct_act g x, act_inv_cancel]

theorem half_act2 (x : AsymptoticVector2) : (proper (1/2)).act2 x = -x := by
  have h : 2 * cpi * 2⁻¹ = cpi := by ring
  ext i; fin_cases i <;> simp [act2_zero, act2_one, cos, sin, h]

theorem eq_zero_of_invariant (x : AsymptoticVector2) (h : ∀ t : 𝓡, rotate2 t x = x) : x = 0 :=
  neg_eq_self.mp ((half_act2 x).symm.trans (h _))

end O2

/-! ## Representative model -/

instance : Model O2 (fun _ => ℝ × Bool) where
  rel x a := Represents x (a.turn, a.flip)
  sound' hx hy := (Prod.mk.inj (hx.eq hy)).elim O2.ext
  exists' a := exists_represents (a.turn, a.flip)

theorem represents_o2_iff {x : RepresentativeSequence (ℝ × Bool)} {a : O2} :
    Represents x a ↔ Represents x (a.turn, a.flip) := Iff.rfl

theorem Model.Germ.o2 : Model.Germ O2 :=
  fun _ _ _ h e => represents_o2_iff.mpr (Model.Germ.prod .mv .bool (represents_o2_iff.mp h) e)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X} {g h : X → O2}

@[fun_prop] theorem NearlyInternalOn.turn (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).turn) S := by
  change NearlyInternalOn (fun x => ((g x).turn, (g x).flip)) S at hg
  exact hg.fst

@[fun_prop] theorem NearlyInternalOn.flip_o2 (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).flip) S := by
  change NearlyInternalOn (fun x => ((g x).turn, (g x).flip)) S at hg
  exact hg.snd

@[fun_prop] theorem NearlyInternalOn.mk_o2 {t : X → 𝓡} {f : X → Bool}
    (ht : NearlyInternalOn t S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => O2.mk (t x) (f x)) S := ht.prod hf

@[fun_prop] theorem NearlyInternalOn.proper {t : X → 𝓡} (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun x => O2.proper (t x)) S := NearlyInternalOn.mk_o2 ht (.const _)

@[fun_prop] theorem NearlyInternalOn.sign_o2 (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).sign) S :=
  (ni_discrete .mv (fun b : Bool => if b then -(1 : 𝓡) else 1)).after (NearlyInternalOn.flip_o2 hg)

@[fun_prop] theorem NearlyInternalOn.mul_o2 (hg : NearlyInternalOn g S) (hh : NearlyInternalOn h S) :
    NearlyInternalOn (fun x => g x * h x) S :=
  NearlyInternalOn.mk_o2 ((NearlyInternalOn.turn hg).add ((NearlyInternalOn.sign_o2 hg).mul
    (NearlyInternalOn.turn hh))) ((NearlyInternalOn.flip_o2 hg).xor (NearlyInternalOn.flip_o2 hh))

@[fun_prop] theorem NearlyInternalOn.inv_o2 (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x)⁻¹) S :=
  NearlyInternalOn.mk_o2 ((NearlyInternalOn.sign_o2 hg).neg.mul (NearlyInternalOn.turn hg))
    (NearlyInternalOn.flip_o2 hg)

end PlanarIsometry

end

end OAI.Analysis.AsymptoticField
