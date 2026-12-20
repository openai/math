module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD

instance : MeasurableSpace ℍ := borel _
instance : BorelSpace ℍ := ⟨rfl⟩

/-- Hamilton quaternion units. -/
def UQuat : Type := Metric.sphere (0 : ℍ) 1
deriving Group, Neg, HasDistribNeg, MetricSpace, MeasurableSpace, BorelSpace,
  IsTopologicalGroup, CompactSpace

namespace UQuat

@[coe] def val (g : UQuat) : ℍ := @Subtype.val _ _ g

instance : Coe UQuat ℍ := ⟨val⟩

def mk (x : ℍ) (h : ‖x‖ = 1) : UQuat :=
  ⟨x, mem_sphere_zero_iff_norm.mpr h⟩

variable (g h : UQuat)

@[simp] theorem coe_mk (x : ℍ) (hx : ‖x‖ = 1) : ((mk x hx : UQuat) : ℍ) = x := rfl

theorem val_injective : Function.Injective val := fun _ _ => Subtype.ext

@[ext] theorem ext {g h : UQuat} (e : (g : ℍ) = h) : g = h := val_injective e

@[simp, norm_cast] theorem coe_inj : (g : ℍ) = h ↔ g = h := val_injective.eq_iff

@[simp] theorem norm_coe : ‖(g : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp g.2
@[simp] theorem mk_coe (hy : ‖(g : ℍ)‖ = 1) : mk g hy = g := rfl
@[simp] theorem coe_ne_zero : (g : ℍ) ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

@[simp, norm_cast] theorem coe_one : ((1 : UQuat) : ℍ) = 1 := rfl
@[simp, norm_cast] theorem coe_mul : ((g*h : UQuat) : ℍ) = (g:ℍ)*h := rfl
@[simp, norm_cast] theorem coe_neg : ((-g : UQuat) : ℍ) = -(g:ℍ) := rfl
@[simp, norm_cast] theorem coe_inv : ((g⁻¹ : UQuat) : ℍ) = (g:ℍ)⁻¹ := rfl
@[simp, norm_cast] theorem coe_div : ((g/h : UQuat) : ℍ) = (g:ℍ)/h := rfl
@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((g^n : UQuat) : ℍ) = (g:ℍ)^n := rfl
@[simp, norm_cast] theorem coe_zpow (n : ℤ) : ((g^n : UQuat) : ℍ) = (g:ℍ)^n := rfl

theorem inv_eq_star : (g:ℍ)⁻¹ = star (g:ℍ) := by
  simp [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self]

@[simp] theorem dist_coe : dist (g:ℍ) h = dist g h := rfl
theorem isometry_val : Isometry val := fun _ _ => rfl

@[continuity, fun_prop] theorem continuous_val : Continuous val := isometry_val.continuous

@[fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → ℍ}
    (hf : Continuous f) (h : ∀ x, ‖f x‖ = 1) :
    Continuous (fun x => mk (f x) (h x)) :=
  isometry_val.isEmbedding.continuous_iff.mpr hf

instance : IsIsometricSMul UQuat UQuat where
  isometry_smul c := Isometry.of_dist_eq fun g h => by
    change dist (c*g) (c*h) = _
    rw [← dist_coe, coe_mul, coe_mul, dist_eq_norm, ← mul_sub, norm_mul,
      norm_coe, one_mul, ← dist_eq_norm, dist_coe]

instance : IsIsometricSMul UQuatᵐᵒᵖ UQuat where
  isometry_smul c := Isometry.of_dist_eq fun g h => by
    change dist (g*c.unop) (h*c.unop) = _
    rw [← dist_coe, coe_mul, coe_mul, dist_eq_norm, ← sub_mul, norm_mul,
      norm_coe, mul_one, ← dist_eq_norm, dist_coe]

end UQuat

/-- Closed subgroups of the unit quaternions. -/
abbrev PhaseGroup := ClosedSubgroup UQuat

namespace PhaseGroup
open Measure

variable {G : PhaseGroup}

instance : IsTopologicalGroup G :=
  inferInstanceAs <| IsTopologicalGroup G.toSubgroup

instance : IsIsometricSMul G G where
  isometry_smul c x y := edist_mul_left (c : UQuat) x y

instance : IsIsometricSMul (↥G)ᵐᵒᵖ G where
  isometry_smul c x y := edist_mul_right (x : UQuat) y (c.unop : UQuat)

instance : BoundedOrder PhaseGroup where
  top := ⟨⊤, isClosed_univ⟩
  bot := ⟨⊥, isClosed_singleton⟩
  le_top _ := fun _ _ => trivial
  bot_le G := show (⊥ : Subgroup UQuat) ≤ G.toSubgroup from bot_le

@[simp] theorem mem_top (g : UQuat) : g ∈ (⊤ : PhaseGroup) := trivial
@[simp] theorem mem_bot (g : UQuat) : g ∈ (⊥ : PhaseGroup) ↔ g = 1 := Iff.rfl

instance : Subsingleton (↥(⊥ : PhaseGroup)) where
  allEq x y := Subtype.ext (((mem_bot _).mp x.2).trans ((mem_bot _).mp y.2).symm)

/-- Haar probability. -/
def haar (G : PhaseGroup) : Measure G := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure G.haar := ⟨Measure.haarMeasure_self⟩
instance : IsHaarMeasure G.haar := by unfold haar; infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : IsMulRightInvariant G.haar where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (G.haar.map (· * g)) :=
      inferInstance
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

set_option backward.isDefEq.respectTransparency false in
instance : IsInvInvariant G.haar where
  inv_eq_self := by
    have : IsProbabilityMeasure G.haar.inv := by unfold Measure.inv; infer_instance
    have : IsHaarMeasure G.haar.inv := {}
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

end PhaseGroup

/--
Frequency-phase label space, written multiplicatively. The coordinates
`Z.t` and `Z.g` recover the log-frequency and group parts; `Z.mk` is the
inverse. The metric is the max product metric; both left and right actions
are isometric.
-/
def Z (G : PhaseGroup) : Type := ℝ × G
deriving MetricSpace, MeasurableSpace, BorelSpace, ProperSpace

variable {G : PhaseGroup}

namespace Z

def t (z : Z G) : ℝ := z.1
def g (z : Z G) : G := z.2
def mk (t : ℝ) (g : G) : Z G := (t, g)

instance : Group (Z G) :=
  inferInstanceAs (Group (Multiplicative ℝ × G))
instance : IsTopologicalGroup (Z G) :=
  inferInstanceAs (IsTopologicalGroup (Multiplicative ℝ × G))

variable (x y z : Z G) (t : ℝ) (g : G)

@[ext] theorem ext {x y : Z G} (h : x.t = y.t) (h' : x.g = y.g) : x = y :=
  Prod.ext h h'

@[simp] theorem t_mk : (mk t g).t = t := rfl
@[simp] theorem g_mk : (mk t g).g = g := rfl
@[simp] theorem mk_t_g : mk z.t z.g = z := rfl

@[simp] theorem t_one : (1 : Z G).t = 0 := rfl
@[simp] theorem t_mul : (x*y).t = x.t + y.t := rfl
@[simp] theorem t_inv : x⁻¹.t = -x.t := rfl
@[simp] theorem t_div : (x/y).t = x.t - y.t := rfl

@[simp] theorem t_pow (n : ℕ) : (x^n).t = n * x.t :=
  nsmul_eq_mul ..
@[simp] theorem t_zpow (n : ℤ) : (x^n).t = n * x.t :=
  zsmul_eq_mul ..

@[simp] theorem g_one : (1 : Z G).g = 1 := rfl
@[simp] theorem g_mul : (x*y).g = x.g * y.g := rfl
@[simp] theorem g_inv : x⁻¹.g = x.g⁻¹ := rfl
@[simp] theorem g_div : (x/y).g = x.g / y.g := rfl
@[simp] theorem g_pow (n : ℕ) : (x^n).g = x.g ^ n := rfl
@[simp] theorem g_zpow (n : ℤ) : (x^n).g = x.g ^ n := rfl

theorem dist_eq : dist x y = max (dist x.t y.t) (dist x.g y.g) := rfl
theorem dist_t_le : dist x.t y.t ≤ dist x y := le_max_left ..
theorem dist_g_le : dist x.g y.g ≤ dist x y := le_max_right ..

instance : IsIsometricSMul (Z G) (Z G) where
  isometry_smul c := Isometry.of_dist_eq fun x y => by
    change dist (c*x) (c*y) = _
    rw [dist_eq, dist_eq]
    simp

instance : IsIsometricSMul (Z G)ᵐᵒᵖ (Z G) where
  isometry_smul c := Isometry.of_dist_eq fun x y => by
    change dist (x*c.unop) (y*c.unop) = _
    rw [dist_eq, dist_eq]
    simp

@[continuity, fun_prop] theorem continuous_t : Continuous (Z.t (G := G)) :=
  @continuous_fst ℝ G _ _
@[continuity, fun_prop] theorem continuous_g : Continuous (Z.g (G := G)) :=
  @continuous_snd ℝ G _ _

@[continuity, fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → ℝ} {h : X → G}
    (hf : Continuous f) (hh : Continuous h) :
    Continuous (fun x => mk (f x) (h x)) := hf.prodMk hh

@[fun_prop]
theorem measurable_mk {X : Type*} [MeasurableSpace X] {f : X → ℝ} {h : X → G}
    (hf : Measurable f) (hh : Measurable h) :
    Measurable (fun x => mk (f x) (h x)) := hf.prodMk hh

/-- Label with neutral angle. -/
def e (t : ℝ) : Z G := mk t 1

@[simp] theorem t_e : (e t : Z G).t = t := rfl
@[simp] theorem g_e : (e t : Z G).g = 1 := rfl
@[simp] theorem e_zero : (e 0 : Z G) = 1 := rfl

theorem e_add (u : ℝ) : (e (t+u) : Z G) = e t * e u := by ext1 <;> simp
theorem e_neg : (e (-t) : Z G) = (e t)⁻¹ := by ext1 <;> simp
theorem e_comm : e t * z = z * e t := by ext1 <;> simp [add_comm]

@[continuity, fun_prop] theorem continuous_e : Continuous (e (G := G)) :=
  continuous_mk continuous_id' continuous_const

def freq (z : Z G) : ℝ := Real.exp z.t
def rho (z : Z G) : ℝ := Real.exp (z.t / 2)
def mark (z : Z G) : ℍ := z.rho • (z.g : ℍ)

@[continuity, fun_prop] theorem continuous_freq : Continuous (freq (G := G)) := by
  unfold freq; fun_prop

@[simp] theorem freq_pos : 0 < z.freq := Real.exp_pos _
@[simp] theorem freq_nonneg : 0 ≤ z.freq := z.freq_pos.le
@[simp] theorem freq_ne : z.freq ≠ 0 := z.freq_pos.ne'
@[simp] theorem freq_one : (1 : Z G).freq = 1 := by simp [freq]
@[simp] theorem freq_mk : (mk t g).freq = Real.exp t := rfl
@[simp] theorem freq_e : (e t : Z G).freq = Real.exp t := rfl
@[simp] theorem freq_mul : (x*y).freq = x.freq * y.freq := by
  simp [freq, Real.exp_add]
@[simp] theorem freq_inv : x⁻¹.freq = x.freq⁻¹ := by
  simp [freq, Real.exp_neg]
@[simp] theorem freq_div : (x/y).freq = x.freq / y.freq := by
  simp [div_eq_mul_inv]

@[continuity, fun_prop] theorem continuous_rho : Continuous (rho (G := G)) := by
  unfold rho; fun_prop

@[simp] theorem rho_pos : 0 < z.rho := Real.exp_pos _
@[simp] theorem rho_nonneg : 0 ≤ z.rho := z.rho_pos.le
@[simp] theorem rho_ne : z.rho ≠ 0 := z.rho_pos.ne'
@[simp] theorem rho_one : (1 : Z G).rho = 1 := by simp [rho]
@[simp] theorem rho_mk : (mk t g).rho = Real.exp (t / 2) := rfl
@[simp] theorem rho_e : (e t : Z G).rho = Real.exp (t / 2) := rfl
@[simp] theorem rho_mul : (x*y).rho = x.rho * y.rho := by
  simp [rho, Real.exp_add, add_div]
@[simp] theorem rho_inv : x⁻¹.rho = x.rho⁻¹ := by
  simp [rho, Real.exp_neg, neg_div]
@[simp] theorem rho_div : (x/y).rho = x.rho / y.rho := by
  simp [div_eq_mul_inv]

theorem rho_sq : z.rho ^ 2 = z.freq := by
  rw [rho, pow_two, ← Real.exp_add, add_halves]; rfl

theorem rho_eq_sqrt : z.rho = Real.sqrt z.freq := by
  rw [← rho_sq, Real.sqrt_sq z.rho_nonneg]

@[continuity, fun_prop] theorem continuous_mark : Continuous (mark (G := G)) := by
  unfold mark; fun_prop

@[simp] theorem norm_mark : ‖z.mark‖ = z.rho := by
  simp [mark, norm_smul, abs_of_pos z.rho_pos]
@[simp] theorem mark_ne : z.mark ≠ 0 := norm_ne_zero_iff.mp (by simp)

@[simp] theorem mark_one : (1 : Z G).mark = 1 := by simp [mark]
@[simp] theorem mark_mul : (x*y).mark = x.mark * y.mark := by
  unfold mark; rw [smul_mul_smul_comm, rho_mul, g_mul]; rfl
@[simp] theorem mark_inv : x⁻¹.mark = x.mark⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mark_mul]; simp
@[simp] theorem mark_div : (x/y).mark = x.mark / y.mark := by
  simp [div_eq_mul_inv]
theorem freq_smul_mark_inv : z.freq • z⁻¹.mark = star z.mark := by
  rw [← rho_sq, mark, rho_inv, g_inv, mark, Quaternion.star_smul,
    smul_smul, sq, mul_inv_cancel_right₀ z.rho_ne]
  exact congrArg _ (UQuat.inv_eq_star (z.g : UQuat))

/-- Product-coordinate homeomorphism. -/
def prodHomeo (G : PhaseGroup) : Z G ≃ₜ ℝ × G where
  toFun z := (z.t, z.g)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem isCompact_preimage_t {s : Set ℝ} (hs : IsCompact s) :
    IsCompact ((Z.t : Z G → ℝ) ⁻¹' s) := by
  convert (prodHomeo G).isCompact_preimage.mpr (hs.prod (isCompact_univ (X := G))) using 1
  ext z; simp [prodHomeo]

end Z

/-- Haar measure on labels, normalized with probability measure on phases. -/
def κ (G : PhaseGroup) : Measure (Z G) :=
  show Measure (ℝ × G) from volume.prod G.haar

namespace Z
open Measure

instance : IsFiniteMeasureOnCompacts (κ G) :=
  inferInstanceAs <| IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod G.haar)
instance : IsOpenPosMeasure (κ G) :=
  inferInstanceAs <| IsOpenPosMeasure ((volume : Measure ℝ).prod G.haar)

instance : IsHaarMeasure (κ G) where
  map_mul_left_eq_self z :=
    ((measurePreserving_add_left volume z.t).prod (measurePreserving_mul_left G.haar z.g)).map_eq

instance : IsMulRightInvariant (κ G) where
  map_mul_right_eq_self z :=
    ((measurePreserving_add_right volume z.t).prod (measurePreserving_mul_right G.haar z.g)).map_eq

instance : IsInvInvariant (κ G) where
  inv_eq_self :=
    ((measurePreserving_neg (volume : Measure ℝ)).prod (measurePreserving_inv G.haar)).map_eq

theorem measurePreserving_t : MeasurePreserving Z.t (κ G) volume :=
  measurePreserving_fst (μ := (volume : Measure ℝ)) (ν := G.haar)

theorem measure_rect (s : Set ℝ) (u : Set G) :
    κ G (Z.t ⁻¹' s ∩ Z.g ⁻¹' u) = volume s * G.haar u :=
  Measure.prod_prod (μ := volume) (ν := G.haar) s u

@[simp] theorem measure_preimage_t (s : Set ℝ) : κ G (Z.t ⁻¹' s) = volume s := by
  simpa using measure_rect s (univ : Set G)

theorem integral_κ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z G → E} (hf : Integrable f (κ G)) :
    ∫ z, f z ∂κ G = ∫ t, ∫ g, f (mk t g) ∂G.haar :=
  integral_prod (μ := volume) (ν := G.haar) (fun p => f (mk p.1 p.2)) hf

theorem lintegral_κ {f : Z G → ENNReal} (hf : AEMeasurable f (κ G)) :
    ∫⁻ z, f z ∂κ G = ∫⁻ t, ∫⁻ g, f (mk t g) ∂G.haar :=
  lintegral_prod (μ := volume) (ν := G.haar) (fun p => f (mk p.1 p.2)) hf

end Z

end OAI.NumberTheory.BSD
