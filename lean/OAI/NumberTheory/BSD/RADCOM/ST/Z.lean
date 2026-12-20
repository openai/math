module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- Phase space ℝ × G; `t` log-frequency, `g` unit quaternion. -/
@[ext]
structure Z (G : QGroup) where
  t : ℝ
  g : G

variable {G : QGroup}

namespace Z

def equivProdAux : Z G ≃ ℝ × G where
  toFun z := (z.t, z.g)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

instance : Group (Z G) :=
  let e : Z G ≃ Multiplicative ℝ × G := equivProdAux
  e.group

@[simp] lemma t_one : (1 : Z G).t = 0 := rfl
@[simp] lemma g_one : (1 : Z G).g = 1 := rfl
@[simp] lemma t_mul (z w : Z G) : (z*w).t = z.t + w.t := rfl
@[simp] lemma g_mul (z w : Z G) : (z*w).g = z.g * w.g := rfl
@[simp] lemma t_inv (z : Z G) : z⁻¹.t = -z.t := rfl
@[simp] lemma g_inv (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl
@[simp] lemma t_div (z w : Z G) : (z/w).t = z.t - w.t := rfl
@[simp] lemma g_div (z w : Z G) : (z/w).g = z.g / w.g := rfl

instance : MetricSpace (Z G) :=
  .induced equivProdAux equivProdAux.injective inferInstance

lemma dist_eq (z w : Z G) :
    dist z w = max (dist z.t w.t) (dist z.g w.g) := rfl

instance : MeasurableSpace (Z G) := borel _
instance : BorelSpace (Z G) := ⟨rfl⟩

/-- Product coordinates, as isometry. -/
def equivProd : Z G ≃ᵢ ℝ × G where
  toEquiv := equivProdAux
  isometry_toFun := fun _ _ ↦ rfl

@[simp] lemma equivProd_apply (z : Z G) : equivProd z = (z.t, z.g) := rfl
@[simp] lemma equivProd_symm_apply (p : ℝ × G) : equivProd.symm p = mk p.1 p.2 := rfl

instance : ProperSpace (Z G) := LipschitzWith.properSpace
  (f := equivProd) equivProd.toHomeomorph.isProperMap equivProd.isometry.lipschitzWith

instance : IsIsometricSMul (Z G) (Z G) := by
  constructor
  intro a
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (a*x) (a*y) = _
  simp only [dist_eq, t_mul, g_mul, dist_add_left, dist_mul_left]

instance : IsIsometricSMul (Z G)ᵐᵒᵖ (Z G) := by
  constructor
  intro a
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (x*a.unop) (y*a.unop) = _
  simp only [dist_eq, t_mul, g_mul, dist_add_right, dist_mul_right]

@[fun_prop] lemma continuous_t : Continuous (t : Z G → ℝ) := equivProd.continuous.fst
@[fun_prop] lemma continuous_g : Continuous (g : Z G → G) := equivProd.continuous.snd

@[fun_prop] lemma continuous_mk {ι : Type*} [TopologicalSpace ι]
    {t : ι → ℝ} {g : ι → G} (ht : Continuous t) (hg : Continuous g) :
    Continuous (fun x ↦ mk (t x) (g x)) :=
  equivProd.symm.continuous.comp (ht.prodMk hg)

@[fun_prop] lemma measurable_t : Measurable (t : Z G → ℝ) := continuous_t.measurable
@[fun_prop] lemma measurable_g : Measurable (g : Z G → G) := continuous_g.measurable

@[fun_prop] lemma measurable_mk {ι : Type*} [MeasurableSpace ι]
    {t : ι → ℝ} {g : ι → G} (ht : Measurable t) (hg : Measurable g) :
    Measurable (fun x ↦ mk (t x) (g x)) :=
  equivProd.symm.continuous.measurable.comp (ht.prodMk hg)

instance : IsTopologicalGroup (Z G) where
  continuous_mul := continuous_mk ((continuous_t.comp continuous_fst).add
    (continuous_t.comp continuous_snd)) ((continuous_g.comp continuous_fst).mul
    (continuous_g.comp continuous_snd))
  continuous_inv := isometry_inv.continuous

/-- Pure time translation. -/
def tau (t : ℝ) : Z G := mk t 1

@[simp] lemma tau_t (t : ℝ) : (tau t : Z G).t = t := rfl
@[simp] lemma tau_g (t : ℝ) : (tau t : Z G).g = 1 := rfl

@[fun_prop] lemma continuous_tau : Continuous (tau : ℝ → Z G) :=
  continuous_mk continuous_id continuous_const

/-- Frequency. -/
def R (z : Z G) : ℝ := Real.exp z.t

/-- Vertical label. -/
def s (z : Z G) : ℍ[ℝ] := Real.exp (z.t / 2) • (z.g : ℍ[ℝ])

@[fun_prop] lemma continuous_R : Continuous (R : Z G → ℝ) := continuous_t.rexp
@[fun_prop] lemma continuous_s : Continuous (s : Z G → ℍ[ℝ]) :=
  (continuous_t.div_const 2).rexp.smul (continuous_subtype_val.comp continuous_g)

end Z

/-- Haar measure, normalized so the time marginal is Lebesgue. -/
def kappa (G : QGroup) : Measure (Z G) :=
  Measure.map Z.equivProd.symm (volume.prod G.haar)

lemma kappa_fromProd :
    MeasurePreserving Z.equivProd.symm (volume.prod G.haar) (kappa G) :=
  ⟨Z.equivProd.symm.continuous.measurable, rfl⟩

lemma kappa_toProd :
    MeasurePreserving Z.equivProd (kappa G) (volume.prod G.haar) :=
  MeasurePreserving.symm Z.equivProd.symm.toHomeomorph.toMeasurableEquiv kappa_fromProd

lemma kappa_time :
    MeasurePreserving Z.t (kappa G) volume := measurePreserving_fst.comp kappa_toProd

instance : (kappa G).IsHaarMeasure where
  toIsOpenPosMeasure :=
    Z.equivProd.symm.continuous.isOpenPosMeasure_map Z.equivProd.symm.surjective
  lt_top_of_isCompact K hK := by
    rw [kappa, Measure.map_apply Z.equivProd.symm.continuous.measurable hK.measurableSet]
    apply IsCompact.measure_lt_top
    exact Z.equivProd.symm.toHomeomorph.isCompact_preimage.2 hK
  map_mul_left_eq_self z :=
    (kappa_fromProd.comp (((measurePreserving_add_left volume z.t).prod
      (measurePreserving_mul_left G.haar z.g)).comp kappa_toProd)).map_eq

instance : (kappa G).IsMulRightInvariant where
  map_mul_right_eq_self z :=
    (kappa_fromProd.comp (((measurePreserving_add_right volume z.t).prod
      (measurePreserving_mul_right G.haar z.g)).comp kappa_toProd)).map_eq

instance : (kappa G).IsInvInvariant where
  inv_eq_self :=
    (kappa_fromProd.comp (((volume : Measure ℝ).measurePreserving_neg.prod
      G.haar.measurePreserving_inv).comp kappa_toProd)).map_eq

lemma integral_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z G → E}
    (hf : Integrable f (kappa G)) :
    ∫ z, f z ∂kappa G = ∫ t, ∫ g, f ⟨t,g⟩ ∂G.haar :=
  (Z.equivProd.symm.toHomeomorph.measurableEmbedding.integral_map f).trans
    (integral_prod _ (kappa_fromProd.integrable_comp_of_integrable hf))

end OAI.NumberTheory.BSD.RADCOM
