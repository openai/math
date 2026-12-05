module

public import OAI.DifferentialTopology.OrthogonalSplitting

namespace OAI

@[expose] public section

/-! Stereographic coordinates centered at a pole: p.stereographic sends F to sphere, pole (+1 coordinate) at 0. p.reflect.stereographic is the matching chart for the opposite pole. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

namespace OrthogonalSplit

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

/-- The pole. -/
def pole : unitSphere E := ⟨p.equiv.symm (0, 1), p.mem_unitSphere (by simp)⟩

def latitude (x : unitSphere E) : ℝ := (p.equiv x.val).2
lemma unit_latitude (x : unitSphere E) : ‖(p.equiv x.val).1‖^2+(p.latitude x)^2 = 1 := by
 have e := p.unit x; rwa [Real.norm_eq_abs, sq_abs] at e

include p in lemma pole_ne : Nonempty (unitSphere E) := ⟨p.pole⟩
@[simp] lemma pole_val : p.pole.val = p.equiv.symm (0, 1) := rfl
@[simp] lemma latitude_pole : p.latitude p.pole = 1 := by simp [latitude]
@[simp] lemma latitude_op : p.latitude p.reflect.pole = -1 := by simp [latitude]

lemma latitude_range (x : unitSphere E) : p.latitude x ∈ Icc (-1) 1 := by
 have e := p.unit_latitude x
 constructor <;> nlinarith

lemma latitude_eq {x : unitSphere E} : p.latitude x = 1 ↔ x = p.pole := by
 refine ⟨fun e => p.eq_of_split_eq _ _ (Prod.ext ?_ (e.trans p.latitude_pole.symm)), by rintro rfl; exact latitude_pole _⟩
 have h := p.unit_latitude x
 rw [e] at h
 simp only [pole_val, ContinuousLinearEquiv.apply_symm_apply]
 apply norm_eq_zero.mp; nlinarith
@[simp] lemma latitude_reflect (x : unitSphere E) : p.reflect.latitude x = -p.latitude x := rfl

lemma latitude_min {x : unitSphere E} : p.latitude x = -1 ↔ x = p.reflect.pole := by
 rw [←p.reflect.latitude_eq, latitude_reflect]
 exact neg_eq_iff_eq_neg.symm

lemma one_latitude {x : unitSphere E} (a : x ≠ p.reflect.pole) : 0<1+p.latitude x := by
 have r := p.latitude_range x
 have := mt p.latitude_min.mp a
 exact lt_of_not_ge <| by intro h; apply this; linarith [r.1]

@[fun_prop] lemma smoothAt_latitude (x : unitSphere E) : SmoothAt p.latitude x := by unfold latitude; fun_prop

/-- Projection. Undefined at -1 (default value 0). -/
def projection (x : unitSphere E) : F := (1+p.latitude x)⁻¹ • (p.equiv x.val).1

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma gap (x : F) : 0<1+‖x‖^2 := by positivity

/-- Chart: negative latitude corresponds to norm > 1. -/
def stereographic (v : F) : unitSphere E :=
 ⟨p.equiv.symm ((2/(1+‖v‖^2)) • v, (1-‖v‖^2)/(1+‖v‖^2)), p.mem_unitSphere <| by
  dsimp
  rw[norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  field_simp
  ring⟩

@[simp] lemma val_stereographic (v : F) : (p.stereographic v).val =
    p.equiv.symm ((2/(1+‖v‖^2)) • v, (1-‖v‖^2)/(1+‖v‖^2)) := rfl
@[simp] lemma zero_stereographic : p.stereographic 0 = p.pole := Subtype.ext (by simp)
@[simp] lemma latitude_stereographic (v : F) : p.latitude (p.stereographic v) = (1-‖v‖^2)/(1+‖v‖^2) := by simp [latitude]

lemma stereographic_east (v : F) : 1+p.latitude (p.stereographic v) = 2/(1+‖v‖^2) := by
 rw [latitude_stereographic]
 field_simp
 ring

lemma stereographic_ne (v : F) : p.stereographic v ≠ p.reflect.pole := by
 have k : 0<1+p.latitude (p.stereographic v) := by rw [stereographic_east]; positivity
 rintro h
 simp [h] at k

@[simp] lemma projection_stereographic (v : F) : p.projection (p.stereographic v) = v := by
 rw [projection, stereographic_east, val_stereographic, ContinuousLinearEquiv.apply_symm_apply]
 exact inv_smul_smul₀ (by positivity) v

lemma projection_norm_sq {x : unitSphere E} (a : x ≠ p.reflect.pole) :
    1+‖p.projection x‖^2 = 2/(1+p.latitude x) := by
 rw [projection, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show ‖(p.equiv x.val).1‖^2 = 1-p.latitude x ^ 2 from eq_sub_of_add_eq (p.unit_latitude x)]
 field_simp [(p.one_latitude a).ne']
 ring

lemma stereographic_projection {x : unitSphere E} (a : x ≠ p.reflect.pole) :
    p.stereographic (p.projection x) = x := by
 have e : 2/(1+‖p.projection x‖^2) = 1+p.latitude x := by rw [p.projection_norm_sq a]; field_simp
 apply p.eq_of_split_eq
 apply Prod.ext
 · simp only [val_stereographic, ContinuousLinearEquiv.apply_symm_apply, e]
   exact smul_inv_smul₀ (p.one_latitude a).ne' _
 · exact add_left_cancel ((p.stereographic_east _).trans e)

lemma stereographic_inj : Injective p.stereographic :=
    (show LeftInverse p.projection p.stereographic from p.projection_stereographic).injective

lemma range_stereographic : range p.stereographic = {p.reflect.pole}ᶜ := by
 ext x; exact ⟨by rintro ⟨v, rfl⟩; exact p.stereographic_ne v, fun a => ⟨_, p.stereographic_projection a⟩⟩

@[fun_prop] lemma smoothAt_projection {x : unitSphere E} (a : x ≠ p.reflect.pole) : SmoothAt p.projection x := by
 have e := (p.one_latitude a).ne'
 unfold projection; fun_prop

@[fun_prop] lemma smoothAt_stereographic (v : F) : SmoothAt p.stereographic v := by
 apply SmoothAt.of_embed
 change SmoothAt (fun x : F => (p.stereographic x).val) _
 simp only [val_stereographic]
 fun_prop (disch := positivity)

lemma inverseGerms_stereographic (v : F) : InverseGerms p.stereographic p.projection v :=
 ⟨⟨p.smoothAt_stereographic v, p.smoothAt_projection (p.stereographic_ne v), Eventually.of_forall p.projection_stereographic⟩,
 (eventually_ne_nhds (p.stereographic_ne v)).mono fun _ h => p.stereographic_projection h⟩

lemma diffeoOn_stereographic : DiffeoOn p.stereographic univ :=
    ⟨fun _ _ => (p.inverseGerms_stereographic _).localDiffeoAt, p.stereographic_inj.injOn⟩

lemma localDiffeoAt_projection {x : unitSphere E} (a : x ≠ p.reflect.pole) :
    LocalDiffeoAt p.projection x :=
 let h := (p.inverseGerms_stereographic (p.projection x)).flip
 p.stereographic_projection a ▸ h.localDiffeoAt

lemma d_stereographic (v : F) : differential p.stereographic 0 v = p.equiv.symm ((2 : ℝ) • v, 0) := by
 have e : 1+‖(0 : F)‖^2 ≠ 0 := by positivity
 rw [←differential_comp_embed]
 change differential (fun x : F => (p.stereographic x).val) 0 v = _
 simp [differentialProc, tangentProjection_eq_id]

end OrthogonalSplit

variable {E : Type} [NormedAddCommGroup E]
 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {z : E}

section Dive
omit [FiniteDimensional ℝ E]

/-- Inversion transition. -/
def sphereInversion (x : E) := (‖x‖^2)⁻¹ • x

lemma norm_inversion (x : E) : ‖sphereInversion x‖=‖x‖⁻¹ := by
 rw [sphereInversion, norm_smul, Real.norm_of_nonneg (by positivity)]
 field_simp
@[simp] lemma inversion_zero : sphereInversion (0 : E) = 0 := by simp [sphereInversion]
@[simp] lemma inversion_inversion (x : E) : sphereInversion (sphereInversion x) = x := by
 by_cases h : x = 0
 · simp [h]
 rw [sphereInversion, norm_inversion, inv_pow, inv_inv, sphereInversion, smul_inv_smul₀ (by positivity)]

lemma inversion_ne_zero (n : z ≠ 0) :
    sphereInversion z ≠ 0 := by rw[←norm_pos_iff, norm_inversion]; positivity

lemma inversion_smul (s : ℝ) (z : E) : sphereInversion (s • z) = s⁻¹ • sphereInversion z := by
 rw [sphereInversion, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sphereInversion, smul_smul, smul_smul]
 congr 1
 by_cases a : s = 0
 · simp [a]
 field_simp
end Dive

@[fun_prop] lemma smoothAt_inversion (n : z ≠ 0) : SmoothAt sphereInversion z := by unfold sphereInversion; fun_prop (disch := positivity)
lemma inverseGerms_inversion (n : z ≠ 0) : InverseGerms sphereInversion sphereInversion z :=
 ⟨⟨smoothAt_inversion n, smoothAt_inversion (inversion_ne_zero n), Eventually.of_forall (inversion_inversion ·)⟩,
    Eventually.of_forall (inversion_inversion ·)⟩

namespace OrthogonalSplit
variable {F : Type}
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

lemma reflect_projection_stereographic (v : F) : p.reflect.projection
    (p.stereographic v) = sphereInversion v := by
 simp [projection, sphereInversion, smul_smul]
 by_cases a : v = 0
 · simp [a]
 congr 1
 field_simp
 ring_nf; field_simp

lemma reflect_stereographic {v : F} (n : v ≠ 0) :
    p.reflect.stereographic (sphereInversion v) = p.stereographic v := by
 rw [←p.reflect_projection_stereographic]
 apply p.reflect.stereographic_projection
 rw [reflect_reflect,←zero_stereographic]; exact fun h => n (p.stereographic_inj h)

lemma latitude_pos_stereographic (v : F) : 0<p.latitude (p.stereographic v) ↔ ‖v‖<1 := by
 rw [latitude_stereographic, lt_div_iff₀ (gap v)]
 constructor <;> intro <;> nlinarith [norm_nonneg v]

lemma latitude_not_neg_stereographic (v : F) : 0 ≤ p.latitude (p.stereographic v) ↔ ‖v‖ ≤ 1 := by
 rw [latitude_stereographic, le_div_iff₀ (gap v)]
 constructor <;> intro <;> nlinarith [norm_nonneg v]

lemma closed_cap : p.stereographic '' closedBall 0 1 = {x|0 ≤ p.latitude x} := by
 ext x
 simp only [mem_image, mem_ofPred_eq, mem_closedBall_zero_iff]
 refine ⟨by rintro ⟨v, n, rfl⟩; exact (p.latitude_not_neg_stereographic _).mpr n,
  fun a => ⟨p.projection x, (p.latitude_not_neg_stereographic _).mp ?_, p.stereographic_projection (by intro h; rw [h, p.latitude_op] at a; norm_num at a)⟩⟩
 rwa [p.stereographic_projection (by intro h; rw [h, p.latitude_op] at a; norm_num at a)]

lemma open_cap : p.stereographic '' ball 0 1 = {x|0<p.latitude x} := by
 ext x
 simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
 refine ⟨by rintro ⟨v, n, rfl⟩; exact (p.latitude_pos_stereographic _).mpr n,
  fun a => ⟨p.projection x, (p.latitude_pos_stereographic _).mp ?_,
  p.stereographic_projection (by intro h; rw [h, p.latitude_op] at a; norm_num at a)⟩⟩
 rwa [p.stereographic_projection (by intro h; rw [h, p.latitude_op] at a; norm_num at a)]

include p in lemma exists_pole (x : unitSphere E) : ∃ q : OrthogonalSplit E F ℝ, q.pole = x := by
 obtain ⟨t, h⟩ := sphereIsometry_point x p.pole
 refine ⟨p.pullback t, Subtype.ext ?_⟩
 rw[pole_val, p.lin_pullback_symm,←pole_val,←h, sphereIsometry_val, t.symm_apply_apply]

end OrthogonalSplit
end DifferentialTopology

end

end

end OAI
