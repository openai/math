module

public import OAI.DifferentialTopology.SmoothNorm
public import OAI.DifferentialTopology.Embeddings

namespace OAI

@[expose] public section

/-! Unit sphere, nearest-point retraction, radial/angular coordinates. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E]

/-- Unit sphere. -/
abbrev unitSphere (E : Type) [NormedAddCommGroup E] : Type := sphere (0 : E) 1

lemma unitSphere.unit (x : unitSphere E) : ‖x.1‖= 1 := mem_sphere_zero_iff_norm.mp x.2
lemma unitSphere.ne (x : unitSphere E) : x.1 ≠ 0 := by
 intro e; have h := x.unit; simp [e] at h

variable [InnerProductSpace ℝ E] {z : E}

/-- Construct a direction, simultaneously giving nonemptiness. -/
def normalize (p : z ≠ 0) : unitSphere E := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr <| by
 simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), p]⟩
instance (priority := low) [Nontrivial E] : Nonempty (unitSphere E) := by
 obtain ⟨z, a⟩ := exists_ne (0 : E)
 exact ⟨normalize a⟩

open Classical in
/-- Angular retraction. Totalized by choice at 0. -/
def radialDirection [h : Nonempty (unitSphere E)] (z : E) : unitSphere E :=
 if p : z ≠ 0 then normalize p else h.some

lemma radialDirection_val [Nonempty (unitSphere E)] (p : z ≠ 0) :
    (radialDirection z).val =‖z‖⁻¹ • z := by rw [radialDirection, dite_eq_left p]; rfl
@[simp] lemma radialDirection_at [Nonempty (unitSphere E)] (x : unitSphere E) : radialDirection x.val = x := by
 exact Subtype.ext ((radialDirection_val x.ne).trans (by simp [x.unit]))

variable [FiniteDimensional ℝ E]
lemma radialDirection_val_smoothAt [Nonempty (unitSphere E)] (p : z ≠ 0) :
    SmoothAt (fun t : E => (radialDirection t).val) z := by
 apply (show SmoothAt (fun t : E => ‖t‖⁻¹ • t) z from by fun_prop (disch := positivity)).congrOfEqOnNhd
 filter_upwards [eventually_ne_nhds p] with t q
 exact radialDirection_val q

@[reducible] instance ridge : SmoothRetract (unitSphere E) where
 Ambient := E
 embed := Subtype.val
 retract := radialDirection
 retract_embed x := by have : Nonempty (unitSphere E) := ⟨x⟩; exact radialDirection_at x
 isEmbedding := IsEmbedding.subtypeVal
 smoothProjection x := by have : Nonempty (unitSphere E) := ⟨x⟩; exact smoothAt_iff.mp (radialDirection_val_smoothAt x.ne)

@[fun_prop] lemma SmoothAt.sphere_inclusion (x : unitSphere E) : SmoothAt Subtype.val x :=.smooth_embed x
@[tangent_differential] lemma SmoothAt.sphere_inclusion.differentialRule (x : unitSphere E) (w : E) :
    differential Subtype.val x w = tangentProjection x w := d_embed x w

@[fun_prop] lemma SmoothAt.radialDirection_smoothAt [Nonempty (unitSphere E)] (p : z ≠ 0) :
    SmoothAt radialDirection z := SmoothAt.of_embed (radialDirection_val_smoothAt p)

@[tangent_differential] lemma SmoothAt.radialDirection_smoothAt.differentialRule [Nonempty (unitSphere E)] (p : z ≠ 0) (w : E) :
    differential radialDirection z w = ‖z‖⁻¹ • w - (⟪z, w⟫_ℝ/‖z‖/‖z‖^2) • z := by
 have e : (fun u=>(embed (radialDirection u))) =ᶠ[𝓝 z] (fun u=>‖u‖⁻¹ • u):=
   (eventually_ne_nhds p).mono fun u m => radialDirection_val m
 have : ‖z‖ ≠ 0 := by positivity
 rw [← differential_comp_embed, differential_congrNear e]
 simp [differentialProc, tangentProjection_eq_id, sub_eq_add_neg]

lemma tangentProjection_unitSphere (x : unitSphere E) (w : E) :
    tangentProjection x w = w-⟪x.val, w⟫_ℝ • x.val := by
 have : Nonempty (unitSphere E) := ⟨x⟩
 rw [←d_retract]
 change differential radialDirection x.val w = _
 simp [SmoothAt.radialDirection_smoothAt.differentialRule x.ne, x.unit]
lemma mem_tangentSpace_unitSphere (x : unitSphere E) (w : E) :
    w ∈ tangentSpace x ↔ ⟪x.val, w⟫_ℝ = 0 := by
 rw [tangentSpace_eq, tangentProjection_unitSphere]; simp [x.ne]

/-- Radial coordinates with radius at right. -/
def fromPolar (q : unitSphere E × ℝ) := q.2 • q.1.val
/-- Inverse to radial coordinates; total when directions are nonempty. -/
def toPolar [Nonempty (unitSphere E)] (x : E) := (radialDirection x, ‖x‖)

variable {q : unitSphere E × ℝ}

section Rad
omit [FiniteDimensional ℝ E]

lemma norm_fromPolar (p : 0 ≤ q.2) : ‖fromPolar q‖= q.2 := by
 rw [fromPolar, norm_smul, q.1.unit, Real.norm_of_nonneg p, mul_one]

lemma fromPolar_ne (p : 0<q.2) :
    fromPolar q ≠ 0 := by rw [←norm_pos_iff, norm_fromPolar p.le]; exact p

lemma radialDirection_fromPolar [Nonempty (unitSphere E)] (p : 0<q.2) : radialDirection
    (fromPolar q) = q.1 := by
 apply Subtype.ext
 rw [radialDirection_val (fromPolar_ne p), norm_fromPolar p.le, fromPolar, inv_smul_smul₀ p.ne']
lemma lift_fromPolar [Nonempty (unitSphere E)] (p : 0<q.2) : toPolar (fromPolar q) = q :=
 Prod.ext (radialDirection_fromPolar p) (norm_fromPolar p.le)
@[simp] lemma scale_radialDirection [Nonempty (unitSphere E)] (u : E) : ‖u‖ • (radialDirection u).val = u := by
 by_cases p : u = 0
 · simp [p]
 · rw [radialDirection_val p, smul_inv_smul₀ (by positivity)]
@[simp] lemma fromPolar_lift [Nonempty (unitSphere E)] (x : E) : fromPolar (toPolar x) = x := scale_radialDirection x

lemma radialDirection_smul [Nonempty (unitSphere E)] {t : ℝ} (h : 0<t) (x : E) :
    radialDirection (t • x) = radialDirection x := by
 by_cases p : x = 0
 · simp[p]
 · apply Subtype.ext
   rw [radialDirection_val (show t • x ≠ 0 by simp [p, h.ne']), radialDirection_val p, norm_smul, Real.norm_of_nonneg h.le, mul_inv_rev,
     mul_smul, inv_smul_smul₀ h.ne']

end Rad

@[fun_prop] lemma SmoothAt.fromPolar_smoothAt (q : unitSphere E×ℝ) : SmoothAt fromPolar q := by unfold fromPolar; fun_prop
@[tangent_differential] lemma SmoothAt.fromPolar_smoothAt.differentialRule (q : unitSphere E×ℝ) (v : E×ℝ) :
    differential fromPolar q v = q.2 • tangentProjection q.1 v.1 + v.2 • q.1.val := by
 unfold fromPolar; simp [differentialProc, tangentProjection_eq_id]; rw [tangentProjection_tangentProjection]
@[fun_prop] lemma SmoothAt.toPolar_smoothAt [Nonempty (unitSphere E)] (p : z ≠ 0) :
    SmoothAt toPolar z := .mk (.radialDirection_smoothAt p) (.norm' p)

lemma inverseGerms_fromPolar [Nonempty (unitSphere E)] (p : 0<q.2) :
    InverseGerms fromPolar toPolar q := ⟨⟨.fromPolar_smoothAt q,.toPolar_smoothAt (fromPolar_ne p),
     (((continuous_snd.continuousAt.eventually (lt_mem_nhds p))).mono fun _ h => lift_fromPolar h)⟩,
     Eventually.of_forall (fromPolar_lift ·)⟩

lemma localDiffeoAt_fromPolar (p : 0<q.2) :
    LocalDiffeoAt fromPolar q := by
 have : Nonempty (unitSphere E) := ⟨q.1⟩
 exact (inverseGerms_fromPolar p).localDiffeoAt

omit [FiniteDimensional ℝ E] in
lemma fromPolar_inj {c : unitSphere E × ℝ} (p : 0<q.2) (t : 0<c.2)
    (e : fromPolar q = fromPolar c) : q = c := by
 have : Nonempty (unitSphere E) := ⟨q.1⟩
 rw [←lift_fromPolar p, e, lift_fromPolar t]
lemma diffeoOn_fromPolar (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    DiffeoOn fromPolar {x : unitSphere E × ℝ|0<x.2} := ⟨fun _ h => localDiffeoAt_fromPolar h, fun _ a _ b => fromPolar_inj a b⟩

lemma size_unitSphere (x : unitSphere E) : localDim x + 1 = finrank ℝ E := by
 have h := (localDiffeoAt_fromPolar (q := (x, 1)) zero_lt_one).same
 simpa [localDim_split, localDim_eq_finrank] using h

lemma height_unitSphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    HasDimension (unitSphere E) (finrank ℝ E-1) := fun x => by rw [←size_unitSphere x, Nat.add_sub_cancel]

lemma localDiffeoAt_toPolar [Nonempty (unitSphere E)] (p : z ≠ 0) :
    LocalDiffeoAt toPolar z :=
 let h := (inverseGerms_fromPolar (q := toPolar z) (norm_pos_iff.mpr p)).flip
 fromPolar_lift z ▸ h.localDiffeoAt

lemma leftInverseGerm_radialDirection [Nonempty (unitSphere E)] (x : unitSphere E) :
    LeftInverseGerm Subtype.val radialDirection x :=
 ⟨.sphere_inclusion x, .radialDirection_smoothAt x.ne, Eventually.of_forall radialDirection_at⟩
lemma embeddingOn_unitSphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    EmbeddingOn (Subtype.val : unitSphere E → E) univ := ⟨fun x _ => by
     have : Nonempty (unitSphere E) := ⟨x⟩
     exact (leftInverseGerm_radialDirection x).immersionAt, Subtype.val_injective.injOn⟩

end DifferentialTopology

end

end

end OAI
