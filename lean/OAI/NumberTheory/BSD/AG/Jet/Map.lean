module

public import OAI.NumberTheory.BSD.AG.Jet.Param
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.VB.LineFactor

/-!
# Naturality of jets

The arc with values in the elliptic curve commutes with base change.
For line sections there may be a unit factor due to the raw line frames.
For the theta line there is no factor for local maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)

theorem normalized_θ (E : Geo) : (θ E).Normalized := by
  rcases θ_cases E with ⟨_, h⟩ | he
  · intro R S p f _
    ext
    apply (coord ((Curve E).map (S := S) f p)).scale_one ((coord p).map f)
      (Units.isUnit _) (h.section_z.map p f)
    · rw [h.section_x.map, Line.nsmul_factor, Units.val_pow_eq_pow_val]
    · rw [h.section_y.map, Line.nsmul_factor, Units.val_pow_eq_pow_val]
  · rw [he]
    exact Line.Normalized.zero

theorem normalized_θOver (E : Geo) (S : Space) : (θOver E S).Normalized :=
  (normalized_θ E).pull _

end OAI.NumberTheory.BSD.AG.Curve

namespace OAI.NumberTheory.BSD.AG.Jet
open RankCircuits.EC (Geo)
open PowerSeries

variable {E : Geo} {R S : LR}

/-- The test point evaluating `series`. -/
def site (P : Curve E R) : Curve.over E (Spec R) (PS R) := (C, arc P)

theorem series_eq (P : Curve E R) (s : Val (Curve.over E (Spec R))) :
    series P s = s (site P) := rfl

theorem arc_eq (P : Curve E R) :
    arc P = (Curve E).map C P + paramPoint E R := rfl

theorem arc_zero (E : Geo) (R : LR) : arc (0 : Curve E R) = paramPoint E R := by
  rw [arc_eq, Space.map_zero, zero_add]

theorem map_site (P : Curve E R) (f : R⟦X⟧ →+* S) :
    (Curve.over E (Spec R)).map (S := S) f (site P) =
      (f.comp C, (Curve E).map (f.comp C) P + (Curve E).map f (paramPoint E R)) := by
  have he : test (site P) = (Spec.map C).pair (test (arc P)) := by
    apply test_ext
    rw [test_id, Hom.pair_apply, test_id]
    rfl
  change test (site P) f = _
  rw [he, Space.map_comp (S := PS R), ← Space.map_add, ← arc_eq]
  rfl

section arc
variable [Curve.CoordAPI] [Smooth E R]

theorem map_paramPoint_of_Z (f : R⟦X⟧ →+* S) (Q : Curve E S)
    (hz : f X = Curve.Z E Q) (hn : ¬IsUnit (Curve.Z E Q)) :
    (Curve E).map f (paramPoint E R) = Q := by
  have h := Curve.hasRep_map (S := S) (paramPoint E R) f
  have hX : ¬IsUnit (Curve.Z E (paramPoint E R)) :=
    fun hu => hn (by rw [← hz, ← Z_paramPoint E R]; exact hu.map f)
  have hY := ((Curve.coord _).nonunit hX).2
  rw [Z_paramPoint, hz, hY, map_neg] at h
  exact (eq_of_Z hn (h.coords (h.raw.coord_of_nonunit hn rfl)).1.symm).symm

theorem map_constant_site (P : Curve E R) :
    (Curve.over E (Spec R)).map constantCoeff (site P) = Curve.atPt P := by
  rw [map_site, constantCoeff_comp_C, Space.map_id,
    map_paramPoint_of_Z _ 0 (by simp) (by simp), add_zero]
  rfl

theorem map_map_paramPoint (f : R →+* S) :
    (Curve E).map (map f) (paramPoint E R) = paramPoint E S := by
  have := Smooth.map E f
  apply map_paramPoint_of_Z
  · rw [map_X, Z_paramPoint]
  · rw [Z_paramPoint]
    simp [isUnit_iff_constantCoeff]

theorem map_map_site (P : Curve E R) (f : R →+* S) :
    (Curve.over E (Spec R)).map (map f) (site P) =
      baseMap E f (site ((Curve E).map (S := S) f P)) := by
  have h : (map f).comp C = C.comp f := RingHom.ext fun _ => map_C _ _
  rw [map_site, map_map_paramPoint, h]
  rw [Space.map_comp (S := S) (T := PS S) (Curve E) C f P, ← arc_eq]
  rfl

variable [Curve.NegAPI]

theorem map_rescale_paramPoint :
    (Curve E).map (rescale (-1)) (paramPoint E R) = -paramPoint E R := by
  have h := (Curve.coords_neg_nonunit (p := paramPoint E R) (by
    rw [Z_paramPoint]
    simp [isUnit_iff_constantCoeff])).1
  rw [Z_paramPoint] at h
  apply map_paramPoint_of_Z
  · rw [h, rescale_neg_one_X]
  · rw [h]
    simp [isUnit_iff_constantCoeff]

theorem map_rescale_site (P : Curve E R) :
    (Curve.over E (Spec R)).map (S := PS R) (rescale (-1)) (site P) =
      (C, (Curve E).map C P - paramPoint E R) := by
  have h : (rescale (-1 : R)).comp C = C := by
    apply RingHom.ext
    intro r
    ext n
    rw [RingHom.comp_apply, coeff_rescale, coeff_C]
    split
    · subst n; simp
    · simp
  rw [map_site, h, map_rescale_paramPoint, sub_eq_add_neg]

end arc

/-! ## Series of line sections -/

variable [Curve.CoordAPI] [Smooth E R]
variable {L : Line (Curve.over E (Spec R))} {P : Curve E R}
variable {s : Val (Curve.over E (Spec R))} {n : ℕ}

theorem isUnit_series (h : L.Section s) :
    IsUnit (series P s) ↔ IsUnit (s (Curve.atPt P)) := by
  rw [isUnit_iff_constantCoeff, ← map_constant_site, h.isUnit_map, series_eq]

theorem vanishes_one (h : L.Section s) :
    Vanishes P 1 s ↔ s (Curve.atPt P) = 0 := by
  rw [vanishes_succ, and_iff_right Vanishes.depth_zero,
    ← map_constant_site, h.map_eq_zero, coeff_zero_eq_constantCoeff_apply, series_eq]

theorem constantCoeff_series (hl : L.Normalized) (h : L.Section s) (P : Curve E R) :
    constantCoeff (series P s) = s (Curve.atPt P) := by
  have : IsLocalHom (constantCoeff (R := R.car)) :=
    ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  rw [← map_constant_site, hl.map h, series_eq]

/-- Formula also valid when the base change is not local.
The unit factor is from raw frames. -/
theorem series_baseMap (h : L.Section s) (P : Curve E R) (f : R →+* S) :
    series ((Curve E).map (S := S) f P) ((baseMap E f).val s) =
      (L.factor (S := PS S) (site P) (map f)).val * map f (series P s) := by
  rw [series_eq, Hom.val_apply, ← map_map_site, h.map, series_eq]

theorem series_local (hl : L.Normalized) (h : L.Section s) (P : Curve E R)
    (f : R →+* S) [IsLocalHom f] :
    series ((Curve E).map (S := S) f P) ((baseMap E f).val s) = map f (series P s) := by
  rw [series_baseMap h, hl, Units.val_one, one_mul]

theorem trunc_local (hl : L.Normalized) (h : L.Section s) (P : Curve E R)
    (f : R →+* S) [IsLocalHom f] (n : ℕ) :
    trunc ((Curve E).map (S := S) f P) n ((baseMap E f).val s) =
      fun i => f (trunc P n s i) := by
  ext i
  rw [trunc_apply, series_local hl h, coeff_map, trunc_apply]

theorem vanishes_baseMap (h : L.Section s) (f : R →+* S) :
    Vanishes ((Curve E).map (S := S) f P) n ((baseMap E f).val s) ↔
      ∀ i, f (trunc P n s i) = 0 := by
  rw [vanishes_iff_dvd, series_baseMap h, Units.dvd_mul_left, X_pow_dvd_iff]
  simp only [coeff_map, trunc_apply, Fin.forall_iff]

theorem Vanishes.baseMap (hs : Vanishes P n s) (h : L.Section s) (f : R →+* S) :
    Vanishes ((Curve E).map (S := S) f P) n ((baseMap E f).val s) := by
  rw [vanishes_baseMap h, hs]
  exact fun _ => map_zero f

theorem vanishes_baseMap_injective (h : L.Section s)
    {f : R →+* S} (hf : Function.Injective f) :
    Vanishes ((Curve E).map (S := S) f P) n ((baseMap E f).val s) ↔ Vanishes P n s := by
  rw [vanishes_baseMap h]
  simp only [map_eq_zero_iff f hf, Vanishes, funext_iff, Pi.zero_apply]

theorem series_minus [Curve.NegAPI] (hl : L.Normalized) (h : L.Section s)
    (P : Curve E R) :
    s (R := PS R) (C, (Curve E).map C P - paramPoint E R) =
      rescale (-1) (series P s) := by
  have : IsLocalHom (rescale (-1 : R)) := by
    constructor
    intro a ha
    rw [isUnit_iff_constantCoeff] at ha ⊢
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply] at ha
  rw [← map_rescale_site, hl.map h, series_eq]

theorem vanishes_mul_iff (h : L.Section s) (hu : IsUnit (s (Curve.atPt P)))
    {t : Val (Curve.over E (Spec R))} :
    Vanishes P n (s*t) ↔ Vanishes P n t := by
  rw [vanishes_iff_dvd, map_mul, ((isUnit_series h).mpr hu).dvd_mul_left,
    vanishes_iff_dvd]

omit [Curve.CoordAPI] [Smooth E R] in
theorem series_shift (s : Val (Curve.over E (Spec R))) (P Q : Curve E R) :
    series P ((Curve.shift (test Q)).val s) = series (P + Q) s := by
  rw [series_apply, Hom.val_apply, Curve.shift_apply, series_apply]
  change s (_, arc P + (Curve E).map C Q) = _
  rw [arc_eq, arc_eq, Space.map_add, add_right_comm]

/-! ## Vanishing depth is divisibility -/

open Curve

omit [Curve.CoordAPI] [Smooth E R] in
theorem zeta_eq (P : Curve E R) : zeta P = pointZ (test P) := rfl

omit [Curve.CoordAPI] [Smooth E R] in
private theorem test_zero :
    test (0 : Curve E R) = 0 := by
  apply test_ext
  rw [test_id]
  rfl

omit [Curve.CoordAPI] [Smooth E R] in
@[simp] theorem zeta_zero :
    zeta (0 : Curve E R) = ZOver E (Spec R) := by
  rw [zeta_eq, test_zero, pointZ_zero]

theorem series_ZOver (E : Geo) (R : LR) [Smooth E R] :
    series (0 : Curve E R) (ZOver E (Spec R)) = PowerSeries.X := by
  rw [← zeta_zero, series_zeta]

variable [DivisorAPI]

theorem Vanishes.divide (hv : Vanishes P n s) (hs : L.Section s) :
    ∃ t, (L - n • pointLine (test P)).Section t ∧ s = zeta P ^ n * t := by
  induction n generalizing L s with
  | zero => exact ⟨s, by simpa using hs, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,e⟩ := divide_atPt P hs ((vanishes_one hs).mp (hv.mono (by omega)))
    rw [← zeta_eq] at e
    rw [e, vanishes_zeta_mul] at hv
    obtain ⟨t,ht,f⟩ := ih hv hu
    refine ⟨t, ?_, ?_⟩
    · rwa [succ_nsmul', ← sub_sub]
    · rw [e, f, pow_succ', mul_assoc]

theorem vanishes_iff_divide (hs : L.Section s) :
    Vanishes P n s ↔
      ∃ t, (L - n • pointLine (test P)).Section t ∧ s = zeta P ^ n * t :=
  ⟨fun h => h.divide hs, by rintro ⟨_,_,rfl⟩; exact vanishes_of_zeta_pow n⟩

theorem vanishes_zero_iff (hs : L.Section s) :
    Vanishes (0 : Curve E R) n s ↔
      ∃ t, (L - n • θOver E (Spec R)).Section t ∧ s = ZOver E (Spec R) ^ n * t := by
  rw [vanishes_iff_divide hs, zeta_zero, test_zero, pointLine_zero]

end OAI.NumberTheory.BSD.AG.Jet
