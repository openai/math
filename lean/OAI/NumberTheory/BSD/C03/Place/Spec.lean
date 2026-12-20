module
public import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.LinkCut
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Rational and extended specialization -/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) {t : ℝ} {B D : A.Bundle}

theorem red_eq_of_dlen {X : A.C.Obj} {U V : ((v.red t).obj X).Cut}
    (h : U ≤ V) (he : A.dlen U = A.dlen V) : U = V :=
  A.eq_of_dlen h ((v.len_red U).trans (v.len_red V).symm) he.ge

theorem eq_map_of_dlen {X : B.Cut} {U : (v.R t B).Cut} {V : (v.R t D).Cut}
    (f : B ⟶ᵦ D) (hf : Injective f.fiber) (hi : Injective ((v.red t).map f.obj))
    (hu : A.dlen U = v.n * (max t 0) * len X)
    (hv : A.dlen V = v.n * (max t 0) * len (f.fiber.map X))
    (h : ((v.red t).map f.obj).map U ≤ V) :
    V = ((v.red t).map f.obj).map U :=
  (v.red_eq_of_dlen h (by
    rw [A.dlen_map_of_injective hi, hu, hv, Hom.len_map_of_injective hf])).symm

theorem dlen_ker_of_surjective {f : B ⟶ᵦ D}
    (hf : Surjective f.fiber) (hs : Surjective ((v.red t).map f.obj)) :
    A.dlen (((v.red t).map f.obj).ker) = v.n * (max t 0) * len f.fiber.ker := by
  rw [Hom.len_ker_eq_sub, Hom.rk_of_surjective hf, mul_sub]
  change _ = _ * B.rank - _ * D.rank
  rw [← v.degree_R t B, ← v.degree_R t D, eq_sub_iff_add_eq, add_comm,
    ← A.dlen_top (X := v.R t D), ← Hom.range_eq_top.mpr hs]
  exact A.dlen_range_add_ker _

theorem eq_comap_of_dlen {Y : D.Cut} {U : (v.R t B).Cut} {V : (v.R t D).Cut}
    (f : B ⟶ᵦ D) (hf : Surjective f.fiber) (hs : Surjective ((v.red t).map f.obj))
    (hv : A.dlen V = v.n * (max t 0) * len Y)
    (hu : A.dlen U = v.n * (max t 0) * len (f.fiber.comap Y))
    (h : ((v.red t).map f.obj).map U ≤ V) :
    U = ((v.red t).map f.obj).comap V :=
  v.red_eq_of_dlen ((Hom.gc _ _ _).mp h) (by
    rw [A.dlen_comap_of_surjective hs, hv, hu, v.dlen_ker_of_surjective hf hs,
      ← Hom.rank, Hom.map_comap_of_surjective hf, inf_eq_right.mpr (f.fiber.ker_le_comap Y), mul_add])

/-! ## Rational specialization -/

variable (t) {X : B.Cut} {Y : D.Cut}

@[simp] theorem sp_bot (B : A.Bundle) : v.sp t B ⊥ = ⊥ := by
  simp [sp]

@[simp] theorem sp_top (B : A.Bundle) : v.sp t B ⊤ = ⊤ := by
  simp [sp]

theorem sp_mono {Z : B.Cut} (hz : B.Good Z) (h : X ≤ Z) :
    v.sp t B X ≤ v.sp t B Z :=
  (v.red t).cut_mono (B.sat_mono hz h)

theorem map_sp_le (f : B ⟶ᵦ D) (hx : B.Good X) (hy : D.Good Y)
    (h : f.fiber.map X ≤ Y) :
    ((v.red t).map f.obj).map (v.sp t B X) ≤ v.sp t D Y :=
  (v.red t).map_le_cut ((f.map_le_sat_iff hx hy).mpr h)

theorem map_sp (f : B ⟶ᵦ D) (hx : B.Good X) :
    ((v.red t).map f.obj).map (v.sp t B X) ≤ v.sp t D (f.fiber.map X) :=
  v.map_sp_le t f hx (hx.map f) le_rfl

theorem sp_map_of_ker_le (f : B ⟶ᵦ D) (h : f.IsStrict) (hk : f.fiber.ker ≤ X) :
    v.sp t D (f.fiber.map X) = ((v.red t).map f.obj).map (v.sp t B X) := by
  rw [sp, sp, h.sat_map_of_ker_le hk, AddFun.cut_map]

theorem sp_map (f : B ⟶ᵦ D) (h : f.IsStrict) (hf : Injective f.obj) (X : B.Cut) :
    v.sp t D (f.fiber.map X) = ((v.red t).map f.obj).map (v.sp t B X) := by
  rw [sp, sp, f.sat_map h hf, AddFun.cut_map]

theorem sp_comap (f : B ⟶ᵦ D) (hf : Surjective f.obj) (hy : D.Good Y) :
    v.sp t B (f.fiber.comap Y) = ((v.red t).map f.obj).comap (v.sp t D Y) :=
  v.eq_comap_of_dlen f (f.surjective_fiber hf) ((v.red t).map_surjective hf)
    (v.dlen_sp t hy) (v.dlen_sp t (hy.comap f))
    (v.map_sp_le t f (hy.comap f) hy ((f.fiber.gc _ _).mpr le_rfl))

theorem sp_map_iso (e : B ≅ᵦ D) (X : B.Cut) :
    v.sp t D (e.fiber.hom.map X) = ((v.red t).map e.obj.hom).map (v.sp t B X) :=
  v.sp_map t e.hom e.isStrict e.obj.bijective.1 X

theorem sp_range (f : B ⟶ᵦ D) (h : f.IsStrict) :
    v.sp t D f.fiber.range = ((v.red t).map f.obj).range := by
  rw [sp, h.sat_range, AddFun.cut_range]

theorem sp_ker_le (f : B ⟶ᵦ D) :
    v.sp t B f.fiber.ker ≤ ((v.red t).map f.obj).ker := by
  erw [← Hom.comap_bot, ← Hom.gc, ← v.sp_bot t D]
  exact v.map_sp_le t f f.good_ker D.good_bot ((f.fiber.gc _ _).mpr le_rfl)

theorem sp_ker (f : B ⟶ᵦ D) (h : f.IsStrict) :
    v.sp t B f.fiber.ker = ((v.red t).map f.obj).ker := by
  apply v.red_eq_of_dlen (v.sp_ker_le t f)
  rw [v.dlen_sp t f.good_ker, Hom.len_ker_eq_sub, mul_sub]
  change _ * B.rank - _ * len f.fiber.range = _
  rw [← v.degree_R, ← v.dlen_sp t f.good_range, v.sp_range t f h, sub_eq_iff_eq_add',
    A.dlen_range_add_ker]

theorem sp_incl_map (hx : B.Good X) (U : X.sub.Cut) :
    v.sp t B (X.incl.map U) =
      ((v.red t).map (B.sat X).incl).map (v.sp t (B.sub X hx) U) :=
  v.sp_map t (B.incl X hx) (B.isStrict_incl hx) (B.sat X).incl_injective U

theorem sp_proj_comap (hx : B.Good X) {U : X.quot.Cut} (hu : (B.quot X hx).Good U) :
    v.sp t B (X.proj.comap U) =
      ((v.red t).map (B.sat X).proj).comap (v.sp t (B.quot X hx) U) :=
  v.sp_comap t (B.proj X hx) (B.sat X).proj_surjective hu

theorem red_range_incl (B : A.Bundle) (X : B.Cut) :
    ((v.red t).map (B.sat X).incl).range = v.sp t B X := rfl

theorem red_ker_proj (B : A.Bundle) (X : B.Cut) :
    ((v.red t).map (B.sat X).proj).ker = v.sp t B X :=
  ((v.red t).map_rexact (B.sat X).short.rexact).1.symm

end OAI.NumberTheory.BSD.AC.BarePlace

namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) {B D : A.Bundle}

@[simp] theorem spec_bot (B : A.Bundle) : v.spec t B ⊥ = ⊥ :=
  (v.red_eq_of_dlen bot_le (by simp [v.dlen_spec])).symm

@[simp] theorem spec_top (B : A.Bundle) : v.spec t B ⊤ = ⊤ :=
  v.red_eq_of_dlen le_top (by rw [dlen_spec, A.dlen_top]; exact (v.degree_R t B).symm)

theorem map_spec (f : B ⟶ᵦ D) (X : B.Cut) :
    ((v.red t).map f.obj).map (v.spec t B X) ≤ v.spec t D (f.fiber.map X) :=
  v.map_spec_le t f le_rfl

theorem spec_map_of_injective (f : B ⟶ᵦ D) (hf : Injective f.fiber)
    (hi : Injective ((v.red t).map f.obj)) (X : B.Cut) :
    v.spec t D (f.fiber.map X) = ((v.red t).map f.obj).map (v.spec t B X) :=
  v.eq_map_of_dlen f hf hi (v.dlen_spec t B X) (v.dlen_spec t D _) (v.map_spec t f X)

theorem spec_map (f : B ⟶ᵦ D) (h : f.IsStrict) (hf : Injective f.obj) (X : B.Cut) :
    v.spec t D (f.fiber.map X) = ((v.red t).map f.obj).map (v.spec t B X) :=
  v.spec_map_of_injective t f (f.injective_iff.mpr hf) (v.red_injective_of_strict t h hf) X

theorem spec_map_iso (e : B ≅ᵦ D) (X : B.Cut) :
    v.spec t D (e.fiber.hom.map X) = ((v.red t).map e.obj.hom).map (v.spec t B X) :=
  v.spec_map t e.hom e.isStrict e.obj.bijective.1 X

theorem spec_comap_of_surjective (f : B ⟶ᵦ D) (hf : Surjective f.fiber)
    (hs : Surjective ((v.red t).map f.obj)) (Y : D.Cut) :
    v.spec t B (f.fiber.comap Y) = ((v.red t).map f.obj).comap (v.spec t D Y) :=
  v.eq_comap_of_dlen f hf hs (v.dlen_spec t D Y) (v.dlen_spec t B _)
    (v.map_spec_le t f ((f.fiber.gc _ _).mpr le_rfl))

theorem spec_comap (f : B ⟶ᵦ D) (hf : Surjective f.obj) (Y : D.Cut) :
    v.spec t B (f.fiber.comap Y) = ((v.red t).map f.obj).comap (v.spec t D Y) :=
  v.spec_comap_of_surjective t f (f.surjective_fiber hf) ((v.red t).map_surjective hf) Y

theorem spec_comap_iso (e : B ≅ᵦ D) (Y : D.Cut) :
    v.spec t B (e.fiber.hom.comap Y) = ((v.red t).map e.obj.hom).comap (v.spec t D Y) :=
  v.spec_comap t e.hom e.obj.bijective.2 Y

theorem spec_incl_map {X : B.Cut} (hx : B.Good X) (U : X.sub.Cut) :
    v.spec t B (X.incl.map U) =
      ((v.red t).map (B.sat X).incl).map (v.spec t (B.sub X hx) U) :=
  v.spec_map t (B.incl X hx) (B.isStrict_incl hx) (B.sat X).incl_injective U

theorem spec_proj_comap {X : B.Cut} (hx : B.Good X) (U : X.quot.Cut) :
    v.spec t B (X.proj.comap U) =
      ((v.red t).map (B.sat X).proj).comap (v.spec t (B.quot X hx) U) :=
  v.spec_comap t (B.proj X hx) (B.sat X).proj_surjective U

/-- The extended specialization really extends rational specialization. -/
theorem spec_eq_sp {X : B.Cut} (hx : B.Good X) :
    v.spec t B X = v.sp t B X := by
  have h := v.spec_incl_map t hx ⊤
  rwa [Hom.map_top, Cut.range_incl, spec_top, Hom.map_top] at h

theorem sp_le_spec (B : A.Bundle) (X : B.Cut) : v.sp t B X ≤ v.spec t B X := by
  by_cases h : B.Good X
  · exact (v.spec_eq_sp t h).ge
  · rw [BarePlace.sp, B.sat_of_not_good h, AddFun.cut_bot]
    exact bot_le

theorem spec_range (f : B ⟶ᵦ D) (h : f.IsStrict) :
    v.spec t D f.fiber.range = ((v.red t).map f.obj).range := by
  rw [v.spec_eq_sp t f.good_range, v.sp_range t f h]

theorem spec_ker (f : B ⟶ᵦ D) (h : f.IsStrict) :
    v.spec t B f.fiber.ker = ((v.red t).map f.obj).ker := by
  rw [v.spec_eq_sp t f.good_ker, v.sp_ker t f h]

theorem spec_map_of_ker_le (f : B ⟶ᵦ D) (h : f.IsStrict)
    {X : B.Cut} (hk : f.fiber.ker ≤ X) :
    v.spec t D (f.fiber.map X) = ((v.red t).map f.obj).map (v.spec t B X) := by
  symm
  apply v.red_eq_of_dlen (v.map_spec t f X)
  rw [A.dlen_map, ← v.spec_ker t f h, inf_eq_right.mpr (v.spec_mono t B hk), dlen_spec,
    dlen_spec, dlen_spec, ← mul_sub]
  have hx := f.fiber.rank X
  rw [inf_eq_right.mpr hk] at hx
  rw [← hx, add_sub_cancel_right]

theorem spec_comap_of_le_range (f : B ⟶ᵦ D) (h : f.IsStrict)
    {Y : D.Cut} (hy : Y ≤ f.fiber.range) :
    v.spec t B (f.fiber.comap Y) = ((v.red t).map f.obj).comap (v.spec t D Y) := by
  have e := v.spec_map_of_ker_le t f h (f.fiber.ker_le_comap Y)
  rw [Hom.map_comap, inf_eq_right.mpr hy] at e
  rw [e, Hom.comap_map, ← v.spec_ker t f h,
    sup_eq_right.mpr (v.spec_mono t B (f.fiber.ker_le_comap Y))]

end OAI.NumberTheory.BSD.AC.Place

/-! ## Products -/

namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ)

theorem spec_prod (B D : A.Bundle) (X : B.Cut) (Y : D.Cut) :
    v.spec t (B ×ᵦ D) (X.prod Y) = ((v.red t).prodIso B.obj D.obj).hom.comap
      ((v.spec t B X).prod (v.spec t D Y)) := by
  apply v.red_eq_of_dlen
  · intro x hx
    exact ⟨Hom.map_le.mp (v.map_spec_le t (B.fst D) (fst_map_prod X Y).le) hx,
      Hom.map_le.mp (v.map_spec_le t (B.snd D) (snd_map_prod X Y).le) hx⟩
  · erw [A.dlen_iso_comap, A.dlen_prod, dlen_spec, dlen_spec, dlen_spec,
      Cut.len_prod, mul_add]

theorem spec_pi {ι : Type} [Finite ι] (B : ι → A.Bundle) (X : ∀ i, (B i).Cut) :
    v.spec t (Bundle.pi B) (Cut.pi X) = ((v.red t).piIso (fun i => (B i).obj)).hom.comap
      (Cut.pi fun i => v.spec t (B i) (X i)) := by
  apply v.red_eq_of_dlen
  · intro x hx i
    exact Hom.map_le.mp (v.map_spec_le t (Bundle.eval B i) (Cut.eval_map_pi X i).le) hx
  · let := Fintype.ofFinite ι
    erw [A.dlen_iso_comap, A.dlen_pi, dlen_spec, Cut.len_pi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (v.dlen_spec t _ _).symm

end OAI.NumberTheory.BSD.AC.Place

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) (t : ℝ)

theorem sp_prod (B D : A.Bundle) {X : B.Cut} {Y : D.Cut} (hx : B.Good X) (hy : D.Good Y) :
    v.sp t (B ×ᵦ D) (X.prod Y) = ((v.red t).prodIso B.obj D.obj).hom.comap
      ((v.sp t B X).prod (v.sp t D Y)) := by
  apply v.red_eq_of_dlen
  · intro z hz
    exact ⟨Hom.map_le.mp (v.map_sp_le t (B.fst D) (hx.prod hy) hx (fst_map_prod X Y).le) hz,
      Hom.map_le.mp (v.map_sp_le t (B.snd D) (hx.prod hy) hy (snd_map_prod X Y).le) hz⟩
  · erw [A.dlen_iso_comap, A.dlen_prod, v.dlen_sp t (hx.prod hy),
      v.dlen_sp t hx, v.dlen_sp t hy, Cut.len_prod, mul_add]

theorem sp_pi {ι : Type} [Finite ι] (B : ι → A.Bundle) {X : ∀ i, (B i).Cut}
    (hx : ∀ i, (B i).Good (X i)) :
    v.sp t (Bundle.pi B) (Cut.pi X) = ((v.red t).piIso (fun i => (B i).obj)).hom.comap
      (Cut.pi fun i => v.sp t (B i) (X i)) := by
  have h := (Bundle.good_pi B).mpr hx
  apply v.red_eq_of_dlen
  · intro z hz i
    exact Hom.map_le.mp (v.map_sp_le t (Bundle.eval B i) h (hx i) (Cut.eval_map_pi X i).le) hz
  · let := Fintype.ofFinite ι
    erw [A.dlen_iso_comap, A.dlen_pi, v.dlen_sp t h, Cut.len_pi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (v.dlen_sp t (hx i)).symm

end OAI.NumberTheory.BSD.AC.BarePlace
