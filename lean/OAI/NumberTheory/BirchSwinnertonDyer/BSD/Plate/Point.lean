module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Foundation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public noncomputable section

/-!
# Local orientations

* `o.point x m`: the positive local orientation generator (with
  coefficient m) in cohomology supported at x.
* `o.pointC x m`: its image in compactly supported cohomology.

Concentrated in degree dim(x), natural under coefficient change and
positive open embeddings, product compatible. `o.point` also pulls by
local positive isomorphisms. `o.pointC` locally constant; it fully
describes compactly supported cohomology for Euclidean space.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Set _root_.Topology Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y}
  {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]

namespace Sing

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem fiberAt {f : X → Y} (hf : Injective f) (x : X) :
    f ⁻¹' {f x} = {x} :=
  Set.ext fun _ => hf.eq_iff

theorem kPullIn_singleton_qi [T4Space Y] {f : X → Y}
    (hf : IsOpenEmbedding f) (x : X) (M : Type) [AddCommGroup M] :
    (kPullIn hf.continuous (fiberAt hf.injective x).subset M).QI :=
  kPullIn_qi hf isClosed_singleton (singleton_subset_iff.mpr ⟨_,rfl⟩) (fiberAt hf.injective x) _

theorem bCompactPush_pack [T4Space Y] {f : X → Y} (hf : IsOpenEmbedding f)
    (x : X) (b : BettiIn {f x} M) :
    bCompactPush hf M (pack x M ((kPullIn hf.continuous (fiberAt hf.injective x).subset M).H b))
      = pack (f x) M b :=
  bCompactPush_excise hf _ (singleton_subset_iff.mpr ⟨_,rfl⟩) _ _ _

theorem pack_bijective_of_homeomorph [T4Space Y] (e : X ≃ₜ Y)
    (x : X) (h : Bijective (pack (e x) M)) :
    Bijective (pack x M) := by
  have he := e.isOpenEmbedding
  apply (Bijective.of_comp_iff _ (kPullIn_singleton_qi he x M)).mp
  apply ((bCompactPush_bijective he e.surjective M).of_comp_iff' _).mp
  rwa [← funext (bCompactPush_pack (M := M) he x)] at h

theorem pack_bijective_euclidean {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : X ≃ₜ E)
    (x : X) (M : Type) [AddCommGroup M] :
    Bijective (pack x M) := by
  obtain ⟨F,_,_,_,_,_,hd,-,hb⟩ := Stage.Orientation.template (Module.finrank ℝ E)
  let h := e.trans (ContinuousLinearEquiv.ofFinrankEq hd.symm).toHomeomorph
  exact pack_bijective_of_homeomorph (h.trans (.subRight (h x))) x
    (by change Bijective (pack (h x - h x) M); rw [sub_self]; exact hb M)

end Sing

namespace Stage.Orientation

open Sing

theorem Calibration.push_pos (C : Calibration)
    (o : A.Orientation) (p : B.Orientation)
    {f : X → Y} (w : A.Window B f) (h : o.Preserves p f)
    (a : CompactBetti X ℤ) :
    C.J p (bCompactPush w.openEmbedding ℤ a) = C.J o a := by
  rw [C.push o p w 1 (by simp only [Int.cast_one]; exact h), one_smul]

theorem Plumb.transport
    {o : A.Orientation} {p : B.Orientation}
    {x : X} {z : BettiIn {x} ℤ} (hz : Plumb o x z)
    {f : X → Y} (w : A.Window B f) (h : o.Preserves p f) :
    ∃ z', Plumb p (f x) z' := by
  have := B.metrizableSpace
  have he := w.openEmbedding
  have hb := kPullIn_singleton_qi he x ℤ
  obtain ⟨t,rfl⟩ := hb.surjective z
  refine ⟨t, ?_, fun M _ => ?_, fun C => ?_⟩
  · rw [← w.dim_eq]
    exact DG.Hom.deg_of₀ _ hb.injective hz.deg
  · apply (Bijective.of_comp_iff' (kPullIn_singleton_qi he x M) _).mp
    have h0 := hz.bijective M
    rwa [← funext (kPull_infuse (M := M) he.continuous
      (tendsto_outside.mpr (fiberAt he.injective x).subset) t)] at h0
  · rw [← bCompactPush_pack he x t, C.push_pos o p w h, hz.norm]

theorem exists_plumb (o : A.Orientation) (x : X) :
    ∃ z, Plumb o x z := by
  obtain ⟨E,_,_,_,a,z,hd,hz,-⟩ := template (A.dim x)
  obtain ⟨f,w,h,rfl,-⟩ := o.exists_window a (Filter.univ_mem (f := 𝓝 x)) hd.symm
  exact hz.transport w h

variable (o : A.Orientation) (p : B.Orientation)

-- Opacity guard (performance only).
noncomputable opaque pointStore (x : X) :
    { f : M →+ BettiIn {x} M // f = infuse (o.exists_plumb x).choose M } :=
  ⟨_,rfl⟩

/-- The positive local orientation class. -/
def point (x : X) : M →+ BettiIn {x} M :=
  (o.pointStore x).val

private theorem point_eq (x : X) :
    o.point x = infuse (o.exists_plumb x).choose M :=
  (o.pointStore x).property

theorem plumb_point (x : X) : Plumb o x (o.point x (1:ℤ)) := by
  rw [point_eq, infuse_one]
  exact (o.exists_plumb x).choose_spec

theorem infuse_point (x : X) :
    infuse (o.point x (1:ℤ)) M = o.point x := by
  simp [point_eq]

theorem deg_point (x : X) (m : M) :
    (BettiIn {x} M).Deg (A.dim x) (o.point x m) := by
  rw [point_eq]
  exact deg_infuse (o.exists_plumb x).choose_spec.deg _

theorem point_bijective (x : X) (M : Type) [AddCommGroup M] :
    Bijective (o.point (M := M) x) := by
  rw [point_eq]
  exact (o.exists_plumb x).choose_spec.bijective M

include o in
theorem singleton_single (x : X) (M : Type) [AddCommGroup M] :
    (BettiIn {x} M).Single (A.dim x) := by
  intro a
  obtain ⟨_,rfl⟩ := (o.point_bijective x M).surjective a
  exact deg_point ..

theorem kCoeff_point (x : X) (u : M →+ N) (m : M) :
    (kCoeff _ u).H (o.point x m) = o.point x (u m) := by
  rw [point_eq,point_eq]
  exact kCoeff_infuse ..

theorem point_smul [Module R M] (x : X) (r : R) (m : M) :
    o.point x (r • m) = r • o.point x m := by
  rw [← kCoeff_scale_H, kCoeff_point]; rfl

variable {f : X → Y}

private theorem pull_point_window
    (w : A.Window B f) (s : ℤ) (h : ∀ x, o.SignedAt p f x s) (x : X) (m : M) :
    (kPullIn w.continuous (fiberAt w.inj x).subset M).H (p.point (f x) m)
      = s • o.point x m := by
  have := B.metrizableSpace
  have sq : s*s = 1 := by exact_mod_cast (h x).sq
  obtain ⟨C⟩ := exists_calibration
  have hu : (kPullIn w.continuous (fiberAt w.inj x).subset ℤ).H (p.point (f x) (1:ℤ))
      = s • o.point x (1:ℤ) := by
    apply (o.plumb_point x).J_injective C
    dsimp only
    rw [map_zsmul, map_zsmul, (o.plumb_point x).norm,
      ← (p.plumb_point (f x)).norm C,
      ← bCompactPush_pack w.openEmbedding x, C.push o p w s h,
      ← mul_smul, sq, one_smul]
  simpa only [hu,infuse_zsmul,infuse_point] using
    kPull_infuse w.continuous (tendsto_outside.mpr (fiberAt w.inj x).subset)
      (p.point (f x) (1:ℤ)) m

/-- Point class pulls back across local isomorphisms, with sign. -/
theorem kPullIn_point_signed
    (hf : Continuous f) {x : X} {y : Y} (he : f ⁻¹' {y} = {x})
    (s : ℤ) (hs : o.SignedAt p f x s) (m : M) :
    (kPullIn hf he.subset M).H (p.point y m) = s • o.point x m := by
  obtain rfl : f x = y := he.symm.subset rfl
  -- Restrict to a window witnessing the germ.
  obtain ⟨u,hu⟩ := hs.localIso
  have hm : {t | o.SignedAt p f t s} ∈ 𝓝 x := hs.eventually
  obtain ⟨e, hx, -, rfl, -⟩ := hu.exists_map
  obtain ⟨b,hb,op,hx⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds hx) hm)
  let U : Opens X := ⟨b,op⟩
  let z : U := ⟨x,hx⟩
  have hsign (t : U) :
      (o.cut U).SignedAt p (e ∘ Subtype.val) t s := by
    simpa only [one_mul, Function.comp_def] using SignedAt.trans (o.preserves_cut U t) (hb t.2).2
  have w : (A.cut U).Window B (e ∘ Subtype.val) :=
    ⟨fun a b eq => Subtype.ext (e.injOn (hb a.2).1 (hb b.2).1 eq),
      fun t => (hsign t).localIso⟩
  have := A.metrizableSpace
  apply (kPullIn_singleton_qi (A.window_cut U).openEmbedding z M).injective
  rw [kPull_kPull_H, map_zsmul]
  rw [(o.cut U).pull_point_window o (A.window_cut U) 1
    (by simp only [Int.cast_one]; exact o.preserves_cut U) z m, one_smul]
  exact (o.cut U).pull_point_window p w s hsign z m

theorem kPullIn_point
    (hf : Continuous f) {x : X} {y : Y} (he : f ⁻¹' {y} = {x})
    (hs : o.PreservesAt p f x) (m : M) :
    (kPullIn hf he.subset M).H (p.point y m) = o.point x m := by
  rw [o.kPullIn_point_signed p hf he 1 (by simp only [Int.cast_one]; exact hs), one_smul]

/-- The point class in compact supports. -/
def pointC (x : X) : M →+ CompactBetti X M :=
  (pack x M).toAddMonoidHom.comp (o.point x)

theorem pointC_eq (x : X) (m : M) :
    o.pointC x m = pack x M (o.point x m) := rfl

theorem deg_pointC (x : X) (m : M) :
    (CompactBetti X M).Deg (A.dim x) (o.pointC x m) :=
  (pack x M).deg₀ (o.deg_point x m)

theorem kCoeff_pointC (x : X) (u : M →+ N) (m : M) :
    (kCoeff _ u).H (o.pointC x m) = o.pointC x (u m) := by
  rw [pointC_eq, ← pack_kCoeff, kCoeff_point, pointC_eq]

theorem pointC_smul [Module R M] (x : X) (r : R) (m : M) :
    o.pointC x (r • m) = r • o.pointC x m := by
  rw [← kCoeff_scale_H, kCoeff_pointC]; rfl

theorem infuse_pointC (x : X) :
    infuse (o.pointC x (1:ℤ)) M = o.pointC x := by
  ext
  rw [pointC_eq, ← kIncl_infuse, infuse_point, pointC_eq]

theorem bCompactPush_pointC_signed (hf : IsOpenEmbedding f)
    (x : X) (s : ℤ) (hs : o.SignedAt p f x s) (m : M) :
    bCompactPush hf M (o.pointC x m) = s • p.pointC (f x) m := by
  have := B.metrizableSpace
  have sq : s*s = 1 := by exact_mod_cast hs.sq
  rw [pointC_eq, pointC_eq, ← bCompactPush_pack hf,
    o.kPullIn_point_signed p _ (fiberAt hf.injective x) s hs, map_zsmul, map_zsmul,
    ← mul_smul, sq, one_smul]

theorem bCompactPush_pointC (hf : IsOpenEmbedding f)
    (x : X) (hs : o.PreservesAt p f x) (m : M) :
    bCompactPush hf M (o.pointC x m) = p.pointC (f x) m := by
  rw [o.bCompactPush_pointC_signed p hf x 1 (by simp only [Int.cast_one]; exact hs), one_smul]

theorem Calibration.pointC (C : Calibration) (x : X) :
    C.J o (o.pointC x (1:ℤ)) = 1 :=
  (o.plumb_point x).norm C

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a Euclidean cell, `pointC` classifies compactly supported cohomology. -/
theorem pointC_bijective_euclidean (e : X ≃ₜ E)
    (x : X) (M : Type) [AddCommGroup M] :
    Bijective (o.pointC (M := M) x) :=
  (pack_bijective_euclidean e x M).comp (o.point_bijective x M)

private theorem pointC_eq_euclidean (e : X ≃ₜ E) (x y : X) (m : M) :
    o.pointC x m = o.pointC y m := by
  have key : o.pointC x (1:ℤ) = o.pointC y (1:ℤ) := by
    obtain ⟨C⟩ := exists_calibration
    obtain ⟨t,ht⟩ := (pack_bijective_euclidean e x ℤ).surjective (o.pointC y (1:ℤ))
    have : o.point x (1:ℤ) = t := (o.plumb_point x).J_injective C (by
      dsimp only; rw [ht, C.pointC, (o.plumb_point x).norm])
    rw [pointC_eq, this, ht]
  rw [← infuse_pointC, key, infuse_pointC]

theorem pointC_locally_constant (M : Type) [AddCommGroup M] :
    IsLocallyConstant (o.pointC (M := M)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨f,w,h,e,-⟩ := o.exists_tuple (Filter.univ_mem (f := 𝓝 x))
  refine Filter.eventually_of_mem (w.isOpen_range.mem_nhds ⟨0,e⟩) ?_
  rintro _ ⟨y,rfl⟩
  ext m
  refine Eq.trans ?_ (congrArg (fun x => o.pointC x m) e)
  rw [← bCompactPush_pointC _ _ w.openEmbedding _ (h y),
    ← bCompactPush_pointC _ _ w.openEmbedding _ (h 0),
    pointC_eq_euclidean _ (Homeomorph.refl _) y 0]

theorem pointC_const [PreconnectedSpace X] (x y : X) (m : M) :
    o.pointC x m = o.pointC y m := by
  rw [(o.pointC_locally_constant M).apply_eq_of_preconnectedSpace x y]

theorem kOuter_point_int (x : X) (y : Y) :
    (kOuter (outside_pair x y) ℤ).H (o.point x (1:ℤ)) (p.point y (1:ℤ)) =
      (o.prod p).point (x,y) (1:ℤ) := by
  obtain ⟨C⟩ := exists_calibration
  apply ((o.prod p).plumb_point (x,y)).J_injective C
  dsimp only
  rw [pack_outerWith, C.outer, (o.plumb_point x).norm, (p.plumb_point y).norm,
    ((o.prod p).plumb_point (x,y)).norm, one_mul]

theorem kOuter_point {L : Type} [AddCommGroup L]
    (x : X) (y : Y) (u : M →+ N →+ L) (m : M) (n : N) :
    (kOuterWith (outside_pair x y) u).H (o.point x m) (p.point y n) =
      (o.prod p).point (x,y) (u m n) := by
  rw [← infuse_point o, ← infuse_point p, kOuter_infuse, kOuter_point_int, infuse_point]

theorem compactOuter_pointC {L : Type} [AddCommGroup L]
    (x : X) (y : Y) (u : M →+ N →+ L) (m : M) (n : N) :
    (compactOuterWith X Y u).H (o.pointC x m) (p.pointC y n) =
      (o.prod p).pointC (x,y) (u m n) := by
  rw [pointC_eq, pointC_eq, ← pack_outerWith, kOuter_point, pointC_eq]

theorem point_zero_line : Axis.line.room.point 0 (1:ℤ) = Ray.spark := by
  obtain ⟨C⟩ := exists_calibration
  apply (Axis.line.room.plumb_point 0).J_injective C
  dsimp only
  rw [C.line, (Axis.line.room.plumb_point 0).norm]

section

variable [Subsingleton X]

theorem point_seed (x : X) (m : M) :
    o.point x m = (kFull (outside_singleton x) M).H (bCnst X M m) := by
  have eq : o.point x (1:ℤ) = (kFull (outside_singleton x) ℤ).H (bOne X ℤ) := by
    obtain ⟨C⟩ := exists_calibration
    apply (o.plumb_point x).J_injective C
    dsimp only
    rw [(o.plumb_point x).norm, pack_seed, C.seed o x]
  rw [← infuse_point, eq, infuse_seed]

theorem pointC_seed (x : X) (m : M) :
    o.pointC x m = (compactFull X M).H (bCnst X M m) := by
  rw [pointC_eq, point_seed, pack_seed]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
