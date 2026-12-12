import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import OAI.Geometry.Manifold.Transversality

/-!
Sard's theorem for smooth maps between finite-dimensional real vector spaces follows by induction on
the domain dimension and a Hausdorff dimension estimate on the flat locus.
-/

namespace OAI.Geometry.Manifold.Sard

open Function Set Filter MeasureTheory Measure
open scoped _root_.Topology NNReal ENNReal ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
local notation "φα" => iteratedFDeriv ℝ

private lemma smoothOrder_add_le (i : ℕ) : (∞ : WithTop ℕ∞) + ↑i ≤ (∞ : WithTop ℕ∞) := by
 change (↑(⊤:ℕ∞) : WithTop ℕ∞) + ↑(i : ℕ∞) ≤ _; rw[←WithTop.coe_add]; exact_mod_cast (le_top)

def flatLocus (f : E→F) (n : ℕ) := {x | ∀ i, i ≤ n → φα (i+1) f x=0}

-- For a similar proof of the flat-locus estimate, see
-- TauCeti.Analysis.Calculus.Sard.FlatStratum.
lemma derivative_bound_of_flat {f : E→F} {x y} {Q : Set E} (q : Convex ℝ Q)
    (h : ∀ x ∈ Q, ContDiffAt ℝ ∞ f x) (nx : x ∈ Q) {N : ℕ} (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖φα N f v‖ ≤ K) (m : x ∈ flatLocus f N)
    (n i : ℕ) (v : i+n+1 = N) (ny : y ∈ Q) :
    ‖φα i f y - φα i f x‖ ≤ K * ‖y - x‖^(n+1) := by
   induction n generalizing i y with
   | zero =>
     have e := q.norm_image_sub_le_of_norm_fderiv_le
       (f := φα i f) (C := (K : ℝ)) (fun z p => ((h z p).iteratedFDeriv_right (m:=∞) (i := i) (smoothOrder_add_le i)).differentiableAt (by simp))
       (fun z p => by rw [norm_fderiv_iteratedFDeriv]; rw[show i+1 = N by omega]; exact k z p)
       nx ny
     simpa using e
   | succ n ih =>
     let S := segment ℝ x y
     have a : S ⊆ Q := q.segment_subset nx ny
     have U (z) (p : z ∈ S) : ‖fderiv ℝ (φα i f) z‖ ≤ (K : ℝ)*‖y-x‖^(n+1) := by
       calc
        _ = ‖φα (i+1) f z‖ := norm_fderiv_iteratedFDeriv
        _ = ‖φα (i+1) f z-φα (i+1) f x‖ := by rw[m i (by omega),sub_zero]
        _ ≤ K * ‖z-x‖^(n+1) := ih (i+1) (by omega) (a p)
        _ ≤ _ := by gcongr; exact norm_sub_le_of_mem_segment p
     calc
      _ ≤ ((K : ℝ)*‖y-x‖^(n+1))* ‖y-x‖ := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z p => ((h z (a p)).iteratedFDeriv_right (m:=∞) (i := i) (smoothOrder_add_le i)).differentiableAt (by simp)) U (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      _ = _ := by ring

private lemma holderOn_flatLocus {f : E→F} {Q} {N : ℕ} (q : Convex ℝ Q)
    (h : ∀ x ∈ Q, ContDiffAt ℝ ∞ f x) (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖φα (N+1) f v‖ ≤ K) : HolderOnWith K (N+1) f (Q ∩ flatLocus f (N+1)) := by
 intro x hx y hy
 have B := derivative_bound_of_flat q h hy.1 K k hy.2 N 0 (by omega) hx.1
 have C : dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (N+1) := by
   rw [iteratedFDeriv_zero_eq_comp] at B; simpa only [Function.comp_apply, ← map_sub, dist_eq_norm, LinearIsometryEquiv.norm_map, Nat.zero_add]  using B
 have D : nndist (f x) (f y) ≤ K * nndist x y ^ (N+1) := by exact_mod_cast C
 change edist _ _ ≤ (K : ℝ≥0∞) * edist x y ^ ((↑((_ : ℝ≥0)+1) : ℝ))
 simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
 rw[← Nat.cast_one (R := ℝ), ← Nat.cast_add, ENNReal.rpow_natCast, edist_nndist, edist_nndist]
 exact_mod_cast D

variable [FiniteDimensional ℝ E]
open Metric

lemma dimH_image_flatLocus {f : E→F} {U : Set E} (u : IsOpen U) (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (n) :
    dimH (f '' (U∩flatLocus f (n+1))) ≤ (Module.finrank ℝ E : ℝ≥0∞)/(n+1) := by
 let T := U ∩ flatLocus f (n+1)
 have p : dimH T ≤ (Module.finrank ℝ E:ℝ≥0∞) := le_trans (dimH_mono (subset_univ _)) (le_of_eq <| Real.dimH_univ_eq_finrank E)
 suffices dimH (f '' T) ≤ dimH T / ((n+1 : ℝ≥0) : ℝ≥0∞) by
   change dimH _ ≤ _; exact le_trans this (by simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast]; gcongr)
 refine dimH_image_le_of_locally_holder_on ?_ ?_
 · positivity
 intro x m
 have K := (h _ m.1).iteratedFDeriv_right (i := n+1) (smoothOrder_add_le _)
 let k : ℝ≥0 := ‖φα (n+1) f x‖₊+1
 have V : ∀ᶠ y in 𝓝 x, ‖φα (n+1) f y‖ ≤ k :=
   (K.continuousAt.norm.eventually (gt_mem_nhds (show ‖φα _ f x‖ < (k : ℝ) by simp[k]))).mono fun _
     h => h.le
 obtain ⟨δ, w, A⟩ := Metric.mem_nhds_iff.mp (V.and (u.mem_nhds m.1))
 refine ⟨k, T∩ball x δ, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ w)), ?_⟩
 refine (holderOn_flatLocus (N := n) (convex_ball x δ) (fun y i => h _ (A i).2) k
     (fun y i => (A i).1)).mono ?_
 exact fun y i => ⟨i.2, i.1.2⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open Module

lemma image_flatLocus_null {f : E→F} [Nontrivial F] {U : Set E} (u : IsOpen U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (μ : Measure F) [IsAddHaarMeasure μ] :
    μ (f '' (U∩ flatLocus f (finrank ℝ E+1))) = 0 := by
   refine measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0)) (by simp only [NNReal.coe_natCast]; exact absolutelyContinuous_isAddHaarMeasure _ _) ((dimH_image_flatLocus u h _).trans_lt ?_)
   have p : (1 : ℝ≥0∞) ≤ (finrank ℝ F : ℝ≥0∞) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=F) -- Positive means 1≤.
   simp only [ENNReal.coe_natCast]; apply lt_of_lt_of_le _ p
   rw[ENNReal.div_lt_iff (Or.inl ?_) (Or.inr ?_), one_mul]
   · exact_mod_cast (Nat.lt_add_one (finrank ℝ E))
   · positivity
   · finiteness

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma exists_smooth_inverse {g : E→F} {x} (c : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (J : Bijective (fderiv ℝ g x)) :
    ∃ f : OpenPartialHomeomorph E F, (f : E→F) = g ∧ x ∈ f.source ∧
    ∀ᶠ y in 𝓝 (g x), ContDiffAt ℝ ∞ (f.symm) y := by
  let := FiniteDimensional.complete ℝ E
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x) (LinearMap.ker_eq_bot.mpr J.1)
    (LinearMap.range_eq_top.mpr J.2)
  let C := c.self_of_nhds
  let K : HasFDerivAt g L.toContinuousLinearMap x := (C.differentiableAt (by simp)).hasFDerivAt
  let e := C.toOpenPartialHomeomorph g K (by simp)
  have E : x ∈ e.source := C.mem_toOpenPartialHomeomorph_source K (by simp)
  have Z : e x ∈ e.target := e.map_source E
  have w : (e : _→_) = g := rfl
  have a : 𝓝 (e x)=𝓝 (g x) := by rfl
  have k : Tendsto e.symm (𝓝 (g x)) (𝓝 x) := by
    have H := e.continuousAt_symm Z; rw[← a]; simpa [ContinuousAt, e.left_inv E] using H
  refine ⟨e, w, E, ?_⟩
  have H := ContinuousLinearEquiv.nhds L
  have J : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible :=
    ((C.fderiv_right (m:=∞) (by simp)).continuousAt) H
  filter_upwards [k.eventually J, k.eventually c, e.open_target.mem_nhds Z] with y ⟨R, m⟩ h i
  apply e.contDiffAt_symm (f₀' := R) i
  · rw[w]; exact m.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
  exact h

abbrev Hyperplane (A : E →L[ℝ] ℝ) := ↥(LinearMap.ker A.toLinearMap)

omit [FiniteDimensional ℝ E] in
lemma surjective_of_ne_zero {A : E →L[ℝ] ℝ} (p : A ≠ 0) : Surjective A := by
  have k : ∃ x, A x≠0 := by by_contra! h; exact p (DFunLike.ext _ _ h)
  obtain ⟨x, h⟩ := k
  intro y; refine ⟨(y/A x)•x, ?_⟩; simp[h]

lemma finrank_hyperplane_add_one {A : E →L[ℝ] ℝ} (p : A ≠ 0) :
    finrank ℝ (Hyperplane A) + 1 = finrank ℝ E := by
 have T := A.toLinearMap.finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (surjective_of_ne_zero p)] at T
 simpa [add_comm, Hyperplane] using T

lemma finrank_hyperplane_lt {A : E →L[ℝ] ℝ} (p : A ≠ 0) :
    finrank ℝ (Hyperplane A) < finrank ℝ E := by
 have T := finrank_hyperplane_add_one p; omega

lemma exists_split_coordinates (A : E →L[ℝ] ℝ) (p : A ≠ 0) :
    ∃ f : E ≃L[ℝ] ℝ × Hyperplane A, ∀ x, (f x).1 = A x := by
 let K := Hyperplane A
 obtain ⟨p0, j⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ℝ] K)
 let Q := A.toLinearMap.prod p0
 have a := finrank_hyperplane_add_one p
 have r : Bijective Q := by
   suffices J : Injective Q from ⟨J, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw[finrank_prod (M := ℝ)]; simp; change finrank ℝ E = _ + finrank ℝ (Hyperplane A); omega)).mp J⟩
   intro x y h
   let m : K :=
     ⟨x-y, by rw [LinearMap.mem_ker, map_sub, show A.toLinearMap x = A.toLinearMap y from congrArg Prod.fst h, sub_self]⟩
   have w : m = 0 := by
     rw[← LinearMap.id_apply (R := ℝ) m, ← j]
     change p0 (x-y) = _
     rw[map_sub, show p0 x = p0 y from congrArg Prod.snd h, sub_self]
   exact sub_eq_zero.mp (congrArg Subtype.val w)
 exact ⟨(LinearEquiv.ofBijective Q r).toContinuousLinearEquiv, fun _ => rfl⟩

structure SubmersionChart (f : E→ℝ) (x : E) where
 chart : OpenPartialHomeomorph E (ℝ× Hyperplane (fderiv ℝ f x))
 mem_source : x ∈ chart.source
 smooth_near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (chart : E→ℝ× Hyperplane _) y
 smooth_inv_near : ∀ᶠ y in 𝓝 (chart x), ContDiffAt ℝ ∞ (chart.symm : _→_) y
 fst_eq : ∀ y, (chart y).1 = f y

lemma exists_submersionChart {f : E→ℝ} {x} (j : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (p : fderiv ℝ f x ≠ 0) :
    Nonempty (SubmersionChart f x) := by
 obtain ⟨A, W⟩ := exists_split_coordinates (fderiv ℝ f x) p
 let r : E→ℝ× Hyperplane (fderiv ℝ f x) := fun y => (f y, (A y).2)
 have R : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y := j.mono fun y k => k.prodMk (A.contDiff.contDiffAt.snd)
 have e : fderiv ℝ r x = A.toContinuousLinearMap := by
   let P := (ContinuousLinearMap.snd ℝ ℝ (Hyperplane (fderiv ℝ f x))).comp A.toContinuousLinearMap
   have Q : HasFDerivAt P P x := P.hasFDerivAt
   have D := ((j.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk Q).fderiv
   change fderiv ℝ r x = _ at D
   rw [D]; exact DFunLike.ext _ _ (fun y => Prod.ext (W y).symm rfl)
 obtain ⟨g, b, r, u⟩ := exists_smooth_inverse R (show Bijective (fderiv ℝ r x) from e ▸ A.bijective)
 refine ⟨g, r, ?_, ?_, ?_⟩
 · rw [b]; exact R
 · rwa [show g x = _ from congrFun b _]
 exact fun x => congrArg Prod.fst (congrFun b x)

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure
open scoped ContDiff _root_.Topology
noncomputable section

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]

abbrev criticalLocus (f : E→F) (U : Set E) := U ∩ {x| ¬Surjective (fderiv ℝ f x)}

def NullCriticalValues (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
   [BorelSpace F] : Prop :=
    ∀ (f : E→F) (U : Set E), IsOpen U → (∀ x ∈ U, ContDiffAt ℝ ∞ f x) → ∀ (μ : Measure F)
      [IsAddHaarMeasure μ], μ (f '' criticalLocus f U) = 0

include μ in
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]
  [μ.IsAddHaarMeasure] in
lemma image_null_of_locally_null {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    (f : A → F) (S : Set A)
    (h : ∀ x ∈ S, ∃ U∈𝓝 x, μ (f '' (U ∩ S)) = 0) : μ (f '' S) = 0 := by
  choose U p m using fun x : S => h x x.2
  obtain ⟨K, c, r⟩ := countable_cover_nhds (fun x : S => show Subtype.val ⁻¹' (U x) ∈ 𝓝 x from
      continuous_subtype_val.continuousAt (p x))
  have := c.to_subtype
  refine measure_mono_null (t := ⋃ x : K, f '' (U x.1 ∩ S)) ?_ (measure_iUnion_null fun x => m x.1)
  rintro _ ⟨x, g, rfl⟩
  obtain ⟨i, h, k⟩ :=
    mem_iUnion₂.mp (show (⟨x, g⟩ : S) ∈ ⋃ x ∈ K, Subtype.val ⁻¹' U x from r ▸ trivial)
  exact mem_iUnion.mpr ⟨⟨i, h⟩, x, ⟨k, g⟩, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma exists_defining_function (f : E→F) {m x}
    (c : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (p : iteratedFDeriv ℝ (m+1) f x ≠ 0) :
    ∃ φ : E→ℝ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) ∧ fderiv ℝ φ x ≠ 0 ∧ ∀ s, iteratedFDeriv ℝ m f s =
      0 → φ s = 0 := by
 have d := fderiv_iteratedFDeriv (n := m) (f := f) (𝕜 := ℝ)
 let g := iteratedFDeriv ℝ m f
 have u : fderiv ℝ g x ≠ 0 := by
   unfold g
   rw [d, Function.comp_apply]
   intro k; exact p ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).map_eq_zero_iff.mp k)
 obtain ⟨q, v⟩ : ∃ v, fderiv ℝ g x v ≠ 0 := by
   by_contra! m; exact u (DFunLike.ext _ _ m)
 obtain ⟨Q, p⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 have C : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y := by
   apply c.mono
   intro y C; apply C.iteratedFDeriv_right
   change (↑(⊤:ℕ∞) : WithTop ℕ∞)+ ↑(m : ℕ∞) ≤ _; rw [← WithTop.coe_add]; exact_mod_cast (le_top)
 refine ⟨Q ∘ g, C.mono (fun x y => ?_), ?_, ?_⟩
 · exact Q.contDiff.contDiffAt.comp _ y
 · intro j
   have h := Q.hasFDerivAt.comp x ((C.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
   have h : Q (fderiv ℝ g x q) = 0 := by
     exact DFunLike.congr_fun (h.fderiv.symm.trans j) q
   exact one_ne_zero (p.symm.trans h)
 intro s q; change Q (iteratedFDeriv ℝ m f s) = _; rw [q, map_zero]

set_option backward.isDefEq.respectTransparency false in
private lemma image_stratum_null [Nontrivial F] {U : Set E} (o : IsOpen U) (f : E→F)
    (c : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G],
        finrank ℝ G < finrank ℝ E → NullCriticalValues G F) (n : ℕ) :
      μ (f '' (U ∩ (flatLocus f n \ flatLocus f (n+1)))) = 0 := by
 classical
 apply image_null_of_locally_null
 rintro x ⟨p, h, nv⟩
 dsimp [flatLocus] at h nv
 have N : iteratedFDeriv ℝ (n+1+1) f x ≠ 0 := by
   intro v; apply nv; intro i w; rcases w.eq_or_lt with rfl | l
   exact v
   exact h _ (by omega)
 have R := (o.mem_nhds p)
 have S : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := mem_of_superset R fun _ h => c _ h
 obtain ⟨φ, k, j, l⟩ := exists_defining_function f S N
 obtain ⟨B⟩ := exists_submersionChart k j
 let G := Hyperplane (fderiv ℝ φ x)
 let e := B.chart
 let g := fun y : G => e.symm ((0 : ℝ), y)
 have T (v : E) (r : v ∈ flatLocus f n) : (e v).1 = 0 := (B.fst_eq v).trans (l v (r n le_rfl))
 have i : x ∈ e.source := B.mem_source
 let u := (e x).2
 let m : ((0 : ℝ), u) = e x := Prod.ext (T x (show x ∈ flatLocus f n from h)).symm rfl
 have w : g u=x := by change e.symm ((0:ℝ),u) = x; rw[m]; exact e.left_inv i
 have cont : ContinuousAt (fun y : G => ((0 : ℝ), y)) u := continuousAt_const.prodMk continuousAt_id
 have t : Tendsto g (𝓝 u) (𝓝 x) := by
   have D : ContinuousAt g u :=
     ((e.continuousAt_symm (show ((0 : ℝ), u) ∈ e.target from m.symm ▸ e.map_source i)).comp cont)
   exact ((congrArg (fun y : E => Tendsto g (𝓝 u) (𝓝 y)) w).mp D)
 have smooth : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ g y ∧ g y ∈ U := by
   filter_upwards [cont.eventually (show ∀ᶠ w in 𝓝 ((0 : ℝ), u),
         ContDiffAt ℝ ∞ e.symm w from m.symm ▸ B.smooth_inv_near),
       t.eventually (o.eventually_mem p)] with y q r using ⟨q.comp y
       (contDiffAt_const.prodMk contDiffAt_id), r⟩
 obtain ⟨V, a, V', u'⟩ := mem_nhds_iff.mp smooth
 let W := f ∘ g
 have Vh := H G (finrank_hyperplane_lt j) W V V' (fun z k => ((c _ (a k).2).comp _ (a k).1)) μ
 refine ⟨e.source ∩ (fun y : E => (e y).2) ⁻¹' V, inter_mem (e.open_source.mem_nhds i)
     ((e.continuousAt i).snd (V'.mem_nhds u')), measure_mono_null ?_ Vh⟩
 rintro _ ⟨z, ⟨⟨t, k⟩, r⟩, rfl⟩
 have S : g (e z).2 = z := by
   unfold g
   rw [show ((0 : ℝ), (e z).2) = e z from Prod.ext (T z r.2.1).symm rfl, e.left_inv t]
 refine ⟨(e z).2, ⟨k, ?_⟩, congrArg f S⟩
 intro L
 have d : fderiv ℝ f z = 0 :=
   norm_eq_zero.mp (show _ from (norm_iteratedFDeriv_one f).symm.trans
       (norm_eq_zero.mpr (r.2.1 0 (by omega))))
 have w : fderiv ℝ W (e z).2 = 0 := by
   rw [show W = f∘g from rfl, fderiv_comp _ ((c _ (a k).2).differentiableAt (by simp))
       ((a k).1.differentiableAt (by simp))]
   rw [S, d]; simp
 obtain ⟨y, h⟩ := _root_.exists_ne (0 : F)
 obtain ⟨u, v⟩ := L y; rw [w] at v; exact h v.symm

lemma image_rank_zero_null [Nontrivial F] {f : E→F} {U : Set E} (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G], finrank ℝ G < finrank ℝ E → NullCriticalValues G F) : μ (f '' (U ∩ {x|fderiv ℝ f x=0}))=0 := by
 suffices V : ∀ n ≤ finrank ℝ E+1, μ (f '' (U ∩ flatLocus f n)) = 0 by
    apply measure_mono_null _ (V 0 (Nat.zero_le _)); apply image_mono
    rintro x ⟨i, p⟩
    refine ⟨i, fun j k => ?_⟩
    rcases Nat.eq_zero_of_le_zero k with rfl
    apply norm_eq_zero.mp
    exact (norm_iteratedFDeriv_one _).trans (norm_eq_zero.mpr p)
 suffices M : ∀ n, μ (f '' (U ∩ flatLocus f (n+1))) = 0 → μ (f '' (U∩ flatLocus f n)) = 0 by
   intro k h
   refine Nat.decreasingInduction' (P := fun i => μ (f '' (U∩ flatLocus f i)) = 0) ?_ h ?_
   · intros; apply M; assumption
   exact image_flatLocus_null o s μ
 intro n m
 apply measure_mono_null _ (measure_union_null (image_stratum_null μ o f s H n) m)
 rintro _ ⟨x, ⟨u, c⟩, rfl⟩
 by_cases y : x ∈ flatLocus f (n+1)
 exact Or.inr ⟨x, ⟨u, y⟩, rfl⟩
 exact Or.inl ⟨x, ⟨u, c, y⟩, rfl⟩

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private lemma eventually_surjective_fderiv {f : E → F} {x} (p : ContDiffAt ℝ ∞ f x)
    (h : Surjective (fderiv ℝ f x)) :
   ∀ᶠ y in 𝓝 x, Surjective (fderiv ℝ f y) := by
 obtain ⟨K, j⟩ := (fderiv ℝ f x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
 have A : ContinuousAt (fun y => (fderiv ℝ f y).comp K) x :=
   (((p.fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const).continuousAt)
 have := FiniteDimensional.complete ℝ F
 have R := ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ F)
 have W : ∀ᶠ T in 𝓝 ((fderiv ℝ f x).comp K), T.IsInvertible := j ▸ R
 filter_upwards [A.eventually W] with y ⟨e, k⟩
 have m : Surjective ((fderiv ℝ f y).comp K) := by rw [← k]; exact e.surjective
 exact Surjective.of_comp m

omit [FiniteDimensional ℝ E] in
lemma isCompact_inter_criticalLocus {T U : Set E} (c : IsCompact T) (u : T ⊆ U) {f : E→ F}
    (p : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    IsCompact (T∩ criticalLocus f U) := by
 refine c.of_isClosed_subset ?_ inter_subset_left
 rw[← closure_eq_iff_isClosed]; apply subset_antisymm _ subset_closure
 intro x h
 have a : x ∈ T := closure_minimal inter_subset_left c.isClosed h
 refine ⟨a, u a, fun H => ?_⟩
 have r := (mem_closure_iff_nhds.mp h)
 obtain ⟨y, w, b⟩ := r _ (eventually_surjective_fderiv (p x (u a)) H)
 exact b.2.2 w

open Metric

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma critical_slice {S : Set (ℝ × E)} (o : IsOpen S) (f : ℝ×E→ℝ×F)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1)
    (I : ℝ) (x : E) (h : (I, x) ∈ criticalLocus f S) :
    x ∈ criticalLocus (fun y => (f (I, y)).2) (Prod.mk I ⁻¹' S) := by
 let Q := fderiv ℝ f (I, x)
 let y : ℝ×E := (I, x)
 let z := inr ℝ ℝ E
 have r u : (Q u).1 = u.1 := by
   have v : Prod.fst ∘ f =ᶠ[𝓝 (I, x)] Prod.fst :=
     Filter.eventuallyEq_of_mem (o.mem_nhds h.1) (fun x m => p x m)
   exact DFunLike.congr_fun ((show (fst ℝ ℝ F).comp Q =
         fst ℝ ℝ E from (((fst ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt
           (by simp)).hasFDerivAt).fderiv).symm.trans (v.fderiv_eq.trans ((fst ℝ ℝ E).fderiv)))) u
 have l : HasFDerivAt (fun y => (I, y)) z x := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
 have J :=
   ((((snd ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt (by simp)).hasFDerivAt)).comp x
       l).fderiv
 refine ⟨h.1, fun m => h.2 ?_⟩
 rintro ⟨a, b⟩
 obtain ⟨w, c⟩ := m (b-(Q (a, 0)).2)
 refine ⟨(a, 0)+z w, Prod.ext ?_ ?_⟩
 · change (Q _).1 = a; simp[r, z]
 · change (Q (_+_)).2 = _
   rw [map_add, Prod.snd_add]
   change fderiv ℝ ((((snd ℝ ℝ F) : ℝ × F→F) ∘ f) ∘ Prod.mk I) x w = _ at c
   rw[J] at c; change (Q (z w)).2 = _ at c
   rw[c]; simp

variable [MeasurableSpace F] [BorelSpace F]

lemma null_of_preserves_fst
 (H : NullCriticalValues E F)
 {ν : Measure (ℝ×F)} [IsAddHaarMeasure ν] (f : ℝ×E→ℝ×F) (S : Set (ℝ×E)) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1) : ν (f '' criticalLocus f S) =
      0 := by
 classical
 refine image_null_of_locally_null ν f _ (fun x m => ?_)
 let := FiniteDimensional.proper_real E
 obtain ⟨K, j, q, C⟩ := exists_compact_subset o m.1
 replace q := mem_interior_iff_mem_nhds.mp q
 have B := isCompact_inter_criticalLocus j C k
 refine ⟨K, q, ?_⟩
 let T := f '' (K ∩ criticalLocus f S)
 have L : MeasurableSet T :=
   (B.image_of_continuousOn (fun y ℓ => (k y
           (C ℓ.1)).continuousAt.continuousWithinAt)).measurableSet
 let μ : Measure F := addHaar
 suffices R : ((volume : Measure ℝ).prod μ) T = 0 from (absolutelyContinuous_isAddHaarMeasure _ _) R
 rw [ Measure.prod_apply L ]
 refine (lintegral_congr_ae ?_).trans lintegral_zero
 refine Filter.Eventually.of_forall fun I => ?_
 let G (x : E) := (f (I, x)).2
 let U := Prod.mk I ⁻¹' S
 have c : ∀ x ∈ U, ContDiffAt ℝ ∞ G x :=
   fun x g => ((k _ g).comp x (contDiffAt_const.prodMk contDiffAt_id)).snd
 refine measure_mono_null ?_ (H _ U (o.preimage (continuous_const.prodMk continuous_id)) c μ)
 rintro y ⟨⟨z, v⟩, r, r'⟩
 have Z : z = I := (p _ r.2.1).symm.trans (congrArg Prod.fst r')
 subst z; exact ⟨v, critical_slice o f k p I v r.2, congrArg Prod.snd r'⟩

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]

private lemma image_positive_rank_critical_null (f : E→F) (U : Set E) (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L]
        [FiniteDimensional ℝ L]
       [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
         [BorelSpace G],
      finrank ℝ L < finrank ℝ E → NullCriticalValues L G) : μ (f '' (criticalLocus f U ∩ {x| fderiv ℝ f x ≠ 0}))=0 := by
 apply image_null_of_locally_null
 rintro x ⟨⟨p, k⟩, l⟩
 obtain ⟨q,v⟩ : ∃ q,fderiv ℝ f x q ≠0 := by by_contra! m; exact l (DFunLike.ext _ _ m)
 obtain ⟨A, T⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 let φ := A ∘ f
 have j : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y :=
   mem_of_superset (o.mem_nhds p) (fun y r => A.contDiff.contDiffAt.comp y (s y r))
 have V : fderiv ℝ φ x ≠ 0 := by
    intro L
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    exact T ▸ DFunLike.congr_fun ((A.hasFDerivAt.comp x ((s _ p).differentiableAt
            (by simp)).hasFDerivAt).fderiv.symm.trans L) q
 obtain ⟨b⟩ := exists_submersionChart j V
 let K := Hyperplane (fderiv ℝ φ x)
 let G := Hyperplane (A : F →L[ℝ] ℝ)
 obtain ⟨e, r⟩ := exists_split_coordinates A (fun l => (show False from by rw [l] at T; exact zero_ne_one T))

 let : MeasurableSpace (Hyperplane (A : F→L[ℝ]ℝ)) := borel _
 let : BorelSpace (Hyperplane (A : F→L[ℝ]ℝ)) := ⟨rfl⟩
 let m := b.chart
 let g : ℝ×K→ℝ×G := e ∘ f ∘ m.symm
 have Q := m.map_source b.mem_source
 have t : Tendsto m.symm (𝓝 (m x)) (𝓝 x) := by
   simpa [ContinuousAt, m.left_inv b.mem_source] using m.continuousAt_symm Q
 have α : ∀ᶠ v in 𝓝 (m x), v ∈ m.target ∧ m.symm v ∈ U ∧ ContDiffAt ℝ ∞ m.symm v :=
      Filter.Eventually.and (m.open_target.mem_nhds Q) ((t.eventually (o.eventually_mem p)).and b.smooth_inv_near)
 obtain ⟨W, z, Z, d⟩ := mem_nhds_iff.mp α
 have B (v) (k : v ∈ W) : ContDiffAt ℝ ∞ g v :=
   e.contDiff.contDiffAt.comp v ((s _ (z k).2.1).comp v (z k).2.2)
 let ν := Measure.map e μ
 have R : ν (g '' criticalLocus g W) = 0 := by
   apply null_of_preserves_fst (H K (Hyperplane (A : F→L[ℝ]ℝ)) (finrank_hyperplane_lt V)) g W Z B
   intro x k
   change (e (f (m.symm x))).1 = x.1
   rw [r _]; change φ (m.symm x) = _
   rw [← b.fst_eq (m.symm x), show b.chart (m.symm x) = x from m.right_inv (z k).1]
 let Y := m.source ∩ m ⁻¹' W
 have j : Y ∈ 𝓝 x :=
   inter_mem (m.open_source.mem_nhds b.mem_source) ((m.continuousAt b.mem_source) (Z.mem_nhds d))
 refine ⟨Y, j, ?_⟩
 change Measure.map (e.toHomeomorph.toMeasurableEquiv) μ _ = _ at R
 rw [MeasurableEquiv.map_apply] at R
 refine measure_mono_null ?_ R
 rintro _ ⟨y, ⟨⟨t, w⟩, ⟨⟨a, k⟩, q⟩⟩, rfl⟩
 refine ⟨m y, ⟨w, ?_⟩, ?_⟩
 · intro K; apply k
   have μ' : ContDiffAt ℝ ∞ (⇑(m.symm)) (m y) := (z w).2.2
   rintro u
   obtain ⟨l, L⟩ := K (e u)
   have A := (z w).2.1
   have P : HasFDerivAt g _ (m y) :=
     e.toContinuousLinearMap.hasFDerivAt.comp (m y)
       (((s _ A).differentiableAt (by simp)).hasFDerivAt.comp (m y)
         (μ'.differentiableAt (by simp)).hasFDerivAt)
   rw [P.fderiv] at L; simp only [ContinuousLinearMap.comp_apply] at L
   rw [m.left_inv t] at L
   exact ⟨_, e.injective L⟩
 · dsimp[g]; rw[m.left_inv t]

nonrec theorem nullCriticalValues : NullCriticalValues E F := by
 let n := finrank ℝ E
 suffices H :
     ∀ n, ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L]
       [FiniteDimensional ℝ L] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
       [MeasurableSpace G] [BorelSpace G], finrank ℝ L = n → NullCriticalValues L G from H _ E F rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro L G _ _ _ _ _ _ _ _ r f U o h
   cases subsingleton_or_nontrivial G
   · intro μ m
     have : criticalLocus f U=∅ :=
       Set.eq_empty_iff_forall_notMem.mpr (fun x v => v.2 (fun y => ⟨x-x, Subsingleton.elim _ _⟩))
     simp[this]
   intro μ inst
   have A := image_rank_zero_null μ o h (fun K _ _ _ l => ih _ (l.trans_le (le_of_eq r)) K G rfl)
   have B :=
     image_positive_rank_critical_null μ f U o h (fun K T _ _ _ _ _ _ _ _ l => ih _
         (l.trans_le (le_of_eq r)) K T rfl)
   refine measure_mono_null ?_ (measure_union_null A B)
   rintro _ ⟨x, m, rfl⟩
   by_cases v : fderiv ℝ f x = 0
   exact Or.inl ⟨x, ⟨m.1, v⟩, rfl⟩
   exact Or.inr ⟨x, ⟨m, v⟩, rfl⟩

theorem measure_critical_values_zero (f : E→F) (S : Set E) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
      μ (f '' (S ∩ {x| ¬ Surjective (fderiv ℝ f x)}))=0 := nullCriticalValues _ S o k μ

end

end OAI.Geometry.Manifold.Sard
