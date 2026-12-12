import Mathlib.MeasureTheory.Function.Jacobian
import OAI.Analysis.Calculus.SmoothInverse

/-!
For almost every parameter, regular zeros of a smooth family are regular on the slice when the
source dimension is at most the target dimension.
-/

namespace OAI.Geometry.DifferentialTopology.GeneralPosition

open Set Function Filter _root_.Topology TopologicalSpace Metric

noncomputable section

set_option maxHeartbeats 600000

open OAI.Analysis.Calculus.SmoothInverse
open scoped ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma regularAt_of_invertible_fderiv {f : E→F} {x : E} (h : SmoothNear f x)
    (d : (fderiv ℝ f x).IsInvertible) :
    RegularAt f x := by
 obtain ⟨L, q⟩ := d
 refine ⟨h, L, ?_⟩
 rw [q]; exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

end

end OAI.Geometry.DifferentialTopology.GeneralPosition

/-! ## Local parametric transversality (kernel coordinates and Sard in weak dimensions) -/

namespace OAI.Geometry.DifferentialTopology.GeneralPosition

open Set Function Filter _root_.Topology TopologicalSpace Metric

noncomputable section

set_option maxHeartbeats 600000

open OAI.Analysis.Calculus.SmoothInverse MeasureTheory
open scoped ContDiff

variable {E A F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in

private lemma measure_image_eq_zero_of_locally {D : Type*} [TopologicalSpace D]
    [SecondCountableTopology D]
    [MeasurableSpace A] (μ : Measure A) (K : Set D) (p : D→A)
    (s : ∀ x ∈ K, ∃ U∈𝓝 x, μ (p '' (U ∩ K)) = 0) : μ (p '' K) = 0 := by
  choose f k v using fun x : K => s x x.prop
  obtain ⟨J, j, b⟩ := (HereditarilyLindelofSpace.isLindelof K).elim_countable_subcover
    (fun x => interior (f x)) (fun _ => isOpen_interior)
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (k ⟨x, h⟩)⟩)
  apply measure_mono_null (show _ ⊆ ⋃ i ∈ J, p '' (f i∩ K) from ?_)
      ((measure_biUnion_null_iff j).mpr fun x _ => v x)
  rintro _ ⟨x, h, rfl⟩
  obtain ⟨i, v, s⟩ := mem_iUnion₂.mp (b h)
  exact mem_iUnion₂.mpr ⟨i, v, mem_image_of_mem _ ⟨interior_subset s, h⟩⟩

lemma measure_criticalValues_eq_zero [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure]
    (f : E→F) (K : Set E) (m : ∀ x ∈ K, DifferentiableAt ℝ f x ∧ ¬Surjective (fderiv ℝ f x))
    (p : Module.finrank ℝ E ≤ Module.finrank ℝ F) : μ (f '' K) = 0 := by
  obtain ⟨n, h⟩ := Nat.exists_eq_add_of_le p
  let e : (E × (Fin n → ℝ)) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [h])
  let G : F→F := f ∘ Prod.fst ∘ e.symm
  let d := Prod.fst ∘ e.symm
  apply measure_mono_null (show _ ⊆ G '' (d ⁻¹' K) from ?_)
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun y => fderiv ℝ f (d y) ∘L fderiv ℝ d y) ?_ ?_)
  · rintro _ ⟨x, r, rfl⟩; refine ⟨e (x, 0), ?_, ?_⟩
    · simpa [d]
    simp [G]
  · exact fun y k => (((m _ k).1.hasFDerivAt).comp y
         (differentiableAt_fst.comp y e.symm.differentiableAt).hasFDerivAt).hasFDerivWithinAt
  intro y k; apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr; intro c
  have V : Surjective ((fderiv ℝ f (d y)) ∘ fderiv ℝ d y) :=
     LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp c)
  exact (m _ k).2 V.of_comp

omit [FiniteDimensional ℝ F] in
theorem isInvertible_iff_bijective {L : E→L[ℝ] F} : L.IsInvertible ↔ Bijective L :=
 ⟨fun ⟨e, p⟩ => p ▸ e.bijective, fun h =>
  ⟨(LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv, rfl⟩⟩

lemma isInvertible_iff_of_finrank_eq {L : E→L[ℝ] F} (d : Module.finrank ℝ E = Module.finrank ℝ F) :
    (L.IsInvertible ↔ Surjective L) ∧ (L.IsInvertible ↔ Injective L) := by
 have t : Injective L ↔ Surjective L := LinearMap.injective_iff_surjective_of_finrank_eq_finrank d
 rw [isInvertible_iff_bijective]
 unfold Bijective; tauto

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ G] in
/-- If a family of solutions for Z goes through a bad point, it cannot project submersively onto
the parameter space. -/
private lemma critical_projection_of_critical_slice
    {Z : A×E → F} {Y : G → A × E} {x : G}
    (d : SmoothNear Y x) (v : SmoothNear Z (Y x)) (s : Surjective (fderiv ℝ Z (Y x)))
    (c : ∀ᶠ y in 𝓝 x, Z (Y y) = 0)
    (r : ¬Surjective (fderiv ℝ (fun i => Z ((Y x).1, i)) (Y x).2)) :
    ¬ Surjective (fderiv ℝ (Prod.fst ∘ Y) x) := by
 intro h
 rw [fderiv_comp _ differentiableAt_fst d.differentiableAt, fderiv_fst] at h
 have k : fderiv ℝ (Z ∘ Y) x = 0 := by
   rw [EventuallyEq.fderiv_eq (show Z ∘ Y =ᶠ[𝓝 x] fun _ => (0 : F) from c)]
   simp
 rw [fderiv_comp _ v.differentiableAt d.differentiableAt] at k
 let j := (ContinuousLinearMap.inr ℝ A E)
 apply r
 have e : HasFDerivAt (fun i => Z ((Y x).1, i)) (fderiv ℝ Z (Y x) ∘L j) (Y x).2 :=
   HasFDerivAt.comp _ (f := fun i => ((Y x).1, i)) v.differentiableAt.hasFDerivAt
     ((hasFDerivAt_const (Y x).1 (Y x).2).prodMk (hasFDerivAt_id ..))
 rw [e.fderiv]
 change Surjective (fderiv ℝ Z (Y x) ∘L j)

 intro b
 obtain ⟨y, rfl⟩ := s b
 obtain ⟨z, t⟩ := h y.1
 let w := y - fderiv ℝ Y x z
 have q : j w.2 = w := Prod.ext ((sub_eq_zero.mpr t.symm).symm) rfl
 refine ⟨w.2, ?_⟩
 rw [ContinuousLinearMap.comp_apply, q]
 rw [show w = _ from rfl, map_sub, ← ContinuousLinearMap.comp_apply, k]; simp

theorem ae_surjective_slice_fderiv [MeasurableSpace A] [BorelSpace A]
    (Z : A×E→F) (le : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    ∀ᵐ a ∂(Measure.addHaar : Measure A),
       ∀ x : E, SmoothNear Z (a, x) → Surjective (fderiv ℝ Z (a, x)) → Z (a, x) = 0 →
         Surjective (fderiv ℝ (fun y => Z (a, y)) x) := by
 classical
 let K := {y | SmoothNear Z y ∧ Surjective (fderiv ℝ Z y) ∧ Z y=0 ∧
                  ¬Surjective (fderiv ℝ (fun x => Z (y.1, x)) y.2)}
 apply measure_mono_null (t := Prod.fst '' K)
 · intro a b; simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, Classical.not_forall] at b
   obtain ⟨x, r⟩ := b
   exact mem_image_of_mem _ (show (a, x) ∈ K from r)
 apply measure_image_eq_zero_of_locally
 intro x r

 let z := fderiv ℝ Z x
 let S := LinearMap.ker (z : A×E→ₗ[ℝ]F)
 obtain ⟨T, d⟩ := S.exists_isCompl
 let M : A×E→L[ℝ] S := LinearMap.toContinuousLinearMap (S.projectionOnto T d)
 let b := fun y => (Z y, M y)
 have e := (z.toLinearMap).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr r.2.1, finrank_top] at e
 have k : Module.finrank ℝ (A×E) = Module.finrank ℝ (F × S) := by
   conv_rhs => rw [Module.finrank_prod]
   exact e.symm

 have P : RegularAt b x := by
   apply regularAt_of_invertible_fderiv _ ((isInvertible_iff_of_finrank_eq k).2.mpr ?_)
   · exact r.1.mono fun _ h => h.prodMk M.contDiff.contDiffAt
   rw [(show HasFDerivAt b _ x from r.1.differentiableAt.hasFDerivAt.prodMk M.hasFDerivAt).fderiv]
   apply injective_iff_map_eq_zero _ |>.mpr
   intro y w
   exact Submodule.disjoint_def.mp d.1 _ (congrArg Prod.fst w)
      ((Submodule.projectionOnto_apply_eq_zero_iff d).mp (congrArg Prod.snd w))
 let : CompleteSpace (A×E) := FiniteDimensional.complete ℝ (A×E)
 obtain ⟨q, m, _, B, j⟩ := P.exists_regular_chart
 let Y : S → A×E := q.symm ∘ Prod.mk (0 : F)
 let L := {t:S | (0,t) ∈ q.target ∧ Y t ∈ K}
 refine ⟨q.source, q.open_source.mem_nhds m,
    measure_mono_null (show _ ⊆ (Prod.fst ∘ Y) '' L from ?_) (measure_criticalValues_eq_zero _ _ _ ?_ ?_)⟩
 · rintro _ ⟨y, p, rfl⟩
   have v : q y=(0,M y) := by rw [j]; exact Prod.ext p.2.2.2.1 rfl
   have a : Y (M y) = y := by unfold Y; rw [comp_apply,← v,q.left_inv p.1]
   exact ⟨M y, ⟨v ▸ q.map_source p.1, a.symm ▸ p.2⟩, congrArg Prod.fst a⟩

 · intro t a
   have w : ContinuousAt (Prod.mk (0 : F)) t := continuousAt_const.prodMk continuousAt_id
   have D : SmoothNear Y t :=
     (SmoothNear.of_contDiff (contDiff_const.prodMk contDiff_id)).comp (B.regularAt _ a.1).smoothNear
   refine ⟨differentiableAt_fst.comp _ D.differentiableAt, critical_projection_of_critical_slice D
       a.2.1 a.2.2.1 ?_ a.2.2.2.2⟩
   filter_upwards [w.eventually_mem (q.open_target.mem_nhds a.1)] with y w
   have v := q.right_inv w
   rw [j] at v
   exact congrArg Prod.fst v
 rw [Module.finrank_prod, Module.finrank_prod] at k
 omega

def haarAE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Filter E :=
 let _ := borel E
 let _ : BorelSpace E := ⟨rfl⟩
 ae Measure.addHaar

instance instCountableInterFilterHaarAE : CountableInterFilter (haarAE A) := by
  unfold haarAE; infer_instance

instance haarAE_inf_nhds_neBot (x : A) : (haarAE A ⊓ 𝓝 x).NeBot := by
 let _ := borel A
 let _ : BorelSpace A := ⟨rfl⟩
 apply inf_neBot_iff.2
 intro s h t v
 have m := (Measure.addHaar : Measure A).measure_pos_of_mem_nhds v
 by_contra k
 exact m.ne' (measure_mono_null (t := sᶜ) (fun y d e => k ⟨y, e, d⟩) (mem_ae_iff.mp h))

lemma exists_of_haarAE_of_eventually {p q : A→Prop} {x : A} (h : ∀ᶠ a in haarAE A, p a)
    (v : ∀ᶠ a in 𝓝 x, q a) :
    ∃ a, p a ∧ q a := by
 let l := haarAE A ⊓ 𝓝 x
 exact ((h.filter_mono (show l ≤ haarAE A from inf_le_left)).and
   (v.filter_mono inf_le_right)).exists

lemma ae_regularAt_slice (Z : A×E→F) (le : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    ∀ᶠ a in haarAE A,
       ∀ x : E, SmoothNear Z (a, x) → Surjective (fderiv ℝ Z (a, x)) → Z (a, x) = 0 →
         ∃ _ : Module.finrank ℝ E = Module.finrank ℝ F,
             RegularAt (fun y => Z (a, y)) x := by
 let _ := borel A
 let _ : BorelSpace A := ⟨rfl⟩
 refine (ae_surjective_slice_fderiv Z le).mono fun a h x d v k => ?_
 have w := h x d v k
 have j : Module.finrank ℝ E = Module.finrank ℝ F :=
   le.antisymm (LinearMap.finrank_le_finrank_of_surjective (f := ContinuousLinearMap.toLinearMap _) w)
 exact ⟨j, regularAt_of_invertible_fderiv ((SmoothNear.of_contDiff
         (contDiff_const.prodMk contDiff_id)).comp (by exact d))
    ((isInvertible_iff_of_finrank_eq j).1.mpr w)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ F] in
/-- At fixed x, it suffices to exhibit affine paths translating Z to first order or exactly. -/
lemma surjective_fderiv_of_parameter_lines {Z : A×E→F} {a : A} {x : E} (h : SmoothNear Z (a, x))
    (u : ∀ y : F, ∃ c : A, ∀ t : ℝ, Z (a+t•c, x) = Z (a, x)+t•y) :
    Surjective (fderiv ℝ Z (a, x)) := by
 intro y; obtain ⟨c, H⟩ := u y
 have d : HasDerivAt (fun t : ℝ => (a+t•c, x)) (c, 0) 0 := by
   simpa [Prod.smul_mk] using ((hasDerivAt_id' (0 : ℝ)).smul_const (c, (0 : E))).const_add (a, x)
 have e := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := Z) (l' := fderiv ℝ Z (a, x)) _
      (by simpa using h.differentiableAt.hasFDerivAt) d
 have b : HasDerivAt (fun t : ℝ => Z (a+t•c, x)) y 0 := by
   simp_rw [H]
   simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add (Z (a, x))
 exact ⟨_, e.unique b⟩

lemma ae_regularAt_slice_of_parameter_lines (Z : A×E→F) (le : Module.finrank ℝ E ≤
      Module.finrank ℝ F) :
    ∀ᶠ a in haarAE A,
       ∀ x : E, SmoothNear Z (a, x) → (∀ y : F, ∃ c : A, ∀ t : ℝ, Z (a+t•c, x) = Z (a, x)+t•y) →
         Z (a, x) = 0 →
         Module.finrank ℝ E = Module.finrank ℝ F ∧ RegularAt (fun y => Z (a, y)) x :=
  (ae_regularAt_slice Z le).mono fun _ s x d h v =>
    let ⟨eq, t⟩ := s x d (surjective_fderiv_of_parameter_lines d h) v
    ⟨eq, t⟩

end

end OAI.Geometry.DifferentialTopology.GeneralPosition
