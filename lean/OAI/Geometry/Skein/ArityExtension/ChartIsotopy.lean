import OAI.Geometry.Skein.ArityExtension.SeparatingCuts

/-!
An ambient isotopy supported in a connected open region aligns two oriented ball charts there, first
near their centers and then near the closed disk.
-/

/-! ## Eliminating positive linear germs by positive rank-one updates -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace RankOneUpdate

abbrev Endomorphism := AmbientSpace →ₗ[ℝ] AmbientSpace

abbrev Covector := AmbientSpace →ₗ[ℝ] ℝ

def addToId (F : Covector) (v : AmbientSpace) : Endomorphism :=
  LinearMap.id + (LinearMap.toSpanSingleton ℝ AmbientSpace v) ∘ₗ F

lemma det_addToId (F : Covector) (v : AmbientSpace) : LinearMap.det (addToId F v) = 1 + F v := by
  let G := LinearMap.toSpanSingleton ℝ AmbientSpace v
  let b := Module.finBasis ℝ AmbientSpace
  let a := Module.finBasis ℝ ℝ
  rw [←LinearMap.det_toMatrix b, addToId, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp _ a _, Matrix.det_one_add_mul_comm,
    ←LinearMap.toMatrix_comp, ←LinearMap.toMatrix_id a, ←map_add, LinearMap.det_toMatrix]
  have h : LinearMap.id + F ∘ₗ G = (1+F v) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change  x + F (x • v) = _*x
    rw [map_smul]; ring
  rw [h, LinearMap.det_smul];simp

lemma addToId_apply {F : Covector} {v x} : addToId F v x = x+F x • v := rfl

private lemma exists_separating_covector (W : Submodule ℝ AmbientSpace) (v) (n : v ∉ W) :
    ∃ F : Covector, W ≤ LinearMap.ker F ∧ F v = 1 := by
  classical

  let b := Module.finBasis ℝ (AmbientSpace ⧸ W)
  let h := b.equivFun
  have p : h (W.mkQ v) ≠ 0 :=
    mt (fun u => (Submodule.Quotient.mk_eq_zero W).mp (h.injective (u.trans (map_zero h).symm))) n
  obtain ⟨i, r⟩ := Function.ne_iff.mp p
  refine ⟨(h (W.mkQ v) i)⁻¹ • ((LinearMap.proj i) ∘ₗ h.toLinearMap ∘ₗ W.mkQ),
      fun x j => LinearMap.mem_ker.mpr ?_, ?_⟩
  · have z : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr j
    simp [z]
  exact inv_mul_cancel₀ (show _ ≠ 0 from r)

open LinearMap
variable {P : Endomorphism→Prop} (one : P LinearMap.id)
    (s : ∀ T : Endomorphism, 0 < LinearMap.det T → ∀ F v, 0 < 1 + F v → P (addToId F v ∘ₗ T) → P T)

private def Fixes (T : Endomorphism) (W : Submodule ℝ AmbientSpace) := ∀ x ∈ W, T x = x

include one s
private lemma induction_of_fixes (W : Submodule ℝ AmbientSpace) :
    ∀ T : Endomorphism, 0 < LinearMap.det T→ Fixes T W→ P T := by
  classical
  induction W using ((inferInstance : IsNoetherian ℝ AmbientSpace).wf).induction with
  | ind W ih =>
    intro T u q
    by_cases w : W=⊤
    · subst W
      exact (show T = LinearMap.id from LinearMap.ext (fun x => q x trivial)).symm ▸ one

    obtain ⟨v, v'⟩ : ∃ v, v ∉ W := by
      exact not_forall.mp (mt (fun a => top_unique (fun x _ => a x)) w)

    have j (T : Endomorphism) (u : 0 < LinearMap.det T) (q : Fixes T W) (r : T v = v) : P T := by
      let E := LinearMap.ker (T-LinearMap.id)
      have i : W ≤ E := fun x p => mem_ker.mpr (sub_eq_zero.mpr (q _ p))
      have k : v ∈ E := mem_ker.mpr (sub_eq_zero.mpr r)
      exact ih E (lt_of_le_of_ne i (mt (fun e => e ▸ k) v')) T u (fun x p => sub_eq_zero.mp
          (mem_ker.mp p))
    have fix_step {F : Covector} (h : W ≤ ker F) (y) : Fixes (addToId F y) W :=
      fun x p=> by rw [addToId_apply,mem_ker.mp (h p),zero_smul,add_zero]

    have go (T : Endomorphism) (u : 0 < LinearMap.det T) (q : Fixes T W) (F : Covector)
        (h : W ≤ ker F) (i : 0 < F (T v)) (y) (a : 0 < F y) :
        ∃ T' : Endomorphism, 0 < LinearMap.det T' ∧ Fixes T' W ∧ T' v = y ∧ (P T'→P T) := by
      let x := (F (T v))⁻¹ • (y-T v)
      have b:T v+ F (T v)•x=y := by unfold x; rw [smul_inv_smul₀ i.ne',add_sub_cancel]
      have p : 0 < 1+F x := by
        apply pos_of_mul_pos_right _ i.le
        rw [←b, map_add, map_smul, smul_eq_mul] at a
        nlinarith

      refine ⟨_, ?_, ?_, ?_, s T u F x p⟩
      · rw [det_comp, det_addToId]; exact mul_pos p u
      · intro z i; rw[LinearMap.comp_apply, q _ i]; exact fix_step h _ _ i
      exact b

    obtain ⟨f, d, g⟩ := exists_separating_covector W v v'
    by_cases a : W = ker f
    · have t : T = addToId f (T v-v) := by
        refine LinearMap.ext fun x => ?_
        have r:x - f x • v ∈ W := by rw [a]; simp[g]
        have l := q _ r; rw [map_sub, map_smul] at l
        rw [addToId_apply, smul_sub]; exact (by rw [←sub_add_cancel (T x) (f x•T v), l];abel)
      have l : 0 < f (T v) := by
        have p : LinearMap.det T = 1+ (f (T v)-1) :=
          (congrArg (fun a : Endomorphism => LinearMap.det a) t).trans
            ((det_addToId ..).trans (by rw [map_sub, g]))
        linarith
      obtain ⟨A, b, c, h, m⟩ := go T u q f d l v (g ▸ zero_lt_one)
      exact m (j _ b c h)

    have w : T v ∉ W := by
      intro h
      have i : Injective T :=
        LinearMap.coe_equivOfIsUnitDet (f := T) (isUnit_iff_ne_zero.mpr u.ne') ▸
          LinearEquiv.injective _
      exact v' (i (q _ h) ▸ h)
    obtain ⟨e, h, p⟩ := exists_separating_covector W (T v) w
    obtain ⟨z, k, l⟩ :=
      (Set.not_subset (s := ((ker f) : Set AmbientSpace)) (t := (W : Set AmbientSpace))).mp
        (mt (fun i => d.antisymm i) a)
    obtain ⟨F, s', y, o⟩ : ∃ F : Covector, W ≤ ker F ∧ 0 < F (T v) ∧ F z ≠ 0 := by

      by_cases i : e z ≠ 0
      · exact ⟨e, h, p.symm ▸ zero_lt_one, i⟩
      obtain ⟨L, i', b⟩ := exists_separating_covector W z l
      refine ⟨e + L - L (T v) • e, fun x p => mem_ker.mpr ?_, ?_, ?_⟩
      · simp [mem_ker.mp (i' p), mem_ker.mp (h p)]
      · simp [p]
      simp [not_not.mp i, b]

    let x := v + ((1-F v)/F z) • z
    obtain ⟨A, b, c, k', m⟩ := go T u q F s' y x (by
      unfold x; rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ o]; linarith)
    have g' : 0<f (A v):= by rw [k']; unfold x; rw [map_add,map_smul,g,mem_ker.mp k];simp
    obtain ⟨B, d, e, h, w⟩ := go A b c f d g' v (g ▸ zero_lt_one)
    exact m (w (j _ d e h))

lemma induction_of_det_pos (T : Endomorphism) (u : 0 < LinearMap.det T) : P T :=
  induction_of_fixes one s ⊥ T u (fun x p => by simp [show x = 0 from p])

end RankOneUpdate

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Local transports -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace IsotopyExtension
variable {X : Type} [TopologicalSpace X] {K : Set X} {U : Set S.X} {t : ℝ}

def IsotopicNear (U : Set S.X) (K : Set X) (g g' : X→S.X) : Prop :=
  ∃ m : PositiveDiffeomorph S, m.IsotopicIn U ∧ ∀ x ∈ K, (m.f ∘ g)=ᶠ[𝓝 x] g'

variable {g g' g'' : X→S.X}

lemma trans (a : IsotopicNear U K g g') (b : IsotopicNear U K g' g'') : IsotopicNear U K g g'' := by
  obtain ⟨m, t, h⟩ := a; obtain ⟨n, u, i⟩ := b
  exact ⟨_, t.trans u, fun x k => ((h x k).fun_comp n.f).trans (i _ k)⟩

lemma symm (a : IsotopicNear U K g g') : IsotopicNear U K g' g := by
  obtain ⟨m, t, h⟩ := a
  exact ⟨_, t.symm, fun x k => (h x k).mono fun _ v => by change m.f.symm _ = _; rw [←v];exact m.f.symm_apply_apply _⟩

lemma of_eventuallyEq (h : ∀ x ∈ K, g =ᶠ[𝓝 x] g') : IsotopicNear U K g g' :=
  ⟨_, SmoothFamily.isotopicIn (γ := SmoothFamily.still (PositiveDiffeomorph.refl _)) rfl
      (fun _ _ => Eventually.of_forall fun _ _ => rfl), h⟩

variable {a : ℝ× S.X → S.X} {C : Set S.X}

lemma eventually_exists_extension (o : IsOpen U) (k : IsClosed C)
    (p : ∀ x ∈ C, x ∈ U ∧ ∀ᶠ r in 𝓝 x,
      a (t, r) = r ∧ ∀ᶠ z in 𝓝 (t, r), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a z) :
    ∀ᶠ w in 𝓝 t, ∃ m : PositiveDiffeomorph S, m.IsotopicIn U ∧
      ∀ x ∈ C, ∀ᶠ y in 𝓝 x, m.f y = a (w, y) := by
  let V:= U ∩ interior {r| a (t,r)=r ∧ ∀ᶠ z in 𝓝 (t,r), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a z}
  have h : IsOpen V := o.inter isOpen_interior
  have u : C ⊆ V := fun x r => ⟨(p _ r).1, mem_interior_iff_mem_nhds.mpr (p _ r).2⟩
  obtain ⟨χ, s, -, d, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) h.isClosed_compl k (disjoint_compl_left.mono_right u)
  classical
  let b : ℝ× S.X→ ℝ × S.X := fun z => (t+χ z.2*(z.1-t), z.2)
  have r : ContMDiff (TimeProductModel AmbientSpace) (TimeProductModel AmbientSpace) ∞ b :=
    (contMDiff_const.add ((s.comp contMDiff_snd).mul (contMDiff_fst.sub contMDiff_const))).prodMk contMDiff_snd
  let g z := if z.2 ∈ V then a (b z) else z.2
  have z (y) : b (t,y)=(t,y) := by simp[b]

  have l {y} (p : y ∈ V) := (show _ from (show y ∈ _ from interior_subset p.2) :
    a (t, y) = y ∧ ∀ᶠ z in 𝓝 (t, y), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a z)
  have e {y} (p:χ y=0) (w:ℝ): g (w,y)=y := by by_cases m:y∈V; simp[g,m,b,p,(l m).1];simp[g,m]
  have a' (x) : ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ g y := by
    by_cases p : x ∈ V
    · filter_upwards [(r.continuous.tendsto (t, x)).eventually ((z _).symm ▸ (l p).2),
        continuousAt_snd.eventually (h.eventually_mem p)] with y y' v
      exact (y'.comp y r.contMDiffAt).congr_of_eventuallyEq
        ((continuousAt_snd.eventually (h.eventually_mem v)).mono fun _ m => ite_eq_left m)
    filter_upwards [(continuousAt_snd.eventually (d x p)).eventually_nhds] with y j
    exact contMDiff_snd.contMDiffAt.congr_of_eventuallyEq (j.mono fun y j => e j y.1)
  have i(x) :g (t,x)=x:= by by_cases h:x∈V; simp[g,h,z,(l h).1];simp[g,h]
  filter_upwards [FamilyInverse.exists_local_route a' i] with w p
  obtain ⟨γ, t, h⟩ := p
  refine ⟨_, SmoothFamily.isotopicIn (A := U) t (?_), ?_⟩
  · intro x p; exact (d x (fun v => p v.1)).mono fun y j t => (h t y).trans (e j _)

  intro x p; filter_upwards [f x p, (show IsOpen V from o.inter isOpen_interior).mem_nhds (u p)] with y j v
  simp [h, g, b, v, j]

variable {c : ℝ×X→ S.X} (o : IsOpen U) (k : IsCompact K)

def slice {Y : Type} (c : ℝ×X→ Y) (s : ℝ) x := c (s, x)

include o k in
lemma isotopicNear_slices
    (d : ∀ t, ∃ a : ℝ×S.X→S.X, ∀ x ∈ K,
      let y := slice c t x
      ContinuousAt (slice c t) x ∧ y ∈ U ∧
      (∀ᶠ r in 𝓝 y,
        a (t, r) = r ∧ ∀ᶠ z in 𝓝 (t, r), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a z)
       ∧ ∀ᶠ u in 𝓝 x, ∀ w, a (w, slice c t u) = slice c w u)
    (s t) :
    IsotopicNear U K (slice c s) (slice c t) := by
  have l : IsLocallyConstant (fun t => IsotopicNear U K (slice c s) (slice c t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t; obtain ⟨a, q⟩ := d t
    filter_upwards [eventually_exists_extension (a := a) o (k.image_of_continuousOn
          (fun x p => (q x p).1.continuousWithinAt)).isClosed
      (t:=t) (by rintro _ ⟨x,i,rfl⟩; exact ⟨(q x i).2.1, (q x i).2.2.1⟩)] with w v
    obtain ⟨m, h, j⟩ := v

    have i : IsotopicNear U K (slice c t) (slice c w) := by
      refine ⟨m, h, fun x p => ?_⟩
      filter_upwards [(q x p).1.eventually (j _ (mem_image_of_mem (slice c t) p)),
          (q x p).2.2.2] with y g d
      exact g.trans (d _)
    exact propext ⟨fun v => trans v (symm i), fun v => trans v i⟩
  exact l.apply_eq_of_preconnectedSpace s t ▸ (of_eventuallyEq (U := U) (K := K) (g := slice c s)
      (g' := slice c s) fun _ _ => EventuallyEq.refl _ _)

end IsotopyExtension

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Acting transitively on positive germs -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace GermIsotopy
variable {f : AmbientBall S} {U : Set S.X} (o : IsOpen U) (i : f.chart 0 ∈ U)

open IsotopyExtension

lemma exists_fderiv_equiv {c : AmbientSpace→AmbientSpace} {x : AmbientSpace}
    (p : ContDiffAt ℝ ∞ c x)
    (d : (fderiv ℝ c x).det ≠ 0) :
    ∃ m : AmbientSpace≃L[ℝ]AmbientSpace, HasFDerivAt c (m : AmbientSpace→L[ℝ]AmbientSpace) x := by
  let m := LinearMap.equivOfIsUnitDet (f := (fderiv ℝ c x).toLinearMap) (isUnit_iff_ne_zero.mpr d)
  refine ⟨m.toContinuousLinearEquiv, ?_⟩
  have h : (m.toContinuousLinearEquiv : AmbientSpace→L[ℝ]AmbientSpace) = fderiv ℝ c x :=
    ContinuousLinearMap.ext (fun _ => LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet _) _)
  exact h ▸ (p.differentiableAt (by simp)).hasFDerivAt

include o i in
lemma of_smooth_family {c : ℝ×AmbientSpace→AmbientSpace}
    (s : ∀ t, ∀ᶠ w in 𝓝 (t, (0 : AmbientSpace)), ContDiffAt ℝ ∞ c w)
    (z : ∀ t : ℝ, c (t, 0) = 0)
    (d : ∀ t, 0 < (fderiv ℝ (slice c t) 0).det)
    (x y : ℝ) : IsotopicNear U {0} (f.chart ∘ slice c x) (f.chart ∘ slice c y) := by
  let D := f.chart ∘ c
  have j : 0 ∈ f.chart.source := f.disk_subset_source (by simp [closedDisk])
  refine isotopicNear_slices (c := D) o isCompact_singleton ?_ x y

  intro t
  let g := slice c t
  have zero : g 0 = 0 := z t
  have SM : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ g u :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually (s t)).mono fun _ r =>
      r.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have v := SM.self_of_nhds
  obtain ⟨a, k⟩ := exists_fderiv_equiv v (d t).ne'
  let h := v.toOpenPartialHomeomorph g k (by simp)
  have l : 0 ∈ h.source := v.mem_toOpenPartialHomeomorph_source k (by simp)
  have r : h 0 = 0 := zero
  have q : ∀ᶠ u in 𝓝 (h 0), ContDiffAt ℝ ∞ h.symm u := by
    filter_upwards [h.open_target.eventually_mem (h.map_source l),
      (h.continuousAt_symm (h.map_source l)).eventually
      ((h.left_inv l).symm ▸ (SM.and ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (v.continuousAt_fderiv (by simp))).eventually
        (lt_mem_nhds (d t)))))] with u u' b
    obtain ⟨m, t⟩ := exists_fderiv_equiv b.1 b.2.ne'
    exact h.contDiffAt_symm u' t b.1
  let A : ℝ × S.X → S.X :=
    fun w => D (w.1, h.symm (f.chart.symm w.2))
  let y := f.chart 0
  have j' : y ∈ f.chart.target := f.chart.mem_target j
  refine ⟨A, ?_⟩; intro b n; obtain rfl := show b = 0 from n

  change ContinuousAt (f.chart ∘ h) 0 ∧ _
  have Y : f.chart.symm y = h 0 := (f.chart.symm_apply_apply j).trans r.symm
  have y' : slice D t 0 = y := congrArg _ zero
  have src : h 0 ∈ f.chart.source := r.symm ▸ j
  rw [y']; refine ⟨ContinuousAt.comp (f := h) (x := 0) (f.chart.continuousAt src) v.continuousAt, i, ?_, ?_⟩
  · let b := fun w : ℝ × S.X => (w.1, h.symm (f.chart.symm w.2))
    have m : b (t, y) = (t, 0) := Prod.ext rfl (by dsimp only [b]; rw [Y, h.left_inv l])
    have p :
        ∀ᶠ w in 𝓝 (t, y), ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ,
            ℝ × AmbientSpace) ∞ b w := by

      have z : ContinuousAt (f.chart.symm ∘ Prod.snd) (t, y) :=
        ContinuousAt.comp (f := Prod.snd) (x := (t, y)) (f.chart.symm.continuousAt j')
          continuousAt_snd
      filter_upwards [z.eventually (Y ▸ q), continuousAt_snd.eventually
          (f.chart.open_target.mem_nhds j')] with w w' k
      exact contMDiffAt_fst.prodMk_space (w'.contMDiffAt.comp _
          ((f.chart.symm.contMDiffAt k).comp _ contMDiffAt_snd))
    have z' : ContinuousAt (c∘b) (t, y) :=
      (m ▸ (s t).self_of_nhds.continuousAt).comp p.self_of_nhds.continuousAt
    have a : ∀ᶠ w in 𝓝 (t, y), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ A w := by
      filter_upwards [p, p.self_of_nhds.continuousAt.eventually (m ▸ s t),
        z'.eventually (f.chart.open_source.eventually_mem (by change c _∈ _; rw [m,z];exact j))] with w w' h' k

      exact (f.chart.contMDiffAt k).comp _ (h'.contMDiffAt.comp _ w')
    filter_upwards [f.chart.open_target.eventually_mem j', (f.chart.symm.continuousAt j').eventually
       (Y ▸ h.open_target.eventually_mem (h.map_source l)),
       ((continuousAt_const.prodMk_nhds continuousAt_id).eventually a.eventually_nhds)] with w j k e
    refine ⟨?_, e⟩
    change f.chart (h (h.symm _)) = _
    rw [h.right_inv k, f.chart.apply_symm_apply j]
  filter_upwards [h.open_source.eventually_mem l, (h.continuousAt l).eventually
      (f.chart.open_source.mem_nhds src)] with b l v w
  change D (w, h.symm (f.chart.symm (f.chart (h b)))) = _
  rw [f.chart.symm_apply_apply v, h.left_inv l];rfl

include o i
open RankOneUpdate

lemma of_linear_det_pos (T : Endomorphism) (d : 0 < LinearMap.det T) :
    IsotopicNear U {0} f.chart (f.chart ∘ T) := by
  refine induction_of_det_pos (P := fun T => IsotopicNear U {0} f.chart (f.chart ∘ T))
    (of_eventuallyEq fun _ _ => Eventually.of_forall fun _ => rfl) ?_ T d
  intro A u F v h l
  let p := Real.smoothTransition
  let c := fun z : ℝ×AmbientSpace => A z.2+(p z.1*F (A z.2)) • v
  have e (t) : slice c t = ⇑((addToId F (p t • v)) ∘ₗ A) := by
    ext x : 1; rw [LinearMap.coe_comp, Function.comp_apply, addToId_apply, smul_smul, mul_comm];rfl
  have g : ContDiff ℝ ∞ c :=
    (A.toContinuousLinearMap.contDiff.comp contDiff_snd).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (F.toContinuousLinearMap.contDiff.comp (A.toContinuousLinearMap.contDiff.comp contDiff_snd))).smul contDiff_const)
  have a : IsotopicNear U {0} (f.chart ∘ slice c 1) (f.chart ∘ slice c 0) := by
    apply of_smooth_family o i (fun _ => Eventually.of_forall fun _ => g.contDiffAt)
      (fun _ => by simp [c])
    intro t; rw[e]
    let L := ((addToId F (p t • v)) ∘ₗ A)
    change 0 < (fderiv ℝ ⇑L.toContinuousLinearMap 0).det
    rw [L.toContinuousLinearMap.hasFDerivAt.fderiv]
    have k : 0 ≤ p t := Real.smoothTransition.nonneg _
    have l : p t ≤ 1 := Real.smoothTransition.le_one _

    change 0 < LinearMap.det L
    rw [LinearMap.det_comp,det_addToId,map_smul,smul_eq_mul]; exact mul_pos (by rcases eq_or_lt_of_le k with e|e; rw[←e];norm_num; nlinarith [mul_pos e h]) u
  rw [e, show p 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl, one_smul,
    show slice c 0=⇑A from funext (fun y => show A y+(p 0*F (A y)) • v = A y from by
      rw [show p 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl];simp)] at a
  exact trans l a

lemma of_det_pos {g : AmbientSpace→AmbientSpace} (z : g 0 = 0)
    (s : ∀ᶠ x in 𝓝 (0 : AmbientSpace), ContDiffAt ℝ ∞ g x)
    (d : 0 < (fderiv ℝ g 0).det) : IsotopicNear U {0} f.chart (f.chart ∘ g) := by
  let A := fderiv ℝ g 0
  let c (x : ℝ×AmbientSpace) := A x.2+x.1•(g x.2-A x.2)
  have a : IsotopicNear U {0} (f.chart ∘ slice c 0) (f.chart ∘ slice c 1) := by
    apply of_smooth_family o i
    · intro t
      exact (continuousAt_snd.eventually s).mono fun y h =>
        (A.contDiff.comp contDiff_snd).contDiffAt.add
          (contDiffAt_fst.smul ((h.comp _ contDiffAt_snd).sub ((A.contDiff.comp contDiff_snd).contDiffAt)))
    · simp [c, z]
    intro t
    have p := A.hasFDerivAt (x := 0)
    erw [(p.add (((s.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub p).const_smul t)).fderiv]; simpa[A] using d

  rw [show slice c 0=⇑A from funext
      fun _ => by simp [slice, c], show slice c 1 = g from funext fun _ => by simp [slice, c]] at a
  exact trans (of_linear_det_pos o i A.toLinearMap d) a

end GermIsotopy

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open IsotopyExtension BallIsotopy
variable {a b : AmbientBall S} {V : Set S.X}
    (o : IsOpen V) (i : a.body ⊆ V) (j : b.body ⊆ V)
    (k : a.chart 0 = b.chart 0)

private lemma zero_mem_chart_source : 0 ∈ a.chart.source :=
  a.disk_subset_source (by simp [closedDisk])

include o i k in
private lemma isotopicNear_zero : IsotopicNear V {0} a.chart b.chart := by
  let g := b.chart.trans a.chart.symm
  have z : b.chart 0 ∈ a.chart.target := k ▸ a.chart.mem_target zero_mem_chart_source
  have l : 0 ∈ g.source := ⟨zero_mem_chart_source, z⟩
  have d:ℬ.positive (g.trans (refl AmbientSpace AmbientSpace)) 0 := by
    apply ((ℬ.preservesOrientation_comp b.preserves_orientation
          (ℬ.preservesOrientation_symm a.preserves_orientation)) (refl AmbientSpace AmbientSpace) _
        l trivial).mpr
    change 0 < (tangent _ _).det
    rw [tangent_refl];change 0 < (LinearMap.id (R := ℝ) (M := AmbientSpace)).det; simp
  exact IsotopyExtension.trans (GermIsotopy.of_det_pos (f := a) (g := g) o (i a.center_body)
    ((congrArg a.chart.symm k.symm).trans (a.chart.symm_apply_apply zero_mem_chart_source))
    ((g.open_source.eventually_mem l).mono fun _ m => (g.contMDiffAt m).contDiffAt)
    (mfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := 0) ▸ d))
    (of_eventuallyEq fun x h => by
      obtain rfl := show x = 0 from h
      exact (g.open_source.eventually_mem l).mono fun x p => a.chart.apply_symm_apply p.2)

variable {r : ℝ} (u : r ∈ Ioc 0 1)

def scaledChart (a : AmbientBall S) (r : ℝ) := fun x => a.chart (r•x)

include o i u in
lemma isotopicNear_scaledChart : IsotopicNear V (closedDisk 4) a.chart (scaledChart a r) := by
  let p := fun t => 1+(r-1)*Real.smoothTransition t
  have h t : p t ∈ Ioc 0 1 := by
    have j := Real.smoothTransition.nonneg t
    have z := Real.smoothTransition.le_one t
    constructor <;> unfold p <;> nlinarith [u.1, u.2]
  have scale t {x} (h' : x ∈ closedDisk 4) :=
    Radial.scale_mem (Ioc_subset_Icc_self (h t)) h'
  let c : ℝ × AmbientSpace→ S.X := fun z => scaledChart a (p z.1) z.2
  have e:slice c 0 = a.chart := by funext; simp [slice,c,p,scaledChart]
  have n:slice c 1 = scaledChart a r := by funext;simp[slice,c,p]
  rw [←e, ←n]
  refine isotopicNear_slices o (isCompact_closedBall ..) ?_ ..
  intro t
  let L : ℝ × S.X→ AmbientSpace := fun z => (p z.1 / p t) • (a.chart.symm z.2)
  have m {y}(z : y ∈ a.chart.target) : L (t, y) ∈ a.chart.source := by
    simp [L, (h t).1.ne']; exact a.chart.mem_source z
  have u {z : ℝ × S.X} (w : z.2 ∈ a.chart.target) :
      ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ L z := by
    have v : ContDiff ℝ ∞ fun x => p x / p t := by
      have := Real.smoothTransition.contDiff (n:=⊤)
      unfold p; simp only [div_eq_mul_inv];fun_prop
    exact (v.contMDiff.comp contMDiff_fst).contMDiffAt.smul
      ((a.chart.symm.contMDiffAt w).comp _ contMDiffAt_snd)

  refine ⟨a.chart ∘ L, fun x hx => ?_⟩
  have q := scale t hx
  have v := a.disk_subset_source q
  have w:Continuous fun y:AmbientSpace=> p t • y := by fun_prop
  refine ⟨ContinuousAt.comp (f := fun y => p t • y) (x := x) (a.chart.continuousAt v)
      w.continuousAt,
    i ⟨_, q, rfl⟩, ?_, ?_⟩
  · filter_upwards [a.chart.open_target.mem_nhds (a.chart.mem_target v)] with y d
    refine ⟨?_, ((continuousAt_snd.eventually (a.chart.open_target.mem_nhds d)).and
      ((u (z := (t, y)) d).continuousAt.eventually (a.chart.open_source.eventually_mem (m d)))).mono fun z j =>
      (a.chart.contMDiffAt j.2).comp _ (u j.1)⟩
    simp [L, (h t).1.ne']; exact a.chart.apply_symm_apply d
  filter_upwards [w.continuousAt.eventually (a.chart.open_source.eventually_mem v)] with y y' k
  change a.chart ((p k / p t) • a.chart.symm (a.chart _)) = _
  rw [a.chart.symm_apply_apply y', div_eq_mul_inv, mul_smul, inv_smul_smul₀ (h t).1.ne'];rfl

include o i j
include k in
private lemma isotopicNear_of_same_center : IsotopicNear V (closedDisk 4) a.chart b.chart := by
  obtain ⟨m, v, t⟩ := isotopicNear_zero o i k
  obtain ⟨ε, d, h⟩ := Metric.mem_nhds_iff.mp ((t _ (Set.mem_singleton 0)).eventually_nhds)
  let r := min 1 (ε/2)
  have u : r ∈ Ioc 0 1 := ⟨lt_min zero_lt_one (half_pos d), min_le_left ..⟩

  have w:Continuous fun x:AmbientSpace=>r•x:= by fun_prop
  exact IsotopyExtension.trans (isotopicNear_scaledChart o i u) (IsotopyExtension.trans
      ⟨m, v, fun x a =>
    w.continuousAt.eventually (h (Metric.mem_ball.mpr (dist_zero_right (E := AmbientSpace) _ ▸
      (Radial.norm_scale u.1.le a).trans_lt ((min_le_right ..).trans_lt (half_lt_self d)))))⟩
    (symm (isotopicNear_scaledChart o j u)))

theorem isotopicNear_charts (v : IsPreconnected V) :
    IsotopicNear V (closedDisk 4) a.chart b.chart := by
  obtain ⟨m, v, k⟩ :=
    exists_move_of_isPreconnected v (i a.center_body) (j b.center_body) o Subset.rfl
  have w:(pushPort m a).body⊆V := by rw[pushPort_body];exact (image_mono i).trans (v.within.mapsTo Subset.rfl).image_subset
  exact IsotopyExtension.trans ⟨m, v, fun _ _ => Eventually.of_forall fun _ => rfl⟩
    (isotopicNear_of_same_center o w j k)

omit o i j in
lemma isotopicNear_charts_in_ball {f : AmbientBall S} (i : a.body ⊆ f.inside)
    (j : b.body ⊆ f.inside) :
    IsotopicNear f.inside (closedDisk 4) a.chart b.chart :=
  isotopicNear_charts f.inside_open i j (by obtain ⟨U, z⟩ := exists_chart_interior f; rw [←z]; exact U.isConnected_region.2)

end

end OAI.Geometry.Skein.ArityExtension
