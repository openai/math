import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import OAI.Geometry.Skein.Projection.LocalCharts

/-!
Compact support and invertibility of the derivative control families of spatial changes of
coordinates.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

namespace UpperCompactAt

variable {Y Z U D : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U]
  [TopologicalSpace D]
   {p : Y} {s : Y→Set Z}

lemma back (f : D→Y) {d} (c : ContinuousAt f d)
   (h : UpperCompactAt s (f d)) : UpperCompactAt (fun x => s (f x)) d :=
 ⟨h.compact, fun o k => c.eventually (h.eventually_subset o k)⟩

lemma inter (h : UpperCompactAt s p) (a : Set (Y×Z)) (b : IsClosed a) :
    UpperCompactAt (fun y => s y ∩ (fun z => (y, z)) ⁻¹' a) p := by
 refine ⟨h.compact.inter_right (b.preimage (continuous_const.prodMk continuous_id)),
   fun {U} o m => ?_⟩
 have E := h.through (P := fun y z => (y, z) ∈ a → z ∈ U) (by
    intro z g
    by_cases t : (p, z) ∈ a
    · exact ((continuousAt_snd (p := (p, z))).eventually (o.eventually_mem (m ⟨g, t⟩))).mono fun _ i
        _ _ => i
    exact (b.isOpen_compl.eventually_mem t).mono fun _ j _ l => (j l).elim)
 exact E.mono fun y t _ i => t _ i.1 i.2

lemma image (f : Z→D) (c : Continuous f) (h : UpperCompactAt s p) :
    UpperCompactAt (fun y => f '' s y) p :=
 ⟨h.compact.image c, fun o t => (h.eventually_subset (o.preimage c) (image_subset_iff.mp t)).mono
     fun _ x => image_subset_iff.mpr x⟩

lemma near_uniform {K : Set Z} {P : Y→Z→Prop} (k : IsCompact K)
   (h : ∀z ∈ K, ∀ᶠ t in 𝓝 (p, z), P t.1 t.2) : ∀ᶠ q in 𝓝 p, ∀z ∈ K, P q z :=
  UpperCompactAt.through (f := fun _ => K) ⟨k, fun _ e => Eventually.of_forall fun _ => e⟩
    (fun z e => (h z e).mono fun _ m _ => m)

lemma around {s : Y×U→Set Z} {K : Set U} (k : IsCompact K) (h : ∀u ∈ K, UpperCompactAt s (p, u)) :
    UpperCompactAt (fun y=>{x:U×Z|x.1∈K ∧ x.2∈s (y,x.1)}) p:=by
 refine ⟨?_, ?_⟩
 · apply isCompact_iff_finite_subcover.mpr
   intro ι W wo cof
   have ex : ∀u ∈ K, ∃ m : Finset ι,
       ∀ᶠ v in 𝓝 u, ∀z ∈ s (p, v), (v, z) ∈ ⋃i ∈ m, W i := by
     intro u y
     obtain ⟨m, mh⟩ :=
       ((isCompact_singleton (x := u)).prod (h u y).compact).elim_finite_subcover W wo
       (fun w m => cof ⟨by rw [show w.1 = u from m.1];exact y, by rw [show w.1 = u from m.1];exact m.2⟩)

     exact ⟨m, (back (fun v => (p, v)) (continuousAt_const.prodMk continuousAt_id)
       (h u y)).through (fun z g => ((isOpen_biUnion fun i _ => wo i).eventually_mem
          (mh (show (u, z) ∈ _ from ⟨rfl, g⟩))).mono fun _ j _ => j)⟩
   choose M H using fun u : K => ex u.1 u.2
   obtain ⟨a, t⟩ := k.elim_finite_subcover
      (fun u:K=>interior {v|∀z∈s (p,v), (v,z) ∈ ⋃i∈ M u, W i})
      (fun _ => isOpen_interior) (fun y i => mem_iUnion.mpr ⟨⟨_, i⟩, mem_interior_iff_mem_nhds.mpr (H ⟨y, i⟩)⟩)
   refine ⟨a.biUnion M, fun x h => ?_⟩
   obtain ⟨u, e, d⟩ := mem_iUnion₂.mp (t h.1)
   obtain ⟨i, l, r⟩ := mem_iUnion₂.mp (interior_subset d _ h.2)
   exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨_, e, l⟩, r⟩
 intro E o l
 suffices t :
     ∀ᶠ y in 𝓝 p, ∀u ∈ K, ∀z ∈ s (y, u), (u, z) ∈ E from t.mono fun _ g _ e => g _ e.1 _ e.2
 exact near_uniform k fun u e => (h u e).through (P := fun a z => (a.2, z) ∈ E)
    fun z f => (((continuousAt_fst (p := ((p, u), z))).snd.prodMk continuousAt_snd).eventually
     (o.eventually_mem (l (show (u, z) ∈ _ from ⟨e, f⟩)))).mono fun _ g _ => g

lemma test_near {t : Y → Set U} {p' : Y} (h : UpperCompactAt s p) (j : UpperCompactAt t p')
   {P : Y×Z→Y×U→Prop}
   (v : ∀z ∈ s p, ∀u ∈ t p', ∀ᶠ r in 𝓝 ((p, z), p', u), r.1.2 ∈ s r.1.1 → r.2.2 ∈ t r.2.1 →
       P r.1 r.2) :
   ∀ᶠ q in 𝓝 (p, p'), ∀z ∈ s q.1, ∀u ∈ t q.2, P (q.1, z) (q.2, u) := by
 refine UpperCompactAt.through (f := fun q : Y×Y => s q.1) (back Prod.fst continuousAt_fst h) fun z
   b => ?_
 refine UpperCompactAt.through (f := fun q : (Y×Y)×Z => t q.1.2)
    (back _ continuousAt_fst.snd j)
    (P := fun q u => q.2 ∈ s q.1.1 → P (q.1.1, q.2) (q.1.2, u)) (y := ((p, p'), z)) ?_ |>.mono
        (fun _ g x _ k => g _ k x)
 intro u c
 exact (((continuousAt_fst.fst.fst.prodMk continuousAt_fst.snd).prodMk
      (continuousAt_fst.fst.snd.prodMk continuousAt_snd)).eventually (v _ b _ c)).mono
       fun _ e i x => e x i

end UpperCompactAt

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth global ambient transformation. -/
structure SmoothInvertible (f : E→E) : Prop where
 smooth : ContDiff ℝ ∞ f
 bijective : Bijective f
 surjective_fderiv(x : E) : Surjective (fderiv ℝ f x)

namespace SmoothInvertible
variable {f : E→E} (h : SmoothInvertible f)

omit [FiniteDimensional ℝ E] in
lemma id : SmoothInvertible (fun x : E => x) where
 smooth := contDiff_id
 bijective := bijective_id
 surjective_fderiv x:=by rw [fderiv_fun_id]; exact surjective_id

def derivEquiv (h : SmoothInvertible f) (x : E) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr (h.surjective_fderiv _), h.surjective_fderiv x⟩).toContinuousLinearEquiv

def inverse (h : SmoothInvertible f) : E→E := (Equiv.ofBijective f h.bijective).symm

omit [FiniteDimensional ℝ E] in
lemma right_inv (h : SmoothInvertible f) (y) : f (h.inverse y) = y :=
  Equiv.apply_symm_apply (Equiv.ofBijective f h.bijective) _

omit [FiniteDimensional ℝ E] in
lemma left_inv (h : SmoothInvertible f) (x) : h.inverse (f x) = x :=
  Equiv.symm_apply_apply _ _

theorem smooth_inverse (h : SmoothInvertible f) : ContDiff ℝ ∞ h.inverse := by
 let := FiniteDimensional.complete ℝ E
 apply contDiff_iff_contDiffAt.mpr
 intro y
 obtain ⟨x, rfl⟩ := h.bijective.2 y
 have g := h.smooth.contDiffAt (x := x)
 let w := g.toOpenPartialHomeomorph f
     (show HasFDerivAt f (derivEquiv h x).toContinuousLinearMap x from
       (g.differentiableAt (by simp)).hasFDerivAt) (by simp)
 apply (g.to_localInverse (show HasFDerivAt f (derivEquiv h x).toContinuousLinearMap x from
      (g.differentiableAt (by simp)).hasFDerivAt) (by simp)).congr_of_eventuallyEq
 exact (w.open_target.eventually_mem (w.map_source
     (g.mem_toOpenPartialHomeomorph_source
       (show HasFDerivAt f (derivEquiv h x).toContinuousLinearMap x from
      (g.differentiableAt (by simp)).hasFDerivAt) (by simp)))).mono
       fun y i => h.bijective.1 ((right_inv h y).trans (w.right_inv i).symm)

def homeomorph (h : SmoothInvertible f) : E ≃ₜ E where
 toEquiv := Equiv.ofBijective f h.bijective
 continuous_toFun := h.smooth.continuous
 continuous_invFun := h.smooth_inverse.continuous

variable {g : E→E}
open scoped NNReal

lemma invertible_of_small_derivative (s : ContDiff ℝ ∞ g)
  (c : ∀x, ‖fderiv ℝ g x‖ ≤ 2⁻¹) : SmoothInvertible (fun x => x+g x) := by
 let := FiniteDimensional.complete ℝ E
 have l : LipschitzWith (2⁻¹ : ℝ≥0) g := lipschitzWith_of_nnnorm_fderiv_le
    (s.differentiable (by simp)) fun x => by
      erw [← NNReal.coe_le_coe];simpa using c x
 have d(y : E) : ContractingWith (2⁻¹ : ℝ≥0) (fun x => y-g x) :=
   ⟨by norm_num, by simpa using (show LipschitzWith 0 (fun _ : E => y) from fun x z => by simp).sub l⟩
 refine ⟨contDiff_id.add s, ⟨?_, fun y => ?_⟩, fun x => ?_⟩
 · intro x y e
   exact ((d (x+g x)).fixedPoint_unique (x := x) (show x+g x-g x = x by abel)).trans
    ((d (x+g x)).fixedPoint_unique (x := y)
     (show x+g x-g y=y by dsimp at e;rw [e]; abel)).symm
 · exact ⟨_, eq_sub_iff_add_eq.mp (d y).fixedPoint_isFixedPt.symm⟩

 change Surjective ⇑(fderiv ℝ (fun x => _root_.id x+g x) x)
 rw [fderiv_fun_add differentiableAt_id (s.differentiable (by simp) _), fderiv_id]
 apply LinearMap.injective_iff_surjective.mp
 apply LinearMap.ker_eq_bot.mp ∘ LinearMap.ker_eq_bot'.mpr
 intro w i
 have e := (fderiv ℝ g x).le_opNorm w

 rw [show fderiv ℝ g x w = -w from eq_neg_of_add_eq_zero_right i, norm_neg] at e
 have p := mul_le_mul_of_nonneg_right (c x) (norm_nonneg w)
 exact norm_eq_zero.mp (by linarith [norm_nonneg w])

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {F : Θ×E→E} {q : Θ} {K : Set E}
/-- If displacement is compactly supported and zero at q. -/
lemma supported (z : ContDiff ℝ ∞ F)
 (e : ∀x, F (q, x) = 0)
 (k : IsCompact K)
 (r : ∀t x, x ∉ K→F (t, x) = 0) :
 ∀ᶠ t in 𝓝 q, SmoothInvertible (fun x => x+F (t, x)) := by
 have w : ∀ᶠ u in 𝓝 q, ∀x ∈ K, ‖fiberDeriv F (u, x)‖ ≤ 2⁻¹ :=
   UpperCompactAt.near_uniform k fun x _ =>
  (((continuous_fiberDeriv (n:=∞) z.contDiffAt).continuousAt (x := (q, x))).norm).eventually
    (ge_mem_nhds (show ‖fiberDeriv F (q, x)‖ < 2⁻¹ from by
       unfold fiberDeriv; rw [funext e]; simp))
 filter_upwards [w] with v t
 refine invertible_of_small_derivative (z.comp (contDiff_const.prodMk contDiff_id)) fun x => ?_
 by_cases u : x ∈ K
 · exact t x u
 rw [(show (fun y => F (v, y)) =ᶠ[𝓝 x] (fun _ :
         E => (0 : E)) from (k.isClosed.isOpen_compl.eventually_mem u).mono fun y m =>
      show (fun y => F (v, y)) y = (fun _ : E => (0 : E)) y from r v y m).fderiv_eq]
 simp

end SmoothInvertible

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

namespace SmoothInvertible
variable {f g : E→E}

omit [FiniteDimensional ℝ E] in
theorem mul (u : SmoothInvertible f) (v : SmoothInvertible g) :
    SmoothInvertible (fun x => f (g x)) where
 smooth := u.smooth.comp v.smooth
 bijective := u.bijective.comp v.bijective
 surjective_fderiv x := by
   rw [fderiv_fun_comp _ (u.smooth.differentiable (by simp) _) (v.smooth.differentiable
         (by simp) _)]
   exact (u.surjective_fderiv _).comp (v.surjective_fderiv _)

theorem symm (u : SmoothInvertible f) : SmoothInvertible u.inverse where
 smooth := u.smooth_inverse
 bijective := u.homeomorph.symm.bijective
 surjective_fderiv z := by
   obtain ⟨x, rfl⟩ := u.bijective.2 z
   have h := fderiv_fun_comp x (u.smooth_inverse.differentiable (by simp) (f x))
     (u.smooth.differentiable (by simp) _)
   rw [funext u.left_inv, fderiv_fun_id] at h
   exact fun w => ⟨_, (DFunLike.congr_fun h w).symm⟩

end SmoothInvertible

structure DiffeomorphismFamily (f : J→E→E) : Prop where
  invertible (j : J) : SmoothInvertible (f j)
  smooth : ContDiff ℝ ∞ (Function.uncurry f)

namespace DiffeomorphismFamily
variable {f g : J→E→E}

def act (f : J→E→E) (x : J×E) := (x.1, f x.1 x.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
lemma lift (h : DiffeomorphismFamily f) : SmoothInvertible (act f) := by
 let a := act (fun j => (h.invertible j).inverse)
 refine ⟨contDiff_fst.prodMk h.smooth, ⟨Function.LeftInverse.injective
       (g := a) fun x => Prod.ext rfl ((h.invertible _).left_inv _),
     fun y => ⟨a y, Prod.ext rfl ((h.invertible _).right_inv _)⟩⟩, ?_⟩
 intro z
 rw [show act f = fun z : J×E => (z.1, Function.uncurry f z) from rfl,
      (hasFDerivAt_fst.prodMk (h.smooth.differentiable (by simp) z).hasFDerivAt).fderiv]
 let g := fderiv ℝ (Function.uncurry f) z
 rintro ⟨i, w⟩
 obtain ⟨u, e⟩ := (h.invertible z.1).surjective_fderiv z.2 (w-g (i, 0))
 refine ⟨(i, u), Prod.ext rfl ?_⟩
 have e' : g (0, u) = w-g (i, 0) := by
    rcases z with ⟨j, x⟩
    have t := fiberDeriv_eq (h.smooth.differentiable (by simp) (j, x))
    exact Eq.trans ((DFunLike.congr_fun t u).symm) e
 change g (i, u) = w
 rw [show (i, u) = (i, (0 : E))+(0, u) by simp, map_add, e', add_sub_cancel]

def inv (h : DiffeomorphismFamily f) := fun j => (h.invertible j).inverse

lemma back (h : DiffeomorphismFamily f) : DiffeomorphismFamily h.inv where
 invertible j := (h.invertible j).symm
 smooth := by
   have t : act h.inv = h.lift.inverse := funext fun x => h.lift.bijective.1
    ((Prod.ext (x := act f (act h.inv x)) (y := x) rfl ((h.invertible _).right_inv _)).trans (h.lift.right_inv x).symm)
   exact (t.symm ▸ h.lift.smooth_inverse : ContDiff ℝ ∞ (act h.inv)).snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J]
lemma mul (h : DiffeomorphismFamily f) (k : DiffeomorphismFamily g) :
    DiffeomorphismFamily (fun j x => f j (g j x)) where
 invertible j := (h.invertible j).mul (k.invertible _)
 smooth := h.smooth.comp (contDiff_fst.prodMk k.smooth)

lemma id : DiffeomorphismFamily (fun _ : J => fun x : E => x) where
 invertible _ := SmoothInvertible.id
 smooth := contDiff_snd

end DiffeomorphismFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

lemma eventually_nhdsSet_iff {α : Type*} [TopologicalSpace α] {P : α→Prop} {K : Set α} :
 (∀ᶠ z in 𝓝ˢ K, P z) ↔ ∀x ∈ K, ∀ᶠ z in 𝓝 x, P z := by
 change {x|P x}∈𝓝ˢ K ↔_
 simp only [←subset_interior_iff_mem_nhdsSet, subset_def, mem_interior_iff_mem_nhds]
 rfl

lemma exists_cutoff {K U : Set E} (k : IsCompact K) (s : U∈𝓝ˢ K) :
 ∃(b : E→ℝ) (L : Set E), ContDiff ℝ ∞ b ∧ (∀x, b x ∈ Icc 0 1) ∧
    (∀ᶠ x in 𝓝ˢ K, b x = 1) ∧ IsCompact L ∧ L ⊆ U ∧ ∀x ∉ L, b x = 0 := by
 obtain ⟨L, ⟨m, h⟩, p⟩ := k.nhdsSet_basis_isCompact.mem_iff.mp s
 obtain ⟨f, a, w, c⟩ := isOpen_interior (s := L) |>.exists_contDiff_support_eq (n:=⊤)
 obtain ⟨r, i, u⟩ := k.exists_forall_le' w.continuous.continuousOn (a := 0)
   fun z e => lt_of_le_of_ne (c (mem_range_self z)).1
     (ne_comm.mp ((a.symm ▸ (subset_interior_iff_mem_nhdsSet.mpr m e)) : z ∈ Function.support f))
 refine ⟨fun x => Real.smoothTransition (f x/(r/2)), L, Real.smoothTransition.contDiff.comp
   (w.div_const _), fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
   eventually_nhdsSet_iff.mpr ?_, h, p, ?_⟩

 · intro x e
   filter_upwards [w.continuous.continuousAt (x := x)|>.eventually
      (le_mem_nhds (show r/2<f x by linarith [u x e]))] with y p
   exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 p)
 intro x e
 show Real.smoothTransition _ = 0
 rw [show f x = 0 from not_not.mp (show x ∉ Function.support f by rw [a];exact fun m => e (interior_subset m))]
 exact Real.smoothTransition.zero_of_nonpos (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
lemma smooth_cutoff {b : E→ℝ} {p : E→J} {L : Set E} (w : ContDiff ℝ ∞ b)
    (e : IsClosed L) (c : ∀x ∉ L, b x = 0)
    (t : ∀x ∈ L, ContDiffAt ℝ ∞ p x) :
   ContDiff ℝ ∞ (fun x => b x•p x) :=
 contDiff_iff_contDiffAt.mpr fun x => by
   by_cases h : x ∈ L
   · exact w.contDiffAt.smul (t _ h)
   exact contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0)
      ((e.isOpen_compl.eventually_mem h).mono fun y i => show b y•p y = 0 by rw [c y i, zero_smul])

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_product_neighborhood {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {L : Set Y}
    {P : X×Y→Prop} (h : IsCompact K) (g : IsCompact L)
    (p : ∀ x ∈ K, ∀y ∈ L, ∀ᶠ z in 𝓝 (x, y), P z) :
    ∃ S ∈𝓝ˢ K, ∃ T∈𝓝ˢ L, ∀x ∈ S, ∀y ∈ T, P (x, y) := by
 obtain ⟨S,T,a,b,c,d,f⟩:=generalized_tube_lemma h g (isOpen_interior (s:={z|P z}))
    (fun ⟨x, y⟩ e => mem_interior_iff_mem_nhds.mpr (p x e.1 y e.2))
 exact ⟨S, mem_nhdsSet.mpr ⟨_, Subset.rfl, a, c⟩, T, mem_nhdsSet.mpr ⟨_, Subset.rfl, b, d⟩,
    fun _ i _ j => interior_subset (f ⟨i, j⟩)⟩

/-- Smooth local diffeo property. -/
structure LocallyInvertible (f : E→E) (x : E) : Prop where
 smoothNear : SmoothNear f x
 surjective_deriv : Function.Surjective (fderiv ℝ f x)

namespace LocallyInvertible
variable {f : E→E} {x : E}

variable [CompleteSpace E]

def derivEquiv (n : LocallyInvertible f x) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
   ⟨LinearMap.injective_iff_surjective.mpr n.surjective_deriv, n.surjective_deriv⟩).toContinuousLinearEquiv

omit [CompleteSpace E] in
theorem hasFDerivAt (n : LocallyInvertible f x) :
    HasFDerivAt f (n.derivEquiv.toContinuousLinearMap) x :=
  (n.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt

def partialHomeomorph (n : LocallyInvertible f x) : OpenPartialHomeomorph E E :=
  n.smoothNear.self_of_nhds.toOpenPartialHomeomorph _ n.hasFDerivAt (by simp)

lemma mem_source (n : LocallyInvertible f x) : x ∈ n.partialHomeomorph.source :=
  n.smoothNear.self_of_nhds.mem_toOpenPartialHomeomorph_source n.hasFDerivAt (by simp)

omit [CompleteSpace E] in
lemma det_ne_zero_iff_surjective (g : E→L[ℝ]E) : g.det ≠ 0 ↔ Function.Surjective g :=
   (LinearMap.det_eq_zero_iff_ker_ne_bot.not.trans Classical.not_not).trans
    (LinearMap.ker_eq_bot.trans LinearMap.injective_iff_surjective)

omit [CompleteSpace E] in
lemma eventually_locallyInvertible (k : LocallyInvertible f x) :
    ∀ᶠ y in 𝓝 x, LocallyInvertible f y := by
  filter_upwards [((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).continuousAt.comp
      (k.smoothNear.self_of_nhds.fderiv_right (m:=∞) le_rfl).continuousAt).eventually
      (isOpen_ne.mem_nhds ((det_ne_zero_iff_surjective _).mpr k.surjective_deriv)), k.smoothNear.eventually_nhds] with y s p
  exact ⟨p, (det_ne_zero_iff_surjective _).mp s⟩

private lemma smoothAt_inverse {f g : E→E} (n : LocallyInvertible f x)
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
   ContDiffAt ℝ ∞ g (f x) := by
  have e : g =ᶠ[𝓝 (n.partialHomeomorph x)] n.partialHomeomorph.symm := by
      rw [← n.partialHomeomorph.map_nhds_eq n.mem_source, eventuallyEq_map]
      filter_upwards [h, n.partialHomeomorph.open_source.eventually_mem n.mem_source] with y a m
      exact a.trans (n.partialHomeomorph.left_inv m).symm
  exact (n.smoothNear.self_of_nhds.to_localInverse n.hasFDerivAt (by simp)).congr_of_eventuallyEq e

/-- `LocallyInvertible` inverse via composition identity. -/
lemma locallyInvertible_inverse {f g : E→E} (n : LocallyInvertible f x)
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : LocallyInvertible g (f x) := by

 have v : SmoothNear g (f x) := by
   unfold SmoothNear
   rw [show f x = n.partialHomeomorph x from rfl, ← n.partialHomeomorph.map_nhds_eq n.mem_source,
       eventually_map]
   exact (n.eventually_locallyInvertible.and h.eventually_nhds).mono fun _ q => smoothAt_inverse q.1
     q.2

 refine ⟨v, fun w => ⟨fderiv ℝ f x w, ?_⟩⟩
 have e :=
   fderiv_comp x (v.self_of_nhds.differentiableAt (by simp))
     (n.smoothNear.self_of_nhds.differentiableAt (by simp))
 rw [(show g∘f=ᶠ[𝓝 x]id from h).fderiv_eq, fderiv_id] at e
 exact (DFunLike.congr_fun e w).symm

end LocallyInvertible

/-- One inverse everywhere around compact set. -/
lemma LocallyInvertible.exists_inverse_near_compact {f : E→E} {K : Set E}
    (k : IsCompact K) (n : ∀x ∈ K, LocallyInvertible f x)
    (i : InjOn f K) : ∃g : E→E, (∀ᶠ x in 𝓝ˢ K, g (f x) = x) ∧
      (∀ᶠ y in 𝓝ˢ (f '' K), LocallyInvertible g y) := by
 let := FiniteDimensional.complete ℝ E
 obtain ⟨S, l, T, m, p⟩ :=
   exists_product_neighborhood (P := fun z : E×E => f z.1 = f z.2→z.1 = z.2) k k fun x hx y hy => by
   by_cases e : f x = f y
   · cases i hx hy e
     let o := (n _ hx).partialHomeomorph
     have j := o.open_source.eventually_mem (n x hx).mem_source
     filter_upwards [continuousAt_fst.eventually j, continuousAt_snd.eventually j] with z u v
     exact fun t => o.injOn u v t

   have h := continuousAt_fst (p := (x, y))
   have u : ContinuousAt (fun z => (f z.1, f z.2)) (x, y) :=
     (((n _ hx).smoothNear.self_of_nhds.continuousAt).comp h).prodMk
      (((n _ hy).smoothNear.self_of_nhds.continuousAt).comp continuousAt_snd)
   exact (u.eventually (isClosed_diagonal.isOpen_compl.eventually_mem e)).mono
      fun z hz e => (hz e).elim
 have r : InjOn f (S∩T) := fun _ a _ b e => p _ a.1 _ b.2 e
 have h : ∀ᶠ x in 𝓝ˢ K, Function.invFunOn f (S∩T) (f x) = x := by
   filter_upwards [inter_mem l m] with z u
   exact r.leftInvOn_invFunOn u
 refine ⟨_, h, eventually_nhdsSet_iff.mpr ?_⟩
 rintro _ ⟨z, u, rfl⟩
 exact (locallyInvertible_inverse (n z u) (eventually_nhdsSet_iff.mp h z
       u)).eventually_locallyInvertible

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

variable {Y : Type} [TopologicalSpace Y]
variable {E : Type} [TopologicalSpace E] {p : Y} {s : Y→Set E}
namespace UpperCompactAt

lemma absent [T2Space E] (h : UpperCompactAt s p) {x : E} (i : x ∉ s p) :
   ∀ᶠ z in 𝓝 (p, x), z.2 ∉ s z.1 := by
 obtain ⟨_, _, v, u, m, n, d⟩ := h.compact.separation_of_notMem i
 filter_upwards [continuousAt_fst.eventually (h.eventually_subset v m), continuousAt_snd.eventually
     (u.eventually_mem n)]
   with z f g
 exact fun w => disjoint_left.mp d (f w) g

lemma locally_compact_bound [LocallyCompactSpace E] (h : UpperCompactAt s p) :
 ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, s q ⊆ K := by
 obtain ⟨K, k, i, _⟩ := exists_compact_between h.compact isOpen_univ (subset_univ _)
 exact ⟨K, k, (h.eventually_subset isOpen_interior i).mono fun _ t => t.trans interior_subset⟩

theorem of_local_bound
 (n : ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, s q ⊆ K)
 (v : ∀x ∉ s p, ∀ᶠ z in 𝓝 (p, x), z.2 ∉ s z.1) :
   UpperCompactAt s p := by
 obtain ⟨K, k, y⟩ := n
 have a : IsClosed (s p) := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x t =>
     (continuousAt_const.prodMk continuousAt_id).eventually (v x t))
 refine ⟨k.of_isClosed_subset a y.self_of_nhds, fun {U} o i => ?_⟩
 have e : ∀ᶠ q in 𝓝 p, ∀x ∈ K, x ∈ s q→x ∈ U := near_uniform k (fun x _ => by
    by_cases j : x ∈ s p
    · exact (continuousAt_snd.eventually (o.eventually_mem (i j))).mono fun _ h _ => h
    exact (v x j).mono fun _ h n => (h n).elim)
 exact (e.and y).mono fun _ m x l => m.1 _ (m.2 l) l

end UpperCompactAt

end

end OAI.Geometry.Skein.Projection
