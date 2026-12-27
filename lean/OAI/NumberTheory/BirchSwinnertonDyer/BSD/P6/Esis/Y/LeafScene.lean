module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf.LeafAnalytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SceneInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Leaf charts are locally biholomorphic

Use injectivity in one dimension, first on the base, then on fibers.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Function Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Y

open Cubic Edge


public lemma deriv_ne_of_inj {f : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ f z)
    (h : ∃ s ∈ 𝓝 z, Set.InjOn f s) : deriv f z ≠ 0 := by
  obtain ⟨s,hs,h⟩ := h
  have k : ¬ ∀ᶠ x in 𝓝 z, f x - f z = 0 := by
    intro H
    obtain ⟨x,hx,hxs,e⟩ := ((show ∀ᶠ x in 𝓝[≠] z, x ≠ z from self_mem_nhdsWithin).and
      ((eventually_mem_set.mpr hs |>.and H).filter_mono nhdsWithin_le_nhds)).exists
    exact hx (h hxs (mem_of_mem_nhds hs) (sub_eq_zero.mp e))
  obtain ⟨n,g,b,hg,e⟩ := (a.fun_sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr k
  simp only [smul_eq_mul] at e
  have hn : n ≠ 0 := by
    rintro rfl
    exact hg (by simpa using e.self_of_nhds.symm)
  rcases eq_or_ne n 1 with rfl|hn'
  · simp only [pow_one] at e
    have de := ((hasDerivAt_id' z).sub_const z).mul b.differentiableAt.hasDerivAt
    have df := a.differentiableAt.hasDerivAt.sub_const (f z)
    rw [df.unique (de.congr_of_eventuallyEq e)]; simpa using hg
  let p (x : ℂ) := (x - z) * Complex.exp (Complex.log (g x / g z) / n)
  have pz : p z = 0 := by simp [p]
  have c : AnalyticAt ℂ p z :=
    (analyticAt_id.sub analyticAt_const).mul
      ((((b.div analyticAt_const hg).clog (by simp [hg])).div analyticAt_const
        (by exact_mod_cast hn)).cexp)
  have d : ∀ᶠ x in 𝓝 z, f x - f z = p x ^ n * g z := by
    filter_upwards [e, b.continuousAt.eventually_ne hg] with x he hx
    unfold p
    rw [he, mul_pow,← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℂ) ≠ 0),
      Complex.exp_log (div_ne_zero hx hg), mul_assoc, div_mul_cancel₀ _ hg]
  rcases c.eventually_constant_or_nhds_le_map_nhds with C|C
  · exact (k ((C.and d).mono (fun x h => by rw [h.2,h.1,pz,zero_pow hn,zero_mul]))).elim
  rw [pz] at C
  have r : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ x ∈ s, p x = w ∧ f x - f z = p x ^ n * g z :=
    C (eventually_map.mpr ((eventually_mem_set.mpr hs |>.and d).mono
      (fun _ h => ⟨_,h.1,rfl,h.2⟩)))
  suffices ∀ u : ℂ, IsPrimitiveRoot u n → False from (this _ (Complex.isPrimitiveRoot_exp n hn)).elim
  intro u hu
  have t : Tendsto (fun w => u * w) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using (show Continuous (fun w => u * w) from continuous_const.mul continuous_id') |>.tendsto (0 : ℂ)
  obtain ⟨w,hw,⟨x,hx,rfl,ex⟩,y,hy,q,ey⟩ := ((show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 from self_mem_nhdsWithin).and
    ((r.and (t.eventually r)).filter_mono nhdsWithin_le_nhds)).exists
  rw [q,mul_pow,hu.pow_eq_one,one_mul,← ex] at ey
  obtain rfl := h hy hx (sub_left_inj.mp ey)
  exact hu.ne_one (by omega) (mul_right_cancel₀ hw (q.symm.trans (one_mul _).symm))

public lemma scene_curve_velocity {X : Type} [TopologicalSpace X] {B : Scene X}
    {f : ℂ → X} {z : ℂ} (a : (Salon ℂ).HolAt B f z)
    (d : B.cdim (f z) = 1) (h : ∃ s ∈ 𝓝 z, Set.InjOn f s) :
    (Room ℂ).D B.toStage f z (1:ℂ) ≠ 0 := by
  obtain ⟨g,g',b,-⟩ := B.exists_chart_of_cdim (f z) (0:ℂ) (by simpa using d)
  have c := a.trans b.hol
  obtain ⟨s,hs,h⟩ := h
  have hi : deriv (fun w => g (f w)) z ≠ 0 :=
    deriv_ne_of_inj (Scene.holAt_salon_iff.mp c)
      ⟨{w | w ∈ s ∧ g' (g (f w)) = f w}, inter_mem hs (a.continuousAt.eventually b.left),
      fun _ x _ y e => h x.1 y.1 (x.2.symm.trans ((congrArg g' e).trans y.2))⟩
  intro e
  refine hi ((LinearMap.congr_fun c.D_salon (1:ℂ)).symm.trans ?_)
  exact (LinearMap.congr_fun (a.smooth.D_trans b.hol.smooth) (1:ℂ)).trans
    ((congrArg (B.D (Room ℂ) g (f z)) e).trans (map_zero _))

private def Still {X : Type} [TopologicalSpace X] (B : Scene X) (f : ℂ → X) :=
  (Salon ℂ).HolAt B f 0 ∧ (Room ℂ).D B.toStage f 0 (1:ℂ) = 0

section
variable {X : Type} [TopologicalSpace X] {B : Scene X}

private lemma Still.trans {Y : Type} [TopologicalSpace Y] {C : Scene Y}
    {f : ℂ → X} (h : Still B f) {g : X → Y} (hg : B.Hol C g) : Still C (fun x => g (f x)) :=
  ⟨h.1.trans (hg _),
    (LinearMap.congr_fun (h.1.smooth.D_trans (hg _).smooth) (1:ℂ)).trans
      ((congrArg (B.D C.toStage g (f 0)) h.2).trans (map_zero _))⟩

private lemma still_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → X} {x v : E} (h : (Salon E).HolAt B f x)
    (hv : (Room E).D B.toStage f x v = 0)
    {p : ℂ → E} (hp : AnalyticAt ℂ p 0) (hx : p 0 = x) (hd : HasDerivAt p v 0) :
    Still B (fun s => f (p s)) := by
  subst x
  have a := Scene.holAt_salon_iff.mpr hp
  have e : (Room ℂ).D (Room E) p 0 (1:ℂ) = v :=
    (LinearMap.congr_fun a.D_salon (1:ℂ)).trans hd.deriv
  exact ⟨a.trans h, (LinearMap.congr_fun (a.smooth.D_trans h.smooth) (1:ℂ)).trans
    ((congrArg ((Room E).D B.toStage f (p 0)) e).trans hv)⟩

end

private lemma still_restrict {k R : Type} [CommRing k] [CommRing R] {X : Sch R}
    (a : k →+* R) {r : k →+* ℂ}
    [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
    [Smooth (X.restrict a).scheme.hom] [IsSeparated (X.restrict a).scheme.hom]
    [QuasiCompact (X.restrict a).scheme.hom]
    (q : (Sch.spec a).pt r) {p : ℂ → X.pt q.val}
    (hp : (Salon ℂ).HolAt (X.scene q.val) p 0)
    (h : Still ((X.restrict a).scene r) (fun s => ⟨q,p s⟩)) :
    Still (X.scene q.val) p := by
  obtain ⟨u,rfl⟩ := q
  let Y := (X.restrict a).bc a
  let i : X ⟶ Y := X.restrictIncl a
  have : Smooth Y.scheme.hom :=
    MorphismProperty.of_isPullback ((X.restrict a).isPullback_bc a) inferInstance
  have : IsSeparated Y.scheme.hom :=
    MorphismProperty.of_isPullback ((X.restrict a).isPullback_bc a) inferInstance
  have : QuasiCompact Y.scheme.hom :=
    MorphismProperty.of_isPullback ((X.restrict a).isPullback_bc a) inferInstance
  have hi : Injective ((X.scene u).D (Y.scene u).toStage (i.app u) (p 0)) := by
    rw [i.D_app]
    intro v w e
    have := (Sigma.mk.inj_iff.mp (congrArg Subtype.val e)).2.eq
    exact Subtype.ext this
  refine ⟨hp,hi (Eq.trans ?_ (map_zero _).symm)⟩
  exact (LinearMap.congr_fun (hp.smooth.D_trans (i.hol_app u _).smooth) (1:ℂ)).symm.trans h.2

private lemma still_curve {X : Type} [TopologicalSpace X] {B : Scene X} {f : ℂ → X}
    {z v : ℂ} (d : ∀ x, B.cdim x = 1) (h : ∃ s ∈ 𝓝 z, Set.InjOn f s)
    (hp : Still B (fun s => f (z + s*v))) : v = 0 := by
  obtain ⟨s,hs,h⟩ := h
  by_contra ne
  refine scene_curve_velocity hp.1 (d _) ⟨{w | z + w*v ∈ s}, ?_,
    fun _ x _ y e => mul_right_cancel₀ ne (add_left_cancel (h x y e))⟩ hp.2
  exact ((show Continuous (fun w => z + w*v) by fun_prop).tendsto 0)
    (show s ∈ 𝓝 (z + 0*v) by simpa)

namespace Leaf

variable {D t : ℕ} [NeZero D] {A : Type} [CommRing A] [Algebra ℚ A]
variable {W : WeierstrassCurve A} [W.IsElliptic] (L : Leaf D W)

private lemma propRestrict {Y : Sch A} (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] (h : P Y.scheme.hom)
    (hb : P (base A).scheme.hom) :
    P (Y.restrict (algebraMap ℚ A)).scheme.hom := by
  rw [← Over.w (Y.projRestrict (algebraMap ℚ A)).scheme]
  exact P.comp_mem _ _ (Sch.prop_projAlong Y P h _) hb

variable [Smooth (X W t).scheme.hom] [IsSeparated (X W t).scheme.hom]
  [QuasiCompact (X W t).scheme.hom]

public lemma hol_ch (M) {q : HolPlane t} (hq : 0 < q.1.im) :
    (Salon (HolPlane t)).HolAt ((X W t).scene (algebraMap ℚ ℂ)) (L.ch M ∘ ofHol) q :=
  ((X W t).holAt_iff_analytic).mpr (L.analyticPt_ch M hq)

private lemma inj_ch (M) {q : HolPlane t} (hq : 0 < q.1.im) :
    Injective ((Room (HolPlane t)).D ((X W t).scene (algebraMap ℚ ℂ)).toStage
      (L.ch M ∘ ofHol) q) := by
  let B := (X W t).scene (algebraMap ℚ ℂ)
  have := L.base_dim
  have := SmoothOfRelativeDimension.smooth 1 (base A).scheme.hom
  have : IsAffineHom (base A).scheme.hom :=
    (Sch.prop_model_iff (@IsAffineHom) (Sch.specModel _) _).mp
      (inferInstanceAs (IsAffineHom (spMap (algebraMap ℚ A))))
  have := (space_good W).1
  have := SmoothOfRelativeDimension.smooth 1 (space W).scheme.hom
  have : Smooth (C W).scheme.hom := propRestrict _ inferInstance inferInstance
  have : IsSeparated (C W).scheme.hom := propRestrict _ inferInstance inferInstance
  have : QuasiCompact (C W).scheme.hom := propRestrict _ inferInstance inferInstance
  refine (injective_iff_map_eq_zero _).mpr fun (v : HolPlane t) hv => ?_
  have h : Still B (fun s => L.ch M (ofHol (q + s • v))) :=
    still_dir (L.hol_ch M hq) hv (by fun_prop) (by simp)
      (by simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add q)
  have hx : v.1 = 0 :=
    still_curve (fun x => (Sch.scene_cdim ..).trans (Sch.finrank_tangent _ 1 x))
      (L.pt_inj M hq) (h.trans ((π W t).hol_app _))
  have e (s : ℂ) : q + s • v = (q.1,q.2 + s • v.2) :=
    Prod.ext (by simp [hx]) rfl
  simp_rw [e] at h
  refine Prod.ext hx (funext fun i => ?_)
  let b := L.pt M q.1
  let B' := (space W).scene b.val
  let f (z : ℂ) := L.fib M q.1 (per q.1 z)
  have hf (z) : (Salon ℂ).HolAt B' f z :=
    ((space W).holAt_iff_analytic).mpr (L.analyticPt_fib M hq z)
  have hi : ∃ s ∈ 𝓝 (q.2 i), Set.InjOn f s := by
    obtain ⟨s,hs,h⟩ := per_inj hq (q.2 i)
    exact ⟨s,hs,fun _ x _ y e => h x y ((L.fib_bij M hq).1 e)⟩
  let c : X W t ⟶ C W := (Sch.piπ _ i).restrict _
  have hl : (Salon ℂ).HolAt (Salon ℂ) (fun s => q.2 i + s * v.2 i) 0 :=
    Scene.holAt_salon_iff.mpr (by fun_prop)
  exact still_curve (B := B')
    (fun x => (Sch.scene_cdim ..).trans (Sch.finrank_tangent _ 1 x)) hi
    (still_restrict _ b (hl.trans (hf _)) (h.trans (c.hol_app _)))

public lemma iso_ch (d : SmoothOfRelativeDimension (t+1) (X W t).scheme.hom)
    (M) {q : HolPlane t} (hq : 0 < q.1.im) :
    ∃ g, (Salon (HolPlane t)).LocalIso ((X W t).scene (algebraMap ℚ ℂ))
      (L.ch M ∘ ofHol) g q := by
  apply (L.hol_ch M hq).localIso
  refine ⟨L.inj_ch M hq,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (L.inj_ch M hq)⟩
  let B := (X W t).scene (algebraMap ℚ ℂ)
  change (Salon (HolPlane t)).dim q = B.dim _
  have hb x : B.cdim x = t + 1 := (Sch.scene_cdim ..).trans (Sch.finrank_tangent _ _ x)
  rw [← Scene.two_cdim,← Scene.two_cdim,hb,Scene.cdim_salon]
  simp [HolPlane, Module.finrank_prod, Nat.add_comm]

end Leaf

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
