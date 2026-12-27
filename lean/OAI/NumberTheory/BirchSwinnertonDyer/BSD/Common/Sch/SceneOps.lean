module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.FuncDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SceneInverse

/-!
# Operations on scheme analytifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic

open AlgebraicGeometry Filter Topology
set_option autoImplicit false

namespace Common.Sch

variable {R : Type} [CommRing R] {X Y : Sch R}
  [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
  [Smooth Y.scheme.hom] [IsSeparated Y.scheme.hom] [QuasiCompact Y.scheme.hom]
  {r s : R →+* ℂ} {x : X.pt r}
  {Z : Type} [TopologicalSpace Z] {M : Scene Z} {N : Stage Z}
  {f : Z → X.pt r} {z : Z} {ι : Type}

namespace AffChart

variable (c : X.AffChart)

lemma holAt_iff (hx : c.contains (f z)) :
    HolAt M (X.scene r) f z ↔
      (∀ᶠ w in 𝓝 z, c.contains (f w)) ∧
        ∀ s, HolAt M (Salon ℂ) (fun w => c.coord s (f w)) z := by
  refine ⟨fun hf => ⟨hf.continuousAt.eventually (c.eventually_contains hx),
    fun s => hf.trans (c.holAt_coord hx s)⟩, fun ⟨h,h'⟩ => Scene.holAt_iff_plots.mpr ?_⟩
  rintro E _ _ _ p a rfl hp
  exact X.holAt_iff_analytic.mpr
    ((c.analyticPtAt_iff (x := fun z => f (p z)) hx).mpr ⟨hp.continuousAt.eventually h,
      fun s => (hp.trans (h' s)).analyticAt⟩)

variable [Fintype ι]

lemma holAt_coords (hx : c.contains x) (t : ι → c.S) :
    HolAt (X.scene r) (Salon (ι → ℂ)) (c.coords t) x :=
  .pi fun _ => c.holAt_coord hx _


lemma dv_coords (hx : c.contains x) (t : ι → c.S) :
    (X.scene r).dv (c.coords t) x = (c.dcoords hx t).restrictScalars ℝ := by
  have hh : (X.scene r).SmoothAt (Room (ι → ℂ)) (c.coords t) x :=
    (c.holAt_coords hx t).smooth
  ext v i
  exact (hh.dv_apply i v).symm.trans (c.dv_coord_apply hx _ _)

lemma localIso_coords (hx : c.contains x) (t : ι → c.S)
    (ht : Function.Bijective (c.dcoords (M := ℂ) hx t)) :
    ∃ g, (X.scene r).LocalIso (Salon (ι → ℂ)) (c.coords t) g x := by
  refine (c.holAt_coords hx t).localIso ?_
  change Function.Bijective ((X.scene r).dv (c.coords t) x)
  rw [c.dv_coords hx]
  exact ht

lemma smoothAt_iff (hx : c.contains (f z)) :
    N.SmoothAt (X.scene r) f z ↔
      (∀ᶠ w in 𝓝 z, c.contains (f w)) ∧
        ∀ s, N.SmoothAt (Room ℂ) (fun w => c.coord s (f w)) z := by
  refine ⟨fun hf => ⟨hf.continuousAt.eventually (c.eventually_contains hx),
    fun s => hf.trans (c.holAt_coord hx s).smooth⟩, fun ⟨h,h'⟩ => ?_⟩
  have hf := (c.continuousAt_iff hx).mpr ⟨h, fun s => (h' s).continuousAt⟩
  have := X.tangent_finite_local (f z)
  obtain ⟨t,ht⟩ := Stage.finite_detect (c.dcoord hx)
    (fun v hv => c.dsplit_ext hx fun s => (hv s).trans (map_zero _).symm)
  let i := fun j : t => j.val
  have hd : Function.Injective ((X.scene r).dv (c.coords i) (f z)) := by
    rw [c.dv_coords hx]
    exact ht
  obtain ⟨g,hg,hgf⟩ := (c.holAt_coords hx i).exists_leftInverse hd
  have hh : N.SmoothAt (Room (t → ℂ)) (fun w => c.coords i (f w)) z :=
    .pi fun _ => h' _
  exact (hh.trans hg.smooth).congr (hf.eventually hgf)

end AffChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma IsAnalyticChart.sceneMap {e : OpenPartialHomeomorph (X.pt r) E}
    (h : IsAnalyticChart e) : (X.scene r).Map (Salon E) e where
  hol _ hx := Scene.holAt_iff_plots.mpr fun he hp => Scene.holAt_salon_iff.mpr
    (h.analytic (he.symm ▸ hx) (X.holAt_iff_analytic.mp hp))
  hol_inv _ hx := X.holAt_iff_analytic.mpr (h.symm_analyticPtAt hx)

namespace NatHom

variable (u : X ⟶ Y)

lemma localIso_app [Etale u.scheme.left] (x : X.pt r) :
    ∃ g, (X.scene r).LocalIso (Y.scene r) (u.app r) g x := by
  refine ((u.hol_app r) x).localIso ?_
  rw [u.D_app]
  exact u.bijective_tangent x

variable [IsImmersion u.scheme.left]

lemma exists_leftInverse_app (x : X.pt r) :
    ∃ g, HolAt (Y.scene r) (X.scene r) g (u.app r x) ∧
      g ∘ u.app r =ᶠ[𝓝 x] id := by
  refine ((u.hol_app r) x).exists_leftInverse ?_
  rw [u.D_app]
  intro v w h
  change u.tangent x v = u.tangent x w at h
  exact Split.ext (u.app_injective_of_mono _ (congrArg Subtype.val h))

lemma holAt_iff :
    HolAt M (X.scene r) f z ↔ HolAt M (Y.scene r) (fun w => u.app r (f w)) z := by
  refine ⟨fun h => h.trans ((u.hol_app r) _), fun h => ?_⟩
  obtain ⟨g,hg,he⟩ := u.exists_leftInverse_app (f z)
  have hf := (u.isEmbedding_app r).isInducing.continuousAt_iff.mpr h.continuousAt
  exact (h.trans hg).congr (hf.eventually he)

lemma smoothAt_iff :
    N.SmoothAt (X.scene r) f z ↔
      N.SmoothAt (Y.scene r) (fun w => u.app r (f w)) z := by
  refine ⟨fun h => h.trans ((u.hol_app r) _).smooth, fun h => ?_⟩
  obtain ⟨g,hg,he⟩ := u.exists_leftInverse_app (f z)
  have hf := (u.isEmbedding_app r).isInducing.continuousAt_iff.mpr h.continuousAt
  exact (h.trans hg.smooth).congr (hf.eventually he)

end NatHom

variable (X)

lemma hol_map_id (h : r = s) :
    (X.scene r).Hol (X.scene s) (X.map (.id ℂ) h) := by
  subst s
  rw [show X.map (.id ℂ) (g := r) (f := r) rfl = (fun x => x) from funext (X.map_id)]
  exact (X.scene r).hol_id

open scoped ComplexConjugate

lemma hol_map_conj (h : (conj).comp r = s) :
    (X.scene r).opp.Hol (X.scene s) (X.map conj h) := by
  intro x
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  refine (c.holAt_iff (c.contains_map hx conj h)).mpr
    ⟨(c.eventually_contains hx).mono fun _ hy => c.contains_map hy conj h, fun t => ?_⟩
  exact (c.holAt_coord hx t).conj.congr ((c.eventually_contains hx).mono fun _ hy =>
    (c.coord_map hy conj h t).symm)


lemma smooth_map (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    (X.scene r).Smooth (X.scene s) (X.map i h) := by
  intro x
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  refine (c.smoothAt_iff (c.contains_map hx i h)).mpr
    ⟨(c.eventually_contains hx).mono fun _ hy => c.contains_map hy i h, fun t => ?_⟩
  exact ((c.holAt_coord hx t).smooth.clm (i.toAddMonoidHom.toRealLinearMap hi)).congr
    ((c.eventually_contains hx).mono fun _ hy => (c.coord_map hy i h t).symm)

lemma D_map_apply (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i)
    (x : X.pt r) (v : X.Tangent x) :
    (X.scene r).D (X.scene s) (X.map i h) x v = X.tangentMap i h rfl v := by
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  have hy := c.contains_map hx i h
  refine c.dsplit_ext hy fun t => Eq.trans ?_ (c.dcoord_map hx hy t i h rfl v).symm
  let L := (i.toAddMonoidHom.toRealLinearMap hi).toLinearMap
  have k : (fun z => c.coord t (X.map i h z)) =ᶠ[𝓝 x] fun z => L (c.coord t z) :=
    (c.eventually_contains hx).mono fun _ hz => c.coord_map hz i h t
  have hh := (X.scene r).dv_congr k
  rw [(X.smooth_map i h hi x).dv_trans (c.holAt_coord hy t).smooth,
    (c.holAt_coord hx t).smooth.dv_linear, c.dv_coord hx, c.dv_coord hy] at hh
  exact LinearMap.congr_fun hh v

lemma hol_eval (r : R →+* ℂ) (t : X.Func) :
    (X.scene r).Hol (Salon ℂ) (fun x => X.eval x t) := by
  intro x
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  exact (c.holAt_coord hx (X.eval c.pt t)).congr
    ((c.eventually_contains hx).mono fun _ hz => c.coord_eval hz t)

lemma dv_eval (x : X.pt r) (t : X.Func) :
    (X.scene r).dv (fun z => X.eval z t) x = (X.deval x t).restrictScalars ℝ := by
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  rw [← c.dcoord_eval hx, ← c.dv_coord]
  exact (X.scene r).dv_congr ((c.eventually_contains hx).mono fun _ hz =>
    (c.coord_eval hz t).symm)

variable (Y)

section Product
variable [Smooth (X.prod Y).scheme.hom] [IsSeparated (X.prod Y).scheme.hom] [QuasiCompact (X.prod Y).scheme.hom]

lemma hol_prodHomeo (r : R →+* ℂ) :
    ((X.prod Y).scene r).Hol ((X.scene r).prod (Y.scene r)) (X.prodHomeo Y r) :=
  ((prodFst X Y).hol_app r).prodMk ((prodSnd X Y).hol_app r)

lemma hol_prodHomeo_symm (r : R →+* ℂ) :
    ((X.scene r).prod (Y.scene r)).Hol ((X.prod Y).scene r) (X.prodHomeo Y r).symm :=
  fun _ => Scene.holAt_iff_plots.mpr fun _ hp =>
    (X.prod Y).holAt_iff_analytic.mpr (analyticPtAt_prod.mpr
      ⟨X.holAt_iff_analytic.mp hp.fst, Y.holAt_iff_analytic.mp hp.snd⟩)


lemma D_prodHomeo (p : (X.prod Y).pt r) :
    ((X.prod Y).scene r).D ((X.scene r).prod (Y.scene r)) (X.prodHomeo Y r) p =
      (((prodFst X Y).tangent p).prod ((prodSnd X Y).tangent p)).restrictScalars ℝ := by
  refine (((prodFst X Y).hol_app r p).smooth.D_prodMk
    ((prodSnd X Y).hol_app r p).smooth).trans ?_
  rw [(prodFst X Y).D_app, (prodSnd X Y).D_app]
  rfl

end Product

namespace AffineSpace

variable (ι) [Fintype ι]


variable [QuasiCompact (affineSpace R ι).scheme.hom]
  [IsSeparated (affineSpace R ι).scheme.hom]

lemma hol_homeo (r : R →+* ℂ) :
    ((affineSpace R ι).scene r).Hol (Salon (ι → ℂ)) (homeo ι r) :=
  fun _ => Scene.holAt_iff_plots.mpr fun _ hp => Scene.holAt_salon_iff.mpr
    ((analyticPtAt_iff r).mp ((affineSpace R ι).holAt_iff_analytic.mp hp))

lemma hol_homeo_symm (r : R →+* ℂ) :
    (Salon (ι → ℂ)).Hol ((affineSpace R ι).scene r) (homeo ι r).symm :=
  fun _ => (affineSpace R ι).holAt_iff_analytic.mpr ((analyticPtAt_iff r).mpr analyticAt_id)

lemma D_homeo_symm (r : R →+* ℂ) (z : ι → ℂ) :
    (Room (ι → ℂ)).D ((affineSpace R ι).scene r) (homeo ι r).symm z =
      (tangentEquiv ((homeo ι r).symm z)).symm.toLinearMap.restrictScalars ℝ := by
  let p : (affineSpace R ι).pt (analyticBase r z) :=
    fun i => ⟨_, (ContinuousLinearMap.proj i).analyticAt z⟩
  ext v
  refine (D_plot p (f := (homeo ι r).symm) .rfl v).trans (Split.ext (funext fun i =>
    TrivSqZeroExt.ext rfl ?_))
  change fderiv ℂ (ContinuousLinearMap.proj i) z v = v i
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma dv_homeo (r : R →+* ℂ) (x : (affineSpace R ι).pt r) :
    ((affineSpace R ι).scene r).dv (homeo ι r) x =
      (tangentEquiv x).toLinearMap.restrictScalars ℝ := by
  have h := (((hol_homeo ι r x).smooth.D_trans
    (hol_homeo_symm ι r _).smooth).symm.trans (((affineSpace R ι).scene r).D_id x))
  erw [D_homeo_symm] at h
  exact LinearMap.ext fun v => (tangentEquiv x).symm_apply_eq.mp (LinearMap.congr_fun h v)

end AffineSpace
end Common.Sch
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
