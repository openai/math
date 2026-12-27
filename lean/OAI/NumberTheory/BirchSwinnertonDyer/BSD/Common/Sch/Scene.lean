module
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc

/-!
# Scheme analytification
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
  {r : R →+* ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace SceneImpl

structure Choice (x : X.pt r) where
  c : X.AffChart
  n : ℕ
  t : Fin n → c.S
  hx : c.contains x
  et : Etale (c.toAffine t).scheme.left
  e : OpenPartialHomeomorph (X.pt r) (Fin n → ℂ)
  he : x ∈ e.source
  eq : (⇑e) = c.coords t
  analytic : IsAnalyticChart e

lemma Choice.trans {x y z : X.pt r} (c : Choice x) (d : Choice y)
    (hc : z ∈ c.e.source) (hd : z ∈ d.e.source) :
    AnalyticAt ℂ (c.e ∘ d.e.symm) (d.e z) :=
  c.analytic.analytic (by rw [d.e.left_inv hd]; exact hc)
    (d.analytic.symm_analyticPtAt (d.e.map_source hd))

variable [Smooth X.scheme.hom]

def choose (x : X.pt r) : Choice x :=
  Classical.choice (by
    obtain ⟨c,n,t,hx,et⟩ := X.exists_etale_chart x
    obtain ⟨_,h,eq,-,he⟩ := c.exists_chart t hx
    exact ⟨⟨_,_,_,hx,et,_,h,eq,he⟩⟩)

def via (x : X.pt r) : Choice (show (X.bc r).pt (.id ℂ) from x) :=
  have : Smooth (X.bc r).scheme.hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (X.isPullback_bc r) inferInstance
  choose _

def tan (x : X.pt r) : X.Tangent x ≃ₗ[ℂ] (Fin (via x).n → ℂ) :=
  (via x).c.etaleEquiv (via x).hx _ (via x).et _

variable (X r) [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]

@[instance_reducible]
def builder : Scene.Builder (X.pt r) where
  t2 := X.t2Space_pt r
  secondCountable := X.secondCountable_pt r
  Tx := X.Tangent
  Model x := Fin (via x).n → ℂ
  finrank_bound := by
    obtain ⟨n,hn⟩ := X.exists_bound_tangent
    refine ⟨Module.finrank ℝ ℂ * n, fun x => ?_⟩
    rw [← Module.finrank_mul_finrank ℝ ℂ]
    exact Nat.mul_le_mul_left _ (hn x)
  coord x := (via x).e
  param x := (via x).e.symm
  dcoord x := (tan x).restrictScalars ℝ
  J _ := Turn.std _
  respects x := Turn.respects_std (tan x).toLinearMap
  homeo x := .of_openPartialHomeomorph _ (via x).he
  transition x := by
    have h : ∀ᶠ y in 𝓝 x, y ∈ (via x).e.source :=
      (via x).e.open_source.mem_nhds (via x).he
    exact h.mono fun (y : X.pt r) hy => ⟨(via x).trans _ hy (via y).he, (via y).trans _ (via y).he hy⟩


end SceneImpl

open SceneImpl

section Scene

variable (X r) [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]

/-- Analytification of a smooth finite-type separated scheme.
Tangent is definitionally the algebraic tangent; J standard.
Strict through base change. -/
@[instance_reducible]
def scene : Scene (X.pt r) := (builder X r).scene

lemma scene_Tx (x : X.pt r) : (X.scene r).Tx x = X.Tangent x := rfl

lemma scene_J (x : X.pt r) : (X.scene r).J x = Turn.std (X.Tangent x) := rfl

lemma scene_cdim (x : X.pt r) : (X.scene r).cdim x = Module.finrank ℂ (X.Tangent x) := by
  change Module.finrank ℝ (X.Tangent x) / 2 = _
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  omega

lemma scene_bc {S : Type} [CommRing S] (a : R →+* S) (s : S →+* ℂ)
    [Smooth (X.bc a).scheme.hom] [IsSeparated (X.bc a).scheme.hom]
    [QuasiCompact (X.bc a).scheme.hom] :
    (X.bc a).scene s = X.scene (s.comp a) := rfl

variable {r}

lemma holAt_iff_analytic [FiniteDimensional ℂ E] {f : E → X.pt r} {a : E} :
    HolAt (Salon E) (X.scene r) f a ↔ X.AnalyticPtAt f a := by
  refine (builder X r).holAt_fromSalon.trans ?_
  let d := via (f a)
  exact ⟨fun ⟨hc,h⟩ => (d.analytic d.he hc).mpr h,
    fun h => ⟨h.continuousAt, d.analytic.analytic d.he h⟩⟩

lemma AffChart.holAt_coord {X : Sch R} [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
    (c : X.AffChart) {x : X.pt r} (hx : c.contains x) (s : c.S) :
    HolAt (X.scene r) (Salon ℂ) (c.coord s) x := by
  apply Scene.holAt_iff_plots.mpr
  rintro E _ _ _ p a rfl hp
  exact Scene.holAt_salon_iff.mpr (((X.holAt_iff_analytic).mp hp).coord c hx s)

end Scene


/-! ## Jets of analytic plots -/

variable {a : E}

def analyticJet (a v : E) : analyticRing ℂ a →+* TrivSqZeroExt ℂ ℂ where
  toFun g := ⟨g.val a, fderiv ℂ g.val a v⟩
  map_zero' := by simp; rfl
  map_one' := by simp; rfl
  map_add' g h := by simp [fderiv_add (AnalyticAt.differentiableAt g.property)
    (AnalyticAt.differentiableAt h.property)]; rfl
  map_mul' g h := by
    apply TrivSqZeroExt.ext
    · rfl
    · simp [fderiv_mul (AnalyticAt.differentiableAt g.property)
        (AnalyticAt.differentiableAt h.property)]
      exact mul_comm _ _


lemma analyticJet_comp (r : R →+* ℂ) (a v : E) :
    (analyticJet a v).comp (analyticBase r a) = (SplitSq.incl ℂ ℂ).comp r := by
  refine RingHom.ext fun s => TrivSqZeroExt.ext rfl ?_
  change fderiv ℂ (fun _ => r s) a v = 0
  simp

lemma analyticJet_modify (v : E) {m : E → E} (h : m =ᶠ[𝓝 a] id) :
    (analyticJet a v).comp (analyticModify h) = analyticJet a v := by
  refine RingHom.ext fun g => TrivSqZeroExt.ext (analyticModify_eq h g).self_of_nhds ?_
  exact congrArg (fun d : E →L[ℂ] ℂ => d v) (analyticModify_eq h g).fderiv_eq

variable {x : X.pt r} (p : X.pt (analyticBase r a))

def tangentJet (he : X.analyticFamily r a p a = x) (v : E) : X.Tangent x :=
  ⟨X.map _ (analyticJet_comp r a v) p, by rw [map_map]; exact he⟩


lemma AffChart.dcoord_tangentJet (c : X.AffChart)
    {f : E → X.pt r} (hp : X.analyticFamily r a p =ᶠ[𝓝 a] f) (hx : c.contains (f a))
    (s : c.S) (v : E) :
    c.dcoord hx s (tangentJet p hp.self_of_nhds v) =
      fderiv ℂ (fun z => c.coord s (f z)) a v := by
  obtain ⟨m,hm,hq⟩ := c.hom.analyticLift_open p
    (hp.self_of_nhds.symm ▸ (c.contains_iff_range _).mp hx)
  let q : X.pt (analyticBase r a) := X.map (analyticModify hm) rfl p
  have hq' : c.contains q := (c.contains_iff_range _).mpr hq
  have he : (c.coord s q).val =ᶠ[𝓝 a] fun z => c.coord s (f z) := by
    filter_upwards [hm,hp] with z hz hf
    rw [← hf]
    have e : X.analyticFamily r a q z = X.analyticFamily r a p z :=
      (analyticFamily_modify hm p z).trans (congrArg _ hz)
    rw [← e]
    exact (c.coord_map hq' (analyticEval a z) rfl s).symm
  rw [← he.fderiv_eq, dcoord_apply]
  have e : X.map _ (analyticJet_comp r a v) q =
      (tangentJet p hp.self_of_nhds v).val := X.map_map_eq (analyticJet_modify v hm) p
  rw [← e, c.coord_map hq']
  rfl

lemma Choice.tangentJet (d : Choice x) {f : E → X.pt r} (hf : f a = x)
    (hp : X.analyticFamily r a p =ᶠ[𝓝 a] f) (v : E) :
    d.c.etaleEquiv d.hx d.t d.et ℂ (tangentJet p (hp.self_of_nhds.trans hf) v)
      = fderiv ℂ (fun z => d.e (f z)) a v := by
  subst x
  ext i
  have ha := d.analytic.analytic d.he (show X.AnalyticPtAt f a from ⟨p,hp⟩)
  have h : fderiv ℂ (fun z => d.e (f z) i) a v = _ :=
    congrArg (fun u => u v) (fderiv_apply ha.differentiableAt i)
  refine Eq.trans ?_ h
  rw [d.eq]
  exact d.c.dcoord_tangentJet p hp d.hx _ _

variable [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
  [FiniteDimensional ℂ E] {f : E → X.pt r}

theorem D_plot (hp : X.analyticFamily r a p =ᶠ[𝓝 a] f) (v : E) :
    (Room E).D (X.scene r) f a v = tangentJet p hp.self_of_nhds v := by
  have h := LinearMap.congr_fun
    ((builder X r).D_plot (X.holAt_iff_analytic.mpr ⟨p,hp⟩)) v
  refine h.trans ((tan (f a)).symm_apply_eq.mpr ?_)
  exact (Choice.tangentJet (X := X.bc r) (r := .id ℂ) p (via (X := X) (f a)) (f := f) rfl hp v).symm

@[elab_as_elim]
lemma plot_induction
    {motive : ∀ x : X.pt r, X.Tangent x → Prop}
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {f : E → X.pt r} {a : E}, HolAt (Salon E) (X.scene r) f a → ∀ v : E,
        motive (f a) ((Room E).D (X.scene r) f a v))
    (x : X.pt r) (v : X.Tangent x) : motive x v := by
  obtain ⟨s,p,hp,-⟩ := (X.scene r).exists_chart x
  revert v
  rw [← hp.eq]
  exact fun v => (hp.symm.bijective.2 v).elim fun w hw => hw ▸ h hp.hol_inv w

theorem AffChart.dv_coord_apply (c : X.AffChart) (hx : c.contains x)
    (s : c.S) (v : X.Tangent x) :
    (X.scene r).dv (c.coord s) x v = c.dcoord hx s v := by
  revert hx
  refine plot_induction (X := X) ?_ x v
  intro E _ _ _ f a hf w hx
  have hs := c.holAt_coord hx s
  refine (LinearMap.congr_fun (hf.smooth.D_trans hs.smooth) w).symm.trans
    ((LinearMap.congr_fun (hf.trans hs).D_salon w).trans ?_)
  obtain ⟨p,hp⟩ := X.holAt_iff_analytic.mp hf
  rw [D_plot p hp]
  exact (c.dcoord_tangentJet p hp hx s w).symm

theorem AffChart.dv_coord (c : X.AffChart) (hx : c.contains x) (s : c.S) :
    (X.scene r).dv (c.coord s) x = (c.dcoord hx s).restrictScalars ℝ :=
  LinearMap.ext (c.dv_coord_apply hx s)

namespace NatHom

variable (u : X ⟶ Y) [Smooth Y.scheme.hom] [IsSeparated Y.scheme.hom] [QuasiCompact Y.scheme.hom]

theorem hol_app (r : R →+* ℂ) : (X.scene r).Hol (Y.scene r) (u.app r) :=
  fun _ => Scene.holAt_iff_plots.mpr fun _ hf =>
    Y.holAt_iff_analytic.mpr ((X.holAt_iff_analytic.mp hf).app u)

theorem D_app_apply (x : X.pt r) (v : X.Tangent x) :
    (X.scene r).D (Y.scene r) (u.app r) x v = u.tangent x v := by
  refine plot_induction ?_ x v
  intro E _ _ _ f a hf w
  refine (LinearMap.congr_fun (hf.smooth.D_trans ((u.hol_app r) _).smooth) w).symm.trans ?_
  obtain ⟨p,hp⟩ := X.holAt_iff_analytic.mp hf
  have h : Y.analyticFamily r a (u.app _ p) =ᶠ[𝓝 a] fun z => u.app r (f z) :=
    hp.mono fun z hz => (analyticFamily_app u p z).trans (congrArg _ hz)
  refine (D_plot _ h w).trans ?_
  rw [D_plot p hp]
  exact Split.ext (u.naturality ..).symm

theorem D_app (x : X.pt r) :
    (X.scene r).D (Y.scene r) (u.app r) x = (u.tangent x).restrictScalars ℝ :=
  LinearMap.ext (u.D_app_apply x)


theorem DTo_app {y : Y.pt r} (he : u.app r x = y) :
    (X.scene r).DTo (Y.scene r) (u.app r) x y = (u.tangentTo he).restrictScalars ℝ := by
  subst y
  exact u.D_app x

end NatHom
end Common.Sch
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
