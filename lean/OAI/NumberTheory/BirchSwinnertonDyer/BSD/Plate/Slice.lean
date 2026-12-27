module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Accessor

/-!
# Slice calculus and analytic plaques

Interpret the vertical model on analytic fibers. Exhibit plaques as
holomorphic coordinate charts; prove interior density and detection
on punctured germs.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace QP

variable (X)

lemma vertical_eq : X.vertical = Actual.model X :=
  X.vertical_accessor.trans (Actual.packModel_eq X)

variable (r : R →+* ℂ)

lemma slice_d (α : X.Raw) :
    X.slice r (X.d α) = (X.space.scene r).d (X.slice r α) := by
  rw [d, vertical_eq]
  exact Actual.slice_diff X r α

lemma slice_df (f : X.space.All → ℂ) :
    X.slice r (X.df f) = (X.space.scene r).df (fun x => f ⟨r,x⟩) := by
  rw [← d_fn, slice_d, slice_fn, Stage.d_fn]

lemma slice_dLog (f : X.space.All → ℂ) :
    X.slice r (X.dLog f) =
      (fun x => f ⟨r,x⟩)⁻¹ • (X.space.scene r).df (fun x => f ⟨r,x⟩) := by
  rw [← X.slice_df]
  rfl

lemma fresh_iff (α : X.Raw) (x : X.space.pt r) :
    X.Fresh α ⟨r,x⟩ ↔ (X.space.scene r).Good (X.slice r α) x := by rw [Fresh, vertical_eq]; rfl

lemma fiberReg_iff (f : X.space.All → ℂ) (x : X.space.pt r) :
    X.FiberReg f ⟨r,x⟩ ↔ HolAt (X.space.scene r) (Salon ℂ) (fun y => f ⟨r,y⟩) x := by
  rw [FiberReg, vertical_eq]; rfl

lemma reg_hol (f : X.space.All → ℂ) (x : X.space.pt r) :
    (View.hol r).Reg f x ↔ HolAt (X.space.scene r) (Salon ℂ) (fun y => f ⟨r,y⟩) x :=
  X.fiberReg_iff r f x

lemma df_apply (f : X.space.All → ℂ) (x : X.space.pt r) (h : X.FiberReg f ⟨r,x⟩) :
    X.df f ⟨r,x⟩ = Blade.of ((X.space.scene r).dv (fun y => f ⟨r,y⟩) x) := by
  change X.slice r (X.df f) x = _
  rw [slice_df]
  exact ((X.fiberReg_iff r f x).mp h).smooth.df_apply

lemma df_value (c : X.space.AffChart) (a : c.S) {x : X.space.All} (hx : x ∈ c.region) :
    X.df (c.value a) x = Blade.of ((c.dcoord hx a).restrictScalars ℝ) := by
  obtain ⟨r,x⟩ := x
  have h := FiberReg.of_algAt (X := X) (c.algAt hx a)
  rw [df_apply X r _ _ h]
  exact congrArg Blade.of (c.dv_coord hx a)

end QP

namespace Boundary

variable {D : Boundary X}
variable {r : R →+* ℂ} {x : X.space.pt r}

namespace Plaque

variable (p : D.Plaque)

/-- Tuple of coordinates. -/
def vec (x : X.space.pt r) : p.ι → ℂ :=
  fun i => p.coordFn i ⟨r,x⟩

lemma localIso (hx : p.c.contains x) :
    ∃ g, (X.space.scene r).LocalIso (Salon (p.ι → ℂ)) p.vec g x :=
  p.c.localIso_coords hx p.z (p.coord hx)

variable {p}

/-- Centered analytic plaque coordinates; active slots are not shifted. -/
lemma Based.exists_map (h : p.Based ⟨r,x⟩) :
    ∃ e : OpenPartialHomeomorph (X.space.pt r) (p.ι → ℂ),
      (X.space.scene r).Map (Salon (p.ι → ℂ)) e ∧ x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, p.c.contains y) ∧
      ∀ y (i : p.active), e y (p.slot i) = p.eqn i ⟨r,y⟩ := by
  obtain ⟨_,hp⟩ := p.localIso h.mem
  have k := hp.trans (Scene.LocalIso.translate (-p.vec x) _)
  obtain ⟨e,hx,hm,he,-,hs,-⟩ := k.exists_map_sub (p.c.eventually_contains h.mem) univ_mem
  refine ⟨e,hm,hx,?_,fun _ => @hs _, fun y i => ?_⟩
  · rw [← he]; exact add_neg_cancel _
  · rw [← he, p.eqn_slot]
    change p.coordFn _ _ + -p.coordFn (p.slot i) ⟨r,x⟩ = _
    rw [h.coord_zero, neg_zero, add_zero]

end Plaque

variable (D)

/-- Density of the interior, even on analytic fibers. -/
lemma frequently_inner (x : X.space.All) : ∃ᶠ y in X.thread x, y ∈ D.Inner := by
  obtain ⟨r,x⟩ := x
  obtain ⟨p,h⟩ := D.exists_plaque ⟨r,x⟩
  obtain ⟨_,hp⟩ := p.localIso h.mem
  have hd : Dense (Set.univ.pi (fun _ : p.ι => ({0}ᶜ : Set ℂ))) :=
    dense_pi _ (fun _ _ => dense_compl_singleton 0)
  have k := mem_closure_iff_frequently.mp (hd (p.vec x))
  rw [← hp.homeo.map_nhds_eq, frequently_map] at k
  exact (k.and_eventually (p.c.eventually_contains h.mem)).mono fun y hy =>
    (p.mem_inner_iff (x := ⟨r,y⟩) hy.2).mpr (fun i => hy.1 _ (Set.mem_univ (p.slot i)))

end Boundary

private lemma stage_ne {W : Type} [TopologicalSpace W] {M : Stage W} {x : W} {a b : M.Form}
    (ha : M.Good a x) (hb : M.Good b x) (hne : a x ≠ b x) :
    ∀ᶠ y in 𝓝 x, a y ≠ b y := by
  obtain ⟨f,g,h,-⟩ := M.exists_chart x
  have hs := h.symm
  rw [← h.eq] at ha hb hne ⊢
  have c := (ha.pull hs.smooth).smooth.continuousAt
  have d := (hb.pull hs.smooth).smooth.continuousAt
  have k := (c.prodMk_nhds d).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (hs.pull_eq_iff.not.mpr hne))
  rw [← hs.homeo.map_nhds_eq]
  exact (k.and hs.eventually).mono fun y hy => hy.2.pull_eq_iff.not.mp hy.1

lemma QP.Fresh.eventually_ne {α β : X.Raw} {x : X.space.All}
    (ha : X.Fresh α x) (hb : X.Fresh β x) (hne : α x ≠ β x) :
    ∀ᶠ y in X.thread x, α y ≠ β y := by
  obtain ⟨r,x⟩ := x
  rw [QP.fresh_iff] at ha hb
  exact stage_ne ha hb hne

namespace Boundary

variable {D B : Boundary X} {v : View R} {x : v.site X}

lemma frequently_punct (D : Boundary X) (v : View R) {x : v.site X}
    {P : X.space.All → Prop} (h : ∀ᶠ z in D.punct v x, P z) :
    ∃ᶠ z in X.thread (v.atPt x), P z := by
  rw [punct, eventually_inf_principal] at h
  exact ((D.frequently_inner _).and_eventually (h.filter_mono (X.thread_le v x))).mono
    fun _ a => a.2 a.1

lemma punct_neBot (D : Boundary X) (v : View R) (x : v.site X) :
    (D.punct v x).NeBot :=
  ⟨fun e =>
    let ⟨_,h⟩ := (D.frequently_punct v (x := x) (P := fun _ => False) (by simp [e])).exists
    h⟩

variable {α β : X.Raw}

lemma punct_eq_of_fresh (he : X.Match (D.punct v x) α β)
    (ha : X.Fresh α (v.atPt x)) (hb : X.Fresh β (v.atPt x)) :
    α (v.atPt x) = β (v.atPt x) :=
  Classical.byContradiction fun ne => D.frequently_punct v he.eventual (ha.eventually_ne hb ne)

/-- Equality detected on a further-punctured germ
(or any other SNC puncture). -/
lemma Valid.match_of_match (ha : B.Valid v α x) (hb : B.Valid v β x)
    (he : X.Match (D.punct v x) α β) :
    X.Match (B.punct v x) α β := by
  refine (B.eventually_punct _).mpr ?_
  filter_upwards [ha.eventually, hb.eventually, D.punct_persistent v he.eventual]
    with y a b e hy
  exact punct_eq_of_fresh e (a.fresh hy) (b.fresh hy)

lemma match_none (ha : (none X).Valid v α x) (hb : (none X).Valid v β x)
    (he : X.Match (D.punct v x) α β) :
    X.Match (v.nh x) α β := by
  rw [← punct_none]
  exact ha.match_of_match hb he

lemma reg_eq_of_punct {f g : X.space.All → ℂ}
    (hf : v.Reg f x) (hg : v.Reg g x) (he : f =ᶠ[D.punct v x] g) :
    f =ᶠ[v.nh x] g := by
  have h := (match_none (.fn hf) (.fn hg) (.fn he)).eventual
  filter_upwards [h] with z hz
  simpa only [QP.fn_apply, smul_left_inj (one_ne_zero)] using hz

end Boundary

/-! ## Open immersions -/

lemma pull_bijective {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F]
    (u : E →ₗ[ℝ] F) (hu : Function.Bijective u) :
    Function.Bijective (Blade.pull u) := by
  let e := LinearEquiv.ofBijective u hu
  have left (α : Blade F) : Blade.pull e.symm.toLinearMap (Blade.pull u α) = α := by
    rw [Blade.pull_pull,
      show u.comp e.symm.toLinearMap = LinearMap.id from LinearMap.ext (e.apply_symm_apply ·),
      Blade.pull_id]
  refine ⟨Function.LeftInverse.injective left, fun β => ⟨Blade.pull e.symm.toLinearMap β, ?_⟩⟩
  rw [Blade.pull_pull,
    show e.symm.toLinearMap.comp u = LinearMap.id from LinearMap.ext (e.symm_apply_apply ·),
    Blade.pull_id]

private lemma dep_extend {A B : Type} {f : A → B} (hf : Function.Injective f)
    {C : B → Type} (c : ∀ b, C b) (g : ∀ a, C (f a)) :
    ∃ h : ∀ b, C b, ∀ a, h (f a) = g a := by
  have H (b : B) : ∃ d : C b, ∀ a, f a = b → d ≍ g a := by
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hb
      exact ⟨g a, fun i hi => by rw [hf hi]⟩
    · exact ⟨c b, fun a ha => (hb ⟨a,ha⟩).elim⟩
  choose h hh using H
  exact ⟨h, fun a => eq_of_heq (hh _ a rfl)⟩

namespace QP.Hom

variable (u : X ⟶ Y)

lemma bijective_blade_pull [Etale u.hom.scheme.left] (x : X.space.All) :
    Function.Bijective (Blade.pull ((u.hom.tangent x.pt).restrictScalars ℝ)) :=
  pull_bijective _ (u.hom.bijective_tangent x.pt)

lemma raw_eq_iff [Etale u.hom.scheme.left] (x : X.space.All) (α β : Y.Raw) :
    u.raw α x = u.raw β x ↔ α (u.hom.allApp x) = β (u.hom.allApp x) :=
  (u.bijective_blade_pull x).injective.eq_iff

lemma raw_surjective [IsOpenImmersion u.hom.scheme.left] : Function.Surjective u.raw := by
  intro α
  choose b hb using fun x => (u.bijective_blade_pull x).surjective (α x)
  obtain ⟨β,hβ⟩ := dep_extend u.hom.injective_allApp (0 : Y.Raw) b
  exact ⟨β, funext fun x => by rw [raw_apply, hβ, hb]⟩

end QP.Hom

variable {v : View R} {x : v.site X}

lemma View.reg_comp_open (u : X ⟶ Y) [IsOpenImmersion u.hom.scheme.left] (g : Y.space.All → ℂ) :
    v.Reg (g ∘ u.hom.allApp) x ↔ v.Reg g (v.map u x) := by
  cases v with
  | alg => exact Sch.AlgAt.comp_open_iff _
  | hol r =>
    rw [X.reg_hol, Y.reg_hol]
    obtain ⟨_,h⟩ := u.hom.localIso_app (x : X.space.pt r)
    exact (h.holAt_iff (P := Salon ℂ) (p := fun y => g ⟨_,y⟩)).symm

namespace Boundary.Mirrors

variable {u : X ⟶ Y} [IsOpenImmersion u.hom.scheme.left]
    {D : Boundary X} {E : Boundary Y} (h : D.Mirrors E u (v.atPt x))

include h

lemma raw_match (α β : Y.Raw) :
    X.Match (D.punct v x) (u.raw α) (u.raw β) ↔
      Y.Match (E.punct v (v.map u x)) α β := by
  simp only [QP.Match, ← h.punct, eventually_map, u.raw_eq_iff]

lemma extend {m : ℤ} {α : X.Raw} (ha : D.Weighs v x m α) :
    ∃ β, E.Weighs v (v.map u x) m β ∧ X.Match (D.punct v x) α (u.raw β) := by
  induction ha with
  | zero => exact ⟨0,.zero,.of_eq (map_zero _).symm⟩
  | @fn m f hf hm =>
    obtain ⟨g,rfl⟩ := u.hom.injective_allApp.surjective_comp_right f
    exact ⟨_, .fn ((v.reg_comp_open u g).mp hf) hm, .of_eq (u.raw_fn g).symm⟩
  | add _ _ ih ik =>
    obtain ⟨_,p,a⟩ := ih
    obtain ⟨_,q,b⟩ := ik
    exact ⟨_, p.add q, by rw [map_add]; exact a.add b⟩
  | @left_df m f α hf _ ih =>
    obtain ⟨g,rfl⟩ := u.hom.injective_allApp.surjective_comp_right f
    have hg := (v.reg_comp_open u g).mp hf
    obtain ⟨_,p,a⟩ := ih
    refine ⟨_, .left_df hg p, ?_⟩
    rw [map_mul]
    exact ((raw_df u hg).symm.filter_mono (D.punct_le_nh v x)).mul a
  | @left_dLog m f α hf _ ih =>
    obtain ⟨g,rfl⟩ := u.hom.injective_allApp.surjective_comp_right f
    have hg := (h.clears g).mp hf
    rw [← v.atPt_map] at hg
    obtain ⟨_,p,a⟩ := ih
    refine ⟨_, .left_dLog hg p, ?_⟩
    rw [map_mul]
    exact ((raw_dLog u hg.reg).symm.filter_mono (D.punct_le_nh v x)).mul a
  | congr _ e ih =>
    obtain ⟨_,p,a⟩ := ih
    exact ⟨_,p,e.trans a⟩

lemma weighs (m : ℤ) (β : Y.Raw) :
    D.Weighs v x m (u.raw β) ↔ E.Weighs v (v.map u x) m β := by
  refine ⟨fun k => ?_, fun k => k.pull u h.reaches⟩
  obtain ⟨_,p,a⟩ := h.extend k
  exact p.congr ((h.raw_match _ _).mp a)

lemma valid (β : Y.Raw) :
    D.Valid v (u.raw β) x ↔ E.Valid v β (v.map u x) :=
  exists_congr fun m => h.weighs m β

end Boundary.Mirrors
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
