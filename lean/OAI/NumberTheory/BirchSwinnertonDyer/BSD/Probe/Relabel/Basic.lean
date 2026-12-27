module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RelabelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transport along relabelings

A relabeling `σ` induces the autoequivalence `σ.pull` on `RAb` by
precomposition. Write `e : σ.Iso X Y` if Y is X relabeled by `σ`.
That is, X is the pullback of Y up to specified iso.
Conjugation then transports morphisms (Parts etc. in subsequent files).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped NNReal ENNReal

namespace BSD.Probe.Relabel
universe u v

variable {P : Probe.{u}} (σ τ : P.Relabel) {U V : P.C}

theorem scale_ne_zero : (σ.scale : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr σ.scale_pos.ne'

theorem cost_eq (p : ∀ {V}, (V ⟶ σ.obj U) → Prop) :
    cost p = σ.scale * cost (fun f => p (σ.map f)) := by
  unfold cost
  simp only [ENNReal.mul_iInf_of_ne σ.scale_ne_zero ENNReal.coe_ne_top]
  rw [← σ.obj.iInf_comp]
  refine iInf_congr fun V => ?_
  rw [← σ.map.iInf_comp]
  simp only [loss]

theorem persistent_iff (p : ∀ {V}, (V ⟶ σ.obj U) → Prop) (f : V ⟶ U) :
    Persistent p (σ.map f) ↔ Persistent (fun g => p (σ.map g)) f := by
  constructor
  · intro h W g
    rw [σ.map_comp]
    apply h
  · intro h W g
    obtain ⟨W,rfl⟩ := σ.obj.surjective W
    obtain ⟨g,rfl⟩ := σ.map.surjective g
    simpa using h g

theorem loc_iff (p : ∀ {V}, (V ⟶ σ.obj U) → Prop) :
    Loc p ↔ Loc (fun f => p (σ.map f)) := by
  have step {V} (f : V ⟶ U) :
      cost (fun g => Persistent p (g ≫ σ.map f)) = 0 ↔
      cost (fun g => Persistent (fun a => p (σ.map a)) (g ≫ f)) = 0 := by
    rw [σ.cost_eq, mul_eq_zero, or_iff_right σ.scale_ne_zero]
    simp only [← σ.map_comp, persistent_iff]
  constructor
  · intro h
    exact ⟨fun f hf => h.silent _ ((σ.silent _).mpr hf), fun f => (step f).mp (h.zero _)⟩
  · intro h
    constructor
    · intro V f hf
      obtain ⟨V,rfl⟩ := σ.obj.surjective V
      obtain ⟨f,rfl⟩ := σ.map.surjective f
      exact h.silent f ((σ.silent _).mp hf)
    · intro V f
      obtain ⟨V,rfl⟩ := σ.obj.surjective V
      obtain ⟨f,rfl⟩ := σ.map.surjective f
      exact (step f).mpr (h.zero _)

@[instance_reducible] def pullPre (X : P.Pre) : P.Pre where
  val U := X (σ.obj U)
  res f := X.res (σ.map f)
  res_id := by intros; simp
  res_comp := by intros; simp

theorem pullPre_isSheaf {X : P.Pre} (h : X.IsSheaf) :
    (σ.pullPre X).IsSheaf where
  sep hx := h.sep ((σ.loc_iff _).mpr hx)
  glue {U} p hs hu hl := by
    let q := Equiv.piCongrLeft (fun V => (V ⟶ σ.obj U) → X V → Prop)
      σ.obj (fun _ f x => p (σ.map.symm f) x)
    have he {V} (f : V ⟶ U) (x) : q _ (σ.map f) x ↔ p f x := by simp [q]
    obtain ⟨x,hx⟩ := h.glue (fun {V} => q V) (by
      intro V f x hx W g
      obtain ⟨V,rfl⟩ := σ.obj.surjective V
      obtain ⟨f,rfl⟩ := σ.map.surjective f
      obtain ⟨W,rfl⟩ := σ.obj.surjective W
      obtain ⟨g,rfl⟩ := σ.map.surjective g
      rw [← σ.map_comp, he]
      exact hs _ _ ((he ..).mp hx) g) (by
      intro V f x y hx hy
      obtain ⟨V,rfl⟩ := σ.obj.surjective V
      obtain ⟨f,rfl⟩ := σ.map.surjective f
      exact hu f x y ((he ..).mp hx) ((he ..).mp hy)) (by
      rw [σ.loc_iff]
      simp only [he]
      exact hl)
    exact ⟨x, fun f y hy => hx _ y ((he ..).mpr hy)⟩

@[instance_reducible] def pull : P.RAb ⥤ P.RAb where
  obj X := {
    toPre := σ.pullPre X.toPre
    addGroup := fun _ => X.addGroup _
    res_add := fun _ => X.res_add _
    sheaf := σ.pullPre_isSheaf X.sheaf
    reduced := fun h => X.reduced ((σ.quiet _).mpr h) }
  map a := ⟨fun x => a x, fun _ => a.natural _, a.app_add⟩

instance : σ.pull.Additive where map_add := by intros; rfl

theorem pull_one : (1 : P.Relabel).pull = 𝟭 _ := rfl

theorem pull_mul : (σ * τ).pull = σ.pull ⋙ τ.pull := rfl

instance : σ.pull.IsEquivalence :=
  (CategoryTheory.Equivalence.mk σ.pull (σ⁻¹).pull
    (eqToIso (by rw [← pull_mul, mul_inv_cancel, pull_one]))
    (eqToIso (by rw [← pull_mul, inv_mul_cancel, pull_one]))).isEquivalence_functor

theorem pull_res (X : P.RAb) (f : V ⟶ U) (x : σ.pull.obj X U) :
    (σ.pull.obj X).res f x = X.res (σ.map f) x := rfl

theorem pull_map_apply {X Y : P.RAb} (a : X ⟶ Y) (x : σ.pull.obj X U) :
    (σ.pull.map a) x = a x := rfl

/-- `σ` relabels `X` to `Y`. -/
structure Iso (σ : P.Relabel) (X Y : P.RAb) where
  iso : X ≅ σ.pull.obj Y

namespace Iso

variable {σ τ} {X Y Z X' Y' Z' X'' Y'' : P.RAb}

def app (e : σ.Iso X Y) : X U ≃+ Y (σ.obj U) where
  toFun := fun x => e.iso.hom x
  invFun := fun x => e.iso.inv x
  left_inv := RAb.congr_apply e.iso.hom_inv_id
  right_inv := RAb.congr_apply e.iso.inv_hom_id
  map_add' := e.iso.hom.app_add

theorem hom_apply (e : σ.Iso X Y) (x : X U) :
    e.iso.hom x = e.app x := rfl

theorem inv_apply (e : σ.Iso X Y) (y : Y (σ.obj U)) :
    e.iso.inv y = e.app.symm y := rfl

@[ext] theorem ext {e d : σ.Iso X Y} (h : ∀ {U} (x : X U), e.app x = d.app x) : e = d := by
  have : e.iso = d.iso := CategoryTheory.Iso.ext (RAb.hom_ext _ _ h)
  cases e; cases d; cases this; rfl

@[simp] theorem natural (e : σ.Iso X Y) (f : V ⟶ U) (x : X U) :
    Y.res (σ.map f) (e.app x) = e.app (X.res f x) := e.iso.hom.natural _ _

@[simp] theorem natural' (e : σ.Iso X Y) (f : V ⟶ U) (y : Y (σ.obj U)) :
    X.res f (e.app.symm y) = e.app.symm (Y.res (σ.map f) y) :=
  e.iso.inv.natural _ _

def ofApp (f : ∀ {U}, X U ≃+ Y (σ.obj U))
    (hn : ∀ {U V} (g : V ⟶ U) x, Y.res (σ.map g) (f x) = f (X.res g x)) :
    σ.Iso X Y where
  iso := {
    hom := ⟨fun x => f x, hn, fun x y => map_add f x y⟩
    inv := ⟨fun y => f.symm y, by
      intro U V g y
      apply f.injective
      rw [← hn]; simp [pull_res], fun x y => map_add _ _ _⟩
    hom_inv_id := RAb.hom_ext _ _ (fun x => f.symm_apply_apply x)
    inv_hom_id := RAb.hom_ext _ _ (fun y => f.apply_symm_apply y) }

@[simp] theorem ofApp_app (f : ∀ {U}, X U ≃+ Y (σ.obj U)) (hn) :
    (ofApp f hn).app (U := U) = f := rfl

@[instance_reducible] def refl (X : P.RAb) : Iso 1 X X := ⟨CategoryTheory.Iso.refl _⟩

def trans (e : σ.Iso X Y) (d : τ.Iso Y Z) : (τ * σ).Iso X Z :=
  ⟨e.iso ≪≫ σ.pull.mapIso d.iso⟩

@[simp] theorem refl_app (x : X U) : (refl X).app x = x := rfl

theorem trans_app (e : σ.Iso X Y) (d : τ.Iso Y Z) (x : X U) :
    (e.trans d).app x = d.app (e.app x) := rfl

def cast (e : σ.Iso X Y) (h : σ = τ) : τ.Iso X Y := h ▸ e

@[simp] theorem cast_rfl (e : σ.Iso X Y) : e.cast rfl = e := rfl

@[simp] theorem cast_cast {υ : P.Relabel} (e : σ.Iso X Y) (h : σ = τ) (k : τ = υ) :
    (e.cast h).cast k = e.cast (h.trans k) := by subst_vars; rfl

theorem cast_app (e : σ.Iso X Y) (h : σ = τ) (x : X U) :
    (e.cast h).app x = Y.res (eqToHom (by rw [h])) (e.app x) := by subst h; simp

theorem cast_iso (e : σ.Iso X Y) (h : σ = τ) :
    (e.cast h).iso = e.iso ≪≫ eqToIso (by rw [h]) := by subst h; simp

def pre (e : σ.Iso X Y) (i : Z ≅ X) : σ.Iso Z Y := ⟨i ≪≫ e.iso⟩

def post (e : σ.Iso X Y) (i : Y ≅ Z) : σ.Iso X Z := ⟨e.iso ≪≫ σ.pull.mapIso i⟩

@[simp] theorem pre_app (e : σ.Iso X Y) (i : Z ≅ X) (x : Z U) :
    (e.pre i).app x = e.app (i.hom x) := rfl

@[simp] theorem post_app (e : σ.Iso X Y) (i : Y ≅ Z) (x : X U) :
    (e.post i).app x = i.hom (e.app x) := rfl

variable (σ) in
def taut (Y : P.RAb) : σ.Iso (σ.pull.obj Y) Y := ⟨CategoryTheory.Iso.refl _⟩

variable (σ) in
theorem taut_app (Y : P.RAb) (y : σ.pull.obj Y U) :
    (taut σ Y).app y = y := rfl

def symm (e : σ.Iso X Y) : (σ⁻¹).Iso Y X :=
  ⟨((refl Y).cast (mul_inv_cancel σ).symm).iso ≪≫ (σ⁻¹).pull.mapIso e.iso.symm⟩

theorem app_symm_app (e : σ.Iso X Y) (y : Y U) :
    e.app (e.symm.app y) = Y.res (eqToHom (σ.obj_inv_obj U)) y := by
  change e.app (U := (σ⁻¹).obj U) (e.app.symm (((refl Y).cast (mul_inv_cancel σ).symm).app y)) = _
  rw [AddEquiv.apply_symm_apply, cast_app, refl_app]

theorem symm_app_app (e : σ.Iso X Y) (x : X U) :
    e.symm.app (e.app x) = X.res (eqToHom (σ.inv_obj_obj U)) x := by
  apply e.app.injective
  rw [app_symm_app, ← natural, map_eqToHom]

@[simp] theorem trans_symm (e : σ.Iso X Y) :
    e.trans e.symm = (refl X).cast (inv_mul_cancel σ).symm :=
  ext fun x => by rw [trans_app, symm_app_app, cast_app, refl_app]

@[simp] theorem symm_trans (e : σ.Iso X Y) :
    e.symm.trans e = (refl Y).cast (mul_inv_cancel σ).symm :=
  ext fun y => by rw [trans_app, app_symm_app, cast_app, refl_app]

def conj (e : σ.Iso X Y) (d : σ.Iso X' Y') : (X ⟶ X') ≃+ (Y ⟶ Y') where
  toFun f := σ.pull.preimage (e.iso.inv ≫ f ≫ d.iso.hom)
  invFun g := e.iso.hom ≫ σ.pull.map g ≫ d.iso.inv
  left_inv := by intro; simp
  right_inv := by intro; simp
  map_add' := by intros; apply σ.pull.map_injective; simp

section
variable (e : σ.Iso X Y) (d : σ.Iso X' Y')

theorem map_conj (f : X ⟶ X') :
    σ.pull.map (e.conj d f) = e.iso.inv ≫ f ≫ d.iso.hom := by
  simp [conj]

theorem conj_eq_iff (f : X ⟶ X') (g : Y ⟶ Y') :
    e.conj d f = g ↔ e.iso.hom ≫ σ.pull.map g = f ≫ d.iso.hom := by
  rw [← σ.pull.map_injective.eq_iff, map_conj]
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [← h]; simp

theorem conj_eq_iff_app (f : X ⟶ X') (g : Y ⟶ Y') :
    e.conj d f = g ↔ ∀ {U} (x : X U), g (e.app x) = d.app (f x) := by
  rw [conj_eq_iff]; exact ⟨fun h => RAb.congr_apply h, fun h => RAb.hom_ext _ _ h⟩
@[simp] theorem conj_apply_app (f : X ⟶ X') (x : X U) :
    (e.conj d f) (e.app x) = d.app (f x) :=
  (conj_eq_iff_app ..).mp rfl _

@[reassoc] theorem conj_comm (f : X ⟶ X') :
    e.iso.hom ≫ σ.pull.map (e.conj d f) = f ≫ d.iso.hom := (conj_eq_iff ..).mp rfl

@[simp] theorem conj_id : e.conj e (𝟙 _) = 𝟙 _ := by rw [conj_eq_iff]; simp

theorem conj_comp (b : σ.Iso X'' Y'') (f : X ⟶ X') (g : X' ⟶ X'') :
    e.conj b (f ≫ g) = e.conj d f ≫ d.conj b g := by
  rw [conj_eq_iff_app]
  intros; simp

@[simp] theorem conj_refl (f : X ⟶ X') :
    (refl X).conj (refl X') f = f := (conj_eq_iff_app ..).mpr fun _ => rfl

theorem conj_taut_map (g : Y ⟶ Y') :
    (taut σ Y).conj (taut σ Y') (σ.pull.map g) = g :=
  (conj_eq_iff_app ..).mpr fun _ => rfl

theorem conj_pre (i : Z ≅ X) (i' : Z' ≅ X') (f : Z ⟶ Z') :
    (e.pre i).conj (d.pre i') f = e.conj d (i.inv ≫ f ≫ i'.hom) := by
  apply σ.pull.map_injective; rw [map_conj, map_conj]; simp [pre]

theorem conj_post (j : Y ≅ Z) (j' : Y' ≅ Z') (f : X ⟶ X') :
    (e.post j).conj (d.post j') f = j.inv ≫ e.conj d f ≫ j'.hom := by
  apply σ.pull.map_injective; simp [map_conj, post]

@[simp] theorem conj_trans (e' : τ.Iso Y Z) (d' : τ.Iso Y' Z') (f : X ⟶ X') :
    (e.trans e').conj (d.trans d') f = e'.conj d' (e.conj d f) := by
  rw [conj_eq_iff_app]
  intro U x
  rw [trans_app, trans_app, conj_apply_app, conj_apply_app]

@[simp] theorem conj_cast (h : σ = τ) :
    (e.cast h).conj (d.cast h) = e.conj d := by subst h; rfl

@[simp] theorem conj_symm : e.symm.conj d.symm = (e.conj d).symm := by
  apply AddEquiv.ext
  intro g
  apply (e.conj d).injective
  rw [← conj_trans]; simp

@[simp] theorem mono_conj_iff (f : X ⟶ X') : Mono (e.conj d f) ↔ Mono f := by
  rw [← σ.pull.mono_map_iff_mono, map_conj]
  simp

@[simp] theorem epi_conj_iff (f : X ⟶ X') : Epi (e.conj d f) ↔ Epi f := by
  rw [← σ.pull.epi_map_iff_epi, map_conj]
  simp

@[simp] theorem isIso_conj_iff (f : X ⟶ X') : IsIso (e.conj d f) ↔ IsIso f := by
  rw [← isIso_iff_of_reflects_iso _ σ.pull, map_conj]
  simp

end
end Iso
end BSD.Probe.Relabel

end OAI.NumberTheory.BirchSwinnertonDyer
