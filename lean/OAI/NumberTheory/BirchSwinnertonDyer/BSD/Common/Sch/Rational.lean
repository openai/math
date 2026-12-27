module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Extending rational maps

Given an integral X and rational point y : Y(X.ff), ask for global picture of
extensions to X. We work relative to an arbitrary base Z: maps u:X→Z, v:Y→Z.
For separated locally finite type v, y extends over u iff at all stalks.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common.Sch

variable {R : Type} [CommRing R] {X Y Z : Sch R} {p : X.scheme.left}

theorem OpenSub.contains_localPt (P : X.OpenSub) :
    P.contains (X.localPt p) ↔ p ∈ P.opens := by
  rw [contains_local, support_localPt]

theorem extend_localPt
    (u : X ⟶ Z) (v : Y ⟶ Z)
    [LocallyOfFiniteType v.scheme.left] [X.scheme.left.IsGermInjectiveAt p]
    (y : Y.pts (X.stalk p))
    (h : v.onPts _ y = u.onPts _ (X.localPt p)) :
    ∃ (P : X.OpenSub) (hp : P.contains (X.localPt p)) (f : P.obj ⟶ Y),
      f.onPts _ ⟨X.localPt p,hp⟩ = y ∧ f ≫ v = P.ι ≫ u := by
  have e : Y.probe y ≫ v.scheme.left = X.scheme.left.fromSpecStalk p ≫ u.scheme.left := by
    rw [← probe_app, ← probe_localPt, ← probe_app]
    exact congrArg (Z.probe ·) h
  obtain ⟨U,hp,g,hg,k⟩ := spread_out_of_isGermInjective' _ _ (x := p) _ e
  let P := OpenSub.ofOpens (X := X) U
  have hx : P.contains (X.localPt p) := P.contains_localPt.mpr
    (by simpa [P])
  let x : P.obj.pts (X.stalk p) := ⟨X.localPt p,hx⟩
  have le : Set.range P.ι.scheme.left ⊆ Set.range U.ι := by
    simp [OpenSub.range_ι, P]
  let l := IsOpenImmersion.lift U.ι P.ι.scheme.left le
  have hl : l ≫ U.ι = P.ι.scheme.left := IsOpenImmersion.lift_fac _ _ _
  have ov : (l ≫ g) ≫ v.scheme.left = P.ι.scheme.left ≫ u.scheme.left := by
    rw [Category.assoc, k, ← Category.assoc, hl]
  obtain ⟨f,hf⟩ := exists_natHom (X := Y) (Y := P.obj) (l ≫ g) (by
    rw [← Over.w v.scheme, ← Category.assoc, ov, Category.assoc,
        Over.w, Over.w])
  refine ⟨P,hx,f, Y.probe_injective ?_, ?_⟩
  · change Y.probe (f.app _ x) = _
    have a : P.obj.probe x ≫ l = U.fromSpecStalkOfMem p hp := by
      rw [← cancel_mono U.ι, Category.assoc, hl, ← probe_app,
        Scheme.Opens.fromSpecStalkOfMem_ι]
      exact X.probe_localPt p
    rw [probe_app, hf, ← Category.assoc, a, hg]
  · apply (toOver R).map_injective
    ext1
    rw [Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left]
    change f.scheme.left ≫ _ = _
    rw [hf]
    exact ov

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

theorem hom_ext_eta_rel (v : Y ⟶ Z) [IsSeparated v.scheme.left] {f g : X ⟶ Y}
    (h : f ≫ v = g ≫ v)
    (e : f.onPts _ X.eta = g.onPts _ X.eta) : f = g := by
  apply (toOver R).map_injective
  ext1
  change f.scheme.left = g.scheme.left
  refine ext_of_isDominant_of_isSeparated v.scheme.left ?_ (X.probe X.eta) ?_
  · have a := congrArg (fun j => j.scheme.left) h
    simpa only [scheme_comp, Over.comp_left] using a
  · rw [← probe_app, ← probe_app]
    exact congrArg (Y.probe ·) e

theorem OpenSub.ext_eta_rel (P : X.OpenSub) (h : P.contains X.eta)
    (v : Y ⟶ Z) [IsSeparated v.scheme.left] {f g : P.obj ⟶ Y}
    (k : f ≫ v = g ≫ v)
    (e : f.onPts _ ⟨X.eta,h⟩ = g.onPts _ ⟨X.eta,h⟩) :
    f = g := by
  have := P.nonempty_of_eta h
  have := P.integral
  have := P.dominant
  apply hom_ext_eta_rel v k
  have l : P.obj.mapPts P.ι.ffMap ⟨X.eta,h⟩ = P.obj.eta := Subtype.ext P.ι.map_ffMap
  rw [← l, f.onPts_mapPts, g.onPts_mapPts, e]

/-- The rational map y extends over u at p, on the stalk. -/
def ExtendsAt (u : X ⟶ Z) (v : Y ⟶ Z) (y : Y.pts X.ff) (p : X.scheme.left) : Prop :=
  ∃ z, Y.mapPts (X.stalkFF p) z = y ∧ v.onPts _ z = u.onPts _ (X.localPt p)

namespace ExtendsAt
variable {u : X ⟶ Z} {v : Y ⟶ Z} {y : Y.pts X.ff}

theorem over (h : ExtendsAt u v y p) :
    v.onPts _ y = u.onPts _ X.eta := by
  obtain ⟨z,rfl,hz⟩ := h
  rw [v.onPts_mapPts, hz, ← u.onPts_mapPts, map_stalkFF]

theorem generic (h : v.onPts _ y = u.onPts _ X.eta) :
    ExtendsAt u v y (genericPoint _) := by
  let p := genericPoint X.scheme.left
  let e := AlgEquiv.ofBijective (X.stalkFF p) X.stalkFF_generic
  have l : e.symm.toAlgHom.comp (X.stalkFF p) = .id _ _ :=
    AlgHom.ext (fun x => e.symm_apply_apply x)
  have r : (X.stalkFF p).comp e.symm.toAlgHom = .id _ _ :=
    AlgHom.ext (fun x => e.apply_symm_apply x)
  refine ⟨Y.mapPts e.symm.toAlgHom y, ?_, ?_⟩
  · rw [mapPts_mapPts, r, mapPts_id]
  · rw [v.onPts_mapPts, h, ← u.onPts_mapPts, ← X.map_stalkFF p, mapPts_mapPts, l, mapPts_id]

theorem of_hom {f : X ⟶ Y} (k : f ≫ v = u) (e : f.onPts _ X.eta = y) (p : X.scheme.left) :
    ExtendsAt u v y p :=
  ⟨f.onPts _ (X.localPt p), by rw [← f.onPts_mapPts, map_stalkFF, e], by rw [← k]; rfl⟩

theorem of_open (P : X.OpenSub) (h : P.contains X.eta)
    (f : P.obj ⟶ Y) (k : f ≫ v = P.ι ≫ u)
    (e : f.onPts _ ⟨X.eta,h⟩ = y) (hp : p ∈ P.opens) :
    ExtendsAt u v y p := by
  let x : P.obj.pts (X.stalk p) := ⟨X.localPt p,P.contains_localPt.mpr hp⟩
  have m : P.obj.mapPts (X.stalkFF p) x = ⟨X.eta,h⟩ := Subtype.ext (X.map_stalkFF p)
  exact ⟨f.onPts _ x, by rw [← f.onPts_mapPts, m, e], congr($(k).onPts _ x)⟩

theorem pull {W : Sch R} [AlgebraicGeometry.IsIntegral W.scheme.left] (i : W ⟶ X)
    [IsDominant i.scheme.left] (q : W.scheme.left)
    (h : ExtendsAt u v y (i.scheme.left q)) :
    ExtendsAt (i ≫ u) v (Y.mapPts i.ffMap y) q := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨Y.mapPts (i.stalkMap (p := q) rfl) z, ?_, ?_⟩
  · rw [mapPts_mapPts, i.stalkFF_stalkMap, mapPts_mapPts]
  · rw [v.onPts_mapPts, hz, ← u.onPts_mapPts, i.map_stalkMap]
    rfl

variable [LocallyOfFiniteType v.scheme.left]

theorem locally (h : ExtendsAt u v y p) :
    ∃ (P : X.OpenSub) (a : P.contains X.eta) (f : P.obj ⟶ Y),
      p ∈ P.opens ∧ f ≫ v = P.ι ≫ u ∧ f.onPts _ ⟨X.eta,a⟩ = y := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨P,b,f,e,k⟩ := extend_localPt u v z hz
  have a : P.contains X.eta := by
    rw [← X.map_stalkFF p]
    exact P.contains_map b _ _
  have m : P.obj.mapPts (X.stalkFF p) ⟨X.localPt p,b⟩ = ⟨X.eta,a⟩ :=
    Subtype.ext (X.map_stalkFF p)
  exact ⟨P,a,f,P.contains_localPt.mp b,k, by rw [← m, f.onPts_mapPts, e]⟩

theorem isOpen : IsOpen {p | ExtendsAt u v y p} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨P,a,f,b,k,e⟩ := locally hp
  exact ⟨P.opens, fun _ => of_open P a f k e, P.opens.isOpen,b⟩

variable [IsSeparated v.scheme.left]

theorem exists_hom (h : ∀ p, ExtendsAt u v y p) :
    ∃ f : X ⟶ Y, f ≫ v = u ∧ f.onPts _ X.eta = y := by
  choose P a f b k e using fun p => (h p).locally
  have cov : IsCover (fun p => (P p).ι) :=
    ⟨fun p => inferInstance, fun p => ⟨p, (P p).range_ι.symm ▸ b p⟩⟩
  refine (cov.exists_glue f ?_).elim ?_
  rotate_left
  · intro g hg
    refine ⟨g,cov.hom_ext (fun p => ?_),?_⟩
    · rw [← Category.assoc, hg, k]
    · let p := genericPoint X.scheme.left
      have t := e p
      rw [← hg] at t
      exact t
  · rintro p q S _ i ⟨x,hx⟩ ⟨x',hx'⟩ m
    change x = x' at m
    subst x'
    have eq : OpenSub.inclusion (inf_le_left (b := P q)) ≫ f p =
        OpenSub.inclusion inf_le_right ≫ f q := by
      apply (P p ⊓ P q).ext_eta_rel ((OpenSub.contains_inf ..).mpr ⟨a p,a q⟩) v
      · rw [Category.assoc, Category.assoc, k, k]
        rfl
      · exact (e p).trans (e q).symm
    exact congr($(eq).app i ⟨x,(OpenSub.contains_inf ..).mpr ⟨hx,hx'⟩⟩)

end ExtendsAt

/-- Function field map of a dominant open immersion is bijective. -/
theorem NatHom.ffMap_bijective_of_open [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (i : Y ⟶ X) [IsDominant i.scheme.left] [IsOpenImmersion i.scheme.left] :
    Function.Bijective i.ffMap := by
  let q := genericPoint Y.scheme.left
  have e := i.stalkFF_stalkMap (p := q) rfl
  refine ⟨i.ffMap.injective, Function.Surjective.of_comp (g := X.stalkFF (i.scheme.left q)) ?_⟩
  change Function.Surjective (i.ffMap.comp _)
  rw [← e]
  exact (Y.stalkFF_generic).2.comp (i.stalkMap_bijective_of_open rfl).2

theorem ExtendsAt.exists_on {u : X ⟶ Z} {v : Y ⟶ Z}
    [LocallyOfFiniteType v.scheme.left] [IsSeparated v.scheme.left]
    {y : Y.pts X.ff} (P : X.OpenSub) (a : P.contains X.eta)
    (h : ∀ p ∈ P.opens, ExtendsAt u v y p) :
    ∃ f : P.obj ⟶ Y, f ≫ v = P.ι ≫ u ∧ f.onPts _ ⟨X.eta,a⟩ = y := by
  have := P.nonempty_of_eta a
  have := P.integral
  have := P.dominant
  obtain ⟨f,k,e⟩ := exists_hom fun q => pull P.ι q (h _ (P.range_ι.subset ⟨q,rfl⟩))
  have l : P.obj.mapPts P.ι.ffMap ⟨X.eta,a⟩ = P.obj.eta := Subtype.ext P.ι.map_ffMap
  let i := AlgEquiv.ofBijective _ P.ι.ffMap_bijective_of_open
  have s : i.symm.toAlgHom.comp P.ι.ffMap = .id _ _ :=
    AlgHom.ext (fun x => i.symm_apply_apply x)
  rw [← l, f.onPts_mapPts] at e
  exact ⟨f,k,by simpa only [mapPts_mapPts,s,mapPts_id] using congrArg (Y.mapPts i.symm.toAlgHom) e⟩

namespace Rat

omit [AlgebraicGeometry.IsIntegral X.scheme.left] in
def base (X : Sch R) : X ⟶ trivial R :=
  ⟨fun _ _ => (),fun _ _ _ => rfl⟩

instance [LocallyOfFiniteType Y.scheme.hom] :
    LocallyOfFiniteType (base Y).scheme.left := by
  have : LocallyOfFiniteType ((base Y).scheme.left ≫ (trivial R).scheme.hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (trivial R).scheme.hom

instance [IsSeparated Y.scheme.hom] :
    IsSeparated (base Y).scheme.left := by
  have : IsSeparated ((base Y).scheme.left ≫ (trivial R).scheme.hom) := by
    rw [Over.w]
    infer_instance
  exact IsSeparated.of_comp _ (trivial R).scheme.hom

def RegularAt (y : Y.pts X.ff) (p : X.scheme.left) : Prop :=
  y ∈ Set.range (Y.mapPts (X.stalkFF p))

variable {y : Y.pts X.ff}

theorem regularAt_iff :
    RegularAt y p ↔ ExtendsAt (base X) (base Y) y p :=
  ⟨fun ⟨z,h⟩ => ⟨z,h,rfl⟩, fun ⟨z,h,_⟩ => ⟨z,h⟩⟩

variable [LocallyOfFiniteType Y.scheme.hom]

theorem isOpen_regularAt : IsOpen {p | RegularAt y p} := by
  simp only [regularAt_iff]
  exact ExtendsAt.isOpen

variable [IsSeparated Y.scheme.hom]

theorem exists_hom (h : ∀ p, RegularAt y p) :
    ∃ f : X ⟶ Y, f.onPts _ X.eta = y := by
  obtain ⟨f,-,e⟩ := ExtendsAt.exists_hom (regularAt_iff.mp <| h ·)
  exact ⟨f,e⟩

theorem exists_on (P : X.OpenSub) (a : P.contains X.eta)
    (h : ∀ p ∈ P.opens, RegularAt y p) :
    ∃ f : P.obj ⟶ Y, f.onPts _ ⟨X.eta,a⟩ = y := by
  obtain ⟨f,-,e⟩ := ExtendsAt.exists_on P a (fun p hp => regularAt_iff.mp (h p hp))
  exact ⟨f,e⟩

end Rat

def RegularFnAt (x : X.ff) (p : X.scheme.left) : Prop :=
  x ∈ Set.range (X.stalkFF p)

theorem isOpen_regularFnAt (x : X.ff) : IsOpen {p | RegularFnAt x p} := by
  have : LocallyOfFiniteType (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga R).scheme.hom)
  exact Rat.isOpen_regularAt (X := X) (Y := (GS.Ga R).space) (y := x)

theorem regularFnAt_of_eval (f : X.Func) (p : X.scheme.left) :
    RegularFnAt (X.eval X.eta f) p := by
  refine ⟨X.eval (X.localPt p) f, ?_⟩
  rw [← X.map_stalkFF p, mapPts, eval_map_apply]
  rfl

theorem exists_func_of_regular {x : X.ff} (h : ∀ p, RegularFnAt x p) :
    ∃ f : X.Func, X.eval X.eta f = x := by
  have : LocallyOfFiniteType (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga R).scheme.hom)
  have : IsSeparated (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (IsSeparated (GS.Ga R).scheme.hom)
  obtain ⟨u,e⟩ := Rat.exists_hom (Y := (GS.Ga R).space) (X := X) (y := x) h
  obtain ⟨f,k⟩ := X.exists_func (fun y => u.app _ y) (fun _ _ _ => u.naturality _ _ _)
  exact ⟨f,(k _).trans e⟩

theorem OpenSub.exists_func_of_regular (P : X.OpenSub) (a : P.contains X.eta)
    {x : X.ff} (h : ∀ p ∈ P.opens, RegularFnAt x p) :
    ∃ f : P.obj.Func, P.obj.eval (f := algebraMap R X.ff) ⟨X.eta,a⟩ f = x := by
  have : LocallyOfFiniteType (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga R).scheme.hom)
  have : IsSeparated (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (IsSeparated (GS.Ga R).scheme.hom)
  obtain ⟨u,e⟩ := Rat.exists_on (Y := (GS.Ga R).space) (y := x) P a h
  obtain ⟨f,k⟩ := P.obj.exists_func (fun y => u.app _ y) (fun _ _ _ => u.naturality _ _ _)
  exact ⟨f,(k _).trans e⟩

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
