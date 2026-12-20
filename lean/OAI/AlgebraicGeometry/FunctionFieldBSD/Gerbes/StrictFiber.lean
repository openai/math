module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.FiberSky
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Strict fibers

For a finite morphism `f : X ⟶ Y` and geometric point `y`, the
product `y.FiberRing f` of strict stalks at the lifts is just
`y.O ⊗ Γ(X, f⁻¹ U)` over `Γ(Y,U)` for affine nbhd `U`.

Proof: after base change to the strict localization, `EtIntegralBC.finite`
applied to the étale structure sheaf identifies the resulting global
sections with the said product. Strict stalks match by strict unique lifting
under the projection.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

namespace EtSite

open OverPoint

lemma bijective_eval_fiber [EtIntegralBC.{0}] (f : X ⟶ Y) [IsFinite f]
    (A : AbSh.{_,0} (EtSite X)) {y : Y.GeomPt} (h : IsStrictCenter y.center) :
    Bijective fun (s : A.sheets.Sections) (t : y.Lift f) => s t.up () := by
  unfold Sheets.Sections
  rw [← (map f).pull_const Unit]
  let e := (map f).adj (Sheets.const _ Unit) A.sheets
  let c := (map f).counit A.sheets
  have r (y) (t : Lift y f) (s) :
      fiberLift f c.app y ((e s) y ()) t = s t.up () := by
    induction y, t using Lift.induction with
    | taut x => exact (map f).counit_transpose s x ()
  rw [← funext (fun s => funext (fun t => r y t s))]
  exact (bijective_fiber_counit f A y).comp
    ((eval_bijective_of_strict _ h).comp e.bijective)

lemma bijective_germ_fiber [EtIntegralBC.{0}] (f : X ⟶ Y) [IsFinite f]
    {y : Y.GeomPt} (h : IsStrictCenter y.center) :
    Bijective fun (s : Γ(X, ⊤)) (t : y.Lift f) => t.up.germ s :=
  (bijective_eval_fiber f (EtO X).toAbSh h).comp (EtO.globalEquiv X).bijective

end EtSite

namespace OverPoint

variable (x : X.GeomPt) (f : X ⟶ Y)

/-- Germ to the strict stalk. -/
def germU (U : X.Opens) (hx : x.center ∈ U) : Γ(X,U) →+* x.O :=
  x.ofOs.comp (X.germOs U _ hx)

lemma germU_top : x.germU ⊤ trivial = x.germ :=
  RingHom.ext x.ofOs_germOs_top

lemma germU_mapO {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hx : x.center ∈ V) (s : Γ(Y,U)) :
    x.mapO f ((x.push f).germU U (e hx) s) =
      x.germU V hx (f.appLE U V e s) := by
  let hU : (x.push f).center ∈ U := e hx
  change x.mapO f ((x.push f).ofOs (Y.germOs U _ hU s)) =
    x.ofOs (X.germOs V _ hx (f.appLE U V e s))
  rw [← RingHom.comp_apply (x.mapO f), x.ofOs_naturality, RingHom.comp_apply]
  exact congrArg x.ofOs
    ((f.mapOs'_germOs U x.center (x.push f).center rfl hU s).trans
      (X.germOs_res (homOfLE e) x.center hx (f.app U s)).symm)

variable (y : Y.GeomPt)

abbrev FiberRing (y : Y.GeomPt) (f : X ⟶ Y) :=
  ∀ t : y.Lift f, t.up.O

def diagFiber (y : Y.GeomPt) (f : X ⟶ Y) :
    y.O →+* y.FiberRing f :=
  EtSite.fiberLiftRingHom f (EtO.map f) y

lemma diagFiber_taut (a) :
    (x.push f).diagFiber f a (x.taut f) = x.mapO f a := rfl

lemma Lift.up_mem {y : Y.GeomPt} {f : X ⟶ Y} (t : y.Lift f)
    {U : Y.Opens} (hy : y.center ∈ U) : t.up.center ∈ f ⁻¹ᵁ U := by
  induction y, t using Lift.induction with | taut x => exact hy

def fiberGerm (y : Y.GeomPt) (f : X ⟶ Y) (U : Y.Opens) (hy : y.center ∈ U) :
    Γ(X, f ⁻¹ᵁ U) →+* y.FiberRing f :=
  RingHom.pi (fun t => t.up.germU _ (t.up_mem hy))

lemma fiberGerm_apply (U) (hy : y.center ∈ U) (a) (t : y.Lift f) :
    y.fiberGerm f U hy a t = t.up.germU _ (t.up_mem hy) a := rfl

lemma diagFiber_germU (U) (hy : y.center ∈ U) (a) :
    y.diagFiber f (y.germU U hy a) = y.fiberGerm f U hy (f.app U a) := by
  funext t
  induction y,t using Lift.induction with
  | taut x =>
    have h := x.germU_mapO f (U := U) le_rfl hy a
    rw [f.appLE_eq_app] at h
    exact h

variable {X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'} {j : X' ⟶ X} {i : Y' ⟶ Y}

def mapFiber (y' : Y'.GeomPt) (w : CommSq j g f i) :
    (y'.push i).FiberRing f →+* y'.FiberRing g :=
  RingHom.pi fun t => (t.up.mapO j).comp (Pi.evalRingHom _ (t.map w))

lemma mapFiber_apply (y' : Y'.GeomPt) (w : CommSq j g f i) (a) (t : y'.Lift g) :
    y'.mapFiber w a t = t.up.mapO j (a (t.map w)) := rfl

lemma mapFiber_diag (y' : Y'.GeomPt) (w : CommSq j g f i) (a) :
    y'.mapFiber w ((y'.push i).diagFiber f a) =
    y'.diagFiber g (y'.mapO i a) := by
  classical
  obtain ⟨b,rfl⟩ : ∃ b : ∀ y : Y.GeomPt, y.O, b (y'.push i) = a :=
    ⟨Pi.single _ a, Pi.single_eq_same ..⟩
  funext t
  have diag (y : Y.GeomPt) (v : y.Lift f) : y.diagFiber f (b y) v = v.up.mapO f (b _) := by
    induction y, v using Lift.induction with | taut x => rfl
  rw [mapFiber_apply, diag]
  induction y',t using Lift.induction with
  | taut x =>
    have p := congrArg (fun u => x.mapO u (b _)) w.w
    simp only [mapO_comp] at p
    exact p

lemma mapFiber_bijective (y' : Y'.GeomPt) (w : IsPullback j g f i)
    [StrictUniqueLift j] : Bijective (y'.mapFiber w.toCommSq) :=
  (Bijective.piMap (fun t : y'.Lift g => t.up.bijective_mapO j)).comp
    (Equiv.piCongrLeft' (fun t => t.up.O) (Lift.equiv y' w).symm).bijective

lemma mapFiber_germ (y' : Y'.GeomPt) (w : CommSq j g f i)
    {U : Y.Opens} {V : Y'.Opens} (e : V ≤ i ⁻¹ᵁ U) (hV : y'.center ∈ V)
    (r : g ⁻¹ᵁ V ≤ j ⁻¹ᵁ (f ⁻¹ᵁ U)) (a : Γ(X, f ⁻¹ᵁ U)) :
    y'.mapFiber w ((y'.push i).fiberGerm f U (e hV) a) =
      y'.fiberGerm g V hV (j.appLE _ _ r a) := by
  funext t
  change t.up.mapO j ((t.map w).up.germU _ ((t.map w).up_mem (e hV)) a) =
    t.up.germU _ (t.up_mem hV) (j.appLE _ _ r a)
  exact t.up.germU_mapO j r (t.up_mem hV) a

private lemma bijective_germ_strict (h : IsStrictCenter x.center) :
    Bijective (x.germU ⊤ trivial) := by
  rw [germU_top]
  exact (EtSite.eval_bijective_of_strict (EtO X).sheets h).comp
    (EtO.globalEquiv X).bijective

private lemma bijective_fiberGerm_strict [EtIntegralBC.{0}]
    (f : X ⟶ Y) [IsFinite f] (h : IsStrictCenter y.center) :
    Bijective (y.fiberGerm f ⊤ trivial) := by
  have e (a : Γ(X, ⊤)) (t : y.Lift f) :
      y.fiberGerm f ⊤ trivial a t = t.up.germ a :=
    DFunLike.congr_fun t.up.germU_top a
  rw [funext (fun a => funext (e a))]
  exact EtSite.bijective_germ_fiber f h

open CommRingCat (ofHom)

def FiberBC (y : Y.GeomPt) (f : X ⟶ Y) (U : Y.Opens) (hy : y.center ∈ U) : Prop :=
  IsPushout (f.app U) (ofHom (y.germU U hy))
    (ofHom (y.fiberGerm f U hy)) (ofHom (y.diagFiber f))

lemma FiberBC.along [IsAffineHom f] (sq : IsPullback j g f i)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (e : V ≤ i ⁻¹ᵁ U) {y' : Y'.GeomPt} {hy : y'.center ∈ V} (h : y'.FiberBC g V hy) :
    IsPushout (f.app U)
      (ofHom ((y'.push i).germU U (e hy)) ≫ ofHom (y'.mapO i))
      (ofHom ((y'.push i).fiberGerm f U (e hy)) ≫ ofHom (y'.mapFiber sq.toCommSq))
      (ofHom (y'.diagFiber g)) := by
  have r : g ⁻¹ᵁ V ≤ j ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, sq.w]
    exact g.preimage_mono e
  have p := (isIso_pushoutSection_iff sq e le_rfl (inf_eq_right.mpr r).symm).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ hU hV
      (IsAffineHom.isAffine_preimage _ hU))
  rw [Scheme.Hom.appLE_eq_app,Scheme.Hom.appLE_eq_app] at p
  have p₁ : ofHom ((y'.push i).germU U (e hy)) ≫ ofHom (y'.mapO i) =
      i.appLE _ _ e ≫ ofHom (y'.germU V hy) :=
    ConcreteCategory.hom_ext _ _ (y'.germU_mapO i e hy)
  have p₂ : ofHom ((y'.push i).fiberGerm f U (e hy)) ≫ ofHom (y'.mapFiber sq.toCommSq) =
      j.appLE _ _ r ≫ ofHom (y'.fiberGerm g V hy) :=
    ConcreteCategory.hom_ext _ _ (y'.mapFiber_germ sq.toCommSq e hy r)
  rw [p₁,p₂]; exact p.paste_vert h

variable [EtIntegralBC.{0}]

private lemma fiberBC_via (sq : IsPullback j g f i)
    [IsFinite f] [StrictUniqueLift i] [IsAffine Y']
    {y' : Y'.GeomPt} (hs : IsStrictCenter y'.center)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : (y'.push i).center ∈ U) :
    (y'.push i).FiberBC f U hy := by
  have : IsFinite g :=
    MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have h : y'.FiberBC g ⊤ trivial := by
    have : IsIso (ofHom (y'.germU ⊤ trivial)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (y'.bijective_germ_strict hs)
    have : IsIso (ofHom (y'.fiberGerm g ⊤ trivial)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (y'.bijective_fiberGerm_strict g hs)
    exact IsPushout.of_vert_isIso
      ⟨ConcreteCategory.hom_ext _ _ (fun a => (y'.diagFiber_germU g ⊤ trivial a).symm)⟩
  have r := h.along sq hU (isAffineOpen_top _) (hs.eq_top _ hy).ge
  have := StrictUniqueLift.base_change sq.flip
  have : IsIso (ofHom (y'.mapO i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (y'.bijective_mapO i)
  have : IsIso (ofHom (y'.mapFiber sq.toCommSq)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (y'.mapFiber_bijective sq)
  exact r.of_iso' (.refl _) (.refl _) (asIso (ofHom (y'.mapO i)))
    (asIso (ofHom (y'.mapFiber sq.toCommSq))) (by simp) (by simp) (by simp)
    (ConcreteCategory.hom_ext _ _ fun a => (y'.mapFiber_diag _ a).symm)

lemma fiberBC (f : X ⟶ Y) [IsFinite f] {U : Y.Opens} (hU : IsAffineOpen U)
    (hy : y.center ∈ U) : y.FiberBC f U hy := by
  revert hy
  rw [← y.push_locPt]
  exact fiberBC_via (.of_hasPullback ..) (i := y.locMap) y.strict_loc hU

lemma pushout_fiber (y : Y.GeomPt) (f : X ⟶ Y) [IsFinite f]
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : y.center ∈ U) :
    IsPushout (f.app U) (ofHom (y.germU U hy))
      (ofHom (y.fiberGerm f U hy)) (ofHom (y.diagFiber f)) :=
  y.fiberBC f hU hy

lemma pushout_mapFiber (y' : Y'.GeomPt) [IsFinite f] (sq : IsPullback j g f i) :
    IsPushout (ofHom ((y'.push i).diagFiber f)) (ofHom (y'.mapO i))
      (ofHom (y'.mapFiber sq.toCommSq)) (ofHom (y'.diagFiber g)) := by
  have : IsFinite g := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset
    (show (y'.push i).center ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V,hV,hz,e⟩ := exists_isAffineOpen_mem_and_subset
    (show y'.center ∈ i ⁻¹ᵁ U from hy)
  exact ((y'.fiberBC g hV hz).along sq hU hV e).of_top
    (ConcreteCategory.hom_ext _ _ (y'.mapFiber_diag _)) ((y'.push i).pushout_fiber f hU hy)

end OverPoint
end OAI.NumberTheory.Transcendence
