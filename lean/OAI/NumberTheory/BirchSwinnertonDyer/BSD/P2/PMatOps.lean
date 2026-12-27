module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Matrix sheaf operations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

universe h
variable {P : Type*} [Category.{h} P] [Preadditive P]
variable {Q : Type*} [Category.{h} Q] [Preadditive Q]

namespace Obj

variable {X Y Z : Obj P} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)


theorem repr_change (F : P ⥤ Q) [F.Additive] (h : (reps P).essImage X) :
    (reps Q).essImage ((change F).obj X) := by
  obtain ⟨x,⟨e⟩⟩ := h
  exact ⟨F.obj x,⟨(change F).mapIso e⟩⟩

/- As in Mathlib's preservesFiniteBiproductsOfAdditive; arbitrary index universe. -/
set_option backward.isDefEq.respectTransparency false in
private lemma preserveFinite {ι : Type*} [Finite ι] (x : ι → P) :
    PreservesBiproduct x (reps P) := by
  let := Fintype.ofFinite ι
  refine ⟨fun hb => ⟨isBilimitOfTotal _ (?_)⟩⟩
  simp_rw [Functor.mapBicone_π, Functor.mapBicone_ι, ← Functor.map_comp]
  erw [← Functor.map_sum, IsBilimit.total hb]
  exact (reps P).map_id _
theorem repr_biproduct [HasFiniteBiproducts P] {ι : Type*} [Finite ι] {f : ι → Obj P}
    (h : ∀ i, (reps P).essImage (f i)) : (reps P).essImage (⨁ f) := by
  choose x e using h
  have := preserveFinite x
  exact ⟨⨁ x, ⟨(reps P).mapBiproduct x ≪≫ biproduct.mapIso (fun i => (e i).some)⟩⟩

theorem repr_biprod [HasFiniteBiproducts P] (hx : (reps P).essImage X)
    (hy : (reps P).essImage Y) : (reps P).essImage (X ⊞ Y) := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨f⟩⟩ := hy
  have : HasBinaryBiproducts P := hasBinaryBiproducts_of_finite_biproducts _
  have := preservesBinaryBiproduct_of_preservesBiproduct (reps P) x y
  exact ⟨x ⊞ y,⟨(reps P).mapBiprod x y ≪≫ biprod.mapIso e f⟩⟩

include h

private lemma split (hz : (reps P).essImage Z) : Nonempty h.sc.Splitting := by
  have : Projective h.sc.X₃ := projective hz
  exact ⟨h.shortExact.splittingOfProjective⟩

theorem repr_mid [HasFiniteBiproducts P] (hx : (reps P).essImage X)
    (hz : (reps P).essImage Z) : (reps P).essImage Y := by
  obtain ⟨s⟩ := split h hz
  exact .ofIso s.isoBinaryBiproduct.symm (repr_biprod hx hz)

variable [IsIdempotentComplete P]

theorem repr_left (hy : (reps P).essImage Y)
    (hz : (reps P).essImage Z) : (reps P).essImage X := by
  obtain ⟨s⟩ := split h hz
  exact ObjectProperty.IsStableUnderRetracts.of_retract
    (⟨f,s.r,s.f_r⟩ : Retract X Y) hy

theorem repr_right (hx : (reps P).essImage X)
    (hy : (reps P).essImage Y) : (reps P).essImage Z := by
  have := h.mono
  obtain ⟨⟨⟨r,hr⟩⟩⟩ := splitMono hx hy f
  let s : h.sc.Splitting := .ofExactOfRetraction _ h.exact r hr h.epi
  exact ObjectProperty.IsStableUnderRetracts.of_retract
    (⟨s.s,g,s.s_g⟩ : Retract Z Y) hy

end Obj

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W]
variable {r : RayData I W T} {X Y Z : Sh I T (Obj P)} {d : T} {ps : List (Cut T)}

namespace IsPMat

theorem of_iso (h : IsPMat r X) (e : X ≅ Y) : IsPMat r Y where
  toIsSheaf := h.toIsSheaf.of_iso e
  conc_high := h.conc_high.mono (fun _ hc => Concentrated.of_iso hc e)
  repr_high := h.repr_high.mono (fun t hx => hx.ofIso ((Γiso e).app t))

theorem change (h : IsPMat r X) (F : P ⥤ Q) [F.Additive] :
    IsPMat r ((Sh.push (Obj.change F)).obj X) where
  toIsSheaf := h.toIsSheaf.push _
  conc_high := h.conc_high.mono (fun _ hc => Concentrated.push _ hc)
  repr_high := h.repr_high.mono (fun t hx =>
    (Obj.repr_change F hx).ofIso ((Sh.Γpush _ X).app t))

theorem precomp (h : IsPMat r X)
    {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {s : RayData I W U} {τ : TMap U T} (hτ : s.Along r τ) :
    IsPMat s (τ.functor ⋙ X) where
  toIsSheaf := h.toIsSheaf.precomp hτ
  conc_high := hτ.high.eventually h.conc_high
  repr_high := hτ.high.eventually h.repr_high

theorem translate (h : IsPMat r X) (t : T) :
    IsPMat r ((TMap.translate t).functor ⋙ X) :=
  h.precomp (.translate _ _)


theorem qslot [IsIdempotentComplete P] (h : IsPMat r X)
    (hp : QSlot.Regular X ps) : IsPMat r (QSlot X ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    refine ⟨h.toIsSheaf.qslot _,hp.concentratedHigh h.conc_high,?_⟩
    have h' := ih hp.tail
    filter_upwards [h'.repr_high,
      (r.high_shift (-p.val)).eventually h'.repr_high,
      (r.high_shift (-p.val)).eventually h'.conc_high]
      with d hr hr' hc
    rw [← sub_eq_add_neg] at hr' hc
    exact Obj.repr_right (hp.head.ses_sections hc) hr' hr

theorem splitEpi_high [IsIdempotentComplete P] (h : IsPMat r X)
    (hp : QSlot.Regular X ps) :
    ∀ᶠ d in r.high, IsSplitEpi ((Γmap (QSlot.π X ps)).app d) := by
  filter_upwards [(h.qslot hp).repr_high,hp.epi_high h.conc_high]
    with d hr he
  exact Obj.splitEpi hr _

theorem of_right [IsIdempotentComplete P] {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (hx : IsPMat r X) (hy : IsPMat r Y) : IsPMat r Z where
  toIsSheaf := by
    apply RayData.IsSheaf.isColimit e.isCokernel
    rintro (_|_)
    exact hx.toIsSheaf
    exact hy.toIsSheaf
  conc_high := (hx.conc_high.and hy.conc_high).mono (fun _ h => e.conc_right h.1 h.2)
  repr_high := by
    filter_upwards [hx.conc_high,hx.repr_high,hy.repr_high] with d hc x y
    exact Obj.repr_right (e.ses_Γ hc) x y

theorem of_left [IsIdempotentComplete P] [IsOrderedAddMonoid W]
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (hy : IsPMat r Y) (hz : IsPMat r Z) (epi : ∀ᶠ d in r.high, Epi ((Γmap g).app d)) :
    IsPMat r X := by
  have c : r.ConcentratedHigh (RΓ X) :=
    ((hy.conc_high.and hz.conc_high).and epi).mono
      (fun _ h => e.conc_left h.1.1 h.1.2 h.2)
  refine ⟨?_,c,?_⟩
  · apply RayData.IsSheaf.isLimit e.isKernel
    rintro (_|_)
    exact hy.toIsSheaf
    exact hz.toIsSheaf
  · filter_upwards [c,hy.repr_high,hz.repr_high] with d hc y z
    exact Obj.repr_left (e.ses_Γ hc) y z

end IsPMat


namespace RayData
omit [LinearOrder I]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private lemma iso_mid {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    {F G : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⟶ G) (hx : IsIso (a.app X)) (hz : IsIso (a.app Z)) :
    IsIso (a.app Y) :=
  (h.map F).isIso_middle (h.map G) (a.app X) (a.app Y) (a.app Z)
    (a.naturality f).symm (a.naturality g).symm

theorem IsWeak.of_mid {I : Type*} [Finite I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
    {C : Type*} [Category* C] [Abelian C]
    {X Y Z : Sh I T C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    (hx : r.IsWeak X) (hz : r.IsWeak Z) : r.IsWeak Y where
  invert d c i b hb w :=
    iso_mid h (Functor.whiskerRight ((evaluation _ _).map _) ((evaluation _ _).obj c))
      (hx.invert d c i b hb w) (hz.invert d c i b hb w)

variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

instance (d c) : PreservesFiniteLimits (r.locChartFunctor C d c) :=
  ⟨by intro; infer_instance⟩
instance (d c) : PreservesFiniteColimits (r.locChartFunctor C d c) :=
  ⟨by intro; infer_instance⟩

theorem IsSheaf.of_mid {X Y Z : Sh I T C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    (hx : r.IsSheaf X) (hz : r.IsSheaf Z) : r.IsSheaf Y where
  toIsWeak := IsWeak.of_mid h hx.toIsWeak hz.toIsWeak
  localizes d c _ _ a ha :=
    iso_mid h (Functor.whiskerLeft (r.locChartFunctor C d c) ((evaluation _ _).map a))
      (hx.localizes d c a ha) (hz.localizes d c a ha)

end RayData

theorem IsPMat.of_mid [HasFiniteBiproducts P] [IsOrderedAddMonoid W]
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (hx : IsPMat r X) (hz : IsPMat r Z) : IsPMat r Y where
  toIsSheaf := .of_mid e hx.toIsSheaf hz.toIsSheaf
  conc_high := (hx.conc_high.and hz.conc_high).mono (fun _ h => e.conc_mid h.1 h.2)
  repr_high := by
    filter_upwards [hx.conc_high,hx.repr_high,hz.repr_high] with d hc x z
    exact Obj.repr_mid (e.ses_Γ hc) x z

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
