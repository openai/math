module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup.Splitting
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift


@[expose] public noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

variable {X Y T T' U : Scheme.{0}} {I : Type}

/-- A family of maps giving all sheets (tested on geometric points). -/
structure Sheets (f : Y ⟶ X) (t : T ⟶ X) (u : I → (T ⟶ Y)) : Prop where
  over (i : I) : u i ≫ f = t
  full {K : Type} [Field K] [IsAlgClosed K] (a : Sp K ⟶ T) (b : Sp K ⟶ Y)
    (h : a ≫ t = b ≫ f) : ∃! i, a ≫ u i = b

variable {f : Y ⟶ X} {t : T ⟶ X} {u : I → (T ⟶ Y)}

lemma Sheets.comp (s : Sheets f t u) (g : T' ⟶ T) :
    Sheets f (g ≫ t) (fun i => g ≫ u i) where
  over i := by rw [Category.assoc, s.over]
  full a b h := by
    simpa using s.full (a ≫ g) b (by rwa [Category.assoc])

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup

open OAI.NumberTheory.Transcendence.OverPoint

lemma sheets_local (f : Y ⟶ X) [IsFinite f] [Etale f] (x : X) :
    ∃ (T : Scheme.{0}) (t : T ⟶ X) (_ : Etale t) (_ : x ∈ Set.range t)
      (I : Type) (_ : Fintype I) (u : I → (T ⟶ Y)), Sheets f t u := by
  obtain ⟨p,rfl⟩ := center_surjective x
  obtain ⟨T,-,t,_,z,hz,u,e,w⟩ := etale_split f p
  have := finite_lift f p
  refine ⟨T,t,‹_›,⟨_, (center_push z t).symm.trans (congrArg center hz)⟩,
    _, Fintype.ofFinite _, u, e, ?_⟩
  intro K _ _ a b h
  obtain ⟨i,hi⟩ := (w (.of a)).surjective ⟨b,h.symm⟩
  have key : a ≫ u i = b := congrArg Lift.hom hi
  exact ⟨i,key,fun _ hj => (w (.of a)).injective (Lift.ext (hj.trans key.symm))⟩

lemma sheets_geom (f : Y ⟶ X) [IsFinite f] [Etale f]
    {K : Type} [Field K] [IsAlgClosed K] (x : Sp K ⟶ X) :
    ∃ (I : Type) (_ : Fintype I) (u : I → (Sp K ⟶ Y)), Sheets f x u := by
  let p : X.GeomPt := .of x
  obtain ⟨T,t,_,h,I,_,u,s⟩ := sheets_local f p.center
  obtain ⟨l⟩ := (p.nonempty_lift_iff t).mpr h
  have H := s.comp l.hom
  rw [l.fac] at H
  exact ⟨I,‹_›,_,H⟩

/-- The lifted sheets are disjoint opens covering the pullback. -/
lemma Sheets.disjoint_cover [Etale f] (s : Sheets f t u)
    {g : U ⟶ T} {q : U ⟶ Y} (sq : IsPullback g q t f)
    (j : I → (T ⟶ U)) (hg : ∀ i, j i ≫ g = 𝟙 _) (hq : ∀ i, j i ≫ q = u i) :
    (∀ i, IsOpenImmersion (j i)) ∧
    (∀ x, ∃! i, x ∈ Set.range (j i)) := by
  have : Etale g := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have op (i) : IsOpenImmersion (j i) := Etale.isOpenImmersion_section g _ (hg i)
  refine ⟨op, fun x => ?_⟩
  obtain ⟨p,rfl⟩ := center_surjective x
  have h := s.full (p.hom ≫ g) (p.hom ≫ q) (by rw [Category.assoc,sq.w,Category.assoc])
  refine (existsUnique_congr fun i => ?_).mp h
  rw [← nonempty_lift_iff]
  constructor
  · intro hi
    refine ⟨⟨p.hom ≫ g, sq.hom_ext ?_ ?_⟩⟩
    · rw [Category.assoc, hg, Category.comp_id]
    · rw [Category.assoc,hq,hi]
  · rintro ⟨l⟩
    rw [← l.fac, Category.assoc _ _ g, hg, Category.comp_id, Category.assoc, hq]

lemma Sheets.coproduct [Etale f] (s : Sheets f t u)
    {g : U ⟶ T} {q : U ⟶ Y} (sq : IsPullback g q t f)
    (j : I → (T ⟶ U)) (hg : ∀ i, j i ≫ g = 𝟙 _) (hq : ∀ i, j i ≫ q = u i) :
    Nonempty (IsColimit (Cofan.mk U j)) := by
  obtain ⟨_, h⟩ := s.disjoint_cover sq j hg hq
  apply nonempty_isColimit_cofanMk_of
  · exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (h x).exists
  · exact fun _ _ ne _ a b x hx => (ne ((h x).unique (a hx) (b hx))).elim

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
