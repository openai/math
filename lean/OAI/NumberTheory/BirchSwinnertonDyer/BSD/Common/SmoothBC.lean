module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density

/-!
# The Néron mapping property through smooth base change
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Function

section

open Sch Limits AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Sch R}
    (m : X.Model) (n : Y.Model)

lemma bijective_modelHom : Bijective (modelHom m n) :=
  ((Iso.homCongr (modelIso m) (modelIso n)).trans
    (Functor.FullyFaithful.ofFullyFaithful (fromOver R)).homEquiv.symm).bijective

set_option backward.isDefEq.respectTransparency false in
lemma modelHom_bc (u : X ⟶ Y) (a : R →+* S) :
    modelHom (X := X.bc a) (Y := Y.bc a) (m.bc a) (n.bc a) (u.bc a) =
    (Over.pullback (spMap a)).map (modelHom m n u) := by
  apply modelHom_ext (X := X.bc a) (m.bc a)
  intro T _ f x
  refine (modelHom_app _ _ (u.bc a) f x).trans ?_
  change spPullEquiv n.obj a f (n.equiv _ (u.app (f.comp a) x)) =
    spPullEquiv m.obj a f (m.equiv _ x) ≫ _
  rw [← modelHom_app m n]
  ext1
  simp only [spPullEquiv, Equiv.coe_fn_mk, Over.homMk_left, Over.comp_left,
    Over.pullback_map_left]
  exact pullback.hom_ext (by simp) (by simp)

lemma bijective_bc_iff (a : R →+* S) :
    Bijective (fun u : X ⟶ Y => u.bc a) ↔
    Bijective (fun u : m.obj ⟶ n.obj => (Over.pullback (spMap a)).map u) := by
  refine ((bijective_modelHom (X := X.bc a) (Y := Y.bc a) (m.bc a) (n.bc a)).of_comp_iff' _).symm.trans ?_
  refine Iff.trans ?_ ((bijective_modelHom m n).of_comp_iff _)
  exact iff_of_eq (congrArg Bijective (funext fun u => modelHom_bc m n u a))

end

namespace SmoothBC

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

private lemma bijective_map_iff (adj : F ⊣ G) (X Y : D) :
    Bijective (fun u : X ⟶ Y => G.map u) ↔
      Bijective (fun u : X ⟶ Y => adj.counit.app X ≫ u) := by
  refine ((adj.homEquiv _ _).symm.bijective.of_comp_iff' _).symm.trans ?_
  apply iff_of_eq
  apply congrArg Bijective
  funext u
  simp only [comp_apply, Adjunction.homEquiv_counit]
  exact adj.counit.naturality u

private lemma bijective_precomp_iff (adj : F ⊣ G) {X X' : C} (p : X' ⟶ X) (Y : D) :
    Bijective (fun u : X ⟶ G.obj Y => p ≫ u) ↔
      Bijective (fun u : F.obj X ⟶ Y => F.map p ≫ u) := by
  refine ((adj.homEquiv _ _).bijective.of_comp_iff _).symm.trans ?_
  refine Iff.trans ?_ ((adj.homEquiv _ _).bijective.of_comp_iff' _)
  exact iff_of_eq (congrArg Bijective
    (funext fun u => (adj.homEquiv_naturality_left p u).symm))

end Adjunction

open Limits
variable {C : Type*} [Category* C] [HasPullbacks C] {A B U V : C}

private def fst (i : U ⟶ A) (X : Over A) :
    (Over.map i).obj ((Over.pullback i).obj X) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

private lemma bijective_pullback_iff (i : U ⟶ A) (X Y : Over A) :
    Bijective (fun u : X ⟶ Y => (Over.pullback i).map u) ↔
      Bijective (fun u : X ⟶ Y => fst i X ≫ u) := by
  have h := bijective_map_iff (Over.mapPullbackAdj i) X Y
  rw [Over.mapPullbackAdj_counit_app] at h
  exact h

private lemma bijective_precomp {i : U ⟶ A} {X Y Z : Over A} {p : Z ⟶ X}
    {q : Z.left ⟶ U} (hp : IsPullback p.left q X.hom i)
    (h : Bijective (fun u : X ⟶ Y => (Over.pullback i).map u)) :
    Bijective (fun u : X ⟶ Y => p ≫ u) := by
  let r := fst i X
  let e : Z ≅ (Over.map i).obj ((Over.pullback i).obj X) :=
    Over.isoMk hp.isoPullback (by
      change hp.isoPullback.hom ≫ pullback.snd _ _ ≫ i = _
      rw [← pullback.condition, ← Category.assoc, hp.isoPullback_hom_fst, Over.w])
  have w : e.hom ≫ r = p := by
    ext1
    exact hp.isoPullback_hom_fst
  rw [← w]
  simp only [Category.assoc]
  exact e.symm.homFromEquiv.bijective.comp
    ((bijective_pullback_iff i X Y).mp h)

lemma base_change {i : U ⟶ A} {j : V ⟶ B} {f : B ⟶ A} {g : V ⟶ U}
    (sq : IsPullback j g f i) {X : Over B} {Y : Over A}
    (h : Bijective (fun u : (Over.map f).obj X ⟶ Y => (Over.pullback i).map u)) :
    Bijective (fun u : X ⟶ (Over.pullback f).obj Y => (Over.pullback j).map u) := by
  rw [bijective_pullback_iff j, bijective_precomp_iff (Over.mapPullbackAdj f)]
  exact bijective_precomp ((IsPullback.of_hasPullback X.hom j).paste_vert sq) h

end SmoothBC

open AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S]
variable {K L : Type} [Field K] [Field L] [Algebra R K] [Algebra S L]

/-- Stability along a smooth base change such that the generic square is Cartesian. -/
lemma GroupModel.IsNeron.bc_smooth {G : GS K} {M : GroupModel R G} (h : M.IsNeron)
    (f : R →+* S) (g : K →+* L) (w : (algebraMap S L).comp f = g.comp (algebraMap R K))
    (sq : IsPullback (spMap (algebraMap S L)) (spMap g) (spMap f) (spMap (algebraMap R K)))
    (hf : Smooth (spMap f)) : (M.bc f g w).IsNeron where
  smooth := letI := h.smooth; inferInstanceAs (M.scheme.bc f).IsSmooth
  separated := letI := h.separated; inferInstanceAs (M.scheme.bc f).Separated
  iso := letI := h.iso; M.bc_generic_isIso ..
  ump X hx := by
    obtain ⟨x, hx⟩ := hx
    refine (bijective_bc_iff (Y := M.scheme.space.bc f)
      x (M.scheme.model.bc f) _).mpr ?_
    apply SmoothBC.base_change sq (Y := M.scheme.model.obj)
    let Z := (Over.map (spMap f)).obj x.obj
    let z : (Sch.ofOver Z).Model := ⟨Z, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩
    have hz : Smooth z.obj.hom := inferInstanceAs <| Smooth (x.obj.hom ≫ spMap f)
    exact (bijective_bc_iff z M.scheme.model _).mp (h.ump _ ⟨z, hz⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
