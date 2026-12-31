module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckMap

/-!
Transfer simple connectivity along dense views, density on action quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Opposite TopologicalSpace

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}
variable {e : Retag k l} {G : Type} [Group G]

lemma simpleView [IsSite D] [IsSite E] (F : View e D E) [IsDenseView F]
    (h : SimpleSite D) : SimpleSite E where
  constant {M} _ _ s nat := by
    obtain ⟨m,hm,un⟩ := h.constant (fun X => s (F.obj X)) (by
      intro X Y f x
      simpa only [View.locMap_map] using nat (F.map f) x)
    refine ⟨m,fun Y => ?_,fun _ hn => un _ (fun X => hn (F.obj X))⟩
    show ∀ y, s Y y = (ContinuousMap.const Y.base.space m) y
    exact ContinuousMap.ext_iff.mp (F.map_ext (fun f => ContinuousMap.ext
      (fun x => (nat f x).trans (hm _ _))))
  section_exists {H} _ _ _ _ P := by
    let Q : Torsor D H :=
      { presheaf := F.functor.op ⋙ P.presheaf
        isSheaf := F.isSheaf P.isSheaf
        act := P.act
        act_one := P.act_one
        act_mul := P.act_mul
        natural := fun f p g => by
          have := P.natural (F.map f) p g
          rw [F.locMap_map] at this
          exact this
        regular := P.regular
        inhabit := fun _ => F.comapLocally (P.inhabit _) }
    obtain ⟨s,n⟩ := h.section_exists Q
    obtain ⟨u,_⟩ := (F.sections_bijective _ P.isSheaf).2 ⟨fun X => s _,fun f => n f.unop⟩
    exact ⟨fun X => u.val _,fun f => u.property f.op⟩

variable {S : Deck D G} {T : Deck E G} {F : View e D E}

/-- Compatible view on action quotients. -/
structure Mate (S : Deck D G) (T : Deck E G) (F : View e D E) where
  m {X Y} (f : S.incl.obj X ⟶ S.incl.obj Y) :
    T.incl.obj (F.obj X) ⟶ T.incl.obj (F.obj Y)
  comp {X Y Z} (f : S.incl.obj X ⟶ S.incl.obj Y) (g : S.incl.obj Y ⟶ S.incl.obj Z) :
    m (f ≫ g) = m f ≫ m g
  incl {X Y} (f : X ⟶ Y) : m (S.incl.map f) = T.incl.map (F.map f)
  base {X Y} (f : S.incl.obj X ⟶ S.incl.obj Y) :
    baseMap (m f) = e.functor.map (baseMap f)
  tag {X Y} (f : S.incl.obj X ⟶ S.incl.obj Y) : T.tag (m f) = S.tag f

namespace Mate

variable (M : Mate S T F)

abbrev view : View e S.quot T.quot where
  data X := F.data (S.up X)
  map' {X Y} f := M.m (X := S.up X) (Y := S.up Y) f
  id' X := by simpa using! M.incl (𝟙 (S.up X))
  comp' {X Y Z} := M.comp (X := S.up X) (Y := S.up Y) (Z := S.up Z)
  base' {X Y} := M.base (X := S.up X) (Y := S.up Y)

lemma vflat [IsSiteView F] {X Y} (f : S.incl.obj X ⟶ S.incl.obj Y)
    (h : VFlat f) : VFlat (M.m f) := by
  generalize ht : S.tag f = t
  obtain ⟨g,rfl⟩ := S.factor _ _ ht

  have : IsIso (M.m (S.shift t X)) := by
    change IsIso (M.view.functor.map (S.shift t X))
    infer_instance
  rw [M.comp,M.incl]
  refine VFlat.comp ⟨Cartesian.of_iso _,?_⟩ ((F.vflat ⟨S.cartesian_of_incl ?_,
    by simpa using h.flat⟩).map _)
  · rw [M.base,S.base_shift,e.functor.map_id]
    exact IsFlatMap.id _
  · rw [← IsIso.inv_hom_id_assoc (S.shift t X) (S.incl.map g)]
    exact (Cartesian.of_iso _).comp h.cartesian

variable [IsDenseView F] [IsSite D]

lemma full {X Y} (f : T.incl.obj (F.obj X) ⟶ T.incl.obj (F.obj Y)) :
    Locally (S.incl.obj X) (fun W g => ∃ h : W ⟶ S.incl.obj Y,
      M.view.map h = M.view.map g ≫ f) := by
  let b := S.shift (T.tag f)⁻¹ Y
  let a := T.ofTag (f ≫ M.m b) (by simp [M.tag,b])
  refine (IsDenseView.full (F := F) a).map S.incl ?_
  rintro Z p ⟨h,hh⟩ W q
  refine ⟨q ≫ S.incl.map h ≫ inv b,?_⟩
  erw [M.view.map_comp,M.view.map_comp q (S.incl.map p),Category.assoc]
  congr 1
  have : IsIso (M.m b) := by
    change IsIso (M.view.functor.map b)
    infer_instance
  change M.m (S.incl.map h ≫ inv b) = M.m (S.incl.map p) ≫ f
  rw [← cancel_mono (M.m b), ← M.comp,Category.assoc,IsIso.inv_hom_id,
      Category.comp_id, M.incl,M.incl,hh,T.incl.map_comp,Category.assoc]
  rw [show T.incl.map a = _ from T.incl_ofTag ..]

lemma faithful {X Y} (f g : S.incl.obj X ⟶ S.incl.obj Y) (h : M.m f = M.m g) :
    Locally (S.incl.obj X) (fun _ p => p ≫ f = p ≫ g) := by
  let b := S.shift (S.tag f)⁻¹ Y
  have t : S.tag g = S.tag f := by rw [← M.tag,h.symm,M.tag]
  let f' := S.ofTag (f ≫ b) (by simp [b])
  let g' := S.ofTag (g ≫ b) (by simp [b,t])
  have hh : F.map f' = F.map g' := T.incl_injective (by
    rw [← M.incl, ← M.incl,S.incl_ofTag,S.incl_ofTag,M.comp,M.comp,h])
  refine (IsDenseView.faithful _ _ hh).map S.incl ?_
  intro Z p hp W q
  rw [← cancel_mono b]
  simp only [Category.assoc]
  rw [← show S.incl.map f' = _ from S.incl_ofTag ..,
      ← show S.incl.map g' = _ from S.incl_ofTag ..,
      ← S.incl.map_comp, ← S.incl.map_comp,hp]

instance [IsSite E] : IsDenseView M.view where
  vflat {X Y _} := M.vflat (X := S.up X) (Y := S.up Y) _
  full {X Y} := M.full (X := S.up X) (Y := S.up Y)
  faithful {X Y} := M.faithful (X := S.up X) (Y := S.up Y)
  cover Y := by
    refine (F.hit (T.up Y)).map T.incl ?_
    rintro Z _ ⟨X,a,b,rfl⟩ W q
    exact ⟨S.incl.obj X,q ≫ T.incl.map a,T.incl.map b,
           by erw [Category.assoc,T.incl.map_comp]; rfl⟩

end Mate
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
