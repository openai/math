module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Vessel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Pearl
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay

/-!
The realization of Y is a bead colimit over the unary presentation upstairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context Quay
variable {k G : Type} [Field k] [Group G]
variable {C : Type 2} [Category.{1} C] {F : Frame k G}

namespace Tower

variable [Quay F]
variable {p : F.site.Sh ⥤ C} (S : Tower p)

abbrev bead (X) : S.obj ((plant F).obj X) ⟶ leg p false :=
  S.legPt false (𝟙 _)

lemma natural {X Y} (f : X ⟶ Y) :
    S.map ((plant F).map f) ≫ S.bead Y =
      S.bead X ≫ action p false ((deck F).tag f) := by
  rw [bead,bead,S.leg_res,S.leg_shift,plant_subst,Category.comp_id,Category.id_comp]

abbrev up := (deck F).incl.comp (plant F)

lemma natural_up {X Y} (f : X ⟶ Y) :
    S.map (up.map f) ≫ S.bead ((deck F).incl.obj Y) = S.bead ((deck F).incl.obj X) := by
  change S.map ((plant F).map ((deck F).incl.map f)) ≫ _ = _
  rw [S.natural]
  simp

variable {X Y : F.site.Test}

/-- Arrow representing a label. -/
def sing (s : F.idx X ⟶ free G 1) : X ⟶ up.obj (F.evalObj X s) :=
  F.arr s (𝟙 _)

lemma leg_sing (s : F.idx X ⟶ free G 1) :
    S.map (sing s) ≫ S.bead ((deck F).incl.obj (F.evalObj X s)) = S.legPt false s := by
  exact (S.leg_res false (sing s) (𝟙 _)).trans (congrArg _ (Category.comp_id s))

lemma sing_factor {A : (unarySite F).Test} (f : X ⟶ up.obj A)
    (s : F.idx X ⟶ free G 1) (hs : F.subst f = s) :
    ∃ b, sing s ≫ up.map b = f := by
  obtain ⟨a,rfl⟩ := F.exists_arr f hs
  refine ⟨a,?_⟩
  exact (F.arr_comp_fiberMap (unary _) (unary _) (𝟙 _) a).trans
    (congrArg _ (Category.id_comp a))

variable {W : C}

lemma bead_desc (t : ∀ X : (unarySite F).Test, S.obj (up.obj X) ⟶ W)
    (ht : ∀ {X Y} (f : X ⟶ Y), S.map (up.map f) ≫ t Y = t X) :
    ∃ g : leg p false ⟶ W, ∀ X, S.bead ((deck F).incl.obj X) ≫ g = t X := by
  have factor {X A} (f : X ⟶ up.obj A) s (hs : F.subst f = s) :
      S.map f ≫ t A = S.map (sing s) ≫ t _ := by
    obtain ⟨b,hb⟩ := sing_factor f s hs
    rw [← hb, S.map_comp, Category.assoc, ht]
  obtain ⟨g,h⟩ := S.leg_desc (fun _ s => S.map (sing s) ≫ t _) (by
    intro X Y f s
    rw [← Category.assoc, ← S.map_comp]
    exact factor _ _ rfl)
  refine ⟨g,fun X => ?_⟩
  erw [bead,h, ← factor (𝟙 (up.obj X)) _ rfl, S.map_id,Category.id_comp]

/-- Y realizes the pearl of unary labels. -/
abbrev pearl : Pearl S.toScene (plant F) (action p false) where
  bead := S.bead
  natural := S.natural
  collect := {
    natural := S.natural_up
    ext := by
      intro W f g h
      refine S.leg_ext false (fun X s => ?_)
      erw [← S.leg_sing,Category.assoc,Category.assoc]
      exact congrArg _ (h _)
    desc := S.bead_desc
  }

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
