module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.JoinEval

/-!
# Coherent splitting from station geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u'} [Category.{v'} D]

/-- Invertibility criterion on all large joins from a fixed source. -/
def LargeIso (A : Sample p) (ℓ : ℝ) (bw : ι → ℝ) (d : ℤ)
    (U : CochainComplex C ℤ ⥤ D) (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃B⦄ (j : Join A B), j.Large ℓ bw → ∃ R : j.View X, IsIso (U.map (R.source d))

namespace Station

variable {A B B' : Sample b.Valid} {ℓ : ℝ} {bw : ι → ℝ}
variable {d : ℤ} {U : CochainComplex C ℤ ⥤ D} {X Y : Subtype b.Valid ⥤ C}
variable (σ : Station A ℓ bw) (x : LargeIso A ℓ bw d U X)
variable {j : Join A B} {j' : Join A B'}

/-- Preferred view, dependent on arbitrary choices. -/
def view (x : LargeIso A ℓ bw d U X) (B) : (σ.choice B).View X :=
  (x _ (σ.large (σ.likes_choice B))).choose

lemma iso (B) : IsIso (U.map ((σ.view x B).source d)) :=
  (x _ (σ.large (σ.likes_choice B))).choose_spec

/-- The chosen transfer. -/
def transfer (x : LargeIso A ℓ bw d U X) (B : Sample b.Valid) :
    U.obj ((A.cochain d).obj X) ⟶ U.obj ((B.cochain d).obj X) :=
  (σ.view x B).transfer d U (σ.iso x B)


lemma transfer_of_likes (hj : σ.likes j) (S : j.View X)
    (z : IsIso (U.map (S.source d))) :
    σ.transfer x B = S.transfer d U z := by
  obtain ⟨k,l,f,g⟩ := σ.compare (σ.likes_choice B) hj
  obtain ⟨R,h⟩ := x k l
  exact (R.transfer_agree d U h _ f (σ.iso x B)).symm.trans
    (R.transfer_agree d U h S g z)

/-- Square identity on any view admitting a comparison to a preferred one.
No invertibility needed on this view. -/
lemma transfer_naturality_of_like (hj : σ.likes j')
    (R : j.View X) (g : j.Arrow j') :
    U.map (R.source d) ≫ σ.transfer x B' =
      U.map (R.target d) ≫ (Sample.tower d X ⋙ U).map
        (homOfLE (Sample.ofArrow g.target)) := by
  obtain ⟨S,z⟩ := x _ (σ.large hj)
  have e := R.res_source d S g
  erw [show homOfLE (Sample.ofArrow g.source) = 𝟙 _ from rfl, (Sample.tower d X).map_id,
    Category.comp_id] at e
  rw [σ.transfer_of_likes x hj S z, ← e, U.map_comp, Category.assoc,
    S.source_transfer, ← U.map_comp, R.res_target]
  exact U.map_comp ..


lemma transfer_of_arrow {j' : Join A B} (hj : σ.likes j')
    (R : j.View X) (g : j.Arrow j') :
    U.map (R.source d) ≫ σ.transfer x B = U.map (R.target d) := by
  erw [σ.transfer_naturality_of_like x hj R g,
    show homOfLE (Sample.ofArrow g.target) = 𝟙 _ from rfl,
    (Sample.tower d X ⋙ U).map_id, Category.comp_id]

lemma naturality (f : B ⟶ B') :
    σ.transfer x B ≫ (Sample.tower d X ⋙ U).map f = σ.transfer x B' := by
  obtain ⟨s,t,k,ps,pt,l,a,c⟩ := σ.bridge f.le
  obtain ⟨R,h⟩ := x k l
  erw [← cancel_epi (U.map (R.source d)), ← Category.assoc,
    σ.transfer_of_arrow x ps R a, σ.transfer_naturality_of_like x pt R c]
  rfl

/-- Splitting from join transfers. -/
def split (x : LargeIso A ℓ bw d U X) :
    Splitting (Sample.tower d X ⋙ U) A where
  run := σ.transfer x
  naturality := σ.naturality x
  localIntertwines B := (σ.view x B).localIntertwines d U _
    ((σ.view x B).source_transfer d U (σ.iso x B))


lemma split_compute {j' : Join A B} (hj : σ.likes j')
    (R : j.View X) (g : j.Arrow j')
    (f : U.obj ((A.cochain d).obj X) ⟶ U.obj (R.cochain d))
    (e : f ≫ U.map (R.source d) = 𝟙 _) :
    (σ.split x).run B = f ≫ U.map (R.target d) := by
  erw [← σ.transfer_of_arrow x hj R g, ← Category.assoc,e,Category.id_comp]
  rfl

lemma split_map (y : LargeIso A ℓ bw d U Y) (η : X ⟶ Y) (B) :
    (σ.split x).run B ≫ U.map ((B.cochain d).map η) =
      U.map ((A.cochain d).map η) ≫ (σ.split y).run B :=
  (σ.view x B).transfer_map d U (σ.iso x B) (σ.view y B) η (σ.iso y B)

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
