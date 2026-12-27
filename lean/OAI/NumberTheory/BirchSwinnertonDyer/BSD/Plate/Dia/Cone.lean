module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeView

/-!
# Mapping cones and pairs

`f.cone` for `f : D ⟶ᵈ E` has D's terms (with degrees increased by 1)
and E's terms; differential on D is minus D's differential plus f,
differential on E is E's differential.

We exhibit the standard cone as a `ConeView` and provide morphisms
`f.ι`, `f.π`, and the functoriality `Dia.coneMap`.

`Dia.pair u` is the cone of `Dia.ofHom u`. A small optimization
indexing and building cones is intended to make cochain evaluations
of pairs compute definitionally as fibers (not just up to isomorphism).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

namespace Index

variable {I₁ I₂ : Type} {d₁ : I₁ → ℤ} {d₂ : I₂ → ℤ}

@[instance_reducible] def Mode.cone (s : Mode d₁) (t : Mode d₂) :
    Mode (Sum.elim (fun i => d₁ i + 1) d₂) := by
  cases s with
  | unit =>
    cases t with
    | unit => exact .pair
    | pair | many => exact .many
  | pair | many => exact .many

@[instance_reducible] def cone (s t : Index) : Index where
  I := s.I ⊕ t.I
  deg := Sum.elim (fun i => s.deg i + 1) t.deg
  mode := s.mode.cone t.mode

@[instance_reducible] def Mode.isUnit : Mode d₁ → Bool
| .unit => true
| .pair => false
| .many => false

lemma Mode.deg_isUnit (s : Mode d₁) (h : s.isUnit = true) : ∀ i, d₁ i = 0 := by
  cases s <;> simp_all [isUnit]

end Index

variable {D E K L : Dia C} {k l m n : ℤ}
variable {D' E' K' D'' E'' K'' : Dia C}
  {f : D ⟶ᵈ E} {f' : D' ⟶ᵈ E'} {f'' : D'' ⟶ᵈ E''}

lemma δ_zero_of_unit (D : Dia C) (h : D.shape.mode.isUnit = true) : D.δ = 0 := by
  funext i
  refine (D.δ_deg i).eq_zero ?_
  intro a ha
  simp [D.shape.mode.deg_isUnit h] at ha

namespace Cone

open DMat

variable (f : D ⟶ᵈ E)

/-- Differential. If the source has singleton shape, skip its differential entirely
(for strict reduction on pairs). -/
@[instance_reducible] def δ : DMat (join D.X E.X) (join D.X E.X) :=
  elim (Bool.rec (-(D.δ.toLeft E.X) + f.mat.toRight D.X) (f.mat.toRight D.X)
      D.shape.mode.isUnit)
    (E.δ.toRight D.X)

lemma inl_δ :
    (sumBiprod D.X E.X).inl ≫ₘ δ f =
      -(D.δ ≫ₘ (sumBiprod D.X E.X).inl) + f.mat ≫ₘ (sumBiprod D.X E.X).inr := by
  rw [δ, inl_elim, toLeft_eq, toRight_eq]
  cases h : D.shape.mode.isUnit
  · rfl
  · simp [D.δ_zero_of_unit h]

lemma inr_δ :
    (sumBiprod D.X E.X).inr ≫ₘ δ f = E.δ ≫ₘ (sumBiprod D.X E.X).inr := by
  rw [δ, inr_elim, toRight_eq]

lemma inl_deg (D E : Dia C) :
    (sumBiprod D.X E.X).inl.Deg D.deg (D.shape.cone E.shape).deg (-1) := by
  apply Deg.inl
  intro i
  change D.deg i = D.deg i + 1 + -1
  omega

lemma inr_deg (D E : Dia C) :
    (sumBiprod D.X E.X).inr.Deg E.deg (D.shape.cone E.shape).deg 0 :=
  Deg.inr fun _ => (add_zero _).symm

lemma fst_deg (D E : Dia C) :
    (sumBiprod D.X E.X).fst.Deg (D.shape.cone E.shape).deg D.deg 1 :=
  Deg.fst fun _ => rfl

lemma snd_deg (D E : Dia C) :
    (sumBiprod D.X E.X).snd.Deg (D.shape.cone E.shape).deg E.deg 0 :=
  Deg.snd fun _ => (add_zero _).symm

end Cone

namespace Hom

variable (f : D ⟶ᵈ E)

@[instance_reducible] def cone : Dia C where
  shape := D.shape.cone E.shape
  X := DMat.join D.X E.X
  δ := Cone.δ f
  δ_deg := by
    apply (DMat.sumBiprod D.X E.X).deg_of_inl_inr (Cone.fst_deg D E) (Cone.snd_deg D E)
    · rw [Cone.inl_δ]
      exact (D.δ_deg.seq (Cone.inl_deg D E)).neg.add (f.deg.seq (Cone.inr_deg D E))
    · rw [Cone.inr_δ]
      exact E.δ_deg.seq (Cone.inr_deg D E)
  δδ := ConeView.square_zero f _ (Cone.inl_δ f) (Cone.inr_δ f)

@[instance_reducible] def view : ConeView f f.cone where
  toBiprod := DMat.sumBiprod D.X E.X
  inl_deg := Cone.inl_deg D E
  inr_deg := Cone.inr_deg D E
  fst_deg := Cone.fst_deg D E
  snd_deg := Cone.snd_deg D E
  inl_δ := Cone.inl_δ f
  inr_δ := Cone.inr_δ f

abbrev ι : E ⟶ᵈ f.cone := f.view.ι

abbrev π : f.cone.Hom D 1 := f.view.π

def mapConeIso (F : C ⥤ C') : (f.cone.map F).Iso (f.map F).cone :=
  (f.view.map F).iso (f.map F).view

end Hom

section Map

variable (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f')

lemma Cone.block_eq (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    DMat.block x.mat y.mat = (f.view.square f'.view x y sq).mat :=
  DMat.block_eq ..

/-- Canonical map between cones from a commuting square. We define it strictly blockwise. -/
@[instance_reducible] def coneMap (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    f.cone ⟶ᵈ f'.cone where
  mat := DMat.block x.mat y.mat
  deg := by rw [Cone.block_eq x y sq]; exact Hom.deg _
  closed := by rw [Cone.block_eq x y sq]; exact Hom.closed _

lemma coneMap_eq : coneMap x y sq = f.view.square f'.view x y sq :=
  Hom.ext (Cone.block_eq x y sq)

lemma ι_coneMap : f.ι ≫ᵈ coneMap x y sq = y ≫ᵈ f'.ι := by
  rw [coneMap_eq]; exact f.view.ι_square ..

lemma coneMap_π : f'.π.pre (coneMap x y sq) = f.π ≫ᵈ x := by
  rw [coneMap_eq]; exact f.view.square_π ..

lemma coneMap_id (f : D ⟶ᵈ E) :
    coneMap D.id E.id (f := f) (f' := f) (by simp) = f.cone.id := by
  rw [coneMap_eq, ConeView.square_id]

lemma coneMap_coneMap (x' : D' ⟶ᵈ D'') (y' : E' ⟶ᵈ E'') (sq' : f' ≫ᵈ y' = x' ≫ᵈ f'') :
    coneMap x y sq ≫ᵈ coneMap x' y' sq' =
      coneMap (x ≫ᵈ x') (y ≫ᵈ y') (by rw [← Hom.post_assoc, sq]; simp [sq']) := by
  simp only [coneMap_eq, ConeView.square_square]

end Map

section Pair

variable {X Y X' Y' X'' Y'' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'} {u'' : X'' ⟶ Y''}

/-- Relative pair diagram. -/
abbrev pair (u : X ⟶ Y) := (ofHom u).cone

abbrev pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') : pair u ⟶ᵈ pair u' :=
  coneMap (ofHom x) (ofHom y) (congrArg ofHom sq)

abbrev pairι (u : X ⟶ Y) : of Y ⟶ᵈ pair u := (ofHom u).ι
abbrev pairπ (u : X ⟶ Y) : (pair u).Hom (of X) 1 := (ofHom u).π

lemma pairMap_id (u : X ⟶ Y) :
    pairMap (𝟙 X) (𝟙 Y) (u := u) (u' := u) (by simp) = (pair u).id :=
  coneMap_id _

lemma pairMap_pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u')
    (x' : X' ⟶ X'') (y' : Y' ⟶ Y'') (sq' : u' ≫ y' = x' ≫ u'') :
    pairMap x y sq ≫ᵈ pairMap x' y' sq' =
      pairMap (x ≫ x') (y ≫ y') (by rw [← Category.assoc, sq]; simp [sq']) :=
  coneMap_coneMap ..

lemma pair_δ_left (u : X ⟶ Y) :
    (pair u).δ (.inl ()) = Word.single ⟨.inr (), u⟩ := rfl

lemma pair_δ_right (u : X ⟶ Y) : (pair u).δ (.inr ()) = 0 := rfl

lemma pairMap_left (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') :
    (pairMap x y sq).mat (.inl ()) = Word.single ⟨.inl (), x⟩ := rfl

lemma pairMap_right (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') :
    (pairMap x y sq).mat (.inr ()) = Word.single ⟨.inr (), y⟩ := rfl

end Pair
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
