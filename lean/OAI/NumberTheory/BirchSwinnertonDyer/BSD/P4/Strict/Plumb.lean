module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES

/-!
# Localization diagrams and ports

The localization diagram consists of a global complex with arrows to a
Betti complex and to one local complex for each finite puncture.

Its *ports* also include the derived complexes:
`D` (relative to Betti),
`P` (finite product over finite punctures),
`C` (relative to all, i.e., compact support).
We enumerate them to keep track of comparison maps uniformly. Similarly
we enumerate *moves*, the part of the long exact sequences in this API around the
strict calculation (including the connecting arrows).

Interaction with change of category, limits and comparisons is in
separate files.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

/-! Drawers retain the localization diagram only after aggregating
the finite places (useful e.g. for compression of that port). -/

/-- Underlying two-step localization diagram. -/
structure Drawers (A : Type*) [Category* A] [Abelian A] where
  G : CochainComplex A ℤ
  B : CochainComplex A ℤ
  P : CochainComplex A ℤ
  arch : G ⟶ B
  fin : G ⟶ P


namespace Drawers
variable {A : Type*} [Category* A] [Abelian A] (s : Drawers A)

abbrev D : CochainComplex A ℤ := mappingFiber s.arch
abbrev loc : s.D ⟶ s.P := mappingFiber.π _ ≫ s.fin
abbrev C : CochainComplex A ℤ := mappingFiber s.loc

abbrev BD (i j : ℤ) (h : i + 1 = j) :
    s.B.homology i ⟶ s.D.homology j := mappingFiber.δ' _ i j h
abbrev CD (i : ℤ) :
    s.C.homology i ⟶ s.D.homology i := homologyMap (mappingFiber.π _) i
abbrev DP (i : ℤ) :
    s.D.homology i ⟶ s.P.homology i := homologyMap s.loc i
abbrev PC (i j : ℤ) (h : i + 1 = j) :
    s.P.homology i ⟶ s.C.homology j := mappingFiber.δ' _ i j h

variable {P' : CochainComplex A ℤ} (q : s.P ⟶ P')

abbrev compress : Drawers A :=
  ⟨s.G, s.B, P', s.arch, s.fin ≫ q⟩

abbrev compressC : s.C ⟶ (s.compress q).C :=
  mappingFiber.map _ _ (𝟙 _) q (by simp [loc, compress])

instance [QuasiIso q] : QuasiIso (s.compressC q) :=
  mappingFiber.quasiIso_map ..

end Drawers

/-- Localization diagram, indexed over the finite punctures. -/
structure Plumb (ι : Type) (A : Type*) [Category* A] [Abelian A] where
  G : CochainComplex A ℤ
  B : CochainComplex A ℤ
  L : ι → CochainComplex A ℤ
  arch : G ⟶ B
  fin : ∀ v, G ⟶ L v

namespace Plumb

variable {ι : Type} {A : Type*} [Category* A] [Abelian A] {X Y Z : Plumb ι A}

/-- Morphism of localization diagrams. -/
structure Hom (X Y : Plumb ι A) where
  G : X.G ⟶ Y.G
  B : X.B ⟶ Y.B
  L : ∀ v, X.L v ⟶ Y.L v
  arch : G ≫ Y.arch = X.arch ≫ B
  fin (v : ι) : G ≫ Y.fin v = X.fin v ≫ L v

attribute [reassoc] Hom.arch Hom.fin

lemma Hom.ext {f g : Hom X Y} (hG : f.G = g.G) (hB : f.B = g.B)
    (hL : ∀ v, f.L v = g.L v) : f = g := by
  cases f; cases g; congr; exact funext hL


instance : Category (Plumb ι A) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, fun _ => 𝟙 _, by simp, by simp⟩
  comp f g :=
    { G := f.G ≫ g.G
      B := f.B ≫ g.B
      L := fun v => f.L v ≫ g.L v
      arch := by rw [Category.assoc, g.arch, f.arch_assoc]
      fin := by intro; rw [Category.assoc, g.fin, f.fin_assoc] }
  id_comp f := by apply Hom.ext <;> simp
  comp_id f := by apply Hom.ext <;> simp
  assoc f g h := by apply Hom.ext <;> simp

@[ext]
lemma hom_ext {f g : X ⟶ Y} (hG : f.G = g.G) (hB : f.B = g.B)
    (hL : ∀ v, f.L v = g.L v) : f = g :=
  Hom.ext hG hB hL

@[simp] lemma id_G (X : Plumb ι A) : (𝟙 X : X ⟶ X).G = 𝟙 _ := rfl
@[simp] lemma id_B (X : Plumb ι A) : (𝟙 X : X ⟶ X).B = 𝟙 _ := rfl
@[simp] lemma id_L (X : Plumb ι A) (v : ι) : (𝟙 X : X ⟶ X).L v = 𝟙 _ := rfl

@[simp] lemma comp_G (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).G = f.G ≫ g.G := rfl

@[simp] lemma comp_B (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).B = f.B ≫ g.B := rfl

@[simp] lemma comp_L (f : X ⟶ Y) (g : Y ⟶ Z) (v : ι) :
    (f ≫ g).L v = f.L v ≫ g.L v := rfl

variable [Finite ι]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev P (X : Plumb ι A) := ⨁ X.L

abbrev incl (X : Plumb ι A) (v : ι) : X.L v ⟶ X.P := biproduct.ι X.L v
abbrev proj (X : Plumb ι A) (v : ι) : X.P ⟶ X.L v := biproduct.π X.L v

abbrev tot (X : Plumb ι A) : Drawers A :=
  ⟨X.G, X.B, X.P, X.arch, biproduct.lift X.fin⟩

abbrev D (X : Plumb ι A) := mappingFiber X.arch

abbrev C (X : Plumb ι A) := X.tot.C

abbrev Hom.P (f : X ⟶ Y) : X.P ⟶ Y.P :=
  biproduct.map f.L

abbrev Hom.D (f : X ⟶ Y) : X.D ⟶ Y.D :=
  mappingFiber.map _ _ _ _ f.arch

@[reassoc]
lemma Hom.fin_tot (f : X ⟶ Y) :
    f.G ≫ Y.tot.fin = X.tot.fin ≫ f.P := by
  apply biproduct.hom_ext
  intro v
  simp only [tot, P, Category.assoc, biproduct.lift_π,
    biproduct.map_π, biproduct.lift_π_assoc, f.fin]

@[reassoc]
lemma Hom.loc (f : X ⟶ Y) :
    f.D ≫ Y.tot.loc = X.tot.loc ≫ f.P := by
  rw [Drawers.loc, Drawers.loc, mappingFiber.map_π_assoc, f.fin_tot, Category.assoc]

abbrev Hom.C (f : X ⟶ Y) : X.C ⟶ Y.C :=
  mappingFiber.map _ _ _ _ f.loc

@[simp] lemma id_P (X : Plumb ι A) : (𝟙 X : X ⟶ X).P = 𝟙 _ := by
  apply biproduct.hom_ext; intro; simp [Hom.P]


omit [Finite ι] in
@[simp] lemma id_D (X : Plumb ι A) : (𝟙 X : X ⟶ X).D = 𝟙 _ :=
  mappingFiber.map_id _

@[simp] lemma id_C (X : Plumb ι A) : (𝟙 X : X ⟶ X).C = 𝟙 _ := by
  simp [Hom.C]

@[simp] lemma comp_P (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).P = f.P ≫ g.P := by
  apply biproduct.hom_ext; intro; simp [Hom.P]

omit [Finite ι] in
@[simp] lemma comp_D (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).D = f.D ≫ g.D :=
  mappingFiber.map_comp ..

@[simp] lemma comp_C (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).C = f.C ≫ g.C := by
  simp [Hom.C, ← mappingFiber.map_comp]

inductive Port (ι : Type) where
  | G
  | B
  | L (v : ι)
  | D
  | P
  | C

/-- The complex at the selected port. -/
abbrev port (A : Type*) [Category* A] [Abelian A] :
    Port ι → Plumb ι A ⥤ CochainComplex A ℤ
  | .G => ⟨G, fun f => f.G, id_G, comp_G⟩
  | .B => ⟨B, fun f => f.B, id_B, comp_B⟩
  | .L v => ⟨fun X => X.L v, fun f => f.L v, fun _ => rfl, fun _ _ => rfl⟩
  | .D => ⟨D, fun f => f.D, id_D, comp_D⟩
  | .P => ⟨P, fun f => f.P, id_P, comp_P⟩
  | .C => ⟨C, fun f => f.C, id_C, comp_C⟩

abbrev portH (A : Type*) [Category* A] [Abelian A] (x : Port ι) (i : ℤ) :
    Plumb ι A ⥤ A :=
  port A x ⋙ homologyFunctor _ _ i

/-- The arrows between ports we need in compact comparison. -/
inductive Move : Port ι → ℤ → Port ι → ℤ → Type where
  | cd (i) : Move .C i .D i
  | dp (i) : Move .D i .P i
  | pc (i j) (h : i + 1 = j) : Move .P i .C j
  | bd (i j) (h : i + 1 = j) : Move .B i .D j
  | lp (v : ι) (i) : Move (.L v) i .P i

abbrev LP (X : Plumb ι A) (v : ι) (i : ℤ) :
    (X.L v).homology i ⟶ X.P.homology i := homologyMap (X.incl v) i

variable {x y : Port ι} {i j : ℤ}

abbrev Move.app (m : Move x i y j) (X : Plumb ι A) :
    ((port A x).obj X).homology i ⟶ ((port A y).obj X).homology j :=
  match m with
  | .cd i => X.tot.CD i
  | .dp i => X.tot.DP i
  | .pc i j h => X.tot.PC i j h
  | .bd i j h => X.tot.BD i j h
  | .lp v i => X.LP v i

@[reassoc]
lemma Move.naturality (m : Move x i y j) (f : X ⟶ Y) :
    homologyMap ((port A x).map f) i ≫ m.app Y =
      m.app X ≫ homologyMap ((port A y).map f) j := by
  cases m with
  | cd => exact mappingFiber.π_natural _ _ _ _ f.loc _
  | dp =>
    rw [← homologyMap_comp, ← homologyMap_comp, f.loc]
  | pc => exact mappingFiber.δ'_natural _ _ _ _ f.loc _ _ _
  | bd => exact mappingFiber.δ'_natural _ _ _ _ f.arch _ _ _
  | lp =>
    rw [← homologyMap_comp, ← homologyMap_comp, biproduct.ι_map]

abbrev Move.nat (m : Move x i y j) : portH A x i ⟶ portH A y j where
  app X := m.app X
  naturality _ _ f := m.naturality f

abbrev Port.Range (x : Port ι) (i : ℤ) : Prop :=
  match x with
  | .G => False
  | .C => True
  | _ => i ≤ 1

omit [Finite ι] in
lemma Port.Range.mono (hi : x.Range i) (hji : j ≤ i) : x.Range j := by
  cases x
  · exact hi
  case C => exact hi
  all_goals exact le_trans hji hi

end Plumb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
