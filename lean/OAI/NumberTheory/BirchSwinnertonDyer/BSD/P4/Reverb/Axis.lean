module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb

open _root_.CategoryTheory CategoryTheory Limits Opposite Strict Plumb

variable {ι : Type} {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]

/-- Precision tower with epic transitions and limiting cone. -/
structure Converges {Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} (t : Cone Y) : Prop where
  limit : Nonempty (IsLimit t)
  epi (n : ℕ) : Epi (Y.map (homOfLE (Nat.le_succ n)).op)

/-- Convergence at the nodes suffices for compact Reverb. -/
structure PlumbConverges [Finite ι] {Y : ℕᵒᵖ ⥤ Plumb ι A} (t : Cone Y) : Prop where
  G : Converges ((port A .G).mapCone t)
  B : Converges ((port A .B).mapCone t)
  L (v : ι) : Converges ((port A (.L v)).mapCone t)

/-- Localization data on axis towers. -/
structure Score (ι : Type) (D : Type*) [Category* D] [Abelian D] where
  G : ℕᵒᵖ ⥤ CochainComplex D ℤ
  B : ℕᵒᵖ ⥤ CochainComplex D ℤ
  L : ι → ℕᵒᵖ ⥤ CochainComplex D ℤ
  arch : G ⟶ B
  fin : ∀ v, G ⟶ L v

/-- Maps of localization towers. -/
structure Score.Map (F F' : Score ι D) where
  G : F.G ⟶ F'.G
  B : F.B ⟶ F'.B
  L : ∀ v, F.L v ⟶ F'.L v
  arch : G ≫ F'.arch = F.arch ≫ B
  fin (v) : G ≫ F'.fin v = F.fin v ≫ L v

variable (y : A ⥤ D) [y.Additive] [HasLimitsOfShape ℕᵒᵖ D]

/-- Comparison from the formal axis tower. -/
structure Axis (F : ℕᵒᵖ ⥤ CochainComplex D ℤ) (Y : CochainComplex A ℤ) where
  hom : limit F ⟶ (y.mapHomologicalComplex _).obj Y
  quasi : QuasiIso hom

attribute [instance] Axis.quasi

/-- Axis compatibility for one comparison square. -/
def Axis.Square {y : A ⥤ D} [y.Additive] {F F' Y Y'}
    (a : Axis y F Y) (a' : Axis y F' Y') (f : F ⟶ F') (g : Y ⟶ Y') : Prop :=
  limMap f ≫ a'.hom = a.hom ≫ (y.mapHomologicalComplex _).map g

/-- Axis data compatible with localization. -/
structure Axes (F : Score ι D) (Y : Plumb ι A) where
  G : Axis y F.G Y.G
  B : Axis y F.B Y.B
  L : ∀ v, Axis y (F.L v) (Y.L v)
  arch : G.Square B F.arch Y.arch
  fin (v) : G.Square (L v) (F.fin v) (Y.fin v)

variable {y}

/-- Axis compatibility on each node. -/
structure Axes.Square {F F' : Score ι D} {Y Y'}
    (a : Axes y F Y) (a' : Axes y F' Y') (f : F.Map F') (g : Y ⟶ Y') : Prop where
  G : a.G.Square a'.G f.G g.G
  B : a.B.Square a'.B f.B g.B
  L (v) : (a.L v).Square (a'.L v) (f.L v) (g.L v)

namespace Axis

variable {F F' F'' K K' : ℕᵒᵖ ⥤ CochainComplex D ℤ} {Y Y' Y'' Z Z' : CochainComplex A ℤ}

lemma square_id (a : Axis y F Y) : a.Square a (𝟙 _) (𝟙 _) := by
  unfold Square
  rw [show limMap (𝟙 F) = 𝟙 _ from lim.map_id F, Category.id_comp,
    (y.mapHomologicalComplex _).map_id, Category.comp_id]

variable {a : Axis y F Y} {a' : Axis y F' Y'} {a'' : Axis y F'' Y''}
variable {f : F ⟶ F'} {g : Y ⟶ Y'} {f' : F' ⟶ F''} {g' : Y' ⟶ Y''}

@[reassoc]
lemma Square.comm (h : a.Square a' f g) :
    limMap f ≫ a'.hom = a.hom ≫ (y.mapHomologicalComplex _).map g := h

lemma Square.comp (h : a.Square a' f g) (h' : a'.Square a'' f' g') :
    a.Square a'' (f ≫ f') (g ≫ g') := by
  unfold Square
  rw [show limMap (f ≫ f') = limMap f ≫ limMap f' from lim.map_comp f f',
    Category.assoc, h'.comm, ← Category.assoc, h.comm, Category.assoc, Functor.map_comp]

/-- Change target by isomorphism. -/
def post (a : Axis y F Y) (b : Y ⟶ Z) [IsIso b] : Axis y F Z where
  hom := a.hom ≫ (y.mapHomologicalComplex _).map b
  quasi := by infer_instance

/-- Change source by isomorphism. -/
def pre (a : Axis y F Y) (c : K ⟶ F) [IsIso c] : Axis y K Y where
  hom := limMap c ≫ a.hom
  quasi := by infer_instance

lemma Square.post (h : a.Square a' f g) (b : Y ⟶ Z) (b' : Y' ⟶ Z')
    [IsIso b] [IsIso b'] (d : Z ⟶ Z') (w : g ≫ b' = b ≫ d) :
    (a.post b).Square (a'.post b') f d := by
  dsimp only [Square, Axis.post]
  rw [← Category.assoc, h.comm, Category.assoc, Category.assoc, ← Functor.map_comp,
    w, Functor.map_comp]

lemma Square.pre (h : a.Square a' f g) (c : K ⟶ F) (c' : K' ⟶ F')
    [IsIso c] [IsIso c'] (d : K ⟶ K') (w : d ≫ c' = c ≫ f) :
    (a.pre c).Square (a'.pre c') d g := by
  dsimp only [Square, Axis.pre]
  have e : limMap d ≫ limMap c' = limMap c ≫ limMap f :=
    (lim.map_comp _ _).symm.trans ((congrArg lim.map w).trans (lim.map_comp _ _))
  rw [← Category.assoc, e, Category.assoc, h.comm, Category.assoc]

end Axis

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb
