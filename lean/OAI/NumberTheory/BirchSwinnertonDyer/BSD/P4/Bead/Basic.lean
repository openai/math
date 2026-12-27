module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.FamilyImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log _root_.CategoryTheory CategoryTheory

/-- Family at specification `s`, in integral VP with bead support. -/
public noncomputable def family (C : Context) (s : Spec) : Family C s := by
  exact FamilyImpl.family C s

@[expose] public noncomputable section

variable {C : Context} (B : Bead C)

abbrev familyOf := family C B.toSpec

/-- Evaluate at the bead's axis. -/
abbrev peek : Hub C ⥤ Raw C.R.A := VP.eval B.x

/-- Integral projective of a coefficient word restricted to the
leg with multiplicity `τ`, background leg twist `L`. -/
@[instance_reducible]
def word (w : Wrd Unit) (τ : ℕ := 1) (L : Leg := 0) : Raw C.R.A :=
  B.peek.obj (B.familyOf.word w τ L)

/-- Scalar. -/
abbrev S (τ : ℕ := 1) := B.word 1 τ

/-- Upper cutoff with primary. -/
abbrev D (V : Primary) (τ : ℕ := 1) := B.word (plus V B.hi) τ

/-- Lower cutoff. -/
abbrev L (V : Primary) (τ : ℕ := 1) := B.word (plus V B.lo) τ

/-- Negative letter, upper. -/
abbrev N (V : Primary) (τ : ℕ := 1) := B.word (minus V B.hi) τ

/-- Transition from lower to upper cutoff. -/
def asc (V : Primary) (τ : ℕ := 1) : B.L V τ ⟶ B.D V τ :=
  B.peek.map (B.familyOf.asc V τ)

/-- Geometric coefficient map. -/
def pmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (c : ℝ) (τ : ℕ := 1) :
    B.word (plus V c) τ ⟶ B.word (plus W c) τ :=
  B.peek.map (B.familyOf.pmap V W f c τ)

abbrev dmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (τ : ℕ := 1) :
    B.D V τ ⟶ B.D W τ := B.pmap V W f B.hi τ
abbrev lmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (τ : ℕ := 1) :
    B.L V τ ⟶ B.L W τ := B.pmap V W f B.lo τ

lemma pmap_comp (V W X : Primary) (f : Coeff.GeoMap V.obj W.obj)
    (g : Coeff.GeoMap W.obj X.obj) (c τ) :
    B.pmap V X (g.comp f) c τ = B.pmap V W f c τ ≫ B.pmap W X g c τ := by
  unfold pmap; rw [B.familyOf.pmap_comp, B.peek.map_comp]

lemma pmap_id (V c τ) : B.pmap V V (.id _) c τ = 𝟙 _ := by
  unfold pmap; rw [B.familyOf.pmap_id, B.peek.map_id]
  rfl

lemma pmap_add (V W : Primary) (f g : Coeff.GeoMap V.obj W.obj) (c τ) :
    B.pmap V W (f+g) c τ = B.pmap V W f c τ + B.pmap V W g c τ := by
  unfold pmap; rw [B.familyOf.pmap_add, B.peek.map_add]

lemma pmap_exact {V W X : Primary} (f : V ⟶ W) (g : W ⟶ X)
    (h : Coeff.Designated f.hom g.hom) (c τ) :
    PairExact (B.pmap V W f.hom.geo c τ) (B.pmap W X g.hom.geo c τ) :=
  (B.familyOf.pmap_exact f g h c τ).map B.peek

lemma asc_naturality (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (τ) :
    B.lmap V W f τ ≫ B.asc W τ = B.asc V τ ≫ B.dmap V W f τ := by
  unfold lmap dmap pmap asc
  rw [← B.peek.map_comp, ← B.peek.map_comp, B.familyOf.naturality]

def punit (c : ℝ) (τ : ℕ := 1) : B.word (plus .unit c) τ ≅ B.S τ :=
  B.peek.mapIso (B.familyOf.punit c τ)

abbrev Dunit (τ : ℕ := 1) : B.D .unit τ ≅ B.S τ := B.punit B.hi τ
abbrev Lunit (τ : ℕ := 1) : B.L .unit τ ≅ B.S τ := B.punit B.lo τ

lemma asc_unit (τ) : B.asc .unit τ ≫ (B.Dunit τ).hom = (B.Lunit τ).hom := by
  unfold asc Dunit Lunit punit
  simp only [Functor.mapIso_hom, ← B.peek.map_comp, B.familyOf.asc_unit]

/-- Flag step: the image of cutoff transition at simplicity. -/
@[instance_reducible] def F (V : Primary) := B.peek.obj (B.familyOf.F V)

/-- Lie quotient at simplicity. -/
@[instance_reducible] def J (V : Primary) := B.peek.obj (B.familyOf.J V)

section Flag
variable (V : Primary)

def incF : B.F V ⟶ B.D V := B.peek.map (B.familyOf.incF V)
def incJ : B.J V ⟶ B.D V := B.peek.map (B.familyOf.incJ V)
def projF : B.D V ⟶ B.F V := B.peek.map (B.familyOf.projF V)
def projJ : B.D V ⟶ B.J V := B.peek.map (B.familyOf.projJ V)
def lowerF : B.L V ⟶ B.F V := B.peek.map (B.familyOf.lowerF V)
def liftF : B.F V ⟶ B.L V := B.peek.map (B.familyOf.liftF V)

lemma bipro : Bipro (B.incF V) (B.incJ V) (B.projF V) (B.projJ V) :=
  (B.familyOf.bipro V).map B.peek

@[reassoc]
lemma lift_lower : B.liftF V ≫ B.lowerF V = 𝟙 _ := by
  unfold liftF lowerF; rw [← B.peek.map_comp, B.familyOf.lift_lower, B.peek.map_id]
  rfl

@[reassoc]
lemma lower_inc : B.lowerF V ≫ B.incF V = B.asc V := by
  unfold lowerF incF asc; rw [← B.peek.map_comp, B.familyOf.lower_inc]

@[reassoc]
lemma lift_asc : B.liftF V ≫ B.asc V = B.incF V := by
  rw [← B.lower_inc, B.lift_lower_assoc]

@[reassoc]
lemma asc_projJ : B.asc V ≫ B.projJ V = 0 := by
  rw [← B.lower_inc, Category.assoc, (B.bipro V).ip, Limits.comp_zero]

end Flag

section Quot

variable (V W : Primary) (f : Coeff.GeoMap V.obj W.obj)

def fmap : B.F V ⟶ B.F W := B.liftF V ≫ B.lmap V W f ≫ B.lowerF W
def jmap : B.J V ⟶ B.J W := B.incJ V ≫ B.dmap V W f ≫ B.projJ W

@[reassoc]
lemma fmap_inc : B.fmap V W f ≫ B.incF W = B.incF V ≫ B.dmap V W f := by
  unfold fmap
  rw [Category.assoc, Category.assoc, B.lower_inc, B.asc_naturality, B.lift_asc_assoc]

@[reassoc]
lemma proj_jmap : B.projJ V ≫ B.jmap V W f = B.dmap V W f ≫ B.projJ W := by
  have h : B.incF V ≫ B.dmap V W f ≫ B.projJ W = 0 := by
    rw [← B.fmap_inc_assoc, (B.bipro W).ip, Limits.comp_zero]
  symm
  conv_lhs =>
    rw [← Category.id_comp (B.dmap V W f ≫ B.projJ W),
      ← (B.bipro V).sum, Preadditive.add_comp, Category.assoc, h,
      Limits.comp_zero, zero_add, Category.assoc]
  rfl

end Quot

/-- Reduction from the doubled to the simple interval. -/
def shortWord (w) : B.word w 2 ⟶ B.word w :=
  B.peek.map (B.familyOf.short w)

abbrev shortS : B.S 2 ⟶ B.S := B.shortWord 1
abbrev shortD (V) : B.D V 2 ⟶ B.D V := B.shortWord _
abbrev shortL (V) : B.L V 2 ⟶ B.L V := B.shortWord _

lemma asc_short (V) : B.asc V 2 ≫ B.shortD V = B.shortL V ≫ B.asc V := by
  unfold asc shortD shortL shortWord
  rw [← B.peek.map_comp, ← B.peek.map_comp, B.familyOf.asc_short]

/-- Scalar layer. -/
abbrev H := B.word 1 1 (-B.leg)

def incH : B.H ⟶ B.S 2 := B.peek.map (B.familyOf.inc 1)
def projH : B.S 2 ⟶ B.H := B.peek.map (B.familyOf.proj 1)
def liftS : B.S ⟶ B.S 2 := B.peek.map (B.familyOf.lift 1)

lemma layers : Bipro B.incH B.liftS B.projH B.shortS := (B.familyOf.layers 1).map B.peek

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
