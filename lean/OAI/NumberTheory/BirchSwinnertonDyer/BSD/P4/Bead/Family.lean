module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated

/-!
# Data taken on unary beads

Data for fixed unary bead geometry. They are **families** jointly on
all live axes, taken from the corresponding leg PMat on that family.

This file gives the specification and bundled form of the data.
`Basic` supplies them (implemented in `FamilyImpl`), and derives the
basic API on raw objects and maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log _root_.CategoryTheory CategoryTheory

section Splits

variable {U V : Type*} [Category* U] [Category* V] [Preadditive U] [Preadditive V]
variable {X Y Z : U}

/-- Displays a direct sum. Maps in order injection pair, projection pair. -/
structure Bipro (i : X ⟶ Y) (j : Z ⟶ Y) (r : Y ⟶ X) (p : Y ⟶ Z) : Prop where
  ir : i ≫ r = 𝟙 _
  jp : j ≫ p = 𝟙 _
  ip : i ≫ p = 0
  jr : j ≫ r = 0
  sum : r ≫ i + p ≫ j = 𝟙 _

variable {i : X ⟶ Y} {j : Z ⟶ Y} {r : Y ⟶ X} {p : Y ⟶ Z}

/-- Split short exact sequence. -/
def PairExact (i : X ⟶ Y) (p : Y ⟶ Z) : Prop := ∃ j r, Bipro i j r p

lemma Bipro.map (h : Bipro i j r p) (F : U ⥤ V) [F.Additive] :
    Bipro (F.map i) (F.map j) (F.map r) (F.map p) where
  ir := by rw [← F.map_comp, h.ir, F.map_id]
  jp := by rw [← F.map_comp, h.jp, F.map_id]
  ip := by rw [← F.map_comp, h.ip, F.map_zero]
  jr := by rw [← F.map_comp, h.jr, F.map_zero]
  sum := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, h.sum, F.map_id]

lemma PairExact.map (h : PairExact i p) (F : U ⥤ V) [F.Additive] :
    PairExact (F.map i) (F.map p) := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_, h.map F⟩

end Splits

abbrev plus (V : Primary) (c : ℝ) : Wrd Unit := Wrd.ins (.plus V) () c
abbrev minus (V : Primary) (c : ℝ) : Wrd Unit := Wrd.ins (.minus V) () c

/-- Family target category: over all axes. -/
abbrev Hub (C : Context) :=
  VP C.R.plot (Budget.basic (0 : C.model.axes → ℝ))
    (fun x => C.R.palette.live (C.model.pool x))

/-- Common-cutoff map data. -/
structure Positive (C : Context) where
  /-- Object for word `w`, multiplicity `τ` of cutting leg, background leg twist. -/
  word (w : Wrd Unit) (τ : ℕ) (L : Leg) : Hub C
  word_concrete : ∀ w τ L, (word w τ L).IsConcrete
  pmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (c : ℝ) (τ : ℕ) :
    word (plus V c) τ 0 ⟶ word (plus W c) τ 0
  pmap_comp (V W X) (f : Coeff.GeoMap V.obj W.obj) (g : Coeff.GeoMap W.obj X.obj) (c τ) :
    pmap V X (g.comp f) c τ = pmap V W f c τ ≫ pmap W X g c τ
  pmap_id (V c τ) : pmap V V (.id _) c τ = 𝟙 _
  pmap_add (V W) (f g : Coeff.GeoMap V.obj W.obj) (c τ) :
    pmap V W (f+g) c τ = pmap V W f c τ + pmap V W g c τ
  pmap_exact {V W X : Primary} (f : V ⟶ W) (g : W ⟶ X) (h : Coeff.Designated f.hom g.hom)
      (c τ) :
    PairExact (pmap V W f.hom.geo c τ) (pmap W X g.hom.geo c τ)
  punit (c : ℝ) (τ : ℕ) : word (plus .unit c) τ 0 ≅ word 1 τ 0

/-- The data at a fixed frequency specification. -/
structure Family (C : Context) (s : Spec) extends Positive C where
  asc (V : Primary) (τ : ℕ) : word (plus V s.lo) τ 0 ⟶ word (plus V s.hi) τ 0
  naturality (V W) (f : Coeff.GeoMap V.obj W.obj) (τ) :
    pmap V W f s.lo τ ≫ asc W τ = asc V τ ≫ pmap V W f s.hi τ
  asc_unit (τ) : asc .unit τ ≫ (punit s.hi τ).hom = (punit s.lo τ).hom
  F (V : Primary) : Hub C
  J (V : Primary) : Hub C
  F_concrete : ∀ V, (F V).IsConcrete
  J_concrete : ∀ V, (J V).IsConcrete
  incF (V) : F V ⟶ word (plus V s.hi) 1 0
  incJ (V) : J V ⟶ word (plus V s.hi) 1 0
  projF (V) : word (plus V s.hi) 1 0 ⟶ F V
  projJ (V) : word (plus V s.hi) 1 0 ⟶ J V
  lowerF (V) : word (plus V s.lo) 1 0 ⟶ F V
  liftF (V) : F V ⟶ word (plus V s.lo) 1 0
  bipro (V) : Bipro (incF V) (incJ V) (projF V) (projJ V)
  lift_lower (V) : liftF V ≫ lowerF V = 𝟙 _
  lower_inc (V) : lowerF V ≫ incF V = asc V 1
  short (w) : word w 2 0 ⟶ word w 1 0
  lift (w) : word w 1 0 ⟶ word w 2 0
  inc (w) : word w 1 (-s.leg) ⟶ word w 2 0
  proj (w) : word w 2 0 ⟶ word w 1 (-s.leg)
  layers (w) : Bipro (inc w) (lift w) (proj w) (short w)
  asc_short (V) : asc V 2 ≫ short _ = short _ ≫ asc V 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
