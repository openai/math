module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex

/-! # The total vertical complex and realizing the residue stages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


variable {D : Type*} [Category D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] {R : Stack C}

namespace Vertical

variable {r : Reactor R} (V : Vertical r)

@[instance_reducible]
def cx : CochainComplex C ℤ :=
  CochainComplex.of V.slot.term V.d V.sq

lemma cx_d (i) : V.cx.d i (i+1) = V.d i := CochainComplex.of_d ..

def mapCxIso :
    (V.image F).cx ≅ (F.mapHomologicalComplex _).obj V.cx :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) <| by
    rintro i j rfl
    change 𝟙 (F.obj (V.cx.X _)) ≫ F.map _ = _ ≫ 𝟙 ((V.image F).cx.X _)
    rw [id_comp, comp_id, cx_d, cx_d, V.map_d]

lemma mapCxIso_hom (i) : (V.mapCxIso F).hom.f i = 𝟙 _ := rfl

def pairCxIso : V.pair.complex' V.slot.sum ≅ V.cx :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) <| by
    rintro i j rfl
    change 𝟙 (V.cx.X _) ≫ _ = _ ≫ 𝟙 ((V.pair.complex' V.slot.sum).X _)
    rw [id_comp, comp_id, cx_d, P3.Paired.Pair.complex'_d, V.pair_d]

lemma pairCxIso_hom (i) : V.pairCxIso.hom.f i = 𝟙 _ := rfl

end Vertical

/-- A realization of the reactor as an actual (infinite height) complex. -/
structure Scroll (r : Reactor R) where
  z : CochainComplex C ℤ
  inc (s i) : (R.slot s).term i ⟶ z.X i
  inc_slide {s t} (h : s ≤ t) i :
    R.slide s t i ≫ inc t i = inc s i
  inc_d {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) i :
    inc s i ≫ z.d i (i+1) = r.jump s t i ≫ inc t (i+1)
  ext {i W} {a b : z.X i ⟶ W} :
    (∀ s, inc s i ≫ a = inc s i ≫ b) → a = b
  cocone {i W} (a : ∀ s, (R.slot s).term i ⟶ W) :
    (∀ s t, s ≤ t → R.slide s t i ≫ a t = a s) →
    ∃ g : z.X i ⟶ W, ∀ s, inc s i ≫ g = a s

namespace Scroll

variable {r : Reactor R} (D : Scroll r)

attribute [reassoc] inc_slide inc_d

lemma ext_high (u : ℝ) {i W} {a b : D.z.X i ⟶ W}
    (h : ∀ s, u ≤ s → D.inc s i ≫ a = D.inc s i ≫ b) : a = b := by
  apply D.ext
  intro s
  rw [← D.inc_slide (le_max_left s u), assoc, assoc, h _ (le_max_right ..)]

end Scroll

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
