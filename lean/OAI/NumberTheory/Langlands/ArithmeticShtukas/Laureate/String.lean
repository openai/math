module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Stir
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Controlling coefficient paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {D : DGCat.{0}} [Stable D]

abbrev printWire (V : Stock K R) {X Y} (f : V.arr X Y) :
    V.wearing X ⟶ V.wearing Y := (soak V).dye f

variable {F G : Enh (Db V.C) D}

/-- No negatives between wire images. -/
def Resonant (V : Stock K R) (F G : Enh (Db V.C) D) : Prop :=
  ∀ X Y, D.NoNeg (F.ob (V.wearing X)) (G.ob (V.wearing Y))

variable [Db.Law] [V.Sound]

lemma weave (n : Resonant V F G) (w : K → Brand D.Obj)
    (fw : ∀ X, Fits (w X) (F.ob (V.wearing X)) (G.ob (V.wearing X)))
    (h : ∀ ⦃X Y⦄ (f : V.arr X Y), Across (w X) (w Y)
      (F.h.map (printWire V f)) (G.h.map (printWire V f))) :
    ∃ z, Fits z F G ∧ ∀ X, vertex (V.wearing X) z = w X := by
  let j : V.wires ⋙ F.h ≅ V.wires ⋙ G.h := NatIso.ofComponents
    (fun X => (fw (V.off X)).iso) (fun f => (h (V.realize.map f)).comm)
  obtain ⟨i,e⟩ := V.control_wires.lift_iso (fun X Y => n (V.off X) (V.off Y)) j
  refine ⟨_,Brand.fits i,fun X => ?_⟩
  rw [← sig_vertex]
  exact (congrArg sig (Iso.ext (e (V.on X)))).trans (fw X).sig_iso


lemma weave_ext (n : Resonant V F G) {w z}
    (h : Fits w F G) (k : Fits z F G)
    (e : ∀ X, vertex (V.wearing X) w = vertex (V.wearing X) z) :
    w = z := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  apply congrArg _
  apply Iso.ext
  apply (V.control_wires.bijective (fun X Y => n (V.off X) (V.off Y))).1
  ext X
  specialize e (V.off X)
  rw [←sig_vertex, ←sig_vertex] at e
  exact congrArg Iso.hom (Brand.injective e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
