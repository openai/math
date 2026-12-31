module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.String

/-!
# Acting on wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {D : DGCat.{0}}

structure Tune (V : Stock K R) (D : DGCat.{0}) where
  obj : K → D.Obj
  act {X Y} : V.arr X Y → (obj X ⟶ obj Y)

namespace Tune

variable (t : Tune V D) {F G : Enh (Db V.C) D} {p q : K → Brand D.Obj}

def Soft := ∀ X Y, D.NoNeg (t.obj X) (t.obj Y)

structure Musical : Prop where
  id (X) : t.act (aid (V.F X)) = 𝟙 _
  seq {X Y Z} (f : V.arr X Y) (g : V.arr Y Z) : t.act (f ≫ₐ g) = t.act f ≫ t.act g
  add {X Y} (f g : V.arr X Y) : t.act (f + g) = t.act f + t.act g

structure Sounds (F : Enh (Db V.C) D) (p : K → Brand D.Obj) : Prop where
  fits (X) : Fits (p X) (F.ob (V.wearing X)) (t.obj X)
  across {X Y} (f : V.arr X Y) : Across (p X) (p Y) (F.h.map (printWire V f)) (t.act f)

variable {t}


lemma Sounds.musical (s : t.Sounds F p) : t.Musical where
  id X := by
    apply (s.across (aid (V.F X))).unique
    have h : printWire V (aid (V.F X)) = 𝟙 _ := V.wires.map_id _
    rw [h,F.h.map_id]
    exact (s.fits X).id
  seq f g := by
    apply (s.across _).unique
    have h : printWire V (f ≫ₐ g) = _ := V.wires.map_comp _ _
    rw [h,F.h.map_comp]
    exact (s.across f).comp (s.across g)
  add f g := by
    apply (s.across _).unique
    have h : printWire V (f + g) = _ := V.wires.map_add
    rw [h,F.h.map_add]
    exact (s.across f).add (s.across g)


lemma Sounds.resonant [Stable D] (s : t.Sounds F p) (r : t.Sounds G q) (h : t.Soft) : Resonant V F G :=
  fun X Y => (h X Y).of_iso (s.fits X).iso.symm (r.fits Y).iso.symm

variable [Db.Law] [V.Sound] [Stable D]

lemma Sounds.compare (s : t.Sounds F p) (r : t.Sounds G q) (h : t.Soft) :
    ∃ z, Fits z F G ∧ ∀ X, vertex (V.wearing X) z * q X = p X := by
  obtain ⟨z,f,e⟩ := weave (s.resonant r h) _
    (fun X => (s.fits X).trans (r.fits X).symm)
    (fun _ _ g => (s.across g).trans (r.across g).symm)
  exact ⟨z,f,fun X => by rw [e, inv_mul_cancel_right]⟩

lemma concert (h : t.Soft) (s : t.Musical) : ∃ F p, t.Sounds F p := by
  let H : V.wired ⥤ D.Obj :=
    { obj := fun X => t.obj (V.off X)
      map := fun f => t.act (V.realize.map f)
      map_id := fun _ => s.id _
      map_comp := fun _ _ => s.seq _ _ }
  have : H.Additive := ⟨s.add ..⟩
  obtain ⟨F,⟨i⟩⟩ := V.extend_wires H (fun _ _ => h _ _)
  exact ⟨F,_,fun X => Brand.fits (i.app (V.on X)),
    fun f => (Brand.across _ _).mpr (i.hom.naturality f)⟩

end Tune

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
