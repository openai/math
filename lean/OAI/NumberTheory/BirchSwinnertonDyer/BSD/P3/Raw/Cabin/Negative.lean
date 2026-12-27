module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StudioFilm

/-!
# Film negative

See the window back at original (integral palette) coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 Log

variable {C : Context} (b : Cabin C)

local instance : b.testVP.Additive := inferInstanceAs
  (VP.evalOver (L := C.R.W.plotA) (b := b.W.b)
    (S := fun _ => C.R.palette b.phys.s) ()).Additive

abbrev backing := C.R.frame.mat b.phys

lemma backing_sheaf : b.rays.IsSheaf b.backing :=
  C.R.frame.isSheaf _

lemma backing_frame : IsFrame 0 0 FrameRule (RΓ b.backing) :=
  C.R.frame.frame _

def negative : Film b.inject b.test b.WXMat b.backing :=
  Film.develop ((b.aligned.sheaf
    (b.W.isPMatG _ (ModelPlan.Valid.one b.W.b b.W.allows)).toIsSheaf).push b.test)
    b.backing_sheaf b.passage

variable {b} {x y : Folio b.T} {D E : Dress C}
  (c : b.Caption x D) (e : b.Caption y E) (h : x ≤ y)

abbrev wing (h : x ≤ y) := b.test.map (b.refines_frameOf.mpr h).hom

lemma wing_negative :
    wing h ≫ (b.negative.val y).hom =
    (b.negative.val x).hom ≫ Folio.restrict b.backing h := by
  have r := (b.refines_frameOf.mpr h).sends
  have g := b.negative.res (folioSends r) (Folio.sends _ h)
  rw [folio_res] at g
  exact g


section
universe v
variable {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  (S : P ⥤ Q) (T : Q ⥤ R) [S.Additive] [T.Additive]
  {X Y : Obj P} (f : X ⟶ Y)
  {X' Y' : Obj Q} (g : X' ⟶ Y')
  (i : (Obj.change S).obj X ≅ X') (j : (Obj.change S).obj Y ≅ Y')
  {A B : R} (r : RepBy ((Obj.change (S ⋙ T)).obj X) A)
  (s : RepBy ((Obj.change (S ⋙ T)).obj Y) B) {a : A ⟶ B}

private lemma flip (e : (Obj.change S).map f ≫ j.hom = i.hom ≫ g)
    (rel : r.Rel s ((Obj.change _).map f) a) :
    (Epi g → IsSplitEpi a) ∧ (IsIso g → IsIso a) := by
  have p : (Obj.change S).map f = i.hom ≫ g ≫ j.inv := by
    rw [← Category.assoc,← e]; simp
  constructor
  · intro h
    have : Epi ((Obj.change S).map f) := p.symm ▸ inferInstance
    exact rel.epi.mp ((Obj.change T).map_epi ((Obj.change S).map f))
  · intro h
    have : IsIso ((Obj.change S).map f) := p.symm ▸ inferInstance
    have : IsIso ((Obj.change (S ⋙ T)).map f) :=
      inferInstanceAs (IsIso ((Obj.change T).map ((Obj.change S).map f)))
    rw [rel.unique (r.rel_send ..)]
    infer_instance

end

include c e

lemma flip_raw :
    (Epi (Folio.restrict b.backing h) → IsSplitEpi (D.res E)) ∧
    (IsIso (Folio.restrict b.backing h) → IsIso (D.res E)) :=
  flip b.testVP (RawOver.forget _) (b.refines_frameOf.mpr h).hom _ _ _
    c.sees.see e.sees.see (wing_negative h) ((c.sees.send_eq _).mp (c.sees.send_res _ _))

lemma raw_epi (hy : Epi (Folio.restrict b.backing h)) : IsSplitEpi (D.res E) :=
  (flip_raw c e h).1 hy

lemma raw_iso (hy : IsIso (Folio.restrict b.backing h)) : IsIso (D.res E) :=
  (flip_raw c e h).2 hy

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
