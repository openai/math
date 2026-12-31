module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleMap

/-!
# Compatibility of maps through reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R R' S S' : Arith}

/-- Compatibility with given reversals. The two contravariant composites
are identified, monoidally and respecting the integral frames. -/
structure Conjugation (r : Reversal R R') (s : Reversal S S')
    (m : TMap R S) (n : TMap R' S') where
  app (X : R.G) : IsoA (s.g (m.g X)) (n.g (r.g X))
  natural {X Y : R.G} (f : Mor X Y) :
    s.g.map (m.g.map f) ≫ₐ (app X).hom = (app Y).hom ≫ₐ n.g.map (r.g.map f)
  unit :
    s.unit.hom ≫ₐ s.g.map m.tg.unit.inv ≫ₐ (app (tUnit R.G)).hom =
      n.tg.unit.hom ≫ₐ n.g.map r.unit.hom
  mul (X Y : R.G) :
    (s.mul (m.g X) (m.g Y)).hom ≫ₐ s.g.map (m.tg.mul X Y).inv ≫ₐ
      (app (X ⊗ₒ Y)).hom =
    (app X).hom ⊗ₐ (app Y).hom ≫ₐ (n.tg.mul _ _).hom ≫ₐ n.g.map (r.mul X Y).hom
  fits (A : R.Bundle) :
    (s.bundle (m.bundle A)).Fits (n.bundle (r.bundle A)) (app A.gen)

def Conjugation.bundle {r : Reversal R R'} {s : Reversal S S'}
    {m : TMap R S} {n : TMap R' S'} (c : Conjugation r s m n) (A : R.Bundle) :
    IsoA (s.bundle (m.bundle A)).obj (n.c (r.bundle A).obj) :=
  (c.fits A).lift


variable (t : {x : ℝ // 0 < x})

theorem Bundle.Fits.through_scale {A B : R.Bundle} {e : IsoA A.gen B.gen} (h : A.Fits B e) :
    (A.scale t).Fits (B.scale t) e :=
  ⟨h.hom, h.inv⟩

def ReverseHalf.scale (r : ReverseHalf R S) :
    ReverseHalf (R.scale t) (S.scale t) where
  g := r.g
  mon := r.mon
  rank := r.rank
  frame A :=
    let B := (r.frame A.unscale).bundle.scale t
    ⟨B.obj, B.iso, B.isBundle⟩
  integral' A B f := r.integral' A.unscale B.unscale f
  deg' A := by
    change (t : ℝ) * (r.frame A.unscale).bundle.deg = -(t * A.unscale.deg : ℝ)
    rw [r.deg', mul_neg]
  fits_unit' := Bundle.Fits.through_scale t r.fits_unit'
  fits_mul' A B := Bundle.Fits.through_scale t (r.fits_mul' A.unscale B.unscale)

def ReverseUnit.scale {f : ReverseHalf R S} {g} (u : ReverseUnit f g) :
    ReverseUnit (f.scale t) (g.scale t) :=
  ⟨u.iso, u.respects, fun A => Bundle.Fits.through_scale t (u.fits' A.unscale)⟩

/-- Strict compatibility with scaling. -/
def Reversal.scale (r : Reversal R S) : Reversal (R.scale t) (S.scale t) :=
  ⟨r.toReverseHalf.scale t, r.back.scale t, r.ret.scale t, r.coret.scale t,
    r.tri', r.cotri'⟩

theorem Reversal.bundle_scale (r : Reversal R S) (A : R.Bundle) :
    (r.scale t).bundle (A.scale t) = (r.bundle A).scale t := rfl

def Conjugation.scale (r : Reversal R S) :
    Conjugation r (r.scale t) (R.scaleMap t) (S.scaleMap t) where
  app _ := IsoA.refl _
  natural f := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  unit := by
    change r.unit.hom ≫ₐ r.g.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ r.unit.hom
    simp
  mul X Y := by
    change (r.mul X Y).hom ≫ₐ r.g.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (r.mul X Y).hom
    simp
  fits A := by
    change ((r.scale t).bundle
      { A.scale t with iso := ((R.scaleMap t).bundle A).iso }).Fits
      { (r.bundle A).scale t with iso := ((S.scaleMap t).bundle (r.bundle A)).iso }
      (IsoA.refl (r.g A.gen))
    rw [scaleMap_iso, scaleMap_iso]
    exact Bundle.Fits.refl ((r.bundle A).scale t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

