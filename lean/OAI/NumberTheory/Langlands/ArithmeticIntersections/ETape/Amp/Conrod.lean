module

public import OAI.NumberTheory.Langlands.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
public import OAI.NumberTheory.Langlands.ReversalNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Alignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse

/-! Aligning amplifications through reversal. In particular we can transport
a phase across the comparison by the automatic-crossing result. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp

open CategoryTheory.Langlands
open Arith TapeMap
open scoped Ac

variable {R S : Arith} (a : Amp S) (r : Reversal R S)

@[implicit_reducible] def slide : Amp R where
  A := r.symm.bundle a.A
  neutral := r.symm.neutral a.neutral
  one := (r.symm.rank_bundle _).trans a.one

variable (D E : R.Bundle)

/-- Spectator moved through reversal. -/
def θ : IsoA (a.b (r.bundle D)).gen (r.bundle ((a.slide r).b D)).gen :=
  ((r.symm.bounce a.A.gen).tensor (.refl _)).trans (r.mul _ _)

lemma fits : (a.b (r.bundle D)).Fits (r.bundle ((a.slide r).b D)) (a.θ r D) :=
  ((r.symm.fits_bounce a.A).tensor (.refl _)).trans (r.fits_mul _ _)

lemma natural (f : Mor D.gen E.gen) :
    a.A.gen ◁ₐ r.g.map f ≫ₐ (a.θ r D).hom =
      (a.θ r E).hom ≫ₐ r.g.map ((a.slide r).A.gen ◁ₐ f) := by
  have e := r.mon.mul_nat (aid (a.slide r).A.gen) f
  rw [Contra.map_aid] at e
  change _ ≫ₐ _ ⊗ₐ aid _ ≫ₐ _ = (_ ⊗ₐ aid _ ≫ₐ _) ≫ₐ _
  erw [Mor.seq_assoc, ←e, ←Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid,
      ←Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
  rfl

lemma rod (f : Mor D.obj E.obj) :
    a.A.obj ◁ₐ r.map D E f ≫ₐ (a.fits r D).lift.hom =
      (a.fits r E).lift.hom ≫ₐ
        r.map ((a.slide r).b D) ((a.slide r).b E) ((a.slide r).A.obj ◁ₐ f) := by
  apply (a.b (r.bundle E)).map_injective (r.bundle ((a.slide r).b D))
  rw [Bundle.map_seq _ (a.b (r.bundle D)), Bundle.map_seq _ (r.bundle ((a.slide r).b E)),
    Bundle.Fits.map_lift_hom, Bundle.Fits.map_lift_hom, Reversal.map_map]
  unfold b
  rw [Bundle.map_tensor,Bundle.map_tensor, Bundle.map_aid, Bundle.map_aid, Reversal.map_map]
  apply natural

variable {L : ℝ} {P : PrimePlaces R} (Q : PrimePlaces S) (t : ETape P L)

def conrod : Alignment ((t.rev r Q).amplify a.A) (((a.slide r).boost t).rev r Q) where
  uses := rfl
  mult := by change a.A.rank * t.mult = t.mult; rw [a.one, one_mul]
  i _ := (a.fits r _).lift
  j _ _ := (a.fits r _).lift
  ev I w := a.rod r _ _ (t.ev I w)
  res I K w := a.rod r _ _ (t.res I K w)
  radT p u w := a.rod r _ _ (t.radT p u w)
  radS p I u w := a.rod r _ _ (t.radS p I u w)

lemma keep (I w) (f : Mor (t.S I w).gen (t.S I w).gen) (X)
    (h : (a.A.gen ◁ₐ r.g.map f).push X ≤ X) :
    (r.g.map ((a.slide r).A.gen ◁ₐ f)).push ((a.conrod r Q t).slot I w X) ≤
      (a.conrod r Q t).slot I w X := by
  have e : (a.conrod r Q t).slot I w X = (a.θ r (t.S I w)).hom.push X :=
    congrArg (·.push X) (a.fits r (t.S I w)).map_lift_hom
  rw [e, ←Mor.seq_push, ←natural, Mor.seq_push]
  exact Mor.push_mono _ h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp
