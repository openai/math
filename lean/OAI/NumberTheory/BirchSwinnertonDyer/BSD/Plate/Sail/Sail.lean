module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.FamilyReader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# Algebraic endpoint family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath QP
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]


namespace Sail

variable (a : k →+* R) (ha : a.Smooth)
variable (x y : (Sch.spec a).pt (.id k)) (c : k →+* ℂ)
open Bar Reader

abbrev Tip := (Sch.spec a).geometric c x

abbrev curve := (spec a ha).bc a

/-- The endpoint reader: fixed starting point, tautological ending point. -/
@[instance_reducible] def reader : Reader (trivial R) (curve a ha) :=
  std (((spec a ha).seat x).bc a)
    ((curve a ha).seat (Sch.specId a))

@[instance_reducible] def atPt : (spec a ha) ≅ (curve a ha).bc y.1 :=
  (spec a ha).bcTransport y.2.symm

lemma atPt_a :
    (spec a ha).seat x ≫ (atPt a ha y).hom = (reader a ha x).a.bc y.1 :=
  (bcTransport_natural ((spec a ha).seat x) y.2.symm).trans (by rfl)

lemma atPt_z :
    (spec a ha).seat y ≫ (atPt a ha y).hom = (reader a ha x).z.bc y.1 := rfl

lemma bases :
    (reader a ha x).a.bc x.1 = (reader a ha x).z.bc x.1 :=
  (atPt_a a ha x x).symm.trans (atPt_z a ha x x)


@[instance_reducible] def chart :
    TopFam.const ((spec a ha).pt c) ((spec a ha).pt c) ≅
      (family (.spec a c)).obj (curve a ha) :=
  (familyConst _ c).symm.app _ ≪≫
    (familyMapIso (τ := (Param.spec a c).pre a) (.id ℂ) (fun t => t.2.symm)
      continuous_id).app (spec a ha)

/-- The family identifies with the topological endpoint family. -/
def crossing :
    (wind (X := (spec a ha).pt c) (Tip a x c)).Link
      ((reader a ha x).fam (.spec a c)) where
  b := (starFamily _).hom
  x := (chart a ha c).hom
  a := TopFam.Hom.ext (fun t _ => Subtype.ext <|
    show c.comp x.1 = (t.1.comp a).comp x.1 from by rw [t.2])
  z := rfl

lemma thread_curve : (curve a ha).Threaded (.spec a c) :=
  (threaded_family_iff ..).mp
    ((TopFam.fibered_const ..).threaded.of_iso (chart a ha c).symm)


def land :
    (stand (X := (spec a ha).pt c) (Tip a x c) (Tip a y c)).Link
      ((reader a ha x).pt (c.comp y.1)) :=
  (crossing a ha x c).fiber (Tip a y c)

lemma land_map : (land a ha x y c).x = (atPt a ha y).hom.pt c := rfl

variable (d : ℕ)

abbrev boat := (reader a ha x).W d

lemma thread : (boat a ha x d).Threaded (.spec a c) :=
  (reader a ha x).thread (thread_curve a ha c) d

abbrev pull (M : Type) [AddCommGroup M] := ((land a ha x y c).w d).B M

lemma bijective_pull (M : Type) [AddCommGroup M] :
    Function.Bijective (pull a ha x y c d M) :=
  (crossing a ha x c).bijective_fiber d M
    (inferInstanceAs (IsIso (starFamily _).hom))
    (inferInstanceAs (IsIso (chart a ha c).hom)) (Tip a y c)

variable (z : (Sch.spec a).pt (.id k))

lemma sail_pull (M : Type) [AddCommGroup M] (q : PathQ (Tip a y c) (Tip a z c)) (u) :
    sail (X := (spec a ha).pt c) (Tip a x c) d M q (pull a ha x y c d M u) =
      pull a ha x z c d M ((thread a ha x c d).motionQ M q u) :=
  (crossing a ha x c).motion_alg d M ((wind _).fan_threaded d)
    (thread a ha x c d) q u


variable (K : Type) [CommRing K]

/-- Evaluate the boat fiber on paths. -/
def test :
    ((boat a ha x d).pt (c.comp y.1)).B K →ₗ[K]
      P K d (Tip a x c) (Tip a y c) →ₗ[K] K :=
  ((reader a ha x).trace (c.comp y.1) d K).compl₂
    (mapTo ((atPt a ha y).hom.pt c).hom
      ((atPt a ha y).hom.tip_eq (atPt_a a ha x y) c)
      ((atPt a ha y).hom.tip_eq (atPt_z a ha x y) c))

lemma test_eq (u p) :
    test a ha x y c d K u p =
      (stands (X := (spec a ha).pt c) (Tip a x c) (Tip a y c)).pair d K
        (pull a ha x y c d K u) p :=
  ((stands _ _).pair_link ((reader a ha x).ends (c.comp y.1))
    (land a ha x y c) _ (land_map a ha x y c)
    ((atPt a ha y).hom.tip_eq (atPt_a a ha x y) c)
    ((atPt a ha y).hom.tip_eq (atPt_z a ha x y) c) u p).symm

lemma test_motion (q : PathQ (Tip a y c) (Tip a z c)) (u p) :
    test a ha x z c d K ((thread a ha x c d).motionQ K q u) (append q p) =
      test a ha x y c d K u p := by
  rw [test_eq, ← sail_pull, Ends.pair_sail, test_eq]

lemma thread_index (M : Type) [AddCommGroup M] :
    NilIndex (fun q : PathQ (Tip a y c) (Tip a y c) =>
      ((thread a ha x c d).motionQ M q).toAddMonoidHom) (d+1) :=
  (sail_nil M (X := (spec a ha).pt c) (Tip a x c) (Tip a y c) d).of_injective
    (pull a ha x y c d M) (bijective_pull a ha x y c d M).1
    (fun q u => (sail_pull a ha x y c d y M q u).symm)

end Sail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
