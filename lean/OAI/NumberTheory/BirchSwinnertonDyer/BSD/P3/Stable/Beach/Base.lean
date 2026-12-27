module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal

/-!
# A rational coast
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

open Push

namespace Beach

abbrev home := (rational S).M M

abbrev small (C : Context) (S : Finset Nat.Primes) :=
  (Node.glob S).Ok C.model.axes
lemma stage : Stage (hub C S) (Node.reach S) (small C S) :=
  .short _ (Node.reach_pos S)

/-- Principal slots on the short stars. -/
abbrev near (c : Child) : Subtype (small C S) ⥤ PIP C :=
  (home M).systemYC c D ⋙ Pro.const

def extend (c : Child) : Extension (near D M c) stage.valid :=
  (((home M).subdivisionYC c D).post _).extension stage.domain

def localExt (c : Child) (v : Place ℚ) :
    Extension ((rational S).localSystemC c D M v ⋙ Pro.const) stage.valid where
  wide := slots D M v c
  subdiv := (((loc M v).subdivisionC c D).restrict (broaden v)).post _
  iso := Iso.refl _

/-- Depths at the places over S, with principal b as centre, and f as its quotient. -/
def coast : Coast (hub C S).Valid (SPlace ℚ S) (PIP C) where
  tide v := tide D M v.val
  Y := (extend D M .b).wide
  arrow v := (localExt D M .b v.val).map stage.domain (extend D M .b)
    (Functor.whiskerRight ((rational_partitions S).systemQuotC .b D M v) Pro.const)
  Z := (extend D M .f).wide
  q := (extend D M .b).map stage.domain (extend D M .f)
    (Functor.whiskerRight ((home M).systemYTag D).bf Pro.const)

def faces (c : Child) : FaceLimit (extend D M c).wide :=
  ((home M).limitYC c D).wide stage.domain (extend D M c)

def localFaces (v : SPlace ℚ S) : FaceLimit ((coast D M).tide v).L :=
  (((loc M v.val).foldC .b D).narrowTo (Node.toLaur S v.val)).limit.wide stage.domain
    (localExt D M .b v.val)

lemma faces_arrow (v : SPlace ℚ S) :
    (localFaces D M v).map (faces D M .b) ((coast D M).arrow v) =
      (rational_partitions S).faceQuotC .b D M v :=
  FaceLimit.map_wide _ _ stage.domain _ _ _

lemma faces_q :
    (faces D M .b).map (faces D M .f) (coast D M).q =
      ((home M).facesYTag D).bf :=
  FaceLimit.map_wide _ _ stage.domain _ _ _

/-- Components at one (possibly long) star. -/
def inlet (a : Sky C S) : Manifest (SPlace ℚ S) (PIP C) :=
  .of (fun v => (((coast D M).tide v).L).obj a) ((coast D M).Y.obj a)
    (fun v => ((coast D M).arrow v).app a)

abbrev ActualProbe : PIP C → Prop := AdmitsLen
abbrev ProProbe : PIP C → Prop := (Ind.yoneda ⋙ Pro.const).essImage

end Beach
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
