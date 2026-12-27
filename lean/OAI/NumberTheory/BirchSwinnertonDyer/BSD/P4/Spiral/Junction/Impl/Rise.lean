module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Junction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison

/-!
# Verification of the formal axis comparison

Repackage formal faces, using renaming, as an actual expansion in the
category B of formal coefficients. Then apply Rope's formal prediction
there, to the image of the sys and pair from the category A of actual
coefficients. This also lets us start with no paired complex: we obtain
script soundness first, and reflect it to A by faithfulness.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open _root_.CategoryTheory CategoryTheory Limits P3.Stars P3.Raw P3.Paired Reverb
open Rope (Sys Lines program)

variable {P : Rope.Config} {e : ℕ ↪o ℝ} {D : Set ℝ} {n : Node}
  {A B : Type*} [Category* A] [Category* B]
  {r : Ready P e D n} {X : Subtype (n.Ok D) ⥤ A} {R : Sys P A}

namespace Junction.Impl


variable [Abelian A] [Abelian B] {y : A ⥤ B} [y.Additive]

variable {j : Junction r X R} {F : FaceLimit (X ⋙ y)}

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (s : j.Standing F)

def changeTests : (r.tests ⋙ X ⋙ y) ≅ (s.laws.map y).system :=
  NatIso.ofComponents (fun a => (y.mapIso (asIso (j.jet a)) : y.obj (X.obj (r.test a)) ≅ y.obj (R.obj a))) (by
    intro a b f
    simpa only [Functor.map_comp] using! congrArg y.map (j.naturality f.le))

def pages : Rope.Expansion (s.laws.map y) :=
  (sequenceFaces r F s.sx).transport (changeTests s)

lemma page (a : Rope.Test P) :
    (pages s).eval a Finset.Subset.rfl =
      watch r F a ≫ y.map (j.jet a) := by
  rfl

lemma epic : (pages s).Epic := by
  intro a
  have : Epi (watch r F a) := s.epi a
  rw [page]
  exact inferInstanceAs (Epi (watch r F a ≫ y.map (j.jet a)))

variable [HasLimitsOfSize.{0,0} B]

lemma correct : (program P).Correct (pages s) :=
  Rope.program_correct _ (epic s)

/-- Label a probe with its target in Y-image form. -/
abbrev sample (m : ℤ) (i : Rope.Center m) :
    (pages s).desk m ⟶ y.obj (R.cell 1 m i) :=
  (pages s).probe 1 m i

lemma sample_tap (d k m : ℤ) (h : m+d = k) (i : Rope.Center m) :
    enter e d F.diagram k m ≫ (pages s).select m ≫ sample s m i =
      intake r F d k (P.cell 1 m i) ≫ y.map (j.jet _) := by
  rw [← Category.assoc]
  have hc :
      enter e d F.diagram k m ≫ (pages s).select m =
        read e d F.diagram k ((Relay.initial m).map e.toEmbedding) :=
    enter_π _ _ _ _ _ h _
  rw [hc]
  exact (Category.assoc
    (read e d F.diagram k ((Relay.initial m).map e.toEmbedding))
    (watch r F (P.cell 1 m i)) (y.map (j.jet _))).symm

variable {Y : Pair A ℤ} {L : Lines R Y.R}
variable (h : (program P).Realizes Y L)

abbrev images (y : A ⥤ B) [y.Additive] (Y : Pair A ℤ) : Sums (Y.map y).R :=
  fun m => (std Y.R m).image y

include h in
lemma predict :
    (program P).Prediction (pages s) (Y.map y) (L.map y) (images y Y) :=
  (correct s).prediction (h.map y) _

abbrev changeTarget (y : A ⥤ B) [y.Additive] (Y : Pair A ℤ) :=
  (Y.complexCompare' (std Y.R) y (images y Y)).inv

def comeBack : seqComplex e F.diagram ⟶ (y.mapHomologicalComplex _).obj Y.complex :=
  (predict s h).projection ≫ changeTarget y Y

instance : QuasiIso (comeBack s h) :=
  inferInstanceAs (QuasiIso ((predict s h).projection ≫ changeTarget y Y))

omit [HasLimitsOfSize.{0,0} B] in
lemma forget (m : ℤ) {C : B}
    (b : C ⟶ (images y Y m).pt) : b ≫ (changeTarget y Y).f m = b := by
  change b ≫ (images y Y m).map (images y Y m) (𝟙 _) (𝟙 _) = b
  simp

lemma back_f (m : ℤ) : (comeBack s h).f m =
    (pages s).select m ≫
      ∑ i, sample s m i ≫ y.map ((program P).read L (std _) m i) := by
  change (predict s h).projection.f m ≫ (changeTarget y Y).f m = _
  refine (forget m ((predict s h).projection.f m)).trans ?_
  simp_rw [Rope.Script.map_read]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma here (d k m) (hk : m+d = k) :
    enter e d F.diagram k m ≫ (comeBack s h).f m = j.flash F Y L d k m := by
  rw [flash, back_f, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Category.assoc ((pages s).select m), ← Category.assoc,
    sample_tap s d k m hk, Category.assoc, Functor.map_comp]

include s h in
lemma projection : j.HasProjection F Y L where
  up := by
    have := isIso_ascent e F.diagram F.empty
    refine ⟨⟨ascent e F.diagram ≫ comeBack s h, ?_⟩, fun k => here s h 0 k k (by omega)⟩
    exact inferInstanceAs (QuasiIso (ascent e F.diagram ≫ comeBack s h))
  down := by
    have := isIso_ascentDown e F.diagram F.empty
    refine ⟨⟨ascentDown e F.diagram ≫ CochainComplex.down.map (comeBack s h), ?_⟩,
      fun k => here s h (-1) k (k+1) (by omega)⟩
    exact inferInstanceAs (QuasiIso (ascentDown e F.diagram ≫ CochainComplex.down.map (comeBack s h)))

include s in
public theorem result [y.Faithful] : j.Result F where
  sound := (correct s).sound.of_map y
  sees := projection s

end Junction.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
