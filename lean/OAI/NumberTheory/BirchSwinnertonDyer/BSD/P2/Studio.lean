module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Apply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post

/-!
# Recording the integral scalar frame

For each finite block consider the scalar matrix sheaf (P2/P4 construction).
Pushing it to actual coefficients at an abelian group M we obtain
`R.studio M B` on the same atlas, valued in reduced abelian sheaves.
This will let us compute sections in terms of local actual frames,
including when changing coefficients or passing to refined labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open Log SharedCat

namespace Sh

/-! ### General -/

variable {I T C D : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Category* D] [Abelian C] [Abelian D]

variable (X : Sh I T C)

@[instance_reducible]
def pushBy : (C ⥤ D) ⥤ Sh I T D :=
  (Functor.whiskeringRight _ _ _) ⋙
    (Functor.whiskeringLeft _ _ _).obj X

variable {F G : C ⥤ D}

omit [Finite I] [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] [Abelian C] [Abelian D] in
lemma pushBy_obj (F : C ⥤ D) : (pushBy X).obj F = (push F).obj X := rfl

instance : (pushBy (D := D) X).Additive := by unfold pushBy; infer_instance

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]

lemma pushBy_nat (η : F ⟶ G) (x : T) :
    η.app _ ≫ ((Txn.push G X).app x).hom =
      ((Txn.push F X).app x).hom ≫ (Γmap ((pushBy X).map η)).app x :=
  Txn.natural_push F G η x

variable {J : Type*} [Category* J] (A : J ⥤ C ⥤ D)
  (Y : J ⥤ Sh I T D) (e : Y = A ⋙ pushBy X)

include e

variable (j : J) [PreservesFiniteLimits (A.obj j)] [PreservesFiniteColimits (A.obj j)]

def pushTxn : Txn (A.obj j) (TMap.id T) X (Y.obj j) :=
  e.symm ▸ Txn.push (A.obj j) X

variable (k : J) [PreservesFiniteLimits (A.obj k)] [PreservesFiniteColimits (A.obj k)]

lemma pushTxn_natural (f : j ⟶ k) (x : T) :
    (A.map f).app _ ≫ ((pushTxn X A Y e k).app x).hom =
      ((pushTxn X A Y e j).app x).hom ≫ (Γmap (Y.map f)).app x := by
  subst Y; exact pushBy_nat X (A.map f) x

lemma pushTxn_app (x : T) :
    (pushTxn X A Y e j).app x =
      (Txn.push (A.obj j) X).app x ≪≫
        (Γiso (eqToIso (congrArg (·.obj j) e.symm))).app x := by
  subst Y
  apply Iso.ext
  simp [pushTxn]
  exact (Category.comp_id _).symm

end Sh

namespace Realization
variable (R : Realization) (s : Set ℝ)
variable {M N : ModuleCat.{0} ℤ}

/-- Evaluation on test-object matrices over integral palette. -/
abbrev sample (M : ModuleCat.{0} ℤ) (s : Set ℝ) : Obj (RawOver (R.palette s)) ⥤ R.sat.RAb :=
  R.sat.apply (RawOver.forget _ ⋙ R.eval.obj M)

def sampleRep (M : ModuleCat.{0} ℤ) (s : Set ℝ) :
    reps _ ⋙ R.sample M s ≅ RawOver.forget _ ⋙ R.eval.obj M :=
  R.sat.applyReps _

def sampleMap (f : M ⟶ N) : R.sample M s ⟶ R.sample N s :=
  R.sat.applyMap (Functor.whiskerLeft _ (R.eval.map f))

@[reassoc]
lemma sampleMap_rep (f : M ⟶ N) (X : RawOver (R.palette s)) :
    (R.sampleMap s f).app ((reps _).obj X) ≫ (R.sampleRep N s).hom.app X =
      (R.sampleRep M s).hom.app X ≫ (R.eval.map f).app X.raw :=
  R.sat.applyMap_reps (Functor.whiskerLeft _ (R.eval.map f)) X

@[instance_reducible]
def sampler :
    ModuleCat.{0} ℤ ⥤ (Obj (RawOver (R.palette s)) ⥤ R.sat.RAb) where
  obj M := R.sample M s
  map f := R.sampleMap s f
  map_id _ := by
    unfold sampleMap sample
    rw [R.eval.map_id]
    exact R.sat.applyMap_id
  map_comp _ _ := by
    unfold sampleMap sample
    rw [R.eval.map_comp, Functor.whiskerLeft_comp, R.sat.applyMap_comp]

instance : (R.sampler s).Additive where
  map_add := by
    intro X Y f g
    change R.sampleMap s (f + g) = R.sampleMap s f + R.sampleMap s g
    unfold sampleMap sample
    rw [R.eval.map_add, ← R.sat.applyMap_add]
    rfl

instance (M : ModuleCat.{0} ℤ) : PreservesFiniteLimits ((R.sampler s).obj M) :=
  inferInstanceAs (PreservesFiniteLimits (R.sample M s))

instance (M : ModuleCat.{0} ℤ) : PreservesFiniteColimits ((R.sampler s).obj M) :=
  inferInstanceAs (PreservesFiniteColimits (R.sample M s))

variable {I : Type} [Finite I] [R.World]

/-- Studio construction. Sealed to protect against definitional-equality issues. -/
opaque recordingBox (B : AxBlock ℝ I) :
    { Y : ModuleCat.{0} ℤ ⥤ Sh I (Twist I Pole Seam) R.sat.RAb //
      Y = R.sampler B.s ⋙ Sh.pushBy (R.frame.mat B) } :=
  ⟨_,rfl⟩

def recording (B : AxBlock ℝ I) := (R.recordingBox B).val

lemma recording_def (B : AxBlock ℝ I) :
    R.recording B = R.sampler B.s ⋙ Sh.pushBy (R.frame.mat B) :=
  (R.recordingBox B).property

instance (B : AxBlock ℝ I) : (R.recording B).Additive :=
  R.recording_def B ▸ inferInstance

/-- Actual sheaf with given coefficient, on a block. -/
def studio (M : ModuleCat.{0} ℤ) (B : AxBlock ℝ I) :
    Sh I (Twist I Pole Seam) R.sat.RAb :=
  (R.recording B).obj M

lemma studio_def (M : ModuleCat.{0} ℤ) (B : AxBlock ℝ I) :
    R.studio M B = (Sh.push (R.sample M B.s)).obj (R.frame.mat B) :=
  congrArg (·.obj M) (R.recording_def B)

/-- Coefficient change. -/
def studioMap (B : AxBlock ℝ I) (f : M ⟶ N) :
    R.studio M B ⟶ R.studio N B :=
  (R.recording B).map f

lemma studioMap_id (B : AxBlock ℝ I) : R.studioMap B (𝟙 M) = 𝟙 _ :=
  (R.recording B).map_id _

lemma studioMap_comp (B : AxBlock ℝ I) {O} (f : M ⟶ N) (g : N ⟶ O) :
    R.studioMap B (f ≫ g) = R.studioMap B f ≫ R.studioMap B g :=
  (R.recording B).map_comp ..

lemma studioMap_add (B : AxBlock ℝ I) (f g : M ⟶ N) :
    R.studioMap B (f + g) = R.studioMap B f + R.studioMap B g :=
  (R.recording B).map_add

lemma studio_isSheaf (M : ModuleCat.{0} ℤ) (B : AxBlock ℝ I) :
    ((atlas Pole).rays I Seam).IsSheaf (R.studio M B) := by
  rw [studio_def]
  exact (R.frame.isSheaf B).push (R.sample M _)

variable [LinearOrder I]

def studioTxn (M : ModuleCat.{0} ℤ) (B : AxBlock ℝ I) :
    Txn (R.sample M B.s) (TMap.id _) (R.frame.mat B) (R.studio M B) :=
  Sh.pushTxn _ _ _ (R.recording_def B) M

@[reassoc]
lemma studioMap_txn (B : AxBlock ℝ I) (f : M ⟶ N) (x) :
    (R.sampleMap B.s f).app _ ≫ ((R.studioTxn N B).app x).hom =
      ((R.studioTxn M B).app x).hom ≫ (Γmap (R.studioMap B f)).app x :=
  Sh.pushTxn_natural _ _ _ (R.recording_def B) M N f x

theorem studio_frame (M : ModuleCat.{0} ℤ) (B : AxBlock ℝ I) :
    IsFrame 0 0 FrameRule (RΓ (R.studio M B)) := by
  rw [R.studio_def]
  exact (R.frame.frame B).push _

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
