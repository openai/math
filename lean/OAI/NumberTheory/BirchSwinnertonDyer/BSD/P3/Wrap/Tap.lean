module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner

/-!
# The unwiring endpoint

A recipe yielding a wired complex-diagram with `R`-action is correct if
the net pins the intended unwired answer with finite cohomology in
each degree (`Pins`). The unwiring theorem then shows this predicate is
in fact a read-out prescription: **any** diagram satisfying it is a
correct answer. (`Pins` doesn't ask you to know the answer in advance.)

To produce such correctness theorems from arithmetic comparisons,
we use an `R`-linear family of engines for the intended arithmetic truth.
If the recipe family's bridged to these engines wired, this descends
to the results of tapping (running on complexes and retaining scalar action).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSDSpec.Laurent.Layers.Unwire Replay Engine BSD.SharedCat

variable {E D J : Type*}
  [Category* E] [Preadditive E]
  [Category* D] [Abelian D]
  [Category.{0} J]
  {R : Type} [CommRing R]
  (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]

theorem dq_xi {X Y : Net J R D} (h : Xi X Y) : DQRel X.diag Y.diag := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g => obtain ⟨f, h, _⟩ := g; exact .step f h

structure Pins (T : Net J R D) (X : Chain J R) : Prop where
  relates : Xi (record W X) T
  finite : FinCoh X

variable {W} {T : Net J R D} {X Y : Chain J R}

theorem Pins.wired (h : Pins W T X) : DQRel (record W X).diag T.diag :=
  dq_xi h.relates

theorem Pins.dq [PreservesFiniteLimits W] [PreservesFiniteColimits W] [FinitePast J]
    (h : Pins W T X) (counts : Detects W) (k : Pins W T Y) : DQRel X Y := by
  obtain ⟨_, f, g, hf, hg⟩ := Layers.Tests.unwire W counts FinitePast.finite h.finite k.finite
    (.trans _ _ _ h.relates (.symm _ _ k.relates))
  exact (DQRel.step f hf).symm.trans (.step g hg)

section Tap

attribute [local instance] Abelian.hasFiniteBiproducts

variable (R) [Linear R E]

def tap (A : J ⥤ Engine E D) (x : J ⥤ Bd E) : Net J R D where
  diag := feed A x
  act := (pushEnd (feeder A) x).comp (algebraMap R (End x))

def Warm (P : J → E → Prop) (x : J ⥤ Bd E) : Prop :=
  ∀ j i, P j ((x.obj j).obj.X i)

theorem Bridge.tap_xi {A B : J ⥤ Engine E D} {P}
    (h : Bridge P A B) (x : J ⥤ Bd E) (good : Warm P x) :
    Xi (tap R A x) (tap R B x) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    exact .rel _ _ ⟨feedStep f x,
      fun j => runStep_quasi (f.app j) (x.obj j) (fun i => hf _ _ (good j i)),
      fun r => feedStep_natural f _⟩

variable {R}

lemma feedMap_algebra (A : J ⥤ Engine E (ModuleCat.{0} R))
    (lin : ∀ j, (A.obj j).F.Linear R) (x : J ⥤ Bd E) (r : R) :
    feedMap A (algebraMap R (End x) r) = algebraMap R (End (feed A x)) r := by
  apply NatTrans.ext; funext j
  change (A.obj j).run.map (r • 𝟙 (x.obj j)) = r • 𝟙 ((A.obj j).run.obj (x.obj j))
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

variable (W)

theorem tap_post (A : J ⥤ Engine E (ModuleCat.{0} R))
    (lin : ∀ j, (A.obj j).F.Linear R) (x : J ⥤ Bd E) :
    Xi (tap R (A ⋙ Engine.post (unscalar R ⋙ W)) x) (record W (feed A x)) := by
  let F := unscalar R ⋙ W
  refine .rel _ _ ⟨(feedPost A x F).hom, fun j => ?_, fun r => ?_⟩
  · infer_instance
  · change feedMap (A ⋙ Engine.post F) (algebraMap R (End x) r) ≫ (feedPost A x F).hom =
      (feedPost A x F).hom ≫ Functor.whiskerRight (algebraMap R (End (feed A x)) r)
        (F.mapHomologicalComplex _)
    rw [feedPost_natural, feedMap_algebra A lin]

variable {W}

theorem Bridge.pins {A : J ⥤ Engine E (ModuleCat.{0} R)} {B P}
    (h : Bridge P (A ⋙ Engine.post (unscalar R ⋙ W)) B)
    (lin : ∀ j, (A.obj j).F.Linear R) (x : J ⥤ Bd E) (fin : FinCoh (feed A x))
    (good : Warm P x) :
    Pins W (tap R B x) (feed A x) :=
  ⟨.trans _ _ _ (.symm _ _ (tap_post W A lin x)) (h.tap_xi R x good), fin⟩

end Tap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
