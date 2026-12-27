module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Wrap

/-!
# Ground truth

For a tag, bind ordinary cochain engines to the specified vertices.
We show they're R-linear, exact on SESs, with settled reductions; they
forget to corresponding ℤ engines. This will be used to wrap
finite and integral recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.Common BSD.SharedCat
open Replay Engine Cascade Layers BSDSpec.Laurent.Layers Unwire

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {J : Type*} [Category.{0} J] (R : Type) [CommRing R] (r : Ref K)

variable {p : Nat.Primes} (a : Tag J K S)

variable (S) in
/-- Engines on the localization shape. -/
def band : Arms K S ⥤ Engine (Domain K S R) (Modules R) where
  obj := arm R r
  map f := ⟨((singleLoc S R r).flip.map f)⟩
  map_id i := Engine.hom_ext fun M => ((singleLoc S R r).obj M).map_id i
  map_comp f g := Engine.hom_ext fun M => ((singleLoc S R r).obj M).map_comp f g

/-- Compact only, or the specified vertices of the localization diagram. -/
def ground : J ⥤ Engine (Domain K S R) (Modules R) :=
  match a with
  | none => (Functor.const J).obj (compact S R r)
  | some b => b ⋙ band S R r

theorem ground_firm (j) : Firm ((ground R r a).obj j) := by
  cases a with
  | none => exact compact_firm ..
  | some _ => exact arm_firm ..

instance (j) : ((ground R r a).obj j).F.Linear R := by
  cases a with
  | none => exact (inferInstance : (compact S R r).F.Linear R)
  | some b => exact (inferInstance : (arm R r (b.obj j)).F.Linear R)

theorem ground_finite (j) : FiniteCoho ((ground R r a).obj j) := by
  cases a with
  | none => exact compact_finite S R r
  | some b => exact arm_finite R r (b.obj j)

theorem ground_settled (hp : p ∈ S) (j) : Settled hp ((ground ℤ_[p] r a).obj j) := by
  cases a with
  | none => exact compact_settled hp r
  | some b => exact arm_settled hp r (b.obj j)

abbrev small := ground R r a ⋙ Engine.pre (EFin.incl K S R)

lemma small_linear (j) : ((small R r a).obj j).F.Linear R :=
  (inferInstance : (EFin.incl K S R ⋙ ((ground R r a).obj j).F).Linear R)

variable {R}

theorem small_fin (x : J ⥤ FiniteBd K S R) : FinCoh (feed (small R r a) x) :=
  fun j i => ground_finite R r a j (x.obj j) i

variable {D : Type 1} [LargeCategory D] [Abelian D]
  (W : Modules ℤ ⥤ D) [W.Additive]

abbrev floor := small ℤ r a ⋙ Engine.post W

section Scalars

variable (R)
variable (S) in
def bandAb :
    band S ℤ r ⋙ Engine.pre CRep.abFunctor ⟶ band S R r ⋙ Engine.post (unscalar R) where
  app i := ⟨{
    app := fun M => (M.res (placeInto r i)).cochainsAb
    naturality := fun _ _ f => CRep.cochainsAb_naturality (f.res (placeInto r i))
  }⟩
  naturality := by
    rintro i _ (_|v)
    · rw [show Leg.Arr.id i = 𝟙 i from rfl]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · exact Engine.hom_ext fun M => M.cochainsAb_rest (GalS.loc S r v.val)

def groundAb :
    ground ℤ r a ⋙ Engine.pre CRep.abFunctor ⟶
      ground R r a ⋙ Engine.post (unscalar R) :=
  match a with
  | none =>
    { app := fun _ => ⟨compactAbMap S R r⟩
      naturality := fun _ _ _ => Engine.hom_ext fun M => by
        change 𝟙 _ ≫ M.compactAb r = M.compactAb r ≫ (CRep.forgetComplex R).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
  | some b => Functor.whiskerLeft b (bandAb S R r)

instance groundAb_iso (j M) : IsIso (((groundAb R r a).app j).app M) := by
  cases a with
  | none => exact (inferInstance : IsIso (M.compactAb r))
  | some b => exact (inferInstance : IsIso (M.res (placeInto r (b.obj j))).cochainsAb)

theorem over (P) : Bridge P (small R r a ⋙ Engine.post (unscalar R ⋙ W))
    (floor r a W ⋙ Engine.pre (EFin.ab K S R)) :=
  Bridge.symm (Bridge.step
    (Functor.whiskerRight (groundAb R r a) (Engine.pre (EFin.incl K S R) ⋙ Engine.post W))
    (fun j M _ => (inferInstance : QuasiIso ((W.mapHomologicalComplex _).map
      (((groundAb R r a).app j).app M.obj)))))

end Scalars

theorem floor_resolves [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (t : Almanac S r) (j M) : ((floor r a W).obj j).Resolved (pulseAug t) M :=
  pulse_resolved t _ (fun _ _ h => (ground_firm ℤ r a j h).map (W.mapHomologicalComplex _)) M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
