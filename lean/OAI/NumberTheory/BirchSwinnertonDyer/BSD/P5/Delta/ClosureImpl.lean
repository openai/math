module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.PairAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Present
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Sequence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Present.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Local

/-!
# Closure at system level
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P4 Invariant OpenPort Rope Depth P3.Vol FlagBan

namespace Closing

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (T : Finset Nat.Primes) (ht : Guarded T) (e : S ⊆ T)
    (Y : Entries S)

abbrev flood : Sys P₀ (PMCat (FlagBan ℝ B.R.sat)) :=
  sys d (shortFleet B S hs) Y

abbrev pass {Y Z : Entries S} (f : Y ⟶ Z) : flood d S hs Y ⟶ flood d S hs Z :=
  coeff d (shortFleet B S hs) f

private theorem step_U {a b} (f : Step P₀ a b) :
    (pmU ℝ B.R.sat).map ((flood d S hs Y).step f) =
      ((home B S hs).pmY Y).step (stepAt B S hs f) := by
  cases f <;> rfl

@[instance_reducible]
def insertMap (q : New S T) :
    localLift d S hs q.notMem Y ⟶ flood d T ht (enlarging e Y) where
  app a := ((pmIntro_ink (home B S hs) e Y (locate B S hs a) q).pres d).lift
  naturality f := by
    apply (pmU ℝ B.R.sat).map_injective
    rw [Functor.map_comp,Functor.map_comp,step_U,localLift_step]
    exact ((home B S hs).pmIntro e q Y).naturality (stepAt B S hs f)

@[instance_reducible]
def closeMap :
    flood d T ht (enlarging e Y) ⟶ flood d S hs Y where
  app a := ((pmClose_ink (home B S hs) e Y (locate B S hs a)).pres d).lift
  naturality f := by
    apply (pmU ℝ B.R.sat).map_injective
    rw [Functor.map_comp,Functor.map_comp,step_U,step_U]
    exact ((home B S hs).pmClose e Y).naturality (stepAt B S hs f)

theorem split (a) :
    FamilySplit (fun q => (insertMap d S hs T ht e Y q).app a)
      ((closeMap d S hs T ht e Y).app a) := by
  obtain ⟨r,s,w,hr,hh⟩ := pmFamily_ink (home B S hs) e Y (locate B S hs a)
  refine FamilyLaws.split (r := fun q => ((hr q).pres d).lift) (s := (hh.pres d).lift)
    (FamilyLaws.reflect (pmU ℝ B.R.sat) ?_)
  exact w

variable {Y} {Z : Entries S}

theorem insert_natural (q : New S T) (f : Y ⟶ Z) :
    localCoeff d S hs q.notMem f ≫ insertMap d S hs T ht e Z q =
      insertMap d S hs T ht e Y q ≫ pass d T ht (enlargingHom e f) := by
  refine Sys.hom_ext (fun a => ?_)
  apply (pmU ℝ B.R.sat).map_injective
  rw [Sys.comp_app,Sys.comp_app,Functor.map_comp,Functor.map_comp]
  exact congrArg (fun g => Pond.Hom.app g (locate B S hs a))
    ((home B S hs).pmIntro_natural e q f)

theorem close_natural (f : Y ⟶ Z) :
    pass d T ht (enlargingHom e f) ≫ closeMap d S hs T ht e Z =
      closeMap d S hs T ht e Y ≫ pass d S hs f := by
  refine Sys.hom_ext (fun a => ?_)
  apply (pmU ℝ B.R.sat).map_injective
  rw [Sys.comp_app,Sys.comp_app,Functor.map_comp,Functor.map_comp]
  exact congrArg (fun g => Pond.Hom.app g (locate B S hs a))
    ((home B S hs).pmClose_natural e f)

end Closing
end BSD.P5.Delta

end

/-!
# Presentations for closure

Match lanes and coefficient operations at complex-entire level,
before taking germs.
-/

@[expose] public noncomputable section

namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P4 Invariant OpenPort Rope P3 Paired Vol

section
variable {E C D : Type*} [Category* E] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {P : Config}

structure Presentation (F : E ⥤ Pair C ℤ) (X : E → Sys P C)
    (u : ∀ {Y Z}, (Y ⟶ Z) → (X Y ⟶ X Z)) where
  atObj (Y) : Present (X Y) (F.obj Y)
  pairs {Y Z} (f : Y ⟶ Z) : (atObj Y).Pairing (atObj Z) (u f) (F.map f)

@[instance_reducible]
def Presentation.map {F : E ⥤ Pair C ℤ} {X : E → Sys P C} {u} (x : Presentation F X u)
    (G : C ⥤ D) [G.Additive] :
    Presentation (F ⋙ Pair.mapFunctor ℤ G) (fun Y => (X Y).map G)
      (fun f => (u f).map G) where
  atObj Y := (x.atObj Y).map G
  pairs f := (x.pairs f).map G

end

namespace Closing

open Depth

attribute [local irreducible] FlagBan.instPreadditive

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    {p : Nat.Primes} (hp : p ∉ S)

def localScene :
    Presentation (localPair d S hs p hp) (tail d S hs hp)
      (fun f => tailCoeff d S hs hp f) := by
  unfold localPair
  rw [localPairAdd_eq]
  exact
    { atObj Y :=
        { laws := tail_laws d S hs hp Y
          split := tail_split d S hs hp Y
          lines := (tailRaw d S hs hp Y).lines
          realizes := (tailRaw d S hs hp Y).realizes }
      pairs f := (tailRaw d S hs hp _).inter (tailRaw d S hs hp _) (tailCoeff d S hs hp f) }

abbrev stream (Y : Entries S) := (flood d S hs Y).map (sky B)
abbrev streamCoeff {Y Z : Entries S} (f : Y ⟶ Z) := (pass d S hs f).map (sky B)

def presentFlood :
    Presentation (archive d (shortFleet B S hs)) (flood d S hs)
      (fun f => pass d S hs f) where
  atObj Y :=
    { laws := laws d (shortFleet B S hs) Y
      split := Invariant.split d (shortFleet B S hs) Y
      lines := lines d (shortFleet B S hs) Y
      realizes := realizes d (shortFleet B S hs) Y }
  pairs f := inter d (shortFleet B S hs) f

def analyticScene :
    Presentation (analyticY d S hs) (stream d S hs)
      (fun f => streamCoeff d S hs f) := by
  unfold analyticY analyticYAdd
  rw [analyticLiftAdd_eq]
  exact (presentFlood d S hs).map (sky B)

end Closing
end BSD.P5.Delta

end

/-!
# Closure recorded

Take germ face cohomology via presentations. Read the closure SES.
-/

@[expose] public noncomputable section

namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex P4 Invariant Rope P3 Germ Vol Depth Joint SharedCat

namespace Closing

attribute [local irreducible] FlagBan.instPreadditive

lemma map_square {P : Config} {C D : Type*} [Category* C] [Category* D]
    {X Y Z W : Sys P C} {f : X ⟶ Y} {g : Y ⟶ Z} {a : X ⟶ W} {b : W ⟶ Z}
    (F : C ⥤ D) (h : f ≫ g = a ≫ b) :
    f.map F ≫ g.map F = a.map F ≫ b.map F :=
  Sys.hom_ext (fun t =>
    (F.map_comp ..).symm.trans ((congrArg (fun m => F.map (Sys.Hom.app m t)) h).trans (F.map_comp ..)))

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (T : Finset Nat.Primes) (ht : Guarded T) (e : S ⊆ T)
    (i : Precision.Index) (D : Disk)
    {E : Type*} [Category* E] [Abelian E] [HasLimitsOfSize.{0,0} E]
    (K : (i.site B.R.P.up).RAb ⥤ E) [K.Additive] [K.Full] [K.Faithful]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (U : Entries S)

def variableCenter (B : Basin) :
    𝟭 (EntCat (Ban ℂ B.R.sat)) ⟶ 𝟭 (EntCat (Ban ℂ B.R.sat)) :=
  ⟨EntCat.variableMap,fun _ _ _ => EntCat.variableMap_naturality _⟩

abbrev leaf :=
  (analyticScene d S hs).atObj U

abbrev openLeaf :=
  leaf d T ht (enlarging e U)

abbrev strip {p : Nat.Primes} (hp : p ∉ S) :=
  (localScene d S hs hp).atObj U

abbrev spine :=
  ((analyticScene d S hs).atObj U).map (growth (O i D) ⋙ K)

abbrev expanded :=
  spine d T ht i D K (enlarging e U)

abbrev kernelSpine {p : Nat.Primes} (hp : p ∉ S) :=
  ((localScene d S hs hp).atObj U).map (growth (O i D) ⋙ K)

abbrev closing := (closeMap d S hs T ht e U).map (sky B)
abbrev entering (q : New S T) := (insertMap d S hs T ht e U q).map (sky B)
abbrev lastArrow := (closing d S hs T ht e U).map (growth (O i D) ⋙ K)
abbrev firstArrow (q : New S T) := (entering d S hs T ht e U q).map (growth (O i D) ⋙ K)

omit [HasLimitsOfSize.{0,0} E]
    [K.Full] [K.Faithful] [PreservesFiniteLimits K] [PreservesFiniteColimits K] in
theorem arrows_split (a) :
    FamilySplit (fun q => (firstArrow d S hs T ht e i D K U q).app a)
      ((lastArrow d S hs T ht e i D K U).app a) :=
  ((split d S hs T ht e U a).map (sky B)).map (growth (O i D) ⋙ K)

def readLast (n) :=
  (openLeaf d S T ht e U).transition (growth (O i D)) K (leaf d S hs U)
    (closing d S hs T ht e U) n

def readFirst (q : New S T) (n) :=
  (strip d S hs U q.notMem).transition (growth (O i D)) K
    (openLeaf d S T ht e U) (entering d S hs T ht e U q) n

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

lemma analytic_vanish (n : ℤ) (hn : n ≤ 1) :
    IsZero (diskObj i D ((analyticY d S hs).obj U) n) :=
  early d S hs i D U n hn

lemma ses (n) :
    IsSES (biproduct.desc (fun q => readFirst d S hs T ht e i D K U q n))
      (readLast d S hs T ht e i D K U n) :=
  Present.transition_ses (growth (O i D)) K (openLeaf d S T ht e U) (leaf d S hs U)
    (fun q => strip d S hs U q.notMem)
    (f := entering d S hs T ht e U) (g := closing d S hs T ht e U)
    (fun a => (split d S hs T ht e U a).map (sky B))
    (fun q => local_vanish d S hs q.p q.notMem i D U)
    (analytic_vanish d S hs i D U 1 le_rfl) n

def via : ClosureStep d S hs T ht e i D where
  enter q U := readFirst d S hs T ht e i D K U q
  close U := readLast d S hs T ht e i D K U
  ses := ses d S hs T ht e i D K
  enter_natural q {_ _} z f n :=
    Present.transition_scale (growth (O i D)) K
      ((localScene d S hs q.notMem).pairs f)
      ((analyticScene d T ht).pairs (enlargingHom e f))
      (map_square (sky B) (insert_natural d S hs T ht e q f)) z n
  close_natural z f n :=
    Present.transition_scale (growth (O i D)) K
      ((analyticScene d T ht).pairs (enlargingHom e f))
      ((analyticScene d S hs).pairs f)
      (map_square (sky B) (close_natural d S hs T ht e f)) z n
  enter_z q U n :=
    Present.transition_center (growth (O i D)) K
      ((localScene d S hs q.notMem).atObj U)
      ((analyticScene d T ht).atObj _) (entering d S hs T ht e U q)
      (variableCenter B) (a := zMap _) (b := zMap _) (fun _ => rfl) (fun _ => rfl) n
  close_z U n :=
    Present.transition_center (growth (O i D)) K
      ((analyticScene d T ht).atObj _)
      ((analyticScene d S hs).atObj U) (closing d S hs T ht e U)
      (variableCenter B) (a := zMap _) (b := zMap _) (fun _ => rfl) (fun _ => rfl) n


abbrev faceEnter (q : New S T) :=
  (kernelSpine d S hs i D K U q.notMem).cubeMap (expanded d S T ht e i D K U)
    (firstArrow d S hs T ht e i D K U q)

abbrev faceClose :=
  (expanded d S T ht e i D K U).cubeMap (spine d S hs i D K U) (lastArrow d S hs T ht e i D K U)


omit [K.Full] [K.Faithful] [PreservesFiniteLimits K] [PreservesFiniteColimits K] in
theorem face_ses :
    IsSES (biproduct.desc (faceEnter d S hs T ht e i D K U))
      (faceClose d S hs T ht e i D K U) :=
  Present.cube_ses (expanded d S T ht e i D K U) (spine d S hs i D K U)
    (fun q => kernelSpine d S hs i D K U q.notMem) (arrows_split d S hs T ht e i D K U)

abbrev fromKernel {p : Nat.Primes} (hp : p ∉ S) (n) :
    (kernelSpine d S hs i D K U hp).face.complex.homology n ≅
      K.obj (diskObj i D ((localPair d S hs p hp).obj U) n) :=
  (strip d S hs U hp).receipt (growth (O i D)) K n

abbrev fromFace (n) :
    (spine d S hs i D K U).face.complex.homology n ≅
      K.obj (diskObj i D ((analyticY d S hs).obj U) n) :=
  (leaf d S hs U).receipt (growth (O i D)) K n

theorem read_enter (q : New S T) (n) :
    (fromKernel d S hs i D K U q.notMem n).hom ≫
        K.map ((via d S hs T ht e i D K).enter q U n) =
      homologyMap (faceEnter d S hs T ht e i D K U q) n ≫
        (fromFace d T ht i D K (enlarging e U) n).hom := by
  exact Present.crossing (growth (O i D)) K (strip d S hs U q.notMem)
    (openLeaf d S T ht e U) (entering d S hs T ht e U q) n

theorem read_close (n) :
    (fromFace d T ht i D K (enlarging e U) n).hom ≫
        K.map ((via d S hs T ht e i D K).close U n) =
      homologyMap (faceClose d S hs T ht e i D K U) n ≫ (fromFace d S hs i D K U n).hom := by
  exact Present.crossing (growth (O i D)) K (openLeaf d S T ht e U)
    (leaf d S hs U) (closing d S hs T ht e U) n

theorem face_qi_iff :
    QuasiIso (faceClose d S hs T ht e i D K U) ↔
      ∀ n, IsIso ((via d S hs T ht e i D K).close U n) := by
  rw [quasiIso_iff]
  refine forall_congr' (fun n => ?_)
  rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_right_iff _ (fromFace d S hs i D K U n).hom,
    ← read_close,isIso_comp_left_iff,isIso_iff_of_reflects_iso]

omit [K.Full] [K.Faithful] [PreservesFiniteLimits K] [PreservesFiniteColimits K] in
open OpenPort Stars in
/-- The formal faces used for closure are also, literally, a face limit of
the narrow system used elsewhere. We can simply restrict the launch
windows for the cones. -/
theorem face_narrows :
    ∃ F : FaceLimit ((starsRoute B).stars ⋙ starsY d S hs U ⋙ EntCat.complexify _ ⋙
        growth (O i D) ⋙ K),
      F.diagram = (spine d S hs i D K U).face.diagram := by
  unfold starsY
  rw [starsLift_eq]
  exact ⟨(spine d S hs i D K U).face.restrict (domain _) narrow_domain (narrow_le _),rfl⟩

/-- The specialization used here: formal face limits in Pro. -/
abbrev recipe : ClosureStep d S hs T ht e i D :=
  via d S hs T ht e i D Pro.const

end Closing
end BSD.P5.Delta

end
end OAI.NumberTheory.BirchSwinnertonDyer
