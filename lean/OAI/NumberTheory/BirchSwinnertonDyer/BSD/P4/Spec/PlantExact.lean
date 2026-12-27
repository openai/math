module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant.Berths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant.Sepia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Berths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Driver.Uncover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.CompareProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.Licence

/-! # Finite extraction from analytic stars -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open _root_.CategoryTheory CategoryTheory
open Depth P3.Vol OpenPort Scrap

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)

lemma beam_static {X Y : StaticCat B.R} (f : X ⟶ Y) :
    Static (R := B.toContext) ((thaw B).map ((mist B.R).map f)) := by
  rw [thaw_mist]
  rfl

local notation "F" => shortFleet B S hs

lemma short_still (x : Entries S) :
    Still (R := B.toContext) ((F).muster.sys x) := by
  intro a b e eq
  change Static (R := B.toContext)
    ((((((F).cove.pmY x).rename (F).route).rope () rfl).map (thaw B)).step e)
  rw [← Rope.Sys.map_step,Pond.rope_step,Pond.rename_step]
  erw [Pond.KeepsTime.twist_step_same]
  · exact beam_static ..
  · exact congrArg (F).route.e eq

def generator : Driver (R := B.toContext) (F).P (F).manifest where
  toMuster := (F).muster
  id x a := NatTrans.congr_app ((system B S hs).map_id x) a
  comp f g a := NatTrans.congr_app ((system B S hs).map_comp f g) a
  add f g a := NatTrans.congr_app ((system B S hs).map_add (f := f) (g := g)) a
  still := short_still B S hs
  give _ _ _ := beam_static ..
  take _ _ _ := beam_static ..
  row x n := by
    have h := congrArg (thaw B).map (((F).full x).total n)
    simp only [Functor.map_sum,Functor.map_comp] at h
    exact h.trans ((thaw B).map_id _)

section
variable {J : Type*} {U : Type*} {C : Type*} [Category* J] [Category* U] [Category* C]
  [Preadditive J] [Preadditive C]

omit [Preadditive C] in
private lemma cross {a b a' b' : C} (h : a = a') (k : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (e : f ≍ g) :
    f = eqToHom h ≫ g ≫ eqToHom k.symm := by
  subst a' b'
  simp [eq_of_heq e]

lemma sameSystem (X Y : J ⥤+ (U ⥤ C))
    (obj : ∀ j t, ((X.obj).obj j).obj t = ((Y.obj).obj j).obj t)
    (row : ∀ j {s t} (f : s ⟶ t),
      (X.obj.obj j).map f ≍ (Y.obj.obj j).map f)
    (col : ∀ {i j} (f : i ⟶ j) t,
      (X.obj.map f).app t ≍ (Y.obj.map f).app t) :
    X = Y := by
  rcases X with ⟨X,_⟩
  rcases Y with ⟨Y,_⟩
  suffices X = Y by cases this; rfl
  refine CategoryTheory.Functor.ext (fun j =>
    CategoryTheory.Functor.ext (obj j) (fun _ _ f => cross (obj j _) (obj j _) (row j f))) ?_
  intro i j f
  ext t
  rw [NatTrans.comp_app,NatTrans.comp_app,eqToHom_app,eqToHom_app]
  exact cross (obj i _) (obj j _) (col f t)

end

lemma starsViewAdd_eq' : starsViewAdd B S hs =
    ⟨(generator B S hs).frame, inferInstanceAs (generator B S hs).frame.Additive⟩ := by
  rw [starsViewAdd_eq]
  refine sameSystem _ _ (fun _ _ => rfl) ?_ ?_
  all_goals intros; exact HEq.rfl

lemma accredited : Certificate B.toContext (generator B S hs).frame (F).manifest where
  constant _ _ := beam_static ..
  ready := beaconPair (F).beacon
  ticking f := ((F).beacon.ticks_map f).beam

lemma recipe_eq : plant B S hs = (generator B S hs).flower := by
  change plantOf (dock B.toContext) (starsViewAdd B S hs).obj (analyticAdd B S hs).obj = _
  rw [starsViewAdd_eq',analyticAdd_eq]
  rfl

public theorem plant_exact : (plant B S hs).Exact := by
  rw [recipe_eq]
  exact (generator B S hs).plant_exact (accredited B S hs)

public theorem extraction : (plant B S hs).Extraction := by
  rw [recipe_eq]
  exact (generator B S hs).extraction

lemma aligned : Aligned P₀ := by
  intro t
  change (1 / 2 * (1 + Rope.width 0 * Real.exp (-t)) *
    P3.Stars.Window.plateau (-0.05) (T₀ + 0.05) 0.05 t) = _
  rw [P3.Stars.Window.plateau_apply (by norm_num)]
  unfold BSDSpec.Ports.Plant.Port.wind Rope.width
  rw [show BSDSpec.Ports.horizon = T₀ from rfl]
  ring_nf

lemma loads : (generator B S hs).Loads where
  full x := ((F).full x).map (thaw B)
  kills x n r i h := by
    have := congrArg (thaw B).map ((F).misses x (Petal.add (a := .cell n r) h))
    rw [Functor.map_comp,Functor.map_zero] at this
    exact this

public theorem berths : (plant B S hs).Berths := by
  rw [recipe_eq]
  exact (generator B S hs).berths aligned (loads B S hs)

open BSDSpec.Ports.Plant
open scoped TensorProduct

private def tint (X : WetCat B.R) :
    Tint (chamber B.toContext) (D := dock B.toContext) ((beam _).obj X) where
  base := X.seq.base.obj
  slot_eq _ := rfl

private lemma colored {X Y : WetCat B.R} (f : X ⟶ Y) :
    RealArrow (chamber B.toContext) (tint B X) (tint B Y) ((beam _).map f) := by
  intro y x k
  refine ⟨f y x k, ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

public theorem sepia :
    Sepia (chamber B.toContext) (sandstone B.toContext) (plant B S hs) := by
  rw [recipe_eq]
  refine ⟨fun x n => tint B (((F).pair x).R n), fun x n => ?_, fun x n => ?_, ?_⟩
  · let X := B.hub (F).d x.obj n
    let Y := (X.toShore.sea 0).Y (opens S) 0 (arch_mem_opens S)
    have h := rawReel_nice B.toContext Y
    exact ⟨_, fun _ => rfl, h.split, h.gentle⟩
  · let z := ((F).pair x).blocks
    exact ⟨colored B (z.a n), colored B (z.b n), colored B (z.c n), colored B (z.p n)⟩
  · intro x y f n
    change RealArrow (chamber B.toContext) (D := dock B.toContext) _ _
      ((Relative.act (F).manifest x y (1 ⊗ₜ f)).f n)
    rw [Relative.act_tmul, one_smul]
    exact colored B (((F).archive.map (Relative.includeMap x y f)).f n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
