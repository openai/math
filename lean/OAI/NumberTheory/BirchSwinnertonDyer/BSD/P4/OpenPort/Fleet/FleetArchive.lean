module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon

/-!
# The paired recurrence of a fleet

Everything here is for an arbitrary fixed fleet, notably
short (reference) or long. This gives `analytic` and `long`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet

open _root_.CategoryTheory CategoryTheory Depth P3.Vol P3.Paired Rope
variable {B : Basin} (F : Fleet B)

lemma sound (U) : (program F.P).Sound (F.sys U) :=
  program_sound (F.laws U) (F.split U)

@[instance_reducible]
def pair (U : Entries F.S) : Pair (WetCat B.R) ℤ :=
  (F.sound U).pair (F.full U).fits

lemma realizes (U) : (program F.P).Realizes (F.pair U) (F.lines U) :=
  (F.sound U).realizes _

lemma pair_blocks (U) :
    (F.pair U).blocks - Blocks.basic _ = (program F.P).perturbation (F.lines U) := by
  rw [(F.realizes U).blocks,Script.blocks,add_sub_cancel_left]

lemma pair_p (U) (n) :
    (F.pair U).blocks.p n - 𝟙 _ = ((program F.P).perturbation (F.lines U)).p n :=
  congrArg (fun t => t.p n) (F.pair_blocks U)

@[instance_reducible]
def archive : Entries F.S ⥤ Pair (WetCat B.R) ℤ where
  obj := F.pair
  map f := ⟨F.laneCoeff f,(F.inter f).blocks _⟩
  map_id U := Pair.hom_ext (F.laneCoeff_id U)
  map_comp f g := Pair.hom_ext (F.laneCoeff_comp f g)

instance : F.archive.Additive where
  map_add := Pair.hom_ext (F.laneCoeff_add _ _)

/-- Complex analytic paired recurrence. -/
@[instance_reducible]
def manifest : Entries F.S ⥤ Pair (EntCat (Ban ℂ B.R.P.up)) ℤ :=
  shine F.archive

instance : F.manifest.Additive := by
  unfold manifest shine
  infer_instance

@[instance_reducible]
def register : Entries F.S ⥤+ Pair (EntCat (Ban ℂ B.R.P.up)) ℤ :=
  ⟨F.manifest,inferInstanceAs F.manifest.Additive⟩

lemma manifest_obj (U) : F.manifest.obj U = (F.pair U).map (beam _) := rfl

lemma manifest_map {U V} (f : U ⟶ V) (n) :
    (F.manifest.map f).f n = (beam _).map (F.laneCoeff f n) := rfl

lemma manifest_blocks (U) :
    (F.manifest.obj U).blocks = (F.pair U).blocks.map (beam _) := rfl

lemma manifest_p (U) (n) :
    (F.manifest.obj U).blocks.p n - 𝟙 _ =
      (beam _).map (((program F.P).perturbation (F.lines U)).p n) := by
  rw [← pair_p,Functor.map_sub]
  exact congrArg ((F.manifest.obj U).blocks.p n - ·) ((beam _).map_id _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet
