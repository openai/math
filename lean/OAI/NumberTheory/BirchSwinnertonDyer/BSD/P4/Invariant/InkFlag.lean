module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Circuit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic

/-!
# Passage to flags from supported cost category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

namespace InkCat
universe w

variable {B : Basin} (d : Datum B)

abbrev seat (X : InkCat B.toContext) := (d.raw X.raw).complex

open Ban

theorem pres {X Y : InkCat B.toContext} (f : X ⟶ Y) :
    (seat d X).Pres (seat d Y) f.hom := by
  rw [← mre_add_I_mim f.hom]
  exact (d.raw_pres_of_corner_mem f.allows.1).complex.add
    ((d.raw_pres_of_corner_mem f.allows.2).complex.smul Complex.I)

@[instance_reducible]
def flags : InkCat B.toContext ⥤ FlagBan ℂ B.R.P.up where
  obj := seat d
  map f := (pres d f).lift
  map_id _ := FlagBan.hom_ext (by rfl)
  map_comp _ _ := FlagBan.hom_ext (by rfl)

instance : (flags d).Additive where
  map_add := FlagBan.hom_ext (by rfl)

instance : (flags d).Linear ℂ where
  map_smul _ _ := FlagBan.hom_ext (by rfl)

instance : (flags d).Linear ℝ where
  map_smul _ _ := FlagBan.hom_ext (by rfl)

theorem flags_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (flags d) id where
  continuous _ _ := Isometry.continuous (fun _ _ => rfl)
  good h := h

@[instance_reducible]
def minors := flags d ⋙ FlagBan.Q ℂ _

instance : (minors d).Additive := by unfold minors; infer_instance

instance : (minors d).Linear ℂ := by unfold minors; infer_instance

theorem minors_cost {X Y : InkCat B.toContext} (f : X ⟶ Y) (t : ℝ) :
    ocost ((minors d).map f) t ≤ ocost f (t-1) :=
  FlagBan.ocost_minor_le ((flags d).map f) _

theorem minors_rank (X : InkCat B.toContext) : ((minors d).obj X).rank ≤ X.rank :=
  FlagBan.Y_rank_le (seat d X)

theorem minors_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (minors d) id where
  continuous _ _ := ((FlagBan.Q_preserves.{w} ℂ _).continuous _ _).comp
    ((flags_preserves.{w} d).continuous _ _)
  good h := (FlagBan.Q_preserves ℂ _).good ((flags_preserves d).good h)

abbrev entFlags := (flags_preserves d).pentire.lift
abbrev entMinors := (minors_preserves d).pentire.lift

theorem entFlags_trivial (B : Basin) :
    entFlags (Datum.trivial B) = entU _ ⋙ FlagBan.entTriv ℂ _ :=
  functor_ext (FlagBan.entU ℂ _) (fun _ => by rfl) (by rfl)

theorem entMinors_trivial (B : Basin) : entMinors.{0} (Datum.trivial B) = entU _ := by
  change entFlags (Datum.trivial B) ⋙ FlagBan.entQ ℂ _ = _
  rw [entFlags_trivial]
  rfl

end InkCat
end BSD.P4.Invariant

/-!
## Complex entire archive in the supported cost category

Both the W and the invariant recurrences are obtained from this
one by applying a functor on slots to the matrices.
The two identities are `ledger_U` and `ledger_minors`, respectively.
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol
open P3.Paired

namespace InkPM
variable {C : Context}

/-- View supported PM matrices in the supported cost category:
pass to entire propagation, complexify entries. -/
@[instance_reducible]
def lamp (C : Context) : InkPM C ⥤ EntCat (InkCat C) where
  obj X := InkCat.slot X.over
  map f := (ink f).lift _ _
  map_id X := (InkCat.entU C).map_injective (by
    rw [CategoryTheory.Functor.map_id]
    exact (beam _).map_id X.obj)
  map_comp f g := (InkCat.entU C).map_injective (by
    rw [Functor.map_comp]
    exact (beam _).map_comp f.val g.val)

instance : (lamp C).Additive where
  map_add {_ _ f g} := (InkCat.entU C).map_injective (by
    rw [(InkCat.entU C).map_add]
    exact (beam _).map_add (f := f.val) (g := g.val))

theorem lamp_U (C : Context) : lamp C ⋙ InkCat.entU C = ambient C ⋙ beam _ := by rfl

theorem lamp_flags {B : Basin} (d : Datum B) :
    lamp _ ⋙ InkCat.entFlags d = flags d ⋙ Invariant.lamp _ :=
  functor_ext (FlagBan.entU ℂ _) (fun _ => by rfl) (by rfl)

end InkPM

open CategoryTheory.ObjectProperty

variable {B : Basin} (d : Datum B) (F : Fleet B)

/-- The archive in complex entire propagators on supported slots. -/
abbrev ledger : Entries F.S ⥤+ Pair (EntCat (InkCat B.toContext)) ℤ :=
  ⟨InkPM.archive F ⋙ Pair.mapFunctor ℤ (InkPM.lamp _),
    inferInstanceAs (InkPM.archive F ⋙ Pair.mapFunctor ℤ (InkPM.lamp _)).Additive⟩

theorem ledger_U : pairAdd (ledger F) (InkCat.entU _) = F.register := by
  apply FullSubcategory.ext
  exact (regroup _ _ _ _ (InkPM.lamp_U _)).trans
    ((regroup _ _ _ _ rfl).symm.trans (congrArg shine (InkPM.archive_ambient F)))

theorem ledger_flags : pairAdd (ledger F) (InkCat.entFlags d) = record d F := by
  apply FullSubcategory.ext
  exact (regroup _ _ _ _ (InkPM.lamp_flags d)).trans (regroup _ _ _ _ rfl).symm

theorem ledger_minors :
    pairAdd (ledger F) (InkCat.entMinors d) = pairAdd (record d F) (FlagBan.entQ ℂ _) := by
  rewrite [← ledger_flags]
  exact FullSubcategory.ext (regroup _ _ _ _ (by rfl)).symm

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
