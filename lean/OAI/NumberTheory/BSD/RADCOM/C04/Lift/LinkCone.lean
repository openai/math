module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValCone
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Length-preserving ultraproduct links give rank cones
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Filter OAI.NumberTheory.HeckeWeil.AR Set

variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι] [UPTheory]
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} [D.Length] {F : (UP U C).Map D} [F.PP] [F.LengthPreserving]
variable (l : F.UPLink)

theorem valCone : ValCone U (fun i => (l.src i).full) l.tgt.full l.Cut where
  bot := Cut.bot l
  top := Cut.full l
  src := Cut.host
  tgt := Cut.le_full
  sup := Cut.sup
  inf := Cut.inf
  exists_rep h := ⟨_, l.cut_self h⟩
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_len h := by simpa only [one_mul] using h.len

variable [D.Complete]

/-- Typed limit cone on the lower intervals. -/
@[expose] def rankCone :
    RankCone U (fun i => Iic (l.src i).full) (Iic l.tgt.full) where
  lim x := ⟨l.cut (fun i => (x i).val),
    l.valCone.tgt ⟨.of_forall fun i => (x i).property, rfl⟩⟩
  nonneg := l.valCone.nonneg
  tendsto_len x := l.valCone.tendsto_len ⟨.of_forall fun i => (x i).property, rfl⟩
  lim_bot := Subtype.ext l.valCone.bot.eq
  lim_top := Subtype.ext l.valCone.top.eq
  lim_inf x y := Subtype.ext (l.valCone.inf
    ⟨.of_forall fun i => (x i).property, rfl⟩ ⟨.of_forall fun i => (y i).property, rfl⟩).eq
  lim_sup x y := Subtype.ext (l.valCone.sup
    ⟨.of_forall fun i => (x i).property, rfl⟩ ⟨.of_forall fun i => (y i).property, rfl⟩).eq

theorem cut_rankCone (x : ∀ i, Iic (l.src i).full) :
    l.Cut (fun i => (x i).val) (l.rankCone.lim x).val :=
  ⟨.of_forall fun i => (x i).property, rfl⟩

theorem rankCone_surjective [F.CutSurj] : Function.Surjective l.rankCone.lim := by
  intro x
  obtain ⟨a, ha, hx⟩ := l.cut_surj_all x.property
  exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext hx.eq⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
