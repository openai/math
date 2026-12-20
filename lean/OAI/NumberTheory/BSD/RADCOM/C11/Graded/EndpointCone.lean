module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Endpoint
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Rank cone on nonliteral endpoints

Variant of `l.rankCone`. Definitionally agrees there.
-/

public section
noncomputable section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι] [UPTheory]
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D} {l m n k : F.UPLink}
variable {x y : ∀ i, (C i).Ob} {X Y : D.Ob}
namespace Endpoints
open Set
variable [F.PP] (h : l.Endpoints x X)
include h

theorem host {a : ∀ i, (C i).Cut} {A}
    (ha : l.Cut a A) : ∀ᶠ i in (U : Filter ι), a i ≤ (x i).full :=
  (ha.host.and h.src).mono fun _ hi => hi.2 ▸ hi.1

theorem le_full {a : ∀ i, (C i).Cut} {A}
    (ha : l.Cut a A) : A ≤ X.full :=
  h.tgt ▸ ha.le_full

theorem full : l.Cut (fun i => (x i).full) X.full := by
  rw [← h.tgt]
  exact (Cut.full l).congr (h.src.mono fun _ => congrArg _)

theorem cut_self {a : ∀ i, (C i).Cut} (ha : ∀ᶠ i in (U : Filter ι), a i ≤ (x i).full) :
    l.Cut a (l.cut a) :=
  l.cut_self ((ha.and h.src).mono fun _ hi => hi.2.symm ▸ hi.1)

theorem cut_val (a : ∀ i, Iic (x i).full) :
    l.Cut (fun i => (a i).val) (l.cut (fun i => (a i).val)) :=
  h.cut_self (.of_forall fun _ => (a _).property)

theorem lift_cut {a : ∀ i, (C i).Cut} {A} (ha : l.Cut a A) :
    ∃ b : ∀ i, Iic (x i).full, (∀ᶠ i in (U : Filter ι), a i = (b i).val) ∧
      l.Cut (fun i => (b i).val) A := by
  let b i : Iic (x i).full := ⟨a i ⊓ (x i).full, show a i ⊓ (x i).full ≤ (x i).full from inf_le_right⟩
  have e : ∀ᶠ i in (U : Filter ι), a i = (b i).val :=
    (h.host ha).mono fun _ hi => (inf_eq_left.mpr hi).symm
  exact ⟨_, e, ha.congr e⟩

variable [D.Length] [F.LengthPreserving]

theorem valCone : ValCone U (fun i => (x i).full) X.full l.Cut :=
  { l.valCone with
    top := h.full
    src := h.host
    tgt := h.le_full
    exists_rep ha := ⟨_, h.cut_self ha⟩ }

variable [D.Complete]

@[expose]
def rankCone :
    RankCone U (fun i => Iic (x i).full) (Iic X.full) where
  lim a := ⟨_, h.le_full (h.cut_val a)⟩
  nonneg := h.valCone.nonneg
  tendsto_len a := h.valCone.tendsto_len (h.cut_val a)
  lim_bot := Subtype.ext h.valCone.bot.eq
  lim_top := Subtype.ext h.valCone.top.eq
  lim_inf a b := Subtype.ext (h.valCone.inf (h.cut_val a) (h.cut_val b)).eq
  lim_sup a b := Subtype.ext (h.valCone.sup (h.cut_val a) (h.cut_val b)).eq

theorem cut_lim (a : ∀ i, Iic (x i).full) :
    l.Cut (fun i => (a i).val) (h.rankCone.lim a).val :=
  h.cut_val a

theorem rep_iff {a : ∀ i, Iic (x i).full} {A : Iic X.full} :
    h.rankCone.Rep a A ↔ l.Cut (fun i => (a i).val) A.val :=
  ⟨fun e => (show h.rankCone.lim a = A from e) ▸ h.cut_lim a, fun ha => Subtype.ext ha.eq⟩

theorem lift_rep {a : ∀ i, (C i).Cut} {A : Iic X.full} (ha : l.Cut a A) :
    ∃ b : ∀ i, Iic (x i).full, (∀ᶠ i in (U : Filter ι), a i = (b i).val) ∧ h.rankCone.Rep b A := by
  obtain ⟨b,e,hb⟩ := h.lift_cut ha
  exact ⟨b,e,h.rep_iff.mpr hb⟩

theorem rankCone_surjective [F.CutSurj] : Function.Surjective h.rankCone.lim := by
  intro A
  have hA : A.val ≤ l.tgt.full := by rw [h.tgt]; exact A.property
  obtain ⟨a,-,ha⟩ := l.cut_surj_all hA
  obtain ⟨b,-,hb⟩ := h.lift_rep ha
  exact ⟨b,hb⟩

end Endpoints
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
