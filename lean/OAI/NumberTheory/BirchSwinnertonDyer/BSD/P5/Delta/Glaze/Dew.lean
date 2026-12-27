module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ReelAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LagoonAct

/-!
# Sensor phase projections on scalar slots

Joint events read from unary events at each precision:
countable additivity after evaluation, null-event annihilation,
unary compatibility with coefficient actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

open _root_.MeasureTheory MeasureTheory P3 LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type} [Finite I] [LinearOrder I]
  (S : Sense R p I) [Fintype J] {a : J ↪ I}

abbrev sectionRead := sections I _ ⋙ S.apply

section
variable {ps : List (Cut (SBase p I))}

open scoped ERankMetric in
private lemma pond_counted (h : S.Lit 1 (shallow ps) a) (r : QSlot.Regular (S.X 1) (shallow ps)) (t) :
    Counted (fun u => (sectionRead S).map ((h.dawn.mask t).cut u)) := by
  have reg : QSlot.Regular S.mat ps :=
    (QSlot.Regular.reindex (LegTwist.slice 0) r).of_iso S.base.symm
  let := TowerEnd.rank S.apply S.mat (PhaseActions.axes p a)
  have m : S.phaseActs.toPhaseEvents.Measured S.apply := (R.refine p).phase_measured S.n S.B
  exact ⟨(S.phaseActs.joint a).map (TowerEnd.probe S.apply ps h.dawn.live t),
    (m.joint_countable a).map _ (m.setting.continuous_probe reg h.dawn.live t),
    fun u _ => congrArg _ (h.dawn.mask_cut t u)⟩

omit [Fintype J] in
private lemma transfer (h : S.Lit 1 (shallow ps) a) (t u) :
    (h.dawn.mask t).cut u ≫ (S.lagoonAt ps t).hom =
      (S.lagoonAt ps t).hom ≫ (S.masking.mask (shallow ps) a (plain t)).cut u := by
  rw [Sense.masking,S.reel_eq,←Iso.inv_comp_eq]
  rw [←Category.assoc,← Sense.still_mask h,Category.assoc,Iso.inv_hom_id]
  exact Category.comp_id _

end

variable {qs : List (Cut (STw p I))} (h : S.Lit 1 qs a) {z : STw p I} (hz : z.leg = 0)
include h hz

lemma counted (r : QSlot.Regular (S.X 1) qs) :
    Counted (fun u => (sectionRead S).map ((S.masking.mask qs a z).cut u)) := by
  obtain ⟨ps,rfl⟩ := h.bare.exists_shallow
  obtain ⟨t,rfl⟩ := STw.exists_plain hz
  refine (pond_counted S h r t).change ((sectionRead S).mapIso (S.lagoonAt ps t)) ?_
  intro u _
  rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, transfer S h]

lemma null {u} (m : MeasurableSet u) (hu : volume u = 0) :
    (S.masking.mask qs a z).cut u = 0 := by
  obtain ⟨ps,rfl⟩ := h.bare.exists_shallow
  obtain ⟨t,rfl⟩ := STw.exists_plain hz
  rw [← cancel_epi (S.lagoonAt ps t).hom, ←transfer S h, Sense.Dawn.mask_cut,
    S.phaseActs.joint_ae _ m .empty (ae_eq_empty.mpr hu),
    ←h.dawn.mask_cut, MCut.empty, Limits.zero_comp, Limits.comp_zero]

private lemma unary (j : J) {u} (m : MeasurableSet u) :
    (S.masking.mask qs a z).cut (strip j u) =
      (S.lather 1 (h.active j) (SimpleFunc.restrict 1 u)).app z := by
  obtain ⟨ps,rfl⟩ := h.bare.exists_shallow
  obtain ⟨t,rfl⟩ := STw.exists_plain hz
  rw [← cancel_epi (S.lagoonAt ps t).hom, ←transfer S h, Sense.Dawn.mask_cut,
    strip, S.phaseActs.joint_event a j m, ← S.phaseActs.act_indicator _ m]
  exact S.pondAct_lagoon (h.active j) t _

abbrev indicator (u : Set (Phase p)) := Brume.ofMist p (SimpleFunc.restrict 1 u)

lemma stripe (j : J) {u} (m : MeasurableSet u) :
    (S.masking.mask qs a z).cut (strip j u) =
      (S.brume 1 (h.active j) (indicator u)).app z := by
  have red : Brume.red p S.n (indicator u) = SimpleFunc.restrict 1 u := by
    ext x
    by_cases e : x ∈ u <;>
      simp [indicator,Mist.red_apply,SimpleFunc.restrict_apply _ m,e]
  rw [unary S h hz j m, S.brume_apply, red]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze
