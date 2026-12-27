module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Interlock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic

/-!
# Consequences for centrality of events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Category* A] [Preadditive M] [Abelian A] [LengthInf A]
local notation "T" => Twist I (RefinedPole p) Seam
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}

open PhaseActions

variable {i : I}


lemma Shaded.interlock (S : PhaseSetting X Q)
    {E : Events (Phase p) (TowerEnd X [expPin p i 1])} (h : Shaded E) (s) :
    TowerEnd.Interlock (E s) := by
  by_cases hs : MeasurableSet s
  · intro qs rs _ hr l r d f
    obtain ⟨u,hu⟩ := exists_duration qs l
    obtain ⟨v,hv⟩ := exists_duration rs r
    exact (h hs u qs l hu).natural_sat (h hs v rs r hv)
      (S.cart_piece i rs hr s u v) (S.cart_piece i rs hr s v u) f
  · rw [Events.not_measurable E hs]
    exact .zero


variable {J : Type} [Finite J]
private lemma dedup_union {ι α : Type*} [DecidableEq ι] (i : ι) (l : List ι) (f : ι → α) (P : α → Prop) :
    (∀ x ∈ (i::l).dedup.map f, P x) ↔ (∀ x ∈ l.map f, P x) ∧ (∀ x ∈ [f i], P x) := by
  rw [and_comm]
  simp [or_imp, forall_and]


/-- An interlocking operation regular at a footprint commutes with
any operator living along one other phase axis. -/
lemma PhaseSetting.comm_single (S : PhaseSetting X Q)
    (l : List I) {a : TowerEnd X (l.map fun j => expPin p j 1)} (h : TowerEnd.Interlock a)
    {ps : List (Cut (Twist I (RefinedPole p) Seam))}
    (i : I) (hp : ∀ qs, Live X ps qs ↔ Live X [expPin p i 1] qs)
    (b : TowerEnd X ps) :
    TowerEnd.Comm a b := by
  apply h.comm (us := (i::l).dedup.map fun j => expPin p j 1)
  · intro qs
    rw [hp]
    exact dedup_union i l _ _
  · exact S.setting.regular_level (S.regular_exp_list _ (List.nodup_dedup _) _)

lemma PhaseSetting.comm_axes_single (S : PhaseSetting X Q)
    {e : J ↪ I} {a : TowerEnd X (axes p e)} (h : TowerEnd.Interlock a)
    {ps : List (Cut (Twist I (RefinedPole p) Seam))}
    (i : I) (hp : ∀ qs, Live X ps qs ↔ Live X [expPin p i 1] qs)
    (b : TowerEnd X ps) :
    TowerEnd.Comm a b := by
  have f : axes (S := Seam) p e =
      ((order J).map e).map (fun j => expPin p j 1) := by rw [List.map_map]; rfl
  revert a
  rw [f]
  intro a h
  exact S.comm_single _ h i hp b


namespace PhaseEvents.Measured

variable [Q.Additive] {E : PhaseEvents p X}
variable (S : E.Measured Q)
include S

lemma event_interlock (i : I) (s) : TowerEnd.Interlock (E.event i s) :=
  (E.shaded i).interlock S.toPhaseSetting _

lemma joint_interlock (a : J ↪ I) (s) : TowerEnd.Interlock (E.joint a s) := by
  let := TowerEnd.rank Q X (axes p a)
  refine (S.joint_countable a).all MeasurableSpace.pi_eq_generateFrom_projections
    TowerEnd.Interlock .zero ?_ ?_ (fun _ _ => TowerEnd.Interlock.mul) ?_ s
  · rintro _ ⟨j,t,ht,rfl⟩
    change TowerEnd.Interlock (E.joint a ((fun f => f j) ⁻¹' t))
    rw [E.joint_event a j ht]
    exact (S.event_interlock _ _).widen _
  · intro b hb
    rw [sub_eq_add_neg]
    exact .add .one hb.neg
  · intro f b hf h
    exact (S.setting.isClosed_interlock _).mem_of_tendsto hf (Eventually.of_forall h)

lemma pair_interlock {i j : I} (h : i ≠ j) (s) : TowerEnd.Interlock (E.pair h s) := by
  by_cases hs : MeasurableSet s
  · rw [pair_eq E h hs]
    exact (S.joint_interlock _ _).widen _
  · rw [Events.not_measurable _ hs]
    exact .zero


variable {d : Twist I (RefinedPole p) Seam}

lemma event_commSat (i : I) (s) (f : Sat X X d) : TowerEnd.CommSat (E.event i s) f :=
  (S.event_interlock i s).commSat (S.setting.regular_level (S.toPhaseSetting.regular_exp i 1)) f

lemma joint_commSat (a : J ↪ I) (s) (f : Sat X X d) : TowerEnd.CommSat (E.joint a s) f :=
  (S.joint_interlock a s).commSat (S.setting.regular_level (S.toPhaseSetting.regular_axes a)) f

lemma pair_commSat {i j : I} (h : i ≠ j) (s) (f : Sat X X d) : TowerEnd.CommSat (E.pair h s) f :=
  (S.pair_interlock h s).commSat (S.setting.regular_level (S.toPhaseSetting.regular_pair h)) f

end PhaseEvents.Measured
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
