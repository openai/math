module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs

/-!
# Mesh events from two Boolean actions

We only need the clopens of the place space, and finite additivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

open TopologicalSpace

variable {p : Nat.Primes} {R : Type*} [Ring R]

structure Dial (p : Nat.Primes) (R : Type*) [Ring R] where
  time : Events ℝ R
  place : Clopens (PhasePlace p) → R
  range : time (Set.Ico 0 (Phase.period p)) = 1
  commute (S U) : Commute (place S) (time U)
  top : place ⊤ = 1
  compl (S) : place Sᶜ = 1 - place S
  meet (S T) : place (S ⊓ T) = place S * place T

namespace Dial
variable (F : Dial p R) {n m : ℕ}

/-- Projector of one mesh event. -/
def event (B : PhaseBlock p n) := F.time B.times * F.place B.places

theorem bot : F.place ⊥ = 0 := by simpa [F.top] using F.compl ⊤

theorem join (S T) : F.place (S ⊔ T) = F.place S + F.place T - F.place S * F.place T := by
  rw [← compl_compl (S ⊔ T), compl_sup, F.compl, F.meet, F.compl, F.compl]
  noncomm_ring

theorem mul (B : PhaseBlock p n) (C : PhaseBlock p m) :
    F.event B * F.event C = F.time (B.times ∩ C.times) * F.place (B.places ⊓ C.places) := by
  rw [F.time.inter B.measurableSet_times C.measurableSet_times, F.meet]
  exact (F.commute _ _).mul_mul_mul_comm _ _

theorem idem (B : PhaseBlock p n) : F.event B * F.event B = F.event B := by
  rw [mul, Set.inter_self, inf_idem]; rfl

theorem absorb_left (B : PhaseBlock p n) (h : m ≤ n) :
    F.event (B.lower h) * F.event B = F.event B := by
  rw [mul, Set.inter_eq_self_of_subset_right (B.times_lower h), inf_eq_right.mpr (B.places_lower h)]
  rfl

theorem absorb_right (B : PhaseBlock p n) (h : m ≤ n) :
    F.event B * F.event (B.lower h) = F.event B := by
  rw [mul, Set.inter_eq_self_of_subset_left (B.times_lower h), inf_eq_left.mpr (B.places_lower h)]
  rfl

theorem orth {B C : PhaseBlock p n} (h : B ≠ C) : F.event B * F.event C = 0 := by
  rw [mul]
  rcases Set.eq_empty_or_nonempty (B.times ∩ C.times) with e|⟨t, htB, htC⟩
  · rw [e, Events.empty, zero_mul]
  rw [show B.places ⊓ C.places = ⊥ from ?_, F.bot, mul_zero]
  refine le_bot_iff.mp ?_
  intro w hw
  exact (h (PhaseBlock.eq_of_mem (x := (t,w)) ⟨htB,hw.1⟩ ⟨htC,hw.2⟩)).elim

theorem zero_of_zero_place (n) (x : R)
    (h : ∀ B : PhaseBlock p n, x * F.place B.places = 0) : x = 0 := by
  classical
  have k (s : Finset (PhaseBlock p n)) : x * F.place (s.sup PhaseBlock.places) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [F.bot]
    | @insert B s _ ih =>
      rw [Finset.sup_insert, F.join, mul_sub, mul_add, ← mul_assoc, h, ih]; simp
  have e : (Finset.univ : Finset (PhaseBlock p n)).sup PhaseBlock.places = ⊤ := by
    apply top_le_iff.mp
    intro w _
    let B := PhaseBlock.of n 0 w ⟨le_rfl, Phase.period_pos _⟩
    exact (show B.places ≤ _ from Finset.le_sup (f := PhaseBlock.places) (Finset.mem_univ B))
      (show w ∈ B.places from rfl)
  simpa [e, F.top] using k Finset.univ

theorem zero_of_zero_time (n) (x : R)
    (h : ∀ B : PhaseBlock p n, x * F.time B.times = 0) : x = 0 := by
  classical
  have k (s : Finset (PhaseBlock p n)) : x * F.time (⋃ B ∈ s, B.times) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert B s _ ih =>
      have hm : MeasurableSet (⋃ C ∈ s, C.times) :=
        .iUnion fun _ => .iUnion fun _ => PhaseBlock.measurableSet_times _
      rw [Finset.set_biUnion_insert, F.time.union B.measurableSet_times hm,
        F.time.inter B.measurableSet_times hm, mul_sub, mul_add, ← mul_assoc, ih, h]
      simp
  have e : (⋃ B : PhaseBlock p n, B.times) = Set.Ico 0 (Phase.period p) := by
    refine Set.Subset.antisymm (Set.iUnion_subset PhaseBlock.times_subset_window) fun t ht => ?_
    let w := (Phase.of p ⟨0,1⟩).place
    exact Set.mem_iUnion.mpr ⟨PhaseBlock.of n t w ht, ht, rfl⟩
  simpa [e,F.range] using k Finset.univ

theorem zero_of_zero_event (n) (x : R)
    (h : ∀ B : PhaseBlock p n, x * F.event B = 0) : x = 0 := by
  refine F.zero_of_zero_time n x fun B => F.zero_of_zero_place n _ fun C => ?_
  rw [mul_assoc]
  exact h ⟨B.tc,C.pc,B.ht,C.hp⟩

theorem full (n) : ∑ B : PhaseBlock p n, F.event B = 1 := by
  rw [← sub_eq_zero]
  apply F.zero_of_zero_event n
  intro C
  rw [sub_mul, Finset.sum_mul, one_mul, Finset.sum_eq_single_of_mem C (Finset.mem_univ _)
    (fun _ _ h => F.orth h), F.idem, sub_self]

def map {S : Type*} [Ring S] (f : R →+* S) : Dial p S where
  time := F.time.map f
  place s := f (F.place s)
  range := by simp [F.range]
  commute s t := (F.commute s t).map f
  top := by simp [F.top]
  compl s := by simp [F.compl]
  meet s t := by simp [F.meet]

theorem map_event {S : Type*} [Ring S] (f : R →+* S) (B : PhaseBlock p n) :
    (F.map f).event B = f (F.event B) :=
  (f.map_mul ..).symm

end Dial

variable {I : Type} [Finite I] {b : ℝ}
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}

def sectorDown (p : Nat.Primes) (b : ℝ) (X : Sh (Option I) (Root I) (Obj C))
    (S : Clopens (PhasePlace p)) (D : Root I) :=
  QSlot.inc (Rows p b X) (wsector S none (dur p b)) D

namespace Dial

variable (F : Dial p (End (Rows p b X)))

def Zeros : Prop :=
  ∀ S D, sectorDown p b X S D ≫ (F.place S).app D = 0

def reel (hz : F.Zeros) : Reel p b X where
  read D n := {
    e B := (F.event B).app D
    idem B := congrArg (fun e => e.app D) (F.idem B)
    orth h := congrArg (fun e => e.app D) (F.orth h.symm)
    full := by
      let L := (evaluation _ (Obj C)).obj D
      change ∑ B : PhaseBlock p n, L.map (F.event B) = _
      rw [← Functor.map_sum]
      exact (congrArg L.map (F.full n)).trans (L.map_id _) }
  natural h B := ((F.event B).naturality h).symm
  absorb_left D h B := congrArg (fun e => e.app D) (F.absorb_right B h)
  absorb_right D h B := congrArg (fun e => e.app D) (F.absorb_left B h)
  wedge_zero D B := by
    rw [wedge_val]
    change sectorDown p b X B.places D ≫ (F.place B.places).app D ≫ (F.time B.times).app D = 0
    rw [← Category.assoc, hz, zero_comp]

end Dial
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
