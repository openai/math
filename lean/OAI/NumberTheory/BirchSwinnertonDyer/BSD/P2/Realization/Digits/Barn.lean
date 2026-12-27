module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.SectorAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Season.Roof

/-!
# Over all positive moduli
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R} {P Q : Systems R}
variable {m : ℕ} [NeZero m] {I : Type} [Finite I] {A : Subobject (Power (R.Wmod m) I)}

lemma joint_mono (h : P ≤ Q) (m : ℕ) [NeZero m] : joint P m ≤ joint Q m :=
  fun _ _ _ g => (joint_good _).mpr fun p => h p _ ((joint_good _).mp g p)

omit [NeZero m] in
lemma project_move (γ : R.Γ) (p : Nat.Primes) (A : Subobject (Power (R.Wmod m) I)) :
    project p (moveSub γ A) = moveSub γ (project p A) := (move_push ..).symm

lemma pinned_project (S) :
    (pinned R S m).Good A ↔ ∀ p, (pinned R S _).Good (project p A) := by
  constructor
  · intro h p γ hg
    change moveSub _ _ = _
    rw [← project_move, show moveSub γ A = A from h γ hg]
  · intro h γ hg
    change moveSub _ _ = _
    exact project_inj fun p => by rw [project_move]; exact h p γ hg

namespace Season

variable (b : Season R) {S T : Set ℝ}

/-- The finite part of the palette. -/
def system (m : ℕ) [NeZero m] (S : Set ℝ) :=
  joint (b.assign S).1 m

theorem system_prime (p : Nat.Primes) (j : ℕ) (S) :
    b.system (p.val ^ j) S = (b.assign S).1 p j := joint_prime ..

lemma system_good :
    (b.system m S).Good A ↔
      ∀ p, ((b.assign S).1 p (height m p)).Good (project p A) := joint_good _

lemma mem_system {x : At R m} :
    x ∈ (b.system m S).maps ↔
      ∀ p, R.red (factor m p) x ∈ ((b.assign S).1 p (height m p)).maps := joint_maps ..

theorem system_mono (m : ℕ) [NeZero m] : Monotone (b.system m) :=
  fun _ _ h => joint_mono (b.mono h).1 _

theorem system_full (m : ℕ) [NeZero m] (S) : b.system m S ≤ b.full.system m S :=
  joint_mono (b.le_full S).1 _

theorem system_paint (m : ℕ) [NeZero m] (S) : b.system m S ≤ Paint R m := by
  rw [← joint_paint]
  exact joint_mono (b.paint S).1 _

theorem system_fixed (h : (b.system m S).Good A) :
    (pinned R S m).Good A :=
  (pinned_project _).mpr fun p => (b.fixed S).1 p _ (b.system_good.mp h p)

theorem system_of_fixed (ct : T.Countable) (h : (b.system m S).Good A)
    (ht : (pinned R T m).Good A) : (b.system m T).Good A :=
  b.system_good.mpr fun p => b.good_of_fixed ct (b.system_good.mp h p) ((pinned_project _).mp ht p)

theorem system_small (h : (b.system m S).Good A) :
    OnCountable S (fun T => (b.system m T).Good A) :=
  (OnCountable.all (fun p => b.good_small (b.system_good.mp h p))
    (fun _ _ _ le g => (b.mono le).1 _ _ g)).imp (fun _ _ => b.system_good.mpr)

theorem system_inter (m : ℕ) [NeZero m] (S T) :
    b.system m (S ∩ T) = b.system m S ⊓ b.system m T := by
  refine le_antisymm
    (le_inf (b.system_mono m Set.inter_subset_left) (b.system_mono m Set.inter_subset_right)) ?_
  intro I _ A h
  obtain ⟨hs,ht⟩ := PPSystem.inf_good.mp h
  exact intersect R (fun U => (b.system m U).Good A)
    (fun _ _ le hu => b.system_mono m le hu)
    (fun _ => b.system_small) (fun _ => b.system_fixed) (fun _ => b.system_of_fixed) hs ht

theorem system_move (γ : R.Γ) (h : (b.system m S).Good A) :
    (b.system m (R.axis γ '' S)).Good (moveSub γ A) := by
  refine b.system_good.mpr fun p => ?_
  rw [project_move]
  exact (b.move S γ).1 p _ (b.system_good.mp h p)

theorem system_preserved (d : Disjoint S T) {x : At R m} (hx : x ∈ (b.system m S).maps)
    (h : (b.system m T).Good A) :
    Preserves x.asHom A :=
  preserves_of_projects _ fun p =>
    (b.cross d.symm).stable (b.mem_system.mp hx p) (b.system_good.mp h p)

theorem system_watch (bg : b.guard = true) (ct : T.Countable) (d : Disjoint S T)
    {g : Word R} {i : Integral g} (s : Spectator T i)
    (h : (b.system m S).Good A) :
    Preserves (ink m i).asHom A := by
  refine preserves_of_projects _ fun p => ?_
  rw [ink_red]
  exact (b.watch bg ct d s).stable p _ (b.system_good.mp h p)

theorem system_red {n} [NeZero n] (d : n ∣ m) {x : At R m} (hx : x ∈ (b.system m S).maps) :
    R.red d x ∈ (b.system n S).maps :=
  joint_red _ (fun _ _ _ => (b.firm S).red) d x hx

theorem system_safe (cs : S.Countable) (p : Nat.Primes) (j : ℕ) :
    safePP R b.guard S (p.val^j) ≤ b.system _ S := by
  rw [b.system_prime]
  exact b.license cs p j

theorem system_iron (cs : S.Countable) (h : Iron S A) :
    (b.system m S).Good A := by
  refine b.system_good.mpr fun p => ?_
  rw [← b.system_prime]
  exact b.system_safe cs p _ (h.project p).safe

end Season

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
