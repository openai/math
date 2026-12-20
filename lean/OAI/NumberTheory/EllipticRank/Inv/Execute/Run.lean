module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Checkpoint
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Equity
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Rebate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable {σ : r.Schedule} {i j k : ℕ} {c : P.Cargo}

/-- Cargo control along scheduled route. -/
structure Range (σ : r.Schedule) (c : P.Cargo) : Prop where
  on : B.On c
  card : c.card ≤ P.s.T^40
  vol : volume c ≤ 2 * σ.tank

theorem range_of_route (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) :
    Range σ c :=
  ⟨p.on σ.on,(σ.route_card p hi hj).trans (by pay),p.vol.trans_le σ.vol⟩

/-- Maintain simulation invariant across route step:
batch the job pool copies and carry; hence choose presentation and execute;
use equity update with net risk covered and target rebate bound. -/
theorem Checkpoint.step (game : r.Threat E) (fast : Bool) (m : ℕ) (carry : P.Cargo)
    (one : fast = false → m = 1) (lo : 0 < m) (hi : m ≤ σ.units)
    (few : i ≤ σ.units) (runs : count fast k ≤ P.s.l^2)
    (input : Range σ (carry + (m * stride P) • r.load fast))
    (output : Range σ (carry + (m * stride P) • r.unload fast))
    (prev : s.Checkpoint σ i j k x (carry + (m * stride P) • r.load fast)) :
    ∃ y, s.Checkpoint σ (slow fast i) (many fast m j) (count fast k) y
      (carry + (m * stride P) • r.unload fast) := by
  have hk : k ≤ P.s.l^2 := (Nat.le_add_right ..).trans runs
  have n := prev.near few hk
  obtain ⟨pad,rfl⟩ := SlotList.bag_onto carry
  rw [add_comm] at input prev
  rw [add_comm] at output ⊢

  let M := m * stride P
  have low : P.s.T^12 ≤ M := by unfold M stride; pay [lo]
  have high : M ≤ P.s.T^30 := by unfold M stride; pay [hi,σ.few]
  let p := s.batch r fast M pad
  have on := input.on.sub le_add_self
  have size : pad.size ≤ P.s.T^40 :=
    pad.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans input.card)
  have cover := s.batch_cover r fast M pad high on size

  have act := s.batch_act r fast M pad
  have b : s.Frame p.b := s.frame act.1 input.on input.card
  have d : s.Frame p.result := s.frame act.2 output.on output.card
  have vol : p.shape.vol ≤ 2 * σ.tank := act.1.vol.trans_le input.vol
  -- Present against the batch's own input; execute; present output.
  obtain ⟨a,free,q,err,-⟩ := prev.holds p.b act.1
  obtain ⟨y,z,t,g⟩ := Seal.act (prev.close_enough few hk) free b d
    (by pay [vol,σ.tank_le])
  refine ⟨y,(prev.close.trans g.below).mono (by pay [count_inc fast i k]),
    prev.gap.zero_trans g.gap,Seal.holds (t.one p.shape) p.result act.2 g.post ?_ ?_
      (fun _ => g.heroes)⟩

  · -- Compare against new allowance, first still valued with old target.
    refine le_trans ?_ (s.allowance_mono σ _ _ _ n g.gap)
    rw [allowance_step _ _ _ _ _ _ _ _ one]
    refine le_trans ?_ (add_le_add (sub_le_sub (add_le_add q le_rfl) le_rfl) le_rfl)
    refine g.equity σ.tank_ge vol n b d (err.trans (haze_le few hk)) runs ?_ cover ?_
    · split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (s.resets_nn r)
    · have rebate := n.rebate M pad game fast low high b
      by_cases f : fast
      · exact Or.inr ⟨by simp [count,f],rebate⟩
      · exact Or.inl ⟨by simp [count,f],by simp [f]⟩
  · rw [haze_step]
    exact (g.we_step σ.tank_ge vol).trans (add_le_add err le_rfl)

variable (s σ)

/-- Iterate checkpoints along route. -/
theorem run (game : r.Threat E)
    (seed : s.Checkpoint σ 0 0 0 s.base σ.first)
    (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) (hk : k ≤ P.s.l^2) :
    ∃ x, s.Checkpoint σ i j k x c := by
  induction p with
  | nil => exact ⟨_,seed⟩
  | @step i j k fast m pos one carry p ih =>
    have li : i ≤ σ.units := (Nat.le_add_right ..).trans hi
    have lj : j ≤ σ.units := (Nat.le_add_right ..).trans hj
    obtain ⟨x,h⟩ := ih li lj ((Nat.le_add_right ..).trans hk)
    have le : m ≤ σ.units := by cases fast <;> simp at * <;> omega
    exact h.step game fast m carry one pos le li hk (range_of_route p li lj)
      (range_of_route (.step fast m pos one carry p) hi hj)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
