module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Pay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.Correct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Planner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Program
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-!
Reflection compilation: estimates and conclusion.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler

open Compress Params Fintype Filter
open scoped Classical

variable (k s c : ℕ) (a : ℚ) (ha : 0 < a) (ha' : a < 1/10000)
variable (p : Params)

def patLim := 2^(p.n*p.portCount)

def profileLim := 2^(Stream.descSize p) * patLim p

local macro "rate" : tactic => `(tactic|
  grow [patLim, profileLim, taskLimit, trafficLimit, budget, allowance, reserve, sbits, headerBits, Stream.descSize,
    portCount, wordMax, statMax, railRows, tapeRows, litRows, cableRows])

local macro "cards" : tactic => `(tactic|
  simp only [Loc, MetaBit, Line, RailQ, spools, Spool, Panel, CableLocal, CableBase, WordPage, TapeLocal, TapeBase,
    LitLocal, LitBase, RailLocal, RailBase, Hi, Binary.card, card_fin, card_sum, card_prod,
    StaticQ, Static, TapeRows, LitRows, EndPt, Worker, card_bool, Relay.Pair, card_option])

lemma descLim : card (Desc p) ≤ 2^(Stream.descSize p) :=
  Stream.box_desc.thin.card

lemma pat (h : p.k*2+1+1 ≤ 2^p.n) : card (p.Port → Kind p) ≤ patLim p := by
  rw [card_fun,card_fin,patLim,pow_mul,card_option,card_option,card_prod,card_bool,card_fin]
  exact Nat.pow_le_pow_left h _

lemma smallProfile (h : p.k*2+1+1 ≤ 2^p.n) : card (Profile p) ≤ profileLim p := by
  rw [card_prod]
  exact Nat.mul_le_mul (descLim p) (pat p h)

/-- The traffic part of relay Light. -/
lemma trafficCost (r : p.SocketSizes) :
    8 * trafficLimit p ≤ p.T * (p.T * card (Panel p)) := by
  cards
  rw [trafficLimit, ← r.cableRows, Nat.div_div_eq_div_mul, pow_add, H, Q]
  let m := 2^p.s * p.q
  let x := p.T * (p.T * (p.cableRows * 2^p.rHi * p.w))
  have pos : 0 < m := mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [show 2^p.s * 2^5 * p.q = m*32 by unfold m; ring]
  suffices 8 * (m*x / (m*32)) ≤ x by
    convert this using 3
    unfold x m
    ring
  rw [Nat.mul_div_mul_left _ _ pos]
  exact (Nat.mul_le_mul_right _ (show 8 ≤ 32 by decide)).trans (Nat.mul_div_le _ _)

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
include ha ha' in
lemma capacity_OK : ∀ᶠ n in large, Room (Params.mk k a s c n) := by
  abegin n 24 =>
    let p := Params.mk k a s c n
    have sock : p.SocketSizes := by
      abig
      exact (preparation k s c a).mono (fun _ h ↦ h.1)
    have bi : imbalance p ≤ p.T * (profileLim p * p.h^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (smallProfile _ (by rate)))
    change Room p
    constructor
    · exact ⟨by rate,by rate,by rate⟩
    · rate
    · rate
    · rate
    · rw [total,pinLimit,_root_.ite_eq_left rfl]
      refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left bi _) _)).trans ?_
      cards; rate
    · cards
      have gap : imbalance p ≤ p.T * (p.tapeRows * 2^p.rHi) := bi.trans (by rate)
      refine (Nat.add_le_add_left gap _).trans ?_
      rw [extCount,← mul_add,← add_mul,Nat.sub_add_cancel sock.tapeRows_le]
    · rw [total,pinLimit,_root_.ite_eq_right (by decide),← add_assoc]
      have split (x y z : ℕ) : 8*y ≤ z → 8*x ≤ z → 4*(x+y) ≤ z := by omega
      apply split _ _ _ (trafficCost p sock)
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_left bi _) _)).trans
        (by cards; rate)
    · cards; rate

lemma vars {A V : Type} [Fintype A] [Fintype V] (m : Plate.Typed p A V p.StaticQ) :
    card V ≤ taskLimit p * p.portCount := by
  choose a i ref using m.property.has_var
  have inj : Function.Injective (fun v ↦ (a v,i v)) := by
    intro u v e
    obtain ⟨e,f⟩ := Prod.mk.inj e
    have r := ref u
    rw [e,f,ref] at r
    exact (Sum.inl.inj (Option.some.inj r)).symm
  refine (card_le_of_injective _ inj).trans ?_
  rw [card_prod,card_fin]
  exact Nat.mul_le_mul_right _ (tasks_le m.property)


def SpaceAll (b : Board) :=
  ∀ (A V : Type) [Fintype A] [Fintype V], Plate.Typed p A V p.StaticQ →
    Space b p A V ∧ card (Name p V) < 2^(2*p.h)

include ha ha' in
lemma planner_OK : ∀ᶠ n in large, let p := Params.mk k a s c n
    ∀ b : Board, b.H = p.h^3 → p.B ≤ b.M → SpaceAll p b := by
  abegin n 40 =>
    intro p b hb mb A V i j m
    have sm : SmallMachine p := by abig; exact small_machine k s c a ha ha'
    have kn : p.k*2+1+1 ≤ 2^p.n := by rate
    have size : p.T * budget p ≤ b.M := le_trans (by rate) mb
    constructor
    · constructor
      · rw [Nat.card_eq_fintype_card]
        exact (tasks_le m.property).trans (le_trans (by rate) mb)
      · rw [Nat.card_eq_fintype_card]
        exact (vars p m).trans (le_trans (by rate) mb)
      · rw [Nat.card_eq_fintype_card]
        exact le_trans (by cards; rate) mb

      · rw [Nat.card_eq_fintype_card,card_prod,card_fin]
        exact (Nat.mul_le_mul_left _ sm.slots).trans size
      · rw [Nat.card_eq_fintype_card]
        exact le_trans (by cards; rate) mb
      · rw [Nat.card_eq_fintype_card,card_prod,card_fin]
        have s := sm.sites
        rw [card_sum] at s
        exact (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right ..) s)).trans size
      · rw [Nat.card_eq_fintype_card]
        exact le_trans (by cards; rate) mb
      · exact le_trans (by rate) mb
      · rw [Nat.card_eq_fintype_card]
        exact le_trans (by cards; rate) mb
      · exact le_trans (by rate) mb
      · rw [hb]; rate
      · rw [extCount]; exact le_trans (by rate) mb
      · rw [hb]; rate
      · rw [hb]; rate
      · rw [hb]; rate
      · rw [hb]; rate
      · rw [hb]; rate
      · rw [hb]; exact fun i ↦ (sm.cap_le i).trans (by rate)
      · rw [hb]; rate
      · rw [Nat.card_eq_fintype_card]
        exact (descLim p).trans (le_trans (by rate) mb)
      · rw [Nat.card_eq_fintype_card]
        exact (pat p kn).trans (le_trans (by rate) mb)
      · rw [Nat.card_eq_fintype_card]
        exact (smallProfile p kn).trans (le_trans (by rate) mb)
      · exact Stream.box_desc.thin.mono (by rw [hb]; rate)
    · rw [card_prod,card_sum]
      refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (vars p m) _)).trans_lt ?_
      cards; rate

def fuel := powS p.n 1 1 (-(4/10)) 0

set_option exponentiation.threshold 16511 in
lemma board_OK : ∀ᶠ n in large, let p := Params.mk k a s c n
    ∃ b : Board, b.H = p.h^3 ∧ p.B ≤ b.M ∧ b.tier 250 ≤ fuel p := by
  abegin n =>
    intro p
    have h : 2^20 ≤ p.h^3 := by rate
    have d : 128 ≤ 16384 := by decide
    have m : 1 ≤ p.B := by rate
    have cap : (p.h^3)^16511 * p.B^(16511/16384) < 2^(p.h^3) := by
      rw [show 16511/16384 = 1 by rfl,pow_one]; rate
    let b := Board.ofDiv _ _ _ h d m cap
    have bh : b.H = p.h^3 := Board.ofDiv_H ..
    refine ⟨b,bh,?_,?_⟩
    · rw [Board.M,Board.ofDiv_W,show 16384/16384 = 1 by rfl,pow_one]
      exact Nat.le_mul_of_pos_left _ (by rate)
    · rw [Board.tier,bh,Board.L,Board.ofDiv_W,show 16511/16384 = 1 by rfl,pow_one,fuel]
      rate

public theorem reflection (k : ℕ) (a : ℚ) (s c : ℕ) (ha : 0 < a) (ha' : a < 1/10000) :
    ∀ᶠ n in large, let p := Params.mk k a s c n
      p.SocketSizes ∧ p.HasSide ∧ ∃ w : p.Kernel,
        Tagged p.h (p.h * hpow n a) (p.P * hpow n (3*a)) w ∧ p.Reflects w := by
  filter_upwards [preparation k s c a, capacity_OK k s c a ha ha', adequate k s c a ha ha',
    planner_OK k s c a ha ha', board_OK k s c a, Identity.identity_cfg k s c a ha ha']
    with n prep room ok planner offer identityCfg
  intro p
  obtain ⟨w,tag,P⟩ := HW.hardware ok
  obtain ⟨b,h,g,t⟩ := offer
  have space : SpaceAll p b := planner b h g
  refine ⟨prep.1,prep.2,w,tag,identityCfg w P,?_⟩
  intro A V _ _ lut
  by_cases hh : Nonempty (Plate.Typed p A V p.StaticQ)
  · obtain ⟨sp,pigment⟩ := space A V hh.some
    obtain ⟨ins,wi,spec⟩ := P lut
    let pal := Palette.make pigment
    refine ⟨_,(planner_runs sp (fun x ↦ sound room x.1.property _) pal wi).mono t,?_⟩
    intro m y l tape rails
    let r := sound room m.property y
    let ex : Case m.val y := ⟨room.toFields,m.property,r,pal,l,tape,rails⟩
    exact (spec _ _ _ _ _ _ _ r.feasible).trans (ex.correct lut)
  · exact ⟨fun _ ↦ default, (Reads.wired id (.const _)).mono (Nat.zero_le _),
      fun m ↦ (hh ⟨m⟩).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler
