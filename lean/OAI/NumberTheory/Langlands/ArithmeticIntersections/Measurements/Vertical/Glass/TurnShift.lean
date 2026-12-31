module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Turn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Turn.TurnContract
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.TurnRate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane.Feedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFiber

/-!
Cap-shift estimate by translation gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Even for an invalid oscillator system, ask if the entries at these caps are valid. -/
abbrev Safe (c : LocalScene p N) (M : Osc p L) (d : Penalty) (q : Caps)
    (T : Stamp c.s p N L) :=
  Valid (localBudget c.frame p) (c.frame.src M d q T) (c.frame.dst M d q T)
    T.tag (c.frame.entries M q T)

/-- Change transition from `Z'` to `Z` by `D` at end `k`. -/
structure Rotation (k : End) (K : Kit s p N L) (o : Var) (r : Port)
    (Z Z' D : Signal p L) : Prop where
  good : K.Good
  fresh : o ∉ K.osc.dom
  ready : (K.insert o r Z').Good
  live : K.Live (k.time r) D
  delta : Z = Z' + D

theorem delta_free {M : Osc p L} {o} (ho : o ∉ M.dom)
    {r Z} (h : (M.insert o r Z).Valid) (l) : Free o (Z l) := by
  have hx := h.prior o l
  rw [Osc.insert_delta ho] at hx
  exact hx.mono (by rintro _ ⟨_,h⟩ rfl; exact (lt_irrefl _ h))

variable [Finite L] [Process] [Helpers] {c : LocalScene p N} {k : End}
  {K : Kit c.s p N L} {o : Var} {r : Port} {Z Z' D : Signal p L}

theorem Rotation.turn (h : Rotation k K o r Z Z' D) {d : Penalty} (hd : d o = none)
    (q : Caps) {T : Stamp c.s p N L} (ht : T.Legal (K.insert o r Z').osc) :
    Safe c (K.insert o r Z).osc d q (k.transStamp o D T) ∧
    ∃ (G : Gate c.s p L) (Q : Script G Unit), G.time = k.time r ∧
      Fed (K.insert o r Z') G (fun _ ↦ D) Q ∧ PaidScript c.frame G Q (fun _ ↦ k.b r) ∧
      c.frame.cap c.reader (K.insert o r Z).osc d q (k.transStamp o D T) ≤
        c.frame.dampGate c.reader (K.insert o r Z').osc d T G := by
  let B := (K.insert o r Z').osc
  let W := (K.insert o r Z).osc
  let U := k.transStamp o D T
  obtain ⟨n,hn⟩ := (tame_iUnion (S := fun z : L × T.tag.Val => T.range z.1 z.2)
    (fun _ ↦ ht.tame ..)).degree
  let u : Turn := ⟨k,o,r,n*c.frame.m + max (q.1 o) (q.2 o)⟩
  have hr : B.port u.o = u.r := Osc.insert_port h.fresh
  have fed := u.fed c.frame d q D (K.insert o r Z') hr
    (h.live.extend Kit.sub_insert h.good h.ready)
  have bridge : u.pane.Bridge c.frame B d q T (u.patch D)
      (fun l t i y x ↦ c.frame.entries W q U l t.1 i y.1 x.1) := by
    rintro l t ⟨⟩
    filter_upwards [hn, c.frame.mul_k] with i hi e y x
    symm
    refine u.contract K.osc h.good.toValid h.fresh (congrFun h.delta l)
      (delta_free h.fresh h.ready.toValid l) (free_of_uses h.fresh
        ((h.live.here l).dom h.good.toValid)) c.frame T t i _ _ _ _ ?_
    dsimp only [u]
    rw [add_mul,mul_assoc,e]
    refine add_le_add ((MvPolynomial.degreeOf_le_totalDegree ..).trans
      (hi _ (Set.mem_iUnion.mpr ⟨(l,t),_,_,rfl⟩))) (max_le ?_ ?_)
    · exact ((fits _ _ _ _ x.1.1).le _).trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · exact ((fits _ _ _ _ y.1.1).le _).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have bank : u.pane.bank ⊆ B.dom :=
    Finset.singleton_subset_iff.mpr (show o ∈ (K.osc.insert o r Z').dom by simp)
  obtain ⟨v,le⟩ := bridge.feedback c.readerLaw h.ready.toValid ht bank fed.legal
  obtain ⟨safe,eq⟩ := Helpers.iso (A' := c.frame.src W d q U) (B' := c.frame.dst W d q U)
    (U := U.tag) (g := c.frame.entries W q U)
    c.readerLaw v (.symm (.right _)) (.symm (.right _)) (Equiv.prodPUnit _).symm
    (fun x s t ↦ ⟨fun e ↦ ⟨e, by simp⟩, fun e ↦ e.1⟩)
    (fun t ↦ (add_zero _).symm) (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ rfl)
  exact ⟨safe, _, _, rfl, fed, u.paid _ _ _ _ _ hr hd, eq.le.trans le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
