module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Refinable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Zoom
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Equal-width amplification via the mega realization

We realize a mega containing both given wires (both resized to width 1)
and use the hub isomorphism of `Packet.Mega.Wires`. The ports from these
wires into the hub now give a link in the extended arithmetic.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack

open Packet

@[expose] def UplinkWide {R : Arith} {I : Type} (a b : Stack R I) : Prop :=
  ∃ (S : Arith) (m : Arith.Map R S),
    S.Ambient ∧ m.Strong ∧ Refinable m ∧ (a.map m).Link (b.map m)

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {m : PrimeMotion P G}

private theorem carried
    {W : Wires R} {M : Mega W} {T : Stage G ℝ M.space}
    (h : M.Full T)
    (Q : ℕ → EpochWire R G)
    (plug : (n : ℕ) → BPort (Q n).bundle (W.bundle (.inl n)))
    (act : M.Active T (fun n f => (plug n).cut ((Q n).slot f)))
    (p : Pack) :
    ∃ u : BPort (M.m.bundle (Q p.level).bundle) M.hub,
      ∀ f, u.cut (M.m.g.sub ((Q p.level).slot f)) = M.repCut (T.slot p (.single 0 f)) := by
  refine ⟨((plug p.level).map M.m.bundleT).trans (M.land p.wire.place),fun f => ?_⟩
  erw [Port.cut_trans, ← act p f, h.toValid.repCut_putCut]
  exact congrArg (M.land p.wire.place).cut ((plug p.level).cut_map M.m _)

variable [T2Space G] [SecondCountableTopology G]
  [R.Ambient] [Stabilization] [FlatIso] [RefinableTheory]
  (reservoir : ∀ x : ℝ, 0 < x → ∃ A : R.Bundle, A.Neutral ∧ A.rank = x)
  (hm : m.Valid) (hh : m.Horizon)

include reservoir hm hh

private theorem link_levels
    (Q : ℕ → EpochWire R G) (good : ∀ n, (Q n).Good m (levelWidth n)) :
    UplinkWide ⟨(Q 0).bundle,(Q 0).slot⟩ ⟨(Q 1).bundle,(Q 1).slot⟩ := by
  choose D neutral Dr using fun n => reservoir _ (inv_pos.mpr (good n).rank_pos)
  let ix : Tag → ℕ := Sum.elim id (fun _ => 0)
  let B n := (Q n).bundle.tensor (D n)
  have rank (n) : (B n).rank = 1 := by
    have r : (B n).rank = (Q n).bundle.rank * (D n).rank := R.rank_tensor ..
    rw [r, Dr, mul_inv_cancel₀ (good n).rank_pos.ne']
  let W : Wires R := ⟨fun k => B (ix k), fun k => (good _).neutral.tensor (neutral _),
    fun k => by rw [rank]; exact zero_lt_one⟩
  let plug (n) : BPort (Q n).bundle (W.bundle (.inl n)) := Port.binl _ (D n)
  obtain ⟨M,T,r,h,act⟩ := RefinableTheory.factory hm hh Q good W (fun _ => rank _) plug
  let p : Pack := ⟨0,default⟩
  let q : Pack := ⟨1,default⟩
  obtain ⟨e,he⟩ := h.matching (p := p) (q := q) rfl rfl
  obtain ⟨u,hu⟩ := carried h Q plug act p
  obtain ⟨v,hv⟩ := carried h Q plug act q
  refine ⟨_,_,h.ambient,h.strong,r,M.hub,u.trans (.ofIso e),v,h.neutral,h.rank,fun f => ?_⟩
  exact (u.cut_trans _ _).trans (((congrArg (Port.ofIso e).cut (hu f)).trans
    (he _)).trans (hv f).symm)

theorem link_wire {Q Q' : EpochWire R G} {w : ℝ} (h : Q.Good m w) (h' : Q'.Good m w) :
    UplinkWide ⟨Q.bundle,Q.slot⟩ ⟨Q'.bundle,Q'.slot⟩ := by
  let S : ℕ → EpochWire R G := fun n =>
    (if n = 0 then Q else Q').resize ((levelWidth n : ℝ) / w)
  have good (n) : (S n).Good m (levelWidth n) := by
    apply EpochWire.Good.resize_div
    · split <;> assumption
    · exact Nat.cast_pos.mpr (levelWidth_pos _)
  obtain ⟨T,m',ha,hs,ref,A,p,q,n,r,H⟩ := link_levels reservoir hm hh S good
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log ((levelWidth 0 : ℝ) / w)),1)
  refine ⟨T,m',ha,hs,ref,A,p,q,n,r,fun f => ?_⟩
  have hf : (f.zoom z⁻¹).zoom z = f := by simp
  rw [← hf]
  exact H _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet

theorem liftWireAPI_of [Stabilization] [FlatIso] [RefinableTheory] : LiftWireAPI := by
  constructor
  intro R _ _ _ _ P G _ _ _ _ _ _ _ _ m reservoir hm hh Q Q' w h h'
  obtain ⟨_,_,-,-,r,t⟩ := Stack.link_wire reservoir hm hh h h'
  exact r t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
