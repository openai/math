module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.EllipticRank.Apex.Bank.Ticket
public import OAI.NumberTheory.RankCircuits.Virtual.Arena

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

open Topology

/-- Bank for one engine's endpoint prices: send tune error to zero. -/
lemma earn_literal (good : J.Good) (fit : J.Fits L) (e : Hydro T.E)
    {ts} (g : Valid T.c ts) (finite : ⊥ < T.cost 0)
    {f : I → α → P} (held : ∀ i, T.c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1)
    (q p : ℝ) (eq : T.endpoint ts (Ask J L f) = q) (ep : T.endpoint ts (Full L f) = p) :
    p + J.credit ≤ q + L.cap := by
  let pay δ := p + 4 * F.payoff J.R J.q (fun i => J.h i / 4 - δ)
  have cont : Continuous pay := by unfold pay Fleet.payoff; fun_prop
  have atZero : pay 0 = p + J.credit := by
    unfold pay Stencil.credit Fleet.payoff
    rw [Finset.mul_sum]
    exact congrArg (p+·) (Finset.sum_congr rfl (fun _ _ => by ring))
  rw [←atZero]
  refine le_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr (fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < J.h i / 4 by cash [good.high i])))] with δ dp gt
  obtain ⟨N,⟨r⟩,⟨a⟩⟩ := Lens.refine_score good fit dp
  obtain ⟨_,_,rig⟩ := Reel.exist_rig e g finite held unit q p eq ep r
  exact rig.settle a good fit (fun i => sub_nonneg.mpr (gt i).le)

/-- Average over engines. -/
theorem pool_bank [NumberField K] {B : Config.Costs S K}
    {p : Nat.Primes} {w : FinEmb K p} (O : Pool B w)
    (h : ∀ i, Hydro (O.eng i)) : Bank O.arena := by
  refine ⟨?_⟩
  intro C F I G _ J L good fit α _ _ c ts g f held unit
  change O.price c _ + _ ≤ O.price c _ + _
  unfold Pool.price
  rw [←O.E.const J.credit,←O.E.const L.cap,←O.E.add,←O.E.add]
  have a := O.info (ask_valid J L held g)
  have b := O.info (full_valid L held g)
  refine O.E.mono (b.1.add (.const _)) (a.1.add (.const _)) (fun i => ?_)
  let T : Theater S w α := ⟨c,g.config.good,O.eng i⟩
  obtain ⟨_,eq,_⟩ := O.agree c g.config
  exact earn_literal (T := T) good fit (h i) g
    ((EReal.bot_lt_coe _).trans_eq (eq i).symm) held unit _ _ (a.2 i) (b.2 i)

end OAI.NumberTheory.EllipticRank.Apex
