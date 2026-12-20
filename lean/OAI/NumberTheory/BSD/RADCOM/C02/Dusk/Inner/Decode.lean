module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Tail
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Twin
public import OAI.NumberTheory.RankCircuits.Aero.Newton

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


open Topology Chip Bose


def bcode (p : Nat.Primes) (b : Bool) : Cp p := if b then 1 else 0

variable (p) {a d : ℝ}

def tent (s t : S.Site) (ha : 0 < a) : Duo S.Site where
  lo := ⟨s,-a⟩
  hi := ⟨t,1⟩
  ok := Or.inl ((neg_lt_zero.mpr ha).trans zero_lt_one)

private def toll (d a : ℝ) :=
  d * Real.log (d / (1 - -a)) - d * Real.log (d / (1 - -(2*a)))

private lemma toll_zero (hd : 0 < d) :
    Tendsto (toll d) (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt (toll d) 0 := by
    unfold toll
    fun_prop (disch := simp [hd.ne'])
  simpa [toll] using (c.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (toll d) (𝓝[>] 0) _)

private lemma stamp_tent {s t : S.Site} (h : Scene.Step s t d) (hd : 0 < d)
    (ha : 0 < a) (f : α → Bool) :
    stamp S p s f ≤ mask p (tent s t ha).tool (bcode p ∘ f) + cash (toll d a) := by
  let lo := (tent s t ha).lo
  let hi := (tent s t ha).hi
  let soft := (tent s t (show 0 < 2*a by positivity)).lo
  have l : Tendsto (fun i => i.pulse lo hi - i.pulse soft hi + (2*a)/i.t)
      (dawn S p) (𝓝 (toll d a)) := by
    have g := ((pulse_limit p lo hi h hd ((neg_lt_zero.mpr ha).trans zero_lt_one)).sub
      (pulse_limit p soft hi h hd (show -(2*a) < 1 by linarith))).add
      ((tendsto_t_real S p).const_div_atTop (2*a))
    simp only [sub_sub_sub_cancel_right, add_zero] at g
    exact g
  rw [Duo.mask_scope, ← pack_coin_lim l, ← pack_add]
  refine pack_mono (.of_forall fun i => ?_)
  have unit : Aero.UnitCode i.w (bcode p) := by
    constructor
    · rintro (_|_) <;> simp [bcode]
    · rintro (_|_) (_|_) <;> simp [bcode]
  have e : Aero.soften (i.warm lo) ((2*a)/i.t) = i.warm soft := by
    simp [Aero.soften, State.warm, lo, soft, tent, neg_div]
  have hl : (i.warm lo).score ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) i.t_pos.le
  have hs : Aero.Low (Aero.soften (i.warm lo) ((2*a)/i.t)) (i.warm hi) := by
    rw [e]
    exact Or.inl (div_lt_div_of_pos_right (show -(2*a) < 1 by linarith) i.t_pos)
  have r := Aero.recover i.price unit.inj unit.small hl
    (fun b => by
      rw [unit.delta, Real.log_one]
      change 0 - (Nat.card Bool : ℝ) * (-a/i.t) ≤ _
      norm_num [Nat.card_eq_fintype_card]
      exact le_of_eq (by ring)) hs f
  rw [e,Aero.coin_move,add_assoc,← map_add] at r
  rw [add_assoc, ← map_add,
    show -i.pulse lo hi + (i.pulse lo hi - i.pulse soft hi + (2*a)/i.t)
      = (2*a)/i.t + -(i.pulse soft hi) by ring]
  exact r

lemma decode {s t : S.Site} (h : Scene.Step s t d) (hd : 0 < d)
    (f : α → Bool) (r : Ledger S p α)
    (pay : ∀ a (ha : 0 < a), a ≤ 1 → mask p (tent s t ha).tool (bcode p ∘ f) ≤ r) :
    stamp S p s f ≤ r := by
  refine Purse.closed fun ε hε => ?_
  obtain ⟨a, ⟨ha,ha'⟩, he⟩ := (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one) |>.and
    ((toll_zero hd).eventually (ge_mem_nhds hε))).exists
  exact (stamp_tent p h hd ha f).trans (add_le_add (pay a ha ha') (cash_le_cash he))

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
