module

public import OAI.Geometry.Langlands.EF.Shrink.Loop.Segment
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Routes
import OAI.Geometry.Langlands.EF.Shrink.NetLemmas
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# EF Shrink: endpoint fields

A seed state, constant in the row coordinate, can be loaded by a
single transition from an exponent slot. At termination use the planner's
grouped Page output; its width cut is automatic in the final (base) box
and we incur just noise putting in an exponent cutoff.

-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Loop

open Page Planner

set_option autoImplicit false
-- Many bit fields in the coarse code.
set_option synthInstance.maxSize 512

variable {s : Scale} {d u p : ℕ}

section Start

variable {S : Schema s d u} (r : S.Floor p) (x : Node s → S.X)

def start (j : s.Cost) : S.State p :=
  ((j, r), fun c => x c.1)

private def load (enc : S.X ↪ BitVec s.b) :
    Step (Bank.init s) (S.bank p) where
  D := Unit
  C := Unit
  S := Unit
  T := BitVec s.b
  ok _ _ := true
  next j _ := (j, r)
  tag _ _ v := enc (x v)
  links _ _ := ⟨Equiv.refl _, fun _ => 0⟩
  audit t _ y _ := enc y.2.2 = t

private theorem load_good (big : 1 ≤ s.b) (fit : S.Fits s.b) (enc : S.X ↪ BitVec s.b) :
    (load r x enc).Good := by
  have b6 : s.b ≤ s.b^6 := by
    simpa using Nat.pow_le_pow_right big (by decide : 1 ≤ 6)
  constructor
  · change width Unit ≤ _
    rw [width_unit]; exact Nat.zero_le _
  · change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]; exact Nat.two_pow_pos _
  · exact fit.states.trans (Nat.pow_le_pow_right (by decide) b6)
  · change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]; exact Nat.two_pow_pos _
  · change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]; exact big.trans b6
  · change width (BitVec s.b) ≤ _
    simpa using b6
  · let links : Links s Unit := ⟨Equiv.refl _, fun _ => 0⟩
    have rwired : Rewire (fun z : s.Cost × Unit =>
        (true, (z.1, r.encode), (fun v => enc (x v)), encodeLinks links)) :=
      .pair (.const _) (.pair (.pair .fst (.const _)) (.const _))
    exact ⟨_, (TC.rewire rwired).mono (Nat.zero_le _), fun _ => rfl⟩

theorem startScript (big : 1 ≤ s.b) (fit : S.Fits s.b) :
    Planner.Script (Bank.init s) (S.bank p) 1 (fun F y => F (start r x y.1)) := by
  obtain ⟨enc⟩ : Nonempty (S.X ↪ BitVec s.b) := by
    have bound : Nat.card S.X ≤ Nat.card (BitVec s.b) := by
      rw [Bits.card (BitVec _), width_bitVec, Nat.card_eq_fintype_card]
      exact fit.states
    exact ⟨(Finite.equivFin _).toEmbedding.trans ((Fin.castLEEmb bound).trans
      (Finite.equivFin _).symm.toEmbedding)⟩
  let l := load r x enc
  suffices l.op = (fun F y => F (start r x y.1)) by
    rw [← this]
    exact .step _ (load_good r x big fit enc)
  funext F y
  let q : l.Choice := ((), fun _ => (), fun c => x c.1)
  unfold Step.op
  rw [Fintype.sum_eq_single q]
  · have pass : l.pass y q := ⟨rfl, fun _ => rfl⟩
    rw [ite_eq_left pass]
    rfl
  · intro t ht
    refine ite_eq_right fun pass => ht ?_
    refine Prod.ext rfl (Prod.ext (funext fun _ => rfl) (funext fun c => ?_))
    exact enc.injective (pass.2 c)

end Start

def terminal (S : Schema s d u) (p k : ℕ) : Terminal (S.bank p) p where
  d := d
  P := S.P
  T := Bool
  ok y := decide ((s.exp y.1).natAbs ≤ k)
  j y := y.1
  tag y := y.2.live
  links y := y.2.links
  pins y := y.2.pins
  w b _ := S.widthAt b
  tab b _ := S.tableAt b

open Motion

def EndRoom [Fees] (s : Scale) (d : ℕ) : Prop :=
  1 ≤ s.b ∧ d ≤ s.b^6 ∧ ∃ g, Space s g ∧ g.cost (Fees.fee 20) ≤ s.tiny 80

variable {S : Schema s d u} {k : ℕ}

open Desk in
private theorem support [Fees] [Fees.Laws] {γ : Type} {D : Desk γ}
    {exp : γ → s.Cost} (h : Space s D.g)
    (input : D.WireRep 0 exp) :
    D.WireRep 7 (fun y => decide ((s.exp (exp y)).natAbs ≤ k)) := by
  let offset : ℕ := 2^(s.h^2-1)
  have n := (input.tile Unit).nat (h.cap h.unit) h.word.ge
  have test := (n.geConst (offset-k)).and (n.leConst (offset+k))
  refine ((test.send D.boolWidth).eval ()).congr fun y => ?_
  have e : (2 : ℤ)^(s.h^2-1) = offset := by simp [offset]
  rw [Scale.exp, e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem small (b x z a c) : |S.tableAt b x z a c| ≤ 1 := by
  unfold Schema.tableAt
  split
  · exact S.small ..
  · simp

theorem terminal_good [Fees] [Fees.Laws] (room : EndRoom s d)
    {v} (fit : S.Fits v) (size : v ≤ s.b^2) :
    (terminal S p k).Good k := by
  obtain ⟨pos, dim, g, space, cost⟩ := room
  constructor
  · exact dim
  · exact fit.pins.trans (size.trans (Nat.pow_le_pow_right pos (by decide)))
  · change width Bool ≤ _
    rw [width_bool]
    exact Nat.pow_pos pos
  · let D : Desk (S.bank p).Γ := ⟨g, _, (S.bank p).enc⟩
    have j := D.encoded.fst
    have ok := support (k := k) space j
    have y := D.encoded.snd
    have wire : D.WireRep 20 (terminal S p k).coarse :=
      (ok.pair (j.pair (y.fst.pair (y.snd.fst.pair y.snd.snd.snd)))).weaken (by decide)
    obtain ⟨t, tc, eq⟩ := wire
    exact ⟨t, tc.mono cost, eq⟩
  · intro y ok
    exact of_decide_eq_true ok
  · intro b r x i
    change S.widthAt b x i ≤ _
    unfold Schema.widthAt
    split
    · apply le_trans ((fit.width x i).trans (Nat.mul_le_mul_left _ size))
      rw [s.f_eq, ← pow_add]
      exact Nat.pow_le_pow_right pos (by decide)
    · exact Nat.zero_le _
  · intro b r x z a c
    exact small b x z a c

open Estimate

private theorem total (x : S.State p) (k : ℕ) :
    ((terminal S p k).total x : ℝ) = volume (S.widths x.1.2 x.2) := by
  change ((∑ a : Cell s × Fin d, S.widthAt (x.1.2.live a.1.1) (x.2 a.1) a.2 : ℕ) : ℝ) = _
  conv_rhs => rw [volume, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun a : Cell s => x.1.2.live a.1 = true)]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (add_zero _)
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      congrArg Nat.cast (ite_eq_left a.property)
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
      (congrArg Nat.cast (ite_eq_right a.property)).trans Nat.cast_zero

private theorem height (x : S.State p) (z) (k : ℕ) :
    |(S.tensor x.1.2 x.2 z : ℚ)| ≤ 2 ^ (terminal S p k).total x := by
  have h : |S.tensor x.1.2 x.2 z| ≤ 2 ^ (terminal S p k).total x := by
    unfold Schema.tensor terminalTensor
    exact abs_contract_le (fun _ _ _ => small ..)
  exact_mod_cast h

private theorem cutoff (j : ℤ) (H : ℕ) (n : ℤ) (c : ℕ)
    (volume : H ≤ s.e) (high : |(n : ℚ)| ≤ 2 ^ H)
    (far : (c+3)*s.e < j.natAbs) :
    Noise (peak s c) (2 ^ j * (n : ℚ)) := by
  have dist : peak s c + s.e < |j| := by
    unfold peak
    rw [show c+3=c+2+1 from rfl, add_mul, one_mul] at far
    rw [← Int.natCast_natAbs]
    omega
  rcases lt_or_ge j 0 with neg | pos
  · rw [abs_of_neg neg] at dist
    apply Noise.of_low
    have pos : 0 < (2 : ℚ)^j := zpow_pos (by decide) _
    rw [abs_mul, abs_of_pos pos]
    apply le_trans (mul_le_mul_of_nonneg_left high pos.le)
    rw [← zpow_natCast, ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by decide) (by omega)
  · rw [abs_of_nonneg pos] at dist
    exact Noise.of_high (Grain.mono (p := j) ⟨n, rfl⟩ (by omega))

theorem finish (x : S.State p) (z) (c m : ℕ) {A U : ℝ}
    (hA : 0 ≤ A) (hU : 0 < U) (h : A*U ≤ s.e / (2 : ℝ)^(m+1))
    (good : S.Good Box.base A U x) :
    Noise (peak s c) (S.eval z x -
      (terminal S p ((c+3)*s.e)).finish (s.e / 2^(m+1)) z x) := by
  let t := terminal S p ((c+3)*s.e)
  have low : t.total x ≤ s.e / 2^(m+1) := by
    have cap : (t.total x : ℝ) ≤ _ :=
      (total x _).le.trans ((Box.Good.volume_base good hA hU).trans h)
    rw [le_div_iff₀ (by positivity)] at cap
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact_mod_cast cap
  unfold Terminal.finish
  split
  · change Noise _ (S.eval z x - S.eval z x)
    rw [sub_self]; exact Noise.zero _
  · rename_i no
    rw [sub_zero]
    exact cutoff _ _ _ _ (low.trans (Nat.div_le_self ..)) (height x z _)
      (lt_of_not_ge fun near => no ⟨decide_eq_true near, low⟩)

end Loop

end OAI.Geometry.Langlands.EF.Shrink
