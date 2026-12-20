module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Factory
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Block

/-!
# Ruler calculations and factory completion

Take a gauge arbitrary up to the balanced shape adjustment. This lets us
cancel a spectator exactly *even when not finite under normalized price*.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open Stamp Filter OAI.NumberTheory.HeckeWeil.T PP Moment Layout
open scoped Classical Topology ENNReal

variable {I : Type 1} {K τ : Type} [Field K] [CharZero K] {A B : Rows I} {L M : Layout τ}
    {S : Setup K I} {s : Spec S} {D : Decor τ}
    (T : Table S) (r : Ribbon s D) (J : ℝ)

lemma ruler_double {U : Ultrafilter I} (x : WithBot (Money U)) (hJ : 0 < J) :
    Money.ruler J (x+x) = Money.ruler (J/2) x := by
  cases x with
  | bot => simp [Money.ruler_bot]
  | coe x =>
    obtain ⟨f,rfl⟩ := Money.mk_surj _ x
    rw [← WithBot.coe_add, ← Money.mk_add]
    refine tendsto_nhds_unique (Money.ruler_mk hJ _ _) ?_
    refine (Money.ruler_mk (half_pos hJ) _ _).congr (fun i => ?_)
    congr 2
    ring

lemma ruler_half {U : Ultrafilter I} (x y : WithBot (Money U)) (hJ : 0 < J) :
    Money.ruler J (x+y) ≤ max (Money.ruler (J/2) x) (Money.ruler (J/2) y) := by
  rw [← ruler_double J x hJ, ← ruler_double J y hJ]
  rcases le_total x y with h|h
  · exact le_max_of_le_right (Money.ruler_mono _ (add_le_add_left h _))
  · exact le_max_of_le_left (Money.ruler_mono _ (add_le_add_right h _))

variable [Nonempty I]

def bond : T.Bond D :=
  ⟨fun _ _ => ⟨fun x y J => Money.ruler J (T.bill r J x y)⟩⟩

def weight (s : Spec S) (J : ℝ) (A : Rows I) : Money s.u :=
  Money.cast s.u (J * Real.log (mass A))

lemma weight_prod :
    weight s J (A.prod B) = weight s J A + weight s J B := by
  unfold weight
  rw [mass_prod, Real.log_mul (mass_ne _) (mass_ne _), mul_add, map_add]

lemma balanced (h : Bal A B) :
    -s.rowPrice J A + weight s J A = -s.rowPrice J B + weight s J B := by
  suffices p : s.rowPrice J A + weight s J B = s.rowPrice J B + weight s J A by
    rw [neg_add_eq_sub, neg_add_eq_sub, sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using p.symm
  unfold Spec.rowPrice Spec.mkMoney weight
  rw [← Money.mk_const, ← Money.mk_const, ← Money.mk_add, ← Money.mk_add]
  refine Money.mk_congr (Eventually.of_forall fun t => ?_)
  simp only [Nat.card_eq_fintype_card]
  rw [← mul_add, ← mul_add,
    ← Real.log_mul (by positivity) (mass_ne _),
    ← Real.log_mul (by positivity) (mass_ne _), h]

variable (g : Money s.u)

def rate (x : T.X A) (y : T.Y D A L) :=
  Money.ruler (U := s.u) J (T.bill r J x y + ↑(weight s J A + g))

def gauge : Scale (T.left τ) (T.right D) :=
  fun _ _ x y => T.rate r J g x y

lemma rate_zero (hJ : 0 < J) (x : T.X A) (y : T.Y D A L) :
    T.rate r J 0 x y = ENNReal.ofReal (mass A) * Money.ruler J (T.bill r J x y) := by
  rw [rate, add_zero, weight, Money.ruler_add_cast hJ, mul_div_cancel_left₀ _ hJ.ne',
    Real.exp_log (mass_pos _), mul_comm]

variable [ScoreAPI] [GetsAPI]

lemma rate_lift (hJ : 0 < J) (x : T.X A) (y : T.Y D A L) (a b : ℝ) :
    T.rate r J g ((T.X A).lift x a) ((T.Y D A L).lift y b) =
      ENNReal.ofReal (Real.exp ((a+b)/J)) * T.rate r J g x y := by
  rw [rate, rate, T.bill_lift, add_right_comm, Money.ruler_add_cast hJ, mul_comm]

omit [ScoreAPI] [GetsAPI] [Nonempty I] in
lemma ruler_block {U : Ultrafilter I} (hJ : 0 < J) (a b c d e : WithBot (Money U)) :
    Money.ruler J (Money.lse J (fun i : Bool => if i then b else a) + c + d + e) =
      Money.ruler J (a+c+d+e) + Money.ruler J (b+c+d+e) := by
  simp only [← Money.lse_add_const hJ.le, Money.ruler_lse hJ]
  simp [add_comm]

lemma gauge_laws (hJ : 0 < J) : (T.gauge r J g).Laws J where
  mono h k := Money.ruler_mono _ (add_le_add_left (T.bill_mono r J h k) _)
  lift_left x y a := by
    simpa only [Plate.lift_zero, add_zero] using! T.rate_lift r J g hJ x y a 0
  lift_right x y b := by
    simpa only [Plate.lift_zero, zero_add] using! T.rate_lift r J g hJ x y 0 b
  rel f x y := by
    change T.rate r J g x (T.rel D f y) = T.rate r J g x y
    rw [rate, rate, T.bill_rel]
  adj h f x y := by
    change T.rate r J g (T.act f x) y = T.rate r J g x (T.actY D f.tr y)
    simp only [rate, bill, T.fee_adj, add_assoc, ← WithBot.coe_add]
    rw [← add_assoc (-s.rowPrice _ _), ← add_assoc (-s.rowPrice _ _),
      balanced J h]
  block x x' y y' h := by
    unfold gauge rate bill
    rw [← ruler_block J hJ]
    exact Money.ruler_mono _ (add_le_add_left (add_le_add_left (add_le_add_left
      (T.fee_block r J hJ x x' y y' (T.fee_orth r J h)).1 _) _) _)
  diag x x' y y' h h' := by
    unfold gauge rate bill
    rw [← ruler_block J hJ, (T.fee_block r J hJ x x' y y' (T.fee_orth r J h)).2
      (T.fee_orth r J h')]

lemma boost [Glue.API] (z : T.Y D B M) (h : ∀ J, T.bill r J (T.X B).o z ≠ ⊥) :
    (T.bond r).rev.env.Boost z := by
  intro J hJ
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (h J)
  let d := -(c + weight s J B)
  refine ⟨_, Glue.API.isRank (Glue.API.rev (T.gauge_laws r J d hJ)), ?_⟩
  intro A L x
  change T.rate r J d (T.X _).o (T.ten D x z) =
    ENNReal.ofReal (mass A) * Money.ruler J (T.bill r J (T.X A).o x)
  rw [← T.rate_zero r J hJ, rate, ← T.prod_o, T.bill_ten, ← hc, weight_prod,
    add_assoc, ← WithBot.coe_add, rate]
  rw [show c + (weight s J A + weight s J B + d) = weight s J A + 0 by unfold d; abel]

variable [WidthAPI]

lemma bond_laws : (T.bond r).Laws where
  scale {J} hJ := by
    have e : (T.bond r).scale J = T.gauge r J 0 := by
      funext A L x y
      exact (T.rate_zero r J hJ x y).symm
    rw [e]
    exact T.gauge_laws r J 0 hJ
  origin hJ A L := by
    exact (congrArg (Money.ruler _) (T.bill_origin r _ hJ.le)).trans (Money.ruler_zero hJ)
  anti hJ h x y _ p := (Money.ruler_le (hJ.trans_le h)).mpr
    ((T.bill_anti r x y hJ h).trans ((Money.ruler_le hJ).mp p))
  half {A L J} hJ x y := by
    have k := T.bill_half r _ x y (half_pos hJ)
    rw [add_halves] at k
    exact (Money.ruler_mono _ k).trans (ruler_half J _ _ hJ)
  ten hJ _ _ _ _ h k :=
    (congrArg (Money.ruler _) (T.bill_ten r _ ..)).trans
      (Money.ruler_add hJ (.inr k) (.inr h))

variable [Glue.API]

lemma bond_press : Press r (T.bond r) where
  laws := T.bond_laws r
  pad x y L J := by
    obtain ⟨x,hx,rfl⟩ := T.repr x
    obtain ⟨y,hy,rfl⟩ := T.repr y
    exact congrArg (Money.ruler _) ((T.bill_pad r J L hx hy).trans
      (T.bill_pad r J _ hx hy).symm)
  Q _ _ _ hx hy := congrArg (Money.ruler _) (T.bill_deck r _ hx hy)
  bare _ _ _ hx hy := congrArg (Money.ruler _) (T.bill_pad r _ _ hx hy)
  boost A _ hv := T.boost r _ (fun J => T.bill_roll r J A hv)

end OAI.NumberTheory.BSD.RADCOM.Print.Table

namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open Moment OAI.NumberTheory.HeckeWeil.T
variable [ScoreAPI] [GetsAPI] [WidthAPI] [Glue.API]

public theorem factory : Factory where
  press r T := ⟨_, T.bond_press r⟩

end OAI.NumberTheory.BSD.RADCOM.Print.Table
