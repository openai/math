module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Tank

/-!
# The local patrol

A tract runs a finite pressure patrol on a bank of driver copies.
Each button addresses a random copy, adding a random burst multiple
of its kick to the exposed port.

Evaluate the patrol toll; burst and dilation comparisons.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (P : Spool B)

structure Tract (D A : Bus) (I : Type) where
  band : I → Band B
  f (i : I) : (band i).Cell → D →+ A
  x : Bag P.Y D
  p : Node P.Y A
  n : ℕ
  s : Scale

namespace Tract

variable {P} {D A : Bus} {I : Type} (T : Tract P D A I)

abbrev N := T.n+1
abbrev Slot := Fin T.N
abbrev Wire := T.x.cargo A T.N
abbrev Frame := Node P.Y T.Wire
abbrev center : T.Frame := T.x.base T.N T.p
abbrev rival : T.Frame := T.x.base T.N 0
abbrev bag (y : T.Frame) := T.x.load A y

abbrev Pat (u : ℕ) := I × T.Slot × Burst u

def hit (i : I) (t : T.Slot) (m : ℕ) (c : (T.band i).Cell) :=
  T.x.tap t (m • T.f i c)

variable [Fintype I] [Nonempty I]

def patrol (u : ℕ) : Patrol B (ofFinite T.Wire) where
  I := T.Pat u
  p := (unif I).prod ((unif T.Slot).prod (unif (Burst u)))
  band j := T.band j.1
  gate j c := regate (T.hit j.1 j.2.1 j.2.2 c)

lemma patrol_mean {u} (v : T.Pat u → ℝ) :
    (T.patrol u).p.expect v = (unif I).expect fun i =>
      (unif T.Slot).expect fun t => (unif (Burst u)).expect fun m => v (i,t,m) := by
  simp only [patrol,expect_prod]

abbrev toll (u) (y : T.Frame) := P.toll (T.patrol u) y y
abbrev link (u) (y : T.Frame) := P.link (T.patrol u) y T.center

lemma toll_nn (u y) : 0 ≤ T.toll u y :=
  expect_nonneg _ fun _ _ => expect_nonneg _ fun _ _ => sq_nonneg _
lemma link_nn (u y) : 0 ≤ T.link u y :=
  expect_nonneg _ fun _ _ => expect_nonneg _ fun _ _ => sq_nonneg _

lemma toll_rival (u) : T.toll u T.rival ≤ (2 * sendLow T.x)^2 :=
  expect_le _ fun j _ => expect_le _ fun _ _ =>
    pow_le_pow_left₀ (Fog.nonneg ..) (T.x.cost_rival _ j.2.1 _) _

lemma link_rival (u) : T.link u T.rival ≤ (dist T.p 0)^2 :=
  expect_le _ fun _ _ => expect_le _ fun _ _ =>
    pow_le_pow_left₀ (Fog.nonneg ..)
      ((Fog.le ..).trans_eq ((dist_pair_l ..).trans (dist_comm ..))) _

omit [Fintype I] [Nonempty I] in section

/-- Second moment at a slot. -/
def knock (y : T.Frame) (i : I) (t : T.Slot) (m : ℕ) :=
  (T.band i).p.expect fun c => cost (P.window _ c) y (T.hit i t m c) ^ 2

lemma knock_nn (y i t m) : 0 ≤ T.knock y i t m :=
  expect_nonneg _ fun _ _ => sq_nonneg _

lemma knock_sub (y i t a b) :
    T.knock y i t a ≤ 2 * (T.knock y i t (a+b) + T.knock y i t b) := by
  unfold knock
  rw [← expect_add,← expect_const_mul]
  refine expect_mono _ fun c _ => ?_
  let d := P.window _ c
  have e : cost d y (T.hit i t a c) ≤
      cost d y (T.hit i t (a+b) c) + cost d y (T.hit i t b c) := by
    rw [←cost_symm _ _ (T.hit i t b c)]
    refine le_trans ?_ (cost_trans ..)
    unfold hit
    rw [←T.x.tap_neg,←T.x.tap_add, add_smul,add_neg_cancel_right]
  exact (pow_le_pow_left₀ (cost_nn ..) e 2).trans (add_sq_le ..)

/-- Burst energy at a slot. -/
def burst (u) (y : T.Frame) (i : I) (t : T.Slot) :=
  (unif (Burst u)).expect fun m => T.knock y i t m

lemma burst_nn (u y i t) : 0 ≤ T.burst u y i t :=
  expect_nonneg _ fun _ _ => T.knock_nn ..


lemma knock_bound {m u} (h : m ≤ u) (y i t) : T.knock y i t m ≤ 8 * T.burst u y i t :=
  halfBurst u _ (T.knock_nn y i t) (T.knock_sub y i t) _ h

end

lemma toll_eq (u y) :
    T.toll u y = (unif I).expect fun i => (unif T.Slot).expect fun t => T.burst u y i t :=
  T.patrol_mean _

lemma link_eq (u y) :
    T.link u y = (unif I).expect fun i => (T.band i).p.expect fun c =>
      (P.window (T.band i) c).gap y T.center ^ 2 := by
  unfold link Spool.link
  erw [T.patrol_mean]
  simp only [patrol,expect_const]

omit [Fintype I] [Nonempty I] in section

abbrev dial (g) := T.x.stretch (A := A) T.N g
abbrev unwind (g) (y : T.Frame) := sendBy (T.dial g).symm y

lemma dial_center {g} (h : sendBy g T.p = T.p) :
    sendBy (T.dial g) T.center = T.center :=
  (T.x.stretch_base ..).trans (by rw [h])

lemma rewind (g y) : sendBy (T.dial g) (T.unwind g y) = y := by
  rw [unwind,←send_trans,Equiv.symm_trans_self,send_refl]

lemma unwind_id (y) : T.unwind (.refl _) y = y := send_refl _

lemma dial_cost (g y) :
    cost (clearFog _) y (T.dial g) = dist y (T.unwind g y) :=
  (cost_symm ..).symm

lemma unwind_fee (H : P.Rules) (g y) : P.fee (T.unwind g y) = P.fee y :=
  H.fee_perm ..

lemma knock_turn {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i)
    (y i t m) :
    T.knock (T.unwind g y) i t m = T.knock y i t (r*m) := by
  refine expect_congr _ fun c _ => congrArg (· ^ 2) (Eq.symm ?_)
  refine cost_sq _ _ _ _ _ _ (T.rewind ..) fun a => Eq.symm ?_
  refine T.x.stretch_tap _ _ _ _ (fun a b => ?_) _
  rw [hg,hg,smul_add,mul_smul]
  rfl

end

lemma link_unwind {g} (h : sendBy g T.p = T.p) (u v y) :
    T.link u (T.unwind g y) = T.link v y := by
  rw [T.link_eq,T.link_eq]
  refine expect_congr _ fun i _ => expect_congr _ fun c _ => congrArg (· ^ 2) ?_
  rw [← Fog.iso _ (regate (T.dial g))]
  change (P.window _ c).gap (sendBy _ _) (sendBy _ _) = _
  rw [T.rewind,T.dial_center h]

lemma toll_unwind {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i)
    {u v} (l : r * (2*u) ≤ v) (y) :
    T.toll u (T.unwind g y) ≤ 8 * T.toll v y := by
  rw [T.toll_eq,T.toll_eq, ←expect_const_mul]
  refine expect_mono _ fun i _ => ?_
  rw [←expect_const_mul]
  refine expect_mono _ fun t _ => ?_
  unfold burst
  refine expect_le _ fun m _ => ?_
  rw [T.knock_turn hg]
  exact T.knock_bound ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ m.isLt)).trans l) y i t

omit [Fintype I] [Nonempty I] in
lemma hit_neg (i t m c) (a) :
    T.hit i t m c (T.dial (Equiv.neg _) a) =
      T.dial (Equiv.neg _) ((T.hit i t m c).symm a) := by
  unfold hit
  rw [←T.x.tap_neg]
  refine Eq.symm (T.x.stretch_tap _ _ _ _ (fun _ _ => ?_) _)
  simp [add_comm]

/-- Visible sign conjugates to the reverse toll. -/
lemma toll_neg (u) (y z : T.Frame) : let h := T.dial (Equiv.neg _)
    P.toll (T.patrol u) (sendBy h y) (sendBy h z) = P.toll (T.patrol u) z y := by
  intro h
  refine expect_congr _ fun j _ => expect_congr _ fun c _ => congrArg (· ^ 2) ?_
  let d := P.window ((T.patrol u).band j) c
  let k := T.hit j.1 j.2.1 j.2.2 c
  calc
    _ = d.trip k (sendBy h z) (sendBy h y) := d.symm ..
    _ = d.trip k.symm z y := d.trip_sq _ _ _ _ _ _ (T.hit_neg _ _ _ _)
    _ = d.trip k y z := d.trip_comm ..
    _ = _ := d.symm ..

lemma even {u} (fixed : ∀ g, sendBy g T.p = T.p) {y}
    (h : P.Symmetric (T.patrol u) T.center y) :
    (T.bag y).Even := by
  refine h (regate (T.dial (Equiv.neg _))) (T.dial_center (fixed _)) fun a b => ?_
  exact (congrArg₂ (· + ·) (T.toll_neg ..) (T.toll_neg ..)).trans (add_comm ..)

lemma hiss_sq {u} (hu : 1 ≤ u) (y : T.Frame) {r}
    (h : ∀ t, T.x.swapCost y t ≤ r) (i : I) :
    hiss P (T.band i) T.x (T.bag y) (T.f i) ^ 2 ≤
      16 * (Fintype.card I * T.toll u y) + 2 * (2*r)^2 := by
  rw [toll_eq]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (selectMass
    (fun _ => expect_nonneg _ fun _ _ => T.burst_nn ..) i) (by norm_num)) le_rfl)
  rw [← expect_const_mul,←(unif T.Slot).expect_const (2 * _),←expect_add]
  refine le_expect _ fun t _ => ?_
  have a : 2 * T.knock y i t 1 ≤ 16 * T.burst u y i t := by
    linarith only [T.knock_bound hu y i t]
  refine le_trans ?_ (add_le_add a le_rfl)
  rw [← mul_add,hiss,loud_sq,knock,← (T.band i).p.expect_const ((2*r)^2),
    ←expect_add,←expect_const_mul]
  refine expect_mono _ fun c _ => ?_
  rw [hit,one_smul]
  refine le_trans ?_ (add_sq_le ..)
  exact pow_le_pow_left₀ (cost_nn ..) ((T.x.from_fresh _ _ t _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h t) (by norm_num)))) _

end Tract

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
