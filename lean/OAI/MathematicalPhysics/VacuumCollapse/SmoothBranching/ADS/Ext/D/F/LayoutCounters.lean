module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Counting in a station layout

Crews, tolls and bills in the circuit used in the emitter equations
(ADS `demit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide J RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Payment targets -/

namespace Kiosk
variable (k : Kiosk)

def endpoint (h : HalfBelt) (i : k.Carrier) : k.Target :=
  Sum.elim Sum.inl (fun i => Sum.inr (i, h)) i

theorem carrier_endpoint (h : HalfBelt) (i : k.Carrier) :
    k.carrier (k.endpoint h i) = i := by cases i <;> rfl

theorem endpoint_carrier (i : k.Target) : k.endpoint (k.half i) (k.carrier i) = i := by
  rcases i with i | ⟨i, h⟩ <;> rfl

theorem toll_target (i : k.Target) :
    k.toll (k.half i) (k.carrier i) = (k.crew (k.port i)).len := by
  rcases i with i | ⟨i, h⟩
  · rfl
  · cases h <;> rfl

theorem Good.port_side {k : Kiosk} {H} (g : k.Good H) (i : k.Target) :
    k.side (k.port i).1 = k.half i := by
  rcases i with i | ⟨⟨i, b⟩, _|_⟩
  · simp [side, port, half, Circuit.src, g.ok.bip]
  · simp [side, port, half, Circuit.src, g.ok.bip]
  · simp [side, port, half, g.ok.bip']

end Kiosk

namespace Tap
omit [Request] [Design] [Forecast] [Zoom]
variable {α : Type} {R S : Type*} [Add R] [Add S] (p : Tap α)

theorem map {g : R → S} (h : ∀ a b, g (a + b) = g a + g b) (f : α × Fin 2 → R) :
    g (tap f p) = tap (fun a => g (f a)) p := by
  unfold tap
  split_ifs
  · rfl
  · rfl
  · exact h _ _

/-- Block b tapped by p. -/
def Calls (p : Tap α) (b : Fin 2) : Prop :=
  (p.2 ≠ 0 ∨ b = 0) ∧ (p.2 ≠ 1 ∨ b = 1)

end Tap

/-! ## Crews -/

namespace Kiosk
variable (k : Kiosk) (p : k.Port)

theorem crew_dot {R : Type*} [AddCommGroup R] (f : k.Glider → R) :
    (k.crew p).dot f = tap (fun (s, b) => ∑ i : Fin k.c.singers, f (s, b, i)) p := by
  rw [crew, ← Word.eval_apply, Tap.map p (map_add (Word.eval f))]
  simp_rw [map_sum, Word.eval_apply, Word.single_dot, one_smul]

open Classical in
theorem crew_apply (j : k.Glider) :
    k.crew p j = if j.1 = p.1 ∧ p.Calls j.2.1 then 1 else 0 := by
  obtain ⟨s, b, i⟩ := j
  have h := k.crew_dot p (fun a => if a = (s, b, i) then (1 : ℤ) else 0)
  rw [Word.dot_single, zsmul_eq_mul, mul_one] at h
  simp only [Prod.mk.injEq, Int.cast_id] at h
  rw [h]
  by_cases hs : p.1 = s
  · unfold tap Tap.Calls
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · simp [hs]
      omega
    · simp [hs]
  · simp [tap, hs, Ne.symm hs]

theorem crew_nonneg (j) : 0 ≤ k.crew p j := by
  classical
  rw [crew_apply]
  exact ite_nonneg zero_le_one le_rfl

theorem crew_ne (j) : k.crew p j ≠ 0 ↔ j.1 = p.1 ∧ p.Calls j.2.1 := by
  rw [crew_apply]
  simp

theorem crew_mass : (k.crew p).dot (fun _ => (1 : ℤ)) = (k.crew p).len := by
  rw [Word.len_eq, Nat.cast_sum, Word.dot_def]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [abs_of_nonneg (k.crew_nonneg p j)]

theorem crew_len : (k.crew p).len = tap (fun _ => k.c.singers) p := by
  apply Nat.cast_injective (R := ℤ)
  rw [← crew_mass, crew_dot, Tap.map p (Nat.cast_add (R := ℤ))]
  simp

theorem crew_cost : k.c.singers ≤ (k.crew p).len ∧ (k.crew p).len ≤ 2 * k.c.singers := by
  rw [crew_len]
  simp only [tap]
  split_ifs <;> omega

theorem wire_toll (i : k.Carrier) : k.toll .wire i = k.c.singers := by
  rcases i with i | ⟨i, b⟩
  · rw [toll, crew_len]
    rfl
  · rw [toll, crew_len]
    rfl

theorem toll_le (h) (i) : k.toll h i ≤ 2 * k.c.singers := by
  rcases i with i|i
  · cases h
    · exact (k.crew_cost _).2
    · exact Nat.zero_le _
  · rw [toll]
    exact (k.crew_cost _).2

theorem gate_toll (i : k.Inside) : k.c.singers ≤ k.toll .gate (.inr i) :=
  (k.crew_cost _).1

theorem Nails.freq_crew {k : Kiosk} {n : k.Needles} (h : k.Nails n) (p : k.Port) :
    (k.crew p).dot (fun i => (n i).freq) = k.c.mz * tap k.circuit.qty p := by
  rw [crew_dot, Tap.map p (mul_add k.c.mz)]
  simp_rw [h.block]

end Kiosk

/-! ## Payee -/

namespace Press
variable (p : Press)

theorem times_pos (a) : 0 < p.times a := Nat.succ_pos _
theorem times_le (a) : p.times a ≤ p.c.banner := (p.aim a).2.isLt

@[simp] theorem coupon_inl (i) : p.pay.coupon (.inl i) = 0 := rfl
@[simp] theorem coin_inl (i) : p.pay.coin (.inl i) = 0 := rfl

theorem coupon_inr (a : p.Emit) :
    p.pay.coupon (.inr a) = Finsupp.single (p.carrierAt a.1) (p.times a.1 : ℤ) := rfl

theorem coin_inr (a : p.Emit) :
    p.pay.coin (.inr a) = -(p.times a.1 • p.crewAt a.1) := rfl

theorem coupon_ne (a : p.Emit) (i) :
    p.pay.coupon (.inr a) i ≠ 0 ↔ i = p.carrierAt a.1 := by
  rw [coupon_inr, Finsupp.single_apply_ne_zero]
  simp
  omega

theorem coin_ne (a : p.Emit) (j) :
    p.pay.coin (.inr a) j ≠ 0 ↔ p.crewAt a.1 j ≠ 0 := by
  rw [coin_inr, Finsupp.neg_apply, Finsupp.smul_apply]
  simp
  omega

theorem coin_stop {τ : p.Txn} {j} (h : p.pay.coin τ j ≠ 0) :
    j.1 = p.stop τ := by
  rcases τ with i | a
  · exact (h rfl).elim
  · rw [coin_ne] at h
    exact ((p.crew_ne _ _).mp h).1

variable {B : Type} [AddCommGroup B]
variable (e : p.Carrier → B) (g : p.Glider → B)

/-- Total amount to be paid in carrier and glider units. -/
def bill (τ : p.Txn) : B :=
  (p.pay.coupon τ).dot e + (p.pay.coin τ).dot g

@[simp] theorem bill_inl (i) : p.bill e g (.inl i) = 0 := by
  simp [bill]

theorem bill_inr (a) :
    p.bill e g (.inr a) = p.times a.1 • (e (p.carrierAt a.1) - (p.crewAt a.1).dot g) := by
  rw [bill, coupon_inr, coin_inr, Word.single_dot, Word.neg_dot]
  rw [← Word.eval_apply, map_nsmul]
  rw [natCast_zsmul, smul_sub, sub_eq_add_neg, Word.eval_apply]

theorem bill_zero {e g} (h : ∀ i, e (p.carrier i) = (p.crew (p.port i)).dot g)
    (τ : p.Txn) : p.bill (B := B) e g τ = 0 := by
  rcases τ with i | a
  · exact bill_inl ..
  · rw [bill_inr, carrierAt, h, crewAt, portAt, sub_self, smul_zero]

theorem read_cost (s : Score p.register B) (τ : p.Txn) :
    s.read (p.pay.change τ) = p.bill s.e s.g τ - ∑ i : p.Leg, s.d (τ, i) := by
  rw [s.read_change, add_assoc, bill, sub_eq_add_neg, add_comm (-_)]

theorem coupon_len (a : p.Emit) :
    (p.pay.coupon (.inr a)).len = p.times a.1 := by
  rw [coupon_inr, Word.len_single, Int.natAbs_natCast]

theorem coin_len (a : p.Emit) :
    (p.pay.coin (.inr a)).len = p.times a.1 * (p.crewAt a.1).len := by
  rw [coin_inr, Word.len_neg, ← natCast_zsmul, Register.Label.len_zsmul, Int.natAbs_natCast]

private theorem bound_all :
    p.register.legs + p.c.banner + p.c.banner * (2 * p.c.singers) ≤ p.c.m.v 241.31 := by
  change 2 * ADS.c 26 + _ + _ ≤ _
  unfold Chance.singers
  eprice []

theorem bound : p.pay.Bounded (p.c.m.v 241.31) := by
  intro τ
  have costs : (p.pay.coupon τ).len ≤ p.c.banner ∧
      (p.pay.coin τ).len ≤ p.c.banner * (2 * p.c.singers) := by
    rcases τ with i | a
    · simp
    · rw [coupon_len, coin_len]
      exact ⟨p.times_le _, Nat.mul_le_mul (p.times_le _) (p.crew_cost _).2⟩
  exact (Nat.add_le_add (Nat.add_le_add_left costs.1 _) costs.2).trans p.bound_all

end Press

/-! ## Liftable bookkeeping -/

open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

omit [Request] [Design] [Forecast] in
private theorem lift_cp {A R : Type} [Reps A R] {f : A → K} (g : Lifts f) (c : K) :
    Lifts (fun a => f a / c) := by
  simp only [div_eq_mul_inv]; exact g.mul (.const _)

omit [Request] [Design] [Forecast] [Zoom] in
theorem lifts_tap {α ρ R S : Type} [Reps α ρ] [Reps R S]
    [AddCommGroup R] [AddCommGroup S] [RepsGroup R S] {f : α × Fin 2 → R}
    (h : Lifts f) : Lifts (tap f) := by
  have j (b : Fin 2) : Lifts fun p : Tap α => f (p.1, b) :=
    (lid.fst.pair (.const b)).post h
  exact (lid.snd.eq (.const 0)).if_then_else (j 0)
    ((lid.snd.eq (.const 1)).if_then_else (j 1) ((j 0).add (j 1)))

namespace Kiosk
variable (k : Kiosk)

theorem lift_crew : Lifts k.crew :=
  lifts_tap <| LiftsOn.sum fun i _ =>
    (lid.fst.pair (lid.snd.pair (.const i))).word_single (.const 1)

theorem lift_half : Lifts k.half :=
  .sum_cases (.const _) lid.snd

theorem lift_carrier : Lifts k.carrier :=
  .sum_cases lid.inl lid.fst.inr

theorem lift_endpoint (h) : Lifts (k.endpoint h) :=
  .sum_cases lid.inl (lid.pair (.const h)).inr

namespace Good
variable {k} {H} (g : k.Good H)
include g

theorem lift_side : Lifts k.side :=
  g.ok.lift_color.standard fun b => if b then HalfBelt.gate else .wire

theorem lift_src : Lifts k.circuit.src :=
  g.ok.lift_wire.pair (.const 1)

theorem lift_port : Lifts k.port := by
  have hr : Lifts fun i : k.Inside × HalfBelt =>
      if i.2 = .wire then k.circuit.src (.inr i.1.1) else k.circuit.dst i.1.1 :=
    (lid.snd.eq (.const _)).if_then_else (lid.fst.fst.inr.post g.lift_src)
      (lid.fst.fst.post g.ok.lift_dst)
  have hl : Lifts (fun i => k.circuit.src (.inl i)) := lid.inl.post g.lift_src
  refine .sum_cases hl (hr.congr ?_)
  rintro ⟨⟨_, _⟩, _|_⟩ - <;> rfl

theorem lift_toll (h) : Lifts (k.toll h) := by
  refine .sum_cases ?_ ?_
  · cases h
    · exact ((lid.inl.post g.lift_port).post k.lift_crew).word_len
    · exact .const 0
  · cases h <;>
      exact (((lid.pair (.const _)).inr.post g.lift_port).post k.lift_crew).word_len

theorem lift_jump : Lifts (Function.uncurry k.jump) :=
  ((((lid.fst.inr.post g.lift_src).post k.lift_crew).word_apply lid.snd).standard
    (fun z : ℤ => (z : K))).sub
    ((((lid.fst.post g.ok.lift_dst).post k.lift_crew).word_apply lid.snd).standard
      (fun z : ℤ => (z : K)))

theorem lift_dual : Lifts (Function.uncurry k.dual) :=
  lift_cp ((lid.fst.pair (lid.snd.fst.pair lid.snd.snd.fst)).post g.ok.lift_dual) _

theorem lift_signal : Lifts (Function.uncurry k.signal) :=
  lift_cp ((lid.fst.snd.standard fun i : Fin (2 * k.c.singers) => K.sqrt ((i : ℕ) + 1)).mul
    (lid.snd.sub (lid.fst.fst.post g.lift_x))) _

end Good
end Kiosk

namespace Press

local instance (A R : Type) [Reps A R] [AddCommGroup A] [AddCommGroup R] [RepsGroup A R] :
    RepsSMul ℕ ℕ A R := ⟨Reads.std_nsmul⟩

variable {p : Press} {H} (g : p.Good H) (h : Lifts p.aim)
include h

theorem lift_target : Lifts p.target := h.fst

theorem lift_carrierAt : Lifts p.carrierAt :=
  (lift_target h).post p.lift_carrier

theorem lift_times : Lifts p.times :=
  h.snd.standard fun i => i.val + 1

include g

theorem lift_portAt : Lifts p.portAt :=
  (lift_target h).post g.lift_port

theorem lift_crewAt : Lifts p.crewAt :=
  (lift_portAt g h).post p.lift_crew

theorem lift_stop : Lifts p.stop :=
  .sum_cases lid.fst (lid.fst.post (lift_portAt g h)).fst

theorem pay_portable : p.pay.Portable where
  coupon := .sum_cases (.const _)
    ((lid.fst.post (lift_carrierAt h)).word_single
      ((lid.fst.post (lift_times h)).standard (fun n => (n : ℤ))))
  coin := .sum_cases (.const _)
    ((lid.fst.post (lift_times h)).smul (lid.fst.post (lift_crewAt g h))).neg
  internal := .sum_cases (.const _) (.const _)

end Press

omit [Request] [Design] [Forecast] [Zoom] in
theorem lift_split {A R B S X Y C T : Type} [Reps A R] [Reps B S] [Reps X Y] [Reps C T]
    {f : (A ⊕ B) × X → C}
    (hl : Lifts fun z : A × X => f (.inl z.1, z.2))
    (hr : Lifts fun z : B × X => f (.inr z.1, z.2)) :
    Lifts f := by
  refine ⟨fun z => z.1.elim (fun a => hl.model (a, z.2)) (fun b => hr.model (b, z.2)), ?_⟩
  rintro ⟨a | b, x⟩ - y hy
  · obtain ⟨_, h, e⟩ := hy.fst
    refine (hl.models (a := (a, x)) trivial (h.pair hy.snd)).congr (e.mono ?_)
    intro i he
    dsimp only at he ⊢
    rw [he]
    rfl
  · obtain ⟨_, h, e⟩ := hy.fst
    refine (hr.models (a := (b, x)) trivial (h.pair hy.snd)).congr (e.mono ?_)
    intro i he
    dsimp only at he ⊢
    rw [he]
    rfl

theorem Press.lift_whistle {p : Press} {H} (g : p.Good H) :
    Lifts (Function.uncurry p.whistle) :=
  lift_split g.lift_signal (.const 0)

/-! ## Reading a gateway -/

namespace Gateway
variable (f : Gateway)

theorem heard_inl (i t y) : f.road.Heard (.inl i) t y :=
  fun _ h => (h rfl).elim

theorem heard_inr (a : f.Emit) (t y) :
    f.road.Heard (.inr a) t y ↔ (f.front (f.carrierAt a.1)).Outer f.c (t, y) := by
  constructor
  · exact fun h => h _ ((f.coupon_ne _ _).mpr rfl)
  · intro h i hi
    obtain rfl := (f.coupon_ne _ _).mp hi
    exact h

theorem load_inl (s i) : f.road.load s (f.pay.change (.inl i)) = 0 := by
  rw [Road.load, f.read_cost, Press.bill_inl]
  simp [Road.loadS]

theorem load_inr (a : f.Emit) :
    f.road.load (f.half (f.target a.1)) (f.pay.change (.inr a)) = 0 := by
  rw [Road.load, f.read_cost, Press.bill_inr]
  simp only [Road.loadS, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
  change _ • (_ - (f.crew _).dot (fun _ => (1 : ℤ))) = 0
  rw [f.crew_mass, ← f.toll_target, sub_self, smul_zero]

namespace Won
variable {f} (h : f.Won)
include h

theorem freq_crew (i : f.Target) :
    (f.crew (f.port i)).dot (fun j => (f.g j).freq) = (f.front (f.carrier i)).freq := by
  rw [h.nails.freq_crew, h.pins.freq]

theorem phase_change (τ a u) :
    f.road.phase (f.pay.change τ) a u =
      -(f.whistle τ (u 2) + f.ripple τ (tailXY u)) := by
  have ht : f.road.tone (f.pay.change τ) = 0 := h.tone τ
  have hf : f.road.freq (f.pay.change τ) = 0 := h.keyed.balance τ
  rw [Road.phase_def, ht, hf, zero_mul, zero_mul, zero_add, zero_add, ripple]
  unfold tailXY
  abel

/-- Payment identity in chirp phases. -/
theorem phase_sum (τ a u) :
    ∑ i : f.Leg, (f.arrow (τ, i)).chirp.phase f.c a u =
      f.bill (fun i => (f.front i).phase f.c a u) (fun j => (f.g j).phase f.c a u) τ +
      f.whistle τ (u 2) + f.ripple τ (tailXY u) := by
  have hh := h.phase_change τ a u
  rw [Road.phase, f.read_cost] at hh
  rw [add_assoc]
  rw [← neg_neg (_ - _), neg_sub, neg_inj, sub_eq_iff_eq_add'] at hh
  exact hh

end Won

end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
