module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Rush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Fund

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Budget for one request and asymptotic room

The spectral realization requires absolute constant C for a fixed finite
list of demands. Having chosen it, we use a large speed. The guards here
will suffice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
open Stock

/-- Cost per request (one letter or one equation). -/
def chips (g : Speed) (C : ℕ) : ℝ × ℝ :=
  ((g.drive + 1) + (2*(C*g.N)+1), (2*(C*g.N)+1)^2)

lemma chips_line (g : Speed) (C : ℕ) :
    2*((C:ℝ)*g.N)+1 ≤ (chips g C).1 :=
  le_add_of_nonneg_left (add_nonneg g.drive_pos.le zero_le_one)

lemma chips_drive (g : Speed) (C : ℕ) :
    g.drive+1 ≤ (chips g C).1 :=
  le_add_of_nonneg_right (by positivity)

lemma chips_nonneg (g : Speed) (C : ℕ) : 0 ≤ chips g C :=
  ⟨le_trans (by positivity) (chips_line g C),sq_nonneg _⟩

namespace Stock.Speed

def limit (g : Speed) : ℕ := g.tick ^ 10

def power (g : Speed) : ℕ := g.N ^ 12

lemma power_pos (g : Speed) : 0 < g.power := pow_pos g.N_pos _

end Stock.Speed

structure Guard (g : Speed) (C : ℕ) (D δ : ℝ) : Prop where
  deep : 1200 ≤ C
  tol : 0 ≤ D
  tick : g.tick ^ 1000 = g.N
  narrow : D/g.N ≤ 1
  close : D/g.N ≤ δ
  paid : g.H^2+1 ≤ g.tick
  telescope : 2*D+1 ≤ g.tick
  extra : g.charge*g.err ≤ 1
  rate : g.power*(g.charge+1)+g.penalty ≤ (g.power:ℝ)*g.tick

namespace Guard

variable {g : Speed} {C : ℕ} {D δ : ℝ}

lemma limit_pos (g : Speed) : 0 < g.limit := pow_pos g.tick_pos _

lemma limit_eq (h : Guard g C D δ) : g.limit^100 = g.N :=
  by rw [Speed.limit, ← pow_mul, show 10*100=1000 from rfl, h.tick]

lemma power (h : Guard g C D δ) : g.power ≤ g.limit ^ C := by
  rw [Speed.power,← h.limit_eq,← pow_mul,show 100*12=1200 from rfl]
  apply pow_le_pow_right₀ (show 1 ≤ g.limit from limit_pos _)
  exact h.deep

lemma radius (g : Speed) : g.tick ^ 8 ≤ g.limit :=
  Nat.pow_le_pow_right g.tick_pos (by decide : 8 ≤ 10)

lemma mesh (h : Guard g C D δ) : g.N ≤ g.limit ^ 101 :=
  h.limit_eq.symm.trans_le (Nat.pow_le_pow_right (limit_pos _) (by decide))

lemma two (h : Guard g C D δ) : 2 ≤ C := le_trans (by decide) h.deep

lemma one (h : Guard g C D δ) : 1 ≤ C := le_trans (by decide) h.two

lemma big (h : Guard g C D δ) : (1200 : ℝ) ≤ C := by exact_mod_cast h.deep

lemma error (h : Guard g C D δ) : 0 ≤ δ :=
  le_trans (div_nonneg h.tol g.N_pos'.le) h.close

open Filter

private def rent (g : Speed) : ℝ := (2*g.H+1)*g.H^3

private lemma cheap_rent : Cheap rent :=
  (((Cheap.const (by norm_num : (0:ℝ) ≤ 2)).mul Cheap.H).add
    (Cheap.const zero_le_one)).mul (Cheap.H.pow _)

private lemma drive (g : Speed) : g.drive = rent g * g.N := by
  unfold rent Speed.drive Speed.spend
  rw [mul_comm (g.N:ℝ),mul_assoc]

private lemma cheap_charge : Cheap Speed.charge :=
  Cheap.H.mul ((Cheap.H.mul (Cheap.H.pow 7)).add (Cheap.H.pow 7))

private lemma penalty : ∀ᶠ g in rush, g.penalty ≤ g.power := by
  filter_upwards [cheap_rent.N] with g hg
  rw [Speed.penalty,drive,Speed.power,Nat.cast_pow,
      show 12 = 2+10 from rfl,pow_add,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg g.N_pos'.le)
    (pow_nonneg g.N_pos'.le _)

lemma eventually (hc : 1200 ≤ C) (hd : 0 ≤ D) (he : 0 < δ) :
    ∀ᶠ g in rush, Guard g C D δ := by
  have one := Cheap.const zero_le_one
  filter_upwards [tick_pow, (Cheap.const hd).N, (Cheap.const (div_nonneg hd he.le)).N,
    ((Cheap.H.pow 2).add one).tick,
    (Cheap.const (by positivity : 0 ≤ 2*D+1)).tick,
    (cheap_charge.mul (Cheap.H.pow 2)).N, ((cheap_charge.add one).add one).tick, penalty]
    with g tick narrow close paid telescope extra rate price
  refine ⟨hc,hd,tick,(div_le_one g.N_pos').mpr narrow,?_,paid,telescope,?_,?_⟩
  · exact (div_le_iff₀ g.N_pos').mpr (by simpa only [mul_comm δ] using (div_le_iff₀ he).mp close)
  · rw [Speed.err, ← mul_div_assoc]
    exact (div_le_one g.N_pos').mpr extra
  · apply le_trans _ (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _))
    rw [mul_add _ (_+1),mul_one]
    exact add_le_add_right price _

lemma limits (n : ℕ) : ∀ᶠ g in rush, n ≤ g.limit := by
  filter_upwards [(Cheap.const (Nat.cast_nonneg n)).tick] with g h
  exact (Nat.cast_le.mp h).trans (by simpa only [Speed.limit,pow_one] using Nat.pow_le_pow_right g.tick_pos (by decide : 1 ≤ 10))

lemma budget (C m : ℕ) : ∀ᶠ g in rush,
    m • chips g C ≤ ((g.limit:ℝ)^120,(g.limit:ℝ)^203) := by
  have line (g : Speed) : 2*((C:ℝ)*g.N)+1 ≤ (2*C+1)*g.N := by
    linarith only [g.N_one]
  have one := Cheap.const zero_le_one
  have cm := Cheap.const (Nat.cast_nonneg m)
  have scale := Cheap.const (by positivity : 0 ≤ 2*(C:ℝ)+1)
  filter_upwards [tick_pow, (cm.mul ((cheap_rent.add one).add scale)).tick,
    (cm.mul (scale.pow 2)).tick] with g ht hdr hp
  have eq : g.limit ^ 100 = g.N := by
    rw [Speed.limit,← pow_mul,show 10*100=1000 from rfl,ht]
  have bp : 1 ≤ (g.limit:ℝ) := Nat.one_le_cast.mpr (limit_pos g)
  have tick : (g.tick:ℝ) ≤ g.limit := by
    exact Nat.cast_le.mpr (by simpa only [Speed.limit,pow_one] using Nat.pow_le_pow_right g.tick_pos (by decide : 1 ≤ 10))
  have meq : (g.limit:ℝ) ^ 100 = g.N := by exact_mod_cast eq
  simp only [chips, Prod.smul_mk, nsmul_eq_mul, Prod.mk_le_mk]
  constructor
  · apply le_trans _ (pow_le_pow_right₀ bp (by decide : 1+100 ≤ 120))
    rw [pow_add,pow_one,meq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hdr.trans tick) g.N_pos'.le)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [drive, add_mul (_+1), add_mul (rent g), one_mul]
    exact add_le_add (add_le_add le_rfl g.N_one) (line g)
  · apply le_trans _ (pow_le_pow_right₀ bp (by decide : 1+100*2 ≤ 203))
    rw [pow_add,pow_one,pow_mul,meq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hp.trans tick) (sq_nonneg _))
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (line g) _) (Nat.cast_nonneg _)

end Guard
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
