module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Triangle
public import OAI.NumberTheory.Langlands.PointCost

import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! A gauge whose entire image is killed by a meter. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

def Spent (f : Gauge R) (a : R.C → ℝ) : Prop := rkArrow a f.U.incl = 0

structure Meter (a : R.C → ℝ) (c : ℝ) : Prop extends IsProbe a c where
  spectator : Spectator a

structure Paid (a : R.C → ℝ) (c : ℝ) : Prop extends Meter a c where
  paid (X) [IsTorsion X] : a X ≤ R.deg X

variable {a b c : R.C → ℝ} {u v : ℝ} {f g : Gauge R}

lemma spent_iff (h : Meter a u) : f.Spent a ↔ a f.U.quot = u * f.B.rank := by
  rw [Spent, h.read.rk_incl, h.toIsProbe.apply_bundle, sub_eq_zero, eq_comm]

namespace Paid

variable (h : Paid a u)
include h

lemma tensor (s : f.Spent a) (X) : a (X ⊗ₒ f.U.quot) = a X * f.B.rank := by
  have r := h.read
  obtain ⟨Y,p,hY,hp⟩ := R.cover' X
  have : IsBundle Y := ⟨hY⟩
  have z : rkArrow a (X ◁ₐ f.U.incl) = 0 := by
    refine le_antisymm ?_ (r.rk_nonneg _)
    have ep : (p ▷ₐ f.U.obj).Epic := (R.rightExact_right _).map_epic hp
    rw [← r.rk_epic_seq ep, wr_seq_wl, ← wl_seq_wr]
    apply (r.rk_seq_le_left ..).trans
    rw [h.spectator.rkArrow_wl r, show rkArrow _ _ = 0 from s, mul_zero]
  have re := R.rightExact_left X f.U.short.exact f.U.short.epic
  have eq := r.rk_add re.1 re.2
  change rkArrow a (X ◁ₐ _) + a (X ⊗ₒ _) = a (X ⊗ₒ _) at eq
  rwa [z, zero_add, h.spectator X f.B.obj, ← f.B.rank_eq_rk] at eq

lemma bill (s : f.Spent a) (X) : a X ≤ f.bill X := by
  rw [Gauge.bill, le_div_iff₀ f.pos, ← h.tensor s]
  exact h.paid _

lemma mass (s : f.Spent a) : u ≤ f.mass := by
  rw [Gauge.mass, le_div_iff₀ f.pos, ← (spent_iff h.toMeter).mp s]
  exact h.paid _

lemma pair (s : f.Spent a) (t : g.Spent a) : u ≤ f.pair g := by
  rw [pair_bill, le_div_iff₀ f.pos, ← (spent_iff h.toMeter).mp s]
  exact h.bill t _

lemma excess {X} {A : R.Bundle} {p : Mor A.obj X} (hp : p.Epic)
    (s : f.Spent a) : f.bill X - a X ≤ A.rank * (f.mass - u) := by
  let q : Mor _ _ := p ▷ₐ f.U.quot
  have e : ShortExactA q.ker.incl q :=
    ⟨q.ker.incl_monic, q.exact_ker, (R.rightExact_right _).map_epic hp⟩
  have es := h.read.short_le e
  have k := h.paid q.ker.obj
  have d := R.deg_exact e
  simp [← A.rank_eq_rk] at d
  rw [h.tensor s, h.tensor s, h.toIsProbe.apply_bundle] at es
  unfold Gauge.bill Gauge.mass
  rw [mul_sub, ← mul_div_assoc]
  apply le_of_mul_le_mul_right _ f.pos
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ f.pos.ne', div_mul_cancel₀ _ f.pos.ne']
  linarith only [es,k,d]

end Paid

lemma Spent.product (hb : Meter b u) (hc : Meter c v)
    (m : Blend a b c) (r : IsReading a) (s : f.Spent b) (t : g.Spent c) :
    (f.product g).Spent a := by
  change rkArrow a (f.U.incl ⊗ₐ g.U.incl).range.incl = 0
  rw [r.rk_range, ← wr_seq_wl]
  refine le_antisymm ?_ (r.rk_nonneg _)
  refine (m.upper ..).trans ?_
  rw [hb.spectator.rkArrow_wr hb.read, hc.spectator.rkArrow_wl hc.read,
    show rkArrow _ _ = 0 from s, show rkArrow _ _ = 0 from t, mul_zero, zero_mul, add_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
