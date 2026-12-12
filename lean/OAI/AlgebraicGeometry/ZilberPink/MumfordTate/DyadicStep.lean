module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Shift
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Level
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Target

/-!
# A dyadic pace
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

section
variable [M : World] [Arith M] [Band.LevelKit M]

structure DyadicStep (D : ℕ) (r : ★ℕ) (k : ★ℝ) : Prop where
  pos : 0 < D
  power : (twoRaised (r : ★ℤ)).val ^ D = k
  huge : Huge k

namespace DyadicStep
variable {D : ℕ} {r : ★ℕ} {k : ★ℝ}

lemma speed (p : DyadicStep D r k) : (D : ★ℝ) * level (sLog k) (r : ★ℤ) = 1 := by
  rw [show Grid.level (sLog k) (r : ★ℤ) = lg k (twoRaised (r : ★ℤ)).val from
    (lg_twoRaised k _).symm, ← lg_pow (twoRaised (r : ★ℤ)).ne_zero, p.power, lg,
    abs_of_pos p.huge.pos, zoom_self p.huge.log.ne_zero]

lemma tick (p : DyadicStep D r k) : Grid.level (sLog k) (r : ★ℤ) = 1 / D :=
  (eq_div_iff (Nat.cast_pos.mpr p.pos).ne').mpr ((mul_comm ..).trans p.speed)

lemma tick_pos (p : DyadicStep D r k) : 0 < Grid.level (sLog k) (r : ★ℤ) := by
  rw [p.tick]; have := p.pos; positivity

lemma tick_le (p : DyadicStep D r k) : Grid.level (sLog k) (r : ★ℤ) ≤ 1 := by
  rw [p.tick]; rw [div_le_one (Nat.cast_pos.mpr p.pos)]; exact_mod_cast p.pos

lemma limited (p : DyadicStep D r k) : Limited (Grid.level (sLog k) (r : ★ℤ)) :=
  Limited.one.of_le p.tick_pos.le p.tick_le

lemma beat (p : DyadicStep D r k) : Grid.level (sLog k) ((D : ★ℤ)*(r : ★ℤ)) = 1 := by
  rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul,p.speed]

lemma ticks (p : DyadicStep D r k) (z : ℤ) :
    Limited (Grid.level (sLog k) ((z : ★ℤ)*(r : ★ℤ))) := by
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
  exact (Limited.intCast z).mul p.limited

lemma count (p : DyadicStep D r k) {n : ℕ} (h : 2*n ≤ D) :
    Cost k (1/2) ((twoRaised (r : ★ℤ)).val ^ n) := by
  apply Cost.of_le _ (le_abs_self _)
  rw [lg_cost p.huge (pow_ne_zero _ (twoRaised _).ne_zero), lg_pow (twoRaised _).ne_zero,
    lg_twoRaised]
  change n * Grid.level (sLog k) (r : ★ℤ) ≤ _
  rw [p.tick,mul_one_div,map_div₀,map_one,map_ofNat,div_le_div_iff₀ (Nat.cast_pos.mpr p.pos)
    (by norm_num), one_mul, mul_comm]
  exact_mod_cast h

end DyadicStep
end

abbrev radix [M : World] (r : ★ℕ) : ★ℝ := (2 : ★ℝ) ^ r

lemma two_radix : ∀ᵂ M, ∀ r : ★ℕ, (twoRaised (r : ★ℤ)).val = radix r := by
  eventually M =>
  intro r
  change (2 : ★ℝ) ^ (r : ★ℤ) = _
  transfer; simp

lemma paced : ∀ᵂ M, ∀ {r : ★ℕ}, Huge (radix r) → ∀ {D : ℕ}, 0 < D →
    DyadicStep D r (radix r ^ D) := by
  eventually M =>
  intro r h D d
  exact ⟨d, congrArg (· ^ D) (‡two_radix r), h.pow d.ne'⟩

lemma feather_pace : ∀ᵂ M, ∀ {u x}, Huge u → Subpower u x →
    ∃ r : ★ℕ, 1 ≤ r ∧ Huge (radix r) ∧ Subpower (radix r) x ∧ Subpower u (radix r) := by
  eventually M =>
  intro u x h z
  obtain ⟨w,g,hx,l⟩ := z.interpolate h
  obtain ⟨r,a,b,c⟩ : ∃ r : ★ℕ, 1 ≤ r ∧ w ≤ radix r ∧ radix r ≤ w * 2 := by
    transfer [g.one_le]
    obtain ⟨s,t,q⟩ := exists_nat_pow_near (x:=w) (y:=2) (by assumption) (by norm_num)
    refine ⟨s+1,by omega,q.le,?_⟩
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right t (by positivity)
  have j := g.of_le b
  exact ⟨r,a,j,hx.trans (Poly.self.of_le b) g.nonneg j,
    (l.mul (.ofNat h 2) g.nonneg h).of_le c⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
