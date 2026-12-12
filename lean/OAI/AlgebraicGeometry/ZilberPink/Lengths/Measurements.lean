module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.JointDiagram
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Simultaneous
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Shift

/-!
# Interpreting measurements

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds Grid Nonstandard Wire Wire.Register ValuedLattice
open HodgeEstimate

section
variable [M : World] [Arith M] [RegisterKit M]
  {t : Temp} {ρ tol T : ★ ℝ} {A : Wire}

omit [RegisterKit M] in
lemma error_of_tiny {x : ★ ℝ} (small : Tiny (x / ρ)) (pos : 0 < ρ) (htol : 0 < st tol) :
    x ≤ tol * ρ :=
  (div_le_iff₀ pos).mp (small.lt_of_not_tiny
    (not_tiny_of_st_ne_zero htol.ne') (pos_of_st_pos htol).le).le

/-- The output we wish to synchronize. -/
def reading (T : ★ ℝ) {b : ValuedLattice ρ} (X : b.Obj A) :=
  st T * st (size X)

lemma reading_recovers {b : ValuedLattice ρ} (X : b.Obj A) (nar : A.Narrow ρ)
    (pos : 0 < st T) :
    realEmbed (reading T X / st T) = size X := by
  rw [reading, mul_div_cancel_left₀ _ pos.ne', ← trim_of_limited (size_limited X nar),
    size_trim]

variable {a : ★ Arena} {b : RegisterModel ρ a t} {x y : A.Register a} {X : b.Obj A}

lemma temp_reading (hx : b.Rep x X) (nar : A.Narrow ρ) :
    Limited (temp t x / ρ) ∧ st (temp t x / ρ) = reading t.width X := by
  have eq := hx.size.trans (zoom_apply _ _)
  have lim := size_limited X nar
  have l := limited_trim.mp (eq ▸ lim : Limited (trim (temp t x / t.unit ρ)))

  rw [show temp t x / ρ = t.width * (temp t x / t.unit ρ) by
    rw [Temp.unit, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ b.good.width_pos.ne']]
  refine ⟨b.good.limited.mul l, ?_⟩
  rw [b.good.limited.st_mul l, reading, eq, trim_of_limited l, st_map_real]

lemma near_margin (hx : b.Rep x X) (hy : b.Rep y X) (htol : 0 < st tol) :
    rd x y ≤ tol * sSqrt ρ :=
  error_of_tiny (hx.near hy) b.huge.sqrt.pos htol

lemma shake_margin (hx : b.Rep x X) (htol : 0 < st tol) :
    shake (.id A) x x ≤ tol * sSqrt ρ :=
  error_of_tiny hx.tiny_shake b.huge.sqrt.pos htol

lemma D_margin (hx : b.Rep x X) (htol : 0 < st tol) :
    D x x ≤ tol * ρ := by
  rw [← FeeKit.fee_id]
  exact error_of_tiny hx.live.free b.huge.pos htol

end

lemma slim_exists :
    ∀ᵂ M, ∀ k : ★ ℝ, Huge k →
      ∀ (A H L : Wire) (r : ★ Region),
        A.Small (sLog k) → H.Small (sLog k) → L.Small (sLog k) →
        Limited (☆((r.len : ℝ)) / sLog k) →
        ∃ N : ★ ℕ, Standard N ∧
          ☆(3 ≤ N ∧ Slim k N A.X ∧ Slim k N H.X ∧ Slim k N L.X ∧
            r.len ≤ N * Real.log k) := by
  eventually M =>
  intro k hk A H L r hA hH hL len
  have wt (B : Wire) (h : B.Small (sLog k)) :
      Limited (max (B.cost / sLog k) (B.rank : ★ ℝ)) :=
    (narrow_iff.mp h.narrow).max h.standard.limited
  obtain ⟨n,h⟩ := ((Limited.ofNat 3).max ((wt A hA).max ((wt H hH).max
    ((wt L hL).max len)))).exists_nat_gt
  refine ⟨n, standard_natCast _, ?_⟩
  have le := h.le
  have pos := hk.log.pos
  transfer [le,pos]
  simp only [max_le_iff, div_le_iff₀ pos] at le
  obtain ⟨three,ba,bh,bl,b⟩ := le
  refine ⟨by exact_mod_cast three, ?_, ?_, ?_, b⟩
  · exact ⟨by rw [A.width_eq]; exact ba.1, Nat.cast_le.mp ba.2⟩
  · exact ⟨by rw [H.width_eq]; exact bh.1, Nat.cast_le.mp bh.2⟩
  · exact ⟨by rw [L.width_eq]; exact bl.1, Nat.cast_le.mp bl.2⟩

end OAI.AlgebraicGeometry.ZilberPink.Lengths
