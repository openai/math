module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Radius
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Volume
import OAI.AlgebraicGeometry.ZilberPink.Grid.Truncate.Cost
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open RealAPI ComplexAPI Band Wire.Register
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

private def premium := Clip.hot.choose

@[implicit_reducible] private def toll [M : World] [Arith M] {e : ★ Engine}
    (x y : ShortPad e) := sSqrt (x.D y / r e)

@[implicit_reducible] private def gel [M : World] [Arith M] {e : ★ Engine}
    (z : ★ ℂ) (y : ShortPad e) :=
    (premium:★ ℝ) / sSqrt (r e) + 8 * (toll ((flare e).scale z) y +
    toll ((shade e).scale z) y + toll (foot e) y)

private theorem cost : ∀ᵂ M, ∀ {e : ★ Engine} {β : ★ ℝ}, 0 ≤ β →
    ∀ {j : ★ ℕ}, (j:★ ℝ)*sLog 2 ≤ 2*engineK e ^ β →
    ∀ {K : Band}, K.hi ≤ 0 → digitCost K.hi - (digitCost K.lo + digitCost K.lo) ≤ (1 - β) * r e →
    ∀ {y : ShortPad e}, y.Viable → 0 < r e →
    rig.width * (K.wire .unit).cost - temp rig (y.band K) ≤
      gel (sExp (-((j : ★ ℝ) * sLog 2))) y * r e := by
  eventually M =>
  transfer
  intro e β β₀ j g K hi short y hy pos
  simp only [Nat.cast_ofNat] at *
  have len : (K.len:ℝ) = K.hi-(K.lo:ℝ) := by exact_mod_cast K.len_int
  have d := Clip.hot.choose_spec e j β β₀ g K hi (by rw [len]; linarith only [short]) y hy
  refine le_trans (le_trans ?_ d) ?_
  · apply le_of_eq
    rw [Therm.width]
    have alg (u l w t : ℝ) : (u-l)*w - (t-l*w) = u*w - t := by ring
    exact alg _ _ _ _
  · simp only [StateSpace.wire_positive_scalar,neg_neg]
    rw [Real.sqrt_div' _ pos.le,Real.sqrt_div' _ pos.le,Real.sqrt_div' _ pos.le,
        ← add_div,← add_div,← mul_div_assoc, ← add_div]
    conv_rhs => rhs; rw [← Real.sq_sqrt pos.le]
    rw [sq, ← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr pos).ne',mul_comm (Real.sqrt _)]
    exact le_rfl

theorem chunk : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) {β : ★ ℝ}, 0 ≤ β →
    ∀ Y, b.Z ≤ Y →
    scale (pulse (engineK e) β) b.V ≤ Y →
    scale (pulse (engineK e) β) (conj b.V) ≤ Y →
    ∀ K : Band, K.hi ≤ 0 →
      K.right (r e) - (K.left (r e) + K.left (r e)) < 1 - trim β →
      band K Y = ⊤ := by
  eventually M =>
  intro _ e b β β₀ Y lo le le' K hi chunk
  obtain ⟨j,f,g⟩ : ∃ j : ★ ℕ, engineK e ^ β ≤ j * sLog 2 ∧
      (j:★ ℝ) * sLog 2 ≤ 2 * engineK e ^ β := by
    transfer [β₀]
    simp only [Nat.cast_ofNat]
    have p := Real.one_le_rpow e.fuel.k_one β₀
    have l := Real.log_pos (by norm_num : (1:ℝ)<2)
    refine ⟨⌈e.k ^ β / Real.log 2⌉₊,(div_le_iff₀ l).mp (Nat.le_ceil _),?_⟩
    change (1:ℝ) ≤ e.k ^ β at p
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_nonneg (zero_le_one.trans p) l.le)).le l.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ l.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let z : ★ ℂ := sExp (-((j : ★ ℝ) * sLog 2))
  have zn : cnorm z = sExp (-((j : ★ ℝ) * sLog 2)) := cnorm_of_nonneg (exp_pos _).le
  have zp : 0 < cnorm z := zn.symm ▸ exp_pos _
  have nz : z ≠ 0 := by simpa [cnorm_eq_zero] using zp.ne'
  have less (X : b.Orb Unit) : scale z X ≤ scale (pulse (engineK e) β) X :=
    scale_compare nz (pulse_ne _ _) (stamp_mono b.huge_k zp
      (by rwa [zn,norm_pulse,exp_le_exp,neg_le_neg_iff])) _
  have h := ‡heart b
  obtain ⟨y,sy⟩ := sound_exists Y
  have tiny {x : ShortPad e} {X : b.Orb Unit} (sx : b.Sound x X) (l : X ≤ Y) : Tiny (toll x y) := by
    unfold toll
    apply Tiny.sqrt
    apply b.good.zoom_unit_zero.mp
    exact (sx.gap sy).symm.trans (gap_zero.mpr l)
  let err := gel z y
  have te : Tiny err := by
    unfold err gel
    exact ((Limited.natCast _).div_huge b.huge.sqrt).add ((Limited.ofNat _).mul_tiny
      (((tiny (h.flare_sound.scale nz) ((less _).trans le)).add
        (tiny (h.shade_sound.scale nz) ((less _).trans le'))).add (tiny h.foot_sound lo)))
  have short :
      digitCost K.hi - (digitCost K.lo + digitCost K.lo) ≤ (1 - β) * r e := by
    by_contra! a
    have l := zoom_mono b.huge.nonneg a.le
    rw [map_sub,map_add,zoom_apply,mul_div_cancel_right₀ _ b.huge.ne_zero,map_sub,trim_one] at l
    exact chunk.not_ge l
  refine eq_of_size_le le_top ?_
  rw [size_top,(sy.band K).size,Wire.mass,← b.good.zoom_width_mul,
    ← sub_nonpos, ← map_sub]
  have cost0 : zoom (rig.unit (r e)) (err * r e) = 0 :=
    b.good.zoom_unit_zero.mpr (by rwa [mul_div_cancel_right₀ _ b.huge.ne_zero])
  refine (zoom_mono b.uh.nonneg ?_).trans cost0.le
  exact ‡cost β₀ g hi short sy.viable b.huge.pos

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
