module
public import OAI.NumberTheory.BSD.RADCOM.C13.Center.Double
import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CohAffine
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact

/-!
# Vertical degree law

Centering does not affect degree. The doubling comparison bounds the
degree on both sides as one marker width goes to zero, pinning the
constant and linear terms. But the degree is itself affine along this
width line by pencil exactness.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Center

open Function Filter Topology

/-- Pin an affine function on a positive rational ray by a second-order
sandwich. -/
private lemma pin (f : ℚ → ℝ)
    (aff : ∀ b : ℚ, 0 < b → MidAffine b f)
    (d p q : ℝ)
    (lo : ∀ x : ℚ, 0 < x → x * (d + p * x) ≤ f x)
    (hi : ∀ x : ℚ, 0 < x → f x ≤ x * (d + q * x))
    {a : ℚ} (ha : 0 < a) : f a = a * d := by
  let s := f (a+1) - f a
  let b := f a - a * s
  have eq (x : ℚ) (hx : 0 < x) : f x = b + x * s := by
    rw [(aff _ (lt_min ha hx)).eq (min_le_left ..) (min_le_right ..)]
    unfold b s; ring
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℚ), 0 < x := self_mem_nhdsWithin
  have t : Tendsto (fun x : ℚ => (x : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Rat.continuous_coe_real.tendsto 0).mono_left nhdsWithin_le_nhds
  have lin (c) : Tendsto (fun x : ℚ => d + c * x) (𝓝[>] 0) (𝓝 d) := by
    simpa using (t.const_mul c).const_add d
  have quad (c) : Tendsto (fun x : ℚ => x * (d + c * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using t.mul (lin c)
  have tb : Tendsto f (𝓝[>] 0) (𝓝 b) := by
    simpa using ((t.mul_const s).const_add b).congr' (pos.mono (fun x hx => (eq x hx).symm))
  have bz := tendsto_nhds_unique tb (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (quad p) (quad q) (pos.mono lo) (pos.mono hi))
  simp only [bz, zero_add] at eq
  have l : d ≤ s := by
    apply le_of_tendsto (lin p)
    filter_upwards [pos] with x hx
    rw [← mul_le_mul_iff_right₀ (Rat.cast_pos (K := ℝ) |>.mpr hx), ← eq x hx]
    exact lo x hx
  have r : s ≤ d := by
    apply ge_of_tendsto (lin q)
    filter_upwards [pos] with x hx
    rw [← mul_le_mul_iff_right₀ (Rat.cast_pos (K := ℝ) |>.mpr hx), ← eq x hx]
    exact hi x hx
  rw [eq a ha, le_antisymm r l]

namespace Vertical

variable {T : Tower} [T.Laws] {W : Coh}
variable {d : ℕ} {Y : Fin d → ℕ} {l : ℕ}
variable {F : Pen T W.C} {ρ D c : ℝ}
variable (e : Vertical Y l F ρ D c)
variable {a t u : Fin d → ℚ} {i : Fin d}
include e

private lemma affine (ha : Pos a) (i t r) (b : ℚ) (hb : 0 < b) :
    MidAffine b (fun x => W.d (F.obj (width Y l (update a i x) t r))) := by
  intro x q hx hq
  have hw := e.width_mem (ha.update i (hb.trans_le hx)) t r
  have hv := e.width_mem (ha.update i (add_pos (hb.trans_le hx) hq)) t r
  rw [width_add] at hv
  dsimp only
  rw [width_add Y l a t i (x+q) q r, width_add Y l a t i x q r, ← two_mul]
  exact (e.toEx.d_affine hw (e.on_step hw hv) (e.frame.step i hq _)).symm

variable [Pen.Steps] [W.Strict]

private lemma neighbor (h : Neighbor t u i)
    (known : ∀ a, Pos a → ∀ r,
      W.d (F.obj (width Y l a t r)) = volume a * (D + c * r))
    (ha : Pos a) (r) :
    W.d (F.obj (width Y l a u r)) = volume a * (D + c * r) := by
  let p := other a i * c * ((u i : ℝ) - t i)^2
  have hh : W.d (F.obj (width Y l (update a i (a i)) u r)) =
      (a i : ℝ) * (other a i * (D + c * r)) := by
    refine pin _ (e.affine ha i u r) _ (-p) (2*p) ?_ ?_ (ha i)
    · intro x hx
      have g := e.d_le (e.frame.double ha (half_pos hx) h (r - x * (u i - t i)^2))
      rw [mul_div_cancel₀ _ two_ne_zero, sub_add_cancel, known _ (ha.update i (half_pos hx)), volume_update] at g
      refine le_trans (le_of_eq ?_) g
      dsimp only [p]
      push_cast
      ring
    · intro x hx
      have g := e.d_le (e.frame.double ha hx h.symm r)
      rw [known _ (ha.update i (mul_pos zero_lt_two hx)), volume_update] at g
      rw [← mul_le_mul_iff_right₀ (zero_lt_two : (0 : ℝ) < 2)]
      refine g.trans_eq ?_
      dsimp only [p]
      push_cast
      ring
  rw [← mul_assoc, ← volume_update, update_eq_self] at hh
  exact hh

public lemma degree (ha : Pos a) (t r) :
    W.d (F.obj (width Y l a t r)) = volume a * (D + c * r) := by
  have all : ∀ s b, Pos b → ∀ q,
      W.d (F.obj (width Y l b s q)) = volume b * (D + c * q) := by
    refine along 0 ?_ ?_
    · intro b hb q
      rw [width, centerWidth_zero]
      exact e.deg hb q
    · exact fun _ _ _ h _ ih _ hb q => e.neighbor h ih hb q
  exact all t a ha r

public lemma degree_half (ha : Pos a) (i t r) :
    2 * W.d (F.obj (width Y l (update a i (a i / 2)) t r)) =
      W.d (F.obj (width Y l a t r)) := by
  have hv := volume_update a i (a i)
  rw [update_eq_self] at hv
  rw [e.degree (ha.update i (half_pos (ha i))), e.degree ha, volume_update, hv]
  push_cast; ring

end Vertical
end OAI.NumberTheory.BSD.RADCOM.C13.Center
