module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active

/-!
# Regrading active slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Price
namespace Glass

variable (g : Glass) {F : GField} {r w : ℝ}
variable {m n : ℝ → Profile F.G → Profile F.G → ℝ}

theorem exp_shift (x : ℝ) :
    g.a * Real.exp (x+g.shift) = g.d * Real.exp x := by
  rw [Real.exp_add, ← g.mul_exp_shift]; ring

theorem fits {f : Profile F.G} (h : Fits w f) :
    Fits (g.a*w) (g.read f) := by
  unfold Fits; rw [mass_read]
  exact mul_le_mul_of_nonneg_left h g.age_pos.le

section

variable (hm : ∀ H f k, m (g.d*H) (g.read f) (g.read k) = g.d * n H f k)
include hm

theorem bound {p q B}
    (h : BoundTest r (Fits (g.a*w)) m (g.read p) (g.read q) (g.a*(g.d*B))) :
    BoundTest (r*g.a) (Fits w) n p q B := by
  intro f hs hf H hH
  apply le_of_mul_le_mul_left _ g.depth_pos
  rw [← hm, read_add, read_add]
  refine (h _ (g.read_step hs) ?_ _ (mul_nonneg g.depth_pos.le hH)).trans_eq ?_
  · rw [← read_add, ← read_add]; exact g.fits hf
  · rw [mass_read]; ring

theorem matching {p q D}
    (h : MatchTest r (Fits (g.a*w)) m (g.read p) (g.read q) (g.d*D)) :
    MatchTest (r*g.a) (Fits w) n p q D := by
  intro f hs hp hq H hH hD
  have l := h _ (g.read_step hs)
    (by rw [← read_add]; exact g.fits hp) (by rw [← read_add]; exact g.fits hq) _
    (mul_nonneg g.depth_pos.le hH) (mul_le_mul_of_nonneg_left hD g.depth_pos.le)
  rw [← read_add, ← read_add, hm, mass_read] at l
  apply le_of_mul_le_mul_left _ g.depth_pos
  apply le_trans _ l
  exact le_of_eq (by ring)

variable {L : ℝ} {c : ℤ → F.G → F.G → ℝ}

omit hm in
private theorem sep {x ℓ z t} (h : Separated L x ℓ z t) :
    Separated L (x+g.shift) ℓ (z+g.shift) t := by
  rintro y ⟨h₁,h₂⟩ j ⟨h₃,h₄⟩
  exact h (y-g.shift) ⟨by linarith, by linarith⟩ j ⟨by linarith, by linarith⟩

omit hm in
private theorem read_leg (x ℓ : ℝ) (i : F.G) (a) :
    g.read (leg x ℓ i a) = leg (x+g.shift) ℓ i (g.a*a) :=
  read_band ..

omit hm in
private theorem times {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g.a*x := mul_nonneg g.age_pos.le hx

theorem apex (h : PairApex r L c (Fits (g.a*w)) m) :
    PairApex (r*g.a) L c (Fits w) n where
  aligned x ℓ i k j a b h₁ h₂ h₃ ha hb := by
    apply g.bound hm
    rw [read_leg, read_leg, add_right_comm x (_*L)]
    convert h.aligned (x+g.shift) ℓ i k j _ _ h₁ h₂ h₃ (g.times ha) (g.times hb) using 1
    rw [← g.mul_exp_shift]
    simp only [Real.exp_add]
    ring
  separated x ℓ z t i k a b h₁ h₂ h₃ h₄ hs ha hb := by
    apply g.bound hm
    rw [read_leg, read_leg, mul_zero, mul_zero]
    exact h.separated _ ℓ _ t i k _ _ h₁ h₂ h₃ h₄ (g.sep hs) (g.times ha) (g.times hb)
  depth x ℓ i k j a b h₁ h₂ h₃ ha hab := by
    apply g.matching hm
    rw [read_leg, read_leg, add_right_comm x (_*L)]
    convert h.depth (x+g.shift) ℓ i k j _ _ h₁ h₂ h₃ (g.times ha)
      (mul_le_mul_of_nonneg_left hab g.age_pos.le) using 1
    rw [← g.mul_exp_shift, Real.exp_add]
    ring

theorem blocks (h : BlocksMatch r L c (Fits (g.a*w)) m) :
    BlocksMatch (r*g.a) L c (Fits w) n := by
  intro S x ℓ A B j a b k h₁ h₂ h₃ h₄ h₅ ha hb hab
  apply g.matching hm
  rw [read_band, read_band, add_right_comm x (_*L)]
  convert h S (x+g.shift) ℓ A B j _ _ k h₁ h₂ h₃ h₄ h₅ (g.times ha) (g.times hb)
    (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hab g.age_pos.le)
    using 1
  rw [← g.mul_exp_shift, Real.exp_add]
  ring

end
theorem active {R S : Arith} {A : Palette R F} {B : Palette S F}
    {X : R.Bundle} {Y : S.Bundle} {P} {Q}
    (h : IsActive A X r (g.a*w) P)
    (k : IsSlots Y (r*g.a) w Q)
    (hm : ∀ v H f k, crossLen A X P v (g.d*H) (g.read f) (g.read k) =
      g.d * crossLen B Y Q v H f k)
    (hd : ∀ f (c : ℝ),
      -X.d (P (g.read f)) ≤ ((g.d*c : ℝ) : EReal) → -Y.d (Q f) ≤ (c : EReal)) :
    IsActive B Y (r*g.a) w Q where
  toIsSlots := k
  apex v := g.apex (hm v) (h.apex v)
  blocks v := g.blocks (hm v) (h.blocks v)
  cheap := by
    intro ℓ h₁ h₂ x c i hc hw f
    apply hd
    have low : -X.d (P (g.read f)) ≤
        ((r * (g.read f).moment * (g.a*w + g.a*c*rate F ℓ) : ℝ) : EReal) := by
      dsimp only [f]
      rw [read_band]
      exact h.cheap ℓ h₁ h₂ (x+g.shift) (g.a*c) i (mul_pos g.age_pos hc)
        (by rw [mul_assoc]; exact (mul_lt_mul_of_pos_left hw g.age_pos))
    refine low.trans_eq (congrArg _ ?_)
    rw [moment_read]
    ring

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
