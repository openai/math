module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassRequest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassBasic

/-!
# Contact test under a change of units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
open Arith

variable {p : ℕ} {F : GField} {r : Request F} {w : ℝ} (g : Glass)

theorem request_fit (h : r.Fits p w) : (g.request r).Fits p (g.a * w) where
  step := g.read_step h.step
  slope := mul_pos g.age_pos h.slope
  taper := mul_le_mul_of_nonneg_left h.taper g.age_pos.le
  len := h.len
  short := h.short
  slack := by
    change (g.read _).mass + (_ * _) * r.area < _
    rw [g.mass_read, mul_assoc, ← mul_add]
    exact mul_lt_mul_of_pos_left h.slack g.age_pos

theorem request_rate (r : Request F) (p : ℕ) : (g.request r).rate p = g.d * r.rate p := by
  unfold Request.rate
  change _ * Real.exp (r.x + g.shift) * _ = _
  change (g.a * r.b) * _ * _ = _
  rw [Real.exp_add, ← g.mul_exp_shift]
  ring

theorem request_mean (r : Request F) : (g.request r).mean = g.a * r.mean := by
  unfold Request.mean
  change (g.read _).mass + (g.a * r.a - g.a * r.b / 2) * r.area = _
  rw [g.mass_read]; ring

theorem request_level (r : Request F) (p : ℕ) k h s :
    (g.request r).level p k h s = g.read (r.level p k h s) := by
  unfold Request.level Request.leg
  rw [g.read_add, g.read_band, mul_sub, ← mul_assoc g.a]
  rw [add_right_comm r.x]
  rfl

def deep (D : ℝ) (hD : 0 < D) (a : Scope) : Scope :=
  {a with H := D * a.H, high := mul_pos hD a.high}

theorem deep_one (a : Scope) : deep 1 one_pos a = a := by simp [deep]

theorem deep_mem {a : Scope} {D t : ℝ} (hD : 0 < D) (ht : t ∈ a.J) :
    D * t ∈ (deep D hD a).J :=
  ⟨mul_nonneg hD.le ht.1, mul_le_mul_of_nonneg_left ht.2 hD.le⟩

variable [Fact p.Prime] {ι : F →+* Cp p} {a : Scope} {ε ε' : ℝ}
  {X Y : Type} [Lattice X] [Ranked X] [Lattice Y] [Ranked Y]
  {c : Schedule F X} {c' : Schedule F Y}
  {L : AinfC p → ℝ → X} {L' : AinfC p → ℝ → Y}

/-- Regrade a contact law, changing depth and the rank normalization. -/
theorem regrade {r' : Request F} {D Q : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q)
    (hc : Contact r ι (deep D hD a) ε c L)
    (hrate : r.rate p = D * r'.rate p)
    (hclose : r.Close ι = r'.Close ι) (hhits : r.Hits ι = r'.Hits ι)
    (he : ε' = Q * D * ε) (hm : c'.mass = Q * D * c.mass)
    (f : X → Y)
    (rkf : ∀ x, rk (f x) = Q * rk x)
    (gapf : ∀ x y, gap (f x) (f y) = Q * gap x y)
    (pipe : ∀ y t, f (L y (D * t)) = L' y t)
    (strip : ∀ k h s t, f (c.strip k h s (D * t)) = c'.strip k h s t) :
    Contact r' ι a ε' c' L' := by
  have rate {t v : ℝ} (h : t ≤ r'.rate p * v) : D * t ≤ r.rate p * v := by
    rw [hrate, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hD.le
  have last (t) : Q * (D * t * ε) = t * ε' := by rw [he]; ring
  constructor
  · intro y y' v t hy hy' cl ht hv
    rw [← hclose] at cl
    rw [← pipe, ← pipe, hc.close hy hy' cl (deep_mem hD ht) (rate hv)]
  · intro y t hy ht
    rw [hm, ← pipe, rkf, show t * (Q * D * c.mass) = Q * (D * t * c.mass) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg hQ, ← last]
    exact mul_le_mul_of_nonneg_left (hc.rank_err hy (deep_mem hD ht)) hQ
  · intro y k h v t hy hk hit ht hv s hs
    rw [← hhits] at hit
    rw [← pipe, ← strip, gapf, mul_left_comm D s, ← last]
    exact mul_le_mul_of_nonneg_left (hc.gap_le hy hk hit (deep_mem hD ht) (rate hv) _ hs) hQ

variable {Z : Type} [Lattice Z] [Ranked Z] {b : Schedule F Z} {M : AinfC p → ℝ → Z}

/-- Add two contact laws through a biproduct. -/
theorem plus (hx : Contact r ι a ε c L) (hy : Contact r ι a ε' c' L')
    (hm : b.mass = c.mass + c'.mass)
    (f : X → Y → Z)
    (rkf : ∀ x y, rk (f x y) = rk x + rk y)
    (gapf : ∀ x y u v, gap (f x y) (f u v) = gap x u + gap y v)
    (pipe : ∀ y t, f (L y t) (L' y t) = M y t)
    (strip : ∀ k h s t, f (c.strip k h s t) (c'.strip k h s t) = b.strip k h s t) :
    Contact r ι a (ε + ε') b M where
  close h j cl ht hv := by
    rw [← pipe, ← pipe, hx.close h j cl ht hv, hy.close h j cl ht hv]
  rank_err h ht := by
    rw [hm, ← pipe, rkf, mul_add, mul_add, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hx.rank_err h ht) (hy.rank_err h ht))
  gap_le h hk hit ht hv s hs := by
    rw [← pipe, ← strip, gapf, mul_add]
    exact add_le_add (hx.gap_le h hk hit ht hv _ hs) (hy.gap_le h hk hit ht hv _ hs)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
