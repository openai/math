module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Prices

/-!
# Scaling rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

namespace Rate

theorem scale_one (ρ : Rate) : ρ.scale 1 = ρ := by simp [scale]

theorem scale_mul (ρ : Rate) (a b : ℝ) : ρ.scale (a*b) = (ρ.scale b).scale a := by
  simp [scale,mul_pow,mul_assoc]

theorem area_scale (ρ : Rate) (a x y : ℝ) :
    (ρ.scale a).area (a*x) (a*y) = a^2 * ρ.area x y := by
  simp only [area,scale]
  ring

end Rate

namespace Rim

/-- Active widths rescaled by `a`, volume rescaled by `b`. -/
structure Zoom (r r' : Rim) (a b : ℝ) : Prop where
  pos : 0 < a
  x : r'.x = a * r.x
  y : r'.y = a * r.y
  z : r'.z = a * r.z
  hx : r'.hx = r.hx
  hy : r'.hy = r.hy
  hz : r'.hz = r.hz
  f : r'.f * a^3 = r.f * b

namespace Zoom

variable {r r' : Rim} {a b : ℝ} (h : r.Zoom r' a b)
include h

theorem vol : r'.vol = r.vol * b := by
  have hm (x : ℝ) : max (a*x) 0 = a * max x 0 := by rw [mul_max_of_nonneg _ _ h.pos.le,mul_zero]
  rw [Rim.vol,Rim.vol,h.x,h.y,h.z,hm,hm,hm]
  linear_combination max r.x 0 * max r.y 0 * max r.z 0 * h.f

omit h in
private theorem dilation (ha : a ≠ 0) (t h₁ h₂ h₃ x y z : ℝ) :
    a*t*(h₁/(a*x) + h₂/(a*y) + h₃/(a*z)) = t*(h₁/x+h₂/y+h₃/z) := by
  rw [mul_comm a, mul_assoc, mul_add, mul_add a]
  have e (v w : ℝ) : a*(v/(a*w)) = v/w := by
    rw [mul_comm a w, ← div_div, mul_div_cancel₀ _ ha]
  rw [e,e,e]

theorem retained (t : ℝ) : r'.retained (a*t) = r.retained t * b := by
  unfold Rim.retained
  rw [h.hx,h.hy,h.hz,h.x,h.y,h.z,dilation h.pos.ne', h.vol,mul_right_comm]

theorem wide (τ : ℝ) : r'.Wide (a * τ) ↔ r.Wide τ := by
  rw [Wide,Wide,h.x,h.y,h.z,mul_lt_mul_iff_right₀ h.pos,mul_lt_mul_iff_right₀ h.pos,
      mul_pos_iff_of_pos_left h.pos]

theorem admits (τ t : ℝ) : r'.Admits (a * τ) (a*t) ↔ r.Admits τ t := by
  rw [Admits,Admits,h.wide,h.hx,h.hy,h.hz,h.x,h.y,h.z,
      ← mul_sub,← mul_sub,dilation h.pos.ne']

theorem full (ρ : Rate) : (ρ.scale a).full r' = ρ.full r * b := by
  rw [Rate.full,Rate.full,Rim.full,Rim.full,h.x,h.y,h.z,Rate.area_scale]
  linear_combination (ρ.area r.x r.y * r.z) * h.f

theorem loss (ρ : Rate) (t : ℝ) : (ρ.scale a).loss r' (a*t) = ρ.loss r t * b := by
  rw [Rate.loss,Rate.loss,Rim.loss,Rim.loss,h.x,h.y,h.z,h.hz,Rate.area_scale]
  simp only [Rate.scale]
  linear_combination (t * (ρ.area r.x r.y * r.hz + ρ.q false * r.z)) * h.f

theorem joint (ρ : Rate) (t : ℝ) : (ρ.scale a).joint r' (a*t) = ρ.joint r t * b := by
  rw [Rate.joint, Rate.joint,h.retained,h.loss,h.full, ← sub_mul, ← sub_mul]

end Zoom
end Rim

open scoped NNReal

variable {D P V : Type} {c : Catalog D P} {m : Mix D V} {h : V → ℝ}
variable {d : D} {u v : V} {ρ : Rate}

theorem Ready.reach [MulAction ℝ≥0 D] (r : Ready c m h d u v ρ) :
    Reachable m h d u v ρ := by simpa [Rate.scale_one] using r.scaled 1 one_pos

theorem Ready.scale [AddCommMonoid D] [MulAction ℝ≥0 D]
    [AddCommGroup P] [Lattice P] [SMul ℝ≥0 P]
    (r : Ready c m h d u v ρ) (t : c.Triangular) (s : ℝ≥0) (hs : 0 < s) :
    Ready c m h (s • d) u v (ρ.scale s) where
  good := t.scale r.good _
  rate := t.rate s hs r.good r.rate
  threshold := mul_nonneg s.coe_nonneg r.threshold
  both := by
    simp only [Rate.scale]
    linear_combination (s:ℝ) * r.both
  scaled a ha := by
    simpa only [mul_smul,NNReal.coe_mul,Rate.scale_mul] using r.scaled (a*s) (mul_pos ha hs)

open Pad
open Aspect

variable [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (g : Turn V) (A : Chart P) (w : Widths) (h : V → ℝ)

theorem Turn.zoom_standard (p : Cost P) {f f' b : ℝ} (hf : f'=f*b) :
    (g.rim A w h f p).Zoom (g.rim A w h f' p) 1 b where
  pos := one_pos
  x := (one_mul _).symm
  y := (one_mul _).symm
  z := (one_mul _).symm
  hx := rfl
  hy := rfl
  hz := rfl
  f := by simp [rim,hf,mul_assoc]

theorem Turn.zoom_scale (I : Band) (s p : Cost P) (a : ℝ) (ha : 0 < a) :
    ((ribbon A w I s).rim g h p).Zoom
      ((ribbon A w (I.scale a ha) s).rim g h (a • p)) a 1 where
  pos := ha
  x := map_smul (A.gw _) a p
  y := map_smul (A.gw _) a p
  z := map_smul (A.gw _) a p
  hx := rfl
  hy := rfl
  hz := rfl
  f := by
    simp only [Aspect.rim,ribbon]
    rw [A.rate_scale,g.card_placed,mul_one,mul_comm _ (a^3),
        mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

theorem Turn.zoom_stretch (I : Band) (s p : Cost P) (n : ℕ) (hn : 0 < n) :
    ((ribbon A w I s).rim g h p).Zoom
      ((ribbon A w (I.stretch n hn) s).rim g h (n • p)) n 1 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n p]
  exact g.zoom_scale A w h I s p n (Nat.cast_pos.mpr hn)

variable {A w}
theorem Turn.zoom_flat (I : Band) {s p : Cost P}
    (flat : A.Flat w g.axes s) (hp : On g.axes p)
    (a : ℝ) (ha : 0 < a) :
    (g.rim A w h 1 (s+p)).Zoom
      ((ribbon A w I s).rim g h (a • p)) a (a^3 * I.mass 3) := by
  have e (i : Axis) (hi : i ∈ g.axes) :
      A.gw i (a • p) = a * A.wide w i (s+p) := by
    rw [A.wide_add,flat _ hi,zero_add,map_smul,smul_eq_mul]
  refine ⟨ha,e _ ?_,e _ ?_,e _ ?_,rfl,rfl,rfl,?_⟩
  · simp [axes]
  · simp [axes]
  · simp [axes]
  simp only [Aspect.rim,rim,ribbon]
  rw [A.rate_of_on w (hp.smul _),A.rest_add w hp,g.card_placed]
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
