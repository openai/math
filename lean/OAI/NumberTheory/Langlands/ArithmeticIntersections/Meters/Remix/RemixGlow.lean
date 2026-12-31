module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TuneSoft

/-!
# Remixed readings glow
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

variable {K : Type} [Fintype K]
variable (l : Listener) (x : Cube) (b : Basis K ℤ (𝓞 x.F)) (c : Crest)

def gain (x : Cube) (k : ℕ) : Crest → ℝ
  | .sharp => x.width
  | .tent s => drift s x.a x.b k

omit [VerticalSystem] in
lemma gain_dil {E} (h : x.Valid E) {y : ℝ} (hy : 0 < y) (k) : gain (x.dil y) k c = gain x k c := by
  cases c with
  | sharp =>
    rw [gain,gain,Cube.width,Cube.dil]; simp only
    rw [mul_div_mul_left _ _ hy.ne']; rfl
  | tent σ => exact latchIntegral_dilate _ σ h.a_pos h.lt.le hy

variable [TestAPI] {E : Finset Nat.Primes} (h : x.Valid E) (hp : l.p ∈ E)

def beam : Beam l.p x.lab Unit where
  t := ⟨x.a,x.b,l.p,c,h.a_pos,h.lt,limit _ h l.p⟩
  read s := x.relay b ((l.e s).ang _)
  side _ := ()
  weight := x.q
  wt _ := rfl
  ok _ := x.relay_ok _ _
  valid _ := x.board_ok b _ h.a_pos (h.dvd _ hp)

variable [Pricing]
include h hp

lemma glow : l.r.Glow (fun _ => 1) (pick l x b c)
    (x.q * gain x 2 c) (x.q * gain x 1 c) (vol x.lab) := by
  cases c with
  | sharp => exact (beam l x b .sharp h hp).glow l.r
  | tent σ => exact (beam l x b (.tent σ) h hp).glow l.r

lemma drawn (J) : l.r.Drawn J x.lab (fun d m t => modulate l x b c m t d)
    (x.q * gain x 2 c) (x.q * gain x 1 c) where
  zero d m := by
    rw [modulate, show reds 0 d = 0 by simp [reds]]
    exact (beam l (x.dil d.width) b c (h.dil (positive d)) hp).zero ..
  glow d := by
    have g := glow l (x.dil d.width) b c (h.dil (positive d)) hp
    rw [gain_dil x c h (positive d), gain_dil x c h (positive d)] at g
    exact g.scaled (red_pos d).le

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
