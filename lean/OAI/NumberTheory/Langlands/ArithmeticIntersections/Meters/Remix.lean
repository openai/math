module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story.Cube.Recode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlow

/-!
# Remixed box readings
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

def pick (m t : ℝ) : l.r.Clip (fun _ => x.lab) :=
  fun s => putRead (l.r.c s) l.r.ap (x.relay b ((l.e s).ang _)) (c.σ s) x.a x.b 0 m t

def old (m t : ℝ) : l.r.Clip (fun _ => x.lab) :=
  fun s => putRead (l.r.c s) l.r.ap (x.radio ((l.e s).ang _)) (c.σ s) x.a x.b 0 m t

variable {J : ℕ}

def modulate (m t : ℝ) (d : Drawer J) : l.r.Clip (fun _ => x.lab) :=
  pick l (x.dil (width d)) b c (reds m d) (reds t d)

def classic (m t : ℝ) (d : Drawer J) : l.r.Clip (fun _ => x.lab) :=
  old l (x.dil (width d)) c (reds m d) (reds t d)

omit [VerticalSystem] in
lemma limit {E} (h : x.Valid E) (p : Nat.Primes) : x.b ≤ p*x.a :=
  h.b_small.le.trans <| mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) h.a_pos.le

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
