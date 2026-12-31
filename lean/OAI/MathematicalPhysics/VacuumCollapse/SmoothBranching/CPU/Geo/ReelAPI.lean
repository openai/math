module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Afterimage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP

/-!
# Long flight estimates in a reel

The local bridge interface in the detuned setting (Hb4), comprising:

* through-stay estimates at seams: duration, frequency and label matching;
* end-of-stay estimates, and partial passages with final data at a seam;
* the mixed endpoint full passage between two regular cuts.

Endpoint estimates like these will suffice; e.g., for strings following a
full crossing, one can first identify the passage and then extract sharp
momentum and phase estimates by its stability. For partial passages, one
may only know the coordinates at a seam, even as regards long stretches with
kicks. The more delicate case gives rise to a flare of estimates for partial
passages, for use in Cj3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Hb Set Pass
open scoped FastInstances FastInstances.Normed Matrix

local notation "ly" => Budget.level YY

def Reel.sample (r : Reel) (f : Track) (i : ℤ) : BP :=
  r.cell.coords (f.dir (r.seam i))

def Reel.fade (r : Reel) (i j : ℤ) : ℝ :=
  Real.exp (- r.rate * (r.seam j - r.seam i))

section

variable [Scale]

/-- Many successive periods in a small box. -/
structure Spell (r : Hy Reel) (ρ : Hy ℝ) (i j : Hy ℤ) (f : Hy Track) : Prop where
  travels : Travels r.clamp (r.seam i) (r.seam j) f
  long : Huge YY ((j : ℝ) - i)
  samples : Ev (∀ n ∈ Icc i j, ‖r.sample f n‖ ≤ ρ ∧
    r.cell.dir (r.sample f n) = f.dir (r.seam n))

/-- Estimates if the initial scalar is positive noninfinitesimal.

* Stable clock reading matches up to infinitesimals.
* Small scalar changes at the final seam are also small in that clock.
* Above a duration threshold, with kicks of specified accuracy,
  the stable transverse variable ends negligible. -/
structure Inbound (r : Hy Reel) (i j : Hy ℤ) (f : Hy Track) : Prop where
  tag : r.tag .stable j (r.sample f j).1.1 - r.tag .stable i (r.sample f i).1.1 ≺[ly] 1
  factor (a : Hy ℝ) : a - (r.sample f j).1.1 ≲[ly] r.fade i j ^ (0.001 : ℝ) →
    r.tag .stable j a - r.tag .stable j (r.sample f j).1.1 ≺[ly] 1
  faded {b : Hy ℝ} :
    Std YY b → Ev (0.09 ≤ b ∧ b ≤ 0.32) →
    FastBeat r.clamp b (r.seam i) (r.seam j) f → Ev (r.fade i j ≤ hh ^ (b - 0.01)) →
      ‖(r.sample f j).1.2‖ ≲[sub] hh ^ (b - 0.011)

structure SpellLaw (r : Hy Reel) (i j : Hy ℤ) (f : Hy Track) : Prop where
  frequency : f.freq (r.seam j) ≐[Budget.poly YY ((j : ℝ) - i)] f.freq (r.seam i)
  duration : max 0 (r.seam j - r.seam i - t * L) ≲[ly] 1
  inbound : Ev (0 < (r.sample f i).1.1) → (r.sample f i).1.1 ≐[ly] 1 →
    Inbound r i j f

def Sash.time (x : Sash) : ℝ := x.face.center 0

def Sash.window (x : Sash) (f : Track) : V 3 := x.face.uv (f.x x.time)

/-- Transverse slope (normalized longitudinal component = 1). -/
def Sash.angle (x : Sash) (f : Track) : V 2 :=
  let y := (f x.time).2 ᵥ* jacmat (x.face.pos 0) (x.window f)
  (y 0)⁻¹ • sp y

/-- Samples in the partial-passage setting:
entry with initial peeled scalar; terminal central in limit. -/
structure Snapshot (r : Hy Reel) (ρ b : Hy ℝ) (j : Hy ℤ)
    (x : Hy Sash) (a : Hy Address) (q₀ : Hy Side) (f : Hy Track) : Prop where
  spell : Spell r ρ a.i j f
  travels : Travels r.clamp x.time (r.seam j) f
  fast : FastBeat r.clamp b x.time (r.seam j) f
  entry : ‖r.sample f a.i - a.u .stable‖ ≺[ly] 1
  final : ‖r.sample f j - bp 0 0 q₀‖ ≺[ly] 1

/-- Recovery of cut slope and final scalar and stable transverse
coordinate from mixed data (cut spatial coordinates and final unstable
transverse coordinate), through kick accuracy. -/
def Focused (r : Hy Reel) (b : Hy ℝ) (j : Hy ℤ)
    (x : Hy Sash) (F : Hy Flare) (f : Hy Track) : Prop :=
  Develops b F (r.sample f j) (x.window f) ∧
    ‖x.angle f - F.d (x.window f, (r.sample f j).2)‖ ≲[sub] hh ^ b

structure BoxLaw (r : Hy Reel) (ρ : Hy ℝ) : Prop where
  basic {i j : Hy ℤ} {f : Hy Track} : Spell r ρ i j f → SpellLaw r i j f
  flare {b : Hy ℝ} {j : Hy ℤ} {x : Hy Sash} {a : Hy Address} {q₀ : Hy Side} {f : Hy Track} :
    Std YY b → Ev (0.09 ≤ b ∧ b ≤ 0.32) →
    Ev (hh ^ (b - 0.01) ≤ r.fade a.i j) →
    Peeler r .stable x a → Std YY q₀ → Ev (q₀ ≠ 0) →
    Snapshot r ρ b j x a q₀ f →
      ∃ F : Hy Flare, Fades (r.fade a.i j) q₀ F ∧
        ∀ g : Hy Track, Snapshot r ρ b j x a q₀ g → Focused r b j x F g

end

/-- Long flight laws. -/
class ReelAPI : Prop where
  box [Scale] {r : Hy Reel} :
    Raw r → ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧ BoxLaw r ρ
  flight [Scale] {r : Hy Reel} {x y : Hy Sash} :
    Raw r → Cross r x y →
      ∃ b : Hy Bow, Ev (b.src = x.face ∧ b.dst = y.face ∧ b.g = r.clamp) ∧
        LocalBVP b (x.delta y r) (hh ^ (t * r.rate)) ∧
        Bow.Inner b 0.1289

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
