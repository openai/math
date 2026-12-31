module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Riff
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.ActiveHeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Emits
import OAI.NumberTheory.Langlands.EN.EntropyHeat

/-! Echo comparison for any two captured digits on one pickup alphabet. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}

variable {w t : ℝ} {M : PhysicalModel p G}
variable {D : ALab finiteKit}

lemma read_congr [Digit.API] [PPower p D] (k : M.Valid w) {x y : DShell p D}
    (hx : IsShell x) (e : Set.EqOn x y (slit p)) :
    M.read D x = M.read D y := by
  have hy := hx.congr e
  apply ((k.laws D).eq_iff k.pos hx hy).mpr
  exact (congrArg₂ (· + ·) (gapOn_of_le hx hy (fun _ h => (e h).le))
    (gapOn_of_le hy hx (fun _ h => (e h).ge))).trans (add_zero _)

def Echo (M : PhysicalModel p G) {A : Lab finiteKit}
    (t : ℝ) (z : A → D) (X : State G A) (x : DShell p D) : Prop :=
  Pulse.Heard D z t (M.read D x) X

lemma reading_echo [PPower p D] (r : Reading) {ι : r.F →+* Cp p} {X : State G r.lab}
    (hx : M.IsReading r ι t X) (ht : 0 ≤ t) {d : D →+ DepthRing p (r.b*t)}
    {z : r.lab → D} (h : r.Match ι t d z) :
    Echo M t z X (catalyst r.a r.b t d) :=
  hx.heat_snd D d z h ht le_rfl

variable {A : Lab finiteKit} {z : A → D} {X Y : State G A} {x y : DShell p D}

lemma Echo.dist_le (hx : Echo M t z X x) (hy : Echo M t z Y y) :
    dist X Y ≤ dist (M.read D x) (M.read D y) := by
  unfold Echo Pulse.Heard at hx hy
  rw [← dist_tens_tens_right X Y (anchor G D.lab t), ← hx, ← hy]
  apply (dist_heat_le ..).trans
  simp [Pulse.listen, dist_push, dist_tens_tens_left]

lemma Echo.eq [Digit.API] [PPower p D] (k : M.Valid w)
    (hx : Echo M t z X x) (hy : Echo M t z Y y) (hv : IsShell x)
    (e : Set.EqOn x y (slit p)) : X = Y :=
  dist_le_zero.mp ((hx.dist_le hy).trans (by rw [read_congr k hv e, dist_self]))

lemma Echo.dist_sq [PPower p D] (k : M.Valid w)
    (hx : Echo M t z X x) (hy : Echo M t z Y y) (hv : IsShell x) (hv' : IsShell y) :
    dist X Y ^ 2 ≤ w * (physical p D).dSq x y := by
  rw [← (k.laws D).dSq hv hv']
  exact pow_le_pow_left₀ dist_nonneg (hx.dist_le hy) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
