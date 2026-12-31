module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Probe

/-!
# Access to calibration on a chronicle

Local facts at every recorded knot. See `Phys.Probe` for calibration:
in particular this gives exact readout at marker ports.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes
open StableCascade
open PhysicalCascade
open Prober
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar Locking
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i a j : ℕ} {g : GeoBudget}

namespace Book

variable {c : Chronicle} (h : c.Book i g)
variable (ha : a ≤ maxAge) (hj : j ≤ K i)
include h ha hj

lemma reading : Reading i g a j c.film (c.u a j) :=
  ⟨h.cost, h.roll ha, hj, h.obs ha hj⟩

lemma aims (x) : aim i a j x (c.y a j x) := (h.obs ha hj).aims x

lemma u_safe : Safe (c.u a j) := (h.reading ha hj).u_safe

lemma y_safe [Snapshots i] : Safe (c.y a j) := (h.reading ha hj).safe

end Book

namespace Duet.Pair

variable {d : Duet} (p : d.Pair i g)
variable (ha : a ≤ maxAge) (hj : j ≤ K i)
include p ha hj

lemma dy_eq : d.dy a j =
    curl (d.du a j) - rise d.σ (d.c₀.film a j).q (d.c₁.film a j).q := by
  rw [du, ← rise_curl (p.fst.u_safe ha hj) (p.snd.u_safe ha hj), ← rise_sub]
  rfl

lemma du_safe : Safe (d.du a j) :=
  safe_rise (p.fst.u_safe ha hj) (p.snd.u_safe ha hj) d.σ

lemma dy_safe [Snapshots i] : Safe (d.dy a j) :=
  safe_rise (p.fst.y_safe ha hj) (p.snd.y_safe ha hj) d.σ

end Duet.Pair
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle

/-!
# Readings needed for control tests

Both in high regularity bootstrapping and in secant comparisons,
we test edits at live markers only. At such a marker we have both
the basic assay port and (via the movie) higher regularity on that
aperture.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar Locking

variable [Scale] [w : Params] [Calendar]
variable {i a j : ℕ}

lemma inactive [Almanac] (ha : ¬ a ≤ active) (c) : vent i a j c = 0 := by
  rw [vent, ite_eq_right (fun h => ha h.1)]

variable [Markers] {b : Mark}

lemma Live.lt (hb : Live i a j b) : j < K i := by
  have := marker_order i
  rcases hb with ⟨_, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩ <;> omega

lemma Sec.Movie.live {P : Sec} {f}
    (movi : P.Movie i 0 f) (hb : Live i 0 j b) :
    P.Holders (m + 2) (m + 1) (high 949 i) (high 949 i)
      (fun k => (f k 0 j).q) b.band := by
  rcases hb with ⟨_, (⟨rfl, hb⟩ | ⟨rfl, rfl⟩)⟩
  · exact movi.minus rfl b hb
  · exact movi.main rfl

variable [Almanac] [Cinema] [Separated w] [Stamped i] [Laid i] [Reserves i] [Snapshots i]

lemma Live.port {p f u} (hb : Live i 0 j b)
    (h : Reading i p 0 j f u) : Port i j f b := by
  rcases hb with ⟨_, (⟨rfl, hb⟩ | ⟨rfl, rfl⟩)⟩
  · exact h.donor hb
  · exact h.main

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
