module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Restores

/-!
# Long visits at a common gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}


variable {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}
variable {Pr : Price g K} {p : Pass g K I} {s : Sign} {fc : Col → g.clock.Color}

variable (h : p.Hot Pr U c x s fc)
include h

theorem swing : p.v.Swing U x where
  nonempty := h.shot.eligible.nonempty
  all := h.shot.color h.range
  good := h.shot.good_prime
  nonneg := h.shot.hosts.nonneg h.shot.eligible.ok
  restores := h.shot.hosts.restores h.shot.eligible.ok

variable {y : Ramp g.clock I} {q : Pass g K I} {t : Sign} {gc : Col → g.clock.Color}
variable (k : q.Hot Pr U c y t gc)
include k

theorem lag :
    Tendsto (p.v.lag - q.v.lag) U.f (𝓝 (q.d - p.d)) := by
  have z : p.v.lag - q.v.lag = fun i => (c.r - q.v.lag) i - (c.r - p.v.lag) i := by
    ext; simp
  rw [z]
  exact k.shot.drift.sub h.shot.drift

theorem duet : p.v.Duet q.v U := by
  by_cases e : p.v.d.p = q.v.d.p
  · exact .inl (h.shot.hosts.eq_of_prime k.shot.hosts h.shot.eligible.ok e)
  · exact .inr ⟨e,_,h.lag k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot
