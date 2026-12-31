module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency

/-!
# Credentials for the transition packet

Sufficient information about its inputs (for making the same packet
when it is required again during the annular work).
Includes information on a frequency lattice; we use frequency
one in Cartesian time, while for the axial lattice we need the
`mz` input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

/-- Bill for naked annular geometry and for axial frequency. -/
abbrev cost (i : Issue) := i.y.x / (i.menu.v 245 : ℝ)^90

structure Credible (i : Issue) : Prop where
  page : Ev (i.y₀.page = i.menu)
  x : Ev (i.y₀.X = stepR (-i.y.x))
  link : i.ann.Link i.h₀.ann
  regular : i.ann.Regular i.cost
  mz : Reads i.h.mz i.h₀.mz
  mz_int : IntK i.h.mz
  mz_one : 1 ≤ i.h.mz
  mz_price : Price (-i.cost) i.h.mz

/-- Standardize irrelevant fields of an issue. -/
def canon (i : Issue) : Issue :=
  { i with y := { i.y with old := 0, fee := ⟨0, 0, 0, 0, 0, 0, 0⟩ } }

theorem Credible.canon {i : Issue} (h : i.Credible) : i.canon.Credible :=
  ⟨h.page, h.x, h.link, h.regular, h.mz, h.mz_int, h.mz_one, h.mz_price⟩

def exponent (y₀ : Hy (Almanac ℝ)) : {x : ℝ // 0 < x} :=
  letI : Nonempty {x : ℝ // 0 < x} := ⟨⟨1, one_pos⟩⟩
  Classical.epsilon fun x => Ev (y₀.X = stepR (-x.1))

/-- Extract an issue from inputs for `Maker`. -/
def recover (m : Menu) (h₀ : Hy (Hall ℝ)) (y₀ : Hy (Almanac ℝ))
    (h : Hall K) (y : Almanac K) : Issue :=
  ⟨⟨{y with page := m}, (exponent y₀).1, 0, (exponent y₀).2,
    ⟨0, 0, 0, 0, 0, 0, 0⟩⟩, h, h₀, y₀⟩

theorem Credible.recover {i : Issue} (h : i.Credible) :
    Issue.recover i.menu i.h₀ i.y₀ i.h i.y.toAlmanac = i.canon := by
  have e : exponent i.y₀ = ⟨i.y.x, i.y.pos⟩ := by
    have hy : Ev (i.y₀.X = stepR (-(exponent i.y₀).1)) :=
      Classical.epsilon_spec (p := fun x : {x : ℝ // 0 < x} => Ev (i.y₀.X = stepR (-x.1)))
        ⟨⟨i.y.x, i.y.pos⟩, h.x⟩
    have hm : mon (-(exponent i.y₀).1) = mon (-i.y.x) := by
      exact (Reads.mon _).uniq ((Reads.mon _).congr (by
        filter_upwards [h.x, hy] with j f g using f.symm.trans g))
    apply Subtype.ext
    exact neg_injective (mon_strictAnti.injective hm)
  exact congrArg (fun w => {i with y :=
      ⟨i.y.toAlmanac, w.1, 0, w.2, ⟨0, 0, 0, 0, 0, 0, 0⟩⟩}) e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
