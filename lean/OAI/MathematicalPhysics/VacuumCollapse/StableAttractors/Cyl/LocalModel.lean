module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREchoes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Interval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip.Echo

-- internal

/-!
# From local collapse to singular emitters and tip geometry
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.LocalModel

set_option autoImplicit false

open Set

variable {m : Model} {p : Orbit} {M J : ℕ} {κ δ : ℝ}

/-- A local basin has a profile. Every launch tracking it in a rooted
patch gives singular emitters exhibiting that profile, as well as
curvature, clock and signal conclusions for this patch (`Echoes`). -/
theorem generation (h : LocalModel m p M J κ δ)
    (hJ : 100 ≤ J) (hκ : κ ∈ Ioo 0 0.001) (hδ : δ ∈ Ioo 0 κ) :
    ∃ R : Record, R.Good ∧ R.ν = Global.exponent (p.κ / m.c) ∧
      ∀ {Λ ε : ℝ} {l : Launch}, Tracks m l M J Λ ε →
      ∀ {s : ℝ}, 0 < s →
      ∀ {S : ST} {P : CollapsePatch S} {base : Set S},
      S.Regular 40 → P.early = EarlySlab.ofLaunch l s → P.early.Regular →
      P.Embedded base → P.Rooted base →
      ∃ es, P.Echoes base es m.c (κ - δ) (p.κ / m.c) ∧ R.Fits es := /-impl-/ by
  let B : Tip.Basin := ⟨m, p, M, J, κ, δ, h, hJ, hκ, hδ⟩
  refine ⟨_, B.ok.pattern_good.recordGood, B.exponent, ?_⟩
  intro Λ ε l hl s hs S P base hreg hpatch he hemb hr
  let r : Tip.Run B S := ⟨l, Λ, ε, hl, s, hs, hreg, P, base, hpatch, he, hemb, hr⟩
  obtain ⟨f, hf⟩ := r.anchor.ray
  obtain ⟨es, -, h⟩ := r.generation hf
  exact ⟨es, h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.LocalModel
