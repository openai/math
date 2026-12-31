module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Linked
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.VaultSound

/-!
# Executing tests
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


variable {g} {I J : Gap p} {i : ℤ} {b : ℝ}
variable (hl : g.Linked b) (hw : W.Flat p) (sh : g.Shuttle I J i (b/I.slow))

private abbrev trial : Trial p (b/I.slow) where
  A := g.vault I J
  T := hl.test I J i
  sound := hl.sound hw sh
  clean := hl.clean hw sh
  ratio := hl.ratio sh
  mask := hl.mask

private lemma pass (j : V.Box) :
    (trial hl hw sh).Pass I J i j.l j.r (g.pay I J j) where
  uv a b := by
    rw [← g.run_L,← g.run_R]
    exact (Commute.all ..).map _
  left a b := by
    rw [← g.run_L]
    exact g.pay_comm ..
  right a b := by
    rw [← g.run_R]
    exact g.pay_comm ..
  one := by rw [pay_one,run_gap]
  x a := by
    rw [← g.run_L,← pay_dep_mul,mul_one]; rfl
  y a := by
    rw [← g.run_R,← pay_dep_mul,mul_one]; rfl

include hl hw sh

public theorem tested : Nonempty (TestAct V b I J i) :=
  ⟨{ trial hl hw sh with
    act := fun u => g.pay I J u.box
    pass := fun u => pass hl hw sh u.box
    reads := fun {_ _ _} u {F σ} tag r s U hU a ha =>
      hl.badge_mask i hw u.box F σ tag r s U hU a ha
    natural := fun u v le k a z => g.pay_move u v le k a z
    down := fun u v le a z => g.pay_natural (Straight.down u v le) a z
  }⟩

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
