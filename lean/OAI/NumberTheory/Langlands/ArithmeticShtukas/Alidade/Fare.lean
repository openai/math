module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Gaze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Fare between absolute poses
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Ramp g.clock I}
    {t t' : Ray g d} {c : Face} {i j : R.Pad U}


namespace Ray

lemma cost_pos (t : Ray g d) (a : Vista g K) : 0 < t.cost a :=
  g.clock.vol_pos _

variable (Q)

lemma pixel (t : Ray g d) (a : Vista g K) (n : Col) :
    (t.terrain Q).sched.pixel n * t.cost a = g.clock.fast a.r (t.X n) := by
  change g.clock.fast 0 (g.clock.fold d.p t.l (t.X n)) * g.clock.vol _ = _
  rw [← g.clock.fast_add, zero_add]
  exact g.clock.fast_fold ..

lemma pixel_div (a : Vista g K) (n : Col) (h : t.X n = t'.X n) :
    (t.terrain Q).sched.pixel n / (t'.terrain Q).sched.pixel n = t'.cost a / t.cost a :=
  (div_eq_div_iff
    (show (t'.terrain Q).sched.pixel n ≠ 0 from (g.clock.fast_pos _ _).ne')
    (t.cost_pos a).ne').mpr (by rw [mul_comm (t'.cost a),pixel,pixel,h])

end Ray

variable [Serre.Available.{0}] {r : Q.RHitch R} {q : Fuel} {m : Multiplier}

namespace Primed

theorem fitting (h : Primed r q) (v : t.Legal p c) (U : UFrame I) :
    Terrain.Fitting U c (fun _ => t.terrain Q) :=
  (v.arrives Q (.id U)).fitting h.standing.theta

theorem fare (h : Primed r q) (v : t.Legal p c) (v' : t'.Legal p' c)
    (same : ∀ z ∈ c, t.X z = t'.X z) (a : Vista g K) (U : UFrame I) :
    (Q.film.patch (fun _ => t.terrain Q)).Fare (Q.film.patch (fun _ => t'.terrain Q))
      U c (slotScale (t'.cost a / t.cost a) c) := by
  have f := h.standing.scale (h.fitting v U).season
  have g := h.standing.scale (h.fitting v' U).season
  refine Theme.Patch.fare (p := fun _ => _) f g
    ⟨fun _ _ => div_pos (t'.cost_pos _) (t.cost_pos _), ?_⟩
  intro z hz
  exact tendsto_const_nhds.congr fun _ => (Ray.pixel_div Q a z (same z hz)).symm

end Primed
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
