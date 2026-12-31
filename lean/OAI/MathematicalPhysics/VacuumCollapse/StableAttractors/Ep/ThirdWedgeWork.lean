module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochBasic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemoteDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafety

-- internal

/-!
# Working cylinders (Eulerian)

Definitions below pertain to the **inner** chart, including its annulus
of continuation. Levels typically in [.1,100]. In good epochs in the
power limit, `radial` ≤ 0 approximates the inside of the stationary horizon
and `rimDelta` is positive with subpower inverse.

See `Rims` for specs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

noncomputable section

-- begin internal

/-- Subpower scale in which each previous subpower request is still subpower. -/
private def beyond (f : ℕ → ℋ ℝ) : Scale := (K.exists_slower f).choose

private def widthRequest [Epoch] : ℕ → ℋ ℝ
  | 0 => safety
  | n+1 => (slow n : ℝ)

private def smaller (q : ℋ ℝ) : ℋ ℝ :=
  (beyond (fun _ => q⁻¹)).val⁻¹

-- end internal

/-- Master width, both positive and negative directions. -/
def rimWidth [Epoch] [Cur] : ℝ := /-impl-/
  (beyond widthRequest).val

/-- Patch radius. -/
def rimPatch [Epoch] [Cur] : ℝ := /-impl-/
  smaller (rimWidth⁻¹)

/-- Separation of rim levels. -/
def rimDelta [Epoch] [Cur] : ℝ := /-impl-/
  smaller rimPatch

/-- Tail threshold. -/
def rimTail [Epoch] [Cur] : ℝ := /-impl-/
  smaller rimDelta

-- begin internal

open Cyl Gauge in
/-- Specification of smoothed certificate minus 0.25; the reference `g`
is the original certificate. -/
private structure Approx [Epoch] (g f : ℋ (X 4 → ℝ)) : Prop where
  regular : Ev (COn ⊤ f Set.univ)
  time : Ev (Periodic f Δ)
  space : Ev (∀ x : X 4, ∀ k : Torus.Z 3, f (x + X.cons 0 (Torus.step k)) = f x)
  overlap : Ev (∀ x, rad x ∈ Set.Icc 0.499 1.01 → f x = rad x - 0.25)
  outer : Ev (∀ x, ‖X.tail x‖ ≤ Real.pi → 1 ≤ rad x → 0.74 ≤ f x)
  low (x : ℋ (X 4)) : ordinary.Sym 1 f x 1 1
  high (x : ℋ (X 4)) : K.g.Sym ⊤ f x 1 1
  close {x : ℋ (X 4)} : Ev (x ∈ tube 1) →
    ordinary.Sym 1 (fun y => f y - (g y - 0.25)) x 1 (rimDelta^2)

-- end internal

/-- Smooth approximate radial certificate, Eulerian. -/
def radial [Epoch] [Cur] : X 4 → ℝ := /-impl-/
  Classical.epsilon (α := ℋ (X 4 → ℝ)) (Approx (cert .inner))

/-- Inner working cylinder up to level `a`. -/
@[expose] def work [Epoch] [Cur] (a : ℝ) : Set (X 4) :=
  {x | x ∈ Cyl.tube 1 ∧ radial x ≤ a * rimDelta}

/-! ## Unconditional positivity and monotonicity

(All epochs and cursors, not just eventually.) -/

variable [Epoch]

section
variable [Cur]

theorem rimWidth_one_lt : 1 < rimWidth := /-impl-/
  (beyond widthRequest).one_lt

theorem rimWidth_pos : 0 < rimWidth := /-impl-/
  zero_lt_one.trans rimWidth_one_lt

-- begin internal

omit [Epoch] in
private theorem extents (q : ℋ ℝ) : 0 < smaller q ∧ smaller q < 1 :=
  let L := beyond fun _ => q⁻¹
  ⟨inv_pos.mpr L.pos, inv_lt_one_of_one_lt₀ L.one_lt⟩

-- end internal

theorem rimPatch_pos : 0 < rimPatch := /-impl-/ (extents _).1

theorem rimPatch_lt_one : rimPatch < 1 := /-impl-/ (extents _).2

theorem rimDelta_pos : 0 < rimDelta := /-impl-/ (extents _).1

theorem rimDelta_lt_one : rimDelta < 1 := /-impl-/ (extents _).2

theorem rimTail_pos : 0 < rimTail := /-impl-/ (extents _).1

theorem rimTail_lt_one : rimTail < 1 := /-impl-/ (extents _).2

theorem mono_work : Monotone work := /-impl-/
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right h rimDelta_pos.le)⟩

end

theorem ev_mono_work {a b : ℋ ℝ} (h : Ev (a ≤ b)) : Ev (work a ⊆ work b) := /-impl-/
  h.mono fun h => mono_work h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
