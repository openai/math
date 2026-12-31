module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueOutline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI

/-!
# Painting the outgoing strip

Around the separating surface in an exterior assembly we are given a
continued *optical function*, regular through both ends (even when the
metric isn't regular to the same order). We need an entire *strip*
including coordinates, launch and terminal conditions. Here are the
shared requirements and interface. E.g., after constructing the
actual outgoing separator through the middle and outer regions as in
Iq2, we can use this for the closed case of Am1. But we can also employ
it with a reflecting wall instead of Scri.

See `World.Strip` and `World.CylinderAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix

namespace Lor

/-- The optical direction has a regular representative,
possibly after positive scaling. -/
def DirAt {M : Mfd 4} (g : Lor M) (U : M → ℝ) (x : M) : Prop :=
  ∃ V : M → V 4, (∃ h, CdAt M (M.TM h) 1 (fun y => ⟨y, V y⟩) x) ∧
    ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧ g.optRay U y = c • V y

theorem Regular.dirAt {M : Mfd 4} {g : Lor M} {S : Set M}
    (hg : g.Regular 1 S) {x : M} (hx : x ∈ S)
    {U : M → ℝ} (hu : CdAt M line 2 U x) :
    g.DirAt U x :=
  ⟨_, ⟨_, hg.optRay_cd hx hu⟩, .of_forall fun _ => ⟨1, one_pos, (one_smul ..).symm⟩⟩

end Lor

namespace Glue

open World World.Panel

/-- Labels may be saturated outside a smaller aperture. -/
def cap (ε x : ℝ) := max (-ε) (min ε x)

namespace Outline

variable {u : Under} {Y : Tab} (o : Outline u Y)

def foliage : Set Y.N := o.inner.W ∪ o.outer.W

def paint (U : Y.N → ℝ) (a : ℝ) : Set Y.N :=
  {x ∈ o.foliage | |U x| ≤ a}

/-- Hypotheses on the continuation past the panel.

* Everywhere in the final two tiles: a continuous label `U`, matching
  the launch label up to saturation. Only in the active range (near zero)
  do we require ambient regularity and the eikonal equation.
* A clock increasing along these optical directions and zero on the
  entry into these tiles. It doesn't need to have the final normalization
  (or smoothness) of the strip clock.
* Transversality to and some regularity through the terminal surface Ω = 0
  in the active range.
-/
structure Brush (r : ℕ) (t : Trim) (G : RadGraph)
    (U τ : Y.N → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  covers : t.Covers G
  cont : ContinuousOn U o.foliage
  entry : ∃ A hi, FrontLabel G A hi ∧
    ∀ z ∈ topics u t.ann, cap δ (U (o.mark z)) = cap δ (A z)
  mem_D : ∀ x ∈ o.foliage, U x < δ → x ∈ (o.world t).D
  compact : IsCompact (o.paint U (δ / 2))

  optical : ∀ x ∈ o.paint U (δ / 2), ∀ᶠ y in 𝓝 x, Y.h.OpticAt U y

  cd : ∀ x ∈ o.paint U (δ / 2), CdAt Y.N line r τ x
  start : ∀ x ∈ o.paint U (δ / 2), 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ o.inner.entry)
  advance : ∀ x ∈ o.paint U (δ / 2), 0 < (jac Y.N line τ x *ᵥ Y.h.optRay U x) 0

  local_mem : ∀ x ∈ o.paint U (δ / 2), ∀ᶠ y in 𝓝 x, y ∈ (o.world t).D ↔ 0 ≤ Y.Ω y
  terminal : ∀ x ∈ o.paint U (δ / 2), Y.Ω x = 0 →
    CdAt Y.N line r Y.Ω x ∧ (jac Y.N line Y.Ω x *ᵥ Y.h.optRay U x) 0 < 0 ∧
    Y.h.DirAt U x

end Outline

class BrushAPI : Prop where
  /-- There is a strip continuing these levels from their launch
  to Ω = 0, through the given workspace. Here `F` is just a dummy
  sky; when actual completion data is given as well (respecting
  these labels) we can replace it in `IsStrip`. -/
  launch {u : Under} {Y : Tab} {o : Outline u Y}
      {r : ℕ} {t : Trim} {G : RadGraph} {U τ : Y.N → ℝ} {δ : ℝ}
      (h : o.Brush r t G U τ δ)
      (hr : 2 ≤ r)
      {Λ : ℝ} {k : ℕ∞ω} {gi ge : Metric}
      (hok : o.Ok Λ k gi ge t)
      (hw : (o.world t).Frame) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s : Strip Y.N,
      s.ε = ε ∧
      (∀ x ∈ o.foliage, s.u x = cap ε (U x)) ∧
      (∃ F : Sky Y.N, F.Ω = Y.Ω ∧ (o.world t).IsStrip G F s) ∧
      (o.world t).Through r Y.Ω s

namespace Outline.Brush
export BrushAPI (launch)
end Outline.Brush

section

variable {a b δ ε x y : ℝ}

theorem continuous_cap (ε : ℝ) : Continuous (cap ε) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_cap (he : 0 ≤ ε) (x : ℝ) : |cap ε x| ≤ ε :=
  abs_le.mpr ⟨le_max_left .., max_le (neg_nonpos.mpr he |>.trans he) (min_le_left ..)⟩

theorem cap_lo (hx : x ≤ -ε) : cap ε x = -ε :=
  max_eq_left ((min_le_right ..).trans hx)

theorem cap_hi (he : 0 ≤ ε) (hx : ε ≤ x) : cap ε x = ε := by
  rw [cap, min_eq_left hx, max_eq_right ((neg_nonpos.mpr he).trans he)]

theorem cap_eq (hx : |x| ≤ ε) : cap ε x = x := by
  rw [cap, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

theorem cap_lt_iff (h : -ε < y) (h' : y ≤ ε) : cap ε x < y ↔ x < y := by
  rw [cap, max_lt_iff, and_iff_right h, min_lt_iff, or_iff_right h'.not_gt]

theorem lt_cap_iff (h : -ε ≤ y) (h' : y < ε) : y < cap ε x ↔ y < x := by
  rw [cap, lt_max_iff, or_iff_right h.not_gt, lt_min_iff, and_iff_right h']

theorem cap_neg_iff (he : 0 < ε) : cap ε x < 0 ↔ x < 0 :=
  cap_lt_iff (neg_neg_of_pos he) he.le

theorem cap_pos_iff (he : 0 < ε) : 0 < cap ε x ↔ 0 < x :=
  lt_cap_iff (neg_neg_of_pos he).le he

theorem cap_zero_iff (he : 0 < ε) : cap ε x = 0 ↔ x = 0 := by
  rw [← not_ne_iff, ne_iff_lt_or_gt, cap_neg_iff he,
    cap_pos_iff he, ← ne_iff_lt_or_gt, not_ne_iff]

theorem cap_rim (he : 0 < ε) : cap ε x < ε ↔ x < ε :=
  cap_lt_iff ((neg_neg_of_pos he).trans he) le_rfl

theorem rim_cap (he : 0 < ε) : -ε < cap ε x ↔ -ε < x :=
  lt_cap_iff le_rfl ((neg_neg_of_pos he).trans he)

theorem abs_cap_lt_iff : |cap ε x| < ε ↔ |x| < ε := by
  by_cases he : 0 < ε
  · rw [abs_lt, abs_lt, rim_cap he, cap_rim he]
  · exact iff_of_false (not_lt_of_ge ((le_of_not_gt he).trans (abs_nonneg _)))
      (not_lt_of_ge ((le_of_not_gt he).trans (abs_nonneg _)))

theorem cap_cap (h : ε ≤ δ) (x : ℝ) : cap ε (cap δ x) = cap ε x := by
  rw [cap, cap, min_max_distrib_left, ← min_assoc, min_eq_left h, ← max_assoc,
    max_eq_left ((min_le_right ..).trans (neg_le_neg h))]
  rfl

theorem cap_mono (h : ε ≤ δ) (e : cap δ x = cap δ y) : cap ε x = cap ε y := by
  rw [← cap_cap h x, ← cap_cap h y, e]

theorem cap_active (hx : |x| < ε) (he : cap ε x = cap ε y) : x = y := by
  have hy : |y| < ε := abs_cap_lt_iff.mp (he ▸ abs_cap_lt_iff.mpr hx)
  rwa [cap_eq hx.le, cap_eq hy.le] at he

end

end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
