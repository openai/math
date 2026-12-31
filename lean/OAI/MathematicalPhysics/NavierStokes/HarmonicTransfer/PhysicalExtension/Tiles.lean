module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Side
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalRegionsForPotentialFlow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PolarDefinition
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.Analysis.AsymptoticField.Point

/-!
# Spatial domains for the cylinder potentials

Both sides include the closed `depth` collar in the area coordinate.
This is enough room to reach a displaced wall by Taylor expansion.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set
open scoped FastCol

/-- Collar and tile depth. -/
def depth : ℝ := Real.exp (-0.19)

theorem depth_pos : 0 < depth := Real.exp_pos _

theorem depth_lt : depth < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

variable [Scale]

theorem lt_of_norm_lt {x y : 𝓡} (hy : 0 ≤ y) (h : ‖x‖ < ‖y‖) : x < y :=
  lt_of_not_ge fun h' => (norm_mono hy h').not_gt h

theorem norm_half : ‖(1 / 2 : 𝓡)‖ = 1 := col_half_norm

/-- Order up to the collar width. -/
def Before (x y : 𝓡) : Prop := x ≤ y ∨ ‖x - y‖ ≤ depth

namespace Before
variable {x y z : 𝓡}

theorem of_le (h : x ≤ y) : Before x y := .inl h

theorem trans (h : Before x y) (h' : Before y z) : Before x z := by
  rcases le_total x z with hle | hle
  · exact of_le hle
  rcases h with h | h <;> rcases h' with h' | h'
  · exact of_le (h.trans h')
  · exact .inr ((norm_mono (sub_nonneg.mpr hle) (sub_le_sub h le_rfl)).trans h')
  · exact .inr ((norm_mono (sub_nonneg.mpr hle) (sub_le_sub le_rfl h')).trans h)
  · exact .inr (um_trans h h')

theorem of_dist (h : ‖x - y‖ ≤ depth) : Before x y := .inr h

theorem of_dist' (h : ‖x - y‖ ≤ depth) : Before y x :=
  of_dist (um_symm h)

theorem sub_lt (h : Before x y) {d : 𝓡} (hd : 0 < d) (hδ : depth < ‖d‖) :
    x - y < d :=
  h.elim (fun h => (sub_nonpos.mpr h).trans_lt hd)
    fun h => lt_of_norm_lt hd.le (h.trans_lt hδ)

end Before

theorem half_before_pos {y : 𝓡} (h : Before (1 / 2) y) : 0 < y := by
  have hs := h.sub_lt (d := 1 / 2) (by norm_num) (by rw [norm_half]; exact depth_lt)
  exact (sub_lt_self_iff _).mp hs

theorem norm_ge_of_half_before {y : 𝓡} (h : Before (1 / 2) y) : 1 ≤ ‖y‖ := by
  rcases h with h | h
  · exact norm_half ▸ norm_mono (by norm_num) h
  · exact (um_eq norm_half ((um_symm h).trans_lt depth_lt)).ge

/-- The area intervals. -/
def strip [ExRad] : Side → Set 𝓡
  | .inner => {y | Before 0 y ∧ Before y (1 / 2)}
  | .outer => {y | Before (1 / 2) y ∧ ‖y‖ < ‖ExRad.R‖ ^ 2}

section
variable [ExRad]

theorem zero_strip : (0 : 𝓡) ∈ strip .inner :=
  ⟨.of_le le_rfl, .of_le (by norm_num)⟩

theorem half_mem_strip (s : Side) : (1 / 2 : 𝓡) ∈ strip s := by
  cases s with
  | inner => exact ⟨.of_le (by norm_num), .of_le le_rfl⟩
  | outer =>
    exact ⟨.of_le le_rfl, by rw [norm_half]; exact one_lt_pow₀ ExRad.big (by decide)⟩

theorem ordConnected_strip (s : Side) : (strip s).OrdConnected where
  out' x hx z hz _ hy := by
    cases s with
    | inner => exact ⟨hx.1.trans (.of_le hy.1), (Before.of_le hy.2).trans hz.2⟩
    | outer =>
      have h := hx.1.trans (.of_le hy.1)
      exact ⟨h, (norm_mono (half_before_pos h).le hy.2).trans_lt hz.2⟩

theorem norm_mem_inner {y : 𝓡} (hy : y ∈ strip .inner) : ‖y‖ ≤ 1 := by
  obtain ⟨hy, hy'⟩ := hy
  rcases hy with hy | hy
  · rcases hy' with hy' | hy'
    · exact (norm_mono hy hy').trans norm_half.le
    · exact um_pass (hy'.trans depth_lt.le) norm_half.le
  · rw [zero_sub, norm_neg] at hy
    exact hy.trans depth_lt.le

theorem mem_strip_of_close {s : Side} {x y : 𝓡} (hx : x ∈ strip s)
    (h : ‖y - x‖ ≤ depth * max 1 ‖x‖) : y ∈ strip s := by
  cases s with
  | inner =>
    rw [max_eq_left (norm_mem_inner hx), mul_one] at h
    exact ⟨hx.1.trans (.of_dist' h), (Before.of_dist h).trans hx.2⟩
  | outer =>
    have hx1 := norm_ge_of_half_before hx.1
    rw [max_eq_right hx1] at h
    have eq := um_eq_rel depth_lt h
    refine ⟨?_, eq.trans_lt hx.2⟩
    rcases hx1.eq_or_lt with he | he
    · rw [← he, mul_one] at h
      exact hx.1.trans (.of_dist' h)
    have hxy : x - y < x :=
      lt_of_norm_lt (half_before_pos hx.1).le <| (um_symm h).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_one.trans he) depth_lt)
    exact .of_le (lt_of_norm_lt ((sub_lt_self_iff _).mp hxy).le (by rwa [eq, norm_half])).le

theorem collar_subset (s : Side) {y : 𝓡} (h : ‖y - 1 / 2‖ ≤ depth) :
    y ∈ strip s :=
  mem_strip_of_close (half_mem_strip s) (by rwa [norm_half, max_self, mul_one])

/-- Tile on the area interval. -/
def areaTile (s : Side) : Tile 𝓡 where
  dom := strip s
  cap := {v | ‖v‖ ≤ depth}
  cap_mem := um_box_mem_nhds depth_pos
  nonempty := ⟨_, half_mem_strip s⟩
  step _ _ hx hv _ ht := mem_strip_of_close hx <|
    (mem_closedBall_iff_norm.mp (step_closedBall hv ht)).trans
      (le_mul_of_one_le_right depth_pos.le (le_max_left ..))

end

theorem sq_le_area (x : AsymptoticVector3) {i : Fin 3} (hi : i ≠ 2) :
    ‖x i‖ ^ 2 ≤ ‖area x‖ := by
  have h : x i ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · contradiction
  simpa only [norm_pow, area, col_norm_half] using norm_mono (sq_nonneg _) h

theorem coord_le_area (x : AsymptoticVector3) {i : Fin 3} (hi : i ≠ 2) :
    ‖x i‖ ≤ max 1 ‖area x‖ := by
  rcases le_total ‖x i‖ 1 with h | h
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((le_self_pow₀ h (by decide)).trans (sq_le_area x hi))

theorem area_step (x : AsymptoticVector3) {v : AsymptoticVector3} (hv : ‖v‖ ≤ depth) :
    ‖area (x + v) - area x‖ ≤ depth * max 1 ‖area x‖ := by
  have hsq {i : Fin 3} (hi : i ≠ 2) :
      ‖(x i + v i) ^ 2 - x i ^ 2‖ ≤ depth * max 1 ‖area x‖ := by
    have hj : ‖v i‖ ≤ depth := (norm_le_pi_norm v i).trans hv
    have hx := coord_le_area x hi
    rw [sq_sub_sq, add_sub_cancel_left, mul_comm]
    exact norm_mul_le_of_le hj (um_add (um_add hx (le_max_of_le_left (hj.trans depth_lt.le))) hx)
  rw [area, area, ← sub_div, add_sub_add_comm]
  rw [col_norm_half]
  exact um_add (hsq (by decide)) (hsq (by decide))

/-- Spatial tile for the cylinder potential, including the collar. -/
def cartTile [ExRad] (s : Side) : Tile AsymptoticVector3 where
  dom := {x | area x ∈ strip s}
  cap := {v | ‖v‖ ≤ depth}
  cap_mem := um_box_mem_nhds depth_pos
  nonempty := by
    refine ⟨![1, 0, 0], ?_⟩
    simpa [area] using half_mem_strip s
  step x _ hx hv _ ht := mem_strip_of_close hx (area_step x (um_smul_left ht hv))

theorem cart_zero_mem [ExRad] : (0 : AsymptoticVector3) ∈ (cartTile .inner).dom := by
  change area 0 ∈ strip .inner
  simpa [area] using zero_strip

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
