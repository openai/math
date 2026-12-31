module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Packet

/-!
# Tilt geometry for the middle pattern

Working relative to the short seam end. `roofLine` is record support
for the two bottom heats; `tilt` is the leading reading depth, with
argument `y` to be replaced by a tent (or a sharpened depth or an
affine clause).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open Set
namespace Job

variable {r : Job} {g : Show} {s : ℕ}

/-- Width factor before division by scene scale. -/
def width (r : Job) (g : Show) : ℝ :=
  g.K / g.J * r.T / 2

lemma Valid.b_pos (h : r.Valid) : 0 < r.b := h.a_pos.trans h.lt

lemma Valid.width_pos (h : r.Valid) (g : Show) : 0 < r.width g :=
  half_pos (mul_pos (div_pos g.K_pos g.Jpos) h.T_pos)

section
variable (r g s)

/-- Slope aperture for positive vertical. -/
def plus : ℝ := g.e * r.T / g.d s
/-- Slope aperture for negative vertical. -/
def minus : ℝ := g.e * r.T / (g.D s - g.d s)

lemma plus_eq : r.plus g s = r.T / ((1-g.e)*g.H s) := by
  rw [plus, Show.d, Show.κ, show g.e - g.e^2 = g.e * (1-g.e) by ring, mul_assoc,
    mul_div_mul_left _ _ g.epos.ne']

lemma minus_eq : r.minus g s = g.e * r.plus g s := by
  rw [minus, plus_eq, ← mul_div_assoc]
  congr 1
  unfold Show.d Show.D
  ring

lemma aperture_width : (r.minus g s + r.plus g s)/2 = r.width g / scale s := by
  rw [minus_eq, plus_eq, width, Show.K, Show.H]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def roofLine (q : Plane) : ℝ :=
  r.M * q.re⁺ + max (-(g.D s) * q.im) 0

def tilt (q : Plane) (y : ℝ) : ℝ :=
  r.M * q.re - g.d s * q.im + g.e * r.T * y

lemma tilt_mark (q : Plane) : r.tilt g s q q.re = ⟪r.v g s, q⟫ := by
  change _ = (q * starRingEnd ℂ _).re
  simp [tilt, v]
  ring

lemma tilt_diff (q : Plane) (x y : ℝ) :
    r.tilt g s q y - r.tilt g s q x = g.e * r.T * (y-x) := by
  unfold tilt
  ring

/-- Closed slope aperture up to signal y. -/
def Span (q : Plane) (y : ℝ) :=
  0 ≤ y ∧ q.im ∈ Icc (-r.minus g s * y) (r.plus g s * y)

end

namespace Valid

lemma eT (h : r.Valid) (g : Show) : 0 < g.e * r.T :=
  mul_pos g.epos h.T_pos

lemma plus_pos (h : r.Valid) (g s) : 0 < r.plus g s :=
  div_pos (h.eT g) (g.d_pos s)

lemma minus_pos (h : r.Valid) (g s) : 0 < r.minus g s :=
  div_pos (h.eT g) (sub_pos.mpr (g.d_lt s))


lemma roof_nn (h : r.Valid) (g s q) : 0 ≤ r.roofLine g s q :=
  add_nonneg (mul_nonneg h.M_nn (posPart_nonneg _)) (le_max_right ..)

lemma tilt_inc (h : r.Valid) (g s q) : StrictMono (r.tilt g s q) :=
  fun _ _ hlt => add_lt_add_right (mul_lt_mul_of_pos_left hlt (h.eT g)) _

lemma tilt_low (h : r.Valid) (g s q) : r.tilt g s q 0 ≤ r.roofLine g s q := by
  rw [tilt, mul_zero, add_zero, sub_eq_add_neg, roofLine]
  apply add_le_add (mul_le_mul_of_nonneg_left (le_posPart _) h.M_nn)
  rcases le_total 0 q.im with hi|hi
  · exact le_max_of_le_right (neg_nonpos.mpr (mul_nonneg (g.d_pos _).le hi))
  · rw [← neg_mul]
    exact le_max_of_le_left
      (mul_le_mul_of_nonpos_right (neg_le_neg (g.d_lt _).le) hi)


lemma span (h : r.Valid) {q y} (hc : r.roofLine g s q ≤ r.tilt g s q y) :
    r.Span g s q y := by
  have hy : 0 ≤ y :=
    (h.tilt_inc g s q).le_iff_le.mp ((h.tilt_low ..).trans hc)
  have m := mul_le_mul_of_nonneg_left (le_posPart q.re) h.M_nn
  unfold roofLine tilt at hc
  refine ⟨hy, ?_, ?_⟩
  · rw [minus, neg_mul, div_mul_eq_mul_div, ← neg_div,
      div_le_iff₀ (sub_pos.mpr (g.d_lt s))]
    linarith [le_max_left (-(g.D s) * q.im) 0]
  · rw [plus, div_mul_eq_mul_div, le_div_iff₀ (g.d_pos s)]
    linarith [le_max_right (-(g.D s) * q.im) 0]

lemma mark_off (h : r.Valid) {q} (ho : ¬r.Span g s q q.re) :
    ⟪r.v g s, q⟫ < r.roofLine g s q :=
  not_le.mp (fun he => ho (h.span (by rw [tilt_mark]; exact he)))

lemma mark_bound (h : r.Valid) {q} (hi : r.Span g s q q.re) :
    ⟪r.v g s, q⟫ ≤ (r.M + 4*r.T) * q.re := by
  rw [← tilt_mark, tilt]
  have him : -(r.plus g s * q.re) ≤ q.im := by
    apply le_trans _ hi.2.1
    rw [neg_mul, minus_eq]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h.plus_pos ..).le g.e_lt.le) hi.1)

  rw [plus, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ (g.d_pos _)] at him
  have nn := mul_nonneg h.T_pos.le hi.1
  linarith [mul_le_of_le_one_left nn g.e_lt.le]

end Valid

open Classical in
def sites (r : Job) (g : Show) (s : ℕ) : Finset Plane :=
  {0, (r.M : Plane), ⟨0, -g.D s⟩, ⟨r.M, -g.D s⟩}

theorem zero_mem_sites (r : Job) (g : Show) (s : ℕ) : 0 ∈ r.sites g s := by simp [sites]

lemma Valid.roof_sites (h : r.Valid) (g s) : roof (r.sites g s) = r.roofLine g s := by
  classical
  funext q
  have key (c : ℝ) : roof (r.sites g s) q ≤ c ↔ r.roofLine g s q ≤ c := by
    let : Nonempty ↥(r.sites g s) := ⟨⟨0,zero_mem_sites ..⟩⟩
    rw [roof, ciSup_le_iff (Set.finite_range _).bddAbove]
    change (∀ v : ↥(r.sites g s), (q * starRingEnd ℂ (v : Plane)).re ≤ c) ↔ _
    rw [Subtype.forall]
    rw [roofLine, show r.M * q.re⁺ = max (r.M*q.re) 0 by
      simp [posPart, mul_max_of_nonneg _ _ h.M_nn]]
    simp [sites, sup_add, add_sup, mul_comm]
    tauto
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

end Job

lemma wall_sites (r : Job) (g : Show) (s : ℕ) {N : Type} (ap : Apt N)
    {p : ℕ} [Fact p.Prime] (c : LocalScene p N) (X : Type) [Finite X] (t : ℝ) :
    (⨆ v : r.sites g s, c.D.record (ap.site (t • (v : Plane))) id) =
      r.wall g s c ap X t := by
  apply eq_of_forall_ge_iff
  intro e
  rw [iSup_subtype]
  simp [Job.wall, putHeat, Job.sites, Apt.site, Apt.atTime, or_imp, and_assoc, forall_and]

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
