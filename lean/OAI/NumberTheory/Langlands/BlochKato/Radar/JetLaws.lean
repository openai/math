module

public import OAI.NumberTheory.Langlands.BlochKato.Radar
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Foot
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular

/-!
# Jet gap laws

Paper 9 sw:X2. Includes the mixed area inequality, for use e.g. in
calibration. The gaps are on the base family lattice itself (not a
corner extension). The simultaneous coverage of all the good primes
needed in the argument is visible here as an integral inequality
for *arbitrary subquotients*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Filter _root_.MeasureTheory
open scoped ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {B : Surface G} {F : Fam B.D}

namespace Radar

variable (R : Radar F)

/-- Basic gap invariance. -/
structure Invariant (g : Gap F) : Prop where
  cut (d x y) : g (F.cut d x) (F.cut d y) = g x y
  aut {σ} (h : R.symm σ) (x y) : g (σ x) (σ y) = g x y

/-- The main laws of jet gaps. -/
structure JetLaws : Prop where
  inv_J : R.Invariant R.J
  inv_j {p} (hp : p ∈ B.good) (z) : R.Invariant (R.j p z)

  J_of_limit {x y} {l : ℝ≥0∞}
      (h : ∀ v : Width,
        Tendsto (fun t => F.ell (fun i => t + v i) x y) atTop (𝓝 l)) :
      R.J x y = l

  meas {p} (hp : p ∈ B.good) (x y) :
      AEMeasurable (fun z => R.j p z x y) (legMeasure G p)
  cost (x y) :
      (∑' p : B.good, ∫⁻ z, R.j p z x y ∂(legMeasure G p)) ≤ R.J x y

  rect {M : F.Model} (hM : M.Admissible) {x y} (h : F.Cell x y)
      {p} (hp : p ∈ B.good) (z) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      R.j p z (M.sect x y) (F.rect p a b (M.sect x y)) =
        ENNReal.ofReal ((rk y - rk x) * a * b)
  triangle {M : F.Model} (hM : M.Admissible) {x y} (h : F.Cell x y)
      {p} (hp : p ∈ B.good) (z) {s} (hs : 0 < s) {t} (ht : 0 ≤ t) :
      R.j p z (M.sect x y) (F.triangle p s t (M.sect x y)) =
        ENNReal.ofReal ((rk y - rk x) * t^2 / (2 * s))

  contact {M : F.Model} (hM : M.Admissible) {x y} (h : F.Cell x y)
      {d : B.D} (hd : 0 ≤ d) (hc : (B.age d).Compact)
      {p} (hp : p ∈ B.good) :
      ∀ᵐ z ∂(legMeasure G p), ∀ {s}, 0 < s → ∀ t,
        R.j p z
          (F.triangle p s t ((twist (-d) M).sect x y))
          (F.triangle p s (t + B.foot z s d) (M.sect x y)) = 0

variable {R}

/-- Mixed jet area. Each of two sources satisfies a triangle contact;
the joint cokernel in the target triangle contains at least the mixed area
in length. No position assumptions. -/
theorem JetLaws.mixed (hR : R.JetLaws)
    {M A D : F.Model} (hM : M.Admissible) (hA : A.Admissible) (hD : D.Admissible)
    {x y} (h : F.Cell x y) {p} (hp : p ∈ B.good) {z s} (hs : 0 < s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ca : R.j p z (F.triangle p s b (A.sect x y)) (F.triangle p s (a+b) (M.sect x y)) = 0)
    (cb : R.j p z (F.triangle p s a (D.sect x y)) (F.triangle p s (a+b) (M.sect x y)) = 0) :
    ENNReal.ofReal ((rk y - rk x) * a * b / s) ≤ R.j p z (M.sect x y)
      (A.sect x y ⊔ D.sect x y ⊔ F.triangle p s (a+b) (M.sect x y)) := by
  let U := F.triangle p s (a+b) (M.sect x y)
  let area (t : ℝ) := (rk y - rk x) * t ^ 2 / (2 * s)
  have hr : 0 ≤ rk y - rk x := sub_nonneg.mpr (rk_mono h.le)
  have hn (t) : 0 ≤ area t := by unfold area; positivity
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (area b + area a))
    ENNReal.ofReal_ne_top).mp
  calc
    _ = ENNReal.ofReal (area (a+b)) := by
      rw [← ENNReal.ofReal_add (by positivity) (add_nonneg (hn _) (hn _))]
      congr 1
      unfold area
      rw [div_mul_eq_div_div, div_mul_eq_div_div, div_mul_eq_div_div]
      ring
    _ = R.j p z (M.sect x y) U := (hR.triangle hM h hp z hs (add_nonneg ha hb)).symm
    _ ≤ _ := by
      refine ((R.j p z).triangle _ _ U).trans (add_le_add le_rfl ?_)
      rw [(R.j p z).sup, ENNReal.ofReal_add (hn _) (hn _)]
      refine ((R.j p z).sup_left ..).trans (add_le_add ?_ ?_)
      · exact ((R.j p z).anti_right_zero ca).trans_eq (hR.triangle hA h hp z hs hb)
      · exact ((R.j p z).anti_right_zero cb).trans_eq (hR.triangle hD h hp z hs ha)

end Radar

end OAI.NumberTheory.Langlands.BlochKato
