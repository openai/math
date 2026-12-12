module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Variation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open scoped Real

/-- Control function on the total space. -/
def mass (B : BoundaryPair E ι) (x : Option ι → ℂ) : ℝ :=
  2 + ‖x‖ + ‖B.eval x‖⁻¹

/-- Control on the face. -/
def size (B : BoundaryPair E ι) (b : ι → ℂ) : ℝ :=
  mass B (splice b 0)

/-- Control on the smooth part. -/
def charge (B : BoundaryPair E ι) (x : Option ι → ℂ) : ℝ :=
  mass B x + ‖x none‖⁻¹

def bulk (B : BoundaryPair E ι) (y : B.D.Mark) : ℝ :=
  size B (center B y)

structure NearbyMark (B : BoundaryPair E ι) where
  power : ℕ
  rad : B.D.Mark → ℝ
  formula (y) : rad y = (bulk B y ^ power)⁻¹
  seat : B.D.Mark → ℂ → B.U.Mark
  small (y) (w : ℂ) (h : ‖w‖ ≤ 2*rad y) :
    splice (center B y) w ∈ B.good ∧
    mass B (splice (center B y) w) ≤ 2*bulk B y
  cont : ContinuousOn (Function.uncurry seat) {p | ‖Puiseux.q p.2‖ ≤ 2 * rad p.1}
  coord (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*rad y) :
    B.open.coord (B.U.loc (seat y τ)) = splice (center B y) (Puiseux.q τ)

lemma continuous_center (B : BoundaryPair E ι) : Continuous (center B) :=
  B.face.continuous_coord.comp B.D.loc.continuous

omit [FiniteDimensional ℚ E] in
lemma two_le_mass (B : BoundaryPair E ι) (x) : 2 ≤ mass B x := by
  unfold mass
  linarith [norm_nonneg x, inv_nonneg.mpr (norm_nonneg (B.eval x))]

lemma two_le_bulk (B : BoundaryPair E ι) (y) : 2 ≤ bulk B y := two_le_mass _ _

lemma bulk_pos (B : BoundaryPair E ι) (y) : 0 < bulk B y :=
  lt_of_lt_of_le (by norm_num) (two_le_bulk B y)

lemma continuous_bulk (B : BoundaryPair E ι) : Continuous (bulk B) :=
  let h : Continuous (fun y => splice (center B y) 0) :=
    continuous_splice (continuous_center _) continuous_const
  (continuous_const.add h.norm).add <|
    (B.continuous_eval.comp h).norm.inv₀ fun _ =>
      norm_ne_zero_iff.mpr <| (B.good_face _).mp <| B.face.good_coord _

namespace NearbyMark

variable (b : NearbyMark B)

lemma pos (y) : 0 < b.rad y := by
  rw [b.formula]
  exact inv_pos.mpr (pow_pos (bulk_pos _ _) _)

lemma continuous_rad : Continuous b.rad := by
  simp_rw [show b.rad = _ from funext b.formula]
  exact ((continuous_bulk B).pow _).inv₀ fun y => (pow_pos (bulk_pos _ _) _).ne'

def home (y : B.D.Mark) : ℂ :=
  Real.log (b.rad y) / (2 * π * Complex.I)

lemma continuous_home : Continuous b.home :=
  (Complex.continuous_ofReal.comp (b.continuous_rad.log (fun y => (b.pos y).ne'))).div_const _

lemma q_home (y) : Puiseux.q (b.home y) = b.rad y := by
  have h : (2 * π * Complex.I : ℂ) ≠ 0 := by simp
  rw [Puiseux.q, home, mul_div_cancel₀ _ h, ← Complex.ofReal_exp,
    Real.exp_log (b.pos _)]

lemma bound_home (y) : ‖Puiseux.q (b.home y)‖ ≤ 2 * b.rad y := by
  rw [q_home, Complex.norm_of_nonneg (b.pos y).le]
  linarith [b.pos y]

lemma clear (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    B.Clear (fun _ => center B y) τ := by
  intro t
  refine (b.small y _ ?_).1
  rw [norm_mul, Complex.norm_of_nonneg t.prop.1]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) t.prop.2) h

def ray (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) : Tangent.Ray B.A :=
  B.ray _ _ (b.clear _ _ h)

lemma runs (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    B.edge.Runs (b.ray y τ h)
      (B.D.loc y).toRingHom (B.U.loc (b.seat y τ)).toRingHom :=
  B.runs_ray _ _ (b.clear y τ h) continuous_const _ _ rfl (b.coord y τ h)

lemma family {S : Type} [TopologicalSpace S] {y : S → B.D.Mark} {τ : S → ℂ}
    (hy : Continuous y) (ht : Continuous τ)
    (h : ∀ i, ‖Puiseux.q (τ i)‖ ≤ 2 * b.rad (y i)) :
    B.edge.Family (fun i => b.ray (y i) (τ i) (h i)) :=
  B.family_ray _ _ (fun i => b.clear _ _ (h i))
    ((continuous_center B).comp (hy.comp continuous_fst)) ht

lemma same_rad {s t : B.D.Mark} (e : B.D.loc s = B.D.loc t) :
    b.rad s = b.rad t := by
  rw [b.formula, b.formula, bulk, bulk, center, center, e]

def funnel : Tangent.PathPullback B.D B.U B.edge where
  lift := ⟨fun y => b.seat y (b.home y),
    b.cont.comp_continuous (continuous_id.prodMk b.continuous_home) b.bound_home⟩
  ray y := b.ray y _ (b.bound_home y)
  family := b.family continuous_id b.continuous_home b.bound_home
  runs y := b.runs y _ (b.bound_home y)
  steady {s t} e := by
    have h1 : center B s = center B t := by rw [center, center, e]
    have h2 : b.home s = b.home t := by rw [home, home, b.same_rad e]
    unfold ray
    congr 1
    exact funext fun _ => h1

def arc (y : B.D.Mark) (v : ι → ℂ) : Arc B where
  base := B.D.loc y
  slope := v
  home := b.funnel.lift y
  ray := b.funnel.ray y
  runs := b.funnel.runs y
end NearbyMark

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
