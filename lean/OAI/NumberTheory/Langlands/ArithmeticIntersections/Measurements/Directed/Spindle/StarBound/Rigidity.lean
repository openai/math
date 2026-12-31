module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cloud
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac Real
variable {I : Type} {c : Clock I}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
  {F : Frame c D} {h : F.Valid} {x y : Assignment F}

def StarBound (h : F.Valid) :=
  ∀ {x y : Assignment F}, x.Gaussian 1 → y.Gaussian 1 →
    ∀ p : Assignment.Wedge x y,
    let θ := Real.arccos (inner ℝ p.u p.v)
    starV h.toLaw x y ≤ 2 * Real.log 2 * (1 - (π-θ-Real.sin θ)/(4*π))


namespace StarBound

variable (hb : StarBound h) (hx : x.Gaussian 1) (hy : y.Gaussian 1)

private lemma cubic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π) :
    u * (2 * (2 / π * (u/4))^2) ≤ u - Real.sin u := by
  have hp := Real.pi_pos
  calc
    _ ≤ u * (2 * Real.sin (u/4)^2) := by
      gcongr
      exact Real.mul_le_sin (by positivity) (by linarith)
    _ = u * (1 - Real.cos (u/2)) := by
      rw [show u/2 = 2 * (u/4) by ring, Real.cos_two_mul']
      linear_combination u * Real.sin_sq_add_cos_sq (u/4)
    _ ≤ _ := by
      conv_rhs => rhs; rw [show u = 2 * (u/2) by ring, Real.sin_two_mul]
      have a : 0 ≤ Real.cos (u/2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right (Real.sin_le (by positivity : 0 ≤ u/2)) a]


include hb hx hy in
lemma stable (p : Assignment.Wedge x y) {ε : ℝ}
    (lb : 2 * (1-ε) * Real.log 2 ≤ starV h.toLaw x y) :
    (π - Real.arccos (inner ℝ p.u p.v))^3 ≤ 8 * π^3 * ε := by
  let t := Real.arccos (inner ℝ p.u p.v)
  have hp := Real.pi_pos
  have lo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a : (π-t-Real.sin t)/(4*π) ≤ ε := by
    have e : 2 * Real.log 2 * (1 - ε) ≤ 2 * Real.log 2 * (1 - (π-t-Real.sin t)/(4*π)) := by
      rw [mul_right_comm]
      exact lb.trans (hb hx hy p)
    linarith only [(mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.log 2)).mp e]
  have b := cubic (sub_nonneg.mpr (Real.arccos_le_pi _)) (sub_le_self _ (Real.arccos_nonneg _))
    (u := π-t)
  rw [Real.sin_pi_sub] at b
  have e := b.trans ((div_le_iff₀ (by positivity)).mp a)
  field_simp at e
  linarith

variable [PairAPI.{0}]

include hb hx hy in
lemma top : starV h.toLaw x y ≤ 2 * Real.log 2 := by
  obtain ⟨p⟩ := (PairAPI.pair h hx hy).wedge
  refine (hb hx hy p).trans ?_
  have b := Real.sin_le (sub_nonneg.mpr (Real.arccos_le_pi (inner ℝ p.u p.v)))
  rw [Real.sin_pi_sub] at b
  exact mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
    (sub_le_self _ <| div_nonneg (sub_nonneg.mpr b) (by positivity))


include hb hx hy in
lemma angle (p : Assignment.Wedge x y) (lb : 2 * Real.log 2 ≤ starV h.toLaw x y) :
    Real.arccos (inner ℝ p.u p.v) = π ∧ p.u + p.v = 0 := by
  have a := hb.stable hx hy p (ε := 0) (by simpa)
  rw [mul_zero] at a
  have e : Real.arccos _ = π := le_antisymm (Real.arccos_le_pi _) (le_of_not_gt fun lt =>
    a.not_gt (pow_pos (sub_pos.mpr lt) _))
  refine ⟨e, norm_eq_zero.mp ?_⟩
  have n : ‖p.u + p.v‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, p.norm_u h hx, p.norm_v h hy]
    linarith [Real.arccos_eq_pi.mp e]
  exact sq_eq_zero_iff.mp (le_antisymm n (sq_nonneg _))

include hb hx hy in
lemma opposed (lb : 2 * Real.log 2 ≤ starV h.toLaw x y) : x + y = 0 := by
  obtain ⟨p⟩ := (PairAPI.pair h hx hy).wedge
  have e := p.put_add p.u_mem p.v_mem
  rw [p.put_u, p.put_v, (hb.angle hx hy p lb).2, p.put_zero] at e
  exact e.symm


variable {m : ℕ} {r : Fin m → Assignment F} (hr : Recovered h.toLaw r)
include hb hr

lemma recovered {i j} (ne : i ≠ j) : r i + r j = 0 := by
  rcases ne.lt_or_gt with lt|lt
  · exact hb.opposed (hr.gaussian i) (hr.gaussian j) (hr.two lt)
  apply opposed_symm
  exact hb.opposed (hr.gaussian j) (hr.gaussian i) (hr.two lt)

private lemma two_cost {i j} (lt : i < j) :
    (r i).cost h.toLaw = Real.log 2 ∧ (r j).cost h.toLaw = Real.log 2 := by
  have e : starV h.toLaw (r i) (r j) = (r i).cost h.toLaw + (r j).cost h.toLaw :=
    hr.motionLaw.two_one lt
  have u := hb.top (hr.gaussian i) (hr.gaussian j)
  constructor <;> linarith only [u, e, hr.bound i, hr.bound j]

lemma cost (hm : 2 ≤ m) (i) : (r i).cost h.toLaw = Real.log 2 := by
  let : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨j, ne⟩ := exists_ne i
  rcases ne.lt_or_gt with lt|lt
  · exact (hb.two_cost hr lt).2
  · exact (hb.two_cost hr lt).1

lemma equality (hm : 2 ≤ m) (s : Star m) :
    motion h.toLaw (s.gate c) (s.score F (fun i => (r i).flag c.bit))
    = s.cost (fun _ => Real.log 2) := by
  exact (hr.motionLaw s).trans (congrArg s.cost (funext (hb.cost hr hm)))

end StarBound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
