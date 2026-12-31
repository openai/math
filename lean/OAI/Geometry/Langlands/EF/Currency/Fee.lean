module

public import OAI.Geometry.Langlands.EF.World
import OAI.Geometry.Langlands.EF.Anchor
import OAI.Geometry.Langlands.EF.Frame
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Column fees

Geometry for the two currency substitutions.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

abbrev Dot (k : ℕ) := Option (Axis k)
abbrev Columns (k : ℕ) (C : Type) := C × Dot k

variable {k : ℕ} {C : Type} {W : World} {R : ℝ}

def coord : Dot k → Flat k
  | none => 0
  | some a => axisVec a

open Classical in
/-- Fee per bit: spatial plus inter-column. -/
def fee (R : ℝ) (x y : Columns k C) : ℝ :=
  max 1 (R * dist (coord x.2) (coord y.2) + if x.1 = y.1 then 0 else 1)

/-- Configuration geometrically within its fees. -/
structure Within (W : World) (R : ℝ) (d : Columns k C → Columns k C → ℝ) : Prop where
  has : W.Has d
  le (x y) : d x y ≤ fee R x y
  one : 1 ≤ R

namespace Within

open NumberTheory.Langlands

variable {d : Columns k C → Columns k C → ℝ} (h : Within W R d)

include h

theorem same (i j : C) (s : Dot k) : d (i, s) (j, s) ≤ 1 := by
  classical
  refine (h.le ..).trans ?_
  by_cases a : i = j <;> simp [fee, a]

theorem spoke (i : C) (a : Axis k) : d (i, none) (i, some a) ≤ R := by
  refine (h.le ..).trans ?_
  simpa [fee, coord, norm_axisVec] using h.one

theorem antipode (i : C) (a : Axis k) :
    d (i, some a) (i, some (axisOpp a)) ≤ 2*R := by
  refine (h.le ..).trans ?_
  simp [fee, coord, Axis.dist_opp]
  constructor <;> linarith only [h.one]

theorem cross (i : C) (a b : Axis k) (hab : a.1 ≠ b.1) :
    d (i, some a) (i, some b) ^ 2 ≤ 2*R^2 := by
  refine (pow_le_pow_left₀ (h.has.nonneg ..) (h.le ..) 2).trans ?_
  simp [fee, coord]
  rcases max_choice (1 : ℝ) (R * dist (axisVec a) (axisVec b)) with e|e
  · rw [e]; nlinarith only [h.one]
  · rw [e, mul_pow, Axis.sq_dist hab, mul_comm]

-- Telescoping estimate for moving a currency down a chain.
private theorem step (i j o : C) (a : Axis k) :
    2*R * d (i, none) (j, some a) + d (j, none) (o, some a)^2 ≤
      (2*R * R + 2) + d (i, none) (o, some a)^2 := by
  obtain ⟨X, _, _, _, f, e⟩ := W.realize h.has
  have q := CAT0.quadrilateral (f (i, none)) (f (j, none))
    (f (o, some a)) (f (j, some a))
  simp only [← e] at q
  have b := mul_le_mul (h.same i j none) (h.same o j (some a))
    (h.has.nonneg ..) zero_le_one
  linear_combination q + 2*b + sq_nonneg (d (i, none) (j, some a) - R) +
    pow_le_pow_left₀ (h.has.nonneg ..) (h.spoke j a) 2

private theorem endpoints (i o : C) (a : Axis k) :
    d (o, none) (o, some a)^2 ≤ d (i, none) (o, some a)^2 + 2*R := by
  have := h.has.nonneg (o, none) (o, some a)
  linear_combination
    2*d (o, none) (o, some a) *
      (h.has.triangle (o, none) (i, none) (o, some a) + h.same o i none) +
    sq_nonneg (d (i, none) (o, some a) - d (o, none) (o, some a)) + 2*h.spoke o a

end Within

/-- Sending unit currency of a fixed type down the chain costs
little above R per step. -/
theorem Within.chain {H : ℕ} {d : Columns k (Fin (H+1)) → Columns k (Fin (H+1)) → ℝ}
    (h : Within W R d) (a : Axis k) :
    ∑ i : Fin H, d (i.castSucc, none) (i.succ, some a) ≤ H * (R + 1/R) + 1 := by
  have Rpos : 0 < R := zero_lt_one.trans_le h.one
  have b := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin H))) => h.step i.castSucc i.succ 0 a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  let f i := d (i, none) (0, some a)^2
  have t := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  unfold f at t
  apply le_of_mul_le_mul_left _ (show 0 < 2*R by positivity)
  linear_combination b + t + h.endpoints (Fin.last H) 0 a -
    2*(H:ℝ)*(div_mul_cancel₀ (1:ℝ) Rpos.ne')

def antipodes (d : Columns k Bool → Columns k Bool → ℝ) : ℝ :=
  ∑ i : Bool × Fin k,
    d (i.1, some (i.2, false)) (i.1, some (i.2, true))

private theorem Within.antipodes {d : Columns k Bool → Columns k Bool → ℝ}
    (h : Within W R d) :
    Currency.antipodes d ≤ 4*k*R ∧ ∀ a : Axis k,
      2*R - (4*k*R - Currency.antipodes d) ≤
        d (true, some a) (true, some (axisOpp a)) := by
  let e (i : Bool × Fin k) :=
    2*R - d (i.1, some (i.2, false)) (i.1, some (i.2, true))
  have nn (i) : 0 ≤ e i := sub_nonneg.mpr (h.antipode i.1 (i.2, false))
  have eq : 4*k*R - Currency.antipodes d = ∑ i, e i := by
    simp [e, Finset.sum_sub_distrib, Currency.antipodes]; ring
  refine ⟨sub_nonneg.mp (eq.symm ▸ Finset.sum_nonneg fun i _ => nn i), ?_⟩
  rw [eq]
  rintro ⟨i, b⟩
  have a : e (true, i) ≤ ∑ j, e j :=
    Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ _)
  cases b
  · exact sub_le_comm.mp a
  · rw [h.has.comm]; exact sub_le_comm.mp a

/-- In the presence of catalysts (costed at antipodal distances), to
send Z bits across columns, enough currency across columns of some type a,
costed at a discount of R per bit. -/
theorem discount (hr : W.RankLE k) (hk : 0 < k) (Z : ℝ) :
    ∃ κ : ℕ, 0 < κ ∧ ∀ {R d}, Within W R d →
      ∃ a : Axis k,
        Z * d (false, none) (true, none) + (2*κ)*antipodes d ≤
          4*k*(2*κ)*R + κ * (d (false, none) (true, some a) - R) := by
  obtain ⟨c, cp, anchor⟩ := hr.anchor hk
  obtain ⟨κ, hκ⟩ := exists_nat_gt (max 0 (Z/c))
  refine ⟨κ, by exact_mod_cast lt_of_le_of_lt (le_max_left ..) hκ, ?_⟩
  have high : Z ≤ κ * c :=
    (div_le_iff₀ cp).mp ((le_max_right ..).trans hκ.le)
  intro R d h
  have near := (h.same true false none).trans (show 1 ≤ 2*R by linarith only [h.one])
  obtain ⟨a, ha⟩ := anchor h.has _ _ _ (sub_nonneg.mpr h.antipodes.1) near
    (h.spoke true) h.antipodes.2 (h.cross true)
  rw [h.has.comm (true, none)] at ha
  refine ⟨a, ?_⟩
  linear_combination (κ:ℝ)*ha +
    mul_le_mul_of_nonneg_right high (h.has.nonneg (false, none) (true, none))

end OAI.Geometry.Langlands.EF.Currency
