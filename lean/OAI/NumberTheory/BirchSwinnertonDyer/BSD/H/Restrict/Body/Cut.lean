module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Repr

/-!
# Cuts: height, reduction, charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

@[simp] theorem cost_bot : A.cost ⊥ = 0 := by simp [cost,A.ar.zero]
@[simp] theorem cost_top : A.cost ⊤ = 0 := by simp [cost,A.ar.map_shift,A.ar.zero]

theorem cost_nonneg (x) : 0 ≤ A.cost x := A.ar.nonneg _

theorem cost_lsc : LowerSemicontinuous A.cost := A.ar.lsc.comp A.continuous_χ

theorem cost_submod (x y) : A.cost (x ⊓ y) + A.cost (x ⊔ y) ≤ A.cost x + A.cost y := by
  simp only [cost, A.χ_inf,A.χ_sup]
  exact A.ar.isExpense.submod _ _


theorem χ_nonneg (x) : 0 ≤ A.χ x := (A.χ_ind x).nonneg
theorem le_one (x) : A.χ x ≤ shift 1 0 := (A.χ_ind x).le

@[simp] theorem gap_χ (x y) : gap (A.χ x) (A.χ y) = dirDist x y := by
  rw [gap_inf, ← A.χ_inf, A.χ_vol, A.χ_vol]; rfl

variable (v : V) {s t : ℝ}

theorem vol_red (ht : 0 ≤ t) (x) : vol (A.red v t x) = t * size x := by
  simp [red,vol_scale ht]

@[simp] theorem red_bot (t) : A.red v t ⊥ = 0 := by simp [red]
theorem red_top (ht : 0 ≤ t) : A.red v t ⊤ = shift t 0 := by simp [red,scale_shift ht]

theorem red_mono (t) : Monotone (A.red v t) :=
  fun _ _ h => (A.R v).monotone (scale_mono t (A.χ_le.mpr h))

theorem red_duration (h : s ≤ t) (x) : A.red v s x ≤ A.red v t x :=
  (A.R v).monotone (scale_mono_nonneg (A.χ_nonneg x) h)

theorem red_nonneg (t x) : 0 ≤ A.red v t x := by
  simpa using A.red_mono v t (bot_le (a := x))

theorem red_le (ht : 0 ≤ t) (x) : A.red v t x ≤ shift t 0 := by
  rw [← A.red_top v ht]; exact A.red_mono v t le_top

@[simp] theorem mass_L : mass (A.L v) = size (⊤ : X) :=
  (A.R v).mass_eq.trans A.mass_eq

theorem gap_red (ht : 0 ≤ t) (x y) :
    gap (A.red v t x) (A.red v t y) ≤ t * dirDist x y := by
  rw [← A.gap_χ, ← gap_scale_scale ht]
  exact (A.R v).gap_le _ _


/-- One local charge. -/
def charge₁ (x : X) (z : Score X) : ℝ :=
  (A.R v).J (A.χ x) (A.R v (A.point z))

/-- Weighted sum of charges at S. -/
def charge (S : Finset V) (x : X) (z : Score X) : ℝ :=
  ∑ v ∈ S, wt v * A.charge₁ v x z

variable (S : Finset V)

@[simp] theorem charge₁_zero (x) : A.charge₁ v x 0 = 0 := by simp [charge₁]
@[simp] theorem charge₁_bot (z) : A.charge₁ v ⊥ z = 0 := by simp [charge₁]
@[simp] theorem charge_zero (x) : A.charge S x 0 = 0 := by simp [charge]
@[simp] theorem charge_bot (z) : A.charge S ⊥ z = 0 := by simp [charge]

@[simp] theorem charge_empty (x z) : A.charge ∅ x z = 0 := Finset.sum_empty

theorem charge_score (x c) :
    A.charge S x (A.score c) = Jsum wt A.R S (fun v => A.R v c) (A.χ x) := by
  simp [charge, charge₁,Jsum]

variable [CompleteSpace X] {z : Score X}

theorem charge₁_top (hz : z.L2) : A.charge₁ v ⊤ z = z.trace := by
  simp [charge₁, Solar.J_shift_left, A.vol_point hz]

theorem charge_top (hz : z.L2) :
    A.charge S ⊤ z = (∑ v ∈ S, wt v) * z.trace := by
  simp only [charge,A.charge₁_top _ hz, Finset.sum_mul]

theorem deg_le_charge₁ (hz : z.L2) (x) : z.deg x ≤ A.charge₁ v x z := by
  obtain ⟨c,rfl⟩ := A.exists_score hz
  rw [A.deg_score, pair_comm, charge₁, A.point_score]
  exact (A.R v).pair_le_map _ _

theorem charge₁_shift (hz : z.L2) (x) (t) :
    A.charge₁ v x (z.shift t) = A.charge₁ v x z + t * size x := by
  obtain ⟨c,rfl⟩ := A.exists_score hz
  rw [← A.score_shift]
  simp [-score_shift,charge₁,Solar.J_shift_right]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
