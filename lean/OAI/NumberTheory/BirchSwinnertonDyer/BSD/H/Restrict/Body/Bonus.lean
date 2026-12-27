module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Clip

/-!
# Excess from augmented submodularity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable (v : V)

/-- Local excess bonus at duration d. -/
def bonus (d : ℝ) (x y : X) : ℝ :=
  vol (A.red v d x ⊓ A.red v d y) - d * size (x ⊓ y)

theorem bonus_nonneg {d} (hd : 0 ≤ d) (x y) : 0 ≤ A.bonus v d x y := by
  rw [bonus, ← A.vol_red v hd]
  exact sub_nonneg.mpr (vol_mono (le_inf
    (A.red_mono v d inf_le_left) (A.red_mono v d inf_le_right)))

theorem bonus_comm (d x y) : A.bonus v d x y = A.bonus v d y x := by
  rw [bonus, bonus, inf_comm,inf_comm x y]

theorem excess (S : Finset V) (d : V → ℝ)
    (hd : ∀ v ∈ S, 0 ≤ d v) (x y) :
    A.cost (x ⊓ y) + A.cost (x ⊔ y) +
      ↑(∑ v ∈ S, wt v * A.bonus v (d v) x y)
    ≤ A.cost x + A.cost y := by
  let z := fun v => A.red v (d v) y
  have sp := A.ar.aug_submod S z (A.χ x) (A.χ y)
  rw [← A.χ_inf, ← A.χ_sup] at sp
  let q (u) := Jsum wt A.R S z (A.χ u)

  have eq : ∑ v ∈ S, wt v * A.bonus v (d v) x y =
      q x + q y - (q (x ⊓ y) + q (x ⊔ y)) := by
    simp only [q, Jsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← mul_add, ← mul_sub]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h := hd v hv
    simp only [bonus, z, A.J_χ v h (A.red_nonneg v _ _) (A.red_le v h _)]
    rw [inf_idem, inf_eq_left.mpr (A.red_mono v _ inf_le_right),
      inf_eq_right.mpr (A.red_mono v _ le_sup_right),A.vol_red v h (x ⊓ y)]
    ring
  unfold aug at sp
  rw [add_add_add_comm, add_add_add_comm (A.h (A.χ x)), ← WithTop.coe_add,
    ← WithTop.coe_add, ← neg_add, ← neg_add] at sp
  apply (WithTop.add_le_add_iff_right
    (WithTop.coe_ne_top (a := -(q x + q y)))).mp
  rw [eq, add_assoc, ← WithTop.coe_add, show ∀ a b : ℝ, a - b + -a = -b from by intros; ring]
  exact sp

theorem excess_of (S : Finset V) (b : V → ℝ) (x y)
    (hb : ∀ v ∈ S, ∃ d : ℝ, 0 ≤ d ∧ b v ≤ A.bonus v d x y) :
    A.cost (x ⊓ y) + A.cost (x ⊔ y) + ↑(∑ v ∈ S, wt v * b v) ≤
      A.cost x + A.cost y := by
  choose! d h hd using hb
  apply le_trans _ (A.excess S d h x y)
  exact add_le_add le_rfl (WithTop.coe_le_coe.mpr <| Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (hd v hv) (A.ar.wt_pos _).le)

variable [CompleteSpace X] {d : ℝ} {g : Score X}

/-- Read the bonus through a third score on [0,d]. -/
theorem bonus_lower (hd : 0 ≤ d) (hg₀ : 0 ≤ g) (hg₁ : g ≤ Score.const d) (x y) :
    g.deg y - d * size (x ⊓ y) - gap (A.spec v g) (A.red v d x) ≤
      A.bonus v d x y := by
  have hg : g.L2 := Score.Bounded.l2 ⟨_,_,hg₀,hg₁⟩
  have h := A.deg_le_charge₁ v hg y
  rw [A.charge₁_vol v hd hg₀ hg₁, inf_comm] at h
  have k := gap_inf_le (A.spec v g) (A.red v d x) (A.red v d y)
  rw [gap_inf] at k
  have l := (vol_mono inf_le_right :
    vol ((A.spec v g ⊓ A.red v d y) ⊓ (A.red v d x ⊓ A.red v d y)) ≤ _)
  unfold bonus
  linarith only [h,k,l]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
