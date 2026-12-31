module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoCrate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Unit pricing for the compact background

Unit scales, matrix perturbation costs, negativity of determinant.
We work with compact matrices sufficiently close to the exact compact
background to be indistinguishable in residue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable {p : ℝ}

section

variable [Zoom]

theorem space_tube {x : KV 4} (hx : x ∈ kTube) : Price 0 (space x) := by
  have hr : krad (space x) ≤ 1 := by
    simpa only [← sq_le_sq₀ (krad_nonneg _) zero_le_one, one_pow, krad_sq] using
      (show space x ⬝ᵥ space x ≤ 1 from hx)
  have hw := KSph.price_iff.mp (KSph.price_zero (KSph.toSph (space x)))
  simpa only [add_zero, KSph.krad_smul_toSph] using
    (Price.one.of_le (krad_nonneg _) hr).smul hw

theorem shell_full : shell 0 1 = kTube := by
  ext x
  change 0 ≤ _ ∧ _ ↔ space x ⬝ᵥ space x ≤ 1
  rw [and_iff_right (krad_nonneg _), ← sq_le_sq₀ (krad_nonneg _) zero_le_one, one_pow, krad_sq]

theorem factor {v : KV 3} (hv : Price 0 v) : ExactPrice 0 (KSph.factor v) := by
  have after {a : K} (ha : Price 0 a) (h : 1 ≤ a) : ExactPrice 0 a :=
    ⟨ha, ExactPrice.one.low.of_abs_le (by simpa only [abs_one] using h.trans (le_abs_self _))⟩
  have hd : Price 0 (v ⬝ᵥ v) :=
    Price.sum (fun i _ => (hv i).unit_mul (hv i))
  simpa only [sub_self] using!
    (after (Price.ofNat 2) one_le_two).div (after (Price.one.add hd)
      (le_add_of_nonneg_right (by rw [← krad_sq]; exact sq_nonneg _)))

theorem kBg_det (x : KV 4) :
    (kBg x).det = -((KSph.factor (space x) ^ 2)^3) := by
  simp [kBg, Fin.prod_univ_succ, pow_succ, mul_assoc]

/-- Fixed-point near-background condition. The condition on the point is just
spatial price zero (in particular, works through the wall). -/
structure Near (x : KV 4) (m : KMat 4 4) : Prop where
  space_price : Price 0 (space x)
  high : High 0 (m - kBg x)

variable {x : KV 4} {m n : KMat 4 4}

theorem near_kBg (hx : Price 0 (space x)) : Near x (kBg x) :=
  ⟨hx, by rw [sub_self]; exact High.zero⟩

theorem Near.via (h : Near x m) (d : High 0 (n-m)) : Near x n :=
  ⟨h.space_price, d.sub_trans h.high⟩

theorem kBg_crate (hx : Price 0 (space x)) : Crate (kBg x) := by
  have hv := (factor hx).pow 2
  rw [mul_zero] at hv
  constructor
  · intro i j
    rw [kBg, Matrix.diagonal_apply]
    split_ifs
    · exact Price.one.neg
    · exact hv.price
    · exact Price.zero
  · rw [kBg_det]
    simpa only [mul_zero] using (hv.pow 3).neg

theorem Near.crate (h : Near x m) : Crate m :=
  (kBg_crate h.space_price).via h.high

theorem Near.inv_high (h : Near x m) : High 0 (m⁻¹ - (kBg x)⁻¹) :=
  (kBg_crate h.space_price).inv_via h.high

theorem Near.det_neg (h : Near x m) : m.det < 0 := by
  refine (kBg_crate h.space_price).neg_via ?_ h.high
  rw [kBg_det]
  exact neg_neg_of_pos (pow_pos (sq_pos_of_ne_zero (factor h.space_price).ne_zero) _)

/-! ## Cylindrical screens -/

private theorem conormal_aux (hx : krad (space x) ≠ 0) :
    conormal x = ktx 0 (-(KSph.toSph (space x)).1) := by
  rw [conormal, neg_smul]
  have e := congrArg ((krad (space x))⁻¹ • ·) (KSph.krad_smul_toSph (space x))
  rw [inv_smul_smul₀ hx] at e
  rw [e]

theorem conormal_price (x : KV 4) : Price 0 (conormal x) := by
  by_cases hx : krad (space x) = 0
  · rw [conormal, hx, inv_zero, neg_zero, zero_smul, ktx_zero_zero]
    exact Price.zero
  rw [conormal_aux hx]
  exact Price.zero.ktx (KSph.price_iff.mp (KSph.price_zero _)).neg

theorem Near.screen (h : Near x m) (hx : krad (space x) ≠ 0) :
    ExactPrice 0 (conormal x ⬝ᵥ (m⁻¹ *ᵥ conormal x)) ∧
      0 < conormal x ⬝ᵥ (m⁻¹ *ᵥ conormal x) := by
  let f := KSph.factor (space x)
  have hp : ExactPrice 0 f := factor h.space_price
  have hs : conormal x ⬝ᵥ conormal x = 1 := by
    rw [conormal_aux hx, ktx_dotProduct, zero_mul, zero_add, neg_dotProduct,
      dotProduct_neg, neg_neg]
    exact (KSph.toSph _).property
  have e₀ : kBg x *ᵥ conormal x = (f^2) • conormal x := by
    rw [kBg, conormal]
    ext i
    cases i using Fin.cases <;> simp [Matrix.mulVec_diagonal, f]
  have e : (kBg x)⁻¹ *ᵥ conormal x = (f^2)⁻¹ • conormal x := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hp.ne_zero), ← Matrix.mulVec_smul, ← e₀,
      Matrix.mulVec_mulVec, (kBg_crate h.space_price).inv_mul, Matrix.one_mulVec]
  have hd : High 0 (conormal x ⬝ᵥ (m⁻¹ *ᵥ conormal x) - (f^2)⁻¹) := by
    have eb : conormal x ⬝ᵥ ((kBg x)⁻¹ *ᵥ conormal x) = (f^2)⁻¹ := by
      rw [e, dotProduct_smul, hs, smul_eq_mul, mul_one]
    rw [← eb, ← dotProduct_sub, ← Matrix.sub_mulVec]
    obtain ⟨q, hq, d⟩ := h.inv_high
    have hmv := d.mulVec (conormal_price x)
    rw [add_zero] at hmv
    exact ⟨q, hq, Price.sum (fun i _ => (conormal_price x i).unit_mul (hmv i))⟩
  have ht : ExactPrice 0 ((f^2)⁻¹) := by
    simpa only [mul_zero, neg_zero] using (hp.pow 2).inv
  exact ⟨ht.via hd, ht.low.pos_via (inv_pos.mpr (sq_pos_of_ne_zero hp.ne_zero)) hd⟩

/-! ## Wall -/

theorem tang_det (v : KS2) : (Collar.tang 0 v.1).det = -1 := by
  have e : Collar.tang 0 v.1 = 1 + (-2 : K) • Matrix.vecMulVec v.1 v.1 := by
    simp [Collar.tang, Collar.proj, Collar.nn, Collar.co, two_smul K]
    abel
  rw [e, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, v.property, smul_eq_mul]
  norm_num

theorem proj_price (v : KS2) : Price 0 (Collar.proj v.1) := by
  have hv := KSph.price_iff.mp (KSph.price_zero v)
  have hn : Price 0 (Collar.nn v.1) := fun i j => (hv i).unit_mul (hv j)
  exact Price.one.sub hn

theorem tang_crate (v : KS2) : Crate (Collar.tang 0 v.1) := by
  have hv := KSph.price_iff.mp (KSph.price_zero v)
  have hn : Price 0 (Collar.nn v.1) := fun i j => (hv i).unit_mul (hv j)
  constructor
  · simpa [Collar.tang, Collar.co] using hn.neg.add (proj_price v)
  · rw [tang_det]; exact ExactPrice.one.neg

theorem spin_price {v w : KV 3} (hv : Price p v) (hw : Price 0 w) :
    Price p (Collar.spin v w) := by
  intro i
  rw [Collar.spin]
  split_ifs <;> exact ((hv _).mul_at_unit (hw _)).sub ((hv _).mul_at_unit (hw _))

end

/-! ## Speed -/

variable [Request] [Design] [Block] [Loom]
variable {σ : Speed} {x : KV 4}

theorem co_price (h : Price p σ) (hx : Price 0 (space x)) :
    Price p (co σ x - 1) := by
  have hd := Speed.price_iff.mp h
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, co, Collar.tilt, Collar.block_succ, Collar.put_succ,
      Price.zero, Ne.symm (Fin.succ_ne_zero _)]
  · exact hd.1
  · exact spin_price hd.2.1 hx _

theorem wCo_price (h : Price p σ) (v : KS2) : Price p (wCo σ v - 1) := by
  have hd := Speed.price_iff.mp h
  have hv := KSph.price_iff.mp (KSph.price_zero v)
  rw [wCo, Collar.wtilt, add_sub_cancel_left]
  exact fun i j => ((hd.1.mul_at_unit (hv i)).sub (spin_price hd.2.1 hv i)).mul_at_unit (hv j)

theorem speed_pos (h : High 0 σ) : 0 < 1 + σ.d0 := by
  obtain ⟨_, hq, hd⟩ := h
  refine ExactPrice.one.low.pos_via one_pos ?_
  rw [add_sub_cancel_left]
  exact (Speed.price_iff.mp hd).1.high hq

theorem co_high (h : High 0 σ) (hx : Price 0 (space x)) : High 0 (co σ x - 1) :=
  let ⟨_, hq, hd⟩ := h
  (co_price hd hx).high hq

theorem wCo_high (h : High 0 σ) (v : KS2) : High 0 (wCo σ v - 1) :=
  let ⟨_, hq, hd⟩ := h
  (wCo_price hd v).high hq

theorem co_crate (h : High 0 σ) (hx : Price 0 (space x)) : Crate (co σ x) :=
  Crate.one.via (co_high h hx)

theorem wCo_crate (h : High 0 σ) (v : KS2) : Crate (wCo σ v) :=
  Crate.one.via (wCo_high h v)

theorem bg_price (h : Price p σ) (hp : 0 ≤ p) (θ : Phase) (hx : Price 0 (space x)) :
    Price p (bgT σ θ x - kBg x) := by
  have d := co_price h hx
  have hk := (kBg_crate hx).price
  have ht : Price p ((co σ x)ᵀ - 1) := by simpa using d.transp
  have hc := Price.one.via (d.mono hp)
  have ha : Price p ((co σ x)ᵀ * kBg x - kBg x) := by
    simpa only [sub_mul, one_mul] using ht.mul_at_unit hk
  simpa only [mul_one] using!
    (hc.transp.unit_mul hk).mul_sub_pair Price.one ha d

theorem bg_near (h : High 0 σ) (θ) (hx : Price 0 (space x)) :
    Near x (bgT σ θ x) :=
  let ⟨_, hq, hd⟩ := h
  ⟨hx, (bg_price hd hq.le θ hx).high hq⟩

theorem unit_bg (h : Price 0 σ) (θ) (hx : Price 0 (space x)) :
    Price 0 (bgT σ θ x) :=
  (kBg_crate hx).price.via (bg_price h le_rfl θ hx)

theorem arc_co {σ : K → Speed} (h : Arc σ) (x) : Arc (fun t => co (σ t) x) := by
  obtain ⟨hd, hΩ, -⟩ := Speed.arc_iff.mp h
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [co, Collar.tilt, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ, Pi.neg_apply]
  · exact (Arc.const _).add hd
  · exact .const _
  · apply Arc.neg
    simp only [Collar.spin]
    split_ifs <;> exact ((hΩ.apply _).mul (.const _)).sub ((hΩ.apply _).mul (.const _))
  · exact .const _

theorem arc_bg {σ : K → Speed} (h : Arc σ) (θ x) :
    Arc (fun t => bgT (σ t) θ x) :=
  have hc := arc_co h x
  have ht : Arc (fun t => (co (σ t) x)ᵀ) := fun i j => hc.entry j i
  (ht.mul (.const (kBg x))).mul hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim
