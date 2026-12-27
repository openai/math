module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Spacing

/-!
# Full diagonals in real and imaginary coordinates

One-direction estimate by spectral moment transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open Matrix ProbabilityTheory
open scoped ComplexConjugate

section
variable {I : Type} [Fintype I]

theorem schur {M : Matrix I I ℝ} (hM : M.PosSemidef)
    (hb : ∀ i, ∑ j, |M i j| ≤ 1) : Contractive M := by
  refine ⟨hM,fun x => ?_⟩
  have symm (i j) : M j i = M i j := by simpa using hM.isHermitian.apply i j
  rw [EuclideanSpace.real_norm_sq_eq]
  suffices (∑ i, ∑ j, |M i j| * x i ^ 2) ≤ ∑ i, x i ^ 2 by
    have g (i j) : 2 * (x i * (M i j * x j)) ≤
        |M i j| * x i ^ 2 + |M j i| * x j ^ 2 := by
      rw [symm i j]
      rcases le_total 0 (M i j) with h|h
      · rw [abs_of_nonneg h]
        linarith [mul_nonneg h (sq_nonneg (x i - x j))]
      · rw [abs_of_nonpos h]
        linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i + x j))]
    have t := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => g i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2:ℝ)] at t
    rw [Finset.sum_comm (f := fun i j => |M j i| * x j ^ 2), ← varForm_eq] at t
    linarith
  simp_rw [← Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hb i)
end

private theorem thin {I : Type} [Fintype I] {f : I → ℤ} (hf : Function.Injective f) :
    ∑ i, (((f i : ℤ):ℝ)^2)⁻¹ ≤ 4 := by
  let w (n : ℤ) := ((n:ℝ)^2)⁻¹
  have b (n : ℕ) : ∑ i ∈ Finset.range n, w i ≤ 2 := by
    cases n with
    | zero => simp
    | succ n =>
    rw [Finset.sum_range_succ', show w (0:ℕ) = 0 from by simp [w], add_zero]
    suffices ∑ i ∈ Finset.range n, w (i+1:ℕ) ≤ 2 - 2/(n+1:ℝ) from
      this.trans (sub_le_self _ (by positivity))
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih le_rfl).trans ?_
      unfold w
      push_cast
      field_simp
      linarith
  obtain ⟨c,h⟩ := summable_of_sum_range_le (fun n => by unfold w; positivity) b
  have e : HasSum w (c+c - w 0) :=
    h.of_nat_of_neg (by simpa [w] using h)
  classical
  change ∑ i, w (f i) ≤ _
  rw [← Finset.sum_image hf.injOn]
  refine (e.summable.sum_le_tsum _ (fun i _ => by unfold w; positivity)).trans ?_
  rw [e.tsum_eq, show w 0 = 0 from by simp [w]]
  linarith [le_of_tendsto' h.tendsto_sum_nat b]

variable {I : Type} [Fintype I]
variable (P : Profile) (X : I → Voice)

theorem pairing_smul (a b : I → ℂ) (r s : ℂ) :
    pairing X (r • a) (s • b) = r * conj s * pairing X a b := by
  simp only [pairing_write, map_smul, inner_smul_left, inner_smul_right]
  ring

def ear : Bool → ℂ
  | true => 1
  | false => -Complex.I

theorem Z_smul {q : Pitch} (hq : q.Valid) {u : ℝ} (hu : u ∈ q.range)
    (a : I → ℂ) (r : ℂ) (y : ℝ) :
    Z P q (mix X (r • a)) u y = r * Z P q (mix X a) u y :=
  (Z_linear P X hq hu y).map_smul r a

section
variable (J : ℝ) (q : Pitch)

def dial (i : Band (N J q)) : ℝ :=
  if i.valMinAbs < N J q then Real.sqrt (2/3) else 0

def bend (a : I → ℂ) (i : Tags (N J q)) : I → ℂ :=
  (ear i.2 * dial J q i.1) • a

def angles (i : Tags (N J q)) := pos J q i.1.valMinAbs

def tableVec (a : I → ℂ) := full P X (bend J q a) q (angles J q)

def cov (a : I → ℂ) := S P X (bend J q a) q (angles J q)

theorem dial_mem (i : Band (N J q)) : dial J q i ∈ Icc (0 : ℝ) (Real.sqrt (2/3)) := by
  unfold dial
  split <;> simp <;> positivity

omit [Fintype I] in
theorem bend_bound (a : I → ℂ) (i : Tags (N J q)) (l : I) :
    ‖bend J q a i l‖ ≤ ‖a l‖ := by
  obtain ⟨v,w⟩ := dial_mem J q i.1
  rw [bend, Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg v, show ‖ear i.2‖ = 1 by cases i.2 <;> simp [ear], one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.trans (Real.sqrt_le_iff.mpr (by norm_num)))

theorem dial_offset (i j : Fin (N J q)) :
    dial J q (offset i j) = Real.sqrt (2/3) := by
  rw [dial, val_offset, ite_eq_left (by omega)]
end

variable {P} {J : ℝ} {q : Pitch} (H : Regime P J q)

include H

lemma Regime.band_le (i : Band (N J q)) : |i.valMinAbs| ≤ N J q := by
  have := H.N_ne
  obtain ⟨l,r⟩ := ((ZMod.valMinAbs_spec i _).mp rfl).2
  rw [abs_le]
  constructor <;> omega

lemma Regime.angles_mem (i : Tags (N J q)) :
    angles J q i ∈ q.range :=
  H.pos_mem (H.band_le _)

theorem pack_table (a : I → ℂ) (y : ℝ) (i : Band (N J q)) :
    pack (tableVec P X J q a y) i =
      dial J q i * Z P q (mix X a) (pos J q i.valMinAbs) y := by
  have e (b : Bool) : tableVec P X J q a y (i,b) =
      (ear b * (dial J q i * Z P q (mix X a) (pos J q i.valMinAbs) y)).re := by
    rw [tableVec, full_apply, bend, Z_smul P X H.valid (H.angles_mem _), mul_assoc]
    rfl
  rw [pack,e,e]
  apply Complex.ext <;> simp [ear]

theorem tile_table (a : I → ℂ) (y : ℝ) :
    tile (tableVec P X J q a y) = model P J q y (mix X a) := by
  ext i j : 2
  rw [tile_apply, model, array, of_apply]
  change (Real.sqrt (N J q))⁻¹ • pack _ _ = _
  rw [pack_table X H, dial_offset, val_offset, scale, Complex.real_smul]
  push_cast
  ring

variable {a : I → ℂ} (ha : h X a = 1)
include ha

omit H in
private lemma cov_eq (i j : Band (N J q)) (b c : Bool) :
    cov P X J q a (i,b) (j,c) =
      if c = b then
        dial J q i * dial J q j / 2 *
          overlap P q (pos J q i.valMinAbs) (pos J q j.valMinAbs)
      else 0 := by
  rw [cov,S,of_apply,G,of_apply,bend,bend,pairing_smul,pairing_self,ha]
  cases b <;> cases c <;> simp [ear,angles]

theorem balanced : Balanced (cov P X J q a) := by
  intro i j b
  simp only [cov_eq X ha, _root_.ite_true, dial_offset, val_offset, overlap_diag P H.valid,
    ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3), pos]
  push_cast
  have := H.valid.L_pos
  field_simp
  ring

omit H in
private lemma across (i j : Band (N J q)) (b : Bool) :
    (∑ c, |cov P X J q a (i,b) (j,c)|) ≤
      (1/3) * |overlap P q (pos J q i.valMinAbs) (pos J q j.valMinAbs)| := by
  obtain ⟨v,w⟩ := dial_mem J q i
  obtain ⟨v',w'⟩ := dial_mem J q j
  rw [Finset.sum_eq_single b]
  · rw [cov_eq X ha, ite_eq_left rfl, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    grw [w,w']
    rw [← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  · exact fun _ _ h => by rw [cov_eq X ha, ite_eq_right h, abs_zero]
  · simp

omit ha in
private lemma wall [NeZero (N J q)] (i : Band (N J q)) :
    (∑ j : Band (N J q), |overlap P q (pos J q i.valMinAbs) (pos J q j.valMinAbs)|) < 3 := by
  have inj : Function.Injective (fun j : Band (N J q) => j.valMinAbs) :=
    Function.LeftInverse.injective ZMod.coe_valMinAbs
  let f (j : Band (N J q)) := i.valMinAbs - j.valMinAbs
  have hf : Function.Injective f := fun _ _ h => inj (sub_right_inj.mp h)
  refine lt_of_le_of_lt (Finset.sum_le_sum
    (g := fun j => (if j = i then 2 else (0:ℝ)) + (9/100) * (((f j:ℝ))^2)⁻¹)
    fun j _ => ?_) ?_
  · by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, overlap_diag P H.valid]
      obtain ⟨l,r⟩ := H.pos_mem (H.band_le i)
      have := H.valid.L_pos
      rw [abs_of_nonneg (div_nonneg (by linarith) this.le)]
      exact ((div_le_iff₀ this).mpr r).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right h, zero_add]
      exact H.echo (H.band_le i) (inj.ne (Ne.symm h))
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
    linarith [thin hf]

theorem cov_bound [NeZero (N J q)] : Contractive (cov P X J q a) := by
  apply schur
  · exact (gaussian.realized P I X).positive_shift _ _ q H.valid _ H.angles_mem
  · rintro ⟨i,b⟩
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun j _ => across X ha i j b).trans ?_
    rw [← Finset.mul_sum]
    linarith [wall H i]

omit ha H in
theorem loss_pos (hq : q.Valid) : 0 < loss q := Real.rpow_pos_of_pos hq.D_pos _

omit ha H in
theorem loss_four (hq : q.Valid) : loss q ^ 4 = q.D⁻¹ := by
  rw [loss, ← Real.rpow_mul_natCast hq.D_pos.le,
      show (-1/4:ℝ) * (4:ℕ) = -1 by norm_num, Real.rpow_neg_one]

omit ha H in
theorem loss_le (hq : q.Valid) : loss q ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hq.large]) (by norm_num)

def cardFee (J : ℝ) (k : ℕ) := fee 2 k (8*J) + fee 4 k (8*J)

omit ha H in
theorem cardFee_nonneg (hj : 0 < J) (k : ℕ) : 0 ≤ cardFee J k :=
  add_nonneg (fee_nonneg _ _ (by positivity)) (fee_nonneg _ _ (by positivity))

theorem band_event {k : ℕ} {A t r : ℝ} (hA : ∀ l, ‖a l‖ ≤ A)
    (law : TwinLaw P X A (4*(2*k)) k q t r) :
    Outside (ordinates t r) (cardFee J k * loss q ^ (2*k)) fun y =>
      let M := model P J q y (mix X a)
      |power M / N J q - 1| ≤ loss q ∧ flux M / N J q ≤ 4^4 := by
  have := H.N_ne
  have l := H.N_le.trans H.valid.D_le
  have b : 1/(N J q : ℝ) ≤ (8*J) * loss q ^ 4 := by
    rw [loss_four H.valid, ← div_eq_mul_inv, div_le_div_iff₀ H.N_pos H.valid.D_pos, one_mul]
    exact H.D_le
  have tw : Twin (ordinates t r) (tableVec P X J q a)
      (multivariateGaussian 0 (cov P X J q a)) (4*(2*k)) (1/(N J q : ℝ)^k) :=
    law _ (by simp [Tags,Band]; linarith) _ _
      (fun i j => (bend_bound _ _ _ i j).trans (hA j)) H.angles_mem _ ⟨H.N_pos,l⟩
  refine (tile_event (cov_bound X H ha) (balanced X H ha)
    (loss_pos H.valid) b tw).weaken le_rfl (fun y h => ?_)
  rw [tile_table X H] at h
  exact ⟨h.1,h.2.trans (by linarith [loss_le H.valid])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
