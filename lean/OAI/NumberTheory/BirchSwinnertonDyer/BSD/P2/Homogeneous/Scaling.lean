module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Thick

/-!
# Upscaling using the finite packing estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open Filter Real
open scoped NNReal Classical Topology

variable {ι : Type} {P : ι → Pencil}

/-- Can turn a sample into a much larger sample by taking j-fold products
and padding, at cumulative extra log fee O(j). -/
def Boost [Finite ι] (P : ι → Pencil) (F : Level) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ A : ℝ, ∀ (e : Term (Marker P)) (d : Grade ι) (b z : ℝ)
    (Y : Finset (Sec P)), 0 < log Y.card → (∀ y ∈ Y, Bill (mark F) e d b z y) →
    ∀ᶠ j : ℕ in atTop, j.Coprime D → ∀ (d' : ι → ℕ) (k' : ℝ≥0), (∀ i, j ≤ d' i) →
      ∃ Z : Finset (Sec P),
        (j : ℝ) ^ power ι * log Y.card ≤ log Z.card ∧
        ∀ y ∈ Z, Bill (mark F) e (j • d + (d',k',0)) (j*(b+A)) (j*z+k'*low e) y

namespace Recipe

private lemma fit {D : ℕ} (hd : 0 < D) {x y : ℝ} (hx : 0 < x) (hy : x < y) (J : ℕ) :
    ∀ᶠ H : ℝ≥0 in atTop, ∃ j ≥ J, j.Coprime D ∧ j*x ≤ (H : ℝ) ∧ (H : ℝ) ≤ j*y := by
  -- choose j=ceil(H/y/D)*D+1
  have yp := hx.trans hy
  have gap : 0 < 1/x - 1/y := sub_pos.mpr ((one_div_lt_one_div yp hx).mpr hy)
  have tt : Tendsto (fun H : ℝ≥0 ↦ (H : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [(tt.atTop_mul_const gap).eventually (eventually_ge_atTop (D+1 : ℝ)),
    (tt.atTop_div_const yp).eventually (eventually_ge_atTop (J : ℝ))] with H h high
  let m := ⌈(H : ℝ)/y/D⌉₊
  have dp : 0 < (D : ℝ) := by positivity
  have lo := (div_le_iff₀ dp).mp (Nat.le_ceil ((H : ℝ)/y/D))
  have hi : m* (D : ℝ) ≤ (H : ℝ)/y+D :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le dp.le).trans
      (by rw [add_mul,one_mul,div_mul_cancel₀ _ dp.ne'])
  refine ⟨m*D+1,(show J ≤ m*D by exact_mod_cast high.trans lo).trans (Nat.le_succ _),
    Nat.Coprime.symm ((Nat.coprime_mul_right_add_right ..).mpr (by simp)), ?_, ?_⟩
  · rw [← le_div_iff₀ hx]
    push_cast
    simp only [mul_sub,← mul_div_assoc,mul_one] at h
    linarith
  · rw [← div_le_iff₀ yp]
    push_cast
    exact lo.trans (le_add_of_nonneg_right zero_le_one)

private lemma cushion {ε : ℝ} (he : 0 < ε) (c : ℝ) (A t u : ℝ) :
    ∀ᶠ K : ℝ≥0 in atTop, ∀ H j : ℝ, 0 ≤ j → j*(K+c) ≤ H → H ≤ j*(K+2*c) →
      H*(t-ε) ≤ j*(K*(t-ε/2)-A) + (H-j*K)*u := by
  let s := t-ε-u
  have tt : Tendsto (fun H : ℝ≥0 ↦ (H : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [(tt.atTop_mul_const (half_pos he)).eventually
    (eventually_ge_atTop (A+2*c*|s|))] with K hk H j hj lo hi
  have gap : (H-j*K)*s ≤ (j*(2*c))*|s| :=
    mul_le_mul_of_nonneg (by linarith) (le_abs_self _) (by nlinarith) (abs_nonneg _)
  unfold s at hk gap
  linarith [mul_le_mul_of_nonneg_left hk hj]

private lemma margin {ℓ ℓ' : ℝ} (h : ℓ < ℓ') (c : ℝ) (n : ℕ) :
    ∀ᶠ K : ℝ≥0 in atTop, ((K : ℝ)+c)^n * ℓ ≤ (K : ℝ)^n * ℓ' := by
  have tt : Tendsto (fun H : ℝ≥0 ↦ (H : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have conv : Tendsto (fun K : ℝ≥0 ↦ (1 + c/K)^n * ℓ) atTop (𝓝 ℓ) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)) |>.add (tt.const_div_atTop c)).pow n).mul_const ℓ
  filter_upwards [conv.eventually (ge_mem_nhds h),tt.eventually (eventually_gt_atTop 0)]
    with K hk kp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (K : ℝ)^n))
  rw [← mul_assoc,← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ kp.ne']

variable [Finite ι] {R : Recipe P} {r : ℝ}

/-- Promote frequent large samples to eventual large samples. -/
theorem full (boost : Boost P R.F) (pos : ∀ i, 0 < R.ρ i) (thick : R.Thick r) : R.Full r := by
  obtain ⟨D,hD,A,boost⟩ := boost
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i ↦ 1/R.ρ i)).bddAbove
  let c := max C 1
  have cp : 0 < c := lt_max_of_lt_right zero_lt_one
  intro ℓ hl hlt ε he
  obtain ⟨ℓ',high,hlt'⟩ := exists_between hlt
  obtain ⟨K,hK,kp,marg,fee,phase,gain⟩ :=
    ((thick ℓ' (hl.trans high) hlt' _ (half_pos he)).and_eventually
      ((eventually_gt_atTop 0).and ((margin high (2*c) (power ι)).and
       ((cushion he c A 0 0).and ((cushion he c 0 1 0).and (cushion he c 0 R.t (low R.e))))))).exists
  obtain ⟨k,⟨kl,kh⟩,Y,hY,bill⟩ := hK
  have kp' : 0 < (K : ℝ) := kp
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (boost _ _ _ _ Y
    ((mul_pos (pow_pos kp' _) (hl.trans high)).trans_le hY) bill)
  filter_upwards [fit hD (add_pos kp' cp) (add_lt_add_right (show c < 2*c by linarith) _) J]
    with H h
  obtain ⟨j,hj,cop,lo,hi⟩ := h
  have jp : 0 ≤ (j : ℝ) := by positivity
  have gap : (j : ℝ)*K ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right cp.le) jp).trans lo
  let u : ℝ≥0 := ⟨(H : ℝ)-j*K,sub_nonneg.mpr gap⟩
  have wide (i : ι) : j+j*R.deg K i ≤ R.deg H i := by
    have one : 1 ≤ c * R.ρ i :=
      (div_le_iff₀ (pos i)).mp ((hC (Set.mem_range_self i)).trans (le_max_left ..))
    have kd : (R.deg K i : ℝ) ≤ K*R.ρ i := Nat.floor_le (mul_nonneg kp'.le (pos i).le)
    refine Nat.le_floor (le_trans ?_ (mul_le_mul_of_nonneg_right lo (pos i).le))
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (add_le_add one kd) jp]
  let d i := R.deg H i - j*R.deg K i
  obtain ⟨Z,hZ,bz⟩ := hJ j hj cop d u (fun i ↦ Nat.le_sub_of_add_le (wide i))
  refine ⟨j*k,⟨?_,(mul_le_mul_of_nonneg_left kh jp).trans gap⟩,Z,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left kl jp)
    simpa using phase _ _ jp lo hi
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (marg.trans hY) (pow_nonneg jp _)).trans hZ)
    rw [← mul_assoc,← mul_pow]
    gcongr
  · have eq : j • (R.deg K,K,k • R.p) + (d,u,0) = (R.deg H,H,((j:ℝ)*k) • R.p) := by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
      · simpa [d] using Nat.add_sub_of_le ((Nat.le_add_left _ _).trans (wide i))
      · change j • K + u = H
        ext
        rw [NNReal.coe_add,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast]
        exact add_sub_cancel ..
      · simp [← smul_smul,Nat.cast_smul_eq_nsmul]
    intro y hy
    rw [← eq]
    exact (bz y hy).mono (by linarith only [fee _ _ jp lo hi])
      (by simpa [show (u : ℝ) = _ - _ from rfl] using gain _ _ jp lo hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Recipe
