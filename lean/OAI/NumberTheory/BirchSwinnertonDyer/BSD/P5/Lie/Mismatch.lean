module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LC.LCDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Ruling out Archimedean mismatch

Two sector actions: one via evaluation of prefixes; the other from
scalar actions. Choose a multiple of a unit sharply peaking
at each place of a level in turn. Low price for its powers on the
contracting sectors forces orthogonality, hence agreement of the
two actions. We allow for square-zero error between the affordable
interpolated operators and the exact scalars.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open TopologicalSpace Ops _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
local notation "Ω" => AlgebraicClosure ℚ
local notation "ZFn" => LocallyConstant ArchSector

variable {p : Nat.Primes} {O : Ops p} {s : Log.Shape}

/-- Comparing two sector actions (possibly nonunital: unit as projector). -/
public structure SectorLink (O : Ops p)
    (day : ZFn ℝ →ₙₐ[ℝ] Matrix s s O.R)
    (theta : ZFn ℂ →ₙₐ[ℝ] Matrix s s O.R) : Prop where
  unit : day 1 = theta 1
  fit (φ) : O.Fit (theta φ)
  shifts : ∃ ε : ℝ, 0 < ε ∧
    ∀ (U : Clopens ArchSector) (η : Ω), IsIntegral ℤ η → η ≠ 0 →
      (∀ γ : ArchSector, γ ∈ U → ‖γ.emb η‖ ≤ ε) →
    ∃ a : ℕ → Matrix s s O.R,
      (∀ m φ, Commute (a m) (theta φ)) ∧
      (∀ m φ, Commute (a m) (day φ)) ∧
      (∀ m, (a m - theta (ArchSector.eval (η ^ (m+1)))) ^ 2 = 0) ∧
      O.Tame pc (fun m => day (LC.indicator U 1) * a m)

open NumberField P2 ArchSector

private theorem peaking (K : Type*) [Field K] [NumberField K] (v : InfinitePlace K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η : K, IsIntegral ℤ η ∧ (∀ w : InfinitePlace K, w ≠ v → w η ≤ ε) ∧ 2 ≤ v η := by
  classical
  obtain ⟨u,hu⟩ := Units.dirichletUnitTheorem.exists_unit K v
  have uv : 1 ≤ v u := by
    apply (Real.log_nonneg_iff (Units.pos_at_place ..)).mp
    by_contra! hv
    have h (w : InfinitePlace K) : (w.mult : ℝ) * Real.log (w u) < 0 := by
      refine mul_neg_of_pos_of_neg (Nat.cast_pos.mpr InfinitePlace.mult_pos) ?_
      rcases eq_or_ne w v with rfl|hw
      · exact hv
      · exact hu w hw
    exact (Units.sum_mult_mul_log u).not_lt (Finset.sum_neg (fun w _ => h w) ⟨v,by simp⟩)
  have low : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ w : InfinitePlace K, w ≠ v → (w u)^n ≤ ε/2 := by
    apply Filter.eventually_all.mpr; intro w
    rcases eq_or_ne w v with rfl|hw
    · simp
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (Units.pos_at_place u w).le
      ((Real.log_neg_iff (Units.pos_at_place u w)).mp (hu w hw))).eventually
      (ge_mem_nhds (half_pos he))] with n hn using fun _ => hn
  obtain ⟨n,hn⟩ := low.exists
  refine ⟨((2 : ℕ) : K) * (u : K) ^ n, ?_, fun w hw => ?_, ?_⟩
  · exact (isIntegral_natCast (R := ℤ) ..).mul (u.val.2.pow _)
  · rw [map_mul, map_pow, InfinitePlace.map_natCast, Nat.cast_ofNat]
    linarith [hn w hw]
  · rw [map_mul, map_pow, InfinitePlace.map_natCast, Nat.cast_ofNat]
    linarith [one_le_pow₀ uv (n := n)]

private theorem split_peak {F : Level} (hi : Common.iQbar ∈ F.toIntermediateField)
    (v : InfinitePlace F) {ε} (he : 0 < ε) :
    ∃ (η : Ω) (z : ℂ), IsIntegral ℤ η ∧ η ≠ 0 ∧
      (∀ γ ∉ LC.fiber (place F) v, ‖γ.emb η‖ ≤ ε) ∧
      (∀ γ ∈ LC.fiber (place F) v, γ.emb η = z) ∧
      2 ≤ ‖z‖ := by
  obtain ⟨η,h,h',hv⟩ := peaking F v he
  have hz : 2 ≤ ‖(extend v).emb η‖ := by
    rw [← place_apply, place_extend]; exact hv
  refine ⟨η,(extend v).emb η,h.map F.toIntermediateField.val,fun e => ?_,
    fun γ hg => h' _ hg, fun γ hg => ?_, hz⟩
  · rw [e, map_zero, norm_zero] at hz; norm_num at hz
  · exact emb_eq_of_place hi ((LC.mem_fiber.mp hg).trans (place_extend _).symm) η.prop

variable
  {day : ZFn ℝ →ₙₐ[ℝ] Matrix s s O.R}
  {theta : ZFn ℂ →ₙₐ[ℝ] Matrix s s O.R}

/-- Invert the eigenvalue on the tested piece, allowing the square-zero error. -/
private theorem invert_eigen
    (a : Matrix s s O.R) (φ e q : ZFn ℂ)
    (h : (a - theta φ)^2 = 0)
    (hc : Commute a (theta φ))
    (he : q * φ = e) (hq : q * e = q) :
    theta e = theta q * a + theta q * a - theta q * (theta q * (a * a)) := by
  have hk : theta φ * theta φ = theta φ * a + theta φ * a - a * a := by
    rw [sq, sub_mul, mul_sub, mul_sub, hc.eq] at h
    apply sub_eq_zero.mp
    rw [← h]; abel
  have hr : theta e = theta q * (theta q * (theta φ * theta φ)) := by
    simp only [← map_mul, ← mul_assoc]
    rw [mul_assoc q q φ, he, hq, he]
  have hm : theta q * (theta q * (theta φ * a)) = theta q * a := by
    rw [← mul_assoc _ _ a, ← map_mul,he, ← mul_assoc, ← map_mul,hq]
  rw [hr,hk,mul_sub,mul_add,mul_sub,mul_add,hm]

variable [O.Laws] [O.Complete]

private theorem decay_eigen (hθ : ∀ φ, O.Fit (theta φ))
    (u : Clopens ArchSector) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    O.Fades (fun m => theta (LC.indicator u (z^(m+1))⁻¹)) := by
  let a := fun m : ℕ => (z^(m+1))⁻¹
  let w := fun m : ℕ => -(Real.log ‖z‖ * m)
  have hr (m) : ‖a m‖ ≤ Real.exp (w m) := by
    simp only [a,norm_inv,norm_pow,w,Real.exp_neg]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact (inv_le_inv₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mpr
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have b (x : ℂ) (r : ℕ → ℝ) (h : ∀ m, |r m| ≤ ‖a m‖) :
      O.Weight pc w (fun m => r m • theta (LC.indicator u x)) :=
    (((hθ _).tame pc).smul (v := w) (fun m => (h m).trans (hr m))).of_le
      (fun _ => (add_zero _).le)
  refine ⟨Real.log ‖z‖, Real.log_pos (by linarith), ?_⟩
  refine ((b 1 _ fun m => Complex.abs_re_le_norm (a m)).add
    (b Complex.I _ fun m => Complex.abs_im_le_norm (a m))).congr fun m => ?_
  rw [← map_smul, ← map_smul, ← map_add, ← LC.indicator_smul,
    ← LC.indicator_smul, ← LC.indicator_add, Complex.real_smul, Complex.real_smul,
    mul_one, Complex.re_add_im]

private theorem mismatch (h : SectorLink O day theta)
    {F : Level} (hi : Common.iQbar ∈ F.toIntermediateField) (v : InfinitePlace F) :
    theta (LC.indicator (LC.fiber (place F) v) 1) *
      day (LC.indicator (LC.fiber (place F) v)ᶜ 1) = 0 := by
  obtain ⟨ε,he,g⟩ := h.shifts
  obtain ⟨η,z,het,hne,hη,hz,hz2⟩ := split_peak hi v he
  let U := LC.fiber (place F) v
  obtain ⟨a,hc,hd,hq,ht⟩ := g Uᶜ η het hne hη
  let e := LC.indicator Uᶜ (1 : ℝ)
  change theta (LC.indicator U 1) * day e = 0
  have ee : e * e = e := by rw [LC.indicator_mul_indicator, inf_idem, mul_one]
  have ya : O.Tame pc (fun m => a m * day e) := ht.congr fun _ => (hd _ _).eq.symm
  have yaa : O.Tame pc (fun m => a m * (a m * day e)) := by
    refine (ya.tmul ya).congr fun m => ?_
    rw [(hd m e).symm.mul_mul_mul_comm, ← map_mul, ee, mul_assoc]
  have bt := decay_eigen h.fit U hz2
  have ba := bt.mul_tame ya
  refine Decay.const_eq_zero <| ((ba.add ba).sub
    (bt.mul_tame (bt.tame.tmul yaa))).congr fun m => ?_
  symm
  rw [invert_eigen _ _ _ (LC.indicator U (z^(m+1))⁻¹) (hq m) (hc m _)]
  · simp only [sub_mul, add_mul, mul_assoc]
  · apply LocallyConstant.ext
    intro γ
    rw [LocallyConstant.mul_apply]
    by_cases hγ : γ ∈ U
    · rw [LC.indicator_of_mem hγ, LC.indicator_of_mem hγ, eval_apply, map_pow, hz γ hγ]
      exact inv_mul_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp (by linarith : 0 < ‖z‖)))
    · rw [LC.indicator_of_notMem hγ, LC.indicator_of_notMem hγ, zero_mul]
  · rw [LC.indicator_mul_indicator, inf_idem, mul_one]

/-- Real sector actions agree. -/
public theorem SectorLink.agree (h : SectorLink O day theta) (φ : ZFn ℝ) :
    theta (φ.map Complex.ofReal) = day φ := by
  obtain ⟨F,hi,hf⟩ :=
    ((eventually_mem Common.iQbar).and (eventually_factors φ)).exists
  have sum : ∑ v, LC.indicator (LC.fiber (place F) v) 1 = (1 : ZFn ℂ) := by
    classical
    apply LocallyConstant.ext
    intro γ
    simp [LC.sum_apply, LC.indicator_apply]
  have tr : theta 1 * day φ = day φ := by rw [← h.unit, ← map_mul, one_mul]
  have tl : theta 1 * theta (φ.map Complex.ofReal) = theta (φ.map Complex.ofReal) := by
    rw [← map_mul, one_mul]
  rw [← tl, ← tr, ← sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  let U := LC.fiber (place F) v
  let c := φ (extend v)
  have hc (γ) (hγ : γ ∈ U) : φ γ = c :=
    hf _ _ ((LC.mem_fiber.mp hγ).trans (place_extend _).symm)
  have l : LC.indicator U 1 * φ.map Complex.ofReal =
      LC.indicator U 1 * (c • 1) := by
    classical
    ext γ : 1; by_cases hγ : γ ∈ U
    · simp [LC.indicator_apply,hγ,hc γ hγ]
    · simp [LC.indicator_apply,hγ]
  have r : LC.indicator Uᶜ 1 * (φ - c • 1) = φ - c • 1 := by
    ext γ
    rw [LocallyConstant.mul_apply]
    by_cases hγ : γ ∈ Uᶜ
    · rw [LC.indicator_of_mem hγ, one_mul]
    · change _ * (φ γ - c * 1) = φ γ - c * 1
      simp [hc γ (not_not.mp hγ)]
  rw [← map_mul,l,map_mul,map_smul,← h.unit,← map_smul]
  symm; rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← r, map_mul, ← mul_assoc, mismatch h hi v, zero_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
