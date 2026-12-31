module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Joint
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary

/-!
# Sectors of Gaussian charges
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment

private theorem coords {v w p : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : p^2 ≤ v*w) :
    ∃ u z : ℂ, ∀ a b : ℝ, ‖a • u + b • z‖ ^ 2 = a^2*v + 2*(a*b)*p + b^2*w := by
  have : ∃ r s t : ℝ, r^2 = v ∧ r*s = p ∧ s^2+t^2 = w := by
    rcases hv.eq_or_lt with e | pos
    · subst v
      have : p = 0 := by nlinarith
      exact ⟨0, 0, Real.sqrt w, by norm_num, by rw [this, mul_zero],
        by rw [Real.sq_sqrt hw]; ring⟩
    let r := Real.sqrt v
    have pr : 0 < r := Real.sqrt_pos.2 pos
    have rr : r^2 = v := Real.sq_sqrt hv
    refine ⟨r, p/r, Real.sqrt (w - (p/r)^2), rr, mul_div_cancel₀ _ pr.ne', ?_⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr (by
      rw [div_pow, rr, div_le_iff₀ pos]; exact (mul_comm v w) ▸ hp))]
    ring
  obtain ⟨r,s,t,rfl,rfl,rfl⟩ := this
  refine ⟨⟨r,0⟩, ⟨s,t⟩, fun a b => ?_⟩
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] {F : Frame c K}
  {x y : Assignment F} {v w : ℝ}

private noncomputable def mix (x y : Assignment F) (a b : ℝ) : Assignment F :=
  x.scale a + y.scale b

private theorem mix_flag (x y : Assignment F) (a b : ℝ) (X : PureWire c) :
    (mix x y a b).flag X = sector (x.flag X) (y.flag X) a b := by
  rw [sector, Score2.coneAdd_eq, Score2.dilate_eq, Score2.dilate_eq]
  rfl

variable {a b r s : ℝ}

private theorem mix_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    mix x y (a+r) (b+s) = mix x y a b + mix x y r s := by
  apply Assignment.ext; intro X
  rw [flag_add, mix_flag, mix_flag, mix_flag, ← Score2.coneAdd_eq,
    coneAdd_sector _ _ ha hb hr hs]

private theorem mix_scale (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    mix x y (r*a) (r*b) = (mix x y a b).scale r := by
  apply Assignment.ext; intro X
  rw [flag_scale, mix_flag, mix_flag, ← Score2.dilate_eq, dilate_sector _ _ ha hb hr]

private theorem mix_zero_right :
    mix x y a 0 = x.scale a := by
  apply Assignment.ext; intro X
  rw [mix_flag, sector_zero, Score2.dilate_eq, flag_scale]

private theorem scale_one' (x : Assignment F) : x.scale 1 = x :=
  Assignment.ext fun _ => Score2.toScore_injective (Score.scale_one _)

variable [TensorMeasured K]
  (jc : JointCriterion) (h : F.Valid) (hx : x.Gaussian v) (hy : y.Gaussian w)

include jc h hx hy in
private theorem gram :
    ∃ u z : ℂ, ∀ a b : ℝ, ‖a • u + b • z‖ ^ 2 =
      a^2*v + 2*(a*b)*(x.ip y) + b^2*w := by
  apply coords hx.nonneg hy.nonneg
  have d := (hx.joint_one hy jc h c.bit (c.mass_bit)).cross_sq_le
  have dp : 0 < c.bit.duration := c.duration_bit.symm ▸ Real.log_pos (by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos dp 2)
  linear_combination d

include jc h hx hy in
private theorem mix_gaussian (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mix x y a b).Gaussian (a^2*v + 2*(a*b)*(x.ip y) + b^2*w) where
  toCharge := ((hx.regular.scale a).add (hy.regular.scale b)).charge h
  nonneg := by
    obtain ⟨_, _, e⟩ := gram jc h hx hy
    rw [← e]; exact sq_nonneg _
  law X := by
    have e := ((((x.flag X).realizes_fst (y.flag X)).scale ha).add
      (((x.flag X).realizes_snd (y.flag X)).scale hb)).law
    rw [Score.law_pairGrid] at e
    exact e.trans (hx.joint_map hy jc h X a b)

include hx hy in
private theorem mix_d (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (mix x y a b).d (mix x y r s) ^ 2 =
      (a-r)^2*v + 2*((a-r)*(b-s))*(x.ip y) + (b-s)^2*w := by
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [d, div_pow, Real.sq_sqrt p.le, mix_flag, mix_flag,
    dist_sector_sq _ _ ha hb hr hs, ← pairing_self, ← pairing_self]
  simp only [Score2.pairing_eq, hx.pair_diag, hy.pair_diag, Clock.mass_bit,
    Clock.duration_bit, ip]
  field_simp
  ring

include jc h hx hy

private theorem wedge : Nonempty (Wedge x y) := by
  classical
  obtain ⟨u, z, norm⟩ := gram jc h hx hy
  let pt := fun a b : ℝ => a • u + b • z
  let S : Set ℂ := {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ pt a b = p}
  have md {a b r s} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      (mix x y a b).d (mix x y r s) = ‖pt a b - pt r s‖ := by
    rw [← sq_eq_sq₀ (d_nonneg ..) (norm_nonneg _), mix_d hx hy ha hb hr hs, ← norm,
      sub_smul, sub_smul, add_sub_add_comm]
  choose a b ha hb e using fun p (hp : p ∈ S) => hp
  let put (p : ℂ) := if hp : p ∈ S then mix x y (a p hp) (b p hp) else 0
  have eq {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
      put (pt r s) = mix x y r s := by
    have hmem : pt r s ∈ S := ⟨r, s, hr, hs, rfl⟩
    simp only [put, dite_eq_left hmem]
    apply Gaussian.ext_of_d (mix_gaussian jc h hx hy (ha _ _) (hb _ _))
      (mix_gaussian jc h hx hy hr hs) h
    rw [md (ha _ _) (hb _ _) hr hs, e, sub_self, norm_zero]
  have e₀ : pt 0 0 = 0 := by simp [pt]
  have eu : pt 1 0 = u := by simp [pt]
  have ez : pt 0 1 = z := by simp [pt]
  have ea (a b r s) : pt (a+r) (b+s) = pt a b + pt r s := by
    unfold pt; rw [add_smul, add_smul, add_add_add_comm]
  have es (a b t) : pt (t*a) (t*b) = t • pt a b := by simp only [pt, mul_smul, smul_add]
  exact ⟨{
    S := S
    u := u
    v := z
    put := put
    zero_mem := ⟨_, _, le_rfl, le_rfl, e₀⟩
    u_mem := ⟨_, _, zero_le_one, le_rfl, eu⟩
    v_mem := ⟨_, _, le_rfl, zero_le_one, ez⟩
    add_mem := by
      rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨r,s,hr,hs,rfl⟩
      exact ⟨_, _, add_nonneg ha hr, add_nonneg hb hs, ea ..⟩
    smul_mem := by
      rintro t _ ht ⟨a,b,ha,hb,rfl⟩
      exact ⟨_, _, mul_nonneg ht ha, mul_nonneg ht hb, es ..⟩
    span := id
    put_zero := by
      rw [← e₀, eq le_rfl le_rfl, mix_zero_right]
      exact Assignment.ext fun _ => Score2.toScore_injective (Score.scale_zero _)
    put_u := by rw [← eu, eq zero_le_one le_rfl, mix_zero_right, scale_one']
    put_v := by
      rw [← ez, eq le_rfl zero_le_one]
      apply Assignment.ext; intro X
      rw [mix_flag, sector_zero_left, one_dilate]
    put_add := by
      rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨r,s,hr,hs,rfl⟩
      rw [← ea, eq ha hb, eq hr hs, eq (add_nonneg ha hr) (add_nonneg hb hs),
        mix_add ha hb hr hs]
    put_smul := by
      rintro t _ ht ⟨a,b,ha,hb,rfl⟩
      rw [← es, eq ha hb, eq (mul_nonneg ht ha) (mul_nonneg ht hb), mix_scale ha hb ht]
    gaussian := by
      rintro _ ⟨a,b,ha,hb,rfl⟩
      rw [eq ha hb]
      unfold pt; rw [norm]
      exact mix_gaussian jc h hx hy ha hb
    d_put := by
      rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨r,s,hr,hs,rfl⟩
      rw [eq ha hb, eq hr hs]
      exact md ha hb hr hs
  }⟩

private theorem pair_of_joint : PairLaw x y v w where
  ip_left := hx.ip_diag
  ip_right := hy.ip_diag
  dist_sq := hx.distance hy h
  law := hx.joint_map hy jc h
  sub_law X := by
    have e : x.d y ^ 2 = (-1)^2*v + 2*((-1)*1)*(x.ip y) + 1^2*w := by
      rw [d_sq_ip, hx.ip_diag, hy.ip_diag]; ring
    rw [e, ← hx.joint_map hy jc h X (-1) 1]
    congr 1
    funext; ring
  add := by
    simpa only [mix, scale_one', one_pow, one_mul, mul_one] using
      mix_gaussian jc h hx hy zero_le_one zero_le_one
  scale_left a ha := by
    simpa [mix_zero_right] using mix_gaussian jc h hx hy ha (le_refl 0)
  wedge := wedge jc h hx hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment

public theorem OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.pair_proof (jc : JointCriterion) : PairAPI where
  pair h _ _ _ _ hx hy := Assignment.pair_of_joint jc h hx hy
