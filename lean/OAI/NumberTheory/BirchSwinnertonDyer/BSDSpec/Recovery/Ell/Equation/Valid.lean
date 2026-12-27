module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh

/-!
# Testing minimality of integral models
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation

open BSD FP WeierstrassCurve

variable (w : Coefficients)

private lemma integral : (curve w).IsIntegral ℤ := by
  rw [isIntegral_iff]; exact ⟨model w,rfl⟩

private lemma all_local {W : WeierstrassCurve ℚ} (t : W.IsIntegral ℤ) (p : Nat.Primes) :
    (W.map (algebraMap ℚ ℚ_[p])).IsIntegral ℤ_[p] := by
  obtain ⟨V,rfl⟩ := (isIntegral_iff _ _).mp t
  rw [isIntegral_iff]
  refine ⟨V.baseChange _, ?_⟩
  rw [baseChange, baseChange, baseChange, map_map,map_map]
  congr 1

-- See also `int_of_local` in `Comparator.Elliptic.Fresh`.
private lemma inv_int {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (h : Elliptic.Minimal W) (c : VariableChange ℚ)
    (t : (c • W).IsIntegral ℤ) :
    ∃ n : ℤ, (c.u:ℚ)⁻¹ = n := by
  let x := (c.u:ℚ)⁻¹
  have den : x.den = 1 := by
    by_contra d
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd d
    let p : Nat.Primes := ⟨q,hq⟩
    have : Fact p.val.Prime := ⟨hq⟩
    let i := algebraMap ℚ ℚ_[p]
    obtain ⟨y,hy⟩ := ((Comparator.Elliptic.minimal_iff ℤ_[p] (W.map i)).mp (h p)).2 (c.map i)
      (by rw [map_variableChange]; exact all_local t p)
    have h1 : ‖i x‖ ≤ 1 := by
      rw [show i x = _ from (map_inv₀ i c.u.val).trans hy.symm]
      exact y.prop
    rw [eq_ratCast] at h1
    obtain ⟨u,hu⟩ := PadicInt.isUnit_den x h1
    have hl : ‖u.val‖ < 1 := by
      rw [hu, PadicInt.norm_natCast_lt_one_iff]
      exact dq
    exact (not_le_of_gt hl) (by simp)
  exact ⟨_, ((Rat.den_eq_one_iff x).mp den).symm⟩

private lemma descend {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (t : W.IsIntegral ℤ) (c : VariableChange ℚ)
    (h : Elliptic.Minimal (c • W))
    (hi : ∃ n : ℤ, (c.u:ℚ)⁻¹ = n) : Elliptic.Minimal W := by
  obtain ⟨n,hn⟩ := hi
  intro p
  let i := algebraMap ℚ ℚ_[p]
  let d := c.map i
  have hp : (d • W.map i).IsMinimal ℤ_[p] := by
    rw [map_variableChange]; exact h p
  apply (Comparator.Elliptic.minimal_iff _ (W.map i)).mpr
  refine ⟨all_local t p, fun z hz => ?_⟩
  let R := (algebraMap ℤ_[p] ℚ_[p]).range
  have a := ((Comparator.Elliptic.minimal_iff _ _).mp hp).2 (z*d⁻¹)
    (by rwa [← mul_smul, inv_mul_cancel_right])
  change ((z.u : ℚ_[p])*↑d.u⁻¹)⁻¹ ∈ R at a
  have b : (d.u : ℚ_[p])⁻¹ ∈ R := by
    change (i c.u)⁻¹ ∈ R
    rw [← map_inv₀, hn, map_intCast]; exact ⟨_,map_intCast _ _⟩
  have e := R.mul_mem a b
  rw [Units.val_inv_eq_inv_val, mul_inv, inv_inv, mul_assoc,
    mul_inv_cancel₀ d.u.ne_zero, mul_one] at e
  exact e

public lemma delta : (curve w).Δ = (model w).Δ := by
  rw [curve, baseChange, map_Δ, eq_intCast]

private lemma obstruction [(curve w).IsElliptic] :
    ¬ Elliptic.Minimal (curve w) ↔
    ∃ (m : ℤ), 1 < m.natAbs ∧ m.natAbs ≤ (model w).Δ.natAbs ∧
    ∃ c : VariableChange ℚ, (c.u:ℚ) = m ∧ (c • curve w).IsIntegral ℤ := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Comparator.Elliptic.exists_minimal (curve w)
    obtain ⟨m,hm⟩ := inv_int hc c⁻¹ (by rw [inv_smul_smul]; exact integral w)
    change (↑c.u⁻¹ : ℚ)⁻¹ = _ at hm
    rw [Units.val_inv_eq_inv_val, inv_inv] at hm
    have large : 1 < m.natAbs := by
      have mn : m ≠ 0 := by exact_mod_cast (show (m:ℚ) ≠ 0 from hm ▸ c.u.ne_zero)
      by_contra! sm
      have : m = 1 ∨ m = -1 := by omega
      apply h
      apply descend (integral w) c hc
      exact ⟨m, by rw [hm]; rcases this with h'|h' <;> norm_num [h']⟩
    obtain ⟨V,hV⟩ := Comparator.Elliptic.integral_model _ hc
    refine ⟨m,large,?_,c,hm, (isIntegral_iff _ _).mpr ⟨V,hV.symm⟩⟩
    have hd := variableChange_Δ (c • curve w) c⁻¹
    rw [inv_smul_smul, delta, ← hV, baseChange, map_Δ, eq_intCast] at hd
    change _ = (↑(c.u⁻¹)⁻¹ : ℚ) ^ _ * _ at hd
    rw [inv_inv, hm] at hd
    have dz : ((model w).Δ : ℚ) ≠ 0 := by rw [← delta]; exact (curve w).isUnit_Δ.ne_zero
    apply Nat.le_of_dvd (by exact Int.natAbs_pos.mpr (by exact_mod_cast dz))
    have H : (model w).Δ = m ^ 12 * V.Δ := by exact_mod_cast hd
    rw [H, Int.natAbs_mul, Int.natAbs_pow]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  · rintro ⟨m,large,-,c,hm,hc⟩ h
    obtain ⟨n,hn⟩ := inv_int h c hc
    have mn : (m:ℚ)*(n:ℚ) = 1 := by rw [← hn,← hm,mul_inv_cancel₀ c.u.ne_zero]
    have : IsUnit m := isUnit_iff_dvd_one.mpr ⟨n, by exact_mod_cast mn.symm⟩
    exact large.ne' (Int.isUnit_iff_natAbs_eq.mp this)

private lemma reduce (V : WeierstrassCurve ℤ) :
    ∃ d : VariableChange ℤ, d.u = 1 ∧
      (d • V).a₁ ∈ Set.Ico 0 2 ∧ (d • V).a₂ ∈ Set.Ico 0 3 ∧ (d • V).a₃ ∈ Set.Ico 0 2 := by
  let s := -(V.a₁ / 2)
  let r := -((V.a₂ - s*V.a₁ - s^2) / 3)
  let t := -((V.a₃ + r*V.a₁) / 2)
  refine ⟨⟨1,r,s,t⟩,rfl,?_⟩
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃]
  simp only [inv_one, Units.val_one, one_pow, one_mul, Set.mem_Ico]
  omega

private abbrev Switch := Coefficients × ℚ × ℚ × ℚ × ℚ

private def unit (u : ℚ) : ℚˣ :=
  Units.mk0 (if u = 0 then 1 else u) (by split <;> simp_all)

private def rhs : Switch → WeierstrassCurve ℚ :=
  fun (w,u,r,s,t) => (⟨unit u,r,s,t⟩ : VariableChange ℚ) • curve w

private lemma rhs_eq (c : VariableChange ℚ) :
    c • curve w = rhs (w,c.u,c.r,c.s,c.t) := by
  have : unit c.u = c.u := Units.ext (by simp [unit])
  simp [rhs,this]

private def cook : Coefficients × ℚ × ℚ × ℚ × ℚ → Switch :=
  fun (w,u,i,j,k) =>
    let s := (u*i - (curve w).a₁) / 2
    let r := (u^2*j - (curve w).a₂ + s*(curve w).a₁ + s^2)/3
    (w,u,r,s, (u^3*k-(curve w).a₃-r*(curve w).a₁)/2)

private lemma unique (c : VariableChange ℚ) :
    let V := c • curve w
    cook (w,c.u,V.a₁,V.a₂,V.a₃) = (w,(c.u : ℚ),c.r,c.s,c.t) := by
  dsimp only
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃]
  dsimp only [cook]
  rw [Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ c.u.ne_zero,
    inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ c.u.ne_zero),
    inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ c.u.ne_zero)]
  congr 4 <;> ring

private def check (w : Coefficients) (m : ℤ) :=
  ExLt 2 fun i => ExLt 3 fun j => ExLt 2 fun k =>
    (rhs (cook (w,m,i,j,k))).IsIntegral ℤ

private lemma ck (m : ℤ) (hm : 1 < m.natAbs) :
    (∃ c : VariableChange ℚ, (c.u:ℚ) = m ∧ (c • curve w).IsIntegral ℤ) ↔ check w m := by
  constructor
  · rintro ⟨c,hc,t⟩
    obtain ⟨V,hV⟩ := (isIntegral_iff _ _).mp t
    obtain ⟨d,hd,h1,h2,h3⟩ := reduce V
    let W := d • V
    change 0 ≤ W.a₁ ∧ W.a₁ < 2 at h1
    change 0 ≤ W.a₂ ∧ W.a₂ < 3 at h2
    change 0 ≤ W.a₃ ∧ W.a₃ < 2 at h3
    refine ⟨W.a₁.toNat, by omega, W.a₂.toNat, by omega, W.a₃.toNat, by omega, ?_⟩
    let i := algebraMap ℤ ℚ
    let z := d.map i * c
    have zu : (z.u:ℚ) = m := by
      change i d.u * _ = _
      rw [hd,Units.val_one,map_one,one_mul,hc]
    have zv : z • curve w = W.map i := by
      rw [mul_smul, hV, baseChange, map_variableChange]
    have h := unique w z
    dsimp only at h
    rw [zv] at h
    have cast {x : ℤ} (hx : 0 ≤ x) : (x.toNat:ℚ) = i x := by
      rw [eq_intCast]; exact_mod_cast Int.toNat_of_nonneg hx
    rw [map_a₁,map_a₂,map_a₃] at h
    dsimp only
    rw [cast h1.1,cast h2.1,cast h3.1, ← zu,h,← rhs_eq,zv,isIntegral_iff]
    exact ⟨W,rfl⟩
  · rintro ⟨i,-,j,-,k,-,t⟩
    let b := (cook (w,m,i,j,k)).2.2
    refine ⟨⟨Units.mk0 m (by exact_mod_cast (show m ≠ 0 by omega)),b.1,b.2.1,b.2.2⟩,rfl,?_⟩
    rw [rhs_eq]
    exact t

private lemma criterion :
    Valid w ↔ (model w).Δ ≠ 0 ∧
      ¬ ExLt ((model w).Δ.natAbs+1) fun m =>
        1 < m ∧ (check w m ∨ check w (-m)) := by
  have ell : (curve w).IsElliptic ↔ (model w).Δ ≠ 0 := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, delta, Int.cast_ne_zero]
  unfold Valid
  rw [← ell]; apply and_congr_right
  intro h
  rw [← not_iff_not, obstruction, not_not]
  constructor
  · rintro ⟨m,hm,hb,t⟩
    refine ⟨m.natAbs,Nat.lt_succ_iff.mpr hb,hm,?_⟩
    have c := (ck w m hm).mp t
    rcases show (m.natAbs:ℤ)=m ∨ -(m.natAbs:ℤ)=m by omega with H|H
    · exact .inl (by rwa [H])
    · exact .inr (by rwa [H])
  · rintro ⟨m,hb,hm,c|c⟩
    · exact ⟨m, by omega, by omega, (ck w _ (by omega)).mpr c⟩
    · exact ⟨-m, by omega, by omega, (ck w _ (by omega)).mpr c⟩

public lemma delta_R : R (fun w => (model w).Δ) := by
  apply F.r
  dsimp only [model, Δ, b₂, b₄, b₆, b₈]
  fun_prop

private def solid (q : ℚ) := q = q.num

private lemma solid_all (W : WeierstrassCurve ℚ) :
    W.IsIntegral ℤ ↔ solid W.a₁ ∧ solid W.a₂ ∧ solid W.a₃ ∧ solid W.a₄ ∧ solid W.a₆ := by
  rw [isIntegral_iff]
  constructor
  · rintro ⟨V,rfl⟩; simp [solid,baseChange,eq_intCast]
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨⟨W.a₁.num,W.a₂.num,W.a₃.num,W.a₄.num,W.a₆.num⟩,?_⟩
    ext
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e

private lemma raw_R : R (fun x => (rhs (cook x)).IsIntegral ℤ) := by
  suffices h : F (fun x => (rhs x).IsIntegral ℤ) by
    apply F.r; refine h.comp (show F cook from ?_)
    change F (fun x => cook x)
    simp only [cook, curve, baseChange, map_a₁, map_a₂, map_a₃, eq_intCast]
    dsimp only [model]
    fun_prop
  have hs : F solid := by unfold solid; fun_prop
  simp only [solid_all, rhs, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, unit, Units.val_mk0,
    curve,baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,eq_intCast]
  dsimp only [model]
  fun_prop

public lemma valid_R : R Valid := by
  let raw x := (rhs (cook x)).IsIntegral ℤ
  have hr : R raw := raw_R
  let disc w := (model w).Δ
  have hd : R disc := delta_R
  apply R.congr (f := fun w => disc w ≠ 0 ∧
      ¬ ExLt ((disc w).natAbs+1) fun m =>
        1 < m ∧ (check w m ∨ check w (-m))) _ (fun w => propext (criterion w).symm)
  have defck w m : check w m =
      (ExLt 2 fun i => ExLt 3 fun j => ExLt 2 fun k => raw (w,m,i,j,k)) := rfl
  simp only [defck]
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
