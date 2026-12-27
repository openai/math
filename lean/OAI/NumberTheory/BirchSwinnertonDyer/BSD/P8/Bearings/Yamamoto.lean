module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Stick
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# The odd primitive first moment

We identify `L(0,χ)` as minus the first moment (normalized), via a Mellin transform.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Bearings

open Filter Topology Asymptotics

private lemma edge {a : ℕ → ℂ} (ha : a 0 = 0)
    {Y : ℝ → ℂ} (Y0 : Y 0 = 0) (Y1 : Y 1 = 0)
    (d : ∀ y, 0 ≤ y → DifferentiableAt ℝ Y y)
    (series : ∀ y : ℝ, 0 < y → y < 1 → HasSum (fun n => a n * y^n) (Y y))
    {L : ℂ → ℂ} (dx : Differentiable ℂ L)
    (hL : ∀ s, 1 < s.re → HasSum (fun n => a n / (n:ℂ)^s) (L s)) :
    L 0 = 0 := by
  let F (t : ℝ) := Y (Real.exp (-t))
  let M (s : ℂ) := (Complex.Gamma s)⁻¹ * mellin F s
  have fd : Differentiable ℝ F := fun t =>
    (d _ (Real.exp_pos _).le).comp (f := fun t => Real.exp (-t)) t (by fun_prop)
  have md : AnalyticOnNhd ℂ M {s | -1 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    refine (Complex.differentiable_one_div_Gamma _).mul
      (mellin_differentiableAt_of_isBigO_rpow_exp one_pos
        (fd.continuous.locallyIntegrable.locallyIntegrableOn _) ?_ ?_ (show -1 < s.re from hs))
    · simpa [Y0,Function.comp_def] using
        (d 0 le_rfl).isBigO_sub.comp_tendsto Real.tendsto_exp_neg_atTop_nhds_zero
    · have : F 0 = 0 := by simp [F,Y1]
      apply IsBigO.mono _ nhdsWithin_le_nhds
      simpa [this] using (fd 0).isBigO_sub
  have agree (s : ℂ) (hs : 1 < s.re) : L s = M s := by
    have pos : 0 < s.re := one_pos.trans hs
    unfold M
    rw [eq_inv_mul_iff_mul_eq₀ (Complex.Gamma_ne_zero_of_re_pos pos)]
    apply ((hL s hs).mul_left _).unique
    have hf (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) :
        HasSum (fun n => a n * Real.exp (-(n:ℝ) * t)) (F t) := by
      apply (series _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).congr_fun
      intro n; rw [neg_mul, ← mul_neg, Real.exp_nat_mul,Complex.ofReal_pow]
    have summable : Summable (fun n => ‖a n‖ / (n:ℝ) ^ s.re) := by
      refine (hL s hs).summable.norm.congr fun n => ?_
      rcases n.eq_zero_or_pos with rfl|hn
      · simp [ha]
      rw [norm_div,Complex.norm_natCast_cpow_of_pos hn]
    simpa [mul_div_assoc] using hasSum_mellin (a := a) (p := Nat.cast)
      (by rintro (_|n); exact .inl ha; right; positivity) pos hf summable
  have e : L 0 = M 0 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun s _ => dx.analyticAt s) md
    (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
    (z₀ := 2) (by norm_num) (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with s hs using agree s hs)
    (by simp)
  simpa [M] using e

private lemma boundary {a : ℕ → ℂ} (ha : a 0 = 0)
    {Y : ℝ → ℂ} (Y0 : Y 0 = 0)
    (d : ∀ y, 0 ≤ y → DifferentiableAt ℝ Y y)
    (series : ∀ y : ℝ, 0 < y → y < 1 → HasSum (fun n => a n * y^n) (Y y))
    {L : ℂ → ℂ} (dx : Differentiable ℂ L)
    (hL : ∀ s, 1 < s.re → HasSum (fun n => a n / (n:ℂ)^s) (L s)) :
    L 0 = Y 1 := by
  let b (n : ℕ) := if n = 1 then Y 1 else 0
  apply sub_eq_zero.mp
  refine edge (a := fun n => a n - b n) (Y := fun y => Y y - Y 1 * y)
    (L := fun s => L s - Y 1) (by simp [ha,b]) (by simp [Y0]) (by simp)
    (fun y hy => (d y hy).sub (by fun_prop)) ?_ (dx.sub_const _) ?_
  · intro y hp hy
    have e : HasSum (fun n => b n * y^n) (Y 1 * y) := by
      rw [show Y 1 * y = b 1 * y^1 by simp [b]]
      exact hasSum_single 1 (fun _ h => by simp [b,h])
    simpa [sub_mul] using (series y hp hy).sub e
  · intro s hs
    have e : HasSum (fun n => b n / (n:ℂ)^s) (Y 1) := by
      rw [show Y 1 = b 1 / ((1:ℕ):ℂ)^s by simp [b]]
      exact hasSum_single 1 (fun _ h => by simp [b,h])
    simpa [sub_div] using (hL s hs).sub e

open Finset

variable {d : ℕ} [NeZero d]

private def geom (n : ℕ) (y : ℝ) := ∑ i ∈ range n, (y:ℂ)^i

private lemma gn {y} (hy : 0 ≤ y) : geom d y ≠ 0 := by
  have : 0 < ∑ i ∈ range d, y^i := sum_pos' (fun _ _ => pow_nonneg hy _)
    ⟨0,mem_range.mpr (NeZero.pos d),by simp⟩
  simpa [geom] using Complex.ofReal_ne_zero.mpr this.ne'

private def num (χ : DirichletCharacter ℂ d) (y : ℝ) :=
  ∑ a : ZMod d, χ a * geom a.val y

private def Y (χ : DirichletCharacter ℂ d) (y : ℝ) := -(num χ y / geom d y)

variable {χ : DirichletCharacter ℂ d}

private lemma series (h : χ ≠ 1) {y : ℝ} (hy : 0 ≤ y) (hl : y < 1) :
    HasSum (fun n : ℕ => χ n * (y:ℂ)^n) (Y χ y) := by
  let f (n : ℕ) := χ n * (y:ℂ)^n
  let Z := ∑' n, f n
  have s : Summable f := by
    refine (summable_geometric_of_lt_one hy hl).of_norm_bounded (fun n => ?_)
    unfold f
    rw [norm_mul,norm_pow,Complex.norm_of_nonneg hy]
    exact mul_le_of_le_one_left (pow_nonneg hy _) (χ.norm_le_one _)
  have tail : ∑' i, f (i+d) = Z * (y:ℂ)^d := by
    unfold Z f
    rw [← tsum_mul_right]
    exact tsum_congr (fun i => by rw [pow_add,Nat.cast_add,ZMod.natCast_self,add_zero,mul_assoc])
  have head : ∑ i ∈ range d, f i = num χ y * ((y:ℂ)-1) := by
    calc
      _ = ∑ x : ZMod d, χ x * (y:ℂ)^x.val := by
        refine sum_bij' (fun n _ => n) (fun x _ => x.val)
          (fun _ _ => mem_univ _) (fun _ _ => mem_range.mpr (ZMod.val_lt _))
          (fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn))
          (fun _ _ => ZMod.natCast_zmod_val _) (fun n hn => ?_)
        rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]
      _ = (∑ x : ZMod d, χ x * (y:ℂ)^x.val) - ∑ x, χ x := by
        rw [χ.sum_eq_zero_of_ne_one h,sub_zero]
      _ = _ := by
        rw [← sum_sub_distrib,num,sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_assoc,geom,geom_sum_mul,mul_sub,mul_one]
  suffices Y χ y = Z by rw [this]; exact s.hasSum
  have e := s.sum_add_tsum_nat_add d
  rw [tail,head] at e
  change _ = Z at e
  rw [Y, ← neg_div, div_eq_iff (gn hy)]
  apply mul_right_cancel₀ (show (y:ℂ) - 1 ≠ 0 by exact_mod_cast (sub_ne_zero.mpr hl.ne))
  rw [mul_assoc Z,geom,geom_sum_mul]
  linear_combination -e

private lemma value (h : χ ≠ 1) :
    χ.LFunction 0 = -((∑ a : ZMod d, χ a * a.val) / d) := by
  have h0 : χ 0 = 0 := χ.map_zero' (h ∘ χ.level_one')
  have a0 : (fun n : ℕ => χ n) 0 = 0 := by simpa
  have val : Y χ 1 = -((∑ a : ZMod d, χ a * a.val) / d) := by simp [Y,num,geom]
  rw [← val]
  refine boundary a0 ?_ ?_ (fun _ hy h' => series h hy.le h')
    (DirichletCharacter.differentiable_LFunction h) ?_
  · apply (series h le_rfl zero_lt_one).unique
    exact hasSum_zero.congr_fun (by rintro (_|n) <;> simp [h0])
  · intro y hy
    have g n : DifferentiableAt ℝ (geom n) y := by unfold geom; fun_prop
    have u : DifferentiableAt ℝ (num χ) y := by unfold num; fun_prop
    exact (u.div (g d) (gn hy)).neg
  · intro s hs
    rw [χ.LFunction_eq_LSeries hs]
    have e := (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
    rw [LSeriesHasSum] at e
    exact e.congr_fun fun n => by rw [LSeries.term_def₀ a0,Complex.cpow_neg,div_eq_mul_inv]

omit [NeZero d] in
private lemma odd_ne (h : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  exact DirichletCharacter.Odd.not_even _ h (MulChar.one_apply isUnit_one.neg)

theorem first (p : χ.IsPrimitive) (h : χ.Odd) :
    (∑ a : ZMod d, χ a * a.val) ≠ 0 := by
  have prim : χ⁻¹.IsPrimitive := χ.conductor_inv.trans p
  intro z
  have eq : DirichletCharacter.completedLFunction χ 0 = 0 := by
    have n := odd_ne h
    have e := value n
    rwa [χ.LFunction_eq_completed_div_gammaFactor 0 (.inr (n ∘ χ.level_one')),
      h.gammaFactor_def, zero_add, Complex.Gammaℝ_one, div_one, z, zero_div, neg_zero] at e
  apply DirichletCharacter.LFunction_apply_one_ne_zero (inv_ne_one.mpr (odd_ne h))
  have e := prim.completedLFunction_one_sub 0
  rw [sub_zero, inv_inv,eq,mul_zero] at e
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ 1 (.inl one_ne_zero),
    e,zero_div]

private lemma saw (p : χ.IsPrimitive) (h : χ.Odd) :
    (∑ a : (ZMod d)ˣ, χ a * (center a.val : ℂ)) ≠ 0 := by
  have : Fact (1 < d) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨NeZero.ne d,odd_ne h ∘ χ.level_one'⟩⟩
  calc
    _ = ∑ a : ZMod d, (χ a * a.val / d - χ a / 2) := by
      refine sum_of_injOn Units.val Units.val_injective.injOn
        (fun _ _ => mem_univ _) (fun a _ ha => ?_) (fun a _ => ?_)
      · have nu : ¬IsUnit a := fun e => ha ⟨e.unit,mem_univ _,rfl⟩
        rw [χ.map_nonunit nu, zero_mul, zero_div, zero_div, sub_self]
      · rw [center,_root_.ite_eq_right a.ne_zero]; push_cast; ring
    _ ≠ 0 := by
      rw [sum_sub_distrib, ← sum_div, ← sum_div,χ.sum_eq_zero_of_ne_one (odd_ne h),
        zero_div, sub_zero]
      exact div_ne_zero (first p h) (NeZero.ne _)

private lemma pull {S T : Type} [Fintype S] [Fintype T] [Group S] [Group T]
    (f : S →* T) (hf : Function.Surjective f)
    (v : T → ℂ) (ne : ∑ x, v x ≠ 0) : ∑ s, v (f s) ≠ 0 := by
  intro e
  have e' (x) : ∑ s, v (f s * x) = 0 := by
    obtain ⟨u,rfl⟩ := hf x
    rw [← e]
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun _ => by rw [← map_mul];rfl)
  have k : ∑ x, ∑ s, v (f s * x) = 0 := sum_eq_zero fun x _ => e' x
  have h (s) : ∑ x, v (f s * x) = ∑ x, v x := Equiv.sum_comp (Equiv.mulLeft (f s)) v
  rw [sum_comm] at k
  simp_rw [h,sum_const,card_univ,nsmul_eq_mul] at k
  exact mul_ne_zero (NeZero.ne _) ne k

variable {m : ℕ} [NeZero m]

omit [NeZero d] in
private lemma inflate (hd : d ∣ m) (a : (ZMod m)ˣ) :
    column ((m/d:ℕ) : ZMod m) a = center (ZMod.unitsMap hd a).val := by
  let b := (ZMod.unitsMap hd a).val
  let n := m / d
  have nd : d * n = m := Nat.mul_div_cancel' hd
  have bval : b.val = a.val.val % d := by
    show ((ZMod.castHom hd (ZMod d)) a.val).val = _
    nth_rw 1 [← ZMod.natCast_zmod_val a.val]
    rw [map_natCast,ZMod.val_natCast]
  have aval : (a.val * (n : ZMod m)).val = b.val * n := by
    rw [bval]
    nth_rw 1 [← ZMod.natCast_zmod_val a.val]
    rw [← Nat.cast_mul,ZMod.val_natCast]
    rw [← Nat.mul_mod_mul_right,nd]
  have hn : n ≠ 0 := (mul_ne_zero_iff.mp (nd ▸ NeZero.ne m)).2
  have z : a.val * (n : ZMod m) = 0 ↔ b = 0 := by
    rw [← ZMod.val_eq_zero,aval,mul_eq_zero,ZMod.val_eq_zero,or_iff_left hn]
  change center (a.val * (n : ZMod m)) = center b
  rw [center,center,aval,Nat.cast_mul,
    show (m:ℚ)=d * (n:ℚ) by rw [← Nat.cast_mul,nd],
    mul_div_mul_right _ _ (by exact_mod_cast hn)]
  simp only [z]

/-- Every odd character is detected. -/
theorem sees (h : χ.Odd) :
    ∃ j : ZMod d, (∑ a : (ZMod d)ˣ, χ a * (column j a : ℂ)) ≠ 0 := by
  let D := χ.conductor
  have : NeZero D := ⟨χ.conductor_ne_zero⟩
  have hd : D ∣ d := χ.conductor_dvd_level
  let ψ : DirichletCharacter ℂ D := χ.primitiveCharacter
  have comp (x) : ψ (ZMod.unitsMap hd x).val = χ x :=
    (ψ.changeLevel_eq_cast_of_dvd hd x).symm.trans (DFunLike.congr_fun
      χ.changeLevel_primitiveCharacter x.val)
  have odd : ψ.Odd := by
    have e := comp (-1)
    change ψ ((ZMod.castHom hd (ZMod D)) (-1)) = χ (-1) at e
    rw [map_neg,map_one,h] at e
    exact e
  refine ⟨(d/D:ℕ),?_⟩
  simp_rw [inflate hd, ← comp]
  exact pull _ (ZMod.unitsMap_surjective hd) (fun a => ψ a * (center a.val : ℂ))
    (saw χ.primitiveCharacter_isPrimitive odd)

end BSD.P8.Bearings

/-!
# Rank of the phase matrix
-/

namespace BSD.P8.Bearings

variable {m : ℕ} [NeZero m]

lemma center_neg (j : ZMod m) : center (-j) = - center j := by
  rcases eq_or_ne j 0 with rfl|ne
  · simp [center]
  rw [center,center,_root_.ite_eq_right (neg_ne_zero.mpr ne),_root_.ite_eq_right ne,
    ZMod.neg_val,_root_.ite_eq_right ne,Nat.cast_sub (ZMod.val_lt _).le]
  have : (m : ℚ) ≠ 0 := NeZero.ne _
  field_simp
  ring

lemma column_neg (j : ZMod m) (a : (ZMod m)ˣ) :
    column j (-a) = - column j a := by
  rw [column,column,Units.val_neg,neg_mul,center_neg]

open Finset

private def RangeC (m : ℕ) [NeZero m] : Submodule ℂ ((ZMod m)ˣ → ℂ) :=
  Submodule.span ℂ (Set.range (fun (j : ZMod m) a => (column j a : ℂ)))

private lemma has_chr (χ : DirichletCharacter ℂ m) (odd : χ.Odd) :
    (fun a => χ (a⁻¹ : (ZMod m)ˣ)) ∈ RangeC m := by
  obtain ⟨j,hj⟩ := sees odd
  let s := ∑ b : (ZMod m)ˣ, χ b * (column j b : ℂ)
  have ne : s ≠ 0 := hj
  let f (b : (ZMod m)ˣ) := (χ b) • (fun a => (column (b.val*j) a : ℂ))
  have e : (fun a : (ZMod m)ˣ => χ (a⁻¹ : (ZMod m)ˣ)) = s⁻¹ • ∑ b, f b := by
    funext a
    rw [Pi.smul_apply,smul_eq_mul,eq_inv_mul_iff_mul_eq₀ ne,Finset.sum_apply]
    unfold s
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
    change χ b * (column j b : ℂ) * χ (a⁻¹ : (ZMod m)ˣ) =
      χ ((a⁻¹*b : (ZMod m)ˣ).val) * column ((a⁻¹*b).val*j) a
    rw [column,column,← mul_assoc a.val, ← Units.val_mul, mul_inv_cancel_left,
      Units.val_mul,map_mul]
    ac_rfl
  rw [e]
  exact (RangeC m).smul_mem _ ((RangeC m).sum_mem fun b _ =>
    (RangeC m).smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))

private lemma range_odd (f : (ZMod m)ˣ → ℂ) (hf : ∀ x, f (-x) = -f x) :
    f ∈ RangeC m := by
  let c (χ : DirichletCharacter ℂ m) := ∑ b : (ZMod m)ˣ, χ b * f b
  have ce (χ : DirichletCharacter ℂ m) (even : χ.Even) : c χ = 0 := by
    have : c χ = -c χ := by
      unfold c; rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft (-1)) _ _ fun b => ?_
      change χ b * f b = -(χ ((-1*b : (ZMod m)ˣ).val) * f (-1*b))
      rw [Units.val_mul,Units.coe_neg_one,map_mul,even,one_mul,neg_one_mul,hf,mul_neg,neg_neg]
    linear_combination this / 2
  have e : f = (m.totient : ℂ)⁻¹ •
      ∑ χ : DirichletCharacter ℂ m, c χ • (fun a : (ZMod m)ˣ => χ (a⁻¹ : (ZMod m)ˣ)) := by
    funext a
    rw [Pi.smul_apply,smul_eq_mul,eq_inv_mul_iff_mul_eq₀ (by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos _)).ne'),Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,c,sum_mul]
    rw [sum_comm]
    have term (b : (ZMod m)ˣ) (χ : DirichletCharacter ℂ m) :
        χ b * f b * χ (a⁻¹ : (ZMod m)ˣ) = χ (a.val)⁻¹ * χ b * f b := by
      rw [ZMod.inv_coe_unit]; ring
    simp_rw [term, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit]
    simp [Units.val_injective.eq_iff]
  rw [e]
  refine (RangeC m).smul_mem _ ((RangeC m).sum_mem fun χ _ => ?_)
  rcases χ.even_or_odd with even|odd
  · rw [ce χ even,zero_smul]; exact zero_mem _
  exact (RangeC m).smul_mem _ (has_chr χ odd)

theorem realizes (f : (ZMod m)ˣ → ℚ) (hf : ∀ x, f (-x) = -f x) :
    ∃ v : ZMod m → ℚ, ∀ a, ∑ j, v j * column j a = f a := by
  have e := range_odd (fun a => (f a:ℂ)) (by simp [hf])
  rw [RangeC,← Fintype.range_linearCombination] at e
  obtain ⟨v,hv⟩ := e
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1 : ℂ) ≠ 0 from one_ne_zero)
  refine ⟨fun j => p (v j),fun a => ?_⟩
  have eq := congrArg p (congrFun hv a)
  have pr (r : ℚ) : p r = r := by simpa [hp] using map_rat_smul p r (1 : ℂ)
  rw [Fintype.linearCombination_apply,Finset.sum_apply,map_sum,pr] at eq
  rw [← eq]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul,mul_comm (v j), ← Rat.smul_def, map_smul,smul_eq_mul,mul_comm]

private def side (x : (ZMod m)ˣ) := x.val.val < (-x).val.val

private instance (x : (ZMod m)ˣ) : Decidable (side x) := Nat.decLt _ _

private lemma split (hm : 2 < m) (x : (ZMod m)ˣ) :
    side (-x) ↔ ¬ side x := by
  have ne : x.val.val ≠ (-x).val.val := by
    intro e
    have he : x.val = -x.val := (ZMod.val_injective m e).trans (Units.val_neg _)
    have : (2 : ZMod m) = 0 := x.isUnit.mul_left_eq_zero.mp
      (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hm
      ((ZMod.natCast_eq_zero_iff ..).mp (by simpa))
  rw [side, side, neg_neg]
  omega

private lemma half (hm : 2 < m) :
    2 * Fintype.card {a : (ZMod m)ˣ // side a} = m.totient := by
  have e : Fintype.card {a : (ZMod m)ˣ // ¬ side a} =
      Fintype.card {a : (ZMod m)ˣ // side a} := by
    refine Fintype.card_congr ((Equiv.mulLeft (-1)).subtypeEquiv fun a => ?_)
    change ¬ side a ↔ side (-1*a)
    rw [neg_one_mul, split hm]
  rw [Fintype.card_subtype_compl, ZMod.card_units_eq_totient] at e
  omega

private def read (m : ℕ) [NeZero m] :
    (ZMod m → ℚ) →ₗ[ℚ] ({a : (ZMod m)ˣ // side a} → ℚ) :=
  Fintype.linearCombination ℚ (fun j a => column j a.val)

private lemma full (hm : 2 < m) : (read m).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro f
  let F (a : (ZMod m)ˣ) := if h : side a then f ⟨a,h⟩ else 0
  obtain ⟨v,hv⟩ := realizes (fun a => F a - F (-a)) (by simp)
  refine ⟨v,funext fun a => ?_⟩
  rw [read,Fintype.linearCombination_apply,Finset.sum_apply]
  change ∑ j, v j * column j a.val = _
  rw [hv]
  unfold F
  rw [_root_.dite_eq_left a.property,_root_.dite_eq_right (fun h => (split hm _).mp h a.property),sub_zero]

private lemma read_eq (hm : 2 < m) (v : ZMod m → ℚ) :
    read m v = 0 ↔ ∀ a, ∑ j, v j * column j a = 0 := by
  simp only [read,Fintype.linearCombination_apply,funext_iff,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Subtype.forall]
  refine ⟨fun h a => ?_, fun h a _ => h a⟩
  by_cases hs : side a
  · exact h a hs
  · simpa only [column_neg,mul_neg,sum_neg_distrib,neg_eq_zero] using
      h (-a) ((split hm _).mpr hs)

namespace Dial.Reads

variable {q : Nat.Primes} {D : Dial q m} {g : ℕ} {θ : ZMod m → Angle}

theorem rank (h : D.Reads g θ) (pos : 0 < g) :
    2 * Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = m.totient := by
  let f := Fintype.linearCombination ℚ θ
  have k : f.ker = (read m).ker := by
    ext v
    simp only [f, LinearMap.mem_ker, Fintype.linearCombination_apply, h.criterion pos v,
      read_eq D.large]
  have e := f.finrank_range_add_finrank_ker
  rw [k] at e
  have eq := Nat.add_right_cancel (e.trans (read m).finrank_range_add_finrank_ker.symm)
  rw [full D.large, finrank_top, Module.finrank_pi] at eq
  rw [← Fintype.range_linearCombination,eq,half D.large]

omit [NeZero m] in
lemma unique (h : D.Reads g θ) {θ' : ZMod m → Angle} (h' : D.Reads g θ') :
    θ = θ' := by
  funext j
  rcases eq_or_ne j 0 with rfl|ne
  · rw [h.zero,h'.zero]
  rw [← inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0) (θ j),h.reads ne,
    ← h'.reads ne,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

lemma span_le (h : D.Reads g θ) :
    Submodule.span ℚ (Set.range θ) ≤ shore q :=
  Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h.supported j)

end Dial.Reads

lemma list_independent {ι : Type*} (p : ι → Nat.Primes) (hp : Function.Injective p)
    (v : ι → Fin 2 → Angle) (hv : ∀ i j, v i j ∈ shore (p i))
    (hi : ∀ i, LinearIndependent ℚ (v i)) :
    LinearIndependent ℚ (fun a : ι × Fin 2 => v a.1 a.2) := by
  classical
  rw [linearIndependent_iff']
  rintro s n e ⟨i,j⟩ hj
  let w (k) := if (i,k) ∈ s then n (i,k) else 0
  suffices z : ∑ k, w k • v i k = 0 by
    simpa [w,hj] using Fintype.linearIndependent_iff.mp (hi i) w z j
  have mem : ∑ k, w k • v i k ∈ shore (p i) := (shore _).sum_mem (by
    intro k _; exact (shore _).smul_mem _ (hv i k))
  apply (test mem).mpr
  intro σ
  have h := congrArg (order (p i) σ) e
  rw [map_sum, map_zero] at h
  unfold w
  simp only [map_sum,ite_smul,zero_smul, ← sum_filter]
  rw [← h]
  refine sum_of_injOn (fun k => (i,k))
    (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
    (fun _ hk => (mem_filter.mp hk).2) ?_ (fun _ _ => rfl)
  rintro ⟨i',k⟩ hk nk
  have ne : i ≠ i' := by
    rintro rfl; exact nk ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  exact ((mem_shore _ _).mp ((shore _).smul_mem _ (hv i' k))).2 _ (fun t => ne (hp t)) _

omit [NeZero m] in
theorem dial_exists (p : Nat.Primes) (large : 2 < m) (h : m ∣ p.val - 1) :
    Nonempty (Dial p m) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hg
  obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units ℂ p.val
  have k : orderOf (e.symm g) = p.val - 1 := (MulEquiv.orderOf_eq e.symm g).trans hg
  rw [← k] at h
  exact ⟨⟨_,orderOf_pow_orderOf_div (k ▸ (Nat.sub_pos_of_lt p.2.one_lt).ne') h,large⟩⟩

end BSD.P8.Bearings

end OAI.NumberTheory.BirchSwinnertonDyer
