module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Ripple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Height

/-!
First color: the centered weight-one series at parameter zero.
Coloring by lines modulo seven.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Hue

def pigment : Palette where
  ink j := X (off j)
  size j := X_bound _
  low := by
    simp only [Fin.sum_univ_seven,X_test]
    simp +decide
  slope := by
    simp only [Fin.sum_univ_seven,X_test]
    simp +decide
    norm_num [off]

def slot (k : ℤ) (j : Fin 7) : ℤ := 7 * k + off j

def slots : (ℤ × Fin 7) ≃ ℤ where
  toFun i := slot i.1 i.2
  invFun n := ((n+3)/7, ⟨((n+3)%7).toNat, by omega⟩)
  left_inv := by
    rintro ⟨k,j⟩
    unfold slot off
    ext <;> simp only <;> omega
  right_inv := by
    intro n
    unfold slot off
    simp only; omega

lemma X_slot (k : ℤ) (j : Fin 7) : X (slot k j) = pigment.ink j := by
  unfold slot
  push_cast
  rw [show (7:F7) = 0 by decide, zero_mul, zero_add]
  rfl

private lemma sign_slot (k : ℤ) :
    ∑ j, X (slot k j).natAbs = if k = 0 then 2 else 0 := by
  split_ifs with h
  · subst k
    simp only [Fin.sum_univ_seven, X_test]
    simp +decide
    norm_num
  rcases lt_or_gt_of_ne h with hk|hk
  · have hj j : X (slot k j).natAbs = -pigment.ink j := by
      have e : ((slot k j).natAbs:ℤ) = -slot k j := by unfold slot off; omega
      rw [← Int.cast_natCast, e, Int.cast_neg, X_neg, X_slot]
    simp_rw [hj]
    rw [Finset.sum_neg_distrib,pigment.low,neg_zero]
  · have hj j : X (slot k j).natAbs = pigment.ink j := by
      have e : ((slot k j).natAbs:ℤ) = slot k j := by unfold slot off; omega
      rw [← Int.cast_natCast,e,X_slot]
    simp_rw [hj,pigment.low]

def rowPair : (ℤ × ℤ) ≃ RowZ where
  toFun p := ![p.1,p.2]
  invFun u := (u 0, u 1)
  left_inv _ := rfl
  right_inv u := by ext i; fin_cases i <;> rfl

lemma rowPair_zero (p) : rowPair p 0 = p.1 := rfl
lemma rowPair_one (p) : rowPair p 1 = p.2 := rfl

private lemma twin_cell (z v : ℍ) (e : (z:ℂ) = 7 * v) (k : ℤ) (j : Fin 7) :
    Twin (fun l => pigment.ink j * K (pack (rowPair (k,l)) j) 0 z)
      ((-π * Complex.I / 7) *
        (X (slot k j).natAbs + ripple (slot k j).natAbs v)) := by
  have t (l : ℤ) : den (pack (rowPair (k,l)) j) z =
      7 * (slot k j * (v:ℂ) + l) := by
    rw [den, pack_zero, pack_one, rowPair_zero,rowPair_one,e,slot]
    push_cast
    ring
  simp_rw [K_zero_param, t]
  have e' (b : ℂ) : pigment.ink j * (7 * b)⁻¹ = 7⁻¹ * (X (slot k j) / b) := by
    rw [X_slot, mul_inv]
    ring
  rw [div_eq_inv_mul, mul_assoc]
  simp_rw [e']
  exact (twin_int _ _).mul_left _

lemma central_zero (z v : ℍ) (e : (z:ℂ) = 7 * v) :
    central pigment 0 z = (-π * Complex.I / 7) * (2 * theta v) := by
  have h := rowPair.hasSum_iff.mpr (central_sum pigment sound_zero z)
  let row k := if k = (0:ℤ) then (2:ℂ) else 0
  let g k := ∑ j, ripple (slot k j).natAbs v
  have hr : HasSum row 2 := by
    simpa [row] using hasSum_single (f := row) 0 (fun k hk => _root_.ite_eq_right hk)
  have hg : HasSum g (2 * (theta v - 1)) :=
    (slots.hasSum_iff.mpr (sum_ripple_int v)).prod_fiberwise fun _ => hasSum_fintype _
  have hp : HasSum (fun k => (-π * Complex.I / 7) * (row k + g k))
      (central pigment 0 z) := by
    refine h.prod_fiberwise fun k => Twin.hasSum ?_ (h.summable.prod_factor k)
    have t := twin_sum (twin_cell z v e k)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sign_slot] at t
    exact t
  rw [hp.unique ((hr.add hg).mul_left _)]
  ring

def line0 (u : RowZ) : ℂ := if (u 1:F7) = 0 then X (u 0) else 0

lemma line0_bound (u : RowZ) : ‖line0 u‖ ≤ 1 := by
  unfold line0; split
  · exact X_bound _
  · simp

lemma line0_pack (u : RowZ) (j : Fin 7) : line0 (pack u j) = pigment.ink j := by
  have h : ((pack u j 1):F7) = 0 := by
    rw [pack_one]
    push_cast
    rw [show (7:F7) = 0 by decide, zero_mul]
  rw [line0, _root_.ite_eq_left h, pack_zero]
  exact X_slot (u 0) j

private lemma inj : Function.Injective (fun p : RowZ × Fin 7 => pack p.1 p.2) := by
  rintro ⟨u,j⟩ ⟨v,k⟩ e
  change pack u j = pack v k at e
  have h : slots (u 0,j) = slots (v 0,k) := congrFun e 0
  obtain ⟨h₀,rfl⟩ := Prod.mk.inj (slots.injective h)
  have h₁ := congrFun e 1
  rw [pack_one,pack_one] at h₁
  exact Prod.ext (funext (Fin.forall_fin_two.mpr ⟨h₀,by dsimp; omega⟩)) rfl

private lemma cover (u : RowZ) (h : (u 1:F7) = 0) :
    ∃ p : RowZ × Fin 7, pack p.1 p.2 = u := by
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  obtain ⟨⟨k,j⟩,e⟩ := slots.surjective (u 0)
  exact ⟨(![k,l],j), funext (Fin.forall_fin_two.mpr ⟨e,hl.symm⟩)⟩

lemma K_summable_mono {s : ℂ} (hs : s ∈ high) (z : ℍ) {g : RowZ → ℂ}
    (h : ∀ u, ‖g u‖ ≤ 1) :
    Summable (fun u => g u * K u s z) := by
  refine (K_summable z hs).norm.of_norm_bounded (fun u => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h u)

lemma central_high {s : ℂ} (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u => line0 u * K u s z) (central pigment s z) := by
  let f u := line0 u * K u s z
  have hf : Summable f := K_summable_mono hs z line0_bound
  have hp := TwistMoment.listFrom hf.hasSum (fun p : RowZ × Fin 7 => pack p.1 p.2)
    inj (fun u hu => cover u (by by_contra h; exact hu (by simp [f,line0,h])))
    (fun _ => Eq.refl _)
  have hc : HasSum (fun u => centered pigment u s z) (∑' u, f u) :=
    hp.prod_fiberwise fun u => by
      simp only [f,line0_pack]
      exact hasSum_fintype _
  rw [(central_sum pigment (lower hs) z).unique hc]
  exact hf.hasSum

end Hue

section Color

abbrev Color := Option F7

def shade (u : RowZ) : Color → ℂ
  | none => if (u 0 : F7) = 0 then X (u 1) else 0
  | some b => if (u 1 : F7) = (u 0 : F7) * b then X (u 0) else 0

lemma shade_bound (u : RowZ) (r : Color) : ‖shade u r‖ ≤ 1 := by
  cases r <;> rw [shade] <;> split
  all_goals first | exact X_bound _ | simp

lemma shade_real (u : RowZ) (r : Color) : conj (shade u r) = shade u r := by
  cases r <;> rw [shade] <;> split <;> simp [X_apply]

lemma shade_congr {u v : RowZ} (h : ∀ i, (u i : F7) = v i) : shade u = shade v := by
  funext r
  cases r <;> simp [shade, h]

lemma shade_axis (d : ℤ) (r : Color) :
    shade ![0,d] r = if r = none then X d else 0 := by
  cases r <;> simp [shade]

lemma shade_move {g g' : GroupZ} (e : ∀ i j, (g i j : F7) = g' i j) (u : RowZ) :
    shade (move g u) = shade (move g' u) := by
  apply shade_congr
  intro i
  rw [move_eq,move_eq]
  push_cast
  rw [e,e]

/-! ## Simultaneous invariance -/

def dot (u v : RowZ) : ℂ := ∑ r, shade u r * shade v r

private def scale (u v : RowZ) (a : F7) : Prop := ∀ i, (v i : F7) = a * (u i)

private def live (u : RowZ) : Prop := ¬scale u u 0

variable {u v : RowZ} {a : F7}

private lemma scale_move (h : scale u v a) (g : GroupZ) :
    scale (move g u) (move g v) a := by
  intro i
  rw [move_eq,move_eq]
  push_cast
  rw [h 0,h 1]
  ring

private lemma live_move (h : live u) (g : GroupZ) : live (move g u) := by
  intro e
  apply h
  simpa [← unmove] using scale_move e g⁻¹

private lemma live_of {i} (h : (u i : F7) ≠ 0) : live u := by
  intro e
  exact h ((e i).trans (zero_mul _))

private lemma dot_scale (h : dot u v ≠ 0) : live u ∧ ∃ a, scale u v a := by
  obtain ⟨r,-,huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp huv
  cases r with
  | none =>
    rw [shade] at hu hv
    split at hu <;> try contradiction
    rename_i hu₀
    split at hv <;> try contradiction
    rename_i hv₀
    have h₁ : (u 1:F7) ≠ 0 := fun e => hu (by rw [e,map_zero])
    exact ⟨live_of h₁, v 1 / (u 1:F7), Fin.forall_fin_two.mpr
      ⟨by rw [hu₀,hv₀,mul_zero],(div_mul_cancel₀ _ h₁).symm⟩⟩
  | some b =>
    rw [shade] at hu hv
    split at hu <;> try contradiction
    rename_i hu₁
    split at hv <;> try contradiction
    rename_i hv₁
    have h₀ : (u 0:F7) ≠ 0 := fun e => hu (by rw [e,map_zero])
    exact ⟨live_of h₀, v 0 / (u 0:F7), Fin.forall_fin_two.mpr
      ⟨(div_mul_cancel₀ _ h₀).symm,
        by rw [hv₁,hu₁,← mul_assoc (_ / _),div_mul_cancel₀ _ h₀]⟩⟩

private lemma shade_some (h : (u 0:F7) ≠ 0) (b : F7) :
    shade u (some b) = if b = u 1 / (u 0:F7) then X (u 0) else 0 := by
  simp only [shade,eq_div_iff h,mul_comm b,eq_comm]

private lemma X_twice (a : F7) {b : F7} (h : b ≠ 0) : X b * X (a*b) = X a := by
  rw [map_mul,mul_left_comm,← sq,X_sq h,mul_one]

private lemma dot_value (hu : live u) (h : scale u v a) : dot u v = X a := by
  rw [dot,Fintype.sum_option]
  by_cases h₀ : (u 0:F7) = 0
  · have h₁ : (u 1:F7) ≠ 0 := fun e => hu (Fin.forall_fin_two.mpr (by simp [h₀,e]))
    have s (b : F7) : shade u (some b) = 0 := by simp [shade,h₀]
    simp_rw [s,zero_mul]
    rw [Finset.sum_const_zero,add_zero,shade,shade,h 0,h₀,mul_zero,_root_.ite_eq_left rfl,_root_.ite_eq_left rfl,h 1]
    exact X_twice _ h₁
  · rw [shade,_root_.ite_eq_right h₀,zero_mul,zero_add]
    simp only [shade_some h₀, ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,_root_.ite_true]
    rw [shade,h 1,h 0,_root_.ite_eq_left (by field_simp)]
    exact X_twice _ h₀

private lemma dot_move_ne (g : GroupZ) (h : dot u v ≠ 0) :
    dot (move g u) (move g v) = dot u v := by
  obtain ⟨hu,a,ha⟩ := dot_scale h
  rw [dot_value (live_move hu g) (scale_move ha g),dot_value hu ha]

lemma dot_move (g : GroupZ) (u v : RowZ) : dot (move g u) (move g v) = dot u v := by
  by_cases h : dot u v = 0
  · by_cases h' : dot (move g u) (move g v) = 0
    · rw [h',h]
    · simpa [← unmove] using (dot_move_ne g⁻¹ h').symm
  exact dot_move_ne g h

/-! ## Representatives -/

def pass (n : ℤ) : GroupZ := ⟨!![1,n;0,1], by simp [Matrix.det_fin_two]⟩

def flipZ : GroupZ := ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two]⟩

lemma factor_pass (n : ℤ) (z : ℍ) : factor (pass n) z = 1 := by rw [factor_eq]; simp [pass]

lemma act_pass (n : ℤ) (z : ℍ) : pass n • z = (n : ℝ) +ᵥ z := by
  apply UpperHalfPlane.ext
  rw [coe_move,factor_pass]; simp [pass,add_comm]

lemma factor_flip (z : ℍ) : factor flipZ z = -(z : ℂ) := by rw [factor_eq]; simp [flipZ]

lemma coe_flip (z : ℍ) : ((flipZ • z : ℍ) : ℂ) = -1 / z := by
  rw [coe_move,factor_flip]; simp [flipZ, neg_div]

def prism : Color → GroupZ
  | none => flipZ
  | some b => pass b.val

lemma shade_prism (u : RowZ) (r : Color) :
    shade (move (prism r) u) r = line0 u := by
  cases r <;> simp [shade,line0,prism,move_eq,pass,flipZ]

lemma shade_seven (u : RowZ) : shade (move (pass 7) u) = shade u := by
  apply shade_congr
  intro i
  fin_cases i <;> simp [move_eq,pass,show (7:F7)=0 by decide]

def tint : Color → Color := Option.map (32 * ·)

lemma shade_level (u v : RowZ) (h₀ : v 0 = 32 * u 0) (h₁ : v 1 = u 1)
    (r : Color) :
    shade v r = shade u (tint r) := by
  have hx : X 32 = 1 := by rw [show (32 : F7) = 2^5 by decide,map_pow,X_two,one_pow]
  cases r with
  | none =>
    simp [shade,tint,h₀,h₁,show (32:F7) ≠ 0 by decide]
  | some b =>
    change _ = shade u (some (32*b))
    rw [shade,shade,h₀,h₁]
    push_cast
    rw [map_mul,hx,one_mul,mul_assoc,mul_left_comm (32:F7)]

end Color

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
