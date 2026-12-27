module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Tariffs for leg sweeps

A fixed toll per unit sweep depth covers interpolation costs; in addition
the slope charge covers the final Taylor rewrite at the requested center,
with its full possible negative shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open P2 Pole

/-- Factorial denominator pole. -/
def denom (m : ℕ) := (growth (m.factorial : ℕ))⁻

def baseToll (m : ℕ) := (m+1 : ℝ) • H + denom m

def toll (m : ℕ) := (1000*(m+1 : ℝ)) • baseToll m

lemma denom_nonneg (m : ℕ) : 0 ≤ denom m := negPart_nonneg _

lemma baseToll_nonneg (m : ℕ) : 0 ≤ baseToll m :=
  add_nonneg (smul_nonneg (by positivity) H_nonneg) (denom_nonneg m)

lemma toll_nonneg (m : ℕ) : 0 ≤ toll m :=
  smul_nonneg (by positivity) (baseToll_nonneg _)

namespace Ruler

variable (r : Ruler)

def chargePole (I : NonemptyInterval ℝ) (z : Qbar) : Pole :=
  (growth z).map (r.charge I) (r.charge_zero I)

def tariff (I) (z : Qbar) := r.s • toll r.m + r.chargePole I z

lemma tariff_apply (I z x) :
    (r.tariff I z) x = r.s * (toll r.m) x + r.charge I (growth z x) := rfl

end Ruler


lemma width_denom (m) : (denom m).width = Real.log m.factorial := by
  rw [denom,width_negPart_growth,hgt_natCast]

lemma denom_arch (m) {x : AbsPlace} (hx : x.IsArch) : denom m (.inl x) = 0 := by
  rw [denom, negPart_apply, growth_inl, hx.abs_natCast]
  exact negPart_eq_zero.mpr (Real.log_nonneg (by exact_mod_cast m.factorial_pos))

lemma denom_nonarch (m) {x : AbsPlace} (hx : ¬ x.IsArch) :
    denom m (.inl x) = -growth m.factorial (.inl x) := by
  rw [denom, negPart_apply, growth_inl, negPart_def, max_eq_left]
  exact neg_nonneg.mpr (Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_natCast_le_one hx _))

@[simp] lemma denom_inr (m z) : denom m (.inr z) = 0 := by simp [denom]

lemma neg_growth_le_denom {n m : ℕ} (le : n ≤ m) :
    -growth n ≤ denom m := by
  rcases n.eq_zero_or_pos with rfl|pos
  · simpa using denom_nonneg m
  rintro (x|z)
  · rw [neg_apply]
    by_cases hx : x.IsArch
    · rw [denom_arch m hx, neg_nonpos, growth_inl, hx.abs_natCast]
      exact Real.log_nonneg (by exact_mod_cast pos)
    obtain ⟨t,eq⟩ := Nat.dvd_factorial pos le
    have h := m.factorial_pos
    rw [eq] at h
    have ht := Nat.pos_of_mul_pos_left h
    rw [denom_nonarch m hx, neg_le_neg_iff, eq, Nat.cast_mul,
      growth_mul (Nat.cast_ne_zero.mpr pos.ne') (Nat.cast_ne_zero.mpr ht.ne'),
      Pole.add_apply, add_le_iff_nonpos_right,
      growth_inl]
    exact Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_natCast_le_one hx _)
  · simp

lemma denom_le_baseToll (m) : denom m ≤ baseToll m :=
  le_add_of_nonneg_left (smul_nonneg (by positivity) H_nonneg)

lemma H_le_baseToll (m) : H ≤ baseToll m := by
  rw [baseToll, add_smul, one_smul]
  exact (le_add_of_nonneg_left (smul_nonneg (by positivity) H_nonneg)).trans
    (le_add_of_nonneg_right (denom_nonneg _))

lemma growth_le_baseToll {n m : ℕ} (le : n ≤ m) :
    growth n ≤ baseToll m := by
  rw [baseToll]
  refine (le_posPart _).trans (le_trans ?_ (le_add_of_nonneg_right (denom_nonneg _)))
  rw [posPart_growth_natCast]
  refine smul_le_smul_of_nonneg_right ?_ H_nonneg
  rcases n.eq_zero_or_pos with rfl|pos
  · simp; positivity
  · have : (n:ℝ) ≤ m := by exact_mod_cast le
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr pos)]

lemma neg_growth_sub_le_baseToll {n k m : ℕ} (hn : n ≤ m) (hk : k ≤ m) :
    -growth (n-k) ≤ baseToll m := by
  refine le_trans ?_ (denom_le_baseToll _)
  rcases le_total k n with h|h
  · rw [← Nat.cast_sub h]; exact neg_growth_le_denom (by omega)
  · rw [← neg_sub, growth_neg, ← Nat.cast_sub h]; exact neg_growth_le_denom (by omega)

lemma log_factorial_le (m : ℕ) : Real.log m.factorial ≤ (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := Nat.cast_pos (α:=ℝ) |>.mpr m.factorial_pos
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hm.ne']
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)+1)]

lemma width_toll_le (m) : (toll m).width ≤ 1000 * (m+1:ℝ)^3 := by
  rw [toll,width_smul,baseToll,width_add,width_denom,width_smul,width_H,
    show (1000:ℝ) * (m+1:ℝ)^3 = 1000 * (m+1) * (m+1:ℝ)^2 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [log_factorial_le m]

lemma toll_arch (m) {x : AbsPlace} (hx : x.IsArch) :
    toll m (.inl x) = 1000 * (m+1:ℝ)^2 := by
  simp [toll,baseToll,H_inl,hx,denom_arch m hx]; ring

lemma toll_nonarch (m) {x : AbsPlace} (hx : ¬x.IsArch) :
    toll m (.inl x) = -(1000 * (m+1:ℝ) * growth m.factorial (.inl x)) := by
  simp [toll,baseToll,H_inl,hx,denom_nonarch m hx]

@[simp] lemma toll_inr (m z) : toll m (.inr z) = 0 := by simp [toll,baseToll,H]

namespace Ruler

variable (r : Ruler) {I : NonemptyInterval ℝ}

@[simp] lemma tariff_inr (I z t) : (r.tariff I z) (.inr t) = 0 := by simp [tariff_apply]

lemma tariff_bound {z} (h : I ≤ r.band) {p : Pole} (hp : 0 ≤ p) (hz : growth z ≤ p) :
    r.tariff I z ≤ r.s • toll r.m + ((r.m+1:ℝ)*r.s) • p :=
  add_le_add le_rfl (fun x => r.charge_upper h (hp x) (hz x))

lemma width_tariff_le {z} (h : I ≤ r.band) :
    (r.tariff I z)⁺.width ≤
      r.s * (1000*(r.m+1:ℝ)^3) + ((r.m+1:ℝ)*r.s) * hgt z := by
  have hs := r.s_pos
  refine (width_le_width (sup_le (r.tariff_bound h (posPart_nonneg _) (le_posPart _)) ?_)).trans ?_
  swap
  · rw [width_add,width_smul,width_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (width_toll_le _) hs.le) le_rfl
  · exact add_nonneg (smul_nonneg hs.le (toll_nonneg _))
      (smul_nonneg (by positivity) (posPart_nonneg _))

lemma cost_le (r : Ruler) :
    (100*r.w) • (H + baseToll r.m) + (100*r.w) • H ≤ r.s • toll r.m := by
  rw [← smul_add, toll, smul_smul]
  have hw := r.w_pos
  have b : H + H ≤ baseToll r.m := by
    rw [← two_smul ℝ]
    exact (smul_le_smul_of_nonneg_right (by
      have : (1:ℝ) ≤ r.m := by exact_mod_cast r.m_pos
      linarith) H_nonneg).trans (le_add_of_nonneg_right (denom_nonneg _))
  rw [add_right_comm]
  apply (smul_le_smul_of_nonneg_left (add_le_add_left b _) (by positivity)).trans
  rw [← two_smul ℝ, smul_smul]
  apply smul_le_smul_of_nonneg_right _ (baseToll_nonneg _)
  have := r.w_le
  unfold top at this
  linarith


lemma sample_box (i : Fin r.count) :
    (r.sample Qbar i).Box (baseToll r.m) where
  nonneg := baseToll_nonneg _
  high j := growth_le_baseToll j.isLt
  low j _ := (neg_growth_le_denom j.isLt).trans (denom_le_baseToll _)
  sep j k _ := neg_growth_sub_le_baseToll j.isLt k.isLt

lemma sharp_bound (I) (z : Qbar) (b : Bool) (i : Fin r.count)
    {x y : ℝ} (hx : x ∈ r.E i + I) (hy : y ∈ r.E i) :
    (100 * (r.ori b).aperture) • H + (x-y) • growth z ≤
      (100*r.w) • H + r.chargePole I z :=
  add_le_add le_rfl (fun _ => r.charge_bound i I _ hx hy)

open CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {W : Pole ⥤ C} {O : Marker.Ops Qbar (Motion W W)}
  (c : Marker.Costs O Motion.Admits)
include c

lemma drift_admits' (b i) :
    (r.drift O b i).Admits ((100*r.w) • (H + baseToll r.m)) := by
  refine Motion.Admits.sum fun j _ => ?_
  exact ((c.term_admits (r.valid b i) (r.sample_box i) j).mul
    ((c.proj_admits _ _).nsmul _)).mono (add_zero _).le

lemma drift_admits (b i) :
    (r.drift O b i).Admits (r.s • toll r.m) := by
  apply (r.drift_admits' c b i).mono
  have hw := r.w_pos
  exact le_trans (le_add_of_nonneg_right (smul_nonneg (by positivity) H_nonneg)) r.cost_le


lemma tune_admits (hi : I ≤ r.band) {z : Qbar} (hz : z ≠ 0) (b i) :
    (r.tune O I z b i).Admits (r.tariff I z) := by
  apply ((c.sharp_admits (r.E_add_le i b hi) (r.E_le i b) hz
    (fun _ hx _ hy => r.sharp_bound I z b i hx hy)).mul (r.drift_admits' c b i)).mono
  rw [add_comm, ← add_assoc]
  exact add_le_add r.cost_le le_rfl

lemma dial_admits (hi : I ≤ r.band) {z : Qbar} (hz : z ≠ 0) :
    (r.dial O I z).Admits (r.tariff I z) :=
  .sum (fun b _ => .sum (fun i _ => r.tune_admits c hi hz b i))

end Ruler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
