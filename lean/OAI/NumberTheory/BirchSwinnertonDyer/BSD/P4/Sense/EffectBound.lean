module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut

/-!
# Clearance for effective letters

Frequencies Q in the phase lattice at a cutoff. Mod p, d has valuation Q/(p−1);
mod pⁿ it divides z to n times that power by the geometric series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Disk _root_.MeasureTheory MeasureTheory Common.Hodge
open scoped NNRat

namespace Knee

open Phase

variable (p : Nat.Primes) (c : ℝ)

def hinge : ℤ := ⌈c / period p⌉

lemma hinge_spec : c ≤ hinge p c * period p ∧ hinge p c * period p < c + period p := by
  refine ⟨(div_le_iff₀ (period_pos p)).mp (Int.le_ceil _),?_⟩
  have := (lt_div_iff₀ (period_pos p)).mp
    (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (c / period p)))
  unfold hinge
  linarith

def q (i : Bool) : ℤ := cond i (hinge p c + 1) (hinge p c)

lemma freq_pair (θ : Phase p) :
    freq p c θ =
      q p c (decide (¬θ.time ≤ hinge p c * period p - c)) := by
  rw [freq_apply_eq,freqVal,Set.mem_Ico]
  obtain ⟨a,b⟩ := θ.time_mem
  obtain ⟨u,v⟩ := hinge_spec p c
  by_cases h : θ.time ≤ hinge p c * period p - c <;>
    simp [h,q] <;> constructor <;> linarith

def length : ℚ≥0 :=
  (p : ℚ≥0) ^ q p c true / ((p.val - 1 : ℕ) : ℚ≥0)

lemma length_real :
    (length p c : ℝ) = (p : ℝ)^q p c true / (p - 1 : ℝ) := by
  unfold length
  rw [NNRat.cast_div,NNRat.cast_natCast, Nat.cast_sub p.prop.one_lt.le]
  push_cast
  rfl

lemma length_le :
    (length p c : ℝ) * period p ≤ effectCost p * Real.exp c := by
  have hp : (0:ℝ) < p := by exact_mod_cast p.prop.pos
  have b : (p : ℝ) ^ q p c true ≤ (p : ℝ)^2 * Real.exp c := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_zpow,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_exp]
    change _ * period p ≤ _ * period p + _
    simp [q]
    linarith [(hinge_spec p c).2]
  have : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  rw [length_real]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right b (sub_nonneg.mpr this)) (period_pos p).le).trans ?_
  exact le_of_eq (by unfold effectCost period; ring)


abbrev z := AInf.zPow p (length p c)

open AInf in
private lemma reduction (i) : red (d p (q p c i)) ∣ red (z p c) := by
  have : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  rw [← valp_le_iff_dvd p,valp_red_d,z,red_zPow,v_pFlatPow,length_real,WithTop.coe_le_coe]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ this (by cases i <;> simp [q]))
    (sub_nonneg.mpr this)


open AInf in
lemma expansion (i) (n : ℕ) :
    ∃ a b, WInt.map p (n+1) (z p c ^ (n+1)) =
      WInt.map p (n+1) ((z p c^n*a + (p:AInf p)*b) * d p (q p c i)) := by
  obtain ⟨v,hv⟩ := lift_dvd_red (reduction p c i)
  obtain ⟨b,hb⟩ := hv.trans (sub_dvd_pow_sub_pow _ _ n)
  obtain ⟨a,ha⟩ := hv
  have e : z p c ^ (n+1) =
      (z p c^n*a + (p:AInf p)*(v*b)) * d p (q p c i) + ((p:AInf p)*v)^(n+1) := by
    linear_combination z p c^n * ha + (p:AInf p) * v * hb
  refine ⟨a,v*b,?_⟩
  rw [e,map_add,map_pow,map_mul _ _ v,map_natCast,mul_pow,WInt.p_pow_zero,zero_mul,add_zero]


end Knee

variable {p : Nat.Primes} {n : ℕ} {c : ℝ}

private lemma power_clears (i) :
    WInt.map p n (AInf.d p (Knee.q p c i)) ∣ WInt.map p n (Knee.z p c ^ n) := by
  cases n with
  | zero =>
    rw [pow_zero,map_one,← pow_zero (p:WInt p 0), WInt.p_pow_zero]
    exact dvd_zero _
  | succ n =>
    obtain ⟨a,b,e⟩ := Knee.expansion p c i n
    rw [e,map_mul]
    exact dvd_mul_left ..

private lemma d_clears (q : Phase p) (h : ℕ) :
    WInt.map p n (AInf.d p (freq p c q) ^ h) ∣
      WInt.map p n (AInf.zPow p (Knee.length p c * n * h)) := by
  rw [AInf.zPow_mul_natCast,AInf.zPow_mul_natCast,map_pow,map_pow,Knee.freq_pair]
  exact pow_dvd_pow_of_dvd (power_clears _) h

lemma phase_clears
    (L : Letter) {h : ℕ} (hw : L.coeff.DRWeights 0 h) (i j) :
    (phasePeriod p n).incl (SimpleFunc.const _ (WInt.map p n (AInf.zPow p (Knee.length p c * n * h)))) *
      (L.phaseEt p n c).val i j ∈ (phasePeriod p n).incl.range := by
  refine (phasePeriod_integral _).mpr fun q => ?_
  obtain ⟨B,hB⟩ := L.atlas_upper q c hw
  rw [zpow_natCast, Units.val_pow_eq_pow_val] at hB
  have e : Mer.of p (B i j) = Mer.of p (AInf.d p (freq p c q) ^ h) * (L.atlas q c).val i j := by
    rw [map_pow]
    exact congrArg (fun m => m i j) hB
  have e' : Mer.toWLoc p n ((L.atlas q c).val i j) = (L.phaseEt p n c).val i j q :=
    congrArg (fun m => m.val i j) (L.atlas_toWLoc q c n)
  obtain ⟨b,hb⟩ := d_clears (n := n) (c := c) q h
  refine ⟨b * WInt.map p n (B i j), ?_⟩
  change WLoc.ι _ = WLoc.ι (WInt.map p n (AInf.zPow _ _)) * (L.phaseEt p n c).val i j q
  rw [hb, map_mul, map_mul, WLoc.ι_map,WLoc.ι_map,
    ← Mer.toWLoc_of,e,map_mul,e', Mer.toWLoc_of]
  rw [← mul_assoc,mul_comm (WLoc.ι b)]

variable {R : Realization} {I : Type}

lemma effective_clears (S : Sense R p I) (A : Primary) {h : ℕ}
    (hw : A.obj.DRWeights 0 h) (i : I) (c : ℝ) :
    ∃ r : ℚ≥0, (STw.exp p i r).val ≤
        STw.ofTT p (LegTwist.unary i (effectFee p (S.n * h) c)) ∧
      ∀ k j, S.per.incl (SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p r))) *
        (S.basis (.ins (.plus A) i c) i).val k j ∈ S.per.incl.range := by
  let a := Knee.length p c
  refine ⟨a * S.n * h,(STw.exp_le_ofTT ..).trans ((STw.ofTT p).monotone' ?_),?_⟩
  · refine ⟨(Twist.unary_le_unary ..).mpr ?_,le_rfl⟩
    refine smul_le_smul_of_nonneg_right ?_ (Pole.atBase_nonneg _)
    push_cast
    rw [show ((a : NNReal) : ℝ) = a from map_nnratCast NNReal.toRealHom a]
    have hi : (a:ℝ) * Phase.period p ≤ effectCost p * Real.exp c := Knee.length_le p c
    linear_combination (S.n:ℝ) * h * hi
  · intro k j
    rw [S.basis_ins]
    exact phase_clears (.plus A) hw k j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
