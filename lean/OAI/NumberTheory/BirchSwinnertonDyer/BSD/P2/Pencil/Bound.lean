module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.L1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Bounds for normalized evaluation

Square a largest generator to get the bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Real

lemma At.map_l1 {s : P.USec} {k} (hs : P.At k s)
    (f : P.USec →ₗ[Qbar] P.USec) (v : AbsPlace)
    {M : ℝ} (hn : 0 ≤ M)
    (h : ∀ m : P.HMon k, (f (P.uMon m.1)).l1 v ≤ M) :
    (f s).l1 v ≤ M * s.l1 v := by
  apply Sec.l1_map_le _ _ _ hn
  intro m hm
  rw [P.ofMon_unit]
  exact h ⟨_,hs.ws (by rw [Sec.uni_apply]; exact Finsupp.mem_support_iff.mp hm)⟩

lemma At.linear_le {s : P.USec} {k} (hs : P.At k s)
    (f : P.USec →ₗ[Qbar] Qbar) (v : AbsPlace)
    {M : ℝ} (hn : 0 ≤ M)
    (h : ∀ m : P.HMon k, v.abs (f (P.uMon m.1)) ≤ M) :
    v.abs (f s) ≤ M * s.l1 v := by
  have eq := hs.map_l1 (f.smulRight 1) v hn
  simp only [LinearMap.smulRight_apply,Sec.l1_smul,Sec.l1_one,mul_one] at eq
  exact eq h

variable (P) (v : AbsPlace)

def lLoss : ℝ := log (Sec.loss (fun _ : Unit ↦ P))
def lFee : Pole := P.lLoss • Pole.H


lemma lLoss_nonneg : 0 ≤ P.lLoss := log_nonneg (Sec.one_le_loss _)
lemma lFee_nonneg : 0 ≤ P.lFee := smul_nonneg P.lLoss_nonneg Pole.H_nonneg

lemma lFee_nonarch (hv : ¬ v.IsArch) : P.lFee (.inl v) = 0 := by simp [lFee,Pole.H_inl,hv]

lemma l1_mul (s t : P.USec) :
    (s*t).l1 v ≤ exp (P.lFee (.inl v)) * s.l1 v * t.l1 v := by
  by_cases hv : v.IsArch
  · simpa [lFee,Pole.H_inl,hv,lLoss, exp_log (zero_lt_one.trans_le (Sec.one_le_loss _))]
      using s.l1_mul_le v t
  · rw [lFee_nonarch _ _ hv,exp_zero,one_mul]
    exact s.l1_mul_nonarch v (AbsPlace.nonarch hv) t

@[simp] lemma l1_uMon (m : P.Mon) : (P.uMon m).l1 v = 1 := Sec.l1_ofMon ..

lemma WholeAt.l1_le {P : Pencil} {v : AbsPlace} {s : P.USec} (h : P.WholeAt v s) (hv : ¬ v.IsArch) :
    s.l1 v ≤ 1 :=
  (Sec.l1_le_iff _ (AbsPlace.nonarch hv)).mpr fun m ↦ by simpa only [Sec.uni_apply] using h (m ())

variable (x : P.Point)

def nX := P.nVal v 1 x P.uX
def nY := P.nVal v 1 x P.uY
def nG (g : P.Gen) := P.nVal v (P.start g) x (P.uGen g)

lemma nX_eq : P.nX v x = P.x0 x / P.normalizer v x := by
  simp [nX,nVal_eq,div_eq_inv_mul]

lemma nY_eq : P.nY v x = P.y0 x / P.normalizer v x := by
  simp [nY,nVal_eq,div_eq_inv_mul]

@[simp] lemma nG_unit : P.nG v x P.unit = 1 := by simp [nG,nVal_eq]

lemma abs_nX : v.abs (P.nX v x) ≤ 1 := by
  rw [nX_eq,map_div₀,div_le_one (v.abs.pos (P.normalizer_ne v x)),abs_normalizer]
  exact le_max_right ..

lemma abs_nY : v.abs (P.nY v x) ≤ 1 := by
  rw [nY_eq,map_div₀,div_le_one (v.abs.pos (P.normalizer_ne v x)),abs_normalizer]
  rcases P.y0_cases x with h | ⟨_,h⟩
  · simp [h]
  · exact (by rw [h,map_zero]; exact zero_le_one.trans (le_max_left ..))

lemma chart : P.nY v x = 1 ∨ (P.nX v x = 1 ∧ v.abs (P.nY v x) < 1) := by
  rw [nX_eq,nY_eq]
  rcases P.y0_cases x with h | ⟨hx,h⟩
  · by_cases hx : 1 < v.abs (P.x0 x)
    · right; constructor
      · rw [div_eq_one_iff_eq (P.normalizer_ne v x),normalizer,_root_.ite_eq_left hx]
      · rw [h,map_div₀,div_lt_one (v.abs.pos (P.normalizer_ne v x)),map_one,abs_normalizer]
        exact hx.trans_le (le_max_right ..)
    · left; simp [normalizer,hx,h]
  · right; simp [normalizer,hx,h]

lemma nVal_uMon {k} (m : P.HMon k) :
    P.nVal v k x (P.uMon m.1) =
      P.nG v x m.1.gen * P.nX v x ^ m.1.x * P.nY v x ^ m.1.y := by
  obtain ⟨m,rfl⟩ := m
  simp only [nX,nY,nG,nVal_eq,uVal_uMon,PencilData.weight,pow_add,uVal_uX,uVal_uY,uVal_uGen]
  simp only [pow_one,mul_pow,mul_inv_rev,inv_pow]
  ring

lemma nVal_uMon_le {k} (m : P.HMon k) :
    v.abs (P.nVal v k x (P.uMon m.1)) ≤ v.abs (P.nG v x m.1.gen) := by
  rw [nVal_uMon,mul_assoc,map_mul,map_mul,map_pow,map_pow]
  apply mul_le_of_le_one_right (v.abs.nonneg _)
  exact (mul_le_of_le_one_left (pow_nonneg (v.abs.nonneg _) _)
    (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX v x))).trans
    (pow_le_one₀ (v.abs.nonneg _) (P.abs_nY v x))

lemma nG_le (g : P.Gen) :
    v.abs (P.nG v x g) ≤ exp (P.lFee (.inl v)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ v.abs (P.nG v x i))
    ⟨g,Finset.mem_univ _⟩
  apply (hi g (Finset.mem_univ _)).trans
  let M := v.abs (P.nG v x i)
  have hp : 0 < M := zero_lt_one.trans_le (by simpa using hi P.unit (Finset.mem_univ _))
  apply le_of_mul_le_mul_left _ hp
  let s := P.uGen i
  have hs : P.At (P.start i + P.start i) (s*s) :=
    (P.pure_uGen i).mul (P.pure_uGen i)
  have hn := hs.linear_le (P.nVal v _ x) v hp.le fun m ↦
    (P.nVal_uMon_le v x m).trans (hi _ (Finset.mem_univ _))
  rw [nVal_mul,map_mul] at hn
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  simpa [s,uGen] using P.l1_mul v s s

lemma nVal_le {k} {s : P.USec} (hs : P.At k s) :
    v.abs (P.nVal v k x s) ≤ exp (P.lFee (.inl v)) * s.l1 v :=
  hs.linear_le _ _ (exp_nonneg _) fun m ↦ (P.nVal_uMon_le v x m).trans (P.nG_le v x _)

lemma nVal_le_one (hv : ¬ v.IsArch) {k} {s : P.USec}
    (hs : P.At k s) (hw : P.WholeAt v s) :
    v.abs (P.nVal v k x s) ≤ 1 := by
  apply (P.nVal_le v x hs).trans
  rw [lFee_nonarch _ _ hv,exp_zero,one_mul]
  exact hw.l1_le hv

lemma abs_nG (hv : ¬ v.IsArch) (g) :
    v.abs (P.nG v x g) ≤ 1 := by
  simpa [P.lFee_nonarch v hv] using P.nG_le v x g

lemma nVal_pow (k n : ℕ) (s : P.USec) :
    P.nVal v (n*k) x (s^n) = P.nVal v k x s ^ n := by
  simp [nVal_eq,mul_pow,mul_comm n k,pow_mul]

lemma nVal_X_pow (k : ℕ) :
    P.nVal v k x (P.uX ^ k) = P.nX v x ^ k := by
  simpa only [mul_one,nX] using P.nVal_pow v x 1 k P.uX

lemma nVal_Y_pow (k : ℕ) :
    P.nVal v k x (P.uY ^ k) = P.nY v x ^ k := by
  simpa only [mul_one,nY] using P.nVal_pow v x 1 k P.uY

lemma nVal_bdd {s : P.USec} {k} (hs : P.At k s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : AbsPlace) x, v.abs (P.nVal v k x s) ≤ C := by
  obtain ⟨r,hr⟩ := s.l1_bdd
  refine ⟨_, le_max_left 1 (exp P.lLoss * r), fun v x ↦
    (P.nVal_le v x hs).trans (le_trans ?_ (le_max_right ..))⟩
  refine mul_le_mul (exp_le_exp.mpr ?_) (hr v) (s.l1_nonneg v) (exp_nonneg _)
  simp only [lFee,Pole.smul_apply,Pole.H_inl]
  split <;> simp [P.lLoss_nonneg]

def baseGrow := (Pole.growth (P.x0 x))⁺

lemma baseGrow_nonneg : 0 ≤ P.baseGrow x := posPart_nonneg _

lemma baseGrow_inl : P.baseGrow x (.inl v) = log (v.abs (P.normalizer v x)) := by
  rw [baseGrow,Pole.posPart_apply,Pole.growth_inl,abs_normalizer]
  rcases le_total (v.abs (P.x0 x)) 1 with h|h
  · rw [max_eq_left h,posPart_of_nonpos (log_nonpos (v.abs.nonneg _) h),log_one]
  · rw [max_eq_right h,posPart_of_nonneg (log_nonneg h)]

lemma ht_nonneg' : 0 ≤ P.ht x := div_nonneg (hgt_nonneg _) (Nat.cast_nonneg _)

lemma deg_mul_ht : P.deg * P.ht x = hgt (P.x0 x) :=
  mul_div_cancel₀ _ (by exact_mod_cast P.deg_pos.ne')

lemma baseGrow_width : (P.baseGrow x).width = P.deg * P.ht x := (P.deg_mul_ht x).symm
lemma lFee_width : P.lFee.width = P.lLoss := by simp [lFee]

lemma uMon_fits {k} (m : P.HMon k) :
    (P.lFee + (k : ℝ) • P.baseGrow x).Fits (P.uVal x (P.uMon m.1)) := by
  intro v
  have hn := (P.nVal_uMon_le v x m).trans (P.nG_le v x _)
  rw [nVal_eq,map_mul,map_inv₀,inv_mul_le_iff₀ (v.abs.pos (pow_ne_zero k (P.normalizer_ne v x))),
    map_pow] at hn
  rwa [Pole.add_apply,Pole.smul_apply,baseGrow_inl,exp_add,exp_nat_mul,
    exp_log (v.abs.pos (P.normalizer_ne v x)),mul_comm]

lemma uMon_hgt {k} (m : P.HMon k) :
    hgt (P.uVal x (P.uMon m.1)) ≤ P.lLoss + k * (P.deg * P.ht x) := by
  simpa [lFee_width,baseGrow_width] using (P.uMon_fits x m).hgt_le (add_nonneg P.lFee_nonneg
    (smul_nonneg (Nat.cast_nonneg _) (P.baseGrow_nonneg _)))

lemma g0_hgt (g) :
    hgt (P.g0 x g) ≤ P.lLoss + (P.start g) * (P.deg * P.ht x) := by
  rw [← uVal_uGen]
  exact P.uMon_hgt x ⟨P.mGen g,rfl⟩

def nLog (k : ℕ) (s : P.USec) : Pole :=
  Pole.growth (P.uVal x s) - (k : ℝ) • P.baseGrow x

lemma nLog_inl (k) {s} (hne : P.uVal x s ≠ 0) :
    P.nLog x k s (.inl v) = log (v.abs (P.nVal v k x s)) := by
  rw [nVal_eq,map_mul,log_mul
      (v.abs.pos (inv_ne_zero (pow_ne_zero k (P.normalizer_ne v x)))).ne'
      (v.abs.pos hne).ne',
    map_inv₀,map_pow,log_inv,log_pow,nLog,Pole.sub_apply,Pole.growth_inl,Pole.smul_apply,
    baseGrow_inl]
  abel

lemma nLog_width (k) (s) : (P.nLog x k s).width = -(k * (P.deg * P.ht x)) := by
  simp [nLog,baseGrow_width]

lemma baseGrow_pin : (P.baseGrow x).IsPin := by intro; simp [baseGrow]
lemma lFee_pin : P.lFee.IsPin := by intro; simp [lFee,Pole.H]
lemma nLog_pin (k) (s) : (P.nLog x k s).IsPin := by intro; simp [nLog,baseGrow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
