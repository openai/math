module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart

/-! Closure properties of standard and doubled widths. -/

@[expose] public noncomputable section

open scoped Quaternion
open Filter

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ : Type} {g : Prop} {c : ι → Color} {d : κ → Color} {A B : HMat ι}

namespace Doubled

lemma zero : (0 : HMat ι).Doubled g c := ⟨by rw [smul_zero]; exact .zero⟩

lemma add (ha : A.Doubled g c) (hb : B.Doubled g c) : (A+B).Doubled g c :=
  ⟨by rw [smul_add]; exact ha.half.add hb.half⟩

lemma neg (h : A.Doubled g c) : (-A).Doubled g c :=
  ⟨by rw [smul_neg]; exact h.half.neg⟩

lemma sub (ha : A.Doubled g c) (hb : B.Doubled g c) : (A-B).Doubled g c := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma nsmul (h : A.Doubled g c) (n : ℕ) : (n • A).Doubled g c :=
  ⟨by rw [smul_comm]; exact h.half.nsmul _⟩

lemma zsmul (h : A.Doubled g c) (n : ℤ) : (n • A).Doubled g c :=
  ⟨by rw [smul_comm]; exact h.half.zsmul _⟩

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Doubled g c) :
    (∑ i ∈ s, f i).Doubled g c :=
  ⟨by rw [Finset.smul_sum]; exact .sum fun i hi => (h i hi).half⟩

lemma mono {p : Prop} (h : A.Doubled g c) (hp : g → p) :
    A.Doubled p c := ⟨h.half.int_mono hp⟩

lemma integral (h : A.Doubled g c) : A.Integral g c := by
  have h' := h.half.add h.half
  rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at h'
  exact h'

lemma standard (h : A.Doubled g c) : A.Standard g c :=
  ⟨h.integral, fun i j _ => h.half.mem i j⟩

lemma pull {P : QMat ι κ} (h : A.Doubled g c) (hp : P.Integral g c d) :
    (A.pull P).Doubled g d := by
  have e : (2:ℝ)⁻¹ • A.pull P = ((2:ℝ)⁻¹ • A).pull P := by
    apply ext
    simp
  exact ⟨by rw [e]; exact h.half.pull hp⟩

lemma push {P : QMat κ ι} (h : A.Doubled g c) (hp : P.Integral g d c) :
    (A.push P).Doubled g d := by
  have e : A.push P = A.pull P.adj := by
    apply ext
    simp
  rw [e]; exact h.pull hp.adj

lemma select [Finite κ] {f : κ → ι} (h : A.Doubled g c) (hf : ∀ i, c (f i) = d i) :
    (A.select f).Doubled g d := h.push (.select hf)

lemma restr (h : A.Doubled g c) (s : Finset ι) :
    (A.restr s).Doubled g (fun i => c i) := by
  unfold HMat.restr
  exact h.select fun _ => rfl

end Doubled

lemma doubled_two_smul_iff : ((2:ℕ) • A).Doubled g c ↔ A.Integral g c := by
  have e : (2:ℝ)⁻¹ • ((2:ℕ) • A) = A := by
    rw [two_smul ℕ, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact ⟨fun h => (e ▸ h.half : A.Integral g c), fun h => ⟨by rwa [e]⟩⟩

lemma Graded.doubled (h : A.Integral g c) :
    ((2:ℕ) • A).Doubled g c := doubled_two_smul_iff.mpr h

namespace Standard

lemma zero : (0 : HMat ι).Standard g c := Doubled.zero.standard

lemma add (ha : A.Standard g c) (hb : B.Standard g c) : (A+B).Standard g c :=
  ⟨ha.integral.add hb.integral, fun _ _ hij => by
    rw [mat_add, QMat.add_apply, smul_add]
    exact add_mem (ha.offdiag hij) (hb.offdiag hij)⟩

lemma neg (h : A.Standard g c) : (-A).Standard g c :=
  ⟨h.integral.neg, fun _ _ hij => by
    rw [mat_neg, QMat.neg_apply, smul_neg]
    exact neg_mem (h.offdiag hij)⟩

lemma sub (ha : A.Standard g c) (hb : B.Standard g c) : (A-B).Standard g c := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

def addSubgroup (g : Prop) (c : ι → Color) : AddSubgroup (HMat ι) where
  carrier := {A | A.Standard g c}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : A.Standard g c) (n : ℕ) : (n • A).Standard g c :=
  (addSubgroup g c).nsmul_mem h n

lemma zsmul (h : A.Standard g c) (n : ℤ) : (n • A).Standard g c :=
  (addSubgroup g c).zsmul_mem h n

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Standard g c) :
    (∑ i ∈ s, f i).Standard g c :=
  (addSubgroup g c).sum_mem h

lemma mono {p : Prop} (h : A.Standard g c) (hp : g → p) :
    A.Standard p c :=
  ⟨h.integral.int_mono hp, fun _ _ hij => Color.intCoeff_mono hp _ (h.offdiag hij)⟩

lemma of_diagonal (h : A.Integral g c) (hd : A.Diagonal) :
    A.Standard g c :=
  ⟨h, fun _ _ hij => by rw [hd hij, smul_zero]; exact zero_mem _⟩

lemma diagId (s : Finset ι) : (diagId s).Standard g c :=
  of_diagonal (.diagId _) (.diagId _)

lemma diag [Finite ι] (f : ι → ℤ) : (diag (fun i => (f i:ℝ))).Standard g c :=
  of_diagonal (.diag (fun _ => Color.ofReal_mem_intCoeff.mpr ⟨_,rfl⟩)) (.diag _)

lemma diagPart (h : A.Standard g c) : A.diagPart.Standard g c :=
  of_diagonal h.integral.diagPart (diagPart_diagonal _)

lemma doubled_of_zero_diagonal (h : A.Standard g c) (hz : ∀ i, A i i = 0) :
    A.Doubled g c := by
  refine ⟨⟨fun i j hij => h.integral.color ?_, fun i j => ?_⟩⟩
  · exact fun h0 => hij (by rw [mat_smul, QMat.smul_apply, h0, smul_zero])
  · by_cases he : i = j
    · rw [he, mat_smul, QMat.smul_apply, hz, smul_zero]
      exact zero_mem _
    · exact h.offdiag he

lemma sub_diagPart (h : A.Standard g c) : (A - A.diagPart).Doubled g c :=
  (h.sub h.diagPart).doubled_of_zero_diagonal (by simp)

lemma pull {P : QMat ι κ} (h : A.Standard g c) (hp : P.Integral g c d)
    (hs : ∀ ⦃i j k⦄, P i j ≠ 0 → P i k ≠ 0 → j = k) :
    (A.pull P).Standard g d := by
  have he : A.pull P = (A - A.diagPart).pull P + A.diagPart.pull P := by
    apply ext
    simp [sub_eq_add_neg, QMat.add_mul, QMat.mul_add]
  rw [he]
  exact (h.sub_diagPart.pull hp).standard.add
    (of_diagonal (h.integral.diagPart.pull hp) ((diagPart_diagonal _).pull _ hs))

lemma pull_select [Finite ι] {f : ι → κ} (h : A.Standard g c) (hf : ∀ i, d (f i) = c i) :
    (A.pull (.select f)).Standard g d := by
  classical
  apply h.pull (.select hf)
  intro i j k hj hk
  have hj' : f i = j := Classical.byContradiction fun h => hj (by simp [QMat.select_apply,h])
  have hk' : f i = k := Classical.byContradiction fun h => hk (by simp [QMat.select_apply,h])
  exact hj'.symm.trans hk'

lemma select [Finite κ] {f : κ → ι} (h : A.Standard g c)
    (hf : ∀ i, c (f i) = d i) (hi : Function.Injective f) :
    (A.select f).Standard g d := by
  refine ⟨h.integral.select hf, fun i j hij => ?_⟩
  simpa [hf] using h.offdiag (hi.ne hij)

lemma restr (h : A.Standard g c) (s : Finset ι) :
    (A.restr s).Standard g (fun i => c i) := by
  unfold HMat.restr
  exact h.select (fun _ => rfl) Subtype.val_injective

end Standard

lemma eventually_doubled_of_eventually_integral
    (h : ∀ᶠ n in divFilter, (n • A).Integral g c) :
    ∀ᶠ n in divFilter, (n • A).Doubled g c := by
  obtain ⟨n,hn,ha⟩ := eventually_divFilter.mp h
  filter_upwards [divFilter.eventually_dvd (show 0 < 2*n by omega)]
    with m hm
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.mul_comm _ k, mul_smul, mul_smul]
  exact (ha n hn (dvd_refl n)).doubled.nsmul _

lemma Graded.eventually_doubled (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Doubled True c :=
  eventually_doubled_of_eventually_integral h.eventually_integral

lemma Graded.eventually_doubled_real (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Doubled False c :=
  eventually_doubled_of_eventually_integral (h.eventually_integral_real hr)

lemma Graded.eventually_doubled_sq (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, ((n ^ 2) • A).Doubled True c := by
  filter_upwards [h.eventually_doubled] with n hn
  rw [pow_two,mul_smul]
  exact hn.nsmul _

lemma graded_of_nsmul {n : ℕ} (hn : 0 < n)
    (h : (n • A).Graded Color.coeff c) :
    A.Graded Color.coeff c := by
  have h' := h.rat_smul (n:ℚ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul] at h'

lemma Standard.coeff {n : ℕ} (h : (n • A).Standard g c) (hn : 0 < n) :
    A.Graded Color.coeff c :=
  graded_of_nsmul hn h.integral.coeff

end OAI.NumberTheory.BSD.RADCOM.HMat
