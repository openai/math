module

public import OAI.NumberTheory.BSD.AG.Widths.Positive
public import OAI.NumberTheory.BSD.AG.Widths.Diagonalize

/-!
# Positive semidefinite widths: square induction
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

variable {P : Width → Prop}

lemma Axis.csmul_sq (i : Axis) (z : ℂ) : z • i.sq = single i i z := by
  ext1 j k
  rw [i.sq_eq, FMat.smul_apply, single_apply, single_apply]
  split <;> simp

lemma diag_eq_sum_sq (J : Scope) (d : Axis → ℂ) :
    diag J d = ∑ i ∈ J, d i • i.sq := by
  simp_rw [Axis.csmul_sq]
  rfl

open WidthElim

lemma WidthElim.Pair.decomp (p : Pair J W A B) (hs : W.In J) (h : Diagonal (pullW A W)) :
    W = ∑ i ∈ J, pullW A W i i • outer (B.rf i) := by
  calc
    W = pullW B (pullW A W) := (p.pull_back hs).symm
    _ = pullW B (diag J (fun i => pullW A W i i)) :=
      congrArg (pullW B) (h.eq_diag p.fwd.supp.2.pullW)
    _ = _ := by simp_rw [diag_eq_sum_sq, pullW_sum, pullW_smul, pullW_sq]

private lemma exists_nat_mul_sq {q : ℚ} (hq : 0 ≤ q) :
    ∃ (n : ℕ) (s : ℚ), q = n * s ^ 2 := by
  refine ⟨q.num.toNat * q.den, (q.den : ℚ)⁻¹, ?_⟩
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hn : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Nat.cast_mul, hn, ← q.den_mul_eq_num]
  field_simp

lemma nonneg_mem_QI {z : ℂ} (h : z ∈ QI) (hz : 0 ≤ z) : ∃ q : ℚ, 0 ≤ q ∧ z = q := by
  obtain ⟨q, rfl⟩ := real_mem_QI h (Complex.nonneg_iff.mp hz).2.symm
  have hq := (Complex.nonneg_iff.mp hz).1
  simp at hq
  exact ⟨q, by exact_mod_cast hq, rfl⟩

lemma nonneg_mem_ZI {z : ℂ} (h : z ∈ ZI) (hz : 0 ≤ z) : ∃ n : ℕ, z = n := by
  obtain ⟨n, rfl⟩ := real_mem_ZI h (Complex.nonneg_iff.mp hz).2.symm
  have hn := (Complex.nonneg_iff.mp hz).1
  simp at hn
  exact ⟨n.toNat, by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hn : 0 ≤ n)).symm⟩

lemma GoodWidth.diag_of_ordinary (h : GoodWidth W) (hp : 0 ≤ W) (hi : i.div = false) :
    ∃ n : ℕ, W i i = n * 2 := by
  have d := (FMat.nonneg_iff.mp hp).diag_nonneg i
  obtain ⟨n, hn⟩ := nonneg_mem_ZI (h.even hi) (div_nonneg d (by norm_num))
  exact ⟨n, (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hn⟩

lemma GoodWidthIn.psd_mem (h : GoodWidthIn J W) (hp : 0 ≤ W) (S : AddSubmonoid Width)
    (ho : ∀ i ∈ J, i.div = false → single i i 2 ∈ S)
    (he : ∀ ⦃c x⦄, GoodRowIn J c x → 2 • outer x ∈ S) : W ∈ S := by
  obtain ⟨A, B, p, d⟩ := diagonalize h.1.toBlockWidth h.2
  have hd := h.1.pullW (p.fwd.goodSubst h.1)
  have pd := pullW_nonneg A hp
  rw [p.decomp h.2 d]
  refine S.sum_mem fun i hi => ?_
  cases e : i.div with
  | false =>
    obtain ⟨n, hn⟩ := hd.diag_of_ordinary pd e
    rw [(p.bwd.fixed i hi (isolated_ordinary h.1.toRealWidth e)).rf, hn, mul_smul,
      Nat.cast_smul_eq_nsmul, Axis.csmul_sq]
    exact S.nsmul_mem (ho i hi e) _
  | true =>
    have hb : GoodRowIn J i.color (B.rf i) :=
      ⟨(p.bwd.goodSubst h.1).rf e, p.bwd.supp.2.support_rf i⟩
    obtain ⟨q, hq, eq⟩ := nonneg_mem_QI (hd.rat i i) ((FMat.nonneg_iff.mp pd).diag_nonneg i)
    obtain ⟨n, s, hn⟩ := exists_nat_mul_sq (div_nonneg hq (by norm_num : (0:ℚ) ≤ 2))
    have hn' : q = n * (2 * s ^ 2) := by rw [mul_left_comm, ← hn]; ring
    rw [eq, Rat.cast_smul_eq_qsmul, hn', mul_smul, Nat.cast_smul_eq_nsmul, mul_smul,
      ← outer_smul_of_trivial]
    exact S.nsmul_mem (by simpa only [two_smul ℚ, two_smul ℕ] using he (hb.qsmul s)) n

lemma RealWidthIn.psd_mem (h : RealWidthIn J W) (hp : 0 ≤ W) (S : AddSubmonoid Width)
    (ho : ∀ i ∈ J, i.div = false → ∀ r : ℝ, 0 ≤ r → r • i.sq ∈ S)
    (he : ∀ ⦃c x⦄, RealRowIn J c x → outer x ∈ S) : W ∈ S := by
  obtain ⟨A, B, p, d⟩ := diagonalize h.1.toBlockWidth h.2
  have pd := FMat.nonneg_iff.mp (pullW_nonneg A hp)
  rw [p.decomp h.2 d]
  refine S.sum_mem fun i hi => ?_
  obtain ⟨hr, hr'⟩ := Complex.nonneg_iff.mp (pd.diag_nonneg i)
  have eq : BSD.pullW A W i i = algebraMap ℝ ℂ (BSD.pullW A W i i).re :=
    Complex.ext rfl hr'.symm
  rw [eq, IsScalarTower.algebraMap_smul]
  cases e : i.div with
  | false =>
    rw [(p.bwd.fixed i hi (isolated_ordinary h.1 e)).rf]
    exact ho i hi e _ hr
  | true =>
    have hb : RealRowIn J i.color (B.rf i) :=
      ⟨(p.bwd.realSubst h.1).rf e, p.bwd.supp.2.support_rf i⟩
    rw [← Real.sq_sqrt hr, ← outer_smul_of_trivial]
    exact he (hb.smul _)

lemma GoodWidthIn.psd_induction_two (h : GoodWidthIn J W) (h0 : 0 ≤ W)
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → 0 ≤ A → P A →
      GoodWidthIn J B → 0 ≤ B → P B → P (A+B))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → P (2 • outer x)) : P W := by
  let S : AddSubmonoid Width :=
    { carrier := {A | GoodWidthIn J A ∧ 0 ≤ A ∧ P A}
      zero_mem' := ⟨.zero, le_rfl, zero⟩
      add_mem' := by
        rintro A B ⟨ha, na, pa⟩ ⟨hb, nb, pb⟩
        exact ⟨ha.add hb, add_nonneg na nb, add ha na pa hb nb pb⟩ }
  refine (h.psd_mem h0 S ?_ ?_).2.2
  · exact fun i hi e =>
      ⟨.single_two hi, (PSD.single (by norm_num)).nonneg, ordinary i hi e⟩
  · exact fun _ _ hx => ⟨hx.outer.nsmul _, nsmul_nonneg (outer_nonneg _) _, outer hx⟩

lemma GoodWidthIn.psd_induction (h : GoodWidthIn J W) (h0 : 0 ≤ W)
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → 0 ≤ A → P A →
      GoodWidthIn J B → 0 ≤ B → P B → P (A+B))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → P (outer x)) : P W := by
  refine h.psd_induction_two h0 zero add ordinary ?_
  intro c x hx
  rw [two_smul]
  exact add hx.outer (outer_nonneg _) (outer hx) hx.outer (outer_nonneg _) (outer hx)

lemma RealWidthIn.psd_induction (h : RealWidthIn J W) (h0 : 0 ≤ W)
    (zero : P 0)
    (add : ∀ ⦃A B⦄, RealWidthIn J A → 0 ≤ A → P A →
      RealWidthIn J B → 0 ≤ B → P B → P (A+B))
    (ordinary : ∀ i ∈ J, i.div = false → ∀ r : ℝ, 0 ≤ r → P (r • i.sq))
    (outer : ∀ ⦃c x⦄, RealRowIn J c x → P (outer x)) : P W := by
  let S : AddSubmonoid Width :=
    { carrier := {A | RealWidthIn J A ∧ 0 ≤ A ∧ P A}
      zero_mem' := ⟨.zero, le_rfl, zero⟩
      add_mem' := by
        rintro A B ⟨ha, na, pa⟩ ⟨hb, nb, pb⟩
        exact ⟨ha.add hb, add_nonneg na nb, add ha na pa hb nb pb⟩ }
  refine (h.psd_mem h0 S ?_ ?_).2.2
  · exact fun i hi e r hr =>
      ⟨.smul (.sq hi) r, smul_nonneg hr i.sq_nonneg, ordinary i hi e r hr⟩
  · exact fun _ _ hx => ⟨hx.outer, outer_nonneg _, outer hx⟩

end OAI.NumberTheory.BSD
