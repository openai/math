module

public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose

/-!
# Accounting for sharp level fields
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open IntermediateField Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "C♭" => Tilt p (Cp p)
local notation "F" => IntermediateField ℚ_[p] (QpBar p)

/-- Viewing elements of M inside Cp. -/
def Defined (M : F) (x : Cp p) : Prop := ∃ a : M, algebraMap M (Cp p) a = x

/-- Degree bookkeeping for small fields. -/
structure Size (M : F) (k : ℕ) : Prop where
  finite : FiniteDimensional ℚ_[p] M
  le : Module.finrank ℚ_[p] M ≤ p ^ k

variable {M N : IntermediateField ℚ_[p] (QpBar p)} {k : ℕ} {x : Cp p}

lemma Size.mono (h : Size M k) {l} (hl : k ≤ l) : Size M l :=
  ⟨h.finite, h.le.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hl)⟩

lemma Defined.mono (hx : Defined M x) (h : M ≤ N) : Defined N x := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨⟨a.val, h a.2⟩, rfl⟩

lemma Defined.fixed (hx : Defined M x) {i} (hi : i ∈ M.fixingSubgroup) : i • x = x := by
  obtain ⟨a, rfl⟩ := hx
  exact Cp.fixing_smul_algebraMap _ M ⟨i, hi⟩ a

lemma Defined.degree (hx : Defined M x) (h : Size M k) :
    IsIntegral ℚ_[p] x ∧ (minpoly ℚ_[p] x).natDegree ≤ p ^ k := by
  obtain ⟨a, rfl⟩ := hx
  have := h.finite
  rw [minpoly.algebraMap_eq (algebraMap M (Cp p)).injective]
  exact ⟨(Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map
    (IsScalarTower.toAlgHom ℚ_[p] M (Cp p)), (minpoly.natDegree_le _).trans h.le⟩

private lemma root_exists {n : ℕ} (hn : 0 < n) {a : QpBar p}
    (hx : x ^ n = algebraMap _ (Cp p) a) : ∃ b, algebraMap (QpBar p) (Cp p) b = x := by
  have hi : IsIntegral (QpBar p) x := ⟨X ^ n - C a, monic_X_pow_sub_C _ hn.ne',
    by simpa [← aeval_def, sub_eq_zero] using hx⟩
  let L := (QpBar p)⟮x⟯
  have : FiniteDimensional (QpBar p) L := adjoin.finiteDimensional hi
  obtain ⟨b, hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := QpBar p)).2
    (⟨x, mem_adjoin_simple_self _ _⟩ : L)
  exact ⟨b, congrArg Subtype.val hb⟩

lemma Size.pull (h : Size M k) (n : ℕ) (hx : Defined M (x ^ p ^ n)) :
    ∃ N, M ≤ N ∧ Size N (k + n) ∧ Defined N x := by
  obtain ⟨a, ha⟩ := hx
  have hn := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨b, rfl⟩ := root_exists hn (a := a.val) ha.symm
  have hb : b ^ p ^ n = algebraMap M (QpBar p) a := by
    apply (algebraMap (QpBar p) (Cp p)).injective
    rw [map_pow]
    exact ha.symm
  have he : aeval b (X ^ p ^ n - C a) = 0 := by simp [hb]
  have hm := monic_X_pow_sub_C a hn.ne'
  have hi : IsIntegral M b := ⟨_, hm, he⟩
  let L := M⟮b⟯
  have := h.finite
  have : FiniteDimensional M L := adjoin.finiteDimensional hi
  refine ⟨L.restrictScalars ℚ_[p], fun y hy => L.algebraMap_mem (⟨y, hy⟩ : M),
    ⟨FiniteDimensional.trans ℚ_[p] M L, ?_⟩,
    ⟨⟨b, mem_adjoin_simple_self M b⟩, rfl⟩⟩
  change Module.finrank ℚ_[p] L ≤ _
  rw [← Module.finrank_mul_finrank _ M, pow_add, adjoin.finrank hi]
  apply Nat.mul_le_mul h.le
  simpa using natDegree_le_of_dvd (minpoly.dvd M b he) hm.ne_zero

lemma SharpClose.defined {y : C♭ →+* C♭} {g D} (hc : SharpClose y g D)
    {z : C♭} (hz : ‖z‖ ≤ 1) (h : Size M k) (hz' : Defined M z.sharp) :
    Deep p ((y z).sharp - (g • z).sharp) (D - 1 - k) :=
  hc.small z hz k (hz'.degree h).1 (hz'.degree h).2

lemma tilt_deep {a b : C♭} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : Deep p (a.sharp - b.sharp) 1) :
    Deep p (a - b) 1 := by
  have hr := Tilt.norm_sharp_add_sub_le (a - b) b
  rw [sub_add_cancel, add_comm, ← sub_sub] at hr
  have h0 := (deep_zero_iff (p := p)).mpr ha
  have hr' : Deep p (a.sharp - b.sharp - (a - b).sharp) 1 := by
    rw [Deep, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
    exact hr.trans (mul_le_of_le_one_right (by positivity)
      (max_le (deep_zero_iff.mp (h0.sub (deep_zero_iff.mpr hb))) hb))
  simpa [Deep] using h.sub hr'

lemma tilt_root (n : ℕ) {a : C♭} (ha : ‖a‖ ≤ 1) :
    ∃ b : C♭, ‖b‖ ≤ 1 ∧ b ^ p ^ n = a := by
  obtain ⟨b, rfl⟩ := (iterateFrobeniusEquiv C♭ p n).surjective a
  rw [iterateFrobeniusEquiv_def] at *
  refine ⟨b, ?_, rfl⟩
  by_contra! h
  rw [norm_pow] at ha
  exact (one_lt_pow₀ h (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).not_ge ha

lemma SharpClose.tilt {y : C♭ →+* C♭} (hy : ∀ a, ‖y a‖ = ‖a‖)
    {g D} (hc : SharpClose y g D)
    {z : C♭} (hz : ‖z‖ ≤ 1) (h : Size M k) (hz' : Defined M z.sharp)
    {n : ℕ} (hn : k + (n : ℝ) + 2 ≤ D) :
    Deep p (y z - g • z) (p ^ n) := by
  obtain ⟨b, hb, rfl⟩ := tilt_root n hz
  rw [map_pow] at hz'
  obtain ⟨_, -, h', hb'⟩ := h.pull n hz'
  have h1 := tilt_deep ((hy b).trans_le hb) ((Tilt.norm_smul_galois g b).trans_le hb)
    ((hc.defined hb h' hb').mono (by push_cast; linarith))
  rw [map_pow, smul_pow', ← sub_pow_char_pow]
  simpa using h1.pow (p ^ n)

lemma exists_sharp (x : Cp p) : ∃ a : C♭, a.sharp = x := by
  choose f hf using fun z : Cp p => IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos
  exact ⟨⟨fun n => f^[n] x, fun n => by rw [Function.iterate_succ_apply', hf]⟩, rfl⟩

/-- Sharp of an n-fold root is defined over M. -/
def Early (M : F) (n : ℕ) (a : C♭) : Prop :=
  ∃ b : C♭, ‖b‖ ≤ 1 ∧ b ^ p ^ n = a ∧ Defined M b.sharp

variable {a : Tilt p (Cp p)} {n : ℕ}

lemma Early.mono (h : Early M n a) (hle : M ≤ N) : Early N n a := by
  obtain ⟨b, hb, e, d⟩ := h
  exact ⟨b, hb, e, d.mono hle⟩

lemma Size.early (h : Size M k) (ha : ‖a‖ ≤ 1) (hd : Defined M a.sharp) (n : ℕ) :
    ∃ N, M ≤ N ∧ Size N (k + n) ∧ Early N n a := by
  obtain ⟨b, hb, rfl⟩ := tilt_root n ha
  rw [map_pow] at hd
  obtain ⟨N, hN, h', hd'⟩ := h.pull _ hd
  exact ⟨N, hN, h', b, hb, rfl, hd'⟩

end OAI.ArithmeticGeometry.Langlands.Adic
