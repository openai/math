module

public import OAI.NumberTheory.Langlands.Digit.Loc

/-!
# The action of rational-depth brackets on localized modules
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

lemma loc_ext {f g : Loc p M →ₗ[AinfC p] Loc p N}
    (h : ∀ x, f (inc p M x) = g (inc p M x)) : f = g :=
  IsLocalizedModule.linearMap_ext (denoms p) (inc p M) (inc p N) (LinearMap.ext h)

variable (p)

lemma locMap_inc (f : M →ₗ[AinfC p] N) (x : M) :
    locMap f (inc p M x) = inc p N (f x) :=
  IsLocalizedModule.map_apply (denoms p) _ _ f x

variable (M) in
lemma locMap_id : locMap (LinearMap.id : M →ₗ[AinfC p] M) = LinearMap.id :=
  IsLocalizedModule.map_id (denoms p) _

lemma locMap_comp (g : N →ₗ[AinfC p] P) (f : M →ₗ[AinfC p] N) :
    locMap (g ∘ₗ f) = locMap g ∘ₗ locMap f :=
  IsLocalizedModule.map_comp' (denoms p) _ _ _ _ _

variable {p}

lemma locMap_injective {f : M →ₗ[AinfC p] N} (hf : Injective f) :
    Injective (locMap f) :=
  IsLocalizedModule.map_injective (denoms p) _ _ _ hf

lemma locMap_surjective {f : M →ₗ[AinfC p] N} (hf : Surjective f) :
    Surjective (locMap f) :=
  IsLocalizedModule.map_surjective (denoms p) _ _ _ hf

lemma map_std_le (f : M →ₗ[AinfC p] N) :
    (std p M).map (locMap f) ≤ std p N := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨f x, (locMap_inc _ f x).symm⟩

lemma map_std {f : M →ₗ[AinfC p] N} (hf : Surjective f) :
    (std p M).map (locMap f) = std p N := by
  refine le_antisymm (map_std_le f) ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨inc p M x, ⟨x, rfl⟩, locMap_inc ..⟩

variable (p) in
private lemma bracket_nat (n : ℕ) : boxBracket p n = boxBracket p 1 ^ n := by
  simpa only [mul_one] using boxBracket_nat_mul p n (r := 1) zero_le_one

lemma exists_denom (x : Loc p M) :
    ∃ (n : ℕ) (y : M), boxBracket p n • x = inc p M y := by
  obtain ⟨⟨y, a, n, rfl⟩, h⟩ := IsLocalizedModule.surj (denoms p) (inc p M) x
  exact ⟨n, y, by rw [bracket_nat]; exact h⟩

private lemma cancel_nat (n : ℕ) {x y : Loc p M}
    (h : boxBracket p n • x = boxBracket p n • y) : x = y :=
  IsLocalizedModule.smul_injective (inc p M)
    (⟨_, ⟨n, (bracket_nat p n).symm⟩⟩ : denoms p) h

variable {q r : ℚ}

private lemma nonneg (q : ℚ) : 0 ≤ q + ⌈-q⌉₊ := by
  linarith [Nat.le_ceil (-q)]

private lemma bracket_qmul_min (x : Loc p M) :
    boxBracket p (⌈-q⌉₊ : ℚ) • qmul p M q x = boxBracket p (q + ⌈-q⌉₊) • x := by
  let n := ⌈-q⌉₊
  let s : denoms p := ⟨_, ⟨n, rfl⟩⟩
  let y : Loc p M := LocalizedModule.divBy s x
  have hy : (boxBracket p 1 ^ n) • y = x :=
    LocalizedModule.mul_by_divBy s x
  rw [bracket_nat]
  change (boxBracket p 1 ^ n) • (boxBracket p (q + n) • y) = _
  rw [smul_comm, hy]

lemma bracket_qmul (hr : 0 ≤ r) (h : 0 ≤ q + r) (x : Loc p M) :
    boxBracket p r • qmul p M q x = boxBracket p (q + r) • x := by
  apply cancel_nat ⌈-q⌉₊
  rw [smul_comm, bracket_qmul_min, smul_smul, smul_smul,
    ← boxBracket_add p hr (nonneg q),
    ← boxBracket_add p (Nat.cast_nonneg _) h, add_left_comm, add_comm r,
    add_left_comm]

lemma qmul_of_nonneg (hq : 0 ≤ q) (x : Loc p M) :
    qmul p M q x = boxBracket p q • x := by
  simpa only [boxBracket_zero, one_smul, add_zero] using
    bracket_qmul (r := 0) le_rfl (add_nonneg hq le_rfl) x

lemma qmul_zero (x : Loc p M) : qmul p M 0 x = x := by
  rw [qmul_of_nonneg le_rfl, boxBracket_zero, one_smul]

variable (q r)

lemma qmul_add (x : Loc p M) :
    qmul p M (q+r) x = qmul p M q (qmul p M r x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-q) (-(q+r)))
  obtain ⟨h, h'⟩ := max_lt_iff.mp hn
  replace h : 0 ≤ q + n := by linarith
  replace h' : 0 ≤ q + r + n := by linarith
  have e : q + r + n = r + (q + n) := by rw [add_comm q r, add_assoc]
  apply cancel_nat n
  rw [bracket_qmul (Nat.cast_nonneg _) h', bracket_qmul (Nat.cast_nonneg _) h,
    e, bracket_qmul h (e ▸ h')]

lemma qmul_neg_left (x : Loc p M) : qmul p M (-q) (qmul p M q x) = x := by
  rw [← qmul_add, neg_add_cancel, qmul_zero]

lemma qmul_neg_right (x : Loc p M) : qmul p M q (qmul p M (-q) x) = x := by
  rw [← qmul_add, add_neg_cancel, qmul_zero]

variable (p M) in
lemma qmul_bijective : Bijective (qmul p M q) :=
  ⟨LeftInverse.injective (qmul_neg_left q), RightInverse.surjective (qmul_neg_right q)⟩

lemma map_qmul (f : Loc p M →ₗ[AinfC p] Loc p N) (x : Loc p M) :
    f (qmul p M q x) = qmul p N q (f x) := by
  apply cancel_nat ⌈-q⌉₊
  rw [← map_smul, bracket_qmul_min, map_smul, bracket_qmul_min]

variable {q r} {U V : Raw p M} {x : Loc p M}

lemma mem_qshift : x ∈ qshift q U ↔ qmul p M (-q) x ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [qmul_neg_left]
  · exact fun h ↦ ⟨_, h, qmul_neg_right ..⟩

lemma qmul_mem_qshift : qmul p M q x ∈ qshift q U ↔ x ∈ U := by
  rw [mem_qshift, qmul_neg_left]

lemma qshift_le_qshift : qshift q U ≤ qshift q V ↔ U ≤ V :=
  ⟨fun h _ hx ↦ qmul_mem_qshift.mp (h (qmul_mem_qshift.mpr hx)), Submodule.map_mono⟩

lemma qshift_mono (h : U ≤ V) : qshift q U ≤ qshift q V :=
  qshift_le_qshift.mpr h

variable (q r U V)

lemma qshift_add : qshift (q+r) U = qshift q (qshift r U) := by
  ext
  rw [mem_qshift, mem_qshift, mem_qshift, neg_add_rev, qmul_add]

lemma qshift_zero : qshift 0 U = U := by
  ext
  rw [mem_qshift, neg_zero, qmul_zero]

lemma qshift_neg_left : qshift (-q) (qshift q U) = U := by
  rw [← qshift_add, neg_add_cancel, qshift_zero]

lemma qshift_neg_right : qshift q (qshift (-q) U) = U := by
  rw [← qshift_add, add_neg_cancel, qshift_zero]

lemma qshift_sup : qshift q (U ⊔ V) = qshift q U ⊔ qshift q V :=
  Submodule.map_sup ..

lemma qshift_inf : qshift q (U ⊓ V) = qshift q U ⊓ qshift q V := by
  ext
  simp only [Submodule.mem_inf, mem_qshift]

lemma map_qshift (f : Loc p M →ₗ[AinfC p] Loc p N) :
    (qshift q U).map f = qshift q (U.map f) := by
  rw [qshift, qshift, ← Submodule.map_comp, ← Submodule.map_comp,
    show f ∘ₗ qmul p M q = qmul p N q ∘ₗ f from LinearMap.ext (map_qmul q f)]

lemma comap_qshift (f : Loc p N →ₗ[AinfC p] Loc p M) :
    (qshift q U).comap f = qshift q (U.comap f) := by
  ext
  rw [Submodule.mem_comap, mem_qshift, mem_qshift, Submodule.mem_comap, map_qmul]

variable {q r U V}

lemma qshift_le_iff : qshift q U ≤ V ↔ U ≤ qshift (-q) V := by
  rw [← qshift_le_qshift (q := -q), qshift_neg_left]

lemma le_qshift_iff : U ≤ qshift q V ↔ qshift (-q) U ≤ V := by
  rw [qshift_le_iff, neg_neg]

lemma qshift_le (h : 0 ≤ q) : qshift q U ≤ U := by
  rintro _ ⟨y, hy, rfl⟩
  rw [qmul_of_nonneg h]
  exact U.smul_mem _ hy

lemma qshift_anti (h : q ≤ r) : qshift r U ≤ qshift q U := by
  rw [le_qshift_iff, ← qshift_add]
  exact qshift_le (by linarith)

end OAI.NumberTheory.Langlands.Digit
