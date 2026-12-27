module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Constants

/-!
# Periodic field towers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

variable {H K : Level p} {m : ℕ}

/-- One unit of level H valuation, as a norm. -/
def ρ (H : Level p) : ℝ := (p : ℕ) ^ (-pitch H)

lemma ρ_pos (H : Level p) : 0 < ρ H :=
  Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _

lemma ρ_lt_one (H : Level p) : ρ H < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (neg_lt_zero.mpr (pitch_pos H))

lemma ρ_zpow_strictAnti (H : Level p) : StrictAnti (fun n : ℤ => ρ H ^ n) :=
  zpow_right_strictAnti₀ (ρ_pos H) (ρ_lt_one H)

lemma ρ_eq_pow (h : K ≤ H) : ρ H = ρ K ^ rel H K := by
  unfold ρ
  rw [← Real.rpow_mul_natCast (by positivity), neg_mul, pitch_mul_rel h]

section

variable (A : Type) [Field A] [MulSemiringAction (J p) A]

/-- Invariants at level H. -/
def layerField (H : Level p) : Subfield A where
  carrier := {x | ∀ σ : J p, σ ∈ H → σ • x = x}
  zero_mem' _ _ := smul_zero _
  one_mem' _ _ := smul_one _
  add_mem' h k σ hs := by rw [smul_add, h σ hs, k σ hs]
  mul_mem' h k σ hs := by rw [smul_mul', h σ hs, k σ hs]
  neg_mem' h σ hs := by rw [smul_neg, h σ hs]
  inv_mem' _ h σ hs := by rw [smul_inv'', h σ hs]

/-- Periodic invariants: fixed at level H and with period dividing m. -/
def fixedField (S : A ≃+* A) (H : Level p) (m : ℕ) : Subfield A :=
  layerField A H ⊓ (S ^ m).toRingHom.eqLocusField (RingHom.id A)

end

/-- The field and its tower action. Think of F as a union of local fields.
The whole of F need not be complete. -/
structure Column (p : Nat.Primes) where
  F : Type
  [normed : NormedField F]
  [ultra : IsUltrametricDist F]
  [char : CharP F p]
  [action : MulSemiringAction (J p) F]
  [isometric : IsIsometricSMul (J p) F]
  S : F ≃+* F
  norm_S (x) : ‖S x‖ = ‖x‖
  S_smul (σ : J p) (x) : S (σ • x) = adj (anchor p) σ • S x
  κ : k0 p →+* F
  S_κ (a) : S (κ a) ^ (p : ℕ) = κ a
  smul_κ (σ : J p) (a) : σ • κ a = κ a
  residue {x : F} : ‖x‖ ≤ 1 → ∃ a, ‖x - κ a‖ < 1
  periodic (x : F) : ∃ m : ℕ, 0 < m ∧ (S ^ m) x = x
  smooth (x : F) : ∃ H : Level p, x ∈ layerField F H
  parameter (H : Level p) : ∃ t ∈ layerField F H, ‖t‖ = ρ H
  discrete (H : Level p) : ∀ x ∈ layerField F H, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ρ H ^ z
  /-- Completeness. The premise about total boundedness of balls in the fixed
  field is *automatic* (by finite digit approximation from the other conditions;
  see `totallyBounded`, `complete`). It is listed here to also allow constructing
  a column using a proof of completeness by finite-dimensionality via this
  total boundedness, as for the actual cyclotomic column. -/
  complete_of_tb (H : Level p) {m : ℕ} :
    0 < m → (∀ r, TotallyBounded {x ∈ fixedField F S H m | ‖x‖ ≤ r}) →
    IsComplete (fixedField F S H m : Set F)

namespace Column
attribute [instance] normed ultra char action isometric
attribute [simp] norm_S smul_κ

variable (C : Column p)

abbrev layer (H) := layerField C.F (p := p) H

abbrev fixed := fixedField C.F (p := p) C.S

lemma mem_layer {x} : x ∈ C.layer H ↔ ∀ σ : J p, σ ∈ H → σ • x = x := Iff.rfl

lemma mem_fixed {x} :
    x ∈ C.fixed H m ↔ x ∈ C.layer H ∧ (C.S ^ m) x = x := Iff.rfl

lemma fixed_le_layer (H m) : C.fixed H m ≤ C.layer H := inf_le_left

lemma layer_anti (h : K ≤ H) : C.layer H ≤ C.layer K :=
  fun _ hx σ hs => hx σ (h hs)

/-- Witnessed lower displacement. -/
def Lower (K : Level p) (σ : J p) (b : ℕ) : Prop :=
  ∃ t ∈ C.layer K, ‖t‖ = ρ K ∧ ‖σ • t - t‖ = ρ K ^ (b + 1)

/-- Matching lower breaks; we ask only about prime steps. -/
def Match (D : Column p) : Prop :=
  ∀ {H K}, Step H K → ∀ {σ : J p}, σ ∈ H → σ ∉ K →
    ∀ {b}, C.Lower K σ b ↔ D.Lower K σ b

/-- Artin–Schreier closed. -/
def Closed : Prop := ∀ x : C.F, ∃ y, y ^ (p : ℕ) - y = x

theorem Closed.power {C : Column p} (hc : C.Closed) (hm : 0 < m) :
    ∀ x : C.F, ∃ y, y ^ (p : ℕ) ^ m - y = x :=
  as_surjective C.κ hc hm

lemma κ_mem_layer (a : k0 p) (H) : C.κ a ∈ C.layer H :=
  fun σ _ => C.smul_κ σ a

lemma norm_κ {a : k0 p} (ha : a ≠ 0) : ‖C.κ a‖ = 1 := by
  obtain ⟨m, hm, he⟩ := k0.periodic a
  have h : ‖C.κ a‖ ^ (p : ℕ) ^ m = ‖C.κ a‖ ^ 1 := by rw [← norm_pow, ← map_pow, he, pow_one]
  rcases lt_trichotomy ‖C.κ a‖ 1 with hlt | he | hgt
  · have hpos : 0 < ‖C.κ a‖ := by simpa
    exact (h.not_lt (pow_lt_pow_right_of_lt_one₀ hpos hlt
      (one_lt_pow₀ p.2.one_lt hm.ne'))).elim
  · exact he
  · exact (h.symm.not_lt (pow_lt_pow_right₀ hgt
      (one_lt_pow₀ p.2.one_lt hm.ne'))).elim

lemma norm_κ_le (a : k0 p) : ‖C.κ a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (C.norm_κ ha).le

/-- Constants encode residues uniquely. -/
lemma residue_unique {x : C.F} {a b : k0 p}
    (ha : ‖x - C.κ a‖ < 1) (hb : ‖x - C.κ b‖ < 1) : a = b := by
  by_contra h
  have : ‖x - C.κ b - (x - C.κ a)‖ < 1 :=
    by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt hb ((norm_neg _).trans_lt ha))
  rw [sub_sub_sub_cancel_left, ← map_sub, C.norm_κ (sub_ne_zero.mpr h)] at this
  exact lt_irrefl _ this

open Polynomial in
lemma eq_κ_of_pow (hm : 0 < m) {x : C.F} (h : x ^ (p : ℕ) ^ m = x) :
    ∃ a ∈ Fq p m, C.κ a = x := by
  let f : (k0 p)[X] := X ^ (p : ℕ) ^ m - X
  have h0 : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hm.ne' p.2.one_lt
  have hr : x ∈ (f.map C.κ).roots := by
    rw [mem_roots (map_ne_zero h0)]
    simp [f, IsRoot, h]
  rw [(IsAlgClosed.splits f).roots_map, Multiset.mem_map] at hr
  obtain ⟨a, hr, he⟩ := hr
  refine ⟨a, mem_Fq.mpr (C.κ.injective ?_), he⟩
  rw [_root_.map_pow, he, h]

theorem card_roots (hm : 0 < m) :
    Nat.card {x : C.F // x ^ (p : ℕ) ^ m = x} = (p : ℕ) ^ m := by
  let f : Fq p m → {x : C.F // x ^ (p : ℕ) ^ m = x} :=
    fun a => ⟨C.κ a, by rw [← map_pow, mem_Fq.mp a.property]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (C.κ.injective (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨a, ha, h⟩ := C.eq_κ_of_pow hm x.property
    exact ⟨⟨_, ha⟩, Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), card_Fq p hm]

lemma smul_of_pow (σ : J p) (hm : 0 < m) {x : C.F} (h : x ^ (p : ℕ)^m = x) :
    σ • x = x := by
  obtain ⟨a, -, rfl⟩ := C.eq_κ_of_pow hm h
  exact C.smul_κ σ a

@[simp]
lemma norm_S_pow (m : ℕ) (x : C.F) : ‖(C.S ^ m) x‖ = ‖x‖ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', RingAut.mul_apply, C.norm_S, ih]

lemma S_pow_κ (m : ℕ) (a : k0 p) :
    (C.S ^ m) (C.κ a) ^ (p : ℕ) ^ m = C.κ a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, RingAut.mul_apply, pow_succ', pow_mul, ← map_pow, S_κ, ih]

lemma S_pow_κ_eq {a : k0 p} : (C.S ^ m) (C.κ a) = C.κ a ↔ a ∈ Fq p m := by
  rw [mem_Fq]
  rw [← (iterateFrobenius C.F p m).injective.eq_iff]
  rw [iterateFrobenius_def, S_pow_κ, iterateFrobenius_def, ← map_pow, C.κ.injective.eq_iff]
  exact eq_comm

lemma S_iterate_of_pow (hm : 0 < m) {x : C.F} (h : x ^ (p : ℕ) ^ m = x) :
    (C.S ^ m) x = x := by
  obtain ⟨a, ha, rfl⟩ := C.eq_κ_of_pow hm h
  exact C.S_pow_κ_eq.mpr ha

lemma κ_mem_fixed {a : k0 p} (ha : a ∈ Fq p m) (H : Level p) :
    C.κ a ∈ C.fixed H m := ⟨C.κ_mem_layer _ _, C.S_pow_κ_eq.mpr ha⟩

lemma residue_periodic {x : C.F} (hx : (C.S ^ m) x = x) (h : ‖x‖ ≤ 1) :
    ∃ a ∈ Fq p m, ‖x - C.κ a‖ < 1 := by
  obtain ⟨a, ha⟩ := C.residue h
  refine ⟨a, mem_Fq.mpr (C.residue_unique ?_ ha), ha⟩
  rw [← C.norm_S_pow m, map_sub, hx, map_pow, map_pow, C.S_pow_κ]
  exact ha

lemma fixed_anti (h : K ≤ H) : C.fixed H m ≤ C.fixed K m :=
  fun _ hx => ⟨C.layer_anti h hx.1, hx.2⟩

lemma S_pow_dvd {d : ℕ} (hd : m ∣ d) {x : C.F} (hx : (C.S ^ m) x = x) :
    (C.S ^ d) x = x := by
  obtain ⟨r, rfl⟩ := hd
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, pow_add, RingAut.mul_apply, hx, ih]

lemma fixed_mono {d : ℕ} (hd : m ∣ d) : C.fixed H m ≤ C.fixed H d :=
  fun _ hx => ⟨hx.1, C.S_pow_dvd hd hx.2⟩

lemma le_next {x : C.F} (hx : x ∈ C.layer H) {z : ℤ} (h : ‖x‖ < ρ H ^ z) :
    ‖x‖ ≤ ρ H ^ (z + 1) := by
  by_cases h0 : x = 0
  · rw [h0, norm_zero]
    exact (zpow_pos (ρ_pos H) _).le
  obtain ⟨n, hn⟩ := C.discrete H _ hx h0
  rw [hn] at h ⊢
  exact (ρ_zpow_strictAnti H).antitone (Int.add_one_le_iff.mpr
    (lt_of_not_ge fun h' => h.not_ge ((ρ_zpow_strictAnti H).antitone h')))

lemma le_radius {x : C.F} (hx : x ∈ C.layer H) (h : ‖x‖ < 1) : ‖x‖ ≤ ρ H := by
  simpa using C.le_next hx (z := 0) (by simpa)

private lemma approx_one (hm : 0 < m) (H : Level p) (z : ℤ) :
    ∃ t : Set C.F, t.Finite ∧ ∀ x ∈ C.fixed H m, ‖x‖ ≤ ρ H ^ z →
      ∃ y ∈ t, x - y ∈ C.fixed H m ∧ ‖x - y‖ ≤ ρ H ^ (z + 1) := by
  by_cases h : ∃ y ∈ C.fixed H m, ‖y‖ = ρ H ^ z
  · obtain ⟨y, hy, hnorm⟩ := h
    have hypos : 0 < ‖y‖ := hnorm.symm ▸ zpow_pos (ρ_pos H) _
    have := finite_Fq p hm
    refine ⟨Set.range (fun a : Fq p m => C.κ a * y), Set.finite_range _, fun x hx hxnorm => ?_⟩
    obtain ⟨a, ha, hae⟩ := C.residue_periodic
      ((C.fixed H m).div_mem hx hy).2 (by rwa [norm_div, div_le_one hypos, hnorm])
    have hmem := (C.fixed H m).sub_mem hx
      ((C.fixed H m).mul_mem (C.κ_mem_fixed ha H) hy)
    refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, hmem, C.le_next hmem.1 ?_⟩
    change ‖x - C.κ a * y‖ < _
    rwa [← hnorm, ← div_lt_one hypos, ← norm_div, sub_div,
      mul_div_cancel_right₀ _ (norm_pos_iff.mp hypos)]
  · refine ⟨{0}, Set.finite_singleton _, fun x hx hxnorm => ⟨0, rfl, ?_⟩⟩
    rw [sub_zero]
    exact ⟨hx, C.le_next hx.1 (lt_of_le_of_ne hxnorm fun he => h ⟨x, hx, he⟩)⟩

private lemma approx (hm : 0 < m) (H : Level p) (z : ℤ) (n : ℕ) :
    ∃ t : Set C.F, t.Finite ∧ ∀ x ∈ C.fixed H m, ‖x‖ ≤ ρ H ^ z →
      ∃ y ∈ t, ‖x - y‖ ≤ ρ H ^ (z + (n : ℤ)) := by
  induction n generalizing z with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, fun x _ h => ⟨0, rfl, ?_⟩⟩
    simpa
  | succ n ih =>
    obtain ⟨t, ht, h⟩ := C.approx_one hm H z
    obtain ⟨t', ht', h'⟩ := ih (z+1)
    refine ⟨_, ht.image2 (· + ·) ht', fun x hx hxnorm => ?_⟩
    obtain ⟨y, hy, h₁, h₂⟩ := h x hx hxnorm
    obtain ⟨y', hy', he⟩ := h' _ h₁ h₂
    refine ⟨_, Set.mem_image2_of_mem hy hy', ?_⟩
    rwa [← sub_sub, show z + (n.succ : ℤ) = z + 1 + n by omega]

theorem totallyBounded (hm : 0 < m) (H : Level p) (r : ℝ) :
    TotallyBounded {x ∈ C.fixed H m | ‖x‖ ≤ r} := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt r ((one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H))
  let z : ℤ := -j
  have hr : r < ρ H ^ z := by simpa [z] using hj
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (ρ_lt_one H)
  obtain ⟨t, ht, h⟩ := C.approx hm H z (j+k)
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := h x hx.1 (hx.2.trans hr.le)
  refine Set.mem_biUnion hy ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact he.trans_lt (by simpa [z] using hk)

theorem complete (H : Level p) (hm : 0 < m) : IsComplete (C.fixed H m : Set C.F) :=
  C.complete_of_tb H hm (C.totallyBounded hm H)

theorem compact (hm : 0 < m) (H : Level p) (r : ℝ) :
    IsCompact {x ∈ C.fixed H m | ‖x‖ ≤ r} := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨C.totallyBounded hm H r, ?_⟩
  intro f hf h
  obtain ⟨x, hx, hfx⟩ := C.complete H hm f hf
    (h.trans <| principal_mono.mpr fun _ hx => hx.1)
  have hb : ‖x‖ ≤ r := by
    have := hf.1
    exact le_of_tendsto (tendsto_id'.mpr hfx).norm
      (h (by exact fun _ hx => hx.2))
  exact ⟨x, ⟨hx, hb⟩, hfx⟩

end Column

lemma valp_eq_iff {A : Type} [NormedField A] [IsUltrametricDist A]
    (p : Nat.Primes) (x : A) (r : ℝ) :
    valp p x = ↑r ↔ ‖x‖ = (p : ℕ) ^ (-r) := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hp)]
  by_cases hx : x = 0
  · simp [hx]
    exact Ne.symm (Real.exp_ne_zero _)
  rw [valp_of_ne_zero p hx, WithTop.coe_eq_coe,
    div_eq_iff (Real.log_pos hp).ne', neg_eq_iff_eq_neg,
    mul_comm _ (-r), neg_mul]
  rw [← Real.exp_injective.eq_iff, Real.exp_log (norm_pos_iff.mpr hx)]

lemma order_iff (K : Level p) (n : ℤ) (x : Tilt p) :
    Order K n x ↔ ‖x‖ = ρ K ^ n := by
  change valp p x = ↑(pitch K * n) ↔ _
  rw [valp_eq_iff, ρ, ← Real.rpow_mul_intCast (by positivity), neg_mul]

namespace Column
variable (C : Column p) {σ : J p}

@[simp]
lemma norm_act (σ : J p) (x : C.F) : ‖σ • x‖ = ‖x‖ := by
  simpa using dist_smul σ x 0

lemma S_pow_smul (m : ℕ) (σ : J p) (x : C.F) :
    (C.S ^ m) (σ • x) = adj (anchor p ^ m) σ • (C.S ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply,
      adj_mul, ih, C.S_smul]

lemma smul_mem_layer (h : Stable H σ.val) {x : C.F} (hx : x ∈ C.layer H) :
    σ • x ∈ C.layer H := by
  intro τ hτ
  rw [← mul_smul, ← mul_inv_cancel_left σ (τ * σ), ← mul_assoc σ⁻¹,
    mul_smul, hx (σ⁻¹ * τ * σ)]
  have := h.inv.mem.mpr hτ
  rw [← Subgroup.coe_inv, adj_J, inv_inv] at this
  exact this

lemma S_pow_mem_layer (h : Stable H (anchor p ^ m)) {x : C.F} (hx : x ∈ C.layer H) :
    (C.S ^ m) x ∈ C.layer H := by
  intro σ hs
  obtain ⟨τ, rfl⟩ := (adj (anchor p ^ m)).surjective σ
  rw [← S_pow_smul, hx τ (h.mem.mp hs)]

lemma S_mem_layer (h : Stable H (anchor p)) {x : C.F} (hx : x ∈ C.layer H) :
    C.S x ∈ C.layer H := by
  simpa using C.S_pow_mem_layer (h.pow 1) hx

lemma S_mem_fixed (h : Stable H (anchor p)) {x : C.F} (hx : x ∈ C.fixed H m) :
    C.S x ∈ C.fixed H m := by
  rw [mem_fixed] at hx ⊢
  refine ⟨C.S_mem_layer h hx.1, ?_⟩
  rw [← RingAut.mul_apply, ← pow_succ, pow_succ', RingAut.mul_apply, hx.2]

lemma S_pow_smul_central (h : Central H (anchor p ^ m)) (σ : J p)
    {x : C.F} (hx : x ∈ C.layer H) :
    (C.S ^ m) (σ • x) = σ • (C.S ^ m) x := by
  rw [S_pow_smul, ← mul_inv_cancel_left σ (adj _ σ), mul_smul,
    C.S_pow_mem_layer h.stable hx _ (h.adj_diff σ)]

lemma smul_mem_fixed (h : Stable H σ.val) (hc : Central H (anchor p ^ m))
    {x : C.F} (hx : x ∈ C.fixed H m) :
    σ • x ∈ C.fixed H m := by
  rw [mem_fixed] at hx ⊢
  exact ⟨C.smul_mem_layer h hx.1, by rw [C.S_pow_smul_central hc σ hx.1, hx.2]⟩

lemma eventually_S_pow_eq (x : C.F) :
    ∀ᶠ m in periods, (C.S ^ m) x = x := by
  obtain ⟨m, hm, hx⟩ := C.periodic x
  exact ⟨m, hm, fun _ _ h => C.S_pow_dvd h hx⟩

lemma eventually_mem_fixed {x : C.F} (hx : x ∈ C.layer H) :
    ∀ᶠ m in periods, x ∈ C.fixed H m :=
  (C.eventually_S_pow_eq x).mono fun _ h => ⟨hx, h⟩

lemma parameter_fixed (H : Level p) :
    ∀ᶠ m in periods, ∃ t ∈ C.fixed H m, ‖t‖ = ρ H := by
  obtain ⟨t, ht, h⟩ := C.parameter H
  exact (C.eventually_mem_fixed ht).mono fun _ hm => ⟨t, hm, h⟩

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
