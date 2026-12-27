module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Shire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Arithmetic of successive quotients

Additive rounding; multiplicative fit at finite places, with
fixed denominator via class group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open NumberField _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Pole Real
open scoped Classical

variable {F : Shire}

lemma finite_comp {ι α β : Type*} {f : ι → α} (h : (Set.range f).Finite) (g : α → β) :
    (Set.range (fun i ↦ g (f i))).Finite := (h.image g).subset (by rintro _ ⟨i,rfl⟩; exact
      ⟨_,Set.mem_range_self _,rfl⟩)

private lemma denomin {F : Type} [Field F] [NumberField F] {ι : Type*} {f : ι → F} (h : (Set.range f).Finite) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, IsIntegral ℤ ((d:F) * f i) := by
  obtain ⟨d,hd,h⟩ := exists_integral_multiples ℤ ℚ h.toFinset
  refine ⟨d.natAbs, by omega, fun i ↦ ?_⟩
  specialize h (f i) (by simp)
  rcases abs_choice d with e|e
  · simpa [← Int.cast_natCast (R := (F : Type)), Int.natCast_natAbs,e] using h
  · simpa [← Int.cast_natCast (R := (F : Type)), Int.natCast_natAbs,e] using h.neg

private lemma approx {F : Level} (x : Place F → F) (h : (Set.range x).Finite) :
    ∃ y : F, ∀ v : Place F, ‖algebraMap F v.Completion (y - x v)‖ ≤ BalanceProof.archErr v := by
  obtain ⟨d,hd,hd'⟩ := denomin h
  obtain ⟨y,hy⟩ := BalanceProof.approx (d : F)⁻¹ (fun v ↦ ⟨_, hd' v⟩)
  refine ⟨y, fun v ↦ ?_⟩
  rw [show x v = ↑d * x v * (d : F)⁻¹ from ?_]
  · exact hy v
  · have : (d:F) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

def Round (F : Shire) (C : ℝ) : Prop :=
  ∀ (x : Place F → Qbar), (Set.range x).Finite → (∀ v, x v ∈ F.K) →
  ∃ d ∈ F.K, ∀ v : AbsPlace, v.abs (d - x (F.sub v)) ≤
    exp (C * H (.inl v))

lemma round (F : Shire) : ∃ C ≥ 0, Round F C := by
  let := F.alg
  let := IsGalois.tower_top_of_isGalois ℚ F F.L
  obtain ⟨a,ha⟩ := (Set.finite_range
    (fun v : IPlace F.L ↦ BalanceProof.archErr (.infinite v))).bddAbove
  let C := (Fintype.card Gal(F.L/F) : ℝ) * |a|
  refine ⟨C,by unfold C; positivity, fun x h mem ↦ ?_⟩
  let target (w : Place F.L) := algebraMap F F.L
    (F.get (x (w.below F)) / (Module.finrank F F.L : F))
  have fin : (Set.range target).Finite := finite_comp
    (h.subset (Set.range_comp_subset_range (fun w : Place F.L ↦ w.below F) x))
    (fun z ↦ algebraMap F F.L (F.get z / (Module.finrank F F.L : F)))
  obtain ⟨y,hy⟩ := approx target fin
  refine ⟨_, (Algebra.trace F F.L y).property, fun v ↦ ?_⟩
  let w := v.res F.L
  have tr : (Algebra.trace F F.L y : Qbar) - x (F.sub v) =
      (∑ σ : Gal(F.L/F), (σ (y - target w) : Qbar)) := by
    rw [← Shire.coe_get (mem _)]
    have et : Algebra.trace F F.L (target w) = F.get (x (F.sub v)) := by
      unfold target
      rw [Algebra.trace_algebraMap,nsmul_eq_mul,mul_div_cancel₀]
      · rfl
      exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [← et]
    change ((algebraMap F F.L (_ - _) : F.L) : Qbar) = _
    rw [← map_sub (Algebra.trace F F.L),trace_eq_sum_automorphisms]
    simp
  have b (σ : Gal(F.L/F)) :
      v.abs (σ (y - target w)) ≤ BalanceProof.archErr (σ.symm • w) := by
    rw [v.abs_coe]
    change w.abs _ ≤ _
    rw [← AlgEquiv.symm_symm σ, ← w.abs_smul]
    have e : target (σ.symm • w) = target w := by unfold target; rw [Place.below_smul]
    rw [AlgEquiv.symm_symm]
    specialize hy (σ.symm • w); rw [e] at hy; exact hy

  rw [tr,H_inl]
  split
  · obtain ⟨i,e : w = _⟩ := AbsPlace.IsArch.res ‹_› F.L
    rw [mul_one]
    apply le_trans _ (show C ≤ exp C by linarith [add_one_le_exp C])
    unfold C
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (v.abs.sum_le ..).trans (Finset.sum_le_sum fun σ _ ↦ (b σ).trans ?_)
    rw [e]
    exact (ha (Set.mem_range_self (σ.symm • i))).trans (le_abs_self _)
  · rw [mul_zero,exp_zero]
    obtain ⟨i,e : w = _⟩ := AbsPlace.finite_of_not_isArch ‹_› F.L
    refine AbsPlace.abs_sum_le_of_not_isArch ‹_› zero_le_one fun σ _ ↦ (b σ).trans ?_
    rw [e]; exact le_refl _

private lemma approx_fin (x : Place F → F) (h : (Set.range x).Finite) :
    ∃ b, ∀ v : FPlace F, v.abs (b - x (.finite v)) ≤ 1 := by
  obtain ⟨C,_,r⟩ := round F
  obtain ⟨b,hb,g⟩ := r _ (finite_comp h (↑)) (fun v ↦ (x v).property)
  refine ⟨⟨b,hb⟩, fun v ↦ ?_⟩
  obtain ⟨w,e⟩ := F.onto (.finite v)
  specialize g w
  rw [H_inl,_root_.ite_eq_right (Shire.nonarch e),mul_zero,exp_zero] at g
  change w.abs (((⟨b,hb⟩ - _ : F) : Qbar)) ≤ _ at g
  rw [F.abs,e] at g
  exact g



structure Swatch (F : Shire) where
  x : Place F → F
  fin : (Set.range x).Finite
  ne : ∀ v, x v ≠ 0

namespace Swatch

variable (t : Swatch F) (S : Finset (FPlace F))

def val (v : FPlace F) : ℝ := v.abs (t.x (.finite v))

lemma pos (v : FPlace F) : 0 < t.val v := v.abs.pos (t.ne _)

def Fits (d : F) : Prop := ∀ v : FPlace F,
  v.abs d ≤ t.val v ∧ (v ∈ S → v.abs d = t.val v)

def Covers (D : ℕ) : Prop :=
  ∃ d : F, d ≠ 0 ∧ t.Fits S d ∧ ∀ v : FPlace F, v.abs D * t.val v ≤ v.abs d

private lemma nat_le (v : FPlace F) (k : ℕ) : v.abs (k:F) ≤ 1 := by simpa using v.abs_le_one k

private lemma abs_dvd (v : FPlace F) {k l : ℕ} (h : k ∣ l) : v.abs l ≤ v.abs k := by
  obtain ⟨n,rfl⟩ := h
  rw [Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right (v.abs.nonneg _) (nat_le v _)

private lemma small : ∃ c : F, c ≠ 0 ∧ ∀ v : FPlace F,
    v.abs c ≤ t.val v ∧ (v ∈ S → v.abs c < t.val v) := by
  obtain ⟨k,kpos,hk⟩ := denomin (finite_comp t.fin (·⁻¹))
  let m := ∏ v ∈ S, v.p.val
  have mpos : 0 < m := Finset.prod_pos fun v _ ↦ v.p.property.pos
  refine ⟨(m:F) * k, by exact_mod_cast (mul_pos mpos kpos).ne', fun v ↦ ?_⟩
  rw [map_mul]
  have h : v.abs k ≤ t.val v := by
    rw [← div_le_one (t.pos _), val, ← map_div₀, div_eq_mul_inv]
    exact v.abs_le_one ⟨_,hk _⟩
  constructor
  · exact (mul_le_of_le_one_left (v.abs.nonneg _) (nat_le _ _)).trans h
  intro hv
  have : v.abs m < 1 := by
    apply (abs_dvd _ (Finset.dvd_prod_of_mem _ hv)).trans_lt
    rw [FPlace.abs_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
  exact (mul_le_mul_of_nonneg_left h (v.abs.nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (t.pos _) this)

private lemma fit : ∃ d : F, d ≠ 0 ∧ t.Fits S d := by
  let w : FPlace F := Classical.ofNonempty
  obtain ⟨c,hc,h⟩ := small t (insert w S)
  obtain ⟨b,hb⟩ := approx_fin _ (finite_comp t.fin (· / c))
  have hf : t.Fits (insert w S) (b*c) := by
    intro v
    let z := t.x (.finite v)
    have he : v.abs (b*c - z) ≤ v.abs c := by
      rw [← div_le_one (v.abs.pos hc), ← map_div₀, sub_div, mul_div_cancel_right₀ _ hc]
      exact hb _
    rw [← sub_add_cancel (b*c) z]
    refine ⟨(v.isNonarchimedean_abs ..).trans (max_le (he.trans (h v).1) le_rfl), fun hv ↦ ?_⟩
    have hl : v.abs (b*c-z) < v.abs z := he.trans_lt ((h v).2 hv)
    exact (v.isNonarchimedean_abs.add_eq_max_of_ne v.abs.map_neg hl.ne).trans (max_eq_right hl.le)
  refine ⟨_, w.abs.pos_iff.mp ?_, fun v ↦ ⟨(hf v).1, fun hv ↦ (hf v).2 (by simp [hv])⟩⟩
  rw [(hf w).2 (by simp)]
  exact t.pos w

private lemma cover : ∃ D : ℕ, 0 < D ∧ t.Covers S D := by
  obtain ⟨d,hd,h⟩ := fit t S
  obtain ⟨D,hD,g⟩ := denomin (finite_comp t.fin (· / d))
  refine ⟨_,hD,d,hd,h, fun v ↦ ?_⟩
  rw [← div_le_one (v.abs.pos hd), val, ← map_mul, ← map_div₀, mul_div_assoc]
  exact v.abs_le_one ⟨_,g _⟩

variable {S t} {u : Swatch F} {D : ℕ}

private lemma Covers.scale (h : t.Covers S D) {a : F} (ha : a ≠ 0)
    (e : ∀ v : FPlace F, u.val v = v.abs a * t.val v) : u.Covers S D := by
  obtain ⟨d,hd,h,g⟩ := h
  refine ⟨a*d,mul_ne_zero ha hd, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [e,map_mul]
    exact ⟨mul_le_mul_of_nonneg_left (h v).1 (v.abs.nonneg _), fun hv ↦ by rw [(h v).2 hv]⟩
  · rw [e,map_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g v) (v.abs.nonneg _)


private def Small (t : Swatch F) : Prop := ∀ v : FPlace F, t.val v ≤ 1

private def lattice (t : Swatch F) : Ideal (𝓞 F) where
  carrier := {a | ∀ v : FPlace F, v.abs a ≤ t.val v}
  zero_mem' v := by simpa using (t.pos v).le
  add_mem' ha hb v := (v.isNonarchimedean_abs ..).trans (max_le (ha v) (hb v))
  smul_mem' a b hb v := by
    change v.abs ((a:F) * b) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one a)).trans (hb v)

private lemma Small.hit (h : Small t) (v : FPlace F) :
    ∃ a ∈ lattice t, v.abs a = t.val v := by
  obtain ⟨d,_,hd⟩ := fit t {v}
  have : IsIntegral ℤ d := by
    apply (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mp
    apply BalanceProof.integral_of_abs
    intro w hw
    obtain ⟨w',e⟩ := F.finite hw
    change w.abs (d:Qbar) ≤ _
    rw [F.abs, e]
    exact (hd w').1.trans (h w')
  exact ⟨⟨d,this⟩,fun w ↦ (hd w).1, (hd v).2 (by simp)⟩

private lemma Small.le (h : Small t) {a b : 𝓞 F}
    (e : Ideal.span {a} * lattice t = Ideal.span {b} * lattice u) (v : FPlace F) :
    v.abs a * t.val v ≤ v.abs b * u.val v := by
  obtain ⟨x,hx,he⟩ := h.hit v
  have g : a*x ∈ Ideal.span {a} * lattice t := Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
  rw [e] at g
  obtain ⟨y,hy,eq⟩ := Ideal.mem_span_singleton_mul.mp g
  have : (a:F) * x = (b:F) * y := congrArg (fun z : 𝓞 F ↦ (z:F)) eq.symm
  rw [← he, ← map_mul,this,map_mul]
  exact mul_le_mul_of_nonneg_left (hy v) (v.abs.nonneg _)

private def Small.mk (h : Small t) : ClassGroup (𝓞 F) :=
  ClassGroup.mk0 ⟨lattice t, mem_nonZeroDivisors_iff_ne_zero.mpr fun e ↦ by
    let v : FPlace F := Classical.ofNonempty
    obtain ⟨x,hx,he⟩ := h.hit v
    rw [e] at hx
    change x = 0 at hx
    simp [hx] at he
    exact (t.pos v).ne he⟩

private lemma Covers.transport (h : t.Covers S D) (ht : Small t) (hu : Small u)
    (e : ht.mk = hu.mk) : u.Covers S D := by
  obtain ⟨a,b,ha,hb,e⟩ := ClassGroup.mk0_eq_mk0_iff.mp e
  rw [← RingOfIntegers.coe_ne_zero_iff] at ha hb
  refine h.scale (div_ne_zero ha hb) fun v ↦ ?_
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff (v.abs.pos hb).ne', mul_comm]
  exact le_antisymm (hu.le e.symm v) (ht.le e v)


variable (S)

theorem covers : ∃ D : ℕ, 0 < D ∧ ∀ t : Swatch F, t.Covers S D := by
  have per (c : ClassGroup (𝓞 F)) : ∃ D : ℕ, 0 < D ∧
      ∀ t : Swatch F, ∀ h : Small t, h.mk = c → t.Covers S D := by
    by_cases ex : ∃ t : Swatch F, ∃ h : Small t, h.mk = c
    · obtain ⟨t,h,rfl⟩ := ex
      obtain ⟨D,pos,g⟩ := cover t S
      exact ⟨D,pos,fun u hu e ↦ g.transport h hu e.symm⟩
    · exact ⟨1,one_pos,fun t h e ↦ False.elim (ex ⟨t,h,e⟩)⟩
  choose D pos h using per
  refine ⟨∏ c, D c, Finset.prod_pos fun _ _ ↦ pos _, fun t ↦ ?_⟩
  obtain ⟨n,p,g⟩ := denomin t.fin
  have hn : (n:F) ≠ 0 := by exact_mod_cast p.ne'
  let u : Swatch F := ⟨_, finite_comp t.fin ((n:F)*·), fun _ ↦ mul_ne_zero hn (t.ne _)⟩
  have sm : Small u := fun v ↦ v.abs_le_one ⟨_,g _⟩
  have cov : t.Covers S (D sm.mk) := (h _ u sm rfl).scale (inv_ne_zero hn) fun v ↦ by
    rw [val,val, ← map_mul]
    congr 1
    exact (inv_mul_cancel_left₀ hn _).symm
  obtain ⟨d,hd,fit,low⟩ := cov
  refine ⟨d,hd,fit,fun v ↦ le_trans ?_ (low v)⟩
  exact mul_le_mul_of_nonneg_right (abs_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))
    (t.pos v).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Swatch
