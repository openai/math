module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Reads

/-! Dilation, rotation and coefficient-change on Laurent series. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.Modular.GF
open HahnSeries
open scoped LaurentSeries

variable (n : ℕ) [NeZero n]


private def times : ℤ →+ ℤ := AddMonoidHom.mulLeft (n:ℤ)

private lemma increasing : StrictMono (times n) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h (show 0 < (n:ℤ) by exact_mod_cast NeZero.pos n)

private def jump : ℤ ↪o ℤ := ⟨⟨_,(increasing n).injective⟩,(increasing n).le_iff_le⟩

public def dilate : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩ where
  __ := embDomainRingHom (times n) (increasing n).injective
    (fun _ _ ↦ (increasing n).le_iff_le)
  commutes' a := by rw [LaurentSeries.algebraMap_apply]; exact embDomainRingHom_C

private lemma dilate_eq (s : ℂ⸨X⸩) : dilate n s = embDomain (jump n) s := rfl

public section
variable (s : ℂ⸨X⸩)

lemma dilate_coeff_mul (i : ℤ) :
    (dilate n s).coeff ((n:ℤ)*i) = s.coeff i := by
  rw [dilate_eq]
  exact embDomain_coeff (f := jump n) (a := i)

lemma dilate_coeff_vanish {i : ℤ} (h : ¬(n:ℤ) ∣ i) : (dilate n s).coeff i = 0 := by
  rw [dilate_eq]
  apply _root_.HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,hj⟩
  exact h ⟨j,hj.symm⟩

lemma dilate_coeff (i : ℤ) :
    (dilate n s).coeff i = if (n:ℤ) ∣ i then s.coeff (i/n) else 0 := by
  split
  · rename_i h
    rw [← dilate_coeff_mul n s,Int.mul_ediv_cancel' h]
  · exact dilate_coeff_vanish _ _ ‹_›

lemma dilate_order :
    (dilate n s).orderTop = WithTop.map ((n:ℤ) * ·) s.orderTop := by
  rw [dilate_eq]; exact orderTop_embDomain


lemma dilate_single (i : ℤ) (a : ℂ) :
    dilate n (single i a) = single ((n:ℤ)*i) a := by rw [dilate_eq]; exact embDomain_single

lemma reads_dilate {z x : ℂ} :
    Reads (dilate n s) z x ↔ Reads s (z^n) x := by
  unfold Reads
  rw [← (increasing n).injective.hasSum_iff]
  · congr! 1
    ext i
    change (dilate n s).coeff ((n:ℤ)*i) * z ^ ((n:ℤ)*i) = _
    rw [dilate_coeff_mul,zpow_mul,zpow_natCast]
  · intro i hi
    rw [dilate_coeff_vanish,zero_mul]
    rintro ⟨j,rfl⟩
    exact hi ⟨j,rfl⟩

end

variable (c : ℂˣ)

private def turn (s : ℂ⸨X⸩) : ℂ⸨X⸩ where
  coeff i := s.coeff i * (c:ℂ)^i
  isPWO_support' := s.isPWO_support.mono <| by
    intro i hi
    exact (mul_ne_zero_iff.mp hi).1

private lemma turn_coeff (s) (i : ℤ) :
    (turn c s).coeff i = s.coeff i * (c:ℂ)^i := rfl
private lemma turn_stays (a : ℂ) : turn c (C a) = C a := by
  ext i; by_cases h : i = 0 <;> simp [turn_coeff,h]

private lemma turn_mul (s t) : turn c (s*t) = turn c s * turn c t := by
  ext i
  rw [turn_coeff,coeff_mul,Finset.sum_mul,coeff_mul]
  apply Finset.sum_congr
  · ext p; simp [Finset.mem_antidiagonal, mem_support, turn_coeff,zpow_ne_zero]
  · intro p hp
    rw [turn_coeff,turn_coeff,← (Finset.mem_antidiagonal.mp hp).2.2,zpow_add₀ c.ne_zero]
    ring


public def scale : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ where
  toFun := turn c
  invFun := turn c⁻¹
  map_mul' := turn_mul c
  map_add' _ _ := by ext; simp [turn_coeff,add_mul]
  left_inv _ := by ext; simp [turn_coeff, zpow_ne_zero]
  right_inv _ := by ext; simp [turn_coeff, zpow_ne_zero]
  commutes' a := by rw [LaurentSeries.algebraMap_apply]; exact turn_stays c _

public section
variable (s : ℂ⸨X⸩)
lemma scale_coeff (i : ℤ) : (scale c s).coeff i = s.coeff i * (c:ℂ)^i := by rfl
lemma reads_scale {z x : ℂ} :
    Reads (scale c s) z x ↔ Reads s ((c:ℂ)*z) x := by simp [Reads,scale_coeff,mul_zpow,mul_assoc]

lemma scale_single (i : ℤ) (x : ℂ) :
    scale c (single i x) = single i (x * (c:ℂ)^i) := by
  ext j; by_cases h : j = i <;> simp [scale_coeff,h]

lemma scale_order : (scale c s).orderTop = s.orderTop := by
  apply eq_of_forall_le_iff
  simp [le_orderTop_iff_forall,scale_coeff,zpow_ne_zero]

lemma scale_dilate : scale c (dilate n s) = dilate n (scale (c^n) s) := by
  ext i; rw [scale_coeff]
  by_cases h : (n:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := h
    simp [dilate_coeff_mul,scale_coeff,zpow_mul]
  · simp [dilate_coeff_vanish _ _ h]


variable (σ : ℂ ≃+* ℂ)

def coeffMap : ℂ⸨X⸩ ≃+* ℂ⸨X⸩ where
  toFun t := t.map σ
  invFun t := t.map σ.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom

@[simp] lemma coeffMap_coeff (i : ℤ) :
    (coeffMap σ s).coeff i = σ (s.coeff i) := by rfl

lemma coeffMap_order : (coeffMap σ s).orderTop = s.orderTop := by
  apply eq_of_forall_le_iff
  simp [le_orderTop_iff_forall]

lemma coeffMap_dilate : coeffMap σ (dilate n s) = dilate n (coeffMap σ s) := by
  ext; simp [dilate_coeff,apply_ite σ]

lemma coeffMap_single (i : ℤ) (x : ℂ) :
    coeffMap σ (single i x) = single i (σ x) := by
  ext; simp [coeff_single,apply_ite σ]

lemma coeffMap_C (x : ℂ) : coeffMap σ (C x) = C (σ x) := coeffMap_single σ 0 x

lemma coeffMap_algebraMap (x : ℂ) :
    coeffMap σ (algebraMap ℂ _ x) = algebraMap ℂ _ (σ x) := by
  rw [LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply,coeffMap_C]

lemma coeffMap_comp (τ : ℂ ≃+* ℂ) :
    coeffMap (σ*τ) s = coeffMap σ (coeffMap τ s) := by rfl

lemma coeffMap_scale (b : ℂˣ) (h : σ c = b) :
    coeffMap σ (scale c s) = scale b (coeffMap σ s) := by
  ext; simp [scale_coeff,h]

end
end BSD.Modular.GF


end

/-! Integrality lemmas for Laurent series. -/

@[expose] public noncomputable section
namespace BSD.Modular.GF
open HahnSeries
open scoped LaurentSeries

def CoeffIn (R : Subring ℂ) (s : ℂ⸨X⸩) := ∀ i, s.coeff i ∈ R

namespace CoeffIn

variable {R : Subring ℂ} {s t : ℂ⸨X⸩}

lemma zero : CoeffIn R 0 := fun i ↦ by simp
lemma add (h : CoeffIn R s) (k : CoeffIn R t) : CoeffIn R (s+t) :=
  fun i ↦ by rw [coeff_add]; exact R.add_mem (h i) (k i)
lemma neg (h : CoeffIn R s) : CoeffIn R (-s) :=
  fun i ↦ by rw [coeff_neg]; exact R.neg_mem (h i)
lemma sub (h : CoeffIn R s) (k : CoeffIn R t) : CoeffIn R (s-t) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : CoeffIn R s) (k : CoeffIn R t) : CoeffIn R (s*t) :=
  fun i ↦ by rw [coeff_mul]; exact R.sum_mem (fun _ _ ↦ R.mul_mem (h _) (k _))


lemma single (i : ℤ) {a : ℂ} (ha : a ∈ R) : CoeffIn R (HahnSeries.single i a) :=
  fun j ↦ by rw [coeff_single]; split; exact ha; exact R.zero_mem

lemma C {a : ℂ} (ha : a ∈ R) : CoeffIn R (C a) := single _ ha

lemma algebraMap {a : ℂ} (ha : a ∈ R) : CoeffIn R (algebraMap ℂ _ a) := by
  rw [LaurentSeries.algebraMap_apply]; exact C ha

lemma one : CoeffIn R 1 := single 0 R.one_mem

def subring (R : Subring ℂ) : Subring ℂ⸨X⸩ where
  carrier := {s | CoeffIn R s}
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul
  zero_mem' := zero
  one_mem' := one

lemma pow (h : CoeffIn R s) (n : ℕ) : CoeffIn R (s^n) := (subring R).pow_mem h n
lemma natCast (n : ℕ) : CoeffIn R n := natCast_mem (subring R) n
lemma intCast (n : ℤ) : CoeffIn R n := intCast_mem (subring R) n

lemma mono (h : CoeffIn R s) {S} (le : R ≤ S) : CoeffIn S s := fun i ↦ le (h i)

lemma dilate (h : CoeffIn R s) (n : ℕ) [NeZero n] : CoeffIn R (dilate n s) := by
  intro i; rw [dilate_coeff]; split; exact h _; exact R.zero_mem


lemma of_mul (h : CoeffIn R s) (hs : s ≠ 0) (l : s.leadingCoeff⁻¹ ∈ R)
    (k : CoeffIn R (s*t)) : CoeffIn R t := by
  have n : s.coeff s.order ≠ 0 := by rw [← leadingCoeff_eq]; exact leadingCoeff_ne_zero.mpr hs
  rw [leadingCoeff_eq] at l
  unfold CoeffIn
  by_contra! e
  have bound (i) (hi : t.coeff i ∉ R) : t.order ≤ i := le_of_not_gt (fun p ↦ hi (by
    rw [coeff_eq_zero_of_lt_order p]; exact R.zero_mem))
  obtain ⟨j,hj,r⟩ := Int.exists_least_of_bdd ⟨_,bound⟩ e
  have m : (s.order,j) ∈ Finset.antidiagonal s.isPWO_support t.isPWO_support (s.order+j) :=
    Finset.mem_antidiagonal.mpr ⟨n, show t.coeff j ≠ 0 from fun q ↦ hj (q ▸ R.zero_mem),rfl⟩
  specialize k (s.order+j)
  rw [coeff_mul,← Finset.add_sum_erase _ _ m] at k
  apply hj
  rw [← inv_mul_cancel_left₀ n (t.coeff j)]
  have aux {x y : ℂ} (m : x+y ∈ R) (n : y ∈ R) : x ∈ R := by simpa using R.sub_mem m n
  refine R.mul_mem l (aux k ?_)
  apply R.sum_mem
  rintro ⟨a,b⟩ p
  obtain ⟨ne,q⟩ := Finset.mem_erase.mp p
  obtain ⟨na,_,e'⟩ := Finset.mem_antidiagonal.mp q
  refine R.mul_mem (h a) ?_
  by_contra nb
  have := r b nb
  apply na
  apply coeff_eq_zero_of_lt_order
  simp only [ne_eq,Prod.mk.injEq] at *
  omega


lemma inv (h : CoeffIn R s) (l : s.leadingCoeff⁻¹ ∈ R) : CoeffIn R s⁻¹ := by
  by_cases n : s = 0
  · rw [n,inv_zero]; exact zero
  · exact h.of_mul n l (by rw [mul_inv_cancel₀ n]; exact one)

end CoeffIn

/-- Integral coefficients with given order and leading coefficient one. -/
structure Good (s : ℂ⸨X⸩) (i : ℤ) : Prop where
  integral : CoeffIn ⊥ s
  orderTop : s.orderTop = i
  lead : s.leadingCoeff = 1

namespace Good

variable {s t : ℂ⸨X⸩} {i j : ℤ}

lemma ne (h : Good s i) : s ≠ 0 := leadingCoeff_ne_zero.mp (by rw [h.lead]; exact one_ne_zero)

lemma order (h : Good s i) : s.order = i :=
  WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h.ne).trans h.orderTop)

lemma coeff (h : Good s i) : s.coeff i = 1 := by rw [← h.order,← leadingCoeff_eq]; exact h.lead
lemma zero (h : Good s i) (p : j < i) : s.coeff j = 0 :=
  coeff_eq_zero_of_lt_order (by rwa [h.order])
lemma int (h : Good s i) (n) : ∃ z : ℤ, ↑z = s.coeff n := Subring.mem_bot.mp (h.integral _)

lemma mul (h : Good s i) (k : Good t j) : Good (s*t) (i+j) where
  integral := h.integral.mul k.integral
  orderTop := by rw [orderTop_mul,h.orderTop,k.orderTop,WithTop.coe_add]
  lead := by rw [leadingCoeff_mul,h.lead,k.lead,mul_one]

lemma one : Good 1 0 := ⟨.one,orderTop_one,leadingCoeff_one⟩


lemma pow (h : Good s i) (n : ℕ) : Good (s^n) (n*i) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact one
  | succ _ ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

lemma inv (h : Good s i) : Good s⁻¹ (-i) where
  integral := h.integral.inv (by simp [h.lead])
  orderTop := by
    rw [← order_eq_orderTop_of_ne_zero (inv_ne_zero h.ne)]
    have r := orderTop_mul s⁻¹ s
    rw [inv_mul_cancel₀ h.ne,orderTop_one,h.orderTop,
      ← order_eq_orderTop_of_ne_zero (inv_ne_zero h.ne), ← WithTop.coe_add] at r
    exact congrArg _ (eq_neg_of_add_eq_zero_left (WithTop.coe_inj.mp r.symm))
  lead := by
    have r := leadingCoeff_mul s⁻¹ s
    rwa [inv_mul_cancel₀ h.ne,leadingCoeff_one,h.lead,mul_one,eq_comm] at r

lemma div (h : Good s i) (k : Good t j) : Good (s/t) (i-j) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]; exact h.mul k.inv

lemma of_coeff (h : CoeffIn ⊥ s) (z : ∀ j < i, s.coeff j = 0) (l : s.coeff i = 1) : Good s i := by
  have o : s.orderTop = i := le_antisymm
    (orderTop_le_of_coeff_ne_zero (by rw [l]; exact one_ne_zero))
    (le_orderTop_iff_forall.mpr (fun j e ↦ z j (WithTop.coe_lt_coe.mp e)))
  refine ⟨h,o,?_⟩
  have n := orderTop_ne_top.mp (o.symm ▸ WithTop.coe_ne_top)
  rw [← order_eq_orderTop_of_ne_zero n] at o
  rw [leadingCoeff_eq,WithTop.coe_inj.mp o,l]


lemma fixed (h : Good s i) (σ : ℂ ≃+* ℂ) : coeffMap σ s = s := by
  ext i
  obtain ⟨z,e⟩ := h.int i
  rw [coeffMap_coeff,← e,map_intCast]

lemma dilate (h : Good s i) (n : ℕ) [NeZero n] : Good (dilate n s) (n*i) := by
  apply of_coeff (h.integral.dilate n)
  · intro j p
    apply coeff_eq_zero_of_lt_orderTop
    rw [dilate_order,h.orderTop, WithTop.map_coe]
    exact WithTop.coe_lt_coe.mpr p
  · rw [dilate_coeff_mul,h.coeff]

end Good
end BSD.Modular.GF

end
end OAI.NumberTheory.BirchSwinnertonDyer
