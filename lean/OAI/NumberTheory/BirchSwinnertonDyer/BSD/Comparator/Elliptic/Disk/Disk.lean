module
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
The punctured open unit disk, in terms of bounded Laurent series
with finite pole. Units, doubling the exponent, leading terms.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

namespace Disk

open HahnSeries IsUltrametricDist

variable (p : ℕ) [Fact p.Prime]

abbrev Laurent := LaurentSeries ℚ_[p]

variable {p}

def Bound (x : Laurent p) (r : ℝ) : Prop :=
  ∀ i, ‖x.coeff i‖ ≤ r

variable {x y : Laurent p} {r s : ℝ}

theorem Bound.add (hx : Bound x r) (hy : Bound y s) : Bound (x+y) (max r s) :=
  fun i => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hx i) (hy i))

theorem Bound.mul (hx : Bound x r) (hy : Bound y s) : Bound (x*y) (r*s) := by
  intro i
  rw [coeff_mul]
  have r0 := (norm_nonneg _).trans (hx i)
  have s0 := (norm_nonneg _).trans (hy i)
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg r0 s0) (fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hx _) (hy _) (norm_nonneg _) r0

theorem bound_single (i : ℤ) (c : ℚ_[p]) : Bound (single i c) ‖c‖ := by
  intro j
  rw [coeff_single]
  split <;> simp

theorem Bound.neg (hx : Bound x r) : Bound (-x) r :=
  fun i => by simpa using hx i

theorem bound_zero : Bound (0 : Laurent p) 1 := fun i => by simp

theorem bound_one : Bound (1 : Laurent p) 1 := by
  simpa using bound_single 0 (1 : ℚ_[p])

variable (p) in
/-- Integral Laurent series. -/
def integral : Subring (Laurent p) where
  carrier := {x | Bound x 1}
  add_mem' ha hb := by simpa only [max_self,_root_.Set.mem_ofPred_eq] using Bound.add ha hb
  zero_mem' := bound_zero
  neg_mem' := Bound.neg
  one_mem' := bound_one
  mul_mem' ha hb := by simpa only [one_mul,_root_.Set.mem_ofPred_eq] using Bound.mul ha hb

variable (p) in
/-- Bounded series. -/
def D : Subring (Laurent p) where
  carrier := {x | ∃ r, Bound x r}
  add_mem' := fun ⟨_,a⟩ ⟨_,b⟩ => ⟨_,a.add b⟩
  zero_mem' := ⟨_,bound_zero⟩
  neg_mem' := fun ⟨_,a⟩ => ⟨_,a.neg⟩
  one_mem' := ⟨_,bound_one⟩
  mul_mem' := fun ⟨_,a⟩ ⟨_,b⟩ => ⟨_,a.mul b⟩

theorem integral_iff : x ∈ integral p ↔ ∀ i, ‖x.coeff i‖ ≤ 1 := Iff.rfl

theorem coeff_C (c : ℚ_[p]) (i : ℤ) :
    (C c : Laurent p).coeff i = if i = 0 then c else 0 :=
  by change (single 0 c).coeff i = _; rw [coeff_single]; split <;> simp [*]

theorem integral_C {c : ℚ_[p]} (h : ‖c‖ ≤ 1) : C c ∈ integral p :=
  integral_iff.mpr fun i => (bound_single 0 c i).trans h

variable (p) in
def const : ℚ_[p] →+* D p :=
  C.codRestrict _ fun c => ⟨_,bound_single 0 c⟩

@[simp] theorem val_const (c : ℚ_[p]) : (const p c).val = C c := by rfl

private structure Peak (x : Laurent p) (i : ℤ) : Prop where
  ne : x.coeff i ≠ 0
  bound : Bound x ‖x.coeff i‖
  lt {j : ℤ} (h : j < i) : ‖x.coeff j‖ < ‖x.coeff i‖

private theorem exists_peak (h : x ∈ D p) (ne : x ≠ 0) : ∃ i, Peak x i := by
  obtain ⟨r,b⟩ := h
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt r hp
  let P (n : ℤ) := ∃ i, ‖x.coeff i‖ = (p:ℝ)^n
  obtain ⟨n,att,g⟩ := Int.exists_greatest_of_bdd (P := P)
    ⟨N, fun _ ⟨i,e⟩ => (zpow_right_strictMono₀ hp).le_iff_le.mp (by
      rw [← e,zpow_natCast]; exact (b i).trans hN.le)⟩
    ⟨_, x.order, Padic.norm_eq_zpow_neg_valuation
      (leadingCoeff_eq (x := x) ▸ leadingCoeff_ne_zero.mpr ne)⟩
  have pos : 0 < (p:ℝ)^n := zpow_pos (by linarith) _
  obtain ⟨i,e,l⟩ := Int.exists_least_of_bdd ⟨x.order,fun i e => le_of_not_gt fun hi => by
    rw [coeff_eq_zero_of_lt_order hi, norm_zero] at e; exact pos.ne e⟩ att
  have b' : Bound x ‖x.coeff i‖ := by
    intro j
    by_cases z : x.coeff j = 0
    · simp [z]
    rw [e,Padic.norm_eq_zpow_neg_valuation z]
    exact (zpow_right_strictMono₀ hp).monotone (g _ ⟨_,Padic.norm_eq_zpow_neg_valuation z⟩)
  refine ⟨i,norm_pos_iff.mp (e.symm ▸ pos),b', fun {j} hj =>
    (b' j).lt_of_ne (fun a => hj.not_ge (l _ (a.trans e)))⟩

private theorem sum_ne_zero {I : Type} {s : Finset I} {f : I → ℚ_[p]} {i : I}
    (hi : i ∈ s) (ne : f i ≠ 0) (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ∑ j ∈ s, f j ≠ 0 := by
  classical
  intro e
  rw [← Finset.add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg] at e
  rcases Finset.eq_empty_or_nonempty (s.erase i) with z | z
  · exact ne (by simpa [z] using e)
  obtain ⟨j,hj,w⟩ := exists_norm_finsetSum_le_of_nonempty z f
  obtain ⟨a,b⟩ := Finset.mem_erase.mp hj
  apply (h j b a).not_ge
  rwa [e,norm_neg]

private theorem peak_mul_ne {i j : ℤ} (hx : Peak x i) (hy : Peak y j) :
    (x*y).coeff (i+j) ≠ 0 := by
  rw [coeff_mul]
  refine sum_ne_zero (i := (i,j)) (Finset.mem_antidiagonal.mpr
    ⟨hx.ne, hy.ne, rfl⟩) (mul_ne_zero hx.ne hy.ne) ?_
  rintro ⟨a,b⟩ hb ne
  have e : a+b=i+j := (Finset.mem_antidiagonal.mp hb).2.2
  rw [norm_mul,norm_mul]
  have : a < i ∨ b < j := by simp at ne; omega
  rcases this with q|q
  · exact (mul_le_mul_of_nonneg_left (hy.bound b) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hx.lt q) (norm_pos_iff.mpr hy.ne))
  · exact (mul_le_mul_of_nonneg_right (hx.bound a) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (hy.lt q) (norm_pos_iff.mpr hx.ne))

private theorem peak_le {i : ℤ} (hx : Peak x i) : x.order ≤ i :=
  le_of_not_gt fun h => hx.ne (coeff_eq_zero_of_lt_order h)

/-- Gauss norm argument: a disk unit has its biggest coefficient at the leading term. -/
theorem unit_bound {f : D p} (hf : IsUnit f) : Bound f.val ‖f.val.leadingCoeff‖ := by
  obtain ⟨g,e⟩ := isUnit_iff_exists_inv.mp hf
  have w : f.val*g.val=1 := congrArg Subtype.val e
  obtain ⟨ne,ne'⟩ := mul_ne_zero_iff.mp (w.symm ▸ one_ne_zero)
  obtain ⟨i,hi⟩ := exists_peak f.prop ne
  obtain ⟨j,hj⟩ := exists_peak g.prop ne'
  have h : i+j=0 := by
    by_contra u
    apply peak_mul_ne hi hj
    rw [w]
    change (single 0 1 : Laurent p).coeff _ = 0
    rw [coeff_single, _root_.ite_eq_right u]
  have eq := order_mul ne ne'
  rw [w,order_one] at eq
  have : i=f.val.order := by have := peak_le hj; have := peak_le hi; omega
  subst i
  rw [leadingCoeff_eq]
  exact hi.bound

private def double : ℤ →+ ℤ := ⟨⟨fun i => 2*i, by decide⟩, by intros; ring⟩

private theorem mono : StrictMono double :=
  fun _ _ h => mul_lt_mul_of_pos_left h (by decide)

def σ : Laurent p →+* Laurent p :=
  embDomainRingHom double mono.injective fun _ _ => mono.le_iff_le

theorem σ_coeff (i : ℤ) : (σ x).coeff (2*i) = x.coeff i :=
  embDomain_mk_coeff mono.injective _

theorem σ_coeff_of_not_dvd {i : ℤ} (h : ¬2 ∣ i) : (σ x).coeff i = 0 := by
  change (embDomain (OrderEmbedding.ofStrictMono double mono) x).coeff i = 0
  exact _root_.HahnSeries.embDomain_of_notMem_range fun ⟨j,e⟩ => h ⟨j,e.symm⟩

@[simp] theorem σ_C (c : ℚ_[p]) : σ (C c) = C c :=
  embDomainRingHom_C

theorem bound_σ (h : Bound x r) : Bound (σ x) r := by
  intro i
  by_cases hi : 2 ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [σ_coeff]
    exact h _
  · rw [σ_coeff_of_not_dvd hi, norm_zero]
    exact (norm_nonneg _).trans (h i)

def τ : D p →+* D p :=
  (σ.comp (D p).subtype).codRestrict _ fun f =>
    by obtain ⟨r,h⟩ := f.prop; exact ⟨r,bound_σ h⟩

theorem val_τ (f : D p) : (τ f).val = σ f.val := by rfl

theorem τ_const (c : ℚ_[p]) : τ (const p c) = const p c :=
  Subtype.ext (by rw [val_τ,val_const,σ_C])

/-- Integrality up to a constant detected by a difference. -/
theorem drop (h : σ x - x ∈ integral p) :
    x - C (x.coeff 0) ∈ integral p := by
  have b (i : ℤ) (ne : i ≠ 0) : ‖x.coeff i‖ ≤ 1 := by
    induction hi : i.natAbs using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have : ‖(σ x).coeff i‖ ≤ 1 := by
        by_cases d : 2 ∣ i
        · obtain ⟨j,rfl⟩ := d
          rw [σ_coeff]
          exact ih _ (show j.natAbs < n by omega) j (by omega) rfl
        · rw [σ_coeff_of_not_dvd d]; simp
      rw [← show σ x + -(σ x - x) = x by abel, coeff_add]
      exact (norm_add_le_max _ _).trans (max_le this
        (integral_iff.mp ((integral p).neg_mem h) i))
  apply integral_iff.mpr
  intro i
  rw [coeff_sub,coeff_C]
  split
  · subst i; simp
  next ne => simpa using b i ne

def inj (p : ℕ) [Fact p.Prime] : PowerSeries ℚ_[p] →+* Laurent p :=
  ofPowerSeries ℤ _

theorem inj_coeff (f : PowerSeries ℚ_[p]) (i : ℤ) :
    (inj p f).coeff i = if i < 0 then 0 else PowerSeries.coeff i.natAbs f :=
  PowerSeries.coeff_coe f i

@[simp] theorem inj_C (c : ℚ_[p]) : inj p (PowerSeries.C c) = C c :=
  PowerSeries.coe_C _

theorem σ_inj (f : PowerSeries ℚ_[p]) :
    σ (inj p f) = inj p (PowerSeries.expand 2 (by decide) f) := by
  ext i
  by_cases d : 2 ∣ i
  · obtain ⟨j,rfl⟩ := d
    rw [σ_coeff, inj_coeff, inj_coeff, Int.natAbs_mul, show Int.natAbs 2 = 2 by rfl,
      PowerSeries.coeff_expand_mul]
    simp only [show 2*j < 0 ↔ j < 0 by omega]
  · rw [σ_coeff_of_not_dvd d, inj_coeff]
    split
    · rfl
    · rw [PowerSeries.coeff_expand_of_not_dvd (h := by omega)]

variable (p) in
def incl : PowerSeries ℤ_[p] →+* D p :=
  ((inj p).comp (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))).codRestrict _
    fun f => ⟨1, fun i => by
      rw [RingHom.comp_apply,inj_coeff]
      split
      · simp
      · rw [PowerSeries.coeff_map]
        exact (PowerSeries.coeff _ f).property⟩

theorem val_incl (f : PowerSeries ℤ_[p]) :
    (incl p f).val = inj p (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) f) := by rfl

theorem τ_incl (f : PowerSeries ℤ_[p]) :
    τ (incl p f) = incl p (PowerSeries.expand 2 (by decide) f) :=
  Subtype.ext (by rw [val_τ,val_incl,val_incl,σ_inj,PowerSeries.map_expand])

theorem incl_C (c : ℤ_[p]) :
    incl p (PowerSeries.C c) = const p (algebraMap ℤ_[p] ℚ_[p] c) :=
  Subtype.ext (by rw [val_incl, PowerSeries.map_C, inj_C, val_const])

theorem unit_incl_X : IsUnit (incl p PowerSeries.X) := by
  let y : D p := ⟨single (-1) 1, _, bound_single _ _⟩
  refine isUnit_iff_exists_inv.mpr ⟨y,Subtype.ext ?_⟩
  change (incl p PowerSeries.X).val * single (-1) 1 = 1
  have t : inj p PowerSeries.X = single 1 1 := PowerSeries.coe_X
  rw [val_incl,PowerSeries.map_X, t,single_mul_single]
  norm_num

structure Head (x : Laurent p) (i : ℤ) (a : ℚ_[p]) : Prop where
  ord : x.orderTop = i
  leading : x.leadingCoeff = a

variable {i j : ℤ} {a b : ℚ_[p]}

theorem Head.ne (h : Head x i a) : x ≠ 0 :=
  orderTop_ne_top.mp (by rw [h.ord]; exact WithTop.coe_ne_top)

private theorem coeff_ord (h : x.orderTop = i) : x.coeff i = x.leadingCoeff := by
  have ne : x ≠ 0 := orderTop_ne_top.mp (by rw [h]; exact WithTop.coe_ne_top)
  rw [leadingCoeff_eq, WithTop.coe_eq_coe.mp ((order_eq_orderTop_of_ne_zero ne).trans h)]

theorem Head.coeff (h : Head x i a) : x.coeff i = a :=
  (coeff_ord h.ord).trans h.leading

theorem Head.lt (h : Head x i a) (l : j < i) : x.coeff j = 0 :=
  coeff_eq_zero_of_lt_orderTop (by rw [h.ord]; exact WithTop.coe_lt_coe.mpr l)

theorem Head.of_coeff (c : x.coeff i = a) (ne : a ≠ 0)
    (z : ∀ j, j < i → x.coeff j = 0) : Head x i a := by
  have h : x.orderTop = i :=
    orderTop_eq_of_le (show x.coeff i ≠ 0 from c.symm ▸ ne)
      (fun j hj => le_of_not_gt fun l => hj (z j l))
  exact ⟨h,(coeff_ord h).symm.trans c⟩

theorem Head.const (ne : a ≠ 0) : Head (C a : Laurent p) 0 a :=
  ⟨orderTop_single ne, leadingCoeff_of_single⟩

theorem Head.one : Head (1 : Laurent p) 0 1 := by simpa only [map_one] using
  (Head.const (p := p) one_ne_zero)

theorem Head.mul (h : Head x i a) (k : Head y j b) : Head (x*y) (i+j) (a*b) :=
  ⟨by rw [orderTop_mul,h.ord,k.ord,WithTop.coe_add],
    by rw [leadingCoeff_mul,h.leading,k.leading]⟩

theorem Head.div (h : Head x i a) (k : Head y j b) : Head (x/y) (i-j) (a/b) := by
  let z := x/y
  have ne := div_ne_zero h.ne k.ne
  have hz : Head z z.order z.leadingCoeff := ⟨(order_eq_orderTop_of_ne_zero ne).symm,rfl⟩
  have g := hz.mul k
  rw [show z*y=x from div_mul_cancel₀ _ k.ne] at g
  rw [WithTop.coe_eq_coe.mp (h.ord.symm.trans g.ord), h.leading.symm.trans g.leading,
    add_sub_cancel_right, mul_div_cancel_right₀ _ (show b ≠ 0 by
      rw [← k.leading]; exact leadingCoeff_ne_zero.mpr k.ne)]
  exact hz

theorem Head.sub (h : Head x i a) (k : Head y j b) (l : i < j) : Head (x-y) i a :=
  let lt : x.orderTop < y.orderTop := by rw [h.ord,k.ord]; exact WithTop.coe_lt_coe.mpr l
  ⟨(orderTop_sub lt).trans h.ord, (leadingCoeff_sub lt).trans h.leading⟩

theorem Head.sub_C (h : Head x i a) (b : ℚ_[p]) (l : i < 0) : Head (x-C b) i a := by
  by_cases z : b=0
  · rwa [z,map_zero,sub_zero]
  · exact h.sub (Head.const z) l

theorem Head.sub_mul (h : Head x i a) (k : Head y j b) (c : ℚ_[p]) (l : i < j) :
    Head (x-C c*y) i a := by
  by_cases z : c=0
  · rwa [z,map_zero,zero_mul,sub_zero]
  · exact h.sub ((Head.const z).mul k) (by omega)

theorem Head.double (h : Head x i a) : Head (σ x) (2*i) a := by
  refine Head.of_coeff (by rw [σ_coeff,h.coeff])
    (by rw [← h.leading]; exact leadingCoeff_ne_zero.mpr h.ne) ?_
  intro j hj
  by_cases d : 2 ∣ j
  · obtain ⟨m,rfl⟩ := d
    rw [σ_coeff,h.lt (by omega)]
  · exact σ_coeff_of_not_dvd d

theorem Head.diff (h : Head x i a) (l : i < 0) : Head (σ x - x) (2*i) a :=
  h.double.sub h (by omega)

theorem Head.integral {f : D p} (h : Head f.val i 1) (hf : IsUnit f) :
    f.val ∈ Disk.integral p := by
  have := unit_bound hf
  rw [h.leading,norm_one] at this
  exact this

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
