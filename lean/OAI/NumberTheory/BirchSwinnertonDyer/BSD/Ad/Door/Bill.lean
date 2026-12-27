module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Height accounting for gates

A bill is an additive log-cost at each rational place (finite support).
We test a bound on every conjugate, hence may use arithmetic of arbitrary
degrees. Inversion uses the product formula on the rational product of the
distinct conjugates, with loss in total the orbit cardinality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Filter
local notation "Ω" => AlgebraicClosure ℚ

abbrev Bill := Place ℚ →₀ ℝ

def fee : Bill →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ => 1)

lemma fee_eq (h : Bill) : fee h = ∑ᶠ v, h v := by
  rw [finsum_eq_sum_of_support_subset _ (s := h.support)
    (fun _ hx => Finsupp.mem_support_iff.mpr hx)]
  simp [fee,Finsupp.linearCombination_apply,Finsupp.sum]

lemma fee_nonneg {h : Bill} (hh : 0 ≤ h) : 0 ≤ fee h := by
  rw [fee_eq]; exact finsum_nonneg hh

lemma fee_mono : Monotone fee := by
  intro _ _ h
  rw [← sub_nonneg,← map_sub]
  exact fee_nonneg (sub_nonneg.mpr h)

/-- Archimedean charge only. -/
def spike : Bill := .single (.infinite ratInf) 1
lemma spike_nonneg : 0 ≤ spike := Finsupp.single_nonneg.mpr zero_le_one

@[simp] lemma spike_fin (v : FPlace ℚ) : spike (.finite v) = 0 := by simp [spike]

@[simp] lemma spike_inf (v : IPlace ℚ) : spike (.infinite v) = 1 := by
  rw [Subsingleton.elim v ratInf]; simp [spike]

@[simp] lemma fee_spike : fee spike = 1 := by simp [fee,spike]

lemma spike_le (v : Place ℚ) : spike v ≤ 1 := by cases v <;> simp

def ab (v : Place ℚ) (g : GalAbs ℚ) : AbsoluteValue Ω ℝ :=
  v.absClosure.comp g.toAlgHom.toRingHom.injective

lemma ab_eq (v : Place ℚ) (g : GalAbs ℚ) (x : Ω) : ab v g x = v.absClosure (g x) := rfl
lemma ab_arch (g : GalAbs ℚ) (x : Ω) :
    ab (.infinite ratInf) g x = ‖qbarComplex (g x)‖ := rfl

lemma ab_nonarch (v : FPlace ℚ) (g : GalAbs ℚ) : IsNonarchimedean (ab (.finite v) g) := by
  intro x y
  rw [ab_eq, map_add]
  exact v.isNonarchimedean_absClosure ..

/-- A local bound, in log form. -/
def LB (v : Place ℚ) (g : GalAbs ℚ) (x : Ω) (a : ℝ) : Prop :=
  ab v g x ≤ Real.exp a

namespace LB
variable {v : Place ℚ} {g : GalAbs ℚ} {x y : Ω} {a b : ℝ}

lemma mono (h : LB v g x a) (e : a ≤ b) : LB v g x b := le_trans h (Real.exp_le_exp.mpr e)

lemma zero : LB v g 0 a := by rw [LB,map_zero]; positivity
lemma one : LB v g 1 0 := by simp [LB]

lemma neg (h : LB v g x a) : LB v g (-x) a := by rw [LB,AbsoluteValue.map_neg]; exact h

lemma mul (h : LB v g x a) (k : LB v g y b) : LB v g (x*y) (a+b) := by
  rw [LB,map_mul,Real.exp_add]
  exact mul_le_mul h k ((ab v g).nonneg _) (by positivity)

lemma pow (h : LB v g x a) (n : ℕ) : LB v g (x^n) (n*a) := by
  rw [LB,map_pow,Real.exp_nat_mul]
  exact pow_le_pow_left₀ ((ab v g).nonneg _) h n

lemma add_fin {w : FPlace ℚ} (h : LB (.finite w) g x a) (k : LB (.finite w) g y a) :
    LB (.finite w) g (x+y) a :=
  le_trans (ab_nonarch w g x y) (max_le h k)

lemma add (h : LB v g x a) (k : LB v g y a) : LB v g (x+y) (a + spike v) := by
  cases v with
  | finite w => simpa using h.add_fin k
  | infinite w =>
    rw [spike_inf,LB, Real.exp_add]
    refine ((ab _ _).add_le _ _).trans ((add_le_add h k).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)

lemma sum_fin {w : FPlace ℚ} {ι : Type*} {s : Finset ι} {f : ι → Ω}
    (h : ∀ i ∈ s, LB (.finite w) g (f i) a) :
    LB (.finite w) g (∑ i ∈ s, f i) a :=
  Finset.sum_induction f (fun x => LB (.finite w) g x a) (fun _ _ => add_fin) zero h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω}
    (h : ∀ i ∈ s, LB v g (f i) a) (hb : (s.card : ℝ) ≤ Real.exp b) :
    LB v g (∑ i ∈ s, f i) (a + b * spike v) := by
  cases v with
  | finite w => simpa using sum_fin h
  | infinite w =>
    rw [spike_inf,mul_one,LB,Real.exp_add,mul_comm]
    refine ((ab _ _).sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma prod {ι : Type*} {s : Finset ι} {f : ι → Ω} {c : ι → ℝ}
    (h : ∀ i ∈ s, LB v g (f i) (c i)) :
    LB v g (∏ i ∈ s, f i) (∑ i ∈ s, c i) := by
  rw [LB,map_prod,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (ab v g).nonneg _) h

lemma natCast {n : ℕ} (hb : (n : ℝ) ≤ Real.exp b) : LB v g n (b * spike v) := by
  simpa using sum (s := Finset.range n) (v := v) (g := g) (f := fun _ => 1)
    (fun _ _ => one) (by simpa using hb)

lemma intCast {n : ℤ} (hb : |(n : ℝ)| ≤ Real.exp b) : LB v g n (b * spike v) := by
  cases n with
  | ofNat n => exact natCast (by simpa using hb)
  | negSucc n =>
    rw [Int.cast_negSucc]
    rw [Int.cast_negSucc,abs_neg,abs_of_nonneg (by positivity)] at hb
    exact neg (natCast hb)

end LB

def Covered (x : Ω) (h : Bill) : Prop := ∀ v g, LB v g x (h v)

namespace Covered
variable {x y : Ω} {h k : Bill}

lemma mono (hx : Covered x h) (e : h ≤ k) : Covered x k :=
  fun v g => (hx v g).mono (e v)

lemma zero : Covered 0 h := fun _ _ => .zero
lemma one : Covered 1 0 := fun _ _ => .one

lemma mul (hx : Covered x h) (hy : Covered y k) : Covered (x*y) (h+k) :=
  fun v g => (hx v g).mul (hy v g)

lemma neg (hx : Covered x h) : Covered (-x) h :=
  fun v g => (hx v g).neg

lemma pow (hx : Covered x h) (n : ℕ) : Covered (x^n) ((n:ℝ) • h) :=
  fun v g => (hx v g).pow n

lemma add (hx : Covered x h) (hy : Covered y h) : Covered (x+y) (h + spike) :=
  fun v g => (hx v g).add (hy v g)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω} {b : ℝ}
    (hx : ∀ i ∈ s, Covered (f i) h) (hb : (s.card : ℝ) ≤ Real.exp b) :
    Covered (∑ i ∈ s, f i) (h + b • spike) :=
  fun v g => LB.sum (fun i hi => hx i hi v g) hb

lemma natCast {n : ℕ} {b : ℝ} (hb : (n : ℝ) ≤ Real.exp b) : Covered n (b • spike) :=
  fun _ _ => LB.natCast hb

lemma intCast {n : ℤ} {b : ℝ} (hb : |(n : ℝ)| ≤ Real.exp b) : Covered n (b • spike) :=
  fun _ _ => LB.intCast hb

end Covered

open scoped Topology

lemma finite_range_gal {X : Type*} {f : GalAbs ℚ → X}
    (h : ∀ g, ∀ᶠ g' in 𝓝 g, f g' = f g) : (Set.range f).Finite := by
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun g =>
    tendsto_const_nhds.congr' ((h g).mono fun _ => Eq.symm)
  exact (isCompact_range hc).finite_of_discrete

lemma conjugates_fin (x : Ω) : (Set.range fun g : GalAbs ℚ => g x).Finite :=
  finite_range_gal fun g => gal_eventually_eq g x

def conjugates (x : Ω) := (conjugates_fin x).toFinset

lemma mem_conjugates {x y : Ω} : y ∈ conjugates x ↔ ∃ g : GalAbs ℚ, g x = y :=
  Set.Finite.mem_toFinset _

lemma conjugates_mem (x : Ω) (g : GalAbs ℚ) : g x ∈ conjugates x :=
  mem_conjugates.mpr ⟨g,rfl⟩

private lemma exists_cover_single (x : Ω) :
    ∃ h : Bill, 0 ≤ h ∧ ∀ v : Place ℚ, v.absClosure x ≤ Real.exp (h v) := by
  let f (v : Place ℚ) := Real.log (max 1 (v.absClosure x))
  have hs : (Function.support f).Finite := by
    change ∀ᶠ v in cofinite, f v = 0
    rw [Place.eventually_cofinite_iff]
    filter_upwards [FPlace.eventually_prolong_le_one x] with v hv
    exact (show Real.log _ = 0 by rw [max_eq_left (show (Place.finite v).absClosure x ≤ 1 from hv), Real.log_one])
  refine ⟨Finsupp.ofSupportFinite f hs,fun v => Real.log_nonneg (le_max_left _ _),fun v => ?_⟩
  change _ ≤ Real.exp (Real.log _)
  rw [Real.exp_log (by positivity)]
  exact le_max_right _ _

lemma exists_cover (x : Ω) : ∃ h : Bill, 0 ≤ h ∧ Covered x h := by
  choose f hf he using exists_cover_single
  refine ⟨∑ y ∈ conjugates x, f y, Finset.sum_nonneg fun y _ => hf y, fun v g => ?_⟩
  have h := Finset.single_le_sum (f := f) (fun y _ => hf y) (conjugates_mem x g)
  exact (he (g x) v).trans (Real.exp_le_exp.mpr (h v))

lemma exists_cover_many {ι : Type*} [Finite ι] (x : ι → Ω) :
    ∃ h : Bill, 0 ≤ h ∧ ∀ i, Covered (x i) h := by
  let := Fintype.ofFinite ι
  choose f hf he using fun i => exists_cover (x i)
  exact ⟨∑ i, f i, Finset.sum_nonneg fun i _ => hf i, fun i =>
    (he i).mono (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))⟩
lemma prod_conjugates_rat (x : Ω) :
    (∏ y ∈ conjugates x, y) ∈ Set.range (algebraMap ℚ Ω) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  rw [map_prod]
  have aux (f : GalAbs ℚ) : ∀ y ∈ conjugates x, f y ∈ conjugates x := by
    intro y hy
    obtain ⟨h,rfl⟩ := mem_conjugates.mp hy
    exact mem_conjugates.mpr ⟨f*h,rfl⟩
  exact Finset.prod_bij _ (aux g) (fun _ _ _ _ e => g.injective e)
    (fun y hy => ⟨_,aux g.symm y hy,g.apply_symm_apply y⟩) (fun _ _ => rfl)

/-- Invert with total loss the number of conjugates. -/
lemma Covered.inverse {x : Ω} {h : Bill} (hx : Covered x h) (hh : 0 ≤ h) :
    ∃ k : Bill, 0 ≤ k ∧ Covered x⁻¹ k ∧ fee k ≤ (conjugates x).card * fee h := by
  by_cases h0 : x = 0
  · exact ⟨0,le_rfl,by rw [h0,inv_zero]; exact .zero,by
      rw [map_zero]; exact mul_nonneg (by positivity) (fee_nonneg hh)⟩
  obtain ⟨q,hq⟩ := prod_conjugates_rat x
  let l : Bill := .ofSupportFinite _ (Place.hasFiniteSupport_log_norm q)
  have hl : fee l = 0 := by
    rw [fee_eq]; simpa only [Place.localDegree_rat,Nat.cast_one,one_mul] using! Place.product_formula_log q
  let k : Bill := ((conjugates x).card : ℝ) • h - l
  have hk (v : Place ℚ) : k v =
      ∑ y ∈ conjugates x, (h v - Real.log (v.absClosure y)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    change _ - Real.log (v.abs q) = _
    rw [← v.absClosure_algebraMap, hq, map_prod, Real.log_prod]
    · rfl
    · intro y hy
      obtain ⟨g,rfl⟩ := mem_conjugates.mp hy
      exact (v.absClosure.pos ((map_ne_zero g).mpr h0)).ne'
  have hp (v : Place ℚ) (y : Ω) (hy : y ∈ conjugates x) :
      0 ≤ h v - Real.log (v.absClosure y) := by
    obtain ⟨g,rfl⟩ := mem_conjugates.mp hy
    rw [sub_nonneg,Real.log_le_iff_le_exp (v.absClosure.pos ((map_ne_zero g).mpr h0))]
    exact hx v g
  refine ⟨k,fun v => hk v ▸ Finset.sum_nonneg (hp v), ?_, by simp [k,hl]⟩
  intro v g
  rw [LB, ← Real.log_le_iff_le_exp ((ab v g).pos (inv_ne_zero h0)),
    map_inv₀,Real.log_inv, hk v]
  refine le_trans ?_ (Finset.single_le_sum (hp v) (conjugates_mem x g))
  rw [ab_eq,sub_eq_add_neg]
  exact le_add_of_nonneg_left (hh v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
