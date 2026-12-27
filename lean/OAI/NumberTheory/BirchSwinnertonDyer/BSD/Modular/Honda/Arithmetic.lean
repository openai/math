module
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Expand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Filter.Cofinite

/-!
# Local arithmetic, including an Eisenstein theorem, for complex coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

variable {x : ℂ}

def ints : Subring ℂ := (Int.castRingHom ℂ).range

def rats : Subring ℂ := (Rat.castHom ℂ).range

lemma mem_ints : x ∈ ints ↔ ∃ z : ℤ, ↑z = x := .rfl

lemma mem_rats : x ∈ rats ↔ ∃ q : ℚ, ↑q = x := .rfl

lemma rats_cast (q : ℚ) : (q : ℂ) ∈ rats := ⟨_,rfl⟩

lemma rats_inv : x ∈ rats → x⁻¹ ∈ rats := by
  rintro ⟨q,rfl⟩; exact ⟨q⁻¹,map_inv₀ ..⟩

lemma ints_le (S : Subring ℂ) : ints ≤ S := by
  rintro _ ⟨n,rfl⟩; exact intCast_mem S n

variable (p : Nat.Primes)

lemma cne : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero

def loc : Subring ℂ where
  carrier := {x | ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ x * b = a}
  zero_mem' := ⟨0,1,by simp⟩
  one_mem' := ⟨1,1,by simp⟩
  neg_mem' := by
    rintro x ⟨a,b,h,e⟩; exact ⟨-a,b,h,by simp [e]⟩
  add_mem' := by
    rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
    refine ⟨a*d+c*b,b*d,by simp [h,k],?_⟩
    push_cast; rw [← e,← g]; ring
  mul_mem' := by
    rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
    refine ⟨a*c,b*d,by simp [h,k],?_⟩
    push_cast; rw [← e,← g]; ring

lemma mem_loc : x ∈ loc p ↔ ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ x * b = a := .rfl

lemma loc_rats : loc p ≤ rats := by
  rintro x ⟨a,b,h,e⟩
  have hb : (b : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by rintro rfl; simp at h)
  exact mem_rats.mpr ⟨a/b,by push_cast; exact ((eq_div_iff hb).mpr e).symm⟩

lemma loc_inv_int {b : ℤ} (h : (b : ZMod p) ≠ 0) : (b : ℂ)⁻¹ ∈ loc p := by
  have hb : (b : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by rintro rfl; simp at h)
  exact ⟨1,b,h,by simp [hb]⟩

lemma loc_inv_nat {n : ℕ} (h : ¬ p.val ∣ n) : (n : ℂ)⁻¹ ∈ loc p := by
  simpa using loc_inv_int p (b := n) (by simp [ZMod.natCast_eq_zero_iff,h])

lemma loc_eventually (hx : x ∈ rats) : ∀ᶠ p in cofinite, x ∈ loc p := by
  obtain ⟨q,rfl⟩ := mem_rats.mp hx
  have : ∀ᶠ p : Nat.Primes in cofinite, q.den < p.val :=
    (Function.Injective.tendsto_cofinite Subtype.val_injective)
      ((eventually_cofinite.mpr (by
        change Set.Finite {n | ¬ q.den < n}; simpa only [not_lt] using! Set.finite_Iic q.den)))
  filter_upwards [this] with p hp
  rw [Rat.cast_def,div_eq_mul_inv]
  exact mul_mem (intCast_mem ..) (loc_inv_nat p (Nat.not_dvd_of_pos_of_lt q.den_pos hp))

lemma ints_of_loc (hx : ∀ p, x ∈ loc p) : x ∈ ints := by
  obtain ⟨q,rfl⟩ := mem_rats.mp (loc_rats ⟨2,Nat.prime_two⟩ (hx _))
  by_cases h : q.den = 1
  · exact mem_ints.mpr ⟨q.num,by
      simpa only [Rat.cast_intCast] using congrArg (fun t : ℚ => (t : ℂ)) (Rat.coe_int_num_of_den_eq_one h)⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨a,b,hb,e⟩ := (mem_loc ⟨p,hp⟩).mp (hx _)
  have hb' : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hb)
  have : q = Rat.divInt a b := by
    apply Rat.cast_injective (α := ℂ)
    simpa [Rat.divInt_eq_div] using (eq_div_iff hb').mpr e
  rw [this] at hd
  exact (hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (dvd_trans (Int.ofNat_dvd.mpr hd) (Rat.den_dvd a b)))).elim

def den : Submonoid ℤ where
  carrier := {b | (b : ZMod p) ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [_root_.Set.mem_ofPred_eq,Int.cast_mul]
    exact mul_ne_zero ha hb

instance : IsLocalization (den p) (loc p) where
  map_units := by
    rintro ⟨b,h⟩
    have hb : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by
      rintro rfl; change ((0:ℤ) : ZMod p) ≠ 0 at h; simp at h)
    refine isUnit_iff_exists_inv.mpr ⟨⟨_,loc_inv_int p h⟩, ?_⟩
    ext; simp [hb]
  surj := by
    rintro ⟨x,a,b,h,e⟩
    exact ⟨⟨a,b,h⟩,Subtype.ext (by simpa)⟩
  exists_of_eq := by
    intro a b h
    exact ⟨1, by simpa using h⟩

def residue : loc p →+* ZMod p :=
  IsLocalization.lift (M := den p) (g := Int.castRingHom _) (fun b => isUnit_iff_ne_zero.mpr b.prop)

/-- p-divisible rationals at p. -/
def small : AddSubgroup ℂ where
  carrier := {x | x / p.val ∈ loc p}
  add_mem' := by
    intro a b ha hb
    change (a + b) / p.val ∈ loc p
    rw [add_div]
    exact add_mem ha hb
  zero_mem' := by simp
  neg_mem' := by simp [neg_div]

lemma mem_small : x ∈ small p ↔ x / p.val ∈ loc p := .rfl

lemma mul_small {y : ℂ} (hx : x ∈ loc p) (hy : y ∈ small p) : x*y ∈ small p := by
  rw [mem_small,mul_div_assoc]
  exact mul_mem hx hy

lemma small_loc (hx : x ∈ small p) : x ∈ loc p := by
  rw [← div_mul_cancel₀ x (cne p)]
  exact mul_mem hx (natCast_mem ..)

lemma small_of_residue_zero (x : loc p) (h : residue p x = 0) :
    (x : ℂ) ∈ small p := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (den p) x
  obtain ⟨c,rfl⟩ : (p.val : ℤ) ∣ a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      simpa [h] using congrArg (residue p) e.symm)
  refine (mem_small p).mpr ⟨c,b,b.prop,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff (cne p)]
  rw [mul_comm (c : ℂ)]
  simpa using congrArg Subtype.val e

lemma small_factorial {n : ℕ} (hn : 0 < n) :
    (p.val : ℂ)^n / n.factorial ∈ small p := by
  obtain ⟨e,b,h,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p p.prop.ne_one
  have he : e < n := by
    have h0 : b ≠ 0 := by rintro rfl; simp at h
    simpa only [hb,padicValNat.mul (pow_ne_zero e p.prop.ne_zero) h0,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd h, add_zero] using
      padicValNat_factorial_lt_of_ne_zero p hn.ne'
  rw [mem_small,hb,Nat.cast_mul,Nat.cast_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  convert mul_mem (pow_mem (natCast_mem (loc p) p.val) k) (loc_inv_nat p h) using 1
  rw [pow_add,pow_succ]
  rw [mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ (cne p)),mul_div_assoc,
    mul_div_cancel_left₀ _ (cne p),div_eq_mul_inv]

/-! ### Power series arithmetic -/

open PowerSeries

variable {f g : ℂ⟦X⟧} {R : Subring ℂ}

def swarm (R : Subring ℂ) : Subring ℂ⟦X⟧ := (PowerSeries.map R.subtype).range

lemma mem_swarm : f ∈ swarm R ↔ ∀ n, coeff n f ∈ R := by
  constructor
  · rintro ⟨f,rfl⟩ n; rw [coeff_map]; exact Subtype.property _
  · intro h
    refine ⟨mk (fun n => ⟨_, h n⟩),?_⟩
    ext; simp

lemma swarm_mono {S : Subring ℂ} (h : R ≤ S) : swarm R ≤ swarm S :=
  fun _ hf => mem_swarm.mpr fun n => h (mem_swarm.mp hf n)

lemma C_swarm (hx : x ∈ R) : C x ∈ swarm R :=
  ⟨C ⟨_, hx⟩,by simp⟩

lemma X_swarm (R : Subring ℂ) : X ∈ swarm R :=
  ⟨X,by simp⟩

/-- Substitution, to be used when the inner series has constant term zero. -/
def chain (f g : ℂ⟦X⟧) : ℂ⟦X⟧ := f.subst g

lemma coeff_chain (h : constantCoeff g = 0) (n : ℕ) :
    coeff n (chain f g) = ∑ d ∈ Finset.range (n+1), coeff d f * coeff n (g^d) := by
  rw [chain,coeff_subst' (.of_constantCoeff_zero h)]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  simp only [Function.mem_support, smul_eq_mul] at hd
  simp only [Finset.mem_coe,Finset.mem_range]
  by_contra! hh
  have e : coeff n (g^d) = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) d) n hh
  simp [e] at hd

lemma chain_swarm (h : constantCoeff g = 0)
    (hf : f ∈ swarm R) (hg : g ∈ swarm R) : chain f g ∈ swarm R := by
  refine mem_swarm.mpr fun n => ?_
  rw [coeff_chain h]
  exact sum_mem fun d _ => mul_mem (mem_swarm.mp hf d) (mem_swarm.mp (pow_mem hg d) n)

lemma chain_expand (f : ℂ⟦X⟧) {k : ℕ} (h : k ≠ 0) :
    chain f (X^k) = expand k h f := (expand_apply k h f).symm

lemma coeff_chain_diff (f : ℂ⟦X⟧) {g' : ℂ⟦X⟧}
    (h : constantCoeff g = 0) (h' : constantCoeff g' = 0)
    (n : ℕ) (hn : 0 < n) (e : ∀ i < n, coeff i g = coeff i g') :
    coeff n (chain f g) - coeff n (chain f g') =
    coeff 1 f * (coeff n g - coeff n g') := by
  rw [coeff_chain h,coeff_chain h',← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [pow_one,pow_one,mul_sub]
  · intro d _ hd
    rw [← mul_sub,← map_sub]
    have hdvd : X ^ (n+1) ∣ g^d - g'^d := by
      rw [← geom_sum₂_mul, add_comm n 1, pow_add, pow_one]
      apply mul_dvd_mul
      · rw [X_dvd_iff,map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [map_mul,map_pow,map_pow,h,h']
        by_cases hi0 : i = 0
        · rw [zero_pow (show d - 1 - i ≠ 0 by omega),mul_zero]
        · rw [zero_pow hi0,zero_mul]
      · exact X_pow_dvd_iff.mpr fun i hi => by rw [map_sub,e i hi,sub_self]
    rw [X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self _),mul_zero]

/-- A generic triangular inverse observation. -/
lemma chain_recover (S : AddSubgroup ℂ) (f : ℂ⟦X⟧)
    (hback : ∀ z : ℂ, coeff 1 f * z ∈ S → z ∈ S)
    (hfwd : ∀ u : ℂ⟦X⟧, constantCoeff u = 0 → (∀ i, coeff i u ∈ S) →
      ∀ i, coeff i (chain f u) ∈ S)
    (h : constantCoeff g = 0) (hfg : ∀ i, coeff i (chain f g) ∈ S) :
    ∀ i, coeff i g ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,h]
    let g' : ℂ⟦X⟧ := mk fun i => if i < n then coeff i g else 0
    have h' : constantCoeff g' = 0 := by
      rw [← coeff_zero_eq_constantCoeff,coeff_mk]; simp [h]
    have cg' : coeff n g' = 0 := by simp [g']
    apply hback
    rw [← sub_zero (coeff n g),← cg',
      ← coeff_chain_diff f h h' n (by omega) (fun i hi => by simp [g',hi])]
    refine sub_mem (hfg _) (hfwd g' h' (fun i => ?_) _)
    rw [coeff_mk]; split
    · exact ih i ‹_›
    · exact zero_mem _

lemma swarm_of_chain (h : constantCoeff g = 0)
    (hf : f ∈ swarm R) (hne : coeff 1 f ≠ 0) (hi : (coeff 1 f)⁻¹ ∈ R)
    (hm : chain f g ∈ swarm R) : g ∈ swarm R := by
  apply mem_swarm.mpr
  refine chain_recover R.toAddSubgroup f (fun z hz => ?_)
    (fun _ hu he => mem_swarm.mp (chain_swarm hu hf (mem_swarm.mpr he))) h
    (mem_swarm.mp hm)
  change z ∈ R
  rw [← inv_mul_cancel_left₀ hne z]
  exact mul_mem hi hz

lemma chain_small (hf0 : constantCoeff f = 0)
    (hf : ∀ n : ℕ, coeff n f * n.factorial ∈ loc p)
    (h : constantCoeff g = 0)
    (hg : ∀ i, coeff i g ∈ small p) (i : ℕ) :
    coeff i (chain f g) ∈ small p := by
  let u := C (p.val : ℂ)⁻¹ * g
  have hu : u ∈ swarm (loc p) := by
    refine mem_swarm.mpr fun n => ?_
    rw [coeff_C_mul,← div_eq_inv_mul]
    exact hg n
  have e : C (p.val : ℂ) * u = g := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (cne p),map_one,one_mul]
  rw [coeff_chain h]
  refine sum_mem fun d _ => ?_
  by_cases hd : d = 0
  · simp [hd,hf0]
  rw [← e,mul_pow,← map_pow,coeff_C_mul,mul_left_comm _ _ (coeff i _)]
  rw [← div_mul_cancel₀ ((p.val : ℂ)^d) (Nat.cast_ne_zero.mpr d.factorial_ne_zero)]
  convert mul_small p
    (mul_mem (hf d) (mem_swarm.mp (pow_mem hu d) i)) (small_factorial p (Nat.pos_of_ne_zero hd))
    using 1
  ring

end BSD.Modular.Honda

/-! ### Eisenstein integrality -/

namespace BSD.Modular.Honda

open PowerSeries
open Polynomial (aeval derivative)

variable {x y : ℂ⟦X⟧}

private lemma separable {S : Subalgebra ℚ ℂ⟦X⟧} (h : IsAlgebraic S y) :
    ∃ P : Polynomial S, Polynomial.aeval y P = 0 ∧ Polynomial.aeval y (derivative P) ≠ 0 := by
  have : IsAddTorsionFree S := .of_module_rat _
  obtain ⟨P,hp,he⟩ := h
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h : derivative P = 0
    · exfalso
      rw [Polynomial.eq_C_of_derivative_eq_zero h, Polynomial.aeval_C] at he
      exact hp ((Polynomial.eq_C_of_derivative_eq_zero h).trans (by
        rw [show P.coeff 0 = 0 from Subtype.ext he,map_zero]))
    by_cases h' : Polynomial.aeval y (derivative P) = 0
    · exact ih (derivative P).natDegree (hd ▸ Polynomial.natDegree_derivative_lt
        (mt Polynomial.derivative_eq_zero.mpr h)) _ h h' rfl
    · exact ⟨P,he,h'⟩

lemma coeff_mul_of_orders {i j : ℕ} (hx : ∀ a < i, coeff a x = 0)
    (hy : ∀ b < j, coeff b y = 0) :
    coeff (i+j) (x*y) = coeff i x * coeff j y := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (i,j) (by simp)]
  rintro ⟨a,b⟩ h e
  simp at h ⊢
  by_cases ha : a < i
  · exact Or.inl (hx _ ha)
  · apply Or.inr
    exact hy _ (by by_contra! hh; exact e (Prod.ext (by dsimp; omega) (by dsimp; omega)))

variable {S : Subalgebra ℚ ℂ⟦X⟧}

private lemma recursion {P : Polynomial S} (hP : Polynomial.aeval y P = 0)
    {k : ℕ} (hk : ∀ i < k, coeff i (Polynomial.aeval y (derivative P)) = 0)
    (hne : coeff k (Polynomial.aeval y (derivative P)) ≠ 0) {R : Subring ℂ}
    (he : (coeff k (Polynomial.aeval y (derivative P)))⁻¹ ∈ R)
    (hcl : ∀ v ∈ swarm R, Polynomial.aeval v P ∈ swarm R)
    (hb : ∀ i ≤ k, coeff i y ∈ R) :
    y ∈ swarm R := by
  apply mem_swarm.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ k
    · exact hb n hn
    let v : ℂ⟦X⟧ := mk fun i => if i < n then coeff i y else 0
    have hv : v ∈ swarm R := by
      refine mem_swarm.mpr fun i => ?_
      rw [coeff_mk]
      split
      · exact ih i ‹_›
      · exact zero_mem _
    have lo : ∀ i < n, coeff i (v-y) = 0 := fun i hi => by simp [v,hi]
    have lead : coeff n (v-y) = -coeff n y := by simp [v]
    obtain ⟨c,eqn⟩ := (P.map (algebraMap S ℂ⟦X⟧)).exists_mul_sq_add_linear_part_eq_eval_add y (v-y)
    rw [Polynomial.derivative_map,Polynomial.eval_map_algebraMap,Polynomial.eval_map_algebraMap,
      Polynomial.eval_map_algebraMap,hP, add_zero,add_sub_cancel] at eqn
    have low2 : coeff (k+n) (c*(v-y)^2) = 0 := by
      have : X^(n*2) ∣ c*(v-y)^2 := by
        rw [pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_pow_dvd_iff.mpr lo) 2) c
      exact X_pow_dvd_iff.mp this _ (by omega)
    have hres := mem_swarm.mp (hcl v hv) (k+n)
    rw [← eqn,map_add,low2,zero_add, coeff_mul_of_orders hk lo,lead] at hres
    simpa [inv_mul_cancel_left₀ hne] using neg_mem (mul_mem he hres)

def Guarded (x : ℂ⟦X⟧) : Prop :=
  ∀ᶠ p in cofinite, x ∈ swarm (loc p)

lemma Guarded.rational (hx : Guarded x) : x ∈ swarm rats := by
  obtain ⟨p,h⟩ := hx.exists
  exact swarm_mono (loc_rats p) h

lemma Guarded.of_adjoin (hx : Guarded x)
    (hy : y ∈ Algebra.adjoin ℚ ({x} : Set ℂ⟦X⟧)) : Guarded y := by
  induction hy using Algebra.adjoin_induction with
  | mem _ h =>
    obtain rfl := Set.mem_singleton_iff.mp h; exact hx
  | algebraMap r =>
    filter_upwards [loc_eventually (rats_cast r)] with p hp
    have e : algebraMap ℚ ℂ⟦X⟧ = C.comp (Rat.castHom ℂ) := Subsingleton.elim ..
    rw [e]
    exact C_swarm hp
  | add _ _ _ _ h g => exact (h.and g).mono fun p t => add_mem t.1 t.2
  | mul _ _ _ _ h g => exact (h.and g).mono fun p t => mul_mem t.1 t.2

private lemma stable (P : Polynomial S)
    {ι : Type*} (R : ι → Subring ℂ) (l : Filter ι)
    (hs : ∀ z ∈ S, ∀ᶠ i in l, z ∈ swarm (R i)) :
    ∀ᶠ i in l, ∀ v ∈ swarm (R i), Polynomial.aeval v P ∈ swarm (R i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    filter_upwards [hp,hq] with p hp hq v hv
    rw [map_add]
    exact add_mem (hp v hv) (hq v hv)
  | monomial n a =>
    filter_upwards [hs a a.prop] with p hp v hv
    rw [Polynomial.aeval_monomial]
    exact mul_mem hp (pow_mem hv n)

lemma guarded_of_algebraic (h : IsAlgebraic S y)
    (hs : ∀ z ∈ S, Guarded z)
    (hy : y ∈ swarm rats) : Guarded y := by
  obtain ⟨P,hp,hne⟩ := separable h
  let e := Polynomial.aeval y (derivative P)
  have he : e ∈ swarm rats := by
    have hs' := stable (derivative P) (fun _ => rats) (pure ()) (fun z hz =>
      .of_forall fun _ => (hs z hz).rational)
    exact (eventually_pure.mp hs') _ hy
  let k := e.order.toNat
  have hk : ∀ i < k, coeff i e = 0 := fun i hi =>
    coeff_of_lt_order _ (lt_of_lt_of_le (show (i : ℕ∞) < k by exact_mod_cast hi)
      (_root_.ENat.natCast_toNat_le_self _))
  have hb : ∀ᶠ p in cofinite, ∀ i : Fin (k+1), coeff i y ∈ loc p :=
    eventually_all.mpr fun i => loc_eventually (mem_swarm.mp hy _)
  filter_upwards [stable P loc cofinite hs,hb,
    loc_eventually (rats_inv (mem_swarm.mp he k))] with p hcl hb hi
  exact recursion hp hk (coeff_order hne) hi hcl
    (fun i h => hb ⟨i,Nat.lt_succ_of_le h⟩)

/-- A two-series form useful for both function fields and curves. -/
lemma guarded_of_pair (hx : Guarded x) (hy : y ∈ swarm rats)
    (ht : Transcendental ℚ x)
    (hd : ¬AlgebraicIndependent ℚ (fun i : Option Unit => i.elim y (fun _ => x))) :
    Guarded y := by
  have ha : AlgebraicIndependent ℚ (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  rw [ha.option_iff_transcendental, Set.range_const, Transcendental, not_not] at hd
  exact guarded_of_algebraic hd (fun _ => hx.of_adjoin) hy

lemma series_transcendental (hne : x ≠ 0) (hz : constantCoeff x = 0) :
    Transcendental ℚ x := fun h =>
  ((h.isIntegral.isUnit hne).map constantCoeff).ne_zero hz

lemma guarded_of_parameter {A : Type} [CommRing A] [Algebra ℚ A]
    (hA : Algebra.trdeg ℚ A ≤ 1)
    (f : A →+* ℂ⟦X⟧) (h : ∃ t, f t = X)
    (a : A) (ha : f a ∈ swarm rats) : Guarded (f a) := by
  apply guarded_of_pair (x := X) (.of_forall fun _ => X_swarm _) ha
    (series_transcendental X_ne_zero constantCoeff_X)
  obtain ⟨t,ht⟩ := h
  intro hai
  let g : A →ₐ[ℚ] ℂ⟦X⟧ :=
    { f with
      commutes' := RingHom.congr_fun
        (show f.comp (algebraMap ℚ A) = algebraMap ℚ ℂ⟦X⟧ from Subsingleton.elim ..) }
  have : AlgebraicIndependent ℚ (fun i : Option Unit => i.elim a (fun _ => t)) := by
    apply AlgebraicIndependent.of_comp g
    convert hai using 1
    funext i
    cases i
    · rfl
    · exact ht
  have := this.cardinalMk_le_trdeg.trans hA
  simp at this

end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
