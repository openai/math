import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The two Lee idempotents give filtered coordinates indexed by colorings. Tensor products, splitting
and summation over internal colors respect the filtration.
-/

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Set Finset
open scoped BigOperators

abbrev Color := Bool

def sign : Color → ℂ | true => 1 | false => -1

def leeRoot : Color → ℂ
  | true => ↑(Real.sqrt 2)
  | false => Complex.I*↑(Real.sqrt 2)

@[simp] theorem sign_true : sign true = 1 := rfl

@[simp] theorem sign_false : sign false = -1 := rfl

private theorem sq : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt 2) : ℂ) = 2 := by
  push_cast [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

@[simp] theorem leeRoot_sq (p) : leeRoot p * leeRoot p = 2 * sign p := by
  cases p
  · simp only [leeRoot,sign_false]; calc
      _ = (Complex.I*Complex.I)*((↑(Real.sqrt 2):ℂ)*↑(Real.sqrt 2)) := by ring
      _ = _ := by rw [sq]; simp
  simp only [leeRoot, sign_true, mul_one]; exact sq

@[simp] theorem sign_sq (p) : sign p * sign p = 1 := by cases p <;> simp

@[simp] theorem sign_ne_zero (p) : sign p ≠ 0 := left_ne_zero_of_mul (by simp : sign p * sign p ≠ 0)

@[simp] theorem leeRoot_ne_zero (p) : leeRoot p ≠ 0 :=
  left_ne_zero_of_mul (by rw [leeRoot_sq]; simp : leeRoot p * leeRoot p ≠ 0)

@[simp] theorem sign_not (p) : sign (!p) = -sign p := by cases p <;> simp

@[simp] theorem sign_of_ne (a b) (d : a ≠ b) : sign a = -sign b := by
  cases a <;> cases b <;> simp_all

abbrev Amplitude (A : Type*) := A → ℂ

def pullback {A B : Type*} (f : B→A) : Amplitude A→ₗ[ℂ] Amplitude B :=
  LinearMap.pi fun i => LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (f i)

@[simp] lemma pullback_apply {A B : Type*} (f : B→A) (w : Amplitude A) (b) :
    pullback f w b = w (f b) := rfl
attribute [-simp] sign_of_ne

def dotDegree (a : Bool) : ℤ := if a then 1 else -1

def factor (a : Bool) (p : Color) := if a then sign p / leeRoot p else (leeRoot p)⁻¹

@[simp] lemma factor_unit (p) : factor false p = (leeRoot p)⁻¹ := rfl

@[simp] lemma factor_dot (p) : factor true p = sign p / leeRoot p := rfl

lemma sign_mul_dot (p) : sign p*factor true p = factor false p := by
  rw [factor_dot, factor_unit, mul_div_assoc', sign_sq, one_div]

lemma convolution (a b : Bool) (p) : leeRoot p * factor a p * factor b p = factor (xor a b) p := by
  cases a <;> cases b <;> simp [div_eq_mul_inv, ← mul_assoc]
  all_goals field_simp
  all_goals cases p <;> norm_num

lemma unitFactor_sq (p) : factor false p*factor false p = sign p/2 := by
  simp only [factor_unit, ← mul_inv_rev, leeRoot_sq]; field_simp
  rw [pow_two, sign_sq]

lemma dual (a b : Bool) : ∑ p : Bool, factor (!a) p * factor b p = if a = b then 1 else 0 := by
  have h (p) : factor true p=sign p * factor false p := by simp [div_eq_mul_inv]
  have v (p) : factor true p*factor true p = sign p/2 := by
    rw [h, mul_mul_mul_comm, sign_sq, unitFactor_sq, one_mul]
  have i (p) : factor false p * factor true p= 1/2 := by rw [h,mul_left_comm,unitFactor_sq,← mul_div_assoc,sign_sq]
  have j (p) : factor true p * factor false p = 1/2 := (mul_comm ..).trans (i p)
  cases a <;> cases b <;> rw [Fintype.sum_bool] <;> norm_num [-factor_unit, -factor_dot, v, unitFactor_sq, i, j]

end

end OAI.Geometry.Skein.Lee

/-! Finite filtered at level q. ξ=1 values faithful on such morphisms. -/

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Finset
open scoped BigOperators

abbrev Colors (A : Type*) := A → Color

section
variable {A B C : Type*} [Fintype A] [Fintype B]

def monomial (a : Colors A) : Amplitude (Colors A) := fun p => ∏ i, factor (a i) (p i)

def degree (a : Colors A) : ℤ := ∑ i, dotDegree (a i)

def filtration (A : Type*) [Fintype A] (q : ℤ) : Submodule ℂ (Amplitude (Colors A)) := Submodule.span ℂ {x|∃ a,x=monomial a ∧ degree a≤q}

lemma monomial_mem_filtration (q : ℤ) (a : Colors A) (h : degree a ≤ q) :
    monomial a ∈ filtration A q :=
  Submodule.subset_span (by exact ⟨a, rfl, h⟩)

@[elab_as_elim]
lemma filtration_induct (q) {P : Amplitude (Colors A)→Prop} (z : P 0)
    (d : ∀ a : Colors A, degree a ≤ q → P (monomial a))
    (add : ∀ x y, P x→P y→P (x+y)) (c : ∀ (k : ℂ) x, P x → P (k • x))
    {x : Amplitude (Colors A)} (hx : x ∈ filtration A q) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (by rintro x ⟨a, rfl, h⟩; exact d a h) z (fun x y _ _ => add x y) (fun t x _ => c t x) hx

lemma filtration_mono (A : Type*) [Fintype A] : Monotone (filtration A) := by
  apply fun _ _ h => Submodule.span_mono ?_
  rintro A ⟨a, rfl, v⟩; exact ⟨a, rfl, v.trans h⟩

private lemma productSum [DecidableEq A] (h : A → Color → ℂ) :
    ∑ x : Colors A, ∏ i, h i (x i)=∏ i, ∑ p, h i p := (Fintype.prod_sum h).symm

variable [DecidableEq A]

def coeff (a : Colors A) : Amplitude (Colors A)→ₗ[ℂ] ℂ :=
  (∑ p, monomial (fun i : A => !(a i)) p • LinearMap.proj (R := ℂ) (φ := fun _ : Colors A => ℂ) p)

lemma coeff_apply (a : Colors A) (x) : coeff a x=∑ p, monomial (fun i => !(a i)) p*x p := by
  simp [coeff]

@[simp] lemma coeff_monomial (a b : Colors A) : coeff a (monomial b) = if a = b then 1 else 0 := by
  rw [coeff_apply]; simp only [monomial, ←prod_mul_distrib]
  rw [productSum (h := fun i p => factor (!(a i)) p*factor (b i) p)]; simp_rw [dual]
  split
  · rename_i h; subst b; simp
  rename_i h
  obtain ⟨i, e⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right e)

open Matrix in
lemma monomial_expansion (x : Amplitude (Colors A)) :
    ∑ a : Colors A, coeff a x • monomial a = x := by
  let y : Matrix (Colors A) (Colors A) ℂ := fun i j => monomial j i
  let z : Matrix (Colors A) (Colors A) ℂ := fun i j => monomial (fun a => !(i a)) j
  have e : z*y=1 := by ext i j; change (∑ k, _ )=_; exact (coeff_apply i (monomial j)).symm.trans (coeff_monomial i j)
  have h : y*z = 1 := mul_eq_one_comm.mp e
  have i : y *ᵥ (z *ᵥ x)=x := by rw [mulVec_mulVec, h, one_mulVec]
  apply Eq.trans _ i
  ext d; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff_apply]; change (∑ a, _) = ∑ k, monomial k d * (∑ j, z k j*x j)
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma filtration_iff {q} {x : Amplitude (Colors A)} :
    x ∈ filtration A q ↔ ∀ a, q < degree a→coeff a x = 0 := by
  constructor
  · intro h a e; refine filtration_induct (P := fun x => coeff a x = 0) q (map_zero _) (fun b u => (coeff_monomial a b).trans (ite_eq_right ?_))
      (fun _ _ i j => by rw [map_add, i, j, add_zero]) (fun k x i => by rw [map_smul, i, smul_zero]) h
    exact fun y => not_lt_of_ge u (y ▸ e)
  intro h; rw [← monomial_expansion x]; apply Submodule.sum_mem; intro a _; by_cases u : degree a ≤ q
  exact (filtration A q).smul_mem _ (monomial_mem_filtration q a u)
  rw [h a (lt_of_not_ge u), zero_smul]; exact Submodule.zero_mem _

omit [DecidableEq A] in
@[simp] theorem monomial_ne_zero (a p : Colors A) : monomial a p ≠ 0 := by
  apply prod_ne_zero_iff.mpr; intro i _; cases h : a i <;> simp

end

variable {A B : Type*} [Fintype A] [Fintype B] (e : A≃B)

lemma degree_reindex (a : Colors B) : degree (a ∘ e) = degree a :=
  e.sum_comp (fun i => dotDegree (a i))

lemma monomial_reindex (a p : Colors B) : monomial (a ∘ e) (p ∘ e) = monomial a p :=
  e.prod_comp (fun i => factor (a i) (p i))

lemma pullback_monomial (v : Colors A) :
    pullback (fun a : Colors B => a ∘ e) (monomial v) = monomial (v ∘ e.symm) := by
  ext p; simpa only [pullback_apply, comp_assoc, Equiv.symm_comp_self, comp_id] using monomial_reindex e (v ∘ e.symm) p

lemma pullback_mem_filtration {x} {q} (h : x ∈ filtration A q) :
    (fun a : Colors B => x (a ∘ e)) ∈ filtration B q := by
  let φ := pullback (fun a : Colors B => a ∘ e)
  change φ x ∈ _
  refine filtration_induct (P := fun x => φ x ∈ _) _ (by simp) (fun a u => ?_) (fun x y u v => by rw [map_add]; exact Submodule.add_mem _ u v)
    (fun a x u => by rw [map_smul]; exact Submodule.smul_mem _ a u) h
  change pullback _ _ ∈ _; rw [pullback_monomial]; exact monomial_mem_filtration q _ (degree_reindex e.symm a ▸ u)

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Finset Fintype
open scoped BigOperators

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

@[simp] lemma degree_sum (a : Colors (A⊕B)) :
    degree a = degree (a ∘ Sum.inl)+degree (a ∘ Sum.inr) :=
  sum_sum_type fun i => dotDegree (a i)

lemma monomial_sum (a p : Colors (A⊕ B)) :
    monomial a p = monomial (a ∘ Sum.inl) (p∘Sum.inl)*monomial (a ∘ Sum.inr) (p∘Sum.inr) :=
  prod_sum_type fun i => factor (a i) (p i)

def pair (x : Amplitude (Colors A)) (y : Amplitude (Colors B)) : Amplitude (Colors (A⊕B)) :=
  fun p => x (p ∘ Sum.inl)* y (p ∘ Sum.inr)

lemma monomial_elim (a : Colors A) (b : Colors B) :
    monomial (Sum.elim a b) = pair (monomial a) (monomial b) :=
  funext fun _ => monomial_sum ..

lemma degree_pair (a : Colors A) (b : Colors B) :
    degree (Sum.elim a b) = degree a + degree b := degree_sum _

lemma filtration_pair {x : Amplitude (Colors A)} {y : Amplitude (Colors B)} {q r}
    (h : x ∈ filtration A q) (v : y ∈ filtration B r) :
    pair x y ∈ filtration (A⊕ B) (q+r) := by
  refine filtration_induct (P := fun x => pair x y ∈ _) q ?z ?d ?add ?c h
  case' z => have i : pair (0:Amplitude (Colors A)) y=0 := funext fun _ => zero_mul _; rw [i]; exact Submodule.zero_mem _
  case' add =>
    intro x z p i; have t : pair (x+z) y = pair x y+pair z y := funext fun _ => add_mul ..
    exact t ▸ Submodule.add_mem _ p i
  case' c =>
    intro a x i; have t : pair (a•x) y = a• pair x y := funext fun _ => mul_assoc ..
    exact t ▸ Submodule.smul_mem _ a i
  intro a i; refine filtration_induct (P := fun y => pair (monomial a) y ∈ _) r ?zz ?dd ?aa ?cc v
  case zz => have t : pair (monomial a) (0:Amplitude (Colors B))=0 := funext fun _ => mul_zero _; rw [t]; exact Submodule.zero_mem _
  case aa =>
    intro y z p j; have t : pair (monomial a) (y+z) = pair (monomial a) y+pair (monomial a) z := funext fun _ => mul_add ..
    exact t ▸ Submodule.add_mem _ p j
  case cc =>
    intro c y j; have t : pair (monomial a) (c•y) = c•pair (monomial a) y := funext fun _ => mul_left_comm ..
    exact t ▸ Submodule.smul_mem _ c j
  intro b j; rw [← monomial_elim]; exact monomial_mem_filtration _ _ (degree_pair a b ▸ add_le_add i j)

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee

open Function Finset Classical

open scoped BigOperators
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

private def undottedSites (a : Colors A) := univ.filter fun i => a i = false

private lemma degree_eq_card_sub (p : Colors A) :
    degree p = (Fintype.card A : ℤ)-2*(undottedSites p).card := by
  classical
  calc
    _ = ∑ i,(1-2*(if p i=false then 1 else 0):ℤ) := sum_congr rfl fun i _=>by cases p i<;>decide
    _ = _ := by rw [sum_sub_distrib,← mul_sum]; simp [undottedSites]

private def normalization (x : Colors A) := ∏ i, leeRoot (x i)

@[simp] private lemma normalization_ne_zero (x : Colors A) : normalization x ≠ 0 :=
  prod_ne_zero_iff.mpr (by simp)

private def signProduct (w : Finset A) (x : Colors A) := ∏ i ∈ w, sign (x i)

omit [Fintype A] in
@[simp] private lemma signProduct_ne_zero (s : Finset A) (x) : signProduct s x ≠ 0 :=
  prod_ne_zero_iff.mpr (by simp)

private lemma monomial_complement (p x : Colors A) :
    monomial (fun i : A => !(p i)) x = signProduct (undottedSites p) x /normalization x := by
  apply (eq_div_iff (normalization_ne_zero _)).mpr
  rw [monomial, normalization, ← prod_mul_distrib]; unfold signProduct undottedSites
  rw [prod_filter]; apply prod_congr rfl; intro i _; cases p i<;>simp

def induceColoring (f : A → B) (b : A → (Color≃ Color)) (x : Colors B) : Colors A :=
  fun i => b i (x (f i))

def SupportedOnInduced (f : A → B) (b : A→ (Color≃ Color)) (g : Amplitude (Colors A)) : Prop :=
  ∀ x, x ∉ Set.range (induceColoring f b) → g x = 0

variable {f : A→ B} {b : A → Color≃ Color} (h : Surjective f)

omit [Fintype A] [Fintype B] in
private lemma injective_induceColoring (h : Surjective f) (b : A → (Color≃ Color)) :
    Injective (induceColoring f b) :=
  fun x y e => funext fun j => by
  obtain ⟨i, rfl⟩ := h j; exact (b i).injective (congrFun e i)
local notation "r" => induceColoring f b
include h
def canonicalAmplitude (f : A → B) (b : A→ Color≃Color) (x : Colors A) : ℂ :=
  if g : x ∈ Set.range (induceColoring f b) then normalization x *signProduct univ g.choose else 0

lemma canonicalAmplitude_apply (j) :
    canonicalAmplitude f b (r j) = (∏ i, leeRoot (r j i))*∏ i, sign (j i) := by
  unfold canonicalAmplitude
  rw [dite_eq_left (Set.mem_range_self (f := r) j)]; congr 1; exact congrArg (signProduct univ) (injective_induceColoring h b (Set.mem_range_self (f := r) j).choose_spec)

omit h in
lemma canonicalAmplitude_supported : SupportedOnInduced f b (canonicalAmplitude f b) :=
  fun _ i => dite_eq_right i

variable [DecidableEq A] [DecidableEq B]

private lemma coeff_eq_sum_induced {x} (u : SupportedOnInduced f b x) (p) :
    coeff p x=∑ j : Colors B, signProduct (undottedSites p) (r j)*(x (r j)/normalization
        (r j)) := by
  simp only [coeff_apply, monomial_complement]
  rw [← sum_subset (subset_univ (univ.image r)) (by intro y _ v; have i : x y = 0 := u _ fun ⟨a, e⟩ => v (by simp [mem_image]; exact ⟨_, e⟩); rw [i, mul_zero]), sum_image (g := r) (fun x _ y _ p => injective_induceColoring h b p)]
  exact sum_congr rfl fun i _ => by ring

lemma canonicalAmplitude_mem_filtration :
    canonicalAmplitude f b ∈ filtration A ((Fintype.card A : ℤ)-2*Fintype.card B) := by
  apply filtration_iff.mpr; intro p i
  rw [coeff_eq_sum_induced h canonicalAmplitude_supported]; have Z := degree_eq_card_sub p
  rw [degree_eq_card_sub] at i
  obtain ⟨j, _, g⟩ := exists_mem_notMem_of_card_lt_card (s := (undottedSites p).image f) (t := univ) ((card_image_le).trans_lt (by change _ < Fintype.card B; omega))
  let t (x : Colors B) := Function.update x j (!x j)
  have φ (x : Colors B) (k : B) (v : k ≠ j) : t x k = x k := Function.update_of_ne v ..
  have ψ (x : Colors B) : t x j = !x j := update_self ..
  have e : Involutive t := fun x => funext fun i => by
    by_cases m : i = j; · simp [m, ψ];
    rw [φ _ _ m, φ _ _ m]
  let l (x : Colors B) :=
    signProduct (undottedSites p) (r x)*(canonicalAmplitude f b (r x)/normalization (r x))
  have i (x) : l (t x) = -l x := by
    have l' (x) : l x = signProduct (undottedSites p) (r x)*signProduct univ x := by
      dsimp only [l]; rw [canonicalAmplitude_apply h]; change _*((normalization _ * _)/_) = _
      field_simp; rfl
    dsimp only [signProduct] at l'; rw [l', l', ← mul_neg]
    refine congrArg₂ (·*·) (prod_congr rfl (fun a u => congrArg (fun z ↦ sign (b a z))
          (φ x (f a) (fun i => g (mem_image.mpr ⟨_, u, i⟩))))) ?_
    set O := Finset.univ.erase j
    rw [← mul_prod_erase Finset.univ _ (mem_univ j), ← mul_prod_erase Finset.univ
        (fun i => sign (x i)) (mem_univ j), ψ, sign_not, neg_mul]
    congr 2
    exact prod_congr rfl fun a u => congrArg sign (φ x a (mem_erase.mp u).1)
  have c := Equiv.sum_comp e.toPerm l
  change ∑ i, l i = 0
  suffices h : -(∑ i,l i)=∑ i,l i by linear_combination -1/2*h
  rw [← Finset.sum_neg_distrib]
  exact (sum_congr rfl fun k _ => (i _).symm).trans c

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Option Fintype Finset

variable {A : Type*}

lemma monomial_option (a p : Colors (Option A)) [Fintype A] :
    monomial a p = factor (a none) (p none)*monomial (a∘some) (p∘some) :=
  prod_option fun i => factor (a i) (p i)

lemma degree_option (a : Colors (Option A)) [Fintype A] :
    degree a = dotDegree (a none)+degree (a∘some) :=
  sum_option fun i => dotDegree (a i)

variable (a : A)

open Classical in
def fixOn (t : Color) (s : Colors A) := Function.update s a t

open Classical in
@[simp] lemma fixOn_self (t s) : fixOn a t s a = t := update_self ..

open Classical in
private lemma exists_common_factor (p : Colors A) (t : Color) (s : Colors A) [Fintype A] :
    ∃ q, monomial s p = factor (s a) (p a)*q ∧
    monomial (fixOn a t s) p = factor t (p a)*q ∧ degree (fixOn a t s) = degree s-dotDegree
      (s a)+dotDegree t := by
  let e := Equiv.optionSubtypeNe a
  let v (x : {w : A // w ≠ a}) : fixOn a t s (e (some x)) = s (e (some x)) := by
    simp [e, fixOn, x.prop]
  have F (x : Colors A) :
      monomial x p = factor (x (e none)) (p (e none))*monomial ((x ∘ e)∘ some) ((p ∘ e)∘ some) :=
    (monomial_reindex e ..).symm.trans (monomial_option ..)
  have G (x : Colors A) : degree x = dotDegree (x (e none))+degree ((x∘ e) ∘ some) :=
    (degree_reindex e x).symm.trans (degree_option _)
  have j : (fixOn a t s ∘ e) ∘ some = (s ∘ e) ∘ some := funext v
  have H := F (fixOn a t s); rw [j, show e none = a from rfl, fixOn_self] at H
  refine ⟨_, F s, H, ?_⟩
  conv => lhs; rw [G, j, show e none = a from rfl, fixOn_self]
  conv => rhs; rw [G, show e none = a from rfl];
  abel

abbrev extendOne (t : Colors A) (p : Color) : Colors (Option A) := Option.elim' p t

def merge (z : Amplitude (Colors (Option A))) (p : Colors A) := leeRoot (p a)*z (extendOne p (p a))

theorem merge_filtered {z q} [Fintype A] (e : z ∈ filtration (Option A) q) :
    merge a z ∈ filtration A (q+1) := by
  refine filtration_induct (P := fun z => merge a z ∈ _) q ?_ ?_ ?_ ?_ e
  · have h : merge a 0 = 0 := funext fun x => mul_zero _; rw [h]; exact Submodule.zero_mem _
  · intro j k; let b := j ∘ some
    let t := xor (j none) (b a)
    have h (x : Colors A) : merge a (monomial j) x = monomial (fixOn a t b) x := by
      unfold merge; rw [monomial_option]
      change leeRoot (x a) * (factor (j none) (x a)*monomial b x) = _
      obtain ⟨r, g, i, _⟩ := exists_common_factor a x t b; rw [i, g, ←mul_assoc, ←mul_assoc, convolution]
    rw [funext h]; apply monomial_mem_filtration
    have w := degree_option j; change _ = dotDegree _+degree b at w
    obtain ⟨_,_,_,f⟩ := exists_common_factor a b t b; have l : dotDegree t≤ dotDegree (j none)+dotDegree (b a)+1 := by dsimp only [t]; cases j none <;> cases b a <;> decide
    omega
  · intro x y i j
    rw [show merge a (x+y) = merge a x+merge a y from funext fun _ => mul_add ..]; exact Submodule.add_mem _ i j
  intro c x i
  rw [show merge a (c•x) = c•merge a x from funext fun _ => mul_left_comm ..]; exact Submodule.smul_mem _ c i

def split (z : Amplitude (Colors A)) (p : Colors (Option A)) :=
  if p none = p (some a) then leeRoot (p none)*z (p∘ some) else 0

private lemma split_factor (s x y : Bool) :
    factor false x*factor (xor s true) y+factor true x*factor s y = if x = y then leeRoot x *
      factor s y else 0 := by
  cases s
  · change factor false x*factor true y+factor true x*factor false y = _; rw [factor_dot, factor_dot, factor_unit, factor_unit]
    split
    · subst x; field_simp; rw [pow_two, leeRoot_sq]; ring
    rename_i h; rw [sign_of_ne y x (Ne.symm h)]; ring
  change factor false x*factor false y+factor true x*factor true y = _; rw [factor_dot, factor_dot, factor_unit, factor_unit]
  split
  · subst x; field_simp; simp [pow_two, leeRoot_sq, mul_assoc]; ring
  rename_i h; rw [sign_of_ne y x (Ne.symm h)]; field_simp; simp [pow_two]

lemma split_filtered {z q} [Fintype A] (e : z ∈ filtration A q) :
    split a z ∈ filtration (Option A) (q+1) := by
  refine filtration_induct (P := fun z => split a z ∈ _) q ?_ ?_ ?_ ?_ e
  · have h : split a 0=0 := funext fun x => by unfold split; split <;> simp
    rw [h]; exact Submodule.zero_mem _
  · intro b k; let t := xor (b a) true
    have h (x : Colors (Option A)) : split a (monomial b) x =
        monomial (extendOne (fixOn a t b) false) x+monomial (extendOne b true) x := by
      unfold split; rw [monomial_option, monomial_option]; let y := x∘ some
      obtain ⟨r, g, i, _⟩ := exists_common_factor a y t b
      change (if x none = y a then _*monomial b y else _) = factor false _ *
        monomial (fixOn a t b) y+factor true _*monomial b y
      rw [i, g, ←mul_assoc, ←mul_assoc, ←mul_assoc, ←add_mul, split_factor]
      split <;> simp_all
    change split a (monomial b) ∈ _
    rw [funext (show ∀ x, split a (monomial b) x =
          (monomial (extendOne (fixOn a t b) false)+monomial (extendOne b true)) x from h)]
    obtain ⟨_, _, _, f⟩ := exists_common_factor a b t b
    apply Submodule.add_mem _ (monomial_mem_filtration _ _ ?_) (monomial_mem_filtration _ _ ?_)
    · rw [degree_option]
      change -1 + degree (fixOn a t b) ≤ _
      have i : dotDegree t≤ dotDegree (b a)+2 := by cases t <;> cases b a <;> decide
      omega
    rw [degree_option]; change 1+degree b ≤ _; omega
  · intro x y i j
    rw [show split a (x+y) = split a x+ split a y from funext fun l => by simp only [split, Pi.add_apply]; split; exacts [mul_add .., (add_zero _).symm]]
    exact Submodule.add_mem _ i j
  intro c x i
  rw [show split a (c•x) = c•split a x from funext fun l => by simp only [split, Pi.smul_apply, smul_eq_mul]; split; exacts [mul_left_comm .., (mul_zero _).symm]]
  exact Submodule.smul_mem _ c i

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Set Fintype
open scoped BigOperators

structure ColoringSystem where
  Colorings (U : Type) : Type
  recolor {A B : Type} : (A→B) → Colorings A → Colorings B

namespace ColoringSystem
variable (C : ColoringSystem)

abbrev Weights := Amplitude (C.Colorings Bool)

structure NaturalEquiv (C D : ColoringSystem) where
  equiv : ∀ A, C.Colorings A ≃ D.Colorings A
  natural {A B} (f : A→B) (i : C.Colorings A) : equiv B (C.recolor f i) = D.recolor f (equiv A i)

namespace NaturalEquiv
variable {C D E : ColoringSystem}

def refl (C : ColoringSystem) : NaturalEquiv C C := ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

def symm (v : C.NaturalEquiv D) : D.NaturalEquiv C := ⟨fun A => (v.equiv A).symm, by
  intro A B f i; obtain ⟨j, rfl⟩ := (v.equiv A).surjective i; rw [← v.natural];simp⟩

def trans (e : C.NaturalEquiv D) (f : D.NaturalEquiv E) : C.NaturalEquiv E :=
  ⟨fun X => (e.equiv X).trans (f.equiv X), by intro A B i g; simp [e.natural, f.natural]⟩

end NaturalEquiv

def freeSystem (A : Type) : ColoringSystem where
  Colorings x := A → x
  recolor f s := f∘s

variable (A : Type)

abbrev Coordinates := NaturalEquiv (freeSystem A) C

namespace Coordinates
variable {A C} (K : C.Coordinates A)
section
variable [Fintype A]

def pullbackFiltration (q : ℤ) : Submodule ℂ C.Weights :=
  (Lee.filtration A q).comap (pullback (K.equiv Bool))

def pull (x : C.Weights) (p : Colors A) := x (K.equiv Bool p)

lemma filtration_eq_pullback {f q} :
    f ∈ K.pullbackFiltration q ↔ K.pull f ∈ Lee.filtration A q := Iff.rfl

end
variable {B : Type}

private def read (τ : NaturalEquiv (freeSystem A) (freeSystem B)) : B → A := τ.equiv A (id : A→A)

private lemma yoneda_apply (τ : NaturalEquiv (freeSystem A) (freeSystem B)) {D : Type} (p : A→ D) :
    τ.equiv D p = p ∘ read τ :=
  τ.natural p id

def coordinateEquiv (p : C.Coordinates B) : B≃A where
  toFun := read (K.trans p.symm)
  invFun := read (p.trans K.symm)
  right_inv := by
    intro a; let q := p.trans K.symm
    let t := K.trans p.symm
    change (read t ∘ read q) a = a
    rw [← yoneda_apply q]
    change (K.equiv A).symm (p.equiv A ((p.equiv A).symm (K.equiv A (id : A→A)))) a = a
    rw [Equiv.apply_symm_apply, (K.equiv A).symm_apply_apply id]; rfl
  left_inv := by
    intro b; let q := p.trans K.symm
    let t := K.trans p.symm
    change (read q ∘ read t) b = b
    rw [← yoneda_apply t]
    change (p.equiv B).symm (K.equiv B ((K.equiv B).symm (p.equiv B (id : B→B)))) b = b
    rw [Equiv.apply_symm_apply, (p.equiv B).symm_apply_apply id]; rfl

lemma natural (p : C.Coordinates B) {U} (x : A→U) :
    p.equiv U (x∘K.coordinateEquiv p) = K.equiv U x := by
  rw [show x∘K.coordinateEquiv p = _ from (yoneda_apply (K.trans p.symm) x).symm]
  exact (p.equiv _).apply_symm_apply _

lemma equivalent [Fintype A] [Fintype B] (p : C.Coordinates B) (q : ℤ) :
    K.pullbackFiltration q = p.pullbackFiltration q := by
  apply le_antisymm
  · intro f h; rw [filtration_eq_pullback]; have i (s) : K.pull f s = (p.pull f ∘ (fun x : Colors A => x ∘ K.coordinateEquiv p)) s := ((congrArg f (K.natural p s)).symm)
    refine filtration_mono B (le_refl q) ?_; convert pullback_mem_filtration (K.coordinateEquiv p).symm (K.filtration_eq_pullback.mp h) using 1
    ext b; rw [i]; simp [Function.comp_assoc]
  intro f h; rw [filtration_eq_pullback]; have i (s) : p.pull f s = (K.pull f ∘ (fun x : Colors B => x ∘ p.coordinateEquiv K)) s := (congrArg f (p.natural K s)).symm
  convert pullback_mem_filtration (p.coordinateEquiv K).symm (p.filtration_eq_pullback.mp h) using 1
  ext a; rw [i]; simp [Function.comp_assoc]

end Coordinates

def filtration (q : ℤ) : Submodule ℂ C.Weights :=
  ⨆(A : Type) (H : Fintype A) (p : Coordinates C A), (letI := H; p.pullbackFiltration q)

lemma knownFiltration {C A} [Fintype A] (p : C.Coordinates A) (q : ℤ) :
    ColoringSystem.filtration C q = p.pullbackFiltration q := by
  refine le_antisymm (iSup_le (fun B => ?_)) ?_
  · refine iSup_le (fun H => iSup_le fun g => ?_); let := H
    exact le_of_eq (Coordinates.equivalent (B := A) (A := B) g p q)
  exact le_iSup_of_le A <| le_iSup_of_le (inferInstance : Fintype A) <| le_iSup (fun r : C.Coordinates A => r.pullbackFiltration q) p

lemma mem_filtration_iff {C D} (v : NaturalEquiv C D) {q f} (A : Type) [Fintype A]
    (p : C.Coordinates A) :
    f ∈ ColoringSystem.filtration D q ↔
    (f∘ v.equiv Bool) ∈ ColoringSystem.filtration C q := by
  rw [knownFiltration (p.trans v), knownFiltration p]; exact Iff.rfl

def prod (C D : ColoringSystem) : ColoringSystem where
  Colorings X := C.Colorings X × D.Colorings X
  recolor f p := (C.recolor f p.1, D.recolor f p.2)

def prodCoordinates {C D : ColoringSystem} {A B : Type} (p : C.Coordinates A)
    (q : D.Coordinates B) :
    (prod C D).Coordinates (A⊕ B) := by
  let f (X : Type) : (freeSystem (A⊕B)).Colorings X ≃ (prod C D).Colorings X :=
    (Equiv.sumArrowEquivProdArrow A B X).trans (Equiv.prodCongr (p.equiv X) (q.equiv X))
  exact ⟨f, fun h i => Prod.ext (NaturalEquiv.natural p h (i ∘ Sum.inl))
    (NaturalEquiv.natural q h (i ∘ Sum.inr))⟩

lemma tensor_filtered {C D : ColoringSystem} {A B} [Fintype A] [Fintype B] (p : C.Coordinates A)
    (q : D.Coordinates B)
    {r t f g} (e : f ∈ p.pullbackFiltration r) (d : g ∈ Coordinates.pullbackFiltration q t) :
    (fun x : (prod C D).Colorings Bool => f x.1*g x.2) ∈ ColoringSystem.filtration (prod C D)
      (r+t) :=
  knownFiltration (prodCoordinates p q) _ ▸ ((prodCoordinates p q).filtration_eq_pullback).mpr
    (filtration_pair (p.filtration_eq_pullback.mp e) (q.filtration_eq_pullback.mp d))

end ColoringSystem

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee

open Function Set Fintype
open scoped BigOperators
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

private def glueColoring (x : Colors A) (r : Colors B) : Colors (A ⊕ (B⊕B)) :=
  Sum.elim x (Sum.elim r r)

private def contract : Amplitude (Colors (A⊕ (B⊕ B))) →ₗ[ℂ] Amplitude (Colors A) :=
  ∑ r, pullback (fun x => glueColoring x r)

private lemma orthogonality (a b : Colors B) :
    ∑ r, monomial a r*monomial b r = if b = (fun i => !(a i)) then 1 else 0 := by
  simp only [eq_comm (a := b)]
  set c : Colors B := fun i => !(a i)
  convert (coeff_monomial c b) using 1
  rw [coeff_apply, show (fun i => !(c i)) = a from funext fun i => by change (!!a i) = _; simp]

omit [DecidableEq B] in
private lemma degree_complement (p : Colors B) : degree p+degree (fun i : B => !(p i)) = 0 := by
  unfold degree; rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _; dsimp only; cases p i <;> decide

lemma filtration_bind {q} {z : Amplitude (Colors (A⊕ (B⊕B)))} (h : z ∈ filtration (A⊕ (B⊕B)) q) :
    (fun x => ∑ r : Colors B, z (Sum.elim x (Sum.elim r r))) ∈ filtration A q := by
  suffices f : contract z ∈ filtration A q by
    apply Eq.mp _ f; congr 1; ext x
    simp only [contract, LinearMap.sum_apply, glueColoring, pullback]; simp [Finset.sum_apply]
  refine filtration_induct (P := fun t => contract t ∈ filtration A q) q (by simp) (fun p i => ?_) (fun x y i k => by rw [map_add];exact Submodule.add_mem _ i k)
    (fun b x i => by rw [map_smul]; exact Submodule.smul_mem _ b i) h
  let P := p ∘ Sum.inr; let a := P ∘ Sum.inl; let b := P ∘ Sum.inr; let c := p∘Sum.inl
  rw [degree_sum, degree_sum (A := B)] at i; change degree c+ (degree a+degree b) ≤ q at i
  have e (x) : contract (monomial p) x = monomial c x*(∑ r, monomial a r*monomial b r) := by
    rw [contract, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]; apply Finset.sum_congr rfl
    intro r _; rw [pullback_apply, monomial_sum, monomial_sum (A := B)]; rfl
  by_cases j : b = fun i => !(a i)
  · rw [← funext (fun x : Colors A=> (calc monomial c x=contract (monomial p) x := by rw [e,orthogonality,ite_eq_left j,mul_one]))]; apply monomial_mem_filtration; rw [j,degree_complement] at i; omega
  convert (filtration A q).zero_mem
  ext x; rw [e, orthogonality, ite_eq_right j, mul_zero];rfl

variable {C : ColoringSystem} {q : ℤ}
open ColoringSystem

lemma ColoringSystem.bindFiltration {B : Type} [Fintype B] [DecidableEq B] {A : Type} [Fintype A]
    (p : C.Coordinates A) {z : Amplitude ((prod C (freeSystem (B⊕B))).Colorings Bool)}
    (h : z ∈ ColoringSystem.filtration (prod C (freeSystem (B⊕B))) q) :
    (fun x : C.Colorings Bool => ∑ r : Colors B, z (x, Sum.elim r r)) ∈
      ColoringSystem.filtration C q := by
  let d : (freeSystem (B⊕ B)).Coordinates (B⊕B) := NaturalEquiv.refl _
  rw [knownFiltration (prodCoordinates p d)] at h
  rw [knownFiltration p]; apply p.filtration_eq_pullback.mpr
  exact filtration_bind (B := B) ((prodCoordinates p d).filtration_eq_pullback.mp h)

end

end OAI.Geometry.Skein.Lee
