module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Basic.Real.Basic

/-! # Formal jets and their differential algebra

`Jet ι` records symmetric multi-indexed derivatives (without dividing by factorials).
It is a commutative ring with commuting derivations `D i` and an evaluation `value`.
This is convenient for symbolic differential operations: geometric quantities can be
computed in this ring. Their application to actual functions with suitable regularity
is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section

/-- Formal partial derivatives. -/
structure Jet (ι : Type*) where
  /-- Formal mixed derivatives (not divided by factorials). -/
  coeff : Multiset ι → ℝ

namespace Jet

variable {ι : Type*}

@[ext] theorem ext {f g : Jet ι} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  congrArg mk (funext h)

/-- Identification with an array indexed by unordered words. -/
def equiv : Jet ι ≃ (Multiset ι → ℝ) := ⟨coeff, mk, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Jet ι) := fast_instance% Equiv.addCommGroup equiv

instance : Module ℝ (Jet ι) := fast_instance% AddEquiv.module ℝ equiv.addEquiv

/-- Total derivative in direction `i`. -/
def D (i : ι) : Jet ι →ₗ[ℝ] Jet ι where
  toFun f := ⟨fun m => f.coeff (i ::ₘ m)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_cons (f : Jet ι) (i : ι) (m : Multiset ι) :
    f.coeff (i ::ₘ m) = (D i f).coeff m := rfl

theorem D_comm (i k : ι) (f : Jet ι) : D i (D k f) = D k (D i f) :=
  ext fun m => congrArg f.coeff (Multiset.cons_swap _ _ m)

open Classical in
instance : One (Jet ι) := ⟨⟨fun m => if m = 0 then 1 else 0⟩⟩

instance : Mul (Jet ι) :=
  ⟨fun f g => ⟨fun m => (m.antidiagonal.map (fun p => f.coeff p.1 * g.coeff p.2)).sum⟩⟩

section

variable (i : ι) (f g h : Jet ι) (m : Multiset ι)

@[simp] theorem coeff_zero : (0 : Jet ι).coeff m = 0 := rfl
@[simp] theorem coeff_add : (f + g).coeff m = f.coeff m + g.coeff m := rfl

open Classical in
theorem coeff_one : (1 : Jet ι).coeff m = if m = 0 then 1 else 0 := rfl

theorem coeff_mul : (f * g).coeff m =
    (m.antidiagonal.map (fun p => f.coeff p.1 * g.coeff p.2)).sum := rfl

theorem coeff_mul_empty : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [coeff_mul]

@[simp] theorem D_one : D i (1 : Jet ι) = 0 := by ext; simp [← coeff_cons, coeff_one]

theorem D_mul : D i (f * g) = D i f * g + f * D i g := by
  ext m
  simp [← coeff_cons, coeff_mul, Multiset.antidiagonal_cons, Prod.map_fst,
    Prod.map_snd, add_comm]

namespace Setup

theorem mul_comm' : f * g = g * f := by
  ext m
  induction m using Multiset.induction_on generalizing f g with
  | empty => simp only [coeff_mul_empty]; rw [mul_comm]
  | cons i m ih =>
    simp only [coeff_cons, D_mul, coeff_add]
    rw [ih, ih f, add_comm]

theorem zero_mul' : 0 * f = 0 := by
  ext; simp [coeff_mul]

theorem one_mul' : 1 * f = f := by
  ext m
  induction m using Multiset.induction_on generalizing f with
  | empty => simp [coeff_mul_empty, coeff_one]
  | cons i m ih => simp [coeff_cons, D_mul, zero_mul', ih]

theorem add_mul' : (f + g) * h = f * h + g * h := by
  ext; simp [coeff_mul, add_mul, Multiset.sum_map_add]

theorem mul_add' : f * (g + h) = f * g + f * h := by
  rw [mul_comm', add_mul', mul_comm' g, mul_comm' h]

theorem mul_assoc' : f * g * h = f * (g * h) := by
  ext m
  induction m using Multiset.induction_on generalizing f g h with
  | empty => simp only [coeff_mul_empty, mul_assoc]
  | cons i m ih =>
    simp only [coeff_cons, D_mul, coeff_add, add_mul', mul_add', ih, add_assoc]

instance : CommRing (Jet ι) where
  mul_comm := mul_comm'
  mul_assoc := mul_assoc'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero f := by rw [mul_comm', zero_mul']
  one_mul := one_mul'
  mul_one f := by rw [mul_comm', one_mul']

end Setup

@[simp] theorem coeff_smul (r : ℝ) :
    (r • f).coeff m = r • f.coeff m := rfl

namespace Setup

theorem smul_mul (r : ℝ) : r • f * g = r • (f * g) := by
  ext m
  simp only [coeff_mul, coeff_smul, smul_eq_mul, mul_assoc, Multiset.sum_map_mul_left]

instance : Algebra ℝ (Jet ι) :=
  fast_instance% Algebra.ofModule (fun r x y => smul_mul x y r)
    (fun r x y => by rw [mul_comm, smul_mul, mul_comm])

end Setup

/-- Zeroth-order coefficient. -/
def value : Jet ι →ₐ[ℝ] ℝ where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_one' := by simp [coeff_one]
  map_add' _ _ := rfl
  map_mul' := coeff_mul_empty
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, coeff_one]

theorem coeff_empty : f.coeff 0 = value f := rfl

@[simp] theorem D_algebraMap (r : ℝ) : D i (algebraMap ℝ _ r) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

end

instance : Nontrivial (Jet ι) :=
  ⟨0, 1, fun h => zero_ne_one' ℝ (by simpa using congrArg value h)⟩

theorem ext_step {f g : Jet ι} (hv : value f = value g) (hd : ∀ i, D i f = D i g) :
    f = g := by
  ext m
  induction m using Multiset.induction_on with
  | empty => exact hv
  | cons i m _ => rw [coeff_cons, coeff_cons, hd]

/-! ## Equality through a given order -/

/-- Equality of all coefficients up to and including order `n`. -/
def EqThrough (n : ℕ) (f g : Jet ι) : Prop :=
  ∀ m, Multiset.card m ≤ n → f.coeff m = g.coeff m

variable {f g h f' g' : Jet ι} {n : ℕ}

theorem eqThrough_all (h : ∀ n, EqThrough n f g) : f = g :=
  ext fun m => h _ m le_rfl

theorem EqThrough.refl : EqThrough n f f :=
  fun _ _ => rfl

theorem EqThrough.symm (h : EqThrough n f g) : EqThrough n g f :=
  fun m hm => (h m hm).symm

theorem EqThrough.trans (h₁ : EqThrough n f g) (h₂ : EqThrough n g h) : EqThrough n f h :=
  fun m hm => (h₁ m hm).trans (h₂ m hm)

theorem EqThrough.mono {k : ℕ} (h : EqThrough n f g) (hk : k ≤ n) : EqThrough k f g :=
  fun m hm => h m (hm.trans hk)

theorem EqThrough.lower (h : EqThrough (n + 1) f g) : EqThrough n f g :=
  h.mono (Nat.le_succ n)

theorem EqThrough.value_eq (h : EqThrough n f g) : value f = value g :=
  h 0 (by simp)

theorem EqThrough.D (h : EqThrough (n + 1) f g) (i : ι) : EqThrough n (D i f) (D i g) :=
  fun m hm => h (i ::ₘ m) (by simpa using hm)

theorem eqThrough_zero : EqThrough 0 f g ↔ value f = value g := by
  refine ⟨EqThrough.value_eq, fun h m hm => ?_⟩
  have : m = 0 := by simpa using hm
  subst m
  exact h

theorem eqThrough_succ :
    EqThrough (n + 1) f g ↔ value f = value g ∧ ∀ i, EqThrough n (D i f) (D i g) := by
  refine ⟨fun h => ⟨h.value_eq, h.D⟩, fun h m hm => ?_⟩
  induction m using Multiset.induction_on with
  | empty => exact h.1
  | cons i m _ => exact h.2 i m (by simpa using hm)

theorem EqThrough.add (hf : EqThrough n f f') (hg : EqThrough n g g') :
    EqThrough n (f + g) (f' + g') :=
  fun m hm => congrArg₂ (· + ·) (hf m hm) (hg m hm)

theorem EqThrough.neg (hf : EqThrough n f f') : EqThrough n (-f) (-f') :=
  fun m hm => congrArg Neg.neg (hf m hm)

theorem EqThrough.sub (hf : EqThrough n f f') (hg : EqThrough n g g') :
    EqThrough n (f - g) (f' - g') :=
  fun m hm => congrArg₂ (· - ·) (hf m hm) (hg m hm)

theorem EqThrough.mul (hf : EqThrough n f f') (hg : EqThrough n g g') :
    EqThrough n (f * g) (f' * g') := by
  induction n generalizing f f' g g' with
  | zero =>
    rw [eqThrough_zero, map_mul, map_mul, hf.value_eq, hg.value_eq]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by rw [map_mul, map_mul, hf.value_eq, hg.value_eq], fun i => ?_⟩
    rw [D_mul, D_mul]
    exact (ih (hf.D i) hg.lower).add (ih hf.lower (hg.D i))

theorem eqThrough_sum {κ : Type*} {f g : κ → Jet ι} {s : Finset κ}
    (h : ∀ i ∈ s, EqThrough n (f i) (g i)) :
    EqThrough n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (EqThrough.refl (f := (0 : Jet ι)) (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem EqThrough.mul_vanish (hf : EqThrough n f f') (hg : value g = 0) :
    EqThrough (n + 1) (f * g) (f' * g) := by
  induction n generalizing f f' with
  | zero =>
    refine eqThrough_succ.mpr ⟨by rw [map_mul, map_mul, hf.value_eq], fun i => ?_⟩
    simp [eqThrough_zero, D_mul, hg, hf.value_eq]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by rw [map_mul, map_mul, hf.value_eq], fun i => ?_⟩
    rw [D_mul, D_mul]
    exact (ih (hf.D i)).add (hf.mul .refl)

theorem exists_eqThrough (u : ℕ → Jet ι) (hu : ∀ n, EqThrough n (u n) (u (n + 1))) :
    ∃ f, ∀ n, EqThrough n (u n) f := by
  refine ⟨⟨fun m => (u (Multiset.card m)).coeff m⟩, fun n m hm => ?_⟩
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (hu n m hn).symm.trans ih

/-! ## Units -/

private theorem isUnit_one_sub (hg : value g = 0) : IsUnit (1 - g) := by
  let T (f : Jet ι) := 1 + f * g
  have hT (n : ℕ) {x y : Jet ι} (h : EqThrough n x y) : EqThrough (n + 1) (T x) (T y) :=
    .add .refl (h.mul_vanish hg)
  let u n := T^[n] (1 : Jet ι)
  have hu (n : ℕ) : u (n + 1) = T (u n) := Function.iterate_succ_apply' ..
  obtain ⟨f, hf⟩ := exists_eqThrough u (by
    intro n
    induction n with
    | zero => rw [hu]; simp [eqThrough_zero, T, u, hg]
    | succ n ih => rw [hu (n + 1), hu n]; simpa only [hu n] using hT n ih)
  have h : f = T f := by
    apply eqThrough_all
    intro n
    apply EqThrough.lower
    exact (hf (n + 1)).symm.trans (by rw [hu]; exact hT n (hf n))
  have : f * (1 - g) = 1 := by
    rwa [mul_sub, mul_one, sub_eq_iff_eq_add]
  exact isUnit_iff_exists_inv.mpr ⟨f, by rw [mul_comm]; exact this⟩

theorem isUnit_iff : IsUnit f ↔ value f ≠ 0 := by
  refine ⟨fun h => (h.map value).ne_zero, fun h => ?_⟩
  have hvan : value (1 - f * algebraMap ℝ _ ((value f)⁻¹)) = 0 := by simp [h]
  have hunit := isUnit_one_sub hvan
  rw [sub_sub_cancel] at hunit
  exact isUnit_of_mul_isUnit_left hunit

open scoped Ring

@[simp] theorem value_inverse (f : Jet ι) : value (f⁻¹ʳ) = (value f)⁻¹ := by
  by_cases h : value f = 0
  · rw [Ring.inverse_non_unit _ (by simpa only [isUnit_iff, not_not] using h), h]
    simp
  · exact eq_inv_of_mul_eq_one_left
      (by rw [← map_mul, Ring.inverse_mul_cancel f (isUnit_iff.mpr h), map_one])

theorem D_inverse (i : ι) (f : Jet ι) :
    D i (f⁻¹ʳ) = -(f⁻¹ʳ * (D i f * f⁻¹ʳ)) := by
  by_cases h : IsUnit f
  · apply h.mul_left_cancel
    rw [mul_neg, Ring.mul_inverse_cancel_left _ _ h]
    symm
    rw [neg_eq_iff_add_eq_zero, ← D_mul, Ring.mul_inverse_cancel f h, D_one]
  · simp [Ring.inverse_non_unit f h]

theorem EqThrough.inverse (hf : EqThrough n f f') : EqThrough n (f⁻¹ʳ) (f'⁻¹ʳ) := by
  induction n with
  | zero => rw [eqThrough_zero, value_inverse, value_inverse, hf.value_eq]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by rw [value_inverse, value_inverse, hf.value_eq], fun i => ?_⟩
    rw [D_inverse, D_inverse]
    exact .neg ((ih hf.lower).mul ((hf.D i).mul (ih hf.lower)))

end Jet

end

namespace Jet

open scoped Ring

variable {ι κ σ : Type*}

/-! ## Composition

There is an algebra homomorphism `substJet X` expressing formal composition with
a tuple `X` of jets. Here the outer jet already records derivatives *at* the
value of `X`, so the values of the inner jets don't enter this definition.

To construct composition, use the chain rule itself recursively as a system
of partial differential equations. The main obligation will be consistency
of the right side: its mixed derivatives are symmetric. -/

/-- A tentative primitive of the formal one-form `g`. Makes arbitrary choices if
the partials are inconsistent. -/
private def primitive (a : ℝ) (g : ι → Jet ι) : Jet ι :=
  ⟨fun m => match m.toList with
    | [] => a
    | i :: l => (g i).coeff l⟩

private theorem primitive_value (a : ℝ) (g : ι → Jet ι) : value (primitive a g) = a := by
  rw [← coeff_empty]
  simp [primitive]

private theorem primitive_congr (a : ℝ) {g g' : ι → Jet ι} {n : ℕ}
    (h : ∀ i, EqThrough n (g i) (g' i)) :
    EqThrough (n + 1) (primitive a g) (primitive a g') := by
  intro m hm
  simp only [primitive]
  cases e : m.toList with
  | nil => rfl
  | cons i l =>
    rw [← Multiset.length_toList, e] at hm
    exact h i l (by simpa using hm)

private theorem primitive_spec (a : ℝ) (g : ι → Jet ι) (n : ℕ)
    (h : ∀ i j k, k + 1 ≤ n → EqThrough k (D j (g i)) (D i (g j))) (i : ι) :
    EqThrough n (D i (primitive a g)) (g i) := by
  intro m hm
  rw [← coeff_cons]
  simp only [primitive]
  have hl := Multiset.coe_toList (i ::ₘ m)
  cases e : (i ::ₘ m).toList with
  | nil => simp [e] at hl
  | cons j l =>
    rw [e] at hl
    change j ::ₘ (l : Multiset ι) = _ at hl
    rw [Multiset.cons_eq_cons] at hl
    change (g j).coeff _ = _
    rcases hl with ⟨rfl, rfl⟩ | ⟨_, m', he, rfl⟩
    · rfl
    · rw [he]
      exact h j i _ (by simpa using hm) m' le_rfl

variable [Fintype κ]

/-- Solve the chain-rule system. -/
private theorem exists_substitution (X : κ → Jet ι) :
    ∃ F : Jet κ → Jet ι, (∀ f, value (F f) = value f) ∧
      ∀ i f, D i (F f) = ∑ j, F (D j f) * D i (X j) := by
  let rhs (F : Jet κ → Jet ι) f i := ∑ j, F (D j f) * D i (X j)
  let T F f := primitive (value f) (rhs F f)
  -- T raises agreement by one order, so iteration converges.
  have hv F f : value (T F f) = value f := primitive_value ..
  have hT n {F G : Jet κ → Jet ι} (h : ∀ f, EqThrough n (F f) (G f)) f :
      EqThrough (n + 1) (T F f) (T G f) :=
    primitive_congr _ fun _ => eqThrough_sum (fun _ _ => .mul (h _) .refl)
  let u (n : ℕ) := T^[n] (T 0)
  have step n : u (n + 1) = T (u n) := Function.iterate_succ_apply' ..
  have hu n : ∀ f, EqThrough n (u n f) (u (n + 1) f) := by
    induction n with
    | zero => rw [step]; exact fun f => eqThrough_zero.mpr ((hv 0 f).trans (hv _ _).symm)
    | succ n ih =>
      intro f
      simpa only [← step] using hT n ih f
  choose F hF using fun f => exists_eqThrough (fun n => u n f) (fun n => hu n f)
  have fixed f : F f = T F f := by
    refine eqThrough_all fun n => EqThrough.lower ((hF f (n + 1)).symm.trans ?_)
    simpa only [← step] using hT n (fun g => hF g n) f
  refine ⟨F, fun f => by rw [fixed, hv], ?_⟩
  -- Check consistency through order n from the equality at lower orders.
  suffices ∀ n i f, EqThrough n (D i (F f)) (rhs F f i) from
    fun i f => eqThrough_all (fun n => this n i f)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i f
    rw [fixed]
    apply primitive_spec
    intro i j k hk
    simp only [rhs, map_sum, D_mul, Finset.sum_add_distrib]
    apply EqThrough.add
    · -- mixed second derivative of f
      have approx p q : EqThrough k (∑ a, D q (F (D a f)) * D p (X a))
          (∑ a, rhs F (D a f) q * D p (X a)) :=
        eqThrough_sum fun _ _ => .mul (ih k hk q _) .refl
      apply (approx i j).trans
      apply EqThrough.trans _ (approx j i).symm
      simp only [rhs, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine eqThrough_sum (fun b _ => eqThrough_sum (fun a _ => ?_))
      rw [D_comm b a, mul_right_comm]
      exact .refl
    · exact eqThrough_sum fun a _ => by rw [D_comm j i]; exact .refl

theorem exists_substJet (X : κ → Jet ι) :
    ∃ F : Jet κ →ₐ[ℝ] Jet ι, (∀ f, value (F f) = value f) ∧
      ∀ i f, D i (F f) = ∑ j, F (D j f) * D i (X j) := by
  obtain ⟨F, hv, hd⟩ := exists_substitution X
  have ha f g : F (f + g) = F f + F g := by
    apply eqThrough_all
    intro n
    induction n generalizing f g with
    | zero => simp [eqThrough_zero, hv]
    | succ n ih =>
      refine eqThrough_succ.mpr ⟨by simp [hv], fun i => ?_⟩
      rw [hd, map_add, hd, hd, ← Finset.sum_add_distrib]
      refine eqThrough_sum fun j _ => ?_
      rw [map_add, ← add_mul]
      exact (ih _ _).mul .refl
  have hz : F 0 = 0 := by simpa using ha 0 0
  have hc r : F (algebraMap ℝ _ r) = algebraMap ℝ _ r :=
    ext_step (by simp [hv]) (fun i => by simp [hd, hz])
  have hm f g : F (f * g) = F f * F g := by
    apply eqThrough_all
    intro n
    induction n generalizing f g with
    | zero => simp [eqThrough_zero, hv]
    | succ n ih =>
      refine eqThrough_succ.mpr ⟨by simp [hv], fun i => ?_⟩
      rw [hd, D_mul, hd, hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine eqThrough_sum fun j _ => ?_
      rw [mul_right_comm _ _ (F g), ← mul_assoc (F f), ← add_mul, D_mul, ha]
      exact ((ih _ _).add (ih _ _)).mul .refl
  exact ⟨{
    toFun := F
    map_zero' := hz
    map_one' := by simpa using hc 1
    map_add' := ha
    map_mul' := hm
    commutes' := hc
  }, hv, hd⟩

/-- Substitution by the tuple of jets `X` (its constant coefficients are ignored). -/
def substJet (X : κ → Jet ι) : Jet κ →ₐ[ℝ] Jet ι :=
  (exists_substJet X).choose

@[simp] theorem value_substJet (X : κ → Jet ι) (f : Jet κ) :
    value (substJet X f) = value f :=
  (exists_substJet X).choose_spec.1 f

theorem D_substJet (i : ι) (X : κ → Jet ι) (f : Jet κ) :
    D i (substJet X f) = ∑ j, substJet X (D j f) * D i (X j) :=
  (exists_substJet X).choose_spec.2 i f

theorem EqThrough.substJet {n : ℕ} {X X' : κ → Jet ι} {f f' : Jet κ}
    (hf : EqThrough n f f') (hX : ∀ j, EqThrough n (X j) (X' j)) :
    EqThrough n (substJet X f) (substJet X' f') := by
  induction n generalizing f f' with
  | zero => simp [eqThrough_zero, hf.value_eq]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by simp [hf.value_eq], fun i => ?_⟩
    rw [D_substJet, D_substJet]
    exact eqThrough_sum fun j _ =>
      (ih (hf.D j) (fun a => (hX a).lower)).mul ((hX j).D i)

/-- Associativity of substitution. -/
theorem substJet_substJet [Fintype σ] (X : κ → Jet ι) (Y : σ → Jet κ) (f : Jet σ) :
    substJet X (substJet Y f) = substJet (fun l => substJet X (Y l)) f := by
  apply eqThrough_all
  intro n
  induction n generalizing f with
  | zero => simp [eqThrough_zero]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by simp, fun i => ?_⟩
    simp only [D_substJet, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine eqThrough_sum (fun l _ => eqThrough_sum fun j _ => ?_)
    rw [mul_assoc]
    exact (ih _).mul .refl

open Classical in
/-- Coordinate jet at base point `x`. -/
def coord (x : ι → ℝ) (j : ι) : Jet ι :=
  ⟨fun m => if m = 0 then x j else if m = {j} then 1 else 0⟩

@[simp] theorem value_coord (x : ι → ℝ) (j : ι) : value (coord x j) = x j := by
  simp [← coeff_empty, coord]

theorem D_coord [DecidableEq ι] (i : ι) (x : ι → ℝ) (j : ι) :
    D i (coord x j) = if i = j then 1 else 0 := by
  ext m
  have hm : i ::ₘ m = ({j} : Multiset ι) ↔ i = j ∧ m = 0 := by
    rw [← Multiset.cons_zero, Multiset.cons_eq_cons]
    simp
  by_cases h : i = j
  · subst j; simp [← coeff_cons, coord, coeff_one, hm]
  · simp [← coeff_cons, coord, hm, h]

theorem substJet_identity [Fintype ι] (x : ι → ℝ) (f : Jet ι) :
    substJet (coord x) f = f := by
  classical
  apply eqThrough_all
  intro n
  induction n generalizing f with
  | zero => simp [eqThrough_zero]
  | succ n ih =>
    refine eqThrough_succ.mpr ⟨by simp, fun i => ?_⟩
    simpa [D_substJet, D_coord] using ih (D i f)

theorem substJet_coord (X : κ → Jet ι) (j : κ) :
    substJet X (coord (fun a => value (X a)) j) = X j := by
  classical
  exact ext_step (by simp) (fun i => by simp [D_substJet, D_coord, apply_ite])

instance : IsLocalHom (value (ι := ι)) where
  map_nonunit _ h := isUnit_iff.mpr h.ne_zero

instance (X : κ → Jet ι) : IsLocalHom (substJet X) where
  map_nonunit _ h := by simpa only [isUnit_iff, value_substJet] using h

theorem substJet_inverse (X : κ → Jet ι) (f : Jet κ) :
    substJet X (f⁻¹ʳ) = (substJet X f)⁻¹ʳ := by
  by_cases h : IsUnit f
  · have h' := h.map (substJet X)
    apply h'.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ h', ← map_mul, Ring.mul_inverse_cancel _ h, map_one]
  · simp [Ring.inverse_non_unit, h]

end Jet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
