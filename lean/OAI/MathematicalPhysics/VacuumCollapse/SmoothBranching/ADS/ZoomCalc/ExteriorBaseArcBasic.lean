module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Elementary arc operations

Change of domain, maps built coordinatewise, linear and bilinear operations.
These initial facts need only the polynomial approximation definition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Set

variable [Zoom] {A B C : Type}

/-! ## The arc property on a set -/

section
variable [Arcs A] [Arcs B] [Arcs C] {U V : Set A} {S : Set B} {f g : A → B}

theorem Hol.id : Hol (fun x => x) U :=
  fun _ h _ => h

theorem Hol.const (b : B) : Hol (fun _ => b) U :=
  fun _ _ _ => .const b

theorem Hol.mono (h : Hol f U) (hV : V ⊆ U) : Hol f V :=
  fun _ e d => h e (d.mono_right hV)

theorem Hol.congr (h : Hol f U) (e : EqOn f g U) : Hol g U :=
  fun _ k d => (h k d).congr fun _ hx => e (d hx)

theorem Hol.comp {g : B → C} (h : Hol g S) (k : Hol f U) (d : MapsTo f U S) :
    Hol (fun x => g (f x)) U :=
  fun _ e r => h (k e r) (d.comp r)

theorem Hol.comp_univ {g : B → C} (h : Hol g univ) (k : Hol f U) :
    Hol (fun x => g (f x)) U :=
  h.comp k (fun _ _ => trivial)

theorem Hol.arc {c : K → A} (h : Hol f U) (k : Arc c) (d : MapsTo c delta U) :
    Arc (fun t => f (c t)) := h k d

theorem Hol.fst {f : A → B × C} (h : Hol f U) : Hol (fun x => (f x).1) U :=
  fun _ e r => (h e r).fst

theorem Hol.snd {f : A → B × C} (h : Hol f U) : Hol (fun x => (f x).2) U :=
  fun _ e r => (h e r).snd

theorem Hol.pair {g : A → C} (h : Hol f U) (k : Hol g U) :
    Hol (fun x => (f x, g x)) U :=
  fun _ e r => (h e r).pair (k e r)

variable {ι : Type} {E : ι → Type} [∀ i, Arcs (E i)] {F : A → ∀ i, E i}

theorem Hol.apply (h : Hol F U) (i : ι) : Hol (fun x => F x i) U :=
  fun _ e r => (h e r).apply i

theorem hol_pi_iff : Hol F U ↔ ∀ i, Hol (fun x => F x i) U :=
  ⟨Hol.apply, fun h _ e r i => h i e r⟩

variable [Prices A] {x : A}

section
variable [Sub A]

theorem Hol.atZ (h : Hol f U) (hx : NearZ x U) : HolAt f x :=
  let ⟨p, hx⟩ := hx
  ⟨p, h.mono hx⟩

theorem Hol.atZ_of_univ (h : Hol f univ) : HolAt f x :=
  h.atZ NearZ.univ

open Filter

theorem holAt_iff : HolAt f x ↔ ∀ᶠ p in atTop, Hol f (disc p x) :=
  ⟨fun ⟨p, h⟩ => eventually_atTop.mpr ⟨p, fun _ hp => h.mono (disc_anti hp)⟩, Eventually.exists⟩

theorem HolAt.discs (h : HolAt f x) : ∀ᶠ p in atTop, Hol f (disc p x) :=
  holAt_iff.mp h

theorem HolAt.id : HolAt (fun x => x) x := ⟨0,.id⟩

theorem HolAt.const (b : B) : HolAt (fun _ => b) x := ⟨0,.const _⟩

theorem HolAt.congr (h : HolAt f x) (e : f =ᶠ[nhdsZ x] g) : HolAt g x := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, e⟩ := mem_nhdsZ.mp e
  exact ⟨max p q, (h.mono (disc_anti (le_max_left ..))).congr
    (fun _ hy => e (disc_anti (le_max_right ..) hy))⟩

theorem HolAt.fst {f : A → B × C} (h : HolAt f x) : HolAt (fun x => (f x).1) x :=
  let ⟨p, h⟩ := h
  ⟨p, h.fst⟩

theorem HolAt.snd {f : A → B × C} (h : HolAt f x) : HolAt (fun x => (f x).2) x :=
  let ⟨p, h⟩ := h
  ⟨p, h.snd⟩

theorem HolAt.pair {g : A → C} (h : HolAt f x) (k : HolAt g x) :
    HolAt (fun x => (f x, g x)) x :=
  let ⟨p, h, k⟩ := (h.discs.and k.discs).exists
  ⟨p, h.pair k⟩

theorem HolAt.apply (h : HolAt F x) (i : ι) : HolAt (fun x => F x i) x :=
  let ⟨p, h⟩ := h
  ⟨p, h.apply i⟩

theorem holAt_pi_iff [Finite ι] : HolAt F x ↔ ∀ i, HolAt (fun x => F x i) x := by
  simp only [holAt_iff, hol_pi_iff, eventually_all]

theorem Hol.comp_atZ {g : B → C} (h : Hol g univ) (k : HolAt f x) :
    HolAt (fun x => g (f x)) x :=
  let ⟨p, k⟩ := k
  ⟨p, h.comp_univ k⟩

theorem HolAt.comp_of_cont [Prices B] [Sub B] {g : B → C} (h : HolAt g (f x))
    (k : HolAt f x) (c : ContAtZ f x) : HolAt (fun x => g (f x)) x :=
  let ⟨r, h⟩ := h
  let ⟨p, d⟩ := c r
  let ⟨q, k⟩ := k
  ⟨max p q, h.comp (k.mono (disc_anti (le_max_right ..))) fun _ hy =>
    d (disc_anti (le_max_left ..) hy)⟩

end

variable [AddCommGroup A] [PriceGroup A]

theorem HolAt.eventually (h : HolAt f x) : ∀ᶠ y in nhdsZ x, HolAt f y :=
  let ⟨p, h⟩ := h
  mem_nhdsZ.mpr ⟨p, fun _ hy => ⟨p, h.mono (disc_subset hy)⟩⟩

end

/-! ## Pointwise algebra -/

section Scalar

private theorem add_k {f g : K → K} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => f t + g t) := by
  intro r hr p
  obtain ⟨P, hP⟩ := hf r hr p
  obtain ⟨Q, hQ⟩ := hg r hr p
  refine ⟨P+Q, fun t ht => ?_⟩
  simpa only [Polynomial.eval_add, ← sub_add_sub_comm] using (hP t ht).add (hQ t ht)

private theorem neg_k {f : K → K} (hf : Arc f) : Arc (fun t => -f t) := by
  intro r hr p
  obtain ⟨P, hP⟩ := hf r hr p
  exact ⟨-P, fun t ht => by simpa only [Polynomial.eval_neg, ← neg_sub'] using (hP t ht).neg⟩

theorem Arc.poly (P : Polynomial K) : Arc (fun t => P.eval t) :=
  fun _ _ _ => ⟨P, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem Arc.id : Arc (fun t => t) :=
  (Arc.poly Polynomial.X).congr (fun _ _ => Polynomial.eval_X)

private theorem poly_bound (P : Polynomial K) (r : ℝ) :
    ∃ p, ∀ t, Price r t → Price p (P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨min a b, fun t ht => by rw [Polynomial.eval_add]; exact
      ((ha t ht).mono (min_le_left ..)).add ((hb t ht).mono (min_le_right ..))⟩
  | monomial n c =>
    obtain ⟨p, h⟩ := exists_price c
    exact ⟨p+n*r, fun _ ht => by rw [Polynomial.eval_monomial]; exact h.mul (ht.pow n)⟩

private theorem bound_k {f : K → K} (hf : Arc f) {r : ℝ} (hr : 0 < r) :
    ∃ p, ∀ t, Price r t → Price p (f t) := by
  obtain ⟨P, hP⟩ := hf r hr 0
  obtain ⟨a, ha⟩ := poly_bound P r
  exact ⟨min 0 a, fun t ht => by
    simpa only [sub_add_cancel] using
      ((hP t ht).mono (min_le_left ..)).add ((ha t ht).mono (min_le_right ..))⟩

private theorem mul_k {f g : K → K} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => f t * g t) := by
  intro r hr p
  obtain ⟨b, hb⟩ := bound_k hg hr
  obtain ⟨P, hP⟩ := hf r hr (p-b)
  obtain ⟨a, ha⟩ := poly_bound P r
  obtain ⟨Q, hQ⟩ := hg r hr (p-a)
  refine ⟨P*Q, fun t ht => ?_⟩
  rw [Polynomial.eval_mul]
  have h₁ := (hP t ht).mul (hb t ht)
  have h₂ := (ha t ht).mul (hQ t ht)
  rw [sub_add_cancel, sub_mul] at h₁
  rw [add_sub_cancel, mul_sub] at h₂
  exact h₁.sub_trans h₂

end Scalar

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A}

theorem Arc.add (hf : Arc f) (hg : Arc g) : Arc (fun t => f t + g t) := by
  refine Cart.arc_iff.mpr fun i => ?_
  simp only [map_add, Pi.add_apply]
  exact add_k (Cart.arc_iff.mp hf i) (Cart.arc_iff.mp hg i)

theorem Arc.neg (hf : Arc f) : Arc (fun t => -f t) := by
  refine Cart.arc_iff.mpr fun i => ?_
  simp only [map_neg, Pi.neg_apply]
  exact neg_k (Cart.arc_iff.mp hf i)

theorem Arc.sub (hf : Arc f) (hg : Arc g) : Arc (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Arc.smul {c : K → K} (hc : Arc c) (hf : Arc f) :
    Arc (fun t => c t • f t) := by
  refine Cart.arc_iff.mpr fun i => ?_
  simp only [map_smul, Pi.smul_apply]
  exact mul_k hc (Cart.arc_iff.mp hf i)

theorem Arc.sum {ι : Type*} {s : Finset ι} {f : K → ι → A}
    (h : ∀ i ∈ s, Arc (fun t => f t i)) : Arc (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Contraction against an arc-varying linear map (arcwise on vectors). -/
theorem Arc.linear_fam (hf : Arc f) (L : K → A →ₗ[K] B)
    (hL : ∀ x, Arc (fun t => L t x)) : Arc (fun t => L t (f t)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have hu : Arc (fun t => ∑ i, Cart.coord (f t) i • L t (Cart.unit i)) :=
    .sum fun i _ => (Cart.arc_iff.mp hf i).smul (hL _)
  exact hu.congr (fun t _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord])

theorem Arc.linear (hf : Arc f) (L : A →ₗ[K] B) : Arc (fun t => L (f t)) :=
  hf.linear_fam (fun _ => L) fun _ => .const _

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem Arc.bilinear {g : K → B} (hf : Arc f) (hg : Arc g) (L : A →ₗ[K] B →ₗ[K] C) :
    Arc (fun t => L (f t) (g t)) :=
  hg.linear_fam (fun t => L (f t)) fun y => hf.linear (L.flip y)

end

section
variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Scalar multiplication for an additional compatible action, e.g. complex vectors. -/
theorem Arc.smul' [AddCommGroup B] [Module K B] [Module A B] [Prices B] [Arcs B] [Cart B]
    [IsScalarTower K A B] [SMulCommClass K A B]
    {f : K → A} {g : K → B} (hf : Arc f) (hg : Arc g) : Arc (fun t => f t • g t) := by
  let L : A →ₗ[K] B →ₗ[K] B :=
    LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)
  exact hf.bilinear hg L

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem Arc.mul {f g : K → A} (hf : Arc f) (hg : Arc g) : Arc (fun t => f t * g t) :=
  hf.smul' hg

theorem Arc.pow {f : K → A} (hf : Arc f) (n : ℕ) : Arc (fun t => f t ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

end

/-- Uniform approximation by arcs on each closed subdisc. -/
theorem arc_of_approx [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} (h : ∀ r : ℝ, 0 < r → ∀ p, ∃ g : K → A, Arc g ∧
      ∀ t, Price r t → Price p (f t - g t)) : Arc f := by
  refine Cart.arc_iff.mpr fun i r hr p => ?_
  obtain ⟨g, hg, h⟩ := h r hr p
  obtain ⟨P, hP⟩ := Cart.arc_iff.mp hg i r hr p
  refine ⟨P, fun t ht => ?_⟩
  have e := Cart.price_coord.mpr (h t ht)
  rw [map_sub] at e
  exact (e.apply i).sub_trans (hP t ht)

/-! ## Algebra API -/

section
variable {X : Type} [Arcs X] {U : Set X} {x : X}

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Hol.add {f : X → A} {g : X → A}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x + g x) U :=
  fun _ h d => (hf h d).add (hg h d)

theorem HolAt.add [Prices X] [Sub X]
    {f : X → A} {g : X → A}
    (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun x => f x + g x) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.add k⟩

theorem Hol.neg {f : X → A}
    (hf : Hol f U) :
    Hol (fun x => -f x) U :=
  fun _ h d => (hf h d).neg

theorem HolAt.neg [Prices X] [Sub X]
    {f : X → A}
    (hf : HolAt f x) :
    HolAt (fun x => -f x) x :=
  let ⟨p, h⟩ := hf
  ⟨p, h.neg⟩

theorem Hol.sub {f : X → A} {g : X → A}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x - g x) U :=
  fun _ h d => (hf h d).sub (hg h d)

theorem HolAt.sub [Prices X] [Sub X]
    {f : X → A} {g : X → A}
    (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun x => f x - g x) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.sub k⟩

theorem Hol.smul {f : X → K} {g : X → A}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x • g x) U :=
  fun _ h d => (hf h d).smul (hg h d)

theorem HolAt.smul [Prices X] [Sub X]
    {f : X → K} {g : X → A}
    (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun x => f x • g x) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.smul k⟩

theorem Hol.sum {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (h : ∀ i ∈ s, Hol (fun x => f x i) U) :
    Hol (fun x => ∑ i ∈ s, f x i) U :=
  fun _ e d => .sum fun i hi => h i hi e d

theorem HolAt.sum [Prices X] [Sub X] {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (h : ∀ i ∈ s, HolAt (fun x => f x i) x) :
    HolAt (fun x => ∑ i ∈ s, f x i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem Hol.linear {f : X → A}
    (hf : Hol f U) (L : A →ₗ[K] B) :
    Hol (fun x => L (f x)) U :=
  fun _ h d => (hf h d).linear L

theorem HolAt.linear [Prices X] [Sub X]
    {f : X → A}
    (hf : HolAt f x) (L : A →ₗ[K] B) :
    HolAt (fun x => L (f x)) x :=
  let ⟨p, h⟩ := hf
  ⟨p, h.linear L⟩

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem Hol.bilinear {f : X → A} {g : X → B}
    (hf : Hol f U) (hg : Hol g U) (L : A →ₗ[K] B →ₗ[K] C) :
    Hol (fun x => L (f x) (g x)) U :=
  fun _ h d => (hf h d).bilinear (hg h d) L

theorem HolAt.bilinear [Prices X] [Sub X]
    {f : X → A} {g : X → B}
    (hf : HolAt f x) (hg : HolAt g x) (L : A →ₗ[K] B →ₗ[K] C) :
    HolAt (fun x => L (f x) (g x)) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.bilinear k L⟩

end

variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]

theorem Hol.smul' {f : X → A} {g : X → B}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x • g x) U :=
  fun _ h d => (hf h d).smul' (hg h d)

theorem HolAt.smul' [Prices X] [Sub X]
    {f : X → A} {g : X → B}
    (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun x => f x • g x) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.smul' k⟩

end

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem Hol.mul {f : X → A} {g : X → A}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x * g x) U :=
  fun _ h d => (hf h d).mul (hg h d)

theorem HolAt.mul [Prices X] [Sub X]
    {f : X → A} {g : X → A}
    (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun x => f x * g x) x :=
  let ⟨p, h, k⟩ := (hf.discs.and hg.discs).exists
  ⟨p, h.mul k⟩

theorem Hol.pow {f : X → A}
    (hf : Hol f U) (n : ℕ) :
    Hol (fun x => f x ^ n) U :=
  fun _ h d => (hf h d).pow n

theorem HolAt.pow [Prices X] [Sub X]
    {f : X → A}
    (hf : HolAt f x) (n : ℕ) :
    HolAt (fun x => f x ^ n) x :=
  let ⟨p, h⟩ := hf
  ⟨p, h.pow n⟩

end

/-! ## Price bounds on a smaller disc -/

section

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

open Filter in
theorem Arc.exists_price {f : K → A} (hf : Arc f) {r : ℝ} (hr : 0 < r) :
    ∃ p, ∀ t, Price r t → Price p (f t) := by
  have h : ∀ᶠ p in atBot, ∀ i t, Price r t → Price p (Cart.coord (f t) i) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨q, h⟩ := bound_k (Cart.arc_iff.mp hf i) hr
    exact eventually_atBot.mpr ⟨q, fun _ hp t ht => (h t ht).mono hp⟩
  obtain ⟨p, h⟩ := h.exists
  exact ⟨p, fun _ ht => Cart.price_iff.mpr fun i => h i _ ht⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
