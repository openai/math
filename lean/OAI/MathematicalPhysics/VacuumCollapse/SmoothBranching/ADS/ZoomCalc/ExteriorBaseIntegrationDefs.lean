module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Integration up to flat error

`∫ᶻ x, f x ∂μ` is a linear operator on functions to arbitrary Cartesian shapes.
Think signed hyperfinite sum (see `MeasureZ.Finite`, `Samples`), or improper
integral (`MeasureZ.Local`), at least on integrable functions. The integral is
extended by linearity to all functions. Don't rely on that extension except
via linearity, and that `μ.set` is the region that matters.

* `MeasureZ`, `integralZ`: elementary algebra.
* `IntegrableZ`: liftability and compact support. For a "finite" measure
  (e.g. a box), really just liftability.
* `volumeZ`, `boxZ a b`, `unitZ`, `gridZ`, `gridBoxZ a b`: full volume, oriented
  box, unit box, lattice, lattice in closed box.

The integral makes sense through cancellations and keeps **all** polynomial
orders. This matters, e.g., for manipulations of oscillatory integrals
leading to terms many orders smaller; to work with exact identities is a
nice simplification over work with expansions to finite order, where one
would have to go back and say how many orders were required at the start.

The infrastructure here is used to organize and prove numerous estimates
and calculations for the reflecting argument; it's not a direct translation
of the manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Ultra

variable {α β : Type} {A B C : Type} {R S : Type}

/-! ## A compactness notion

An internal set of representatives may describe a compact set: every
representative readable, the set precisely the image. Note this needn't
capture every rep. Typical example: closed interval.
-/

section
variable [Reps α R]

structure CompactModel (s : Set α) (t : Hy (Set R)) : Prop where
  sound {x : Hy R} : Ev (x ∈ t) → ∃ a ∈ s, Reads a x
  complete {a} : a ∈ s → ∃ x : Hy R, Ev (x ∈ t) ∧ Reads a x

@[expose] def CompactZ (s : Set α) : Prop :=
  ∃ t : Hy (Set R), CompactModel s t

/-- Support contained in some compact subset, working within `s`. -/
@[expose] def SupportZ [Zero β] (f : α → β) (s : Set α) : Prop :=
  ∃ t, CompactZ t ∧ t ⊆ s ∧ ∀ x ∈ s, f x ≠ 0 → x ∈ t

abbrev HasCompactSupportZ [Zero β] (f : α → β) : Prop :=
  SupportZ f Set.univ

end

@[expose] def BoundSupportZ [Prices α] [Zero β] (f : α → β) : Prop :=
  ∃ p, ∀ x, f x ≠ 0 → Price p x

/-! ## Finite quadrature rules -/

structure Rule (R : Type) where
  Index : Type
  indices : Finset Index
  x : Index → R
  weight : Index → ℝ

namespace Rule

@[expose] def eval [AddCommMonoid S] [SMul ℝ S] (q : Rule R) (f : R → S) : S :=
  ∑ i ∈ q.indices, q.weight i • f (q.x i)

@[expose] def mass (q : Rule R) : ℝ :=
  ∑ i ∈ q.indices, q.weight i

@[expose] def set (q : Rule R) : Set R :=
  q.x '' (q.indices : Set q.Index)

@[expose] def Signed (q : Rule R) : Prop :=
  (∀ i ∈ q.indices, 0 ≤ q.weight i) ∨ (∀ i ∈ q.indices, q.weight i ≤ 0)

end Rule

variable [Zoom]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-! ## Measures -/

/-- Linear integral, depending only on the function in a specified region. -/
structure MeasureZ (α : Type) where
  set : Set α
  eval : (α → K) →ₗ[K] K
  congr {f g} : Set.EqOn f g set → eval f = eval g

@[expose] def integralZ (μ : MeasureZ α) (f : α → B) : B :=
  Cart.coord.symm fun i => μ.eval (fun x => Cart.coord (f x) i)

scoped notation3 "∫ᶻ "(...)", "r:60:(scoped f => f)" ∂"μ:70 => integralZ μ r

@[expose] def MeasureZ.mass (μ : MeasureZ α) : K := ∫ᶻ _ : α, (1:K) ∂μ

section
variable [Reps α R]

structure IntegrableZ [Reps β S] [Zero β] (f : α → β) (μ : MeasureZ α) : Prop where
  lifts : LiftsOn f μ.set
  support : SupportZ f μ.set

structure Rule.Valid (s : Set α) (q : Hy (Rule R)) : Prop where
  signed : Ev (Rule.Signed q)
  nodes {x : Hy R} : Ev (x ∈ Rule.set q) → ∃ a ∈ s, Reads a x
  mass : Moderate (Rule.mass q)

/-- A sampler representing the measure. -/
structure Samples (μ : MeasureZ α) (q : Hy (Rule R)) : Prop where
  valid : Rule.Valid μ.set q
  reads_k {f : α → K} {g : Hy (R → ℝ)} : ModelsOn f g μ.set →
    Reads (integralZ μ f) (Rule.eval q g)

/-- A compact measure with some sampler. -/
class MeasureZ.Finite (μ : MeasureZ α) : Prop where
  compact_set : CompactZ μ.set
  exists_samples : ∃ q : Hy (Rule R), Samples μ @q

structure MeasureZ.Crop (μ : MeasureZ α) (t : Set α) (ν : MeasureZ α) : Prop where
  finite : ν.Finite
  subset : ν.set ⊆ μ.set
  contains : t ⊆ ν.set
  integral_k {f : α → K} : LiftsOn f μ.set → (∀ x ∈ μ.set, f x ≠ 0 → x ∈ t) →
    integralZ μ f = integralZ ν f

class MeasureZ.Local (μ : MeasureZ α) : Prop where
  crop {t : Set α} : CompactZ t → t ⊆ μ.set → ∃ ν, μ.Crop t ν

instance (priority := low) (μ : MeasureZ α) [h : μ.Finite] : μ.Local where
  crop _ hs := ⟨μ, h, .rfl, hs, fun _ _ => rfl⟩

theorem MeasureZ.compact_set (μ : MeasureZ α) [μ.Finite] : CompactZ μ.set :=
  MeasureZ.Finite.compact_set

theorem MeasureZ.exists_samples (μ : MeasureZ α) [μ.Finite] :
    ∃ q : Hy (Rule R), Samples μ @q := MeasureZ.Finite.exists_samples

theorem MeasureZ.crop (μ : MeasureZ α) [μ.Local] {t : Set α}
    (ht : CompactZ t) (hs : t ⊆ μ.set) : ∃ ν, μ.Crop t ν :=
  MeasureZ.Local.crop ht hs

end

/-! ## Linear algebra -/

theorem integralZ_k (μ : MeasureZ α) (f : α → K) :
    integralZ μ f = μ.eval f := rfl

theorem Cart.coord_integralZ (μ : MeasureZ α) (f : α → B) (i : Cart.Index B) :
    Cart.coord (integralZ μ f) i = ∫ᶻ x, Cart.coord (f x) i ∂μ := by
  rw [integralZ, LinearEquiv.apply_symm_apply]; rfl

theorem integralZ_congr {μ : MeasureZ α} {f g : α → B} (h : Set.EqOn f g μ.set) :
    integralZ μ f = integralZ μ g := by
  apply Cart.coord.injective
  funext i
  rw [Cart.coord_integralZ, Cart.coord_integralZ, integralZ_k, integralZ_k]
  exact μ.congr fun x hx => congrArg (fun z => Cart.coord z i) (h hx)

theorem integralZ_congr' {μ : MeasureZ α} {f g : α → B} (h : ∀ x ∈ μ.set, f x = g x) :
    integralZ μ f = integralZ μ g := integralZ_congr h

theorem integralZ_add (μ : MeasureZ α) (f g : α → B) :
    ∫ᶻ x, f x + g x ∂μ = integralZ μ f + integralZ μ g := by
  apply Cart.coord.injective
  funext i
  simp only [map_add, Pi.add_apply, Cart.coord_integralZ, integralZ_k]
  exact μ.eval.map_add ..

theorem integralZ_smul (μ : MeasureZ α) (c : K) (f : α → B) :
    ∫ᶻ x, c • f x ∂μ = c • integralZ μ f := by
  apply Cart.coord.injective
  funext i
  simp only [map_smul, Pi.smul_apply, Cart.coord_integralZ, integralZ_k]
  exact μ.eval.map_smul ..

@[expose] def MeasureZ.integralLinear (μ : MeasureZ α) : (α → B) →ₗ[K] B where
  toFun := integralZ μ
  map_add' := integralZ_add μ
  map_smul' := integralZ_smul μ

@[simp] theorem integralZ_zero (μ : MeasureZ α) : ∫ᶻ _ : α, (0:B) ∂μ = 0 :=
  (μ.integralLinear (B:=B)).map_zero

theorem integralZ_neg (μ : MeasureZ α) (f : α → B) :
    ∫ᶻ x, -f x ∂μ = -integralZ μ f :=
  μ.integralLinear.map_neg f

theorem integralZ_sub (μ : MeasureZ α) (f g : α → B) :
    ∫ᶻ x, f x - g x ∂μ = integralZ μ f - integralZ μ g :=
  μ.integralLinear.map_sub f g

theorem integralZ_sum {ι : Type*} (μ : MeasureZ α) (s : Finset ι) (f : ι → α → B) :
    ∫ᶻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, integralZ μ (f i) := by
  simp only [← Finset.sum_apply]
  exact map_sum μ.integralLinear f s

theorem integralZ_const_mul (μ : MeasureZ α) (c : K) (f : α → K) :
    ∫ᶻ x, c * f x ∂μ = c * integralZ μ f := integralZ_smul μ c f

theorem integralZ_mul_const (μ : MeasureZ α) (f : α → K) (c : K) :
    ∫ᶻ x, f x * c ∂μ = integralZ μ f * c := by
  simp only [mul_comm _ c, integralZ_const_mul]

theorem integralZ_smul_const (μ : MeasureZ α) (f : α → K) (c : B) :
    ∫ᶻ x, f x • c ∂μ = integralZ μ f • c := by
  apply Cart.coord.injective
  funext i
  simp only [Cart.coord_integralZ, map_smul, Pi.smul_apply, smul_eq_mul, integralZ_mul_const]

theorem integralZ_const (μ : MeasureZ α) (c : B) :
    ∫ᶻ _ : α, c ∂μ = μ.mass • c := by
  simpa only [one_smul, MeasureZ.mass] using integralZ_smul_const μ (fun _ => 1) c

theorem map_integralZ (μ : MeasureZ α) (f : α → B) (e : B →ₗ[K] C) :
    e (integralZ μ f) = ∫ᶻ x, e (f x) ∂μ := by
  let := Fintype.ofFinite (Cart.Index B)
  rw [← Cart.sum_coord (integralZ μ f)]
  simp only [map_sum, map_smul]
  simp only [Cart.coord_integralZ, ← integralZ_smul_const, ← integralZ_sum]
  apply integralZ_congr
  intro x _
  simp only [← map_smul, ← map_sum, Cart.sum_coord]

theorem fst_integralZ (μ : MeasureZ α) (f : α → B × C) :
    (integralZ μ f).1 = ∫ᶻ x, (f x).1 ∂μ :=
  map_integralZ μ f (LinearMap.fst K B C)

theorem snd_integralZ (μ : MeasureZ α) (f : α → B × C) :
    (integralZ μ f).2 = ∫ᶻ x, (f x).2 ∂μ :=
  map_integralZ μ f (LinearMap.snd K B C)

theorem integralZ_pair (μ : MeasureZ α) (f : α → B) (g : α → C) :
    ∫ᶻ x, (f x, g x) ∂μ = (integralZ μ f, integralZ μ g) :=
  Prod.ext (fst_integralZ ..) (snd_integralZ ..)

theorem integralZ_apply {ι : Type} [Finite ι] {D : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    [∀ i, Prices (D i)] [∀ i, Arcs (D i)] [∀ i, Cart (D i)]
    (μ : MeasureZ α) (f : α → ∀ i, D i) (i : ι) :
    integralZ μ f i = ∫ᶻ x, f x i ∂μ :=
  map_integralZ μ f (LinearMap.proj i)

/-! ## Measure constructors -/

namespace MeasureZ

@[expose] def copy (μ : MeasureZ α) (s : Set α) (h : μ.set = s) : MeasureZ α where
  set := s
  eval := μ.eval
  congr := h ▸ μ.congr

theorem copy_eq (μ : MeasureZ α) (s : Set α) (h : μ.set = s) :
    μ.copy s h = μ := by subst s; rfl

@[expose] def map (μ : MeasureZ α) (t : Set β) (f : α → β)
    (h : Set.MapsTo f μ.set t) : MeasureZ β where
  set := t
  eval := {
    toFun := fun g => μ.eval (g ∘ f)
    map_add' := fun _ _ => μ.eval.map_add ..
    map_smul' := fun _ _ => μ.eval.map_smul ..
  }
  congr e := μ.congr (e.comp_right h)

theorem integralZ_map (μ : MeasureZ α) (t : Set β) (f : α → β)
    (h : Set.MapsTo f μ.set t) (g : β → B) :
    integralZ (μ.map t f h) g = ∫ᶻ x, g (f x) ∂μ := rfl

@[expose] def zero (s : Set α) : MeasureZ α where
  set := s
  eval := 0
  congr := fun _ => rfl

@[expose] def point (s : Set α) (x : α) (hx : x ∈ s) (m : K) : MeasureZ α where
  set := s
  eval := m • LinearMap.proj x
  congr e := congrArg (m * ·) (e hx)

theorem point_mass (s : Set α) (x : α) (hx : x ∈ s) (m : K) :
    (point s x hx m).mass = m := mul_one m

open Classical in
def choice (s : Set α) (P : MeasureZ α → Prop) : {μ : MeasureZ α // μ.set = s} :=
  if h : ∃ μ : MeasureZ α, μ.set = s ∧ P μ then ⟨h.choose, h.choose_spec.1⟩
  else ⟨zero s, rfl⟩

@[expose] def choose (s : Set α) (P : MeasureZ α → Prop) : MeasureZ α :=
  (choice s P).val.copy s (choice s P).property

theorem choose_spec {s : Set α} {P : MeasureZ α → Prop}
    (h : ∃ μ : MeasureZ α, μ.set = s ∧ P μ) : P (choose s P) := by
  rw [choose, copy_eq, choice, dite_eq_left h]
  exact h.choose_spec.2

@[expose] def ofRule [Reps α R] (s : Set α) (q : Hy (Rule R)) : MeasureZ α :=
  choose s (fun μ => Samples μ q)

/-- Extend a linear relation to a measure. -/
theorem extend (s : Set α) (P : (α → K) → K → Prop)
    (single : ∀ {f x y}, P f x → P f y → x = y)
    (vanish : ∀ {f}, Set.EqOn f 0 s → P f 0)
    (add : ∀ {f g x y}, P f x → P g y → P (f + g) (x + y))
    (smul : ∀ (c : K) {f x}, P f x → P (c • f) (c • x)) :
    ∃ μ : MeasureZ α, μ.set = s ∧ ∀ {f x}, P f x → integralZ μ f = x := by
  let D : Submodule K (α → K) := {
    carrier := {f | ∃ x, P f x}
    zero_mem' := ⟨_, vanish fun _ _ => rfl⟩
    add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, add hf hg⟩
    smul_mem' := fun c _ ⟨_, hf⟩ => ⟨_, smul c hf⟩
  }
  choose u hu using fun f : D => (show ∃ x, P f x from f.property)
  let v : D →ₗ[K] K := {
    toFun := u
    map_add' := fun f g => single (hu _) (add (hu f) (hu g))
    map_smul' := fun c f => single (hu _) (smul c (hu f))
  }
  obtain ⟨l, e⟩ := v.exists_extend
  have spec {f x} (h : P f x) : l f = x :=
    let f' : D := ⟨f, x, h⟩
    (DFunLike.congr_fun e f').trans (single (hu f') h)
  refine ⟨⟨s, l, ?_⟩, rfl, spec⟩
  intro f g h
  rw [← sub_eq_zero, ← map_sub]
  exact spec (vanish (fun _ ha => sub_eq_zero.mpr (h ha)))

end MeasureZ

/-! ## Cartesian conventions -/

namespace Cart

@[expose] def const (t : K) : A := coord.symm (fun _ => t)

@[expose] def one : A := const 1

@[expose] def size (x : A) : K :=
  letI := Fintype.ofFinite (Index A)
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Option (Index A) => i.elim 0 (fun j => |coord x j|))

@[expose] def LE (x y : A) : Prop := ∀ i, coord x i ≤ coord y i

open Classical in
@[expose] def update (x : A) (i : Index A) (v : K) : A :=
  coord.symm (Function.update (coord x) i v)

@[expose] def uIcc (a b : A) : Set A :=
  {x | ∀ i, coord x i ∈ Set.uIcc (coord a i) (coord b i)}

@[simp] theorem coord_const (t : K) (i : Index A) :
    coord (const t : A) i = t := by
  rw [const, LinearEquiv.apply_symm_apply]

@[simp] theorem coord_one (i : Index A) : coord (one : A) i = 1 := coord_const 1 i

@[simp] theorem const_zero : const 0 = (0:A) := by
  apply coord.injective
  funext i
  rw [coord_const, map_zero]
  rfl

@[simp] theorem coord_update_same (x : A) (i : Index A) (v : K) :
    coord (update x i v) i = v := by
  classical
  rw [update, LinearEquiv.apply_symm_apply, Function.update_self]

theorem coord_update_of_ne (x : A) {i j : Index A} (h : j ≠ i) (v : K) :
    coord (update x i v) j = coord x j := by
  classical
  rw [update, LinearEquiv.apply_symm_apply, Function.update_of_ne h]

theorem left_mem_uIcc (a b : A) : a ∈ uIcc a b := fun _ => Set.left_mem_uIcc

theorem right_mem_uIcc (a b : A) : b ∈ uIcc a b := fun _ => Set.right_mem_uIcc

end Cart

@[expose] def CartInt (x : A) : Prop := ∀ i, IntK (Cart.coord x i)

@[expose] def PeriodicZ (f : A → α) : Prop :=
  ∀ x z, CartInt z → f (x+z) = f x

@[simp] theorem cartInt_k {x : K} : CartInt x ↔ IntK x :=
  ⟨fun h => h (), fun h _ => h⟩

namespace CartInt

@[simp] theorem zero : CartInt (0:A) := by intro i; rw [map_zero]; exact .zero

@[simp] theorem one : CartInt (Cart.one : A) := by intro i; rw [Cart.coord_one]; exact .one

theorem add {x y : A} (hx : CartInt x) (hy : CartInt y) : CartInt (x+y) := by
  intro i
  rw [map_add]
  exact (hx i).add (hy i)

theorem neg {x : A} (hx : CartInt x) : CartInt (-x) := by
  intro i
  rw [map_neg]
  exact (hx i).neg

theorem sub {x y : A} (hx : CartInt x) (hy : CartInt y) : CartInt (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end CartInt

/-! ## Boxes via quadrature

Auxiliary definitions concentrated in `ZBox`. All Cartesian measures are
independent of `Reps` for the domain; construct them via coordinates instead.
For continuous boxes, a uniform midpoint rule with flat mesh.
-/

@[expose] def Cart.content (a b : A) : K :=
  letI := Fintype.ofFinite (Cart.Index A)
  ∏ i, (Cart.coord b i - Cart.coord a i)

namespace ZBox

section
variable {ι : Type} [Fintype ι]

open Classical in
@[expose] def midpointRule (n : ℕ) (a b : ι → ℝ) : Rule (ι → ℝ) where
  Index := ι → Fin n
  indices := Finset.univ
  x j i := a i + (b i - a i) * (((j i).val + 1/2 : ℝ) / n)
  weight _ := ∏ i, ((b i - a i) / n)

open Classical in
@[expose] def latticeRule (a b : ι → ℤ) : Rule (ι → ℝ) where
  Index := ι → ℤ
  indices := Finset.Icc a b
  x j i := j i
  weight _ := 1

end

@[expose] def Fine (n : Hy ℕ) : Prop :=
  Ev (0 < n) ∧ Flat (1 / (n:ℝ))

@[expose] def mesh : Hy ℕ :=
  Classical.epsilon (α := Hy ℕ) Fine

@[expose] def rawFloor (x : K) : Hy ℤ :=
  (show ∃ z : Hy ℤ, Reads x.floor (↑z) from IntK.floor x).choose

@[expose] def continuous (a b : A) : Hy (Rule (Cart.Index A → ℝ)) :=
  letI := Fintype.ofFinite (Cart.Index A)
  midpointRule mesh (rep (Cart.coord a)) (rep (Cart.coord b))

@[expose] def discrete (a b : A) : Hy (Rule (Cart.Index A → ℝ)) :=
  letI := Fintype.ofFinite (Cart.Index A)
  latticeRule (fun i => -rawFloor (-(Cart.coord a i))) (fun i => rawFloor (Cart.coord b i))

@[expose] def ofRule (s : Set A) (q : Hy (Rule (Cart.Index A → ℝ))) : MeasureZ A :=
  (MeasureZ.ofRule (Cart.coord.symm ⁻¹' s) q).map s Cart.coord.symm (fun _ => id)

@[expose] def gridSet (a b : A) : Set A :=
  {x | CartInt x ∧ Cart.LE a x ∧ Cart.LE x b}

def gridAux (a b : A) : {μ : MeasureZ A // μ.set = gridSet a b} :=
  ⟨ofRule _ (discrete a b), rfl⟩

@[expose] def viaRule (a b : A) : MeasureZ A :=
  ofRule (Cart.uIcc a b) (continuous a b)

-- Insist on this normalization so the total mass formula is available
-- right here; the alternative branch won't be taken.

open Classical in
def boxAux (a b : A) : {μ : MeasureZ A // μ.set = Cart.uIcc a b ∧ μ.mass = Cart.content a b} :=
  if h : (viaRule a b).mass = Cart.content a b then ⟨viaRule a b, rfl, h⟩
  else ⟨MeasureZ.point _ a (Cart.left_mem_uIcc a b) _, rfl, MeasureZ.point_mass ..⟩

end ZBox

/-- Oriented closed box between two endpoints. -/
@[expose] def boxZ (a b : A) : MeasureZ A :=
  (ZBox.boxAux a b).val.copy _ (ZBox.boxAux a b).property.1

/-- Unit box. -/
@[expose] def unitZ : MeasureZ A := boxZ 0 Cart.one

/-- Lattice in unoriented closed box (empty on reversed endpoint order). -/
@[expose] def gridBoxZ (a b : A) : MeasureZ A :=
  (ZBox.gridAux a b).val.copy _ (ZBox.gridAux a b).property

scoped notation3 "∫ᶻ "(...)" in "a".."b", "r:60:(scoped f => integralZ (boxZ a b) f) => r

theorem boxZ_mass (a b : A) : (boxZ a b).mass = Cart.content a b :=
  (ZBox.boxAux a b).property.2

theorem ZBox.box_eq (a b : A) (h : (viaRule a b).mass = Cart.content a b) :
    boxZ a b = viaRule a b := by
  rw [boxZ, MeasureZ.copy_eq, boxAux, dite_eq_left h]

theorem ZBox.grid_eq (a b : A) :
    gridBoxZ a b = ofRule (gridSet a b) (discrete a b) := by rw [gridBoxZ, MeasureZ.copy_eq]; rfl

@[simp] theorem unitZ_mass : (unitZ : MeasureZ A).mass = 1 := by
  rw [unitZ, boxZ_mass, Cart.content]
  simp

theorem unitZ_const (c : B) : ∫ᶻ _ : A, c ∂unitZ = c := by
  rw [integralZ_const, unitZ_mass, one_smul]

theorem boxZ_set (a b : A) : (boxZ a b).set = Cart.uIcc a b := rfl

theorem mem_gridBoxZ_set {x a b : A} :
    x ∈ (gridBoxZ a b).set ↔ CartInt x ∧ Cart.LE a x ∧ Cart.LE x b := Iff.rfl

theorem boxZ_set_k (a b : K) : (boxZ a b).set = Set.uIcc a b :=
  Set.ext fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem mem_gridBoxZ_set_k {x a b : K} :
    x ∈ (gridBoxZ a b).set ↔ IntK x ∧ a ≤ x ∧ x ≤ b :=
  ⟨fun h => ⟨h.1 (), h.2.1 (), h.2.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2⟩⟩

/-! ## Full-space measures -/

open Filter

namespace MeasureZ

@[expose] def improper (s : Set α) (μ : K → MeasureZ α) : MeasureZ α :=
  choose s fun ν => ∀ (f : α → K) (x : K), (∀ᶠ r in atTop, integralZ (μ r) f = x) →
    integralZ ν f = x

theorem improper_spec {s : Set α} {μ : K → MeasureZ α} (hs : ∀ r, (μ r).set ⊆ s)
    {f : α → B} {x : B} (h : ∀ᶠ r in atTop, integralZ (μ r) f = x) :
    integralZ (improper s μ) f = x := by
  let P (f : α → K) (x : K) := ∀ᶠ r in atTop, integralZ (μ r) f = x
  obtain ⟨ν, hsν, hν⟩ : ∃ ν : MeasureZ α, ν.set = s ∧ ∀ {g y}, P g y → integralZ ν g = y := by
    apply extend
    · intro g y z hy hz
      obtain ⟨_, hy, hz⟩ := (hy.and hz).exists
      exact hy.symm.trans hz
    · exact fun hg => Eventually.of_forall fun r =>
        (integralZ_congr (hg.mono (hs r))).trans (integralZ_zero _)
    · intro f g x y hx hy
      exact (hx.and hy).mono fun r h => (integralZ_add (μ r) f g).trans (congrArg₂ _ h.1 h.2)
    · intro c g y h
      exact h.mono fun r e => (integralZ_smul (μ r) c g).trans (congrArg (c • ·) e)
  let Q (ν : MeasureZ α) := ∀ g y, P g y → integralZ ν g = y
  have spec : Q (improper s μ) := choose_spec (P := Q) ⟨ν, hsν, fun _ _ => hν⟩
  apply Cart.coord.injective
  funext i
  rw [Cart.coord_integralZ]
  exact spec _ _ (h.mono fun r e => by rw [← Cart.coord_integralZ, e])

end MeasureZ

/-- Cartesian volume. -/
@[expose] def volumeZ : MeasureZ A :=
  .improper Set.univ fun r => boxZ (Cart.const (-r)) (Cart.const r)

/-- Lattice sum. -/
@[expose] def gridZ : MeasureZ A :=
  .improper {x | CartInt x} fun r => gridBoxZ (Cart.const (-r)) (Cart.const r)

scoped notation3 "∫ᶻ "(...)", "r:60:(scoped f => integralZ volumeZ f) => r

theorem volumeZ_spec {f : A → B} {x : B}
    (h : ∀ᶠ r in atTop, integralZ (boxZ (Cart.const (-r)) (Cart.const r)) f = x) :
    ∫ᶻ y, f y = x := MeasureZ.improper_spec (fun _ => Set.subset_univ _) h

theorem gridZ_spec {f : A → B} {x : B}
    (h : ∀ᶠ r in atTop, integralZ (gridBoxZ (Cart.const (-r)) (Cart.const r)) f = x) :
    ∫ᶻ y, f y ∂gridZ = x := by
  apply MeasureZ.improper_spec _ h
  exact fun _ _ hx => hx.1

theorem volumeZ_set : (volumeZ : MeasureZ A).set = Set.univ := rfl

theorem mem_gridZ_set {x : A} : x ∈ gridZ.set ↔ CartInt x := Iff.rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
