module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Function-space vocabulary and shapes for high-frequency calculations

Regularity and capacity come in two rather independent parts:

* `Arc`, modeled on analytic arcs on an open disk. This gives access to a
  Schwarz principle and a very useful automatic improvement of price bounds
  on derivatives. Specifically, if on a ball we have this regularity, a
  price bound for the values, and the corresponding scale-invariant bound
  for derivatives is needed, we can use **just these hypotheses**. No
  counting of derivatives.
* `LiftsOn`, the ability to lift the values to raw representatives at each
  level of the sequence (no regularity asked). Essential for getting back
  from the symbolic calculations to actual ones.

In this file also: vector shapes (products, arrays); the coordinate interface
for general finite vector shapes is `Cart`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra

section
variable [Zoom]

/-- The open unit disk in the price sense. -/
@[expose] def delta : Set K := {t | High 0 t}

class Arcs (A : Type) where
  arc : (K → A) → Prop
  congr {f g} : arc f → Set.EqOn f g delta → arc g
  const (a : A) : arc (fun _ => a)

/-- Primitive analytic path test. Only values on `delta` matter. -/
abbrev Arc {A : Type} [Arcs A] (f : K → A) : Prop := Arcs.arc f

/-- Carries arcs in `S` to arcs. -/
@[expose] def Hol {A B : Type} [Arcs A] [Arcs B] (f : A → B) (S : Set A) : Prop :=
  ∀ ⦃g : K → A⦄, Arc g → Set.MapsTo g delta S → Arc (fun t => f (g t))

instance : Arcs K where
  arc f := ∀ r : ℝ, 0 < r → ∀ p : ℝ, ∃ P : Polynomial K,
    ∀ t, Price r t → Price p (f t - P.eval t)
  congr h e r hr p := by
    obtain ⟨P,hP⟩ := h r hr p
    exact ⟨P, fun _ ht => (e (ht.high hr)) ▸ hP _ ht⟩
  const a _ _ _ := ⟨Polynomial.C a, fun _ _ => by rw [Polynomial.eval_C, sub_self]; exact .zero⟩

theorem arc_k_iff (f : K → K) : Arc f ↔ ∀ r : ℝ, 0 < r → ∀ p : ℝ, ∃ P : Polynomial K,
    ∀ t, Price r t → Price p (f t - P.eval t) := Iff.rfl

theorem Arc.const {A : Type} [Arcs A] (a : A) : Arc (fun _ => a) := Arcs.const a

theorem Arc.congr {A : Type} [Arcs A] {f g : K → A}
    (h : Arc f) (e : Set.EqOn f g delta) : Arc g := Arcs.congr h e

section

variable {A B : Type} [Add A] [SMul K A]
variable [Sub B] [SMul K B] [Prices B]

/-- Directional derivative by limits. -/
@[expose] def HasDifZ (f : A → B) (x v : A) (b : B) : Prop :=
  ∀ p : ℝ, ∃ r : ℝ, ∀ t : K, Price r t → t ≠ 0 →
    Price p (t⁻¹ • (f (x + t • v) - f x) - b)

open Classical in
/-- Directional derivative (unspecified if nonexistent). -/
@[expose] def difZ (f : A → B) (x v : A) : B :=
  if h : ∃ b, HasDifZ f x v b then h.choose else f x

end

/-- A finite vector shape. -/
class Cart (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] where
  Index : Type
  finite : Finite Index
  coord : A ≃ₗ[K] Index → K
  price_iff {p a} : Price p a ↔ ∀ i, Price p (coord a i)
  arc_iff {f} : Arc f ↔ ∀ i, Arc (fun t => coord (f t) i)

attribute [instance] Cart.finite

/-- Raw counterpart of a finite vector shape. -/
class RepsCart (A R : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] where
  coord : R ≃ₗ[ℝ] Cart.Index A → ℝ
  reads_iff {a : A} {x : Hy R} : Reads a x ↔ ∀ i, Reads (Cart.coord a i) (coord x i)

/-! ## Lifting -/

section
variable {A B R S : Type} [Reps A R] [Reps B S]

/-- `g` models `f` at every representative over `U`. -/
@[expose] def ModelsOn (f : A → B) (g : Hy (R → S)) (U : Set A) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → Reads (f a) (g x)

@[expose] def LiftsOn (f : A → B) (U : Set A) : Prop :=
  ∃ g : Hy (R → S), ModelsOn f g U

/-- Global liftability. -/
abbrev Lifts (f : A → B) : Prop := LiftsOn f Set.univ

end

end

/-! ## Domains -/

variable {ι : Type} {p : ℝ}

/-- Width-disk about `a`. -/
@[expose] def disc {A : Type} [Sub A] [Prices A] (p : ℝ) (a : A) : Set A :=
  {b | High p (b - a)}

/-- Width-box about `a`. -/
@[expose] def box {A : ι → Type} [∀ i, Sub (A i)] [∀ i, Prices (A i)]
    (r : ι → ℝ) (a : ∀ i, A i) : Set (∀ i, A i) :=
  {b | ∀ i, High (r i) (b i - a i)}

/-! ## Arrays

Arrays need not be finite. Pricing is **uniform**, though the arc and
representation tests are pointwise. In particular an arc needn't have a
price. (Finite vector shape conclusions use finiteness.)
-/

section Pi

variable {A R : ι → Type} {f : ∀ i, A i}

section Price
variable [∀ i, Prices (A i)]

instance : Prices (∀ i, A i) where
  price p a := ∀ i, Price p (a i)
  mono h g i := (h i).mono g
  close h i := Price.close fun q hq => h q hq i

theorem price_pi_iff : Price p f ↔ ∀ i, Price p (f i) := Iff.rfl
theorem Price.apply (h : Price p f) (i : ι) : Price p (f i) := h i

theorem High.apply (h : High p f) (i : ι) : High p (f i) :=
  let ⟨_,hq,h⟩ := h
  (h i).high hq

open Filter Topology in
theorem high_pi_iff [Finite ι] : High p f ↔ ∀ i, High p (f i) := by
  refine ⟨High.apply, fun h => ?_⟩
  have h' : ∀ᶠ q in 𝓝[>] p, ∀ i, Price q (f i) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨r,hr,h⟩ := h i
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with q hq
    exact h.mono (le_of_lt hq)
  obtain ⟨q,hq,h⟩ := (eventually_mem_nhdsWithin.and h').exists
  exact ⟨q,hq,h⟩

open Filter in
instance [Finite ι] [∀ i, PriceFinite (A i)] : PriceFinite (∀ i, A i) where
  exists_price a := by
    have h : ∀ᶠ p in atBot, ∀ i, Price p (a i) := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨r,hr⟩ := exists_price (a i)
      exact (eventually_le_atBot r).mono fun _ => hr.mono
    exact h.exists

instance [∀ i, AddCommGroup (A i)] [∀ i, PriceGroup (A i)] : PriceGroup (∀ i, A i) where
  zero _ := .zero
  add h g i := (h i).add (g i)
  neg h i := (h i).neg
  sep h := funext fun i => zero_of_price fun p => h p i

instance [∀ i, One (A i)] [∀ i, PriceOne (A i)] : PriceOne (∀ i, A i) where
  one _ := .one

instance [∀ i, Mul (A i)] [∀ i, PriceMul (A i)] : PriceMul (∀ i, A i) where
  mul h g i := (h i).mul (g i)

instance {B : Type} [Prices B] [∀ i, SMul B (A i)] [∀ i, PriceSMul B (A i)] :
    PriceSMul B (∀ i, A i) where
  smul h g i := h.smul (g i)

open Filter in
instance [∀ i, AddCommGroup (A i)] [∀ i, PriceGroup (A i)] [∀ i, PriceComplete (A i)] :
    PriceComplete (∀ i, A i) where
  complete {s} h := by
    have hi (i) : PriceCauchy (fun n => s n i) := by
      intro p
      obtain ⟨n,g⟩ := h p
      exact ⟨n, fun _ hk _ hl => g _ hk _ hl i⟩
    choose a ha using fun i => (hi i).complete
    refine ⟨a, fun p => ?_⟩
    obtain ⟨n,g⟩ := h p
    refine eventually_atTop.mpr ⟨n, fun k hk i => ?_⟩
    exact ((ha i).sub_price (eventually_atTop.mpr
      ⟨n, fun _ hl => g _ hl k hk i⟩)).sub_symm

end Price

section Arc
variable [Zoom] [∀ i, Arcs (A i)]

instance : Arcs (∀ i, A i) where
  arc f := ∀ i, Arc (fun t => f t i)
  congr h g i := (h i).congr fun _ ht => congrFun (g ht) i
  const _ _ := .const _

variable {g : K → ∀ i, A i}
theorem arc_pi_iff : Arc g ↔ ∀ i, Arc (fun t => g t i) := Iff.rfl

theorem Arc.apply (h : Arc g) (i) : Arc (fun t => g t i) := h i
end Arc

section Reps
variable [∀ i, Reps (A i) (R i)] {x : Hy (∀ i, R i)}

instance : Reps (∀ i, A i) (∀ i, R i) where
  Reads f x := ∀ i, Reads (f i) (x i)
  exists_reads f := ⟨fun i => rep (f i), fun i => .rep (f i)⟩
  unique h g := funext fun i => (h i).uniq (g i)
  congr h g i := (h i).congr (g.mono fun e => congrFun e i)

theorem reads_pi_iff : Reads f x ↔ ∀ i, Reads (f i) (x i) := Iff.rfl
theorem Reads.apply (h : Reads f x) (i : ι) : Reads (f i) (x i) := h i

instance [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (R i)] [∀ i, RepsGroup (A i) (R i)] :
    RepsGroup (∀ i, A i) (∀ i, R i) where
  zero _ := .zero
  add h g i := (h i).add (g i)
  neg h i := (h i).neg

instance [∀ i, One (A i)] [∀ i, One (R i)] [∀ i, RepsOne (A i) (R i)] :
    RepsOne (∀ i, A i) (∀ i, R i) where
  one _ := .one

instance [∀ i, Mul (A i)] [∀ i, Mul (R i)] [∀ i, RepsMul (A i) (R i)] :
    RepsMul (∀ i, A i) (∀ i, R i) where
  mul h g i := (h i).mul (g i)

instance {B S : Type} [Reps B S] [∀ i, SMul B (A i)] [∀ i, SMul S (R i)]
    [∀ i, RepsSMul B S (A i) (R i)] :
    RepsSMul B S (∀ i, A i) (∀ i, R i) where
  smul h g i := h.smul (g i)

end Reps
end Pi

/-! ## Products -/

section Prod
variable {A R B S : Type} {x : A × B} {a : A} {b : B}

section Price
variable [Prices A] [Prices B]

instance : Prices (A × B) where
  price p x := Price p x.1 ∧ Price p x.2
  mono h g := ⟨h.1.mono g, h.2.mono g⟩
  close h := ⟨Price.close fun _ g => (h _ g).1, Price.close fun _ g => (h _ g).2⟩

theorem price_prod_iff : Price p x ↔ Price p x.1 ∧ Price p x.2 := Iff.rfl
theorem Price.fst (h : Price p x) : Price p x.1 := h.1
theorem Price.snd (h : Price p x) : Price p x.2 := h.2
theorem Price.pair (h : Price p a) (g : Price p b) : Price p (a,b) := ⟨h,g⟩

theorem High.fst (h : High p x) : High p x.1 :=
  let ⟨_,hq,h⟩ := h
  h.1.high hq

theorem High.snd (h : High p x) : High p x.2 :=
  let ⟨_,hq,h⟩ := h
  h.2.high hq

theorem High.pair (h : High p a) (g : High p b) : High p (a,b) :=
  let ⟨_,hq,h⟩ := h
  let ⟨_,hr,g⟩ := g
  ⟨_,lt_min hq hr,h.mono (min_le_left ..),g.mono (min_le_right ..)⟩

theorem high_prod_iff : High p x ↔ High p x.1 ∧ High p x.2 :=
  ⟨fun h => ⟨h.fst,h.snd⟩, fun h => h.1.pair h.2⟩

instance [PriceFinite A] [PriceFinite B] : PriceFinite (A × B) where
  exists_price x :=
    let ⟨p,h⟩ := exists_price x.1
    let ⟨q,g⟩ := exists_price x.2
    ⟨min p q,h.mono (min_le_left ..),g.mono (min_le_right ..)⟩

instance [AddCommGroup A] [AddCommGroup B] [PriceGroup A] [PriceGroup B] :
    PriceGroup (A × B) where
  zero := ⟨.zero,.zero⟩
  add h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg h := ⟨h.1.neg,h.2.neg⟩
  sep h := Prod.ext (zero_of_price fun p => (h p).1) (zero_of_price fun p => (h p).2)

instance [One A] [One B] [PriceOne A] [PriceOne B] : PriceOne (A × B) where
  one := ⟨.one,.one⟩

instance [Mul A] [Mul B] [PriceMul A] [PriceMul B] : PriceMul (A × B) where
  mul h g := ⟨h.1.mul g.1,h.2.mul g.2⟩

instance {C : Type} [Prices C] [SMul C A] [SMul C B] [PriceSMul C A] [PriceSMul C B] :
    PriceSMul C (A × B) where
  smul h g := ⟨h.smul g.1,h.smul g.2⟩

instance [Sub A] [Sub B] [PriceComplete A] [PriceComplete B] :
    PriceComplete (A × B) where
  complete {s} h := by
    have ha : PriceCauchy (fun n => (s n).1) :=
      fun p =>
        let ⟨n,g⟩ := h p
        ⟨n, fun _ hi _ hj => (g _ hi _ hj).1⟩
    have hb : PriceCauchy (fun n => (s n).2) :=
      fun p =>
        let ⟨n,g⟩ := h p
        ⟨n, fun _ hi _ hj => (g _ hi _ hj).2⟩
    obtain ⟨a,ha⟩ := ha.complete
    obtain ⟨b,hb⟩ := hb.complete
    exact ⟨(a,b), fun p => (ha p).and (hb p)⟩

end Price

section Arc
variable [Zoom] [Arcs A] [Arcs B] {f : K → A × B}

instance : Arcs (A × B) where
  arc f := Arc (fun t => (f t).1) ∧ Arc (fun t => (f t).2)
  congr h g := ⟨h.1.congr fun _ ht => congrArg Prod.fst (g ht),
    h.2.congr fun _ ht => congrArg Prod.snd (g ht)⟩
  const _ := ⟨.const _,.const _⟩

theorem arc_prod_iff : Arc f ↔ Arc (fun t => (f t).1) ∧ Arc (fun t => (f t).2) := Iff.rfl
theorem Arc.fst (h : Arc f) : Arc (fun t => (f t).1) := h.1
theorem Arc.snd (h : Arc f) : Arc (fun t => (f t).2) := h.2
theorem Arc.pair {u : K → A} {v : K → B} (h : Arc u) (g : Arc v) : Arc (fun t => (u t, v t)) :=
  ⟨h,g⟩
end Arc

section Reps
variable [Reps A R] [Reps B S] {y : Hy (R × S)}

instance : Reps (A × B) (R × S) where
  Reads x y := Reads x.1 y.1 ∧ Reads x.2 y.2
  exists_reads x := ⟨(rep x.1, rep x.2), .rep _, .rep _⟩
  unique h g := Prod.ext (h.1.uniq g.1) (h.2.uniq g.2)
  congr h g := ⟨h.1.congr (g.mono (congrArg Prod.fst)), h.2.congr (g.mono (congrArg Prod.snd))⟩

theorem reads_prod_iff : Reads x y ↔ Reads x.1 y.1 ∧ Reads x.2 y.2 := Iff.rfl
theorem Reads.fst (h : Reads x y) : Reads x.1 y.1 := h.1
theorem Reads.snd (h : Reads x y) : Reads x.2 y.2 := h.2
theorem Reads.pair {u : Hy R} {v : Hy S} (h : Reads a u) (g : Reads b v) :
    Reads (a,b) (u,v) := ⟨h,g⟩

instance [AddCommGroup A] [AddCommGroup B] [AddCommGroup R] [AddCommGroup S]
    [RepsGroup A R] [RepsGroup B S] : RepsGroup (A × B) (R × S) where
  zero := ⟨.zero,.zero⟩
  add h g := ⟨h.1.add g.1,h.2.add g.2⟩
  neg h := ⟨h.1.neg,h.2.neg⟩

instance [One A] [One B] [One R] [One S]
    [RepsOne A R] [RepsOne B S] : RepsOne (A × B) (R × S) where
  one := ⟨.one,.one⟩

instance [Mul A] [Mul B] [Mul R] [Mul S]
    [RepsMul A R] [RepsMul B S] : RepsMul (A × B) (R × S) where
  mul h g := ⟨h.1.mul g.1,h.2.mul g.2⟩

instance {C T : Type} [Reps C T] [SMul C A] [SMul C B] [SMul T R] [SMul T S]
    [RepsSMul C T A R] [RepsSMul C T B S] :
    RepsSMul C T (A × B) (R × S) where
  smul h g := ⟨h.smul g.1,h.smul g.2⟩

end Reps
end Prod

/-! ## The finite shapes -/

variable [Zoom]

instance : Cart K where
  Index := Unit
  finite := inferInstance
  coord := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  price_iff := ⟨fun h _ => h, fun h => h ()⟩
  arc_iff := ⟨fun h _ => h, fun h => h ()⟩

instance : RepsCart K ℝ where
  coord := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  reads_iff := ⟨fun h _ => h, fun h => h ()⟩

section Pi

variable {A R : ι → Type} [Finite ι]
variable [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
  [∀ i, Prices (A i)] [∀ i, Arcs (A i)] [∀ i, Cart (A i)]

instance : Cart (∀ i, A i) where
  Index := (i : ι) × Cart.Index (A i)
  finite := inferInstance
  coord := (LinearEquiv.piCongrRight (fun _ => Cart.coord)).trans
    (LinearEquiv.piCurry K (fun _ _ => K)).symm
  price_iff := ⟨fun h i => Cart.price_iff.mp (h i.1) i.2,
    fun h i => Cart.price_iff.mpr fun j => h ⟨i,j⟩⟩

  arc_iff := ⟨fun h i => Cart.arc_iff.mp (h i.1) i.2,
    fun h i => Cart.arc_iff.mpr fun j => h ⟨i,j⟩⟩

variable [∀ i, Reps (A i) (R i)] [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
  [∀ i, RepsCart (A i) (R i)]

instance : RepsCart (∀ i, A i) (∀ i, R i) where
  coord := (LinearEquiv.piCongrRight (fun i => RepsCart.coord (A:=A i))).trans
    (LinearEquiv.piCurry ℝ (fun _ _ => ℝ)).symm
  reads_iff := ⟨fun h i => RepsCart.reads_iff.mp (h i.1) i.2,
    fun h i => RepsCart.reads_iff.mpr fun j => h ⟨i,j⟩⟩

end Pi

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section Prod

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

instance : Cart (A × B) where
  Index := Cart.Index A ⊕ Cart.Index B
  finite := inferInstance
  coord := (LinearEquiv.prodCongr Cart.coord Cart.coord).trans
    (LinearEquiv.sumPiEquivProdPi K _ _ (fun _ => K)).symm
  price_iff := by
    intros
    constructor
    · rintro h (i | j)
      · exact Cart.price_iff.mp h.1 i
      · exact Cart.price_iff.mp h.2 j
    · exact fun h => ⟨Cart.price_iff.mpr fun i => h (.inl i),
        Cart.price_iff.mpr fun j => h (.inr j)⟩

  arc_iff := by
    intros
    constructor
    · rintro h (i | j)
      · exact Cart.arc_iff.mp h.1 i
      · exact Cart.arc_iff.mp h.2 j
    · exact fun h => ⟨Cart.arc_iff.mpr fun i => h (.inl i),
        Cart.arc_iff.mpr fun j => h (.inr j)⟩

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

instance : RepsCart (A × B) (R × S) where
  coord := (LinearEquiv.prodCongr (RepsCart.coord (A:=A)) (RepsCart.coord (A:=B))).trans
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm
  reads_iff := by
    intros
    constructor
    · rintro h (i | j)
      · exact RepsCart.reads_iff.mp h.1 i
      · exact RepsCart.reads_iff.mp h.2 j
    · exact fun h => ⟨RepsCart.reads_iff.mpr fun i => h (.inl i),
        RepsCart.reads_iff.mpr fun j => h (.inr j)⟩

end Prod

namespace Cart

theorem price_coord {a : A} : Price p (coord a) ↔ Price p a := price_iff.symm

theorem high_coord {a : A} : High p (coord a) ↔ High p a := by
  simp only [High, price_coord]

theorem arc_coord {f : K → A} : Arc (fun t => coord (f t)) ↔ Arc f := arc_iff.symm

theorem high_iff {a : A} : High p a ↔ ∀ i, High p (coord a i) :=
  high_coord.symm.trans high_pi_iff

-- When working abstractly with a finite vector shape, the price instances
-- don't need to be assumed separately.

instance (priority := 5) : PriceFinite A where
  exists_price a :=
    let ⟨p,h⟩ := exists_price (coord a)
    ⟨p, price_coord.mp h⟩

instance (priority := 5) : PriceGroup A where
  zero := price_coord.mp (by rw [map_zero]; exact .zero)
  add h g := price_coord.mp (by rw [map_add]; exact (price_coord.mpr h).add (price_coord.mpr g))
  neg h := price_coord.mp (by rw [map_neg]; exact (price_coord.mpr h).neg)
  sep h := coord.injective ((zero_of_price fun p => price_coord.mpr (h p)).trans (map_zero _).symm)

instance (priority := 5) : PriceSMul K A where
  smul h g := price_coord.mp (by rw [map_smul]; exact h.smul (price_coord.mpr g))

instance (priority := 5) : PriceComplete A where
  complete {s} h := by
    have hc : PriceCauchy (fun n => coord (s n)) :=
      fun p =>
        let ⟨n,g⟩ := h p
        ⟨n, fun _ hi _ hj => by rw [← map_sub, price_coord]; exact g _ hi _ hj⟩
    obtain ⟨c,hc⟩ := hc.complete
    refine ⟨coord.symm c, fun p => (hc p).mono fun _ g => price_coord.mp ?_⟩
    rwa [map_sub, LinearEquiv.apply_symm_apply]

end Cart

namespace RepsCart

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem reads_coord {a : A} {x : Hy R} :
    Reads (Cart.coord a) (coord (A:=A) x) ↔ Reads a x := reads_iff.symm

instance (priority := 5) : RepsGroup A R where
  zero := reads_coord.mp (by simp only [map_zero]; exact .zero)
  add h g := reads_coord.mp (by
    simp only [map_add]
    exact (reads_coord.mpr h).add (reads_coord.mpr g))
  neg h := reads_coord.mp (by simp only [map_neg]; exact (reads_coord.mpr h).neg)

instance (priority := 5) : RepsSMul K ℝ A R where
  smul h g := reads_coord.mp (by simp only [map_smul]; exact h.smul (reads_coord.mpr g))

end RepsCart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
