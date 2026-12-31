module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Parameters in operator estimates

This file gives a bookkeeping device. Estimate an operation on
functions by showing it preserves cells on a certain `Tile`: this
gives us size control, analyticity, liftability, and periodicity
(or other coincidences), together. Here analyticity can be along
special parameter paths in the estimate.

This method is also convenient at the level of individual terms in
a proof, e.g., when adding an auxiliary analytic parameter and
making an estimate uniform in it.

## Definitions

* `Tile` -- parameter space with specified paths and pairs of points to sync
* `Tile.Val` -- a function satisfying the conditions other than size
* `Tile.Cell` -- also satisfying a size bound
* `Hall` -- spatial width, yaw width, and tile for the time variable
* `Hall.room` -- tile of spacetime with parameters, encoding widths
* `Kiosk.Reel.Full` -- using room tiles with particular choices of paths

We use these for estimates with spatial widths, e.g., to analyze
construction of the collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

variable [Zoom]

structure Tile (X : Type) where
  dom : Set X
  path : (K → X) → Prop
  sync : X → X → Prop
  mem {p} : path p → MapsTo p delta dom
  src {x y} : sync x y → x ∈ dom
  dst {x y} : sync x y → y ∈ dom
  const {x} : x ∈ dom → path (fun _ => x)
  refl {x} : x ∈ dom → sync x x

namespace Tile

variable {X Y Z : Type} {S : Tile X} {T : Tile Y} {U : Tile Z}

def prod (S : Tile X) (T : Tile Y) : Tile (X × Y) where
  dom := S.dom ×ˢ T.dom
  path p := S.path (fun z => (p z).1) ∧ T.path (fun z => (p z).2)
  sync x y := S.sync x.1 y.1 ∧ T.sync x.2 y.2
  mem h _ hz := ⟨S.mem h.1 hz, T.mem h.2 hz⟩
  src h := ⟨S.src h.1, T.src h.2⟩
  dst h := ⟨S.dst h.1, T.dst h.2⟩
  const h := ⟨S.const h.1, T.const h.2⟩
  refl h := ⟨S.refl h.1, T.refl h.2⟩

/-- Discrete parameters. -/
def frozen (D : Set X) : Tile X where
  dom := D
  path p := ∃ x ∈ D, p = (fun _ => x)
  sync x y := x ∈ D ∧ y ∈ D ∧ x = y
  mem := by rintro _ ⟨x, hx, rfl⟩; exact fun _ _ => hx
  src h := h.1
  dst h := h.2.1
  const h := ⟨_, h, rfl⟩
  refl h := ⟨h, h, rfl⟩

/-- Analytic parameters. -/
def analytic [Arcs X] (D : Set X) : Tile X where
  dom := D
  path p := Arc p ∧ MapsTo p delta D
  sync x y := x ∈ D ∧ y ∈ D ∧ x = y
  mem h := h.2
  src h := h.1
  dst h := h.2.1
  const h := ⟨.const _, fun _ _ => h⟩
  refl h := ⟨h, h, rfl⟩

abbrev slot : Tile K := analytic delta

/-! ## Mappings -/

variable {X' Y' Z' : Type} [Reps X X'] [Reps Y Y'] [Reps Z Z']

structure Map (S : Tile X) (T : Tile Y) (f : X → Y) : Prop where
  lifts : LiftsOn f S.dom
  mem : MapsTo f S.dom T.dom
  path {p} : S.path p → T.path (fun z => f (p z))
  sync {x y} : S.sync x y → T.sync (f x) (f y)

namespace Map

theorem id : S.Map S (fun x => x) :=
  ⟨.id, fun _ h => h, fun h => h, fun h => h⟩

theorem const {y} (hy : y ∈ T.dom) : S.Map T (fun _ => y) :=
  ⟨.const y, fun _ _ => hy, fun _ => T.const hy, fun _ => T.refl hy⟩

theorem comp {f : Y → Z} {g : X → Y} (hf : T.Map U f) (hg : S.Map T g) :
    S.Map U (fun x => f (g x)) where
  lifts := hf.lifts.comp hg.lifts hg.mem
  mem := hf.mem.comp hg.mem
  path h := hf.path (hg.path h)
  sync h := hf.sync (hg.sync h)

theorem fst : (S.prod T).Map S Prod.fst :=
  ⟨.fst .id, fun _ h => h.1, fun h => h.1, fun h => h.1⟩

theorem snd : (S.prod T).Map T Prod.snd :=
  ⟨.snd .id, fun _ h => h.2, fun h => h.2, fun h => h.2⟩

theorem pair {f : X → Y} {g : X → Z} (hf : S.Map T f) (hg : S.Map U g) :
    S.Map (T.prod U) (fun x => (f x, g x)) where
  lifts := hf.lifts.pair hg.lifts
  mem _ h := ⟨hf.mem h, hg.mem h⟩
  path h := ⟨hf.path h, hg.path h⟩
  sync h := ⟨hf.sync h, hg.sync h⟩

end Map

/-! ## Values and cells -/

variable {A A' : Type} [Reps A A'] [Arcs A]
variable {f g : X → A} {u v w : ℝ}

structure Val (S : Tile X) (f : X → A) : Prop where
  lifts : LiftsOn f S.dom
  arc {p} : S.path p → Arc (fun z => f (p z))
  eq {x y} : S.sync x y → f x = f y

structure Cell [Prices A] (S : Tile X) (v : ℝ) (f : X → A) : Prop extends Val S f where
  price {x} : x ∈ S.dom → Price v (f x)

namespace Val

theorem congr (hf : S.Val f) (e : EqOn f g S.dom) : S.Val g where
  lifts := hf.lifts.congr e
  arc h := (hf.arc h).congr fun _ hz => e (S.mem h hz)
  eq h := by rw [← e (S.src h), ← e (S.dst h), hf.eq h]

theorem const (a : A) : S.Val (fun _ => a) :=
  ⟨.const a, fun _ => .const a, fun _ => rfl⟩

theorem comp {r : Y → X} (hf : S.Val f) (hr : T.Map S r) :
    T.Val (fun y => f (r y)) where
  lifts := hf.lifts.comp hr.lifts hr.mem
  arc h := hf.arc (hr.path h)
  eq h := hf.eq (hr.sync h)

theorem analytic_id {D : Set A} : (analytic D).Val (fun a => a) :=
  ⟨.id, fun h => h.1, fun h => h.2.2⟩

theorem hol [Arcs X] {D : Set X} (hf : (analytic D).Val f) : Hol f D :=
  fun _ h m => hf.arc ⟨h, m⟩

theorem frozen {D : Set X} (h : LiftsOn f D) : (frozen D).Val f where
  lifts := h
  arc := by rintro _ ⟨x, _, rfl⟩; exact .const _
  eq e := congrArg f e.2.2

theorem map {D : Set A} (hf : S.Val f) (h : MapsTo f S.dom D) :
    S.Map (analytic D) f where
  lifts := hf.lifts
  mem := h
  path hp := ⟨hf.arc hp, h.comp (S.mem hp)⟩
  sync e := ⟨h (S.src e), h (S.dst e), hf.eq e⟩

theorem cell [Prices A] (hf : S.Val f) (h : ∀ ⦃x⦄, x ∈ S.dom → Price v (f x)) :
    S.Cell v f :=
  ⟨hf, fun e => h e⟩

end Val

variable [Prices A]

namespace Cell

theorem const {a : A} (ha : Price v a) : S.Cell v (fun _ => a) :=
  ⟨.const a, fun _ => ha⟩

theorem comp {r : Y → X} (hf : S.Cell v f) (hr : T.Map S r) :
    T.Cell v (fun y => f (r y)) :=
  ⟨hf.toVal.comp hr, fun h => hf.price (hr.mem h)⟩

theorem congr (hf : S.Cell v f) (e : EqOn f g S.dom) : S.Cell v g :=
  ⟨hf.toVal.congr e, fun h => e h ▸ hf.price h⟩

theorem mono (hf : S.Cell v f) (hu : u ≤ v) : S.Cell u f :=
  ⟨hf.toVal, fun h => (hf.price h).mono hu⟩

theorem slot_id : slot.Cell 0 (fun z => z) :=
  ⟨.analytic_id, fun h => High.price h⟩

end Cell

/-! ## Algebra -/

variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

namespace Val

theorem coord_iff : S.Val f ↔ ∀ i, S.Val (fun x => Cart.coord (f x) i) := by
  constructor
  · intro hf i
    exact ⟨LiftsOn.coord_iff.mp hf.lifts i, fun h => Cart.arc_iff.mp (hf.arc h) i,
      fun h => congrArg (Cart.coord · i) (hf.eq h)⟩
  · intro h
    exact ⟨LiftsOn.coord_iff.mpr fun i => (h i).lifts,
      fun e => Cart.arc_iff.mpr fun i => (h i).arc e,
      fun e => Cart.coord.injective (funext fun i => (h i).eq e)⟩

theorem add (hf : S.Val f) (hg : S.Val g) : S.Val (fun x => f x + g x) where
  lifts := hf.lifts.add hg.lifts
  arc h := (hf.arc h).add (hg.arc h)
  eq h := congrArg₂ (·+·) (hf.eq h) (hg.eq h)

theorem neg (hf : S.Val f) : S.Val (fun x => -f x) where
  lifts := hf.lifts.neg
  arc h := (hf.arc h).neg
  eq h := congrArg Neg.neg (hf.eq h)

theorem sub (hf : S.Val f) (hg : S.Val g) : S.Val (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem smul {a : X → K} (ha : S.Val a) (hf : S.Val f) :
    S.Val (fun x => a x • f x) where
  lifts := ha.lifts.smul hf.lifts
  arc h := (ha.arc h).smul (hf.arc h)
  eq h := congrArg₂ (· • ·) (ha.eq h) (hf.eq h)

end Val

namespace Cell

theorem coord_iff : S.Cell v f ↔ ∀ i, S.Cell v (fun x => Cart.coord (f x) i) := by
  constructor
  · intro hf i
    exact ⟨Val.coord_iff.mp hf.toVal i, fun h => Cart.price_iff.mp (hf.price h) i⟩
  · intro h
    exact ⟨Val.coord_iff.mpr fun i => (h i).toVal,
      fun e => Cart.price_iff.mpr fun i => (h i).price e⟩

theorem add (hf : S.Cell v f) (hg : S.Cell v g) : S.Cell v (fun x => f x + g x) :=
  ⟨hf.toVal.add hg.toVal, fun h => (hf.price h).add (hg.price h)⟩

theorem neg (hf : S.Cell v f) : S.Cell v (fun x => -f x) :=
  ⟨hf.toVal.neg, fun h => (hf.price h).neg⟩

theorem smul {a : X → K} (ha : S.Cell u a) (hf : S.Cell v f) :
    S.Cell (u+v) (fun x => a x • f x) :=
  ⟨ha.toVal.smul hf.toVal, fun h => (ha.price h).smul (hf.price h)⟩

omit [AddCommGroup A'] [Module ℝ A'] [RepsCart A A'] in
theorem zero : S.Cell v (fun _ => (0 : A)) :=
  .const .zero

theorem one : S.Cell 0 (fun _ => (1 : K)) :=
  .const .one

variable {B B' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B'] [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']

theorem fst {f : X → A × B}
    (hf : S.Cell v f) : S.Cell v (fun x => (f x).1) :=
  coord_iff.mpr fun i => coord_iff.mp hf (Sum.inl i)

theorem snd {f : X → A × B}
    (hf : S.Cell v f) : S.Cell v (fun x => (f x).2) :=
  coord_iff.mpr fun i => coord_iff.mp hf (Sum.inr i)

theorem pair {f : X → A} {g : X → B}
    (hf : S.Cell v f) (hg : S.Cell v g) : S.Cell v (fun x => (f x, g x)) := by
  apply coord_iff.mpr
  rintro (i | i)
  · exact coord_iff.mp hf i
  · exact coord_iff.mp hg i

theorem apply {ι : Type} [Finite ι] {f : X → ι → A}
    (hf : S.Cell v f) (i : ι) : S.Cell v (fun x => f x i) := by
  apply coord_iff.mpr
  intro j
  have h := coord_iff.mp hf
  exact h ⟨i, j⟩

theorem pi {ι : Type} [Finite ι] {f : X → ι → A}
    (h : ∀ i, S.Cell v (fun x => f x i)) : S.Cell v f := by
  apply coord_iff.mpr
  intro i
  exact coord_iff.mp (h i.1) i.2

theorem entry {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n A}
    (hf : S.Cell v f) (i j) : S.Cell v (fun x => f x i j) := by
  apply coord_iff.mpr
  intro k
  have h := coord_iff.mp hf
  exact h ⟨i, j, k⟩

theorem matrix {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n A}
    (h : ∀ i j, S.Cell v (fun x => f x i j)) : S.Cell v f := by
  apply coord_iff.mpr
  intro i
  exact coord_iff.mp (h i.1 i.2.1) i.2.2

theorem sub {f g : X → A} (hf : S.Cell v f) (hg : S.Cell v g) :
    S.Cell v (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → A}
    (h : ∀ i ∈ s, S.Cell v (f i)) :
    S.Cell v (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (S := S) (v := v))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_all {ι : Type} [Fintype ι] {f : ι → X → A}
    (h : ∀ i, S.Cell v (f i)) :
    S.Cell v (fun x => ∑ i, f i x) :=
  sum fun i _ => h i

theorem mul {f g : X → K} (hf : S.Cell u f) (hg : S.Cell v g) :
    S.Cell (u+v) (fun x => f x * g x) :=
  hf.smul hg

theorem transpose {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n A}
    (hf : S.Cell v f) : S.Cell v (fun x => (f x)ᵀ) :=
  matrix fun i j => hf.entry j i

theorem dot {n : Type} [Fintype n] {f g : X → n → K}
    (hf : S.Cell u f) (hg : S.Cell v g) :
    S.Cell (u+v) (fun x => f x ⬝ᵥ g x) :=
  sum_all fun i => (hf.apply i).mul (hg.apply i)

theorem mulVec {m n : Type} [Finite m] [Fintype n]
    {f : X → Matrix m n K} {g : X → n → K}
    (hf : S.Cell u f) (hg : S.Cell v g) :
    S.Cell (u+v) (fun x => f x *ᵥ g x) :=
  pi fun i => sum_all fun j => (hf.entry i j).mul (hg.apply j)

theorem matMul {l m n : Type} [Finite l] [Finite m] [Fintype n]
    {f : X → Matrix l n K} {g : X → Matrix n m K}
    (hf : S.Cell u f) (hg : S.Cell v g) :
    S.Cell (u+v) (fun x => f x * g x) :=
  matrix fun i j => sum_all fun k => (hf.entry i k).mul (hg.entry k j)

theorem vecMulVec {m n : Type} [Finite m] [Finite n]
    {f : X → m → K} {g : X → n → K}
    (hf : S.Cell u f) (hg : S.Cell v g) :
    S.Cell (u+v) (fun x => Matrix.vecMulVec (f x) (g x)) :=
  matrix fun i j => (hf.apply i).mul (hg.apply j)

/-- Determinant, for price-zero fields. -/
theorem det {n : Type} [DecidableEq n] [Fintype n] {f : X → Matrix n n K}
    (hf : S.Cell 0 f) : S.Cell 0 (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  apply sum_all
  intro σ
  have prod (s : Finset n) : S.Cell 0 (fun x => ∏ i ∈ s, f x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact const .one
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((hf.entry _ _).mul ih).mono (by rw [zero_add])
  exact ((const (.intCast _)).mul (prod _)).mono (by rw [zero_add])

variable {a : X → K}

theorem sqrt [ElemTheory] (ha : S.Cell v a) (hl : ∀ x ∈ S.dom, Low v (a x)) :
    S.Cell (v/2) (fun x => K.sqrt (a x)) where
  lifts := ha.lifts.sqrt
  eq h := congrArg K.sqrt (ha.eq h)
  arc h := (ha.arc h).sqrt (hl _ (S.mem h zero_mem_delta))
    (fun _ hz => (ha.price (S.mem h hz)).sub (ha.price (S.mem h zero_mem_delta)))
  price h := (ha.price h).sqrt

theorem smoothTransition [ElemTheory] (ha : S.Cell 0 a) :
    S.Cell 0 (fun x => K.smoothTransition (a x)) where
  lifts := ha.lifts.smoothTransition
  eq h := congrArg K.smoothTransition (ha.eq h)
  arc h := (ha.arc h).smoothTransition
    (fun _ hz => (ha.price (S.mem h hz)).sub (ha.price (S.mem h zero_mem_delta)))
  price _ := .smoothTransition _

variable [ArcTheory]

theorem inv (ha : S.Cell v a) (hl : ∀ x ∈ S.dom, Low v (a x)) :
    S.Cell (-v) (fun x => (a x)⁻¹) where
  lifts := ha.lifts.inv fun _ h => (hl _ h).ne_zero
  eq h := congrArg Inv.inv (ha.eq h)
  arc h := (ha.arc h).inv (fun _ hz => ha.price (S.mem h hz)) (hl _ (S.mem h zero_mem_delta))
  price h := (hl _ h).inv

/-- Invert a field of price zero when the determinant has low price. -/
theorem matrix_inv {n : Type} [DecidableEq n] [Fintype n] {f : X → Matrix n n K}
    (hf : S.Cell 0 f) (h : ∀ x, x ∈ S.dom → Low 0 (f x).det) :
    S.Cell 0 (fun x => (f x)⁻¹) := by
  have adj : S.Cell 0 (fun x => (f x).adjugate) := by
    refine matrix fun i j => ?_
    simp only [Matrix.adjugate_apply]
    apply det
    refine matrix fun k l => ?_
    rcases eq_or_ne k j with rfl|ne
    · simp only [Matrix.updateRow_self]
      apply const
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    simp only [Matrix.updateRow_ne ne]
    exact hf.entry _ _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact ((hf.det.inv h).smul adj).mono (by rw [neg_zero, zero_add])

end Cell

/-! ## Limits and differentiation -/

theorem Val.limit (h : ∀ p, ∃ g, S.Val g ∧ ∀ x ∈ S.dom, Price p (f x - g x)) :
    S.Val f where
  lifts := LiftsOn.limit fun p =>
    let ⟨_, hg, e⟩ := h p
    ⟨_, hg.lifts, fun x hx => (e x hx).sub_symm⟩
  arc hp := arc_of_approx fun _ hr p =>
    let ⟨_, hg, e⟩ := h p
    ⟨_, hg.arc hp, fun _ hz => e _ (S.mem hp (hz.high hr))⟩
  eq hs := eq_of_price fun p => by
    obtain ⟨_, hg, e⟩ := h p
    refine (e _ (S.src hs)).sub_trans ?_
    rw [hg.eq hs]
    exact (e _ (S.dst hs)).sub_symm

theorem Cell.limit (h : ∀ p, ∃ g, S.Cell v g ∧ ∀ x ∈ S.dom, Price p (f x - g x)) :
    S.Cell v f where
  toVal := .limit fun p =>
    let ⟨_, hg, e⟩ := h p
    ⟨_, hg.toVal, e⟩
  price hx := by
    obtain ⟨g, hg, e⟩ := h v
    simpa only [sub_add_cancel] using (e _ hx).add (hg.price hx)

namespace Cell

variable [ArcTheory]

/-- Take an analytic coefficient in an arc parameter. We only need
separate hypotheses, not prior joint liftability. -/
theorem coeff {F : X → K → A} (ha : ∀ x ∈ S.dom, Arc (F x))
    (h : ∀ z ∈ delta, S.Cell v (fun x => F x z)) (m : ℕ) :
    S.Cell v (fun x => coeffZ (F x) m) where
  price hx := (ha _ hx).price_coeffZ (fun z hz => (h z hz).price hx) _
  toVal := by
    apply Val.limit
    intro p
    obtain ⟨n, u, c, hu, hc, e⟩ := arc_interp_coeffZ (f := fun x : S.dom => F x)
      (fun x => ha x x.2) (fun z hz => ⟨_, fun x => (h z hz).price x.2⟩)
      zero_lt_one p m
    exact ⟨fun x => ∑ j, c j • F x (u j),
      (Cell.sum_all fun j =>
        (Cell.const (hc j)).smul (h _ ((hu j).high zero_lt_one))).toVal,
      fun x hx => e ⟨x, hx⟩⟩

theorem diff {F : X → K → A} (ha : ∀ x ∈ S.dom, Arc (F x))
    (h : ∀ z ∈ delta, S.Cell v (fun x => F x z)) :
    S.Cell v (fun x => difZ (F x) 0 1) := by
  simpa only [coeffZ_one] using coeff ha h 1

theorem slot_diff {F : X × K → A} (h : (S.prod slot).Cell v F) :
    S.Cell v (fun x => difZ (fun z => F (x, z)) 0 1) := by
  apply diff
  · intro x hx
    exact h.arc (p := fun z => (x, z)) ⟨S.const hx, .id, fun _ hz => hz⟩
  · exact fun _ hz => h.comp (.pair .id (.const hz))

end Cell

/-! ## Integration -/

section

variable [GenericTheory] [IntegrationTheory] {μ : MeasureZ Y} [μ.Finite] {a : X × Y → A}

theorem Val.integral (h : (S.prod (Tile.frozen μ.set)).Val a) :
    S.Val (fun x => ∫ᶻ y, a (x, y) ∂μ) where
  lifts := .integralZ_finite h.lifts
  arc hp := arc_integralZ_finite
    (fun _ hy => (h.comp (.pair .id (.const hy))).arc hp)
    (fun _ hz => (h.comp (.pair (.const (S.mem hp hz)) .id)).lifts)
  eq e := integralZ_congr fun _ hy => h.eq ⟨e, hy, hy, rfl⟩

theorem Cell.integral (h : (S.prod (frozen μ.set)).Cell v a) (hμ : Price u μ.mass) :
    S.Cell (u+v) (fun x => ∫ᶻ y, a (x, y) ∂μ) where
  toVal := h.toVal.integral
  price hx := price_integralZ_finite hμ (h.comp (.pair (.const hx) .id)).lifts
    (fun _ hy => h.price ⟨hx, hy⟩)

theorem Cell.integral₀ (h : (S.prod (frozen μ.set)).Cell v a) (hμ : Price 0 μ.mass) :
    S.Cell v (fun x => ∫ᶻ y, a (x, y) ∂μ) :=
  (h.integral hμ).mono (by rw [zero_add])

end

variable {n : ℕ} {a : X → K} {b : X → KV n}

theorem Cell.ktx (ha : S.Cell v a) (hb : S.Cell v b) :
    S.Cell v (fun x => ktx (a x) (b x)) := by
  apply Cell.pi
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    simp only [ktx_succ]
    exact hb.apply i

theorem Cell.ksp {p : X → KV (n+1)} (hp : S.Cell v p) :
    S.Cell v (fun x => ksp (p x)) :=
  Cell.pi fun _ => hp.apply _

end Tile

/-! ## Spatial preliminaries -/

open Kin Kiosk AxK Tile

namespace StageFloor

variable {n : ℕ} {X X' : Type} [Reps X X'] {D : Set X}

theorem lifts_tx {a : X → K} {b : X → KV n} (ha : LiftsOn a D) (hb : LiftsOn b D) :
    LiftsOn (fun x => ktx (a x) (b x)) D := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    simp only [ktx_succ]
    exact hb.apply i

theorem lifts_sp {p : X → KV (n+1)} (hp : LiftsOn p D) :
    LiftsOn (fun x => ksp (p x)) D :=
  .pi fun _ => hp.apply _

/-- Radial range, including halos. -/
def floors (w : ℝ) : Set K := kThick w (Icc 3 4)

/-- Spatial rotation. -/
def spin (φ : K) (y : KV 3) : KV 3 := ksp (rot φ (ktx 0 y))

variable {w : ℝ} {r s : K} {x y : KV 3} {u : KV 4}

theorem three_mem : (3 : K) ∈ Icc 3 4 :=
  ⟨le_rfl, by norm_num⟩

theorem floor_three : (3 : K) ∈ floors w :=
  subset_kThick three_mem

theorem floor_high (h : r ∈ floors w) (g : High w (s-r)) : s ∈ floors w :=
  let ⟨a, ha, h⟩ := h
  ⟨a, ha, g.sub_trans h⟩

theorem floor_good (hw : 0 ≤ w) (h : r ∈ floors w) :
    0 < r ∧ ExactPrice 0 r := by
  obtain ⟨s, ⟨hs, hs'⟩, g⟩ := h
  change High w (r-s) at g
  zprice +sign [hw, g, hs, hs']

theorem floor_exact (hw : 0 ≤ w) (h : r ∈ floors w) : ExactPrice 0 r :=
  (floor_good hw h).2

theorem floor_pos (hw : 0 ≤ w) (h : r ∈ floors w) : 0 < r :=
  (floor_good hw h).1

theorem srad_eq (u) : srad u = krad (ksp u) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

theorem srad_tx (t) (x) : srad (ktx t x) = krad x := by
  rw [srad_eq, ksp_ktx]

theorem krad_ray (hr : 0 ≤ r) (n : KS2) : krad (r • n.1) = r :=
  (sq_eq_sq₀ (krad_nonneg _) hr).mp (by
    rw [krad_sq, smul_dotProduct, dotProduct_smul, n.2, smul_eq_mul,
        smul_eq_mul, mul_one, sq])

theorem toSph_ray (hr : 0 < r) (n : KS2) : KSph.toSph (r • n.1) = n := by
  have e := KSph.krad_smul_toSph (r • n.1)
  rw [krad_ray hr.le] at e
  exact Subtype.ext (smul_right_injective _ hr.ne' e)

theorem tx_pointer (t x) : pointer (ktx t x) = KSph.toSph x := by
  rw [pointer, ksp_ktx]

theorem srad_face (t n) : srad (face t n) = 3 := by
  rw [face, srad_tx, krad_ray (by norm_num)]

theorem ptr_face (t n) : pointer (face t n) = n := by
  rw [face, tx_pointer, toSph_ray (by norm_num)]

theorem face_in (t n) : face t n ∈ cabin := by
  change srad _ ∈ Icc 3 4
  rw [srad_face]
  exact three_mem

theorem rot_tx (φ t x) : rot φ (ktx t x) = ktx t (spin φ x) := by
  refine ktx_ext rfl ?_
  rw [ksp_ktx, spin]
  rfl

theorem sp_rot (φ u) : ksp (rot φ u) = spin φ (ksp u) := by
  conv => lhs; rw [← ktx_ksp u, rot_tx, ksp_ktx]

section
variable [AxK.Theory]

theorem spin_zero (x) : spin 0 x = x := by
  rw [spin, rot_zero, ksp_ktx]

theorem krad_spin (φ x) : krad (spin φ x) = krad x := by
  rw [← srad_tx 0, ← rot_tx, srad_rot, srad_tx]

theorem spin_smul (φ r : K) (x) : spin φ (r • x) = r • spin φ x := by
  have e : ktx 0 (r • x) = r • ktx 0 x := by rw [← ktx_smul, mul_zero]
  unfold spin
  rw [e, ← rotM_mulVec, Matrix.mulVec_smul, rotM_mulVec, ksp_smul]

theorem arc_spin {φ : K → K} {p : K → KV 3} {θ : K}
    (hφ : Arc φ) (hp : Arc p) (h : MapsTo φ delta (disc 0 θ)) :
    Arc (fun z => spin (φ z) (p z)) :=
  (hol_rot θ (hφ.pair ((Arc.const 0).ktx hp)) fun _ hz =>
    ⟨h hz, mem_univ _⟩).ksp

end

section
variable [KGeom]

theorem space_exact (hw : 0 ≤ w) (h : krad x ∈ floors w) : ExactPrice 0 x := by
  simpa only [zero_add, KSph.krad_smul_toSph] using
    (floor_exact hw h).smul (exactPrice_ksph_val (KSph.toSph x))

theorem krad_high (h : High w (x-y)) : High w (krad x - krad y) :=
  let ⟨_, hw, g⟩ := h
  ⟨_, hw, price_krad_sub g⟩

theorem toSph_high (hw : 0 ≤ w) (hy : krad y ∈ floors w) (h : High w (x-y)) :
    High w ((KSph.toSph x).1 - (KSph.toSph y).1) :=
  (tightZ_toSph _).mapsTo hw _ (space_exact hw hy) h

theorem srad_high {u' : KV 4} (h : High w (u-u')) :
    High w (srad u - srad u') := by
  rw [srad_eq, srad_eq]
  exact krad_high h.ksp

theorem srad_floor (h : u ∈ kThick w cabin) : srad u ∈ floors w :=
  let ⟨_, hy, g⟩ := h
  ⟨_, hy, srad_high g⟩

theorem cabin_witness (h : srad u ∈ floors w) :
    ∃ u' ∈ cabin, u' 0 = u 0 ∧ High w (u-u') := by
  obtain ⟨r, hr, g⟩ := h
  have gr : High w (krad (ksp u) - r) := by rw [← srad_eq]; exact g
  refine ⟨ktx (u 0) (r • (KSph.toSph (ksp u)).1), ?_, rfl, ?_⟩
  · change srad _ ∈ Icc 3 4
    have hr0 := (by norm_num : (0:K) ≤ 3).trans hr.1
    rw [srad_tx, krad_ray hr0]
    exact hr
  · have gs := gr.smul_price (exactPrice_ksph_val (KSph.toSph (ksp u))).price
    rw [add_zero, sub_smul, KSph.krad_smul_toSph] at gs
    nth_rw 1 [← ktx_ksp u]
    rw [← ktx_sub, sub_self]
    exact High.ktx .zero gs

theorem thick_iff : u ∈ kThick w cabin ↔ srad u ∈ floors w :=
  ⟨srad_floor, fun h =>
    let ⟨_, hy, _, g⟩ := cabin_witness h; ⟨_, hy, g⟩⟩

end

/-! ## Spatial paths

Given a width w and the yaw widths p along a path, we allow
a spatial path that follows an axial rotation to better than
price w. The rotation angles must have better price than p
throughout, including across pairs of parameters.
-/

/-- The reference point can be anywhere in the halo. -/
structure Orbit (w : ℝ) (p : K → ℝ) (a : K → KV 3) : Prop where
  arc : Arc a
  mem : ∀ z ∈ delta, krad (a z) ∈ floors w
  ref : ∃ φ, Arc φ ∧ (∀ z ∈ delta, MapsTo φ delta (disc (p z) 0)) ∧
    ∃ y, krad y ∈ floors w ∧ ∀ z ∈ delta, High w (a z - spin (φ z) y)

variable {p : K → ℝ} {a b : K → KV 3}

namespace Orbit

theorem const [AxK.Theory] (hx : krad x ∈ floors w) :
    Orbit w p (fun _ => x) := by
  refine ⟨.const _, fun _ _ => hx, _, .const 0, fun _ _ _ _ => mem_disc_self, _, hx, ?_⟩
  intro z _
  rw [spin_zero, sub_self]
  exact .zero

variable [KGeom]

theorem close (ha : Orbit w p a) (hb : Arc b) (h : ∀ z ∈ delta, High w (b z - a z)) :
    Orbit w p b where
  arc := hb
  mem z hz := floor_high (ha.mem z hz) (krad_high (h z hz))
  ref :=
    let ⟨φ, hφ, g, y, hy, e⟩ := ha.ref
    ⟨φ, hφ, g, y, hy, fun z hz => (h z hz).sub_trans (e z hz)⟩

theorem krad_arc (ha : Orbit w p a) (hw : 0 ≤ w) : Arc (fun z => krad (a z)) :=
  ha.arc.krad fun _ hz => space_exact hw (ha.mem _ hz)

theorem toSph_arc (ha : Orbit w p a) (hw : 0 ≤ w) :
    Arc (fun z => KSph.toSph (a z)) :=
  ha.arc.toSph fun _ hz => space_exact hw (ha.mem _ hz)

variable [AxK.Theory]

/-- Radius remains in a single halo. -/
theorem radius_sub (ha : Orbit w p a) {z z'} (hz : z ∈ delta) (hz' : z' ∈ delta) :
    High w (krad (a z) - krad (a z')) := by
  obtain ⟨φ, _, _, y, _, e⟩ := ha.ref
  have g z hz := krad_high (e z hz)
  simp only [krad_spin] at g
  exact (g z hz).sub_trans (g z' hz').sub_symm

omit [KGeom] in
theorem spin_toSph (hx : 0 < krad x) (φ) :
    spin φ (KSph.toSph x).1 = (KSph.toSph (spin φ x)).1 := by
  apply smul_right_injective _ hx.ne'
  dsimp only
  rw [← spin_smul, KSph.krad_smul_toSph, ← krad_spin φ x, KSph.krad_smul_toSph]

theorem resize (ha : Orbit w p a) (hw : 0 ≤ w) (hr : r ∈ floors w) :
    Orbit w p (fun z => r • (KSph.toSph (a z)).1) where
  arc := (Arc.const _).smul (ha.toSph_arc hw).ksph_val
  mem _ _ := by rw [krad_ray (floor_pos hw hr).le]; exact hr
  ref := by
    obtain ⟨φ, hφ, g, y, hy, e⟩ := ha.ref
    refine ⟨φ, hφ, g, r • (KSph.toSph y).1, ?_, ?_⟩
    · rw [krad_ray (floor_pos hw hr).le]
      exact hr
    intro z hz
    have sy : krad (spin (φ z) y) ∈ floors w := by rw [krad_spin]; exact hy
    rw [spin_smul, spin_toSph (floor_pos hw hy), ← smul_sub]
    simpa only [zero_add] using (floor_exact hw hr).price.smul_high
      (toSph_high hw sy (e z hz))

end Orbit
end StageFloor

open StageFloor

/-! ## Families of fields in the cabin

These (as in qscreen) are analyzed as cells in **room** tiles.
The **desk** has just time and the family parameter.
-/

structure Hall (X : Type) where
  desk : Tile (X × K)
  w : ℝ
  p : X → ℝ
  hw : 0 ≤ w
  hp {a} : a ∈ desk.dom → 0 ≤ p a.1
  path_add {a d} : desk.path a → Arc d → (∀ z ∈ delta, High w (d z)) →
    desk.path (fun z => ((a z).1, (a z).2 + d z))
  sync_add {a b d} : desk.sync a b → High w d →
    desk.sync (a.1, a.2 + d) (b.1, b.2 + d)

namespace Hall

variable {X : Type} (H : Hall X)

theorem mem_add {a d} (ha : a ∈ H.desk.dom) (hd : High H.w d) :
    (a.1, a.2 + d) ∈ H.desk.dom :=
  H.desk.src (H.sync_add (H.desk.refl ha) hd)

variable [AxK.Theory]

def room : Tile (X × KV 4) where
  dom := {a | (a.1, a.2 0) ∈ H.desk.dom ∧ krad (ksp a.2) ∈ floors H.w}
  path a := H.desk.path (fun z => ((a z).1, (a z).2 0)) ∧
    Orbit H.w (fun z => H.p (a z).1) (fun z => ksp (a z).2)
  sync a b := H.desk.sync (a.1, a.2 0) (b.1, b.2 0) ∧
    ksp a.2 = ksp b.2 ∧ krad (ksp a.2) ∈ floors H.w
  mem h _ hz := ⟨H.desk.mem h.1 hz, h.2.mem _ hz⟩
  src h := ⟨H.desk.src h.1, h.2.2⟩
  dst h := ⟨H.desk.dst h.1, h.2.1 ▸ h.2.2⟩
  const h := ⟨H.desk.const h.1, .const h.2⟩
  refl h := ⟨H.desk.refl h.1, rfl, h.2⟩

theorem floor_mem {a} (ha : a ∈ H.room.dom) : srad a.2 ∈ floors H.w := by
  rw [srad_eq]; exact ha.2

variable {X' : Type} [Reps X X']

theorem clock : H.room.Map H.desk (fun a => (a.1, a.2 0)) where
  lifts := .pair (.fst .id) ((LiftsOn.id.snd).apply 0)
  mem _ h := h.1
  path h := h.1
  sync h := h.1

variable [KGeom]

theorem space : H.room.Cell 0 (fun a => ksp a.2) where
  lifts := lifts_sp (.snd .id)
  arc h := h.2.arc
  eq h := h.2.1
  price h := (space_exact H.hw h.2).price

theorem radius : H.room.Cell 0 (fun a => srad a.2) := by
  simp only [srad_eq]
  exact {
    lifts := H.space.lifts.post (lifts_krad _)
    arc := fun h => h.2.krad_arc H.hw
    eq := fun h => congrArg krad h.2.1
    price := fun h => (floor_exact H.hw h.2).price
  }

theorem pointer_val : H.room.Val (fun a => pointer a.2) where
  lifts := liftsOn_toSph.comp H.space.lifts fun _ h => (space_exact H.hw h.2).low.ne_zero
  arc h := h.2.toSph_arc H.hw
  eq h := congrArg KSph.toSph h.2.1

theorem direction : H.room.Cell 0 (fun a => (pointer a.2).1) where
  lifts := H.pointer_val.lifts.ksph_val
  arc h := (H.pointer_val.arc h).ksph_val
  eq h := congrArg Subtype.val (H.pointer_val.eq h)
  price _ := (exactPrice_ksph_val _).price

theorem radial : H.room.Cell 0 (fun a => dr a.2) := by
  refine (Cell.zero.ktx H.direction).congr fun a ha => ?_
  change ktx _ (pointer a.2).val = _
  rw [dr, pointer, srad_eq, KSph.val_toSph (space_exact H.hw ha.2).low.ne_zero]

theorem axial : H.room.Cell 0 (fun a => axis a.2) := by
  apply Cell.pi
  intro i
  fin_cases i
  · exact .zero
  · exact (H.space.apply 1).neg
  · exact H.space.apply 0
  · exact .zero

/-! ## Mapping into room tiles -/

variable {Y Y' : Type} [Reps Y Y'] {T : Tile Y}

omit [KGeom] in
theorem in_tx {c : Y → X × K} {a : Y → KV 3}
    (hc : T.Map H.desk c) (ha : T.Val a)
    (h : ∀ b, T.path b → Orbit H.w (fun z => H.p (c (b z)).1) (fun z => a (b z))) :
    T.Map H.room (fun y => ((c y).1, ktx (c y).2 (a y))) := by
  have mem y (hy : y ∈ T.dom) : krad (ksp (ktx (c y).2 (a y))) ∈ floors H.w := by
    rw [ksp_ktx]
    exact (h _ (T.const hy)).mem _ zero_mem_delta
  exact {
    lifts := hc.lifts.fst.pair (lifts_tx hc.lifts.snd ha.lifts)
    mem := fun _ hy => ⟨hc.mem hy, mem _ hy⟩
    path := fun hb => ⟨hc.path hb, by simpa only [ksp_ktx] using h _ hb⟩
    sync := fun e => ⟨hc.sync e, by simpa only [ksp_ktx] using ha.eq e, mem _ (T.src e)⟩
  }

theorem trace_face : H.room.Map H.room (fun a => (a.1, face (a.2 0) (pointer a.2))) :=
  H.in_tx H.clock ((Val.const _).smul H.direction.toVal)
    fun _ h => h.2.resize H.hw floor_three

omit [KGeom] in
theorem at_space {y} (hy : krad y ∈ floors H.w) :
    H.desk.Map H.room (fun a => (a.1, ktx a.2 y)) :=
  H.in_tx .id (.const _) fun _ _ => .const hy

/-- Move the room argument by a higher-price perturbation. -/
theorem shift {b : Y → X × KV 4} {d : Y → KV 4}
    (hb : T.Map H.room b) (hd : T.Val d) (h : ∀ y ∈ T.dom, High H.w (d y)) :
    T.Map H.room (fun y => ((b y).1, (b y).2 + d y)) := by
  have mem (y) (hy : y ∈ T.dom) :
      krad (ksp ((b y).2 + d y)) ∈ floors H.w := by
    refine floor_high (hb.mem hy).2 (krad_high ?_)
    rw [ksp_add, add_sub_cancel_left]
    exact (h _ hy).ksp
  refine {
    lifts := hb.lifts.fst.pair (hb.lifts.snd.add hd.lifts)
    mem := fun _ hy => ⟨H.mem_add (hb.mem hy).1 ((h _ hy).apply 0), mem _ hy⟩
    path := fun hc => ⟨
      H.path_add (hb.path hc).1 ((hd.arc hc).apply 0)
        (fun _ hz => (h _ (T.mem hc hz)).apply 0), ?_⟩
    sync := fun e => ⟨?_, ?_, mem _ (T.src e)⟩
  }
  · refine (hb.path hc).2.close ((hb.path hc).2.arc.add (hd.arc hc).ksp) ?_
    intro z hz
    simp only [ksp_add, add_sub_cancel_left]
    exact (h _ (T.mem hc hz)).ksp
  · simp only [Pi.add_apply, hd.eq e]
    exact H.sync_add (hb.sync e).1 ((h _ (T.dst e)).apply 0)
  · simp only [ksp_add, (hb.sync e).2.1, hd.eq e]

/-! ## The field on spacetime -/

theorem mem_near {x : X} {u y : KV 4}
    (ha : (x, u) ∈ H.room.dom) (g : y ∈ disc H.w u) :
    (x, y) ∈ H.room.dom := by
  change High H.w (y-u) at g
  constructor
  · simpa only [Pi.sub_apply, add_sub_cancel] using H.mem_add ha.1 (g.apply 0)
  · exact floor_high ha.2 (krad_high g.ksp)

variable {A A' : Type} [Reps A A'] [Arcs A] {f : X × KV 4 → A}

theorem hol (hf : H.room.Val f) {x u} (ha : (x, u) ∈ H.room.dom) :
    Hol (fun y => f (x, y)) (disc H.w u) := by
  let S := analytic (disc H.w u)
  have h : S.Val (fun y => y - u) := Val.analytic_id.sub (.const _)
  have g := hf.comp (H.shift (.const ha) h (fun _ e => e))
  exact g.hol.congr fun _ _ => by simp only [add_sub_cancel]

theorem reg (hf : H.room.Val f) (x) :
    RegularZ H.w (fun y => f (x, y)) {y | (x, y) ∈ H.room.dom} where
  lifts := hf.lifts.comp (.pair (.const _) .id)
    fun _ ⟨_, ha, g⟩ => H.mem_near ha g
  hol _ ha := H.hol hf ha

variable [Prices A] [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A'] {v : ℝ}
variable [ArcTheory]

theorem deriv_w (hf : H.room.Cell v f) {d : KV 4} (hd : Price H.w d) :
    H.room.Cell v (fun a => difZ (fun y => f (a.1, y)) a.2 d) := by
  have e : (H.room.prod slot).Val (fun a => a.2 • d) :=
    (Val.analytic_id.comp .snd).smul (.const _)
  refine (hf.comp (H.shift .fst e ?_)).slot_diff.congr ?_
  · intro a ha
    simpa only [zero_add] using High.smul_price ha.2 hd
  · intro a _
    exact difZ_line (x := a.2) (v := d) (f := fun y => f (a.1, y))

theorem deriv (hf : H.room.Cell v f) (i : Fin 4) :
    H.room.Cell (v-H.w) (fun a => kDderiv i (fun y => f (a.1, y)) a.2) := by
  let d : KV 4 := Pi.single i 1
  have pd : Price 0 d := by
    intro j
    unfold d
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have g : Price H.w (mon H.w • d) := by
    simpa only [add_zero] using (Price.mon H.w).smul pd
  refine (((Cell.const (ExactPrice.mon H.w).low.inv).smul
    (H.deriv_w hf g)).mono (by rw [sub_eq_add_neg, add_comm])).congr ?_
  rintro ⟨x, u⟩ ha
  have e : HolAt (fun y => f (x, y)) u := ⟨_, H.hol hf.toVal ha⟩
  simp only [e.difZ_dir_smul, inv_smul_smul₀ (mon_pos H.w).ne']
  rfl

end Hall

/-! ## The tiles of a reel -/

namespace Kiosk.Reel

variable {X : Type} (R : Reel X)

theorem add_era {x t d} (ht : t ∈ R.era x) (hd : High R.w d) : t + d ∈ R.era x :=
  R.thick ht (mem_disc.mpr (by rw [add_sub_cancel_left]; exact hd))

theorem probe_era {x P q} (h : R.probe x P q) (t) : t ∈ R.era x :=
  (R.sync_era ((R.probe_ok h).2.2 t 0 IntK.zero)).1

/-- Generate also paths shifted by a tiny time arc. -/
inductive Move (b : Weight) : (K → X × K) → Prop
  | const {x t} (ht : t ∈ R.era x) : Move b (fun _ => (x, t))
  | leg {x t} (h : (x, t) ∈ R.legs) : Move b (fun z => (x z, t z))
  | scan {x t P q T} (hb : b = .base) (h : R.probe x P q)
      (ha : Arc t) (ht : MapsTo t delta (disc (q T) T)) : Move b (fun z => (x, t z))
  | add {a d} (ha : Move b a) (hd : Arc d) (h : ∀ z ∈ delta, High R.w (d z)) :
      Move b (fun z => ((a z).1, (a z).2 + d z))

inductive Link : X × K → X × K → Prop
  | refl {a : X × K} (h : a.2 ∈ R.era a.1) : Link a a
  | sync {x t y s} (h : R.sync x t y s) : Link (x, t) (y, s)
  | add {a b d} (h : Link a b) (hd : High R.w d) : Link (a.1, a.2 + d) (b.1, b.2 + d)

variable {R} {b : Weight}

theorem Move.era {a} (h : R.Move b a) {z} (hz : z ∈ delta) :
    (a z).2 ∈ R.era (a z).1 := by
  induction h with
  | const h => exact h
  | leg h => exact R.legs_era h z hz
  | scan _ h => exact R.probe_era h _
  | add _ _ h ih => exact R.add_era ih (h z hz)

theorem Move.base {a} (h : R.Move b a) : R.Move .base a := by
  induction h with
  | const h => exact .const h
  | leg h => exact .leg h
  | scan _ h ha ht => exact .scan rfl h ha ht
  | add _ ha h ih => exact .add ih ha h

theorem Link.era {a c} (h : R.Link a c) :
    a.2 ∈ R.era a.1 ∧ c.2 ∈ R.era c.1 := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | sync h => exact R.sync_era h
  | add _ hd ih => exact ⟨R.add_era ih.1 hd, R.add_era ih.2 hd⟩

def hall (R : Reel X) (b : Weight) : Hall X where
  w := R.w
  p := R.p
  desk := {
    dom := {a | a.2 ∈ R.era a.1}
    path := R.Move b
    sync := R.Link
    mem := fun h _ hz => h.era hz
    src := fun h => h.era.1
    dst := fun h => h.era.2
    const := fun h => .const h
    refl := fun h => .refl h
  }
  hw := R.hw
  hp h := R.hp h
  path_add h := Move.add h
  sync_add h := Link.add h

variable {x : X} {t : K} {u : KV 4} {y : KV 3}

theorem tx_set :
    ktx t y ∈ R.set x ↔ t ∈ R.era x ∧ krad y ∈ Icc 3 4 := by
  change srad _ ∈ Icc 3 4 ∧ _ ↔ _
  rw [srad_tx]
  exact and_comm

variable [KGeom]

theorem halo_split :
    u ∈ R.halo x ↔ u ∈ kThick R.w cabin ∧ u 0 ∈ R.era x := by
  constructor
  · rintro ⟨z, ⟨hz, ht⟩, g⟩
    exact ⟨⟨_, hz, g⟩, R.thick ht (High.apply g 0)⟩
  · rintro ⟨hu, ht⟩
    obtain ⟨z, hz, e, g⟩ := cabin_witness (srad_floor hu)
    exact ⟨z, ⟨hz, e.symm ▸ ht⟩, g⟩

theorem tx_halo :
    ktx t y ∈ R.halo x ↔ t ∈ R.era x ∧ krad y ∈ floors R.w := by
  rw [halo_split, thick_iff, srad_tx]
  exact and_comm

variable [AxK.Theory]

abbrev room (R : Reel X) (b : Weight) : Tile (X × KV 4) := (R.hall b).room
abbrev desk (R : Reel X) (b : Weight) : Tile (X × K) := (R.hall b).desk

theorem mem_room :
    (x, u) ∈ (R.room b).dom ↔ u ∈ R.halo x := by
  rw [halo_split, thick_iff, srad_eq]
  exact and_comm

variable {X' A A' : Type} [Reps X X'] [Reps A A'] [Prices A] [Arcs A]
variable {v : ℝ} {f : X → KV 4 → A}

/-- The room condition, the principal ingredient of `R.F`. -/
abbrev Full (R : Reel X) (b : Weight) (v : ℝ) (f : X → KV 4 → A) : Prop :=
  (R.room b).Cell v (Function.uncurry f)

namespace Full

omit [KGeom] in
theorem cast (h : R.Full .base v f) (b) : R.Full b v f where
  lifts := h.lifts
  arc ha := h.arc ⟨Move.base ha.1, ha.2⟩
  eq ha := h.eq ha
  price ha := h.price ha

theorem reg (h : R.Full b v f) (x) : RegularZ R.w (f x) (R.set x) :=
  ((R.hall b).reg h.toVal _).mono fun _ hu => mem_room.mpr (subset_kThick hu)

theorem size (h : R.Full b v f) (hu : u ∈ R.halo x) : Price v (f x u) :=
  h.price (mem_room.mpr hu)

theorem joint (h : R.Full b v f) :
    LiftsOn (Function.uncurry f) {a | a.2 ∈ R.halo a.1} :=
  h.lifts.mono fun _ hu => mem_room.mpr hu

omit [KGeom] in
theorem column (h : R.Full b v f) (hy : krad y ∈ floors R.w) :
    (R.desk b).Cell v (fun a => f a.1 (ktx a.2 y)) :=
  h.comp ((R.hall b).at_space hy)

theorem yaw (h : R.Full b v f) (hu : u ∈ R.halo x) :
    Hol (fun φ => f x (rot φ u)) (disc (R.p x) 0) := by
  intro φ hφ g
  apply h.arc (p := fun z => (x, rot (φ z) u))
  obtain ⟨ht, hr⟩ := (mem_room (b := b)).mpr hu
  refine ⟨Move.const ht, ?_⟩
  change Orbit R.w (fun _ => R.p x) (fun z => ksp (rot (φ z) u))
  simp only [sp_rot]
  exact {
    arc := arc_spin hφ (.const _) (g.mono_right (disc_anti (R.hp ht)))
    mem := fun _ _ => by rw [krad_spin]; exact hr
    ref := ⟨φ, hφ, fun _ _ => g, _, hr, fun _ _ => by rw [sub_self]; exact .zero⟩
  }

omit [KGeom] in
theorem scan {P q} (h : R.Full .base v f) (hp : R.probe x P q)
    (hy : krad y ∈ floors R.w) (T) :
    Hol (fun t => f x (ktx t y)) (disc (q T) T) :=
  fun _ ha g => (h.column hy).arc (Move.scan rfl hp ha g)

end Full

omit [KGeom] [AxK.Theory] in
theorem halo_near {a} (hu : u ∈ R.halo x) (h : High R.w (a-u)) :
    a ∈ R.halo x :=
  let ⟨_, hy, g⟩ := hu
  ⟨_, hy, h.sub_trans g⟩

theorem rot_halo (hu : u ∈ R.halo x) (φ) : rot φ u ∈ R.halo x := by
  rw [halo_split, thick_iff] at hu ⊢
  rw [srad_rot]
  exact hu

omit [KGeom] in
theorem high_rot_sub {u' : KV 4} {w : ℝ} (h : High w (u-u')) (φ) :
    High w (rot φ u - rot φ u') := by
  rw [← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, rotM_mulVec]
  obtain ⟨_, hw, g⟩ := h
  exact ⟨_, hw, price_rot φ g⟩

variable [ArcTheory] [AddCommGroup A] [Module K A] [Cart A]

theorem yaw_arc {F : KV 4 → A} (reg : RegularZ R.w F (R.set x))
    (yaw : ∀ y ∈ R.halo x, Hol (fun φ => F (rot φ y)) (disc (R.p x) 0))
    (hu : u ∈ R.halo x) {φ a} (hφ : Arc φ) (g : MapsTo φ delta (disc (R.p x) 0))
    (ha : Arc a) (h : ∀ z ∈ delta, High R.w (a z - rot (φ z) u)) :
    Arc (fun z => F (a z)) := by
  let c z := rot (-φ z) (a z)
  have hc : Arc c := by
    apply hol_rot 0 (hφ.neg.pair ha)
    intro z hz
    refine ⟨disc_anti (R.hp (halo_split.mp hu).2) ?_, mem_univ _⟩
    have e := mem_disc.mp (g hz)
    simpa only [mem_disc, sub_zero] using e.neg
  have near z (hz : z ∈ delta) : High R.w (c z - u) := by
    simpa only [rot_neg_rot] using high_rot_sub (h z hz) (-φ z)
  refine (arc_diag (fun z t => F (rot (φ z) (c t))) ?_ ?_).congr ?_
  · intro z _
    exact reg.thick.hol _ (rot_halo hu (φ z))
      (hol_rot_const _ hc (mapsTo_univ ..)) (fun _ ht => high_rot_sub (near _ ht) _)
  · intro t ht
    exact yaw _ (halo_near hu (near t ht)) hφ g
  · intro z _
    exact congrArg F (rot_rot_neg ..)

/-- Separate tests on the halo suffice. The column tests here do not
involve spatial motion, not even rotation. -/
theorem full_of_columns
    (reg : ∀ x, RegularZ R.w (f x) (R.set x))
    (joint : LiftsOn (Function.uncurry f) {a | a.2 ∈ R.halo a.1})
    (yaw : ∀ x u, u ∈ R.halo x → Hol (fun φ => f x (rot φ u)) (disc (R.p x) 0))
    (col : ∀ y, krad y ∈ floors R.w →
      (R.desk b).Cell v (fun a => f a.1 (ktx a.2 y))) :
    R.Full b v f where
  lifts := joint.mono fun _ hu => mem_room.mp hu
  price {a} ha := by
    simpa only [ktx_ksp] using! (col _ ha.2).price ha.1
  eq {a c} e := by
    have g := (col _ e.2.2).eq e.1
    dsimp only at g
    rw [ktx_ksp, e.2.1, ktx_ksp] at g
    exact g
  arc {a} ha := by
    let c z := ((a z).1, (a z).2 0)
    let y z := ksp (a z).2
    have hc : R.Move b c := ha.1
    have hy : Orbit R.w (fun z => R.p (c z).1) y := ha.2
    suffices hs : Arc (fun z => f (c z).1 (ktx (c z).2 (y z))) by
      simpa only [c, y, ktx_ksp] using! hs
    apply arc_diag (fun z t => f (c z).1 (ktx (c z).2 (y t)))
    · intro z hz
      obtain ⟨φ, hφ, g, Y, hY, e⟩ := hy.ref
      exact yaw_arc (reg _) (yaw _) (tx_halo.mpr ⟨hc.era hz, hY⟩)
        hφ (g z hz) ((Arc.const _).ktx hy.arc) (by
          intro t ht
          rw [rot_tx, ← ktx_sub, sub_self]
          exact High.ktx .zero (e t ht))
    · exact fun _ ht => (col _ (hy.mem _ ht)).arc hc

end Kiosk.Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
