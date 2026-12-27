module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P2

def Level.mass (F : Level) (v : Place F) : ℝ :=
  v.localDegree / (F.degree : ℝ)

namespace AbsPlace

/-- Mass conditions on place cells (normalization over each rational place
plus cylinder mass formula). -/
structure MassSpec (μ : Measure AbsPlace) : Prop where
  measure_base (v : Place ℚ) : μ {x | x.base = v} = 1
  measure_res (F : Level) (v : Place F) :
    μ {x | x.res F = v} = ENNReal.ofReal (F.mass v)

open Classical in
def μ : Measure AbsPlace :=
  if h : ∃ μ, MassSpec μ then h.choose else 0

end AbsPlace

abbrev Label := AbsPlace ⊕ TimeAxis

def Label.μ : Measure Label :=
  AbsPlace.μ.map Sum.inl + volume.map Sum.inr


/-- A cell at a specified level. -/
inductive Cell where
  | place (F : Level) (v : Place F)
  | time (c : TimeCell)

namespace Cell

def F : Cell → Level
  | place F _ => F
  | time c => c.F

def set : Cell → Set Label
  | place F v => Sum.inl '' {x | x.res F = v}
  | time c => Sum.inr '' c.set

def mass : Cell → ℝ
  | place F v => F.mass v
  | time c => c.mass

def dur : Cell → ℝ
  | place _ _ => 0
  | time c => c.dur

def IsPlace : Cell → Prop
  | place .. => True
  | time .. => False

def IsTime : Cell → Prop
  | place .. => False
  | time .. => True

def Refines (c d : Cell) : Prop := d.F ≤ c.F ∧ c.set ⊆ d.set

end Cell

def Label.baseSet (v : Place ℚ) : Set Label := Sum.inl '' {x | x.base = v}


/-- Generation by cells; we allow rational cylinders, individual projections,
and all binary operations fixing zero. A common finite partition shows this
gives exactly the finite real linear combinations of cell indicators. -/
inductive Pole.Generated : (Label → ℝ) → Prop
  | zero : Generated 0
  | cell (c : Cell) : Generated (c.set.indicator 1)
  | base (v : Place ℚ) : Generated ((Label.baseSet v).indicator 1)
  | pin {p} : Generated p → Generated (Sum.elim (p ∘ Sum.inl) 0)
  | anchor {p} : Generated p → Generated (Sum.elim 0 (p ∘ Sum.inr))
  | map₂ (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {p q} :
      Generated p → Generated q → Generated (fun x => f (p x) (q x))

/-- A pole on one axis. -/
structure Pole where
  toFun : Label → ℝ
  generated : Pole.Generated toFun

def Cell.pole (c : Cell) : Pole := ⟨c.set.indicator 1, .cell c⟩

def TimeCell.pole (c : TimeCell) : Pole := (Cell.time c).pole

namespace Pole

instance : CoeFun Pole (fun _ => Label → ℝ) := ⟨toFun⟩

@[ext] lemma ext {p q : Pole} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q
  congr
  exact funext h

lemma toFun_injective : Function.Injective toFun :=
  fun _ _ h => ext (congrFun h)


def map₂ (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) (p q : Pole) : Pole :=
  ⟨_, .map₂ f hf p.generated q.generated⟩

def map (f : ℝ → ℝ) (hf : f 0 = 0) (p : Pole) : Pole :=
  map₂ (fun x _ => f x) hf p p

instance : Zero Pole := ⟨⟨0, .zero⟩⟩
instance : Neg Pole := ⟨map (- ·) neg_zero⟩
instance : Add Pole := ⟨map₂ (· + ·) (add_zero _)⟩
instance : Sub Pole := ⟨map₂ (· - ·) (sub_zero _)⟩
instance : Mul Pole := ⟨map₂ (· * ·) (mul_zero _)⟩
instance : Min Pole := ⟨map₂ min (min_self _)⟩
instance : Max Pole := ⟨map₂ max (max_self _)⟩
instance : SMul ℕ Pole := ⟨fun a => map (a • ·) (smul_zero _)⟩
instance : SMul ℤ Pole := ⟨fun a => map (a • ·) (smul_zero _)⟩
instance : SMul ℝ Pole := ⟨fun a => map (a • ·) (smul_zero _)⟩

instance : NonUnitalCommRing Pole :=
  toFun_injective.nonUnitalCommRing _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ Pole :=
  Function.Injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ => rfl⟩ toFun_injective
    (fun _ _ => rfl)


instance : LE Pole := ⟨fun p q => ∀ x, p x ≤ q x⟩
instance : LT Pole := ⟨fun p q => p.toFun < q.toFun⟩

instance : DistribLattice Pole :=
  toFun_injective.distribLattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid Pole where
  add_le_add_left _ _ h r x := add_le_add_left (h x) (r x)

instance : IsOrderedModule ℝ Pole where
  smul_le_smul_of_nonneg_left _ ha _ _ h x := mul_le_mul_of_nonneg_left (h x) ha
  smul_le_smul_of_nonneg_right _ hp _ _ h x := mul_le_mul_of_nonneg_right h (hp x)

variable (p q : Pole)

lemma le_iff : p ≤ q ↔ ∀ x, p x ≤ q x := Iff.rfl

def eval (x : Label) : Pole →ₗ[ℝ] ℝ where
  toFun p := p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (x : Label) : eval x p = p x := rfl
@[simp] lemma mk_apply (f hf x) : mk f hf x = f x := rfl
@[simp] lemma map₂_apply (f hf x) : map₂ f hf p q x = f (p x) (q x) := rfl
@[simp] lemma map_apply (f hf x) : map f hf p x = f (p x) := rfl


@[simp] lemma zero_apply (x) : (0 : Pole) x = 0 := rfl
@[simp] lemma neg_apply (x) : (-p) x = -p x := rfl
@[simp] lemma add_apply (x) : (p + q) x = p x + q x := rfl
@[simp] lemma sub_apply (x) : (p - q) x = p x - q x := rfl
@[simp] lemma mul_apply (x) : (p * q) x = p x * q x := rfl
@[simp] lemma inf_apply (x) : (p ⊓ q) x = p x ⊓ q x := rfl
@[simp] lemma sup_apply (x) : (p ⊔ q) x = p x ⊔ q x := rfl
@[simp] lemma abs_apply (x) : |p| x = |p x| := rfl
@[simp] lemma posPart_apply (x) : p⁺ x = (p x)⁺ := rfl
@[simp] lemma negPart_apply (x) : p⁻ x = (p x)⁻ := rfl
@[simp] lemma smul_apply (a : ℝ) (x) : (a • p) x = a * p x := rfl
@[simp] lemma nsmul_apply (a : ℕ) (x) : (a • p) x = a • p x := rfl
@[simp] lemma zsmul_apply (a : ℤ) (x) : (a • p) x = a • p x := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Pole) (x : Label) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) _ _

def IsPin : Prop := ∀ z, p (.inr z) = 0
def IsAnchor : Prop := ∀ x, p (.inl x) = 0


def pin : Pole := ⟨_, .pin p.generated⟩
def anchor : Pole := ⟨_, .anchor p.generated⟩

@[simp] lemma pin_inl (x) : p.pin (.inl x) = p (.inl x) := rfl
@[simp] lemma pin_inr (z) : p.pin (.inr z) = 0 := rfl
@[simp] lemma anchor_inl (x) : p.anchor (.inl x) = 0 := rfl
@[simp] lemma anchor_inr (z) : p.anchor (.inr z) = p (.inr z) := rfl

/-- The pole descends to the indicated level. -/
structure AtLevel (p : Pole) (F : Level) : Prop where
  place : ∀ ⦃x y : AbsPlace⦄, x.res F = y.res F → p (.inl x) = p (.inl y)
  time : ∀ ⦃z t⦄, F.resTime z = F.resTime t → p (.inr z) = p (.inr t)

open Classical in
/-- Depth at a place of a level. Uses an arbitrary prolongation;
independent of the choice given `AtLevel`. -/
def down (F : Level) (v : Place F) : ℝ :=
  if h : ∃ x : AbsPlace, x.res F = v then p (.inl h.choose) else 0

/-- Depth at a coloured time of a level. -/
def downTime (F : Level) (z : F.Time) : ℝ :=
  p (.inr <| (F.surjective_resTime z).choose)

def width : ℝ := ∫ x, p x ∂Label.μ

/-- Pole of unit depth at all places over the given rational place. -/
def atBase (v : Place ℚ) : Pole :=
  ⟨_, .base v⟩

/-- Archimedean unit pole. -/
def H : Pole := atBase (.infinite ratInf)


def uniform (f : Place ℚ →₀ ℝ) : Pole :=
  f.sum (fun v r => r • atBase v)

def ofPlaces (F : Level) (f : Place F →₀ ℝ) : Pole :=
  f.sum (fun v r => r • (Cell.place F v).pole)

open Classical in
/-- A function regarded as a pole when possible, zero otherwise. -/
def ofFun (f : Label → ℝ) : Pole :=
  if h : Generated f then ⟨f, h⟩ else 0

/-- Pole of log absolute values of a nonzero algebraic number;
zero for the zero input. -/
def growth (a : Qbar) : Pole :=
  ofFun (Sum.elim (fun x => Real.log (x.abs a)) 0)

end Pole

/-- Logarithmic height. -/
def hgt (a : Qbar) : ℝ := (Pole.growth a)⁺.width

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
