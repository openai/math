module

public import OAI.NumberTheory.BSD.C02.Fiscal.Cash
public import OAI.NumberTheory.BSD.C02.Rot.Site

/-!
## Quotes

Nonarchimedean costs for the cash-payload fiscal configurations. This
interface lets us also speak of a part of a cost (of positive weight).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open Config

structure Quote (K : Type) [Field K] where
  cost {α : Type} [Finite α] [Nonempty α] (x : Config (.cash K) scene K α) : ℝ

variable {K : Type} [Field K]

namespace Quote

structure Laws (Q : Quote K) : Prop where
  nonneg {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α} (hx : x.Valid) :
    0 ≤ Q.cost x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {x : Config (.cash K) scene K α} {y : Config (.cash K) scene K β} (hx : x.Valid) (hy : y.Valid) :
    Q.cost (x.prod y) = Q.cost x + Q.cost y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {x : Config (.cash K) scene K α} (hx : x.Valid) (e : β ≃ α) :
    Q.cost (Config.pull e x) = Q.cost x
  mono {α : Type} [Finite α] [Nonempty α] {x y : Config (.cash K) scene K α}
    (hx : x.Valid) (hy : y.Good) :
    Q.cost x ≤ Q.cost (x + y)
  free {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α} (hx : x.Valid)
    {p : scene.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    Q.cost (x + record p f) = Q.cost x

  shift {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α} (hx : x.Valid) (c : ℝ) :
    Q.cost (Config.shift c x) = Q.cost x
  convex {α : Type} [Finite α] [Nonempty α] {x y z : Config (.cash K) scene K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    Q.cost z ≤ (1-t)*Q.cost x + t*Q.cost y
  move {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α}
    {p q : scene.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    Q.cost (x + record q f) ≤ Q.cost (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : Type) [Finite α] [Nonempty α] (a : scene.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    Q.cost (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (α : Type) [Finite α] [Nonempty α] {p q : scene.Site} {d} (h : Scene.Step p q d) :
    Q.cost (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {x : Config (.cash K) scene K α} (hx : x.Valid) (a : scene.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    Q.cost (x + ∑ p ∈ r, record (a.site p) f)
      ≤ Q.cost x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α]
    {x : Config (.cash K) scene K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (scene.core z.plus) z.read) :
    Q.cost (x + sensor z) = Q.cost x
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {x : Config (.cash K) scene K α} (hx : x.Valid) (b f c) :
    Q.cost (x + mask b f c 0) = Q.cost (x + record (scene.core c) f)
  collapsed {α : Type} [Finite α] [Nonempty α]
    {x : Config (.cash K) scene K α} (hx : x.Valid) (q : (Objects.cash K).payload) {f : α → (Objects.cash K).X q}
    (h : x.Holds 0 f) :
    Q.cost (x + matrix q f 0 0) = Q.cost x


def Scales (Q : Quote K) : Prop :=
  ∀ {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α} (_ : x.Valid)
    {t : ℝ} (_ : 0 ≤ t), Q.cost (Config.scale t x) = t * Q.cost x

def Dom (q cold : Quote K) : Prop :=
  ∀ {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α},
    x.Valid → q.cost x ≤ cold.cost x

structure Part (cold mean q : Quote K) : Prop where
  laws : q.Laws
  dom : q.Dom cold
  cover : ∃ (q' : Quote K) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ q'.Laws ∧ q'.Dom cold ∧
    ∀ {α : Type} [Finite α] [Nonempty α] {x : Config (.cash K) scene K α},
      x.Valid → mean.cost x = c*q.cost x + (1-c)*q'.cost x

lemma Part.self {cold q : Quote K} (h : q.Laws) (i : q.Dom cold) : Part cold q q :=
  ⟨h, i, q, 1, one_pos, le_rfl, h, i, by simp⟩

end Quote

namespace Config.Costs

variable [NumberField K] (C : Config.Costs (.cash K) scene K)

def toQuote (v : Flavor K) : Quote K := ⟨C.cost v⟩

lemma laws {v} (hv : Flavor.NA v) : (C.toQuote v).Laws where
  nonneg := C.nonneg v
  prod := C.prod v
  pull := C.pull v
  mono := C.mono v
  free := C.free v
  shift := C.shift v
  convex := C.convex v
  move := C.move v
  diag := C.diag v
  pair := C.pair v
  copy := C.copy hv
  held_sensor := C.held_sensor hv
  mask_zero := C.mask_zero hv
  collapsed := C.collapsed hv

def coldQuote : Quote K := C.toQuote .cold

def finQuote (v : FinPlace K) : Quote K := C.toQuote (.fin v)


lemma coldLaws : C.coldQuote.Laws := C.laws .cold

lemma coldScales : C.coldQuote.Scales := @Costs.scale _ _ _ _ _ C

lemma finLaws (v) : (C.finQuote v).Laws := C.laws .fin

lemma finDom (v) : (C.finQuote v).Dom C.coldQuote := fun hx => C.fin_le hx v

lemma finPart (v) : Quote.Part C.coldQuote (C.finQuote v) (C.finQuote v) :=
  .self (C.finLaws v) (C.finDom v)

end Config.Costs

end OAI.NumberTheory.BSD.C02.Mill
