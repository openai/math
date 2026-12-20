module
public import OAI.NumberTheory.BSD.C02.Fiscal.Device
public import OAI.NumberTheory.BSD.C02.Fiscal.Final
public import OAI.NumberTheory.BSD.C02.Chime.Sensor
public import OAI.NumberTheory.BSD.C02.Rot.Prices

/-!
# Fiscal extension interface

Given the cold and finite costs associated to a PF system of prices,
construct archimedean costs compatibly; in particular, with product formula
and matrix-charge estimates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open Bose Config Filter

section

variable {K L α : Type} [Field K] [Field L]

/-- Finite tensor associated to a configuration. The set argument specifies
which degree penalties are permitted per sensor; typically {0} (plain) or [0,∞).
Temperature t, sensor cutoff M * t; ground field embedding. Coefficient
algebra on the alphabet. For costs, sum the tensor over the alphabet. -/
inductive Compiles (penalty : Set ℝ) (t M : ℕ+) (σ : K →+* L) :
    Config (.cash K) scene K α → Device Site (α → L) → Prop where
  | zero : Compiles penalty t M σ 0 (.pure 1)
  | add {x y D E} : Compiles penalty t M σ x D → Compiles penalty t M σ y E →
      Compiles penalty t M σ (x+y) (D.prod E)
  | record (p : Site) {β : Type} [Finite β] (f : α → β) :
      Compiles penalty t M σ (record p f) (tokenDev L p f)
  | sensor (z : Sensor K α) {lam : ℝ} : lam ∈ penalty →
      Compiles penalty t M σ (sensor z) (Lens.device σ t M z lam)
  | matrix (z : Invoice (.cash K) α) :
      Compiles penalty t M σ (invoice z) (z.device t σ)

lemma Compiles.finite {penalty : Set ℝ} {t M : ℕ+} {σ : K →+* L}
    {x : Config (.cash K) scene K α} {D : Device Site (α → L)}
    (h : Compiles penalty t M σ x D) : Finite D.X := by
  induction h <;> infer_instance

lemma Compiles.exists_compile [Finite α] {penalty : Set ℝ} (hp : penalty.Nonempty)
    (t M : ℕ+) (σ : K →+* L) (x : Config (.cash K) scene K α) :
    ∃ D, Compiles penalty t M σ x D := by
  induction x using Config.induction_on with
  | zero => exact ⟨_, .zero⟩
  | add x y h k =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,k⟩ := k
    exact ⟨_, .add h k⟩
  | record p f =>
    rw [Config.record_congr (f := f) (Set.rangeFactorization f)
      (fun _ _ => by symm; exact Subtype.ext_iff)]
    exact ⟨_, .record ..⟩
  | mask =>
    obtain ⟨_,hp⟩ := hp
    exact ⟨_, .sensor _ hp⟩
  | matrix => exact ⟨_, .matrix _⟩

/-- Alphabet-summed device price as a real. For use in the interface. -/
def readPrice {v : AbsoluteValue L ℝ} {W : Finset Site → ℝ} (P : ExtendedRiemannHypothesis.Price W v)
    (D : Device Site (α → L)) : ℝ :=
  ((D.map (fun f => ∑ᶠ a, f a)).price P).toReal

end

/-- Cost axioms at NA places; at arch places, value unused. -/
structure NAQuote (O : Objects) (S : Scene) (K : Type) [Field K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config O S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {v : Flavor K} (hv : v.NA) {x : Config O S K α} {y : Config O S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x y : Config O S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x y z : Config O S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA) {x : Config O S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v : Flavor K} (hv : v.NA) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair {v : Flavor K} (hv : v.NA) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  collapsed {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) (q : O.payload) {f : α → O.X q}
    (h : x.Holds 0 f) :
    cost v (x + matrix q f 0 0) = cost v x
  scale {α : Type} [Finite α] [Nonempty α] {x : Config O S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x


abbrev QReport (F : NF) := NAQuote (.cash F) scene F

/-- Agreement at all NA places. -/
def NAQuote.Agrees {O : Objects} {S : Scene} {K : Type} [Field K] [NumberField K]
    (Q : NAQuote O S K) (C : Costs O S K) : Prop :=
  ∀ {α : Type} [Finite α] [Nonempty α] {v : Flavor K}, v.NA →
    ∀ x : Config O S K α, C.cost v x = Q.cost v x

/-- Token of simultaneous limits against a PF system. -/
structure QReport.Rel {F : NF} (Q : QReport F) (R : Rot.PF F) : Prop where
  cold {α : Type} [Finite α] [Nonempty α] {x : Config (.cash F) scene F α}
      (hx : x.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ t in divF, ∀ D, Compiles {0} t M (.id F) x D →
      |readPrice R.cold.price D - Q.cost .cold x| ≤ ε
  lower {α : Type} [Finite α] [Nonempty α] {x : Config (.cash F) scene F α}
      (hx : x.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ t in divF, ∀ D, Compiles (Set.Ici 0) t M (.id F) x D →
      Q.cost .cold x ≤ readPrice R.cold.price D + ε
  fin {α : Type} [Finite α] [Nonempty α] {x : Config (.cash F) scene F α}
      (hx : x.Valid) (v : F.Pl) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ t in divF, ∀ D, Compiles {0} t M v.2 x D →
      |(R.fin t v).avg (fun i => readPrice (R.hot t v i).price D) - Q.cost (.fin v) x| ≤ ε

class Extension : Prop where
  extend {F : NF} {Q : QReport F} {R : Rot.PF F} (h : Q.Rel R) :
    ∃ C : Costs (.cash F) scene F, C.Exact ∧ Q.Agrees C

end OAI.NumberTheory.BSD.C02.Mill
