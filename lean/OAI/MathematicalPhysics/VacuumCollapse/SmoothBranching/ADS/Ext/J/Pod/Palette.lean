module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismAPI

/-!
# Bridge to raw solver economics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

set_option synthInstance.maxSize 1000

open Classical

/-! ## Paired estimates -/

/-- Price both fields, and price the difference at a functorial extra cost. -/
structure Twin {A : Type} [Sub A] [Prices A] (z p : ℝ) (x y : A) : Prop where
  left : Price p x
  right : Price p y
  gap : Price (p + z) (x - y)

section

variable [Zoom] [Request] [Design] [Forecast]

namespace Palette

/-! ## Zones -/

abbrev thickLoss (s : Stage) := s.fy (s.v 120)
abbrev thinLoss (s : Stage) := s.ny (s.v 230.4661)

def Zone (s : Stage) (U : Set K4) (loss : ℝ) :=
  U = Set.univ ∧ loss = thickLoss s ∨
  U = Soft.core s ∧ loss = thinLoss s

variable {σ : Type} {s : Stage} {b : Book}

/-- Pricing a beat spectrum at a particular degree and ink. -/
abbrev At {F : Type} [Sub F] [Prices F] (U : Set K4)
    (d : Degree σ) (m : Ink b.Wave) (z p : ℝ) (f g : Shelf σ b (K4 → F)) :=
  ∀ i X, X ∈ U → Twin z p (f d m i X) (g d m i X)

/-! ## Slate inputs -/

variable [Finite σ]

variable (R R' : Drive s b) (W : Wage b) (d : Degree σ) (z : ℝ)

/-- Closeness and wages. -/
structure Couple (U : Set K4) : Prop where
  close : R.Close R'.toPrism (z + overhead s)
  shift : d.grade .shift ≠ 0 →
    Price (z + overhead s + shiftWage s) (R.delta - R'.delta)
  first : W.Pays R.row U
  second : W.Pays R'.row U
  diff : W.Pays (R.row - R'.row) U z
variable {R R' W d z}

/-- Value to charge for through-metric terms (before allowing the loss). -/
def Quotation (W : Wage b) (d : Degree σ) (m : Ink b.Wave) (p : ℝ) :=
  m = 0 →
    (d = 0 → p ≤ 0) ∧
    (d = Degree.ofToken .thru → p ≤ W.thru) ∧
    (d = Degree.ofToken .reset → p ≤ W.reset)

/-- Toolkit for pricing inputs of the station.
All formulas independent of feedback and of depth of the solve. -/
structure Panel (s : Stage) (b : Book) (σ : Type) [Finite σ] : Prop where
  reference {R R' : Drive s b} {w w'} :
    R.Valid w → R'.Valid w' →
    ∀ {U loss} (_ : Zone s U loss)
      {W z} {d : Degree σ} {m p},
      Couple R R' W d z U → Quotation W d m p →
      ∀ e, At U d m z (p - loss) (R.through e) (R'.through e) ∧
        At U d m z (p - loss) (R.stub e) (R'.stub e)
  jet {R R' : Drive s b} {w w'} :
    R.Valid w → R'.Valid w' → ∀ {U loss} (_ : Zone s U loss)
      {W z} {d : Degree σ} (_ : d.size ≤ s.shelves) {m p},
      Couple R R' W d z U → (d = 0 → m = 0 → p ≤ 0) →
      ∀ {e f f'}, (∀ a, Plate s R.row w e a (f a)) → (∀ a, Plate s R'.row w' e a (f' a)) →
      (∀ a k, a + k = d → k = 0 ∨ TickCost k →
        At U a m z (p - W.sum s k 0) f f') →
      Sheet.Pairs (At U d m z (p - loss)) (R.slate f) (R'.slate f') ∧
      ∀ l, Rot s b l → MJ.Pairs (At U d m z (p - loss)) (R.turn l f) (R'.turn l f')

/-! ## Extra shape -/

/-- Besides the recurrence certificate we record two consequences
of homogeneity, useful when measuring more locally. -/
structure Cache (R : Engine σ s b) (w : ℝ) (n : ℕ) : Prop
    extends Engine.Vault R w n where
  theta_zero (l e) : Rot s b l → (R.solve n).theta l e 0 = 0
  theta_core {l} : Rot s b l → ∀ e d m, d.size ≤ n → d.Dry → m ≠ 0 →
    ∀ i, Function.support ((R.solve n).theta l e d m i) ⊆ Soft.core s
  source_slim (d : Degree σ) : d.size ≤ n → d.Dry → Slim d → ∀ e, R.source e d 0 = 0

/-! ## Warm cuts -/

variable (R) (c : Chamber)

abbrev coalAt (k : ℕ) : Data c b :=
  (R.stove c).run k - R.through

abbrev spillAt (k : ℕ) : Data c b :=
  R.spill c (coalAt R c k)

abbrev meterAt (k : ℕ) : Fin 4 → Wick (Stamp c) b :=
  R.gaugeMeter c (coalAt R c k) (spillAt R c k)

structure WarmCache (w : ℝ) : Prop extends Cache (R.stove c) w (cap c) where
  bundle (k) : k ≤ cap c → Amber.Bundle s c (0.355 * s.w) w (coalAt R c k)
  flare (k) : k ≤ cap c → R.Flare c (coalAt R c k) (spillAt R c k)
  amber (k) : k ≤ cap c → Amber.Clear R c (0.355 * s.w) w (coalAt R c k)

/-- Comparison on warm cuts when the prism is fixed. -/
structure Bulb (R' : Drive s b) : Prop where
  lamp {k} : k ≤ cap c → ∀ {d : Degree (Stamp c)} (_ : d.size ≤ cap c) {m z p},
    (d = 0 → m = 0 → p ≤ 0) →
    (¬ d.Dry → Twin z p (coalAt R c k 1 d m) (coalAt R' c k 1 d m)) →
    Sheet.Pairs (fun x y => Twin z (p - thickLoss s) (x d m) (y d m))
      (R.lamp c (coalAt R c k)) (R'.lamp c (coalAt R' c k))
  mop {d : Degree (Stamp c)} : d.size ≤ cap c → ¬ d.Dry → ∀ {m z p},
    Twin z p ((R.stove c).tide d m) ((R'.stove c).tide d m) →
    (∀ j, Twin z (p + c.eta) (meterAt R c (d.size - 1) j d m)
      (meterAt R' c (d.size - 1) j d m)) →
    Twin z (p - Soft.toll s)
      ((R.stove c).tideCorrection d m)
      ((R'.stove c).tideCorrection d m)

/-! ## Economics principle premises -/

structure Ice (s : Stage) (b : Book) : Prop where
  panel : Panel s b Empty
  cache {R : Drive s b} {w} : R.Valid w → Cache R.kiln w s.shelves

structure Wax (s : Stage) (b : Book) (c : Chamber) : Prop where
  shelves : cap c ≤ s.shelves
  panel : Panel s b (Stamp c)
  cache {R : Drive s b} {w} : R.Warm c w → WarmCache R c w
  bulb {R R' : Drive s b} {w} :
    R.Warm c w → R'.Warm c w → R.toPrism = R'.toPrism → Bulb R c R'

end Palette
end

/-- Wages throughout the solve, given certificates of legal calls. -/
class PaletteTheory [Request] [Design] [Forecast] : Prop where
  cold [Zoom] {s : Stage} {b : Book} (ice : Palette.Ice s b) {R : Drive s b} {w} :
    R.Valid w → Cold.Wallet R.toPrism R.row
  warm [Zoom] {s : Stage} {b : Book} {c} (wax : Palette.Wax s b c) {R : Drive s b} {w} :
    R.Warm c w → Warm.Wallet R c w

/-! ## Paired arithmetic -/

namespace Twin

variable {A B : Type} [Prices A] [Prices B] {z p q : ℝ} {x x' : A}

section

variable [Sub A] [Sub B]

theorem mono (h : Twin z p x x') (hq : q ≤ p) : Twin z q x x' :=
  ⟨h.left.mono hq, h.right.mono hq, h.gap.mono (by gcongr)⟩

theorem prod_iff {a b : A × B} :
    Twin z p a b ↔ Twin z p a.1 b.1 ∧ Twin z p a.2 b.2 :=
  ⟨fun h =>
    ⟨⟨h.left.fst, h.right.fst, h.gap.fst⟩, ⟨h.left.snd, h.right.snd, h.gap.snd⟩⟩,
    fun ⟨s, t⟩ =>
    ⟨price_prod_iff.mpr ⟨s.left, t.left⟩, price_prod_iff.mpr ⟨s.right, t.right⟩,
      price_prod_iff.mpr ⟨s.gap, t.gap⟩⟩⟩

theorem matrix_iff {ι κ : Type} {a b : Matrix ι κ A} :
    Twin z p a b ↔ ∀ i j, Twin z p (a i j) (b i j) :=
  ⟨fun h i j => ⟨price_matrix_iff.mp h.left i j, price_matrix_iff.mp h.right i j,
      price_matrix_iff.mp h.gap i j⟩,
    fun h => ⟨price_matrix_iff.mpr fun i j => (h i j).left,
      price_matrix_iff.mpr fun i j => (h i j).right,
      price_matrix_iff.mpr fun i j => (h i j).gap⟩⟩

theorem entry {ι κ : Type} {a b : Matrix ι κ A} (h : Twin z p a b) (i j) :
    Twin z p (a i j) (b i j) :=
  matrix_iff.mp h i j

variable {ι : Type} {V : ι → Type} [∀ i, Prices (V i)] [∀ i, Sub (V i)] {a b : ∀ i, V i}

theorem pi_iff : Twin z p a b ↔ ∀ i, Twin z p (a i) (b i) :=
  ⟨fun h i => ⟨h.left.apply i, h.right.apply i, h.gap.apply i⟩,
    fun h => ⟨price_pi_iff.mpr fun i => (h i).left,
      price_pi_iff.mpr fun i => (h i).right, price_pi_iff.mpr fun i => (h i).gap⟩⟩

theorem apply (h : Twin z p a b) (i) : Twin z p (a i) (b i) :=
  pi_iff.mp h i

end

section

variable [AddCommGroup A] [PriceGroup A] {y y' : A}

theorem refl (h : Price p x) : Twin z p x x :=
  ⟨h, h, by simp⟩

@[simp]
theorem self_iff : Twin z p x x ↔ Price p x :=
  ⟨left, refl⟩

theorem zero : Twin z p (0 : A) 0 := refl .zero

theorem symm (h : Twin z p x x') : Twin z p x' x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.gap.neg⟩

theorem add (h : Twin z p x x') (e : Twin z p y y') :
    Twin z p (x + y) (x' + y') :=
  ⟨h.left.add e.left, h.right.add e.right, by
    rw [add_sub_add_comm]; exact h.gap.add e.gap⟩

theorem neg (h : Twin z p x x') : Twin z p (-x) (-x') :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.symm.gap⟩

theorem sub (h : Twin z p x x') (e : Twin z p y y') :
    Twin z p (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using h.add e.neg

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, Twin z p (f i) (g i)) :
    Twin z p (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨.sum fun i hi => (h i hi).left, .sum fun i hi => (h i hi).right,
    by rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).gap⟩

variable [Ring B] [Module B A] [PriceSMul B A]

theorem smul {r r' : B} (h : Twin z p r r') (k : Twin z q x x') :
    Twin z (p + q) (r • x) (r' • x') :=
  ⟨h.left.smul k.left, h.right.smul k.right, by
    rw [← sub_add_sub_cancel (r • x) (r • x'), ← smul_sub, ← sub_smul]
    refine Price.add ?_ ?_
    · rw [add_assoc]
      exact h.left.smul k.gap
    · rw [add_right_comm p]
      exact h.gap.smul k.right⟩

end

section

variable [Ring A] [PriceGroup A] [PriceMul A] {y y' : A}

theorem mul (h : Twin z p x x') (k : Twin z q y y') :
    Twin z (p + q) (x * y) (x' * y') :=
  h.smul k

end

section

variable [Zoom]

theorem ofK {a b : K} (h : Twin z p a b) :
    Twin z p (a : KC) (b : KC) :=
  ⟨h.left.ofK, h.right.ofK, by rw [← KC.ofK_sub]; exact h.gap.ofK⟩

variable [GenericTheory] [AddCommGroup A] [Module K A] [Arcs A] [Cart A]
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem integral {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Finite]
    (cost : Price q μ.mass)
    {f g : α → A} (hf : LiftsOn f μ.set) (hg : LiftsOn g μ.set)
    (h : ∀ i ∈ μ.set, Twin z p (f i) (g i)) :
    Twin z (q + p) (integralZ μ f) (integralZ μ g) :=
  ⟨price_integralZ_finite cost hf fun i hi => (h i hi).left,
    price_integralZ_finite cost hg fun i hi => (h i hi).right,
    by
      rw [← integralZ_sub, add_assoc]
      exact price_integralZ_finite cost (hf.sub hg) fun i hi => (h i hi).gap⟩

theorem beats [Request] [Design] [Forecast] {s : Stage}
    {f g : Beat → A} (hf : LiftsOn f s.beats.set) (hg : LiftsOn g s.beats.set)
    (h : ∀ i ∈ s.beats.set, Twin z p (f i) (g i)) :
    Twin z (p - s.fy (70 * s.b'))
      (∫ᶻ i, f i ∂s.beats)
      (∫ᶻ i, g i ∂s.beats) := by
  rw [sub_eq_add_neg, add_comm]
  exact integral s.price_beats_mass hf hg h

end

end Twin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
