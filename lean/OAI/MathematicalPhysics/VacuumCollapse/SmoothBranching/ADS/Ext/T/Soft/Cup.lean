module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Extension operator on the private pupil

We solve on a meridian disk in ADS `tprivate`. Its boundary sits at a
pitch level; we will only need that this pupil is star-shaped and has a
regular rim. For the elliptic update we need not work in weighted spaces:
we use the disk scale and an ordinary uniform estimate through a few
derivatives.

Here is the extension we will use from the pupil to the whole meridian.
It is Seeley extrapolation (in the form for K) along rays; only data
**along the rim collar** affects the result outside. It has no cost
through one derivative, which suffices to estimate up to *three*
derivatives of the Poisson solution. In particular one needn't spend
extra derivatives on the shape.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- Star-shaped meridian domain. -/
structure Cup where
  /-- Reach along the ray of a nonzero vector. -/
  height : KV 2 → K

namespace Cup

variable (d : Cup)

def ratio (y : KV 2) : K := krad y / d.height y

def inside : Set (KV 2) := {y | d.ratio y ≤ 1}

def rim : Set (KV 2) := {y | 0.99 ≤ d.ratio y ∧ y ∈ d.inside}

/-- Our meridian domain, thickened for formulas at and through the rim. -/
def through (w : ℝ) : Set (KV 2) := kThick w d.inside

structure Good (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  pos : ∀ {y}, y ≠ 0 → 0 < d.height y
  exact : ∀ {y}, y ≠ 0 → ExactPrice 0 (d.height y)
  hom : ∀ {t : K}, 0 < t → ∀ y, d.height (t • y) = d.height y
  regular : RegularZ w d.height {y | ExactPrice 0 y}
  slope : ∀ {y}, ExactPrice 0 y → ∀ {v}, Price 0 v → Price 0 (difZ d.height y v)

/-- Inward sampling. Independent of cutoff. -/
def step (y : KV 2) : K := max 0 (d.ratio y - 1)

def sample (y : KV 2) (t : K) : KV 2 :=
  ((1 - t * min 0.01 (d.step y)) / (1 + d.step y)) • y

def cut (y : KV 2) : K := K.smoothTransition (2 - 400 * (d.ratio y - 1))

/-- Sample window: the point itself over the disk,
rim data along a radius outside it. -/
def window (y : KV 2) : Set (KV 2) := d.sample y '' Set.Icc 0 1

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def fill (f : KV 2 → B) (y : KV 2) : B :=
  d.cut y • Seeley.eval (fun t => f (d.sample y t))

lemma fill_inside (f : KV 2 → B) {y : KV 2} (hy : y ∈ d.inside) :
    d.fill f y = f y := by
  change d.ratio y ≤ 1 at hy
  have hs : d.step y = 0 := max_eq_left (sub_nonpos.mpr hy)
  have hc : d.cut y = 1 := K.smoothTransition.one_of_one_le (by linarith only [hy])
  simp only [fill, sample, hc, hs, min_eq_right (by norm_num : (0 : K) ≤ 0.01),
    mul_zero, sub_zero, add_zero, div_one, one_smul, Seeley.eval_const]

lemma fill_far (f : KV 2 → B) {y : KV 2} (hy : 1.01 ≤ d.ratio y) :
    d.fill f y = 0 := by
  have hc : d.cut y = 0 := K.smoothTransition.zero_of_nonpos (by linarith only [hy])
  rw [fill, hc, zero_smul]

lemma fill_map {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (f : KV 2 → B) (M : B →ₗ[K] C) :
    d.fill (fun y => M (f y)) = fun y => M (d.fill f y) := by
  funext y
  simp only [fill, Seeley.eval, map_smul, map_add, map_sub, map_integralZ]

lemma fill_add (f g : KV 2 → B) :
    d.fill (fun y => f y + g y) = fun y => d.fill f y + d.fill g y := by
  funext y
  simp only [fill, Seeley.eval]
  have hs (a b c e : B) : a + b - (c + e) = (a - c) + (b - e) := by abel
  rw [← smul_add]
  congr 1
  simp only [hs, integralZ_add]
  abel

lemma fill_smul (f : KV 2 → B) (a : K) :
    d.fill (fun y => a • f y) = fun y => a • d.fill f y :=
  d.fill_map f (a • LinearMap.id)

def fillLinear : (KV 2 → B) →ₗ[K] (KV 2 → B) where
  toFun := d.fill
  map_add' := d.fill_add
  map_smul' a f := d.fill_smul f a

lemma fillLinear_apply (f : KV 2 → B) : d.fillLinear f = d.fill f := rfl

lemma fill_congr {f g : KV 2 → B} {y} (h : Set.EqOn f g (d.window y)) :
    d.fill f y = d.fill g y := by
  have he (t) (ht : t ∈ Set.Icc (0 : K) 1) := h ⟨t, ht, rfl⟩
  simp only [fill, Seeley.eval, he 0 (Set.left_mem_Icc.mpr zero_le_one)]
  apply congrArg (d.cut y • ·)
  apply congrArg (_ + ·)
  apply congrArg₂ (· - ·) <;>
    exact integralZ_congr' fun t ht => congrArg (· - _) (he t ht)

/-- Some geometry used in the extension. -/
structure Facts (w : ℝ) : Prop where
  price_ratio (y : KV 2) (p : ℝ) : Price p (d.ratio y) ↔ Price p y
  lifts_ratio : Lifts d.ratio
  inside_of_high {y} : High 0 y → y ∈ d.inside
  price_through {y} : y ∈ d.through w → Price 0 y
  ratio_smul {a : K} : 0 ≤ a → ∀ y, d.ratio (a • y) = a * d.ratio y
  through_iff {y} : y ∈ d.through w ↔ y ∈ d.inside ∨ High w (d.ratio y - 1)
  smul_inside {y} : y ∈ d.inside → ∀ a ∈ Set.Icc (0 : K) 1, a • y ∈ d.inside
  smul_through {y} : y ∈ d.through w → ∀ a ∈ Set.Icc (0 : K) 1, a • y ∈ d.through w
  window_sub (y) : d.window y ⊆ d.inside
  window_rim {y} : y ∉ d.inside → d.window y ⊆ d.rim

variable {R : Type} [Reps B R]

/-- The extension acts on any liftable field; it preserves width with no
price cost through one derivative. -/
structure Laws (w : ℝ) (f : KV 2 → B) : Prop where
  regular : RegularZ w f d.inside → RegularZ w (d.fill f) Set.univ
  agree : RegularZ w f d.inside → Set.EqOn (d.fill f) f (d.through w)
  price {p : ℝ} {y} :
    (∀ z ∈ d.window y, Price p (f z)) → Price p (d.fill f y)
  slope (h : RegularZ w f d.inside) {p : ℝ} {y} (hy : y ∉ d.through w) :
    (∀ z ∈ d.window y, Price p (f z) ∧ ∀ v, Price 0 v → Price p (difZ f z v)) →
    ∀ v, Price 0 v → Price p (difZ (d.fill f) y v)

variable (B)

structure Extension (w : ℝ) : Prop where
  laws {f : KV 2 → B} : LiftsOn f d.inside → d.Laws w f
  lifts {P Q : Type} [Reps P Q] {U : Set P} {f : P → KV 2 → B} :
    LiftsOn (Function.uncurry f) (U ×ˢ d.inside) →
    LiftsOn (Function.uncurry (d.fill ∘ f)) (U ×ˢ Set.univ)
  arc {f : K → KV 2 → B} {y} :
    (∀ t ∈ delta, LiftsOn (f t) (d.window y)) →
    (∀ z ∈ d.window y, Arc (fun t => f t z)) →
    Arc (fun t => d.fill (f t) y)

end Cup

end

class CupTheory : Prop where
  facts [Zoom] {d : Cup} {w} :
    d.Good w → d.Facts w
  ext [Zoom] {d : Cup} {w} :
    d.Good w →
    ∀ {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R], d.Extension B w

alias Cup.Good.facts := CupTheory.facts
alias Cup.Good.extends := CupTheory.ext

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
