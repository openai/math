module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Fourier analysis in a profile clock

API (`ClockTheory`) and some basic operations.
The clock takes values in a product of copies of the zoom field, shifts run
through the whole space, periods are one (including all zoom integer multiples).
We transform just in this clock, leaving other variables as parameters.

`Clock.Weight s w` is used as an upper bound on the loss, in price, of
synthesizing with frequencies in the set `s`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Raw

-- Faster instance inference when working with general Cartesian shapes.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

namespace Clock

variable [Zoom] {i : Type} [Finite i] {X B : Type}

/-- Lattice of frequencies (dual of clock torus). -/
def lattice (i : Type) [Finite i] : Set (Clock i) := {k | CartInt k}

/-- Quantitative bound with no measurability requirement on `s`.
For `u > w` there's a nonnegative integrable lattice function with total
mass of price at least `-u` that's ≥1 on the lattice points of `s`. -/
def Weight (s : Set (Clock i)) (w : ℝ) : Prop :=
  ∀ u, w < u → ∃ f : Clock i → K, IntegrableZ f gridZ ∧
    (∀ k, CartInt k → 0 ≤ f k) ∧
    (∀ k ∈ s, CartInt k → 1 ≤ f k) ∧
    Price (-u) (integralZ gridZ f)

/-- Boundedness of the lattice points in a set. -/
def Bounded (s : Set (Clock i)) : Prop :=
  ∃ p, ∀ k ∈ s, CartInt k → Price p k

/-- Support in clock frequency, for synthesis. -/
def Supported [Zero B] (s : Set (Clock i)) (f : Clock i → X → B) : Prop :=
  ∀ k, CartInt k → k ∉ s → f k = 0

/-- Joint liftability on the lattice. -/
abbrev LiftsSeq {R S : Type} [Reps X R] [Reps B S] (f : Clock i → X → B) : Prop :=
  LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' lattice i)

/-- Periodicity in the clock. -/
def Periodic (f : Clock i × X → B) : Prop :=
  ∀ x, PeriodicZ (fun t => f (t, x))

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

/-- Clock Fourier coefficient. -/
def mode (f : Clock i × X → B) (k : Clock i) (x : X) : B :=
  fourierCoeffZ (fun t => f (t, x)) k

/-- Synthesize from a sequence of functions. -/
def paint (f : Clock i → X → B) (z : Clock i × X) : B :=
  synthZ (fun k => f k z.2) z.1

/-- A liftable, periodic profile, with specified spectrum. -/
structure Band {R S : Type} [Reps X R] [Reps B S]
    (s : Set (Clock i)) (f : Clock i × X → B) : Prop where
  lifts : Lifts f
  periodic : Periodic f
  spectrum : Supported s (mode f)

end Clock

/-! ## API -/

open Clock

local macro "∀shape " X:ident " / " R:ident ", " e:term : term =>
  `(∀ {$X $R : Type} [AddCommGroup $X] [Module K $X] [Prices $X] [Arcs $X] [Cart $X]
      [Reps $X $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $X $R], $e)

local macro "∀cc " B:ident " / " S:ident ", " e:term : term =>
  `(∀shape $B / $S, ∀ [Module KC $B] [IsScalarTower K KC $B], $e)

local macro "∀zi " i:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i], $e)

/-- Fourier calculus in a clock. -/
class ClockTheory : Prop where
  weight_bounded : ∀zi i, ∀ {s : Set (Clock i)} {w}, Weight s w → Bounded s
  weight_empty : ∀zi i, ∀ w, Weight (∅ : Set (Clock i)) w
  weight_union : ∀zi i, ∀ {s t : Set (Clock i)} {w},
    Weight s w → Weight t w → Weight (s ∪ t) w
  weight_box : ∀ [Zoom] {i : Type} [Fintype i] (c : Clock i) (u : i → ℝ),
    Weight {k : Clock i | ∀ j, Price (-u j) (k j - c j)} (∑ j, max (u j) 0)
  weight_image : ∀zi i, ∀ {j : Type} [Finite j] {s : Set (Clock i)} {w},
    Weight s w → ∀ {f : Clock i → Clock j}, LiftsOn f (lattice i) →
    Weight (f '' (s ∩ lattice i)) w

  lifts_modes : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ {f : Clock i × X → B},
    Lifts f → Lifts (Function.uncurry (mode f))
  lifts_mode : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ {f : Clock i × X → B},
    Lifts f → ∀ k, Lifts (mode f k)
  lifts_mode_seq : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ {f : Clock i × X → B},
    Lifts f → LiftsSeq (mode f)
  lifts_seq : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ {f : Clock i → X → B},
    LiftsSeq f → ∀ {k}, CartInt k → Lifts (f k)

  price_mode : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ [PriceSMul KC B]
    {f : Clock i × X → B} {x p}, Lifts f →
    (∀ t, Price p (f (t, x))) → ∀ k, Price p (mode f k x)
  price_paint : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ [PriceSMul KC B]
    {f : Clock i → X → B} {x s w p},
    LiftsSeq f → Weight s w → (∀ k, CartInt k → k ∉ s → f k x = 0) →
    (∀ k ∈ s, CartInt k → Price p (f k x)) →
    ∀ t, Price (p - w) (paint f (t, x))
  price_of_mode : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ [PriceSMul KC B]
    {f : Clock i × X → B} {x s w p},
    Lifts f → Periodic f → Weight s w → (∀ k, CartInt k → k ∉ s → mode f k x = 0) →
    (∀ k ∈ s, CartInt k → Price p (mode f k x)) →
    ∀ t, Price (p - w) (f (t, x))

  band_paint : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S,
    ∀ {f : Clock i → X → B} {s}, LiftsSeq f → Bounded s → Supported s f → Band s (paint f)
  mode_paint : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S,
    ∀ {f : Clock i → X → B} {s}, LiftsSeq f → Bounded s → Supported s f →
    ∀ {k}, CartInt k → mode (paint f) k = f k
  paint_mode : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S,
    ∀ {f : Clock i × X → B} {s}, Band s f → Bounded s → paint (mode f) = f
  ext_mode : ∀zi i, ∀ {X R : Type} [Reps X R], ∀cc B / S, ∀ {f g : Clock i × X → B},
    Lifts f → Periodic f → Lifts g → Periodic g →
    (∀ k, CartInt k → mode f k = mode g k) → f = g

  uniform_mode : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {w},
    UniformZ w f → ∀ k, UniformZ w (mode f k)
  band_of_uniform : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {w},
    UniformZ w f → Periodic f → Band {k | Price (-w) k} f
  uniform_of_band : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {w},
    Band {k | Price (-w) k} f →
    (∀ k, CartInt k → ∀ x, Hol (mode f k) (disc w x)) → UniformZ w f

  hol_mode : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {D},
    Lifts f → (∀ t, Hol (freeze f t) D) → ∀ k, Hol (mode f k) D
  hol_mode_iff : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {D},
    Lifts f → Periodic f →
    ((∀ k, CartInt k → Hol (mode f k) D) ↔ (∀ t, Hol (freeze f t) D))
  difZ_mode : ∀zi i, ∀shape X / R, ∀cc B / S, ∀ {f : Clock i × X → B} {w x},
    Lifts f → (∀ t, Hol (freeze f t) (disc w x)) → ∀ k h,
    difZ (mode f k) x h =
      mode (fun z => difZ (freeze f z.1) z.2 h) k x
  mode_dx : ∀zi i, ∀cc B / S, ∀ {f : Clock i × K4 → B} {w},
    UniformZ w f → ∀ j k, mode (dx j f) k =
      fun x => difZ (mode f k) x (Pi.single j 1)
  mode_lin : ∀zi i, ∀ {Y : MP i} {w},
    UniformZ w Y → ∀ Λ g k, mode (lin Λ g Y) k = L Λ g (mode Y k)
  mode_divergence : ∀zi i, ∀ {F : MP i} {w},
    UniformZ w F → ∀ g k, mode (divergence g F) k = Raw.div g (mode F k)

namespace Clock

export ClockTheory (weight_bounded weight_empty weight_union weight_box weight_image
  lifts_modes lifts_mode lifts_mode_seq lifts_seq
  price_mode price_paint price_of_mode
  band_paint mode_paint paint_mode ext_mode
  uniform_mode band_of_uniform uniform_of_band
  hol_mode hol_mode_iff difZ_mode mode_dx mode_lin mode_divergence)

/-! ## Elementary rules -/

variable [Zoom] {i : Type} [Finite i] {X B : Type}
  {s s' : Set (Clock i)} {w w' : ℝ}

theorem mem_lattice {k : Clock i} : k ∈ lattice i ↔ CartInt k := Iff.rfl

theorem Weight.mono (h : Weight s w) (h' : w ≤ w') : Weight s w' :=
  fun _ hu => h _ (h'.trans_lt hu)

theorem Weight.of_subset (h : Weight s w) (h' : s' ⊆ s) : Weight s' w := by
  intro u hu
  obtain ⟨f, hf, hf0, hf1, hp⟩ := h u hu
  exact ⟨f, hf, hf0, fun k hk => hf1 k (h' hk), hp⟩

theorem weight_iUnion [ClockTheory] {α : Type*} [Finite α] {f : α → Set (Clock i)}
    (h : ∀ a, Weight (f a) w) : Weight (⋃ a, f a) w := by
  let := Fintype.ofFinite α
  classical
  suffices ∀ l : Finset α, Weight (⋃ a ∈ l, f a) w by simpa using this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    exact weight_empty w
  | insert a l _ ih =>
    rw [Finset.set_biUnion_insert]
    exact weight_union (h a) ih

theorem Bounded.of_subset (h : Bounded s) (h' : s' ⊆ s) : Bounded s' :=
  let ⟨p, hp⟩ := h
  ⟨p, fun k hk => hp k (h' hk)⟩

theorem bounded_price (p : ℝ) : Bounded {k : Clock i | Price p k} :=
  ⟨p, fun _ hk _ => hk⟩

theorem weight_price [ClockTheory] (p : ℝ) :
    Weight {k : Clock i | Price (-p) k} (Nat.card i * max p 0) := by
  let := Fintype.ofFinite i
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    using (weight_box (0 : Clock i) (fun _ => p)).of_subset (s' := {k | Price (-p) k})
      (fun _ hk j => by simpa using hk.apply j)

theorem weight_singleton [ClockTheory] (k : Clock i) : Weight {k} 0 := by
  let := Fintype.ofFinite i
  simpa using (weight_box k (fun _ => 0)).of_subset (s' := {k}) (by
    rintro _ rfl j
    rw [sub_self]
    exact .zero)

theorem weight_finite [ClockTheory] (h : s.Finite) : Weight s 0 := by
  have := h.fintype
  have hh : Weight (⋃ k : s, ({k.val} : Set (Clock i))) 0 :=
    weight_iUnion (fun _ => weight_singleton _)
  exact hh.of_subset (fun k hk => Set.mem_iUnion.mpr ⟨⟨k, hk⟩, rfl⟩)

theorem Bounded.union (h : Bounded s) (h' : Bounded s') : Bounded (s ∪ s') :=
  let ⟨p, hp⟩ := h
  let ⟨q, hq⟩ := h'
  ⟨min p q, fun _ hk hki => hk.elim (fun hk => (hp _ hk hki).mono (min_le_left ..))
    (fun hk => (hq _ hk hki).mono (min_le_right ..))⟩

theorem Supported.mono [Zero B] {f : Clock i → X → B}
    (h : Supported s f) (h' : s ⊆ s') : Supported s' f :=
  fun k hk hn => h k hk (fun hs => hn (h' hs))

theorem supported_zero [Zero B] : Supported s (0 : Clock i → X → B) :=
  fun _ _ _ => rfl

variable [AddCommGroup B]

theorem Supported.add {f g : Clock i → X → B} (hf : Supported s f) (hg : Supported s g) :
    Supported s (f + g) := fun k hk hn => by rw [Pi.add_apply, hf k hk hn, hg k hk hn, zero_add]

theorem Supported.sub {f g : Clock i → X → B} (hf : Supported s f) (hg : Supported s g) :
    Supported s (f - g) := fun k hk hn => by rw [Pi.sub_apply, hf k hk hn, hg k hk hn, sub_self]

theorem Supported.neg {f : Clock i → X → B} (hf : Supported s f) :
    Supported s (-f) := fun k hk hn => by rw [Pi.neg_apply, hf k hk hn, neg_zero]

theorem periodic_zero : Periodic (0 : Clock i × X → B) :=
  fun _ _ _ _ => rfl

theorem Periodic.add {f g : Clock i × X → B} (hf : Periodic f) (hg : Periodic g) :
    Periodic (f + g) := fun x t k hk => congrArg₂ (· + ·) (hf x t k hk) (hg x t k hk)

theorem Periodic.sub {f g : Clock i × X → B} (hf : Periodic f) (hg : Periodic g) :
    Periodic (f - g) := fun x t k hk => congrArg₂ (· - ·) (hf x t k hk) (hg x t k hk)

theorem Periodic.neg {f : Clock i × X → B} (hf : Periodic f) :
    Periodic (-f) := fun x t k hk => congrArg (-·) (hf x t k hk)

omit [AddCommGroup B] in
theorem Periodic.freeze_add {f : Clock i × X → B} (hf : Periodic f) (t : Clock i)
    {k : Clock i} (hk : CartInt k) : freeze f (t + k) = freeze f t :=
  funext fun x => hf x t k hk

omit [AddCommGroup B] in
theorem periodic_iff_freeze {f : Clock i × X → B} :
    Periodic f ↔ ∀ t k, CartInt k → freeze f (t + k) = freeze f t :=
  ⟨fun hf t _ => hf.freeze_add t, fun h x t k hk => congrFun (h t k hk) x⟩

variable [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

theorem mode_apply (f : Clock i × X → B) (k x) :
    mode f k x = fourierCoeffZ (fun t => f (t, x)) k := rfl

theorem paint_apply (f : Clock i → X → B) (z) :
    paint f z = synthZ (fun k => f k z.2) z.1 := rfl

theorem mode_zero : mode (0 : Clock i × X → B) = 0 :=
  funext fun k => funext fun _ => fourierCoeffZ_zero k

theorem mode_add (f g : Clock i × X → B) : mode (f + g) = mode f + mode g :=
  funext fun k => funext fun _ => fourierCoeffZ_add _ _ k

theorem mode_sub (f g : Clock i × X → B) : mode (f - g) = mode f - mode g :=
  funext fun k => funext fun _ => fourierCoeffZ_sub _ _ k

theorem mode_neg (f : Clock i × X → B) : mode (-f) = -mode f :=
  funext fun k => funext fun _ => fourierCoeffZ_neg _ k

theorem paint_zero : paint (0 : Clock i → X → B) = 0 := funext fun _ => synthZ_zero _

theorem paint_add (f g : Clock i → X → B) : paint (f + g) = paint f + paint g :=
  funext fun _ => synthZ_add _ _ _

theorem paint_sub (f g : Clock i → X → B) : paint (f - g) = paint f - paint g :=
  funext fun _ => synthZ_sub _ _ _

theorem paint_neg (f : Clock i → X → B) : paint (-f) = -paint f := funext fun _ => synthZ_neg _ _

theorem mode_DC (f : Clock i × X → B) : mode f 0 = mean f :=
  funext fun _ => fourierCoeffZ_zero_index _

theorem periodic_paint (f : Clock i → X → B) : Periodic (paint f) :=
  fun x => periodicZ_synthZ (fun k => f k x)

theorem paint_congr {f g : Clock i → X → B} (h : ∀ k, CartInt k → f k = g k) :
    paint f = paint g := by
  funext z
  rw [paint_apply, paint_apply]
  exact congrFun (synthZ_congr (fun k hk => congrFun (h k hk) z.2)) _

section
variable [IsScalarTower K KC B]

theorem mode_smul (z : KC) (f : Clock i × X → B) : mode (z • f) = z • mode f :=
  funext fun k => funext fun _ => fourierCoeffZ_smul _ _ k

theorem paint_smul (z : KC) (f : Clock i → X → B) : paint (z • f) = z • paint f :=
  funext fun _ => synthZ_smul _ _ _

def modeLinear : (Clock i × X → B) →ₗ[KC] (Clock i → X → B) where
  toFun := mode
  map_add' := mode_add
  map_smul' := mode_smul

def paintLinear : (Clock i → X → B) →ₗ[KC] (Clock i × X → B) where
  toFun := paint
  map_add' := paint_add
  map_smul' := paint_smul

@[simp] theorem modeLinear_apply (f : Clock i × X → B) :
    (modeLinear (i := i) (X := X) (B := B)) f = mode f := rfl

@[simp] theorem paintLinear_apply (f : Clock i → X → B) :
    (paintLinear (i := i) (X := X) (B := B)) f = paint f := rfl

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Module KC C] [IsScalarTower K KC C]

theorem map_mode (L : B →ₗ[KC] C) (f : Clock i × X → B) (k x) :
    L (mode f k x) = mode (fun z => L (f z)) k x :=
  map_fourierCoeffZ L _ k

theorem map_paint (L : B →ₗ[KC] C) (f : Clock i → X → B) (z) :
    L (paint f z) = paint (fun k x => L (f k x)) z :=
  map_synthZ L _ _

variable {m n : Type} [Finite m] [Finite n]

theorem mode_entry (f : Clock i × X → Matrix m n B) (k x a b) :
    mode f k x a b = mode (fun z => f z a b) k x :=
  map_mode (Matrix.entryLinearMap KC B a b) _ _ _

theorem paint_entry (f : Clock i → X → Matrix m n B) (z a b) :
    paint f z a b = paint (fun k x => f k x a b) z :=
  map_paint (Matrix.entryLinearMap KC B a b) _ _

theorem isSymm_mode {f : Clock i × X → Matrix m m B} (hf : ∀ z, (f z).IsSymm) (k x) :
    (mode f k x).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, mode_entry, mode_entry]
  simp_rw [fun z => (hf z).apply a b]

theorem isSymm_paint {f : Clock i → X → Matrix m m B}
    (hf : ∀ k, CartInt k → ∀ x, (f k x).IsSymm) (z) :
    (paint f z).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, paint_entry, paint_entry]
  exact congrFun (paint_congr (fun k hk => funext fun x => (hf k hk x).apply a b)) _

end

section
variable {R S : Type} [Reps X R] [Reps B S] {f g : Clock i × X → B}

theorem Band.mono (hf : Band s f) (h : s ⊆ s') : Band s' f where
  lifts := hf.lifts
  periodic := hf.periodic
  spectrum := hf.spectrum.mono h

theorem band_zero : Band s (0 : Clock i × X → B) where
  lifts := .const _
  periodic := periodic_zero
  spectrum := by rw [mode_zero]; exact supported_zero

variable [AddCommGroup S] [RepsGroup B S]

theorem Band.add (hf : Band s f) (hg : Band s g) : Band s (f + g) where
  lifts := hf.lifts.add hg.lifts
  periodic := hf.periodic.add hg.periodic
  spectrum := by rw [mode_add]; exact hf.spectrum.add hg.spectrum

theorem Band.sub (hf : Band s f) (hg : Band s g) : Band s (f - g) where
  lifts := hf.lifts.sub hg.lifts
  periodic := hf.periodic.sub hg.periodic
  spectrum := by rw [mode_sub]; exact hf.spectrum.sub hg.spectrum

theorem Band.neg (hf : Band s f) : Band s (-f) where
  lifts := hf.lifts.neg
  periodic := hf.periodic.neg
  spectrum := by rw [mode_neg]; exact hf.spectrum.neg

end

variable {R S : Type} [Reps X R] [Reps B S] [IsScalarTower K KC B]

theorem band_matrix {m n : Type} [Finite m] [Finite n] {f : Clock i × X → Matrix m n B} :
    Band s f ↔ ∀ a b, Band s (fun z => f z a b) := by
  constructor
  · intro h a b
    refine ⟨h.lifts.entry a b, fun x t k hk => congrArg (· a b) (h.periodic x t k hk), ?_⟩
    intro k hk hs
    funext x
    rw [← mode_entry, h.spectrum k hk hs]
    rfl
  · intro h
    refine ⟨.matrix (fun a b => (h a b).lifts), ?_, ?_⟩
    · intro x t k hk
      ext a b
      exact (h a b).periodic x t k hk
    · intro k hk hs
      ext x a b
      rw [mode_entry, (h a b).spectrum k hk hs]
      rfl

variable [AddCommGroup S] [Module ℝ S] [RepsCart B S] [ClockTheory] [PriceSMul KC B]

theorem priceOn_mode {D : Set X} {f : Clock i × X → B} {p : ℝ}
    (hf : Lifts f) (h : Above D p f) (k : Clock i) : PriceOn D p (mode f k) :=
  fun x hx => price_mode hf (fun t => h (t, x) hx) k

theorem Band.above {D : Set X} {f : Clock i × X → B} (hf : Band s f)
    (hw : Weight s w) {p : ℝ} (h : ∀ k ∈ s, CartInt k → PriceOn D p (mode f k)) :
    Above D (p - w) f := by
  rintro ⟨t, x⟩ hx
  refine price_of_mode hf.lifts hf.periodic hw ?_ (fun k hs hk => h k hs hk x hx) _
  exact fun k hk hs => congrFun (hf.spectrum k hk hs) x

theorem price_modes {f : Clock i × X → B} {p : ℝ} (hf : Lifts f) (h : Price p f) :
    Price p (mode f) := fun k x => price_mode hf (fun t => h (t, x)) k

theorem convs_modes {f : ℕ → Clock i × X → B} {g : Clock i × X → B}
    (hf : ∀ n, Lifts (f n)) (hg : Lifts g) (h : Convs f g) :
    Convs (fun n => mode (f n)) (mode g) := fun p =>
  (h p).mono fun n hn => by
    rw [← mode_sub]
    exact price_modes ((hf n).sub hg) hn

end Clock

/-! ## Linear operators on profiles -/

variable [Zoom] {i : Type} [Finite i]

theorem Clock.Periodic.lin {Y : MP i} (h : Periodic Y) (Λ : KC) (g : MF) :
    Periodic (lin Λ g Y) := by
  intro x t k hk
  dsimp only [Raw.lin]
  rw [h.freeze_add t hk]

theorem Clock.Periodic.divergence {F : MP i} (h : Periodic F) (g : MF) :
    Periodic (divergence g F) := by
  intro x t k hk
  dsimp only [Raw.divergence]
  rw [h.freeze_add t hk]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
