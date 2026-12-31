module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Transition kernels: playing a clock

For the argument on effective kernels of the transition waves. Compare
ADS bchirp (integration along rulings and transmission through edges),
dann (stationary-end packages) and F.C2 (phase labels of pencils).

This file sets up choosing the transition clock in a field of the
grammar language (`DSL.Sheet`). We use the whole joint torus of the
packet: `Tone`; its keys are named using `Wire`. A `Stop` picks out one
axis of the stack with these dimensions. We can focus on this clock
and look at the Fourier coefficients. We can also rotate some keys and
perform operations like taking a circle primitive on a mask.

One interface here is `Panel`, some useful stability conditions on
a space of fields, for just one color.

* Translation in any of its knot keys.
* On fields with no knot frequencies in that color (which in the
  application will mean purely mask or zero mode, there), mask
  operations: generator, circle primitive, and convolutions with
  limited bandwidth kernels, dilated by arbitrary amounts but
  centered at zero. **Not** arbitrary translations in the mask.

One reason for the limitation is that the mask profile may tightly
slot the knot/tick data; even the mask-only terms can carry hidden
oscillations from the same slot mechanism.

Also some Fourier tools:

* Spectral tests and operators in closed linear spaces.
* `Signal.rejoin`: split by frequency in a subset of keys (not
  necessarily all!), test a closed linear condition, and reassemble
  by joint liftability.
* Mask operations are Fourier multipliers, normal under common-width
  assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Head

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {α β ρ : Type} {ι : α → Type}

/-- Transition clock, also the space of frequencies. -/
abbrev Tone (m : Menu) := Clock (Fin (dim m))

/-- The transition clock within the stack of clocks. -/
structure Stop (m : Menu) (ι : α → Type) where
  note : α
  shape : ι note = Fin (dim m)

namespace Stop

variable (u : Stop m ι)

def index : ι u.note ≃ Fin (dim m) := Equiv.cast u.shape

def emit (ξ : Tone m) : Clock (ι u.note) := ξ ∘ u.index

/-- Reading out the clock. -/
def dialAt (θ : Clocks ι) : Tone m := θ u.note ∘ u.index.symm

variable [LinearOrder α]

/-- Setting the clock. -/
def set (θ : Clocks ι) (ξ : Tone m) : Clocks ι :=
  Function.update θ u.note (u.emit ξ)

/-- Direction along this clock. -/
def point (ξ : Tone m) : Clocks ι := u.set 0 ξ

def write {X : Type} (z : Clocks ι × X) (ξ : Tone m) : Clocks ι × X :=
  (u.set z.1 ξ, z.2)

section
variable {X B : Type} (f : β → Clocks ι × X → B)

/-- Focus on the clock in a sheet (or similar profile), freezing others. -/
def focus (b : β) (θ : Clocks ι) : Tone m × X → B :=
  fun p => f b (u.set θ p.1, p.2)

def line (b : β) (z : Clocks ι × X) (ξ : Tone m) : B :=
  f b (u.write z ξ)

/-- Periodicity on the clock. -/
def Loop : Prop := ∀ b z, PeriodicZ (u.line f b z)

/-- Rotate some keys. -/
def turn (ξ : Tone m) (g : β → Clocks ι × X → B) :
    β → Clocks ι × X → B := fun b z => g b (z.1 + u.point ξ, z.2)

end

section
variable {X B : Type} [AddCommGroup B] [Module K B]
  [Prices B] [Arcs B] [Cart B] [Module KC B]
variable (f : β → Clocks ι × X → B)

/-- Fourier coefficients. -/
def coeff (k : Tone m) (b : β) (z : Clocks ι × X) : B :=
  fourierCoeffZ (u.line f b z) k

/-- Spectral condition. -/
def Modes (P : Tone m → Prop) : Prop :=
  ∀ k, CartInt k → u.coeff f k ≠ 0 → P k

/-- Mean and oscillatory part. -/
def mean : β → Clocks ι × X → B := u.coeff f 0

def osc : β → Clocks ι × X → B := f - u.mean f

end

/-- Signals with bounded spectrum (jointly across sites). -/
structure Signal (f : Sheet β ι ρ) : Prop where
  good : Hull.Good f
  loop : u.Loop f
  grid : ∃ w, u.Modes f (Price w)

end Stop

/-! ## Operations of a single hue -/

def pin (h : Hue m) (p : Pin m) : Fin (dim m) :=
  dial m (.inl (h, p))

/-- Basis vector. -/
def key (h : Hue m) (p : Pin m) : Tone m :=
  Pi.single (pin h p) 1

/-- All keys of a collection of colors. -/
def rows (s : Set (Hue m)) : Set (Fin (dim m)) :=
  {k | ∃ h ∈ s, ∃ p, k = pin h p}

/-- Just knot keys. -/
def pegs (s : Set (Hue m)) : Set (Fin (dim m)) :=
  {k | ∃ h ∈ s, ∃ p i, k = pin h (.knot p i)}

/-- Keep only the indicated keys. -/
def strip (A : Set (Fin (dim m))) (ξ : Tone m) : Tone m :=
  A.indicator ξ

namespace Stop

variable [LinearOrder α] (u : Stop m ι)

/-- Projection on a frequency of some of the keys. -/
def tune (A : Set (Fin (dim m))) (q : Tone m) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => fourierCoeffZ (fun ξ => u.turn (strip A ξ) f b z) q

/-- Invariant under shifts along some keys. -/
def Skip (A : Set (Fin (dim m))) (f : Sheet β ι ρ) : Prop :=
  ∀ ξ, u.turn (strip A ξ) f = f

/-- Only the selected colors. (Thus no keys in the extra packet either.) -/
abbrev Uses (s : Set (Hue m)) (f : Sheet β ι ρ) : Prop :=
  u.Skip (rows s)ᶜ f

/-- Rotation on a mask clock. -/
def mask (h : Hue m) : Pulse.Action ι where
  freq := 0
  vel := u.point (key h .mask)

/-- Circle primitive on a mask clock. -/
def prim (h : Hue m) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => ∫ᶻ t : K in 0..1, ((t : KC) - 1/2) * (u.mask h).act t f b z

/-- No knot in a color (shift formulation). -/
abbrev Blank (h : Hue m) (f : Sheet β ι ρ) : Prop :=
  u.Skip (pegs {h}) f

/-- Mask operations (using a bandwidth `w` for convolutions). -/
inductive Knob (w : ℝ) (h : Hue m) : (Sheet β ι ρ → Sheet β ι ρ) → Prop
  | gen : Knob w h (u.mask h).gen
  | prim : Knob w h (u.prim h)
  | conv {ψ} (wide : UniformZ w ψ) (support : ∀ t, ψ t ≠ 0 → |t| < 2)
      (d : K) : Knob w h ((u.mask h).conv ψ d)

/-- Keys of one color. -/
structure Panel (w : ℝ) (h : Hue m) (V : Sheet β ι ρ → Prop) : Prop where
  knot {f} : V f → ∀ ξ, V (u.turn (strip (pegs {h}) ξ) f)
  mask {T} : u.Knob w h T → ∀ {f}, V f → u.Blank h f → V (T f)

/-! ## Setting, reading, rotating -/

@[simp] theorem set_note (θ) (ξ : Tone m) :
    u.set θ ξ u.note = u.emit ξ :=
  Function.update_self ..

theorem set_other (θ) (ξ : Tone m) {a} (ha : a ≠ u.note) :
    u.set θ ξ a = θ a :=
  Function.update_of_ne ha ..

@[simp] theorem set_set (θ) (ξ ψ : Tone m) :
    u.set (u.set θ ξ) ψ = u.set θ ψ := by
  simp only [set, Function.update_idem]

@[simp] theorem dialAt_set (θ) (ξ : Tone m) : u.dialAt (u.set θ ξ) = ξ := by
  funext i
  simp only [dialAt, Function.comp_apply, set_note, emit, Equiv.apply_symm_apply]

omit [LinearOrder α] in
@[simp] theorem emit_dialAt (θ) : u.emit (u.dialAt θ) = θ u.note := by
  funext i
  simp only [dialAt, emit, Function.comp_apply, Equiv.symm_apply_apply]

@[simp] theorem set_dialAt (θ) : u.set θ (u.dialAt θ) = θ := by
  simp only [set, emit_dialAt, Function.update_eq_self]

theorem set_add (θ φ) (ξ ψ) :
    u.set (θ + φ) (ξ + ψ) = u.set θ ξ + u.set φ ψ := by
  funext a
  by_cases ha : a = u.note
  · subst a
    rw [set_note, Pi.add_apply, set_note, set_note]
    rfl
  · rw [set_other _ _ _ ha, Pi.add_apply, Pi.add_apply, set_other _ _ _ ha,
      set_other _ _ _ ha]

theorem set_smul (k : K) (θ ξ) :
    u.set (k • θ) (k • ξ) = k • u.set θ ξ := by
  funext a
  by_cases ha : a = u.note
  · subst a
    rw [set_note, Pi.smul_apply, set_note]
    rfl
  · rw [set_other _ _ _ ha, Pi.smul_apply, Pi.smul_apply, set_other _ _ _ ha]

@[simp] theorem point_zero : u.point 0 = 0 := u.set_dialAt 0

theorem point_add (ξ ψ) : u.point (ξ + ψ) = u.point ξ + u.point ψ := by
  simpa only [point, add_zero] using u.set_add 0 0 ξ ψ

theorem point_smul (k : K) (ξ) : u.point (k • ξ) = k • u.point ξ := by
  simpa only [point, smul_zero] using u.set_smul k 0 ξ

theorem set_add_right (θ ξ ψ) : u.set θ (ξ + ψ) = u.set θ ξ + u.point ψ := by
  simpa only [point, add_zero] using u.set_add θ 0 ξ ψ

theorem add_point (θ ξ) : θ + u.point ξ = u.set θ (u.dialAt θ + ξ) := by
  rw [set_add_right, set_dialAt]

@[simp] theorem dialAt_add_point (θ ξ) :
    u.dialAt (θ + u.point ξ) = u.dialAt θ + ξ := by rw [add_point, dialAt_set]

section

variable {X B : Type} (f : β → Clocks ι × X → B)

@[simp] theorem write_write (z : Clocks ι × X) (ξ ψ) :
    u.write (u.write z ξ) ψ = u.write z ψ := by simp only [write, set_set]

@[simp] theorem write_dialAt (z : Clocks ι × X) :
    u.write z (u.dialAt z.1) = z := by rw [write, set_dialAt]

@[simp] theorem line_dialAt (b z) :
    u.line f b z (u.dialAt z.1) = f b z := by rw [line, write_dialAt]

@[simp] theorem line_write (b z ξ) : u.line f b (u.write z ξ) = u.line f b z := by
  funext ψ; simp only [line, write_write]

theorem turn_apply (ξ b z) : u.turn ξ f b z = u.line f b z (u.dialAt z.1 + ξ) := by
  rw [turn, add_point]; rfl

theorem line_turn (ξ b z) :
    u.line (u.turn ξ f) b z = fun ψ => u.line f b z (ψ + ξ) := by
  funext ψ
  simp only [line, turn, write, set_add_right]

@[simp] theorem turn_zero : u.turn 0 f = f := by
  funext b z; rw [turn, point_zero, add_zero]

theorem turn_turn (ξ ψ) : u.turn ξ (u.turn ψ f) = u.turn (ξ + ψ) f := by
  funext b z; simp only [turn, add_assoc, point_add]

theorem ext_line {f g : β → Clocks ι × X → B}
    (he : ∀ b z, u.line f b z = u.line g b z) : f = g := by
  funext b z; rw [← u.line_dialAt f, he, line_dialAt]

theorem loop_iff :
    u.Loop f ↔ ∀ ξ, CartInt ξ → u.turn ξ f = f := by
  constructor
  · intro h ξ hξ
    funext b z
    rw [turn_apply, h b z _ ξ hξ, line_dialAt]
  · intro h b z ψ ξ hξ
    have := u.line_turn f ξ b z
    rw [h _ hξ] at this
    exact (congrFun this ψ).symm

variable {u f}

theorem Loop.turn (hf : u.Loop f) (ξ) : u.Loop (u.turn ξ f) := by
  rw [loop_iff] at *
  intro ψ hψ
  rw [turn_turn, add_comm, ← turn_turn, hf ψ hψ]

theorem Loop.map {C : Type} (hf : u.Loop f) (g : B → C) :
    u.Loop (fun b z => g (f b z)) :=
  fun _ _ _ _ h => congrArg g (hf _ _ _ _ h)

theorem Loop.map₂ {C D : Type} (hf : u.Loop f) {g : β → Clocks ι × X → C}
    (hg : u.Loop g) (t : B → C → D) :
    u.Loop (fun b z => t (f b z) (g b z)) :=
  fun _ _ _ _ h => congrArg₂ t (hf _ _ _ _ h) (hg _ _ _ _ h)

end

section
variable {X B : Type} [AddCommGroup B] [Module K B]
  [Prices B] [Arcs B] [Cart B] [Module KC B]
variable (f g : β → Clocks ι × X → B)

theorem coeff_add (k) : u.coeff (f + g) k = u.coeff f k + u.coeff g k := by
  funext b z
  exact fourierCoeffZ_add (u.line f b z) (u.line g b z) k

theorem coeff_sub (k) : u.coeff (f - g) k = u.coeff f k - u.coeff g k := by
  funext b z
  exact fourierCoeffZ_sub (u.line f b z) (u.line g b z) k

theorem coeff_zero (k) : u.coeff (0 : β → Clocks ι × X → B) k = 0 := by
  funext b z
  exact fourierCoeffZ_zero k

theorem coeff_smul [IsScalarTower K KC B] (c : KC) (k) :
    u.coeff (c • f) k = c • u.coeff f k := by
  funext b z
  exact fourierCoeffZ_smul c (u.line f b z) k

@[simp] theorem coeff_write (k b z ξ) : u.coeff f k b (u.write z ξ) = u.coeff f k b z := by
  rw [coeff, line_write]
  rfl

theorem mean_apply (b z) : u.mean f b z = ∫ᶻ ξ, u.line f b z ξ ∂unitZ :=
  fourierCoeffZ_zero_index _

-- Mean agrees with stack. Use shape induction on i eq.

omit [Module KC B] in
private theorem mean_cast {i : Type} [Finite i] (h : i = Fin (dim m)) (F : Clock i → B) :
    (∫ᶻ ξ : Tone m, F (ξ ∘ Equiv.cast h) ∂unitZ) = ∫ᶻ ξ, F ξ ∂unitZ := by
  subst i
  rfl

theorem mean_clock [∀ a, Finite (ι a)] (b) :
    u.mean f b = Clocks.mean u.note (f b) := by
  funext z
  rw [mean_apply]
  exact mean_cast u.shape (fun t => Clocks.focus u.note (f b) z.1 (t, z.2))

end

end Stop

/-! ## Selecting keys -/

section

variable {A D : Set (Fin (dim m))} (ξ : Tone m) {i : Fin (dim m)}

theorem strip_of_mem (hi : i ∈ A) : strip A ξ i = ξ i :=
  Set.indicator_of_mem hi _

theorem strip_of_notMem (hi : i ∉ A) : strip A ξ i = 0 :=
  Set.indicator_of_notMem hi _

theorem strip_eq_zero : strip A ξ = 0 ↔ ∀ i ∈ A, ξ i = 0 := by
  constructor
  · intro h i hi
    rw [← strip_of_mem ξ hi, h]; rfl
  · intro h; funext i
    by_cases hi : i ∈ A
    · rw [strip_of_mem ξ hi]; exact h _ hi
    · exact strip_of_notMem ξ hi

theorem strip_strip_sub (h : A ⊆ D) : strip D (strip A ξ) = strip A ξ := by
  funext i
  by_cases hi : i ∈ D
  · exact strip_of_mem _ hi
  · rw [strip_of_notMem _ hi, strip_of_notMem _ (mt (@h i) hi)]

variable (A)

theorem strip_add (ξ ψ) : strip A (ξ + ψ) = strip A ξ + strip A ψ :=
  Set.indicator_add ..

@[simp] theorem strip_zero : strip A 0 = 0 := (strip_eq_zero _).mpr fun _ _ => rfl

theorem strip_price {p ξ} (h : Price p ξ) : Price p (strip A ξ) := by
  intro i
  by_cases hi : i ∈ A
  · rw [strip_of_mem _ hi]; exact h i
  · rw [strip_of_notMem _ hi]; exact .zero

theorem strip_cartInt {ξ} (h : CartInt ξ) : CartInt (strip A ξ) := by
  rw [cartInt_pi] at *
  intro i
  by_cases hi : i ∈ A
  · rw [strip_of_mem _ hi]; exact h i
  · rw [strip_of_notMem _ hi]; exact .zero

theorem waveZ_strip (ξ ψ) : waveZ ξ (strip A ψ) = waveZ (strip A ξ) ψ := by
  rw [waveZ, waveZ, pairZ_pi, pairZ_pi]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ A
  · rw [strip_of_mem _ hi, strip_of_mem _ hi]
  · rw [strip_of_notMem _ hi, strip_of_notMem _ hi, pairZ_zero_left, pairZ_zero_right]

end

namespace Stop

variable [LinearOrder α] (u : Stop m ι)

/-! ## Liftability -/

section

variable {X R : Type} [Reps X R] {s : Set X} {ξ : X → Tone m}

omit [LinearOrder α] in
theorem liftsOn_dialAt {θ} (h : LiftsOn θ s) :
    LiftsOn (fun x => u.dialAt (θ x)) s :=
  .pi fun _ => (h.apply _).apply _

theorem liftsOn_set {θ} (h : LiftsOn θ s) (hξ : LiftsOn ξ s) :
    LiftsOn (fun x => u.set (θ x) (ξ x)) s := by
  refine .pi fun a => ?_
  by_cases ha : a = u.note
  · subst a
    simp only [set_note]
    exact .pi fun i => hξ.apply _
  · simpa only [set_other _ _ _ ha] using h.apply a

theorem liftsOn_point (h : LiftsOn ξ s) : LiftsOn (fun x => u.point (ξ x)) s :=
  u.liftsOn_set (.const _) h

theorem liftsOn_write {Y S : Type} [Reps Y S] {z : X → Clocks ι × Y}
    (h : LiftsOn z s) (hξ : LiftsOn ξ s) :
    LiftsOn (fun x => u.write (z x) (ξ x)) s :=
  (u.liftsOn_set h.fst hξ).pair h.snd

omit [LinearOrder α] in
theorem liftsOn_strip (A) (h : LiftsOn ξ s) :
    LiftsOn (fun x => strip A (ξ x)) s := by
  refine .pi fun i => ?_
  by_cases hi : i ∈ A
  · simp only [strip_of_mem _ hi]
    exact h.apply i
  · simp only [strip_of_notMem _ hi]
    exact .const _

end

section
variable {f : Sheet β ι ρ}

theorem lifts_line (h : Hull.Good f) (b z) : Lifts (u.line f b z) :=
  (h b).comp (u.liftsOn_write (.const _) .id) (fun _ _ => trivial)

theorem good_turn (h : Hull.Good f) (ξ) : Hull.Good (u.turn ξ f) := fun b =>
  (h b).comp ((LiftsOn.id.fst.add (.const (u.point ξ))).pair LiftsOn.id.snd) (fun _ _ => trivial)

end

/-! ## Normal operations -/

section

variable [HullTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable (β ρ)

theorem normal_turn (ξ) :
    Hull.IsNormal (u.turn ξ : Sheet β ι ρ → _) :=
  Hull.normal_pull (fun b => b)
    (u := fun _ (z : Site ι ρ) => (z.1 + u.point ξ, z.2))
    (fun _ => .pair (.add LiftsOn.id.fst (.const _)) LiftsOn.id.snd)

variable [IntegrationTheory]

theorem normal_coeff (k) :
    Hull.IsNormal (fun f : Sheet β ι ρ => u.coeff f k) := by
  have h := Hull.normal_kernel unitZ (fun b : β => b)
    (k := fun _ _ ξ => waveZ (-k) ξ) (u := fun _ (z : Site ι ρ) ξ => u.write z ξ)
    (fun _ => .wave (.pairZ (.const _) LiftsOn.id.snd))
    (fun _ => u.liftsOn_write LiftsOn.id.fst LiftsOn.id.snd)
  unfold coeff
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact h

theorem normal_mean : Hull.IsNormal (u.mean : Sheet β ι ρ → _) :=
  u.normal_coeff β ρ 0

theorem normal_tune (A q) : Hull.IsNormal (u.tune A q : Sheet β ι ρ → _) := by
  have h := Hull.normal_kernel unitZ (fun b : β => b)
    (k := fun _ _ ξ => waveZ (-q) ξ)
    (u := fun _ (z : Site ι ρ) ξ => (z.1 + u.point (strip A ξ), z.2))
    (fun _ => .wave (.pairZ (.const _) LiftsOn.id.snd))
    (fun _ => .pair (.add LiftsOn.id.fst.fst
      (u.liftsOn_point (liftsOn_strip _ LiftsOn.id.snd))) LiftsOn.id.fst.snd)
  unfold tune
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact h

end

/-! ## Spectral facts -/

section
variable [FourierTheory] {f g : Sheet β ι ρ}

theorem ext_coeff (hf : Hull.Good f) (pf : u.Loop f)
    (hg : Hull.Good g) (pg : u.Loop g)
    (e : ∀ k, CartInt k → u.coeff f k = u.coeff g k) : f = g :=
  u.ext_line fun b z =>
    fourierCoeffZ_inj (u.lifts_line hf ..) (pf b z)
      (u.lifts_line hg ..) (pg b z) fun k hk =>
        congrFun (congrFun (e k hk) b) z

theorem Signal.ext {u : Stop m ι} (hf : u.Signal f) (hg : u.Signal g)
    (e : ∀ k, CartInt k → u.coeff f k = u.coeff g k) : f = g :=
  u.ext_coeff hf.good hf.loop hg.good hg.loop e

theorem coeff_turn (hf : Hull.Good f) (pf : u.Loop f)
    (ξ) {k} (hk : CartInt k) :
    u.coeff (u.turn ξ f) k = waveZ k ξ • u.coeff f k := by
  funext b z
  rw [coeff, line_turn]
  exact fourierCoeffZ_translate (u.lifts_line hf ..) (pf b z) _ hk

theorem tuned_iff
    (hf : Hull.Good f) (pf : u.Loop f) (A) (q : Tone m) :
    u.Modes f (fun k => strip A k = q) ↔
      ∀ ξ, u.turn (strip A ξ) f = waveZ q ξ • f := by
  constructor
  · intro h ξ
    apply u.ext_coeff (g := waveZ q ξ • f) (u.good_turn hf _) (pf.turn _)
      (fun b => LiftsOn.mul (.const (waveZ q ξ)) (hf b)) (pf.map (waveZ q ξ • ·))
    intro k hk
    rw [u.coeff_turn hf pf _ hk, waveZ_strip, coeff_smul]
    by_cases he : u.coeff f k = 0
    · rw [he, smul_zero, smul_zero]
    · rw [h k hk he]
  · intro h k hk he
    by_contra hn
    obtain ⟨ξ, hξ⟩ := exists_waveZ_neg_one (sub_ne_zero.mpr hn)
    have e := u.coeff_turn hf pf (strip A ξ) hk
    rw [h ξ, coeff_smul, waveZ_strip] at e
    rw [waveZ_sub_left, smul_left_injective KC he e, div_self (waveZ_ne_zero _ _)] at hξ
    exact (by norm_num : (1 : KC) ≠ -1) hξ

theorem skip_iff
    (hf : Hull.Good f) (pf : u.Loop f) (A) :
    u.Skip A f ↔ u.Modes f (fun k => strip A k = 0) := by
  simpa only [Skip, waveZ_zero_left, one_smul] using (u.tuned_iff hf pf A 0).symm

end

section
variable (A : Set (Fin (dim m))) (q : Tone m)
variable (f : Sheet β ι ρ)

theorem tune_eq : u.tune A q f =
    Hull.bary unitZ (fun ξ => waveZ (-q) ξ • u.turn (strip A ξ) f) := by
  funext b z
  exact fourierCoeffZ_apply _ _

theorem turn_tune (ξ) :
    u.turn ξ (u.tune A q f) = u.tune A q (u.turn ξ f) := by
  funext b z
  simp only [turn, tune, add_assoc, add_comm (u.point ξ)]

variable {f}

theorem Loop.tune {u : Stop m ι} (p : u.Loop f) :
    u.Loop (u.tune A q f) := by
  rw [loop_iff] at *
  intro ξ hξ
  rw [turn_tune, p ξ hξ]

private theorem joint_tune (hf : Hull.Good f) :
    Hull.Joint unitZ (fun ξ => waveZ (-q) ξ • u.turn (strip A ξ) f) := by
  intro b
  exact .mul (.wave (.pairZ (.const _) LiftsOn.id.fst))
    ((hf b).comp (.pair (.add LiftsOn.id.snd.fst
      (u.liftsOn_point (liftsOn_strip _ LiftsOn.id.fst))) LiftsOn.id.snd.snd)
      (fun _ _ => trivial))

theorem mem_tune [IntegrationTheory] {V : Sheet β ι ρ → Prop} (s : Hull.Stable V)
    (h : ∀ ξ, V (u.turn (strip A ξ) f)) :
    V (u.tune A q f) := by
  have := h 0
  rw [strip_zero, turn_zero] at this
  rw [tune_eq]
  exact s.integral (u.joint_tune A q (s.good this)) (fun _ _ => s.smul _ (h _))

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [IntegrationTheory] [FourierTheory] [HullTheory]
variable {q}

theorem coeff_tune (hf : Hull.Good f) (pf : u.Loop f)
    (hq : CartInt q) {k} (hk : CartInt k) :
    u.coeff (u.tune A q f) k =
      if q = strip A k then u.coeff f k else 0 := by
  have ht := (u.normal_tune β ρ A q).good hf
  rw [tune_eq] at ht ⊢
  rw [((u.normal_coeff β ρ k).map_bary (u.joint_tune A q hf)
    (fun _ _ => Hull.stable_good.smul _ (u.good_turn hf _)) ht).2]
  simp only [coeff_smul, u.coeff_turn hf pf _ hk, waveZ_strip]
  funext b z
  have e := fourierCoeffZ_waveZ_smul (u.coeff f k b z) (strip_cartInt A hk) hq
  rw [fourierCoeffZ_apply] at e
  split
  · next h => rw [ite_eq_left h] at e; exact e
  · next h => rw [ite_eq_right h] at e; exact e

variable {u}

theorem modes_tune (hf : Hull.Good f) (pf : u.Loop f) (hq : CartInt q) :
    u.Modes (u.tune A q f) (fun k => q = strip A k ∧ u.coeff f k ≠ 0) := by
  intro k hk he
  rw [u.coeff_tune A hf pf hq hk] at he
  split at he
  · exact ⟨by assumption, he⟩
  · exact absurd rfl he

theorem Signal.tune (hf : u.Signal f) (hq : CartInt q) :
    u.Signal (u.tune A q f) where
  good := (u.normal_tune β ρ A q).good hf.good
  loop := hf.loop.tune A q
  grid := by
    obtain ⟨w, hw⟩ := hf.grid
    exact ⟨w, fun k hk he => hw k hk (modes_tune A hf.good hf.loop hq k hk he).2⟩

theorem skip_tune (hf : Hull.Good f) (pf : u.Loop f) : u.Skip A (u.tune A 0 f) :=
  (u.skip_iff ((u.normal_tune β ρ A 0).good hf) (pf.tune A 0) A).mpr
    fun k hk he => (modes_tune A hf pf .zero k hk he).1.symm

variable {A}

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [IntegrationTheory] [HullTheory] in
theorem Skip.tune (h : u.Skip A f) : u.tune A 0 f = f := by
  funext b z
  simp only [Stop.tune, h _]
  rw [fourierCoeffZ_const _ .zero, ite_eq_left rfl]

end

section
variable {u} [FourierTheory] {f : Sheet β ι ρ}

theorem exists_coeff (hf : Hull.Good f) (pf : u.Loop f) (hn : f ≠ 0) :
    ∃ k, CartInt k ∧ u.coeff f k ≠ 0 := by
  by_contra! he
  exact hn (u.ext_coeff hf pf (fun _ => .const _) (fun _ _ _ _ _ => rfl)
    (fun k hk => (he k hk).trans (u.coeff_zero _).symm))

theorem lifts_tune (u : Stop m ι) (hf : Hull.Good f) (A b) :
    Lifts (fun p : Tone m × Site ι ρ => u.tune A p.1 f b p.2) := by
  unfold tune
  refine liftsOn_fourierCoeffZ
    (f := fun (p : Tone m × Site ι ρ) ξ => u.turn (strip A ξ) f b p.2)
    ?_ LiftsOn.id.fst
  exact (hf b).comp (.pair (.add LiftsOn.id.fst.snd.fst
    (u.liftsOn_point (liftsOn_strip _ LiftsOn.id.snd))) LiftsOn.id.fst.snd.snd)
    (fun _ _ => trivial)

variable [IntegrationTheory] [HullTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

/-- Join back, testing any closed linear condition. -/
theorem Signal.rejoin (hf : u.Signal f) (A : Set (Fin (dim m)))
    {V : Sheet β ι ρ → Prop} (s : Hull.Stable V)
    (h : ∀ q, CartInt q → V (u.tune A q f)) : V f := by
  obtain ⟨w,hw⟩ := hf.grid
  have cap (q) (hq : CartInt q) (hne : u.tune A q f ≠ 0) : Price w q := by
    have hs := hf.tune A hq
    obtain ⟨k,hk,hk'⟩ := exists_coeff hs.good hs.loop hne
    obtain ⟨rfl,hn⟩ := modes_tune A hf.good hf.loop hq k hk hk'
    exact strip_price A (hw k hk hn)
  let d : Tone m := fun _ => mon (w - 1)
  suffices Hull.bary (gridBoxZ (-d) d) (fun q => u.tune A q f) = f by
    exact this ▸ s.integral
      (fun b => (u.lifts_tune hf.good A b).mono (Set.subset_univ _))
      (fun q hq => h q (mem_gridBoxZ_set.mp hq).1)
  funext b z
  let g := fun ξ => u.turn (strip A ξ) f b z
  change (∫ᶻ q, fourierCoeffZ g q ∂gridBoxZ (-d) d) = _
  have hl : Lifts g :=
    (hf.good b).comp (.pair (.add (.const _) (u.liftsOn_point (liftsOn_strip _ .id)))
      (.const _)) (fun _ _ => trivial)
  have hp : PeriodicZ g := by
    intro x y hy
    unfold g
    rw [strip_add, ← turn_turn, (u.loop_iff _).mp hf.loop _ (strip_cartInt A hy)]
  have hb (q) (hq : CartInt q) (hn : fourierCoeffZ g q ≠ 0) : Price w q :=
    cap q hq (fun he => hn (congrFun (congrFun he b) z))
  rw [← gridZ_eq_gridBoxZ, ← synthZ_zero_index,
    synthZ_fourierCoeffZ hl hp ⟨w, hb⟩]
  · unfold g
    rw [strip_zero, turn_zero]
  · exact (lifts_fourierCoeffZ hl).mono (Set.subset_univ _)
  · intro q hq hn
    have hd (i) := abs_le.mp (((hb q hq hn i).high (sub_lt_self _ one_pos)).abs_lt_mon.le)
    rw [mem_gridBoxZ_set, Cart.le_pi, Cart.le_pi]
    exact ⟨hq, fun i _ => (hd i).1, fun i _ => (hd i).2⟩

end

/-! ## Knobs -/

omit [Request] [Design] [Forecast] [E.Size] in
theorem integral_mul {I : Type} (μ : MeasureZ I) (f : I → KC) (z : KC) :
    (∫ᶻ x, f x * z ∂μ) = (∫ᶻ x, f x ∂μ) * z :=
  (map_integralZ μ f (LinearMap.mulRight K z)).symm

theorem mask_act (f : Sheet β ι ρ) (h t) :
    (u.mask h).act t f = u.turn (t • key h .mask) f := by
  funext b z
  rw [Pulse.Action.act, Pulse.Action.shift, turn, point_smul]
  simp only [mask, zero_mul, KC.wave_zero, one_mul]

theorem along (f : Sheet β ι ρ) (ξ : Tone m) (t : K) (b z) :
    f b (z + t • ((u.point ξ, 0) : Site ι ρ)) = u.turn (t • ξ) f b z := by
  cases z
  rw [turn, point_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

/-- Generator as a derivative on the site. -/
theorem mask_gen (f : Sheet β ι ρ) (h b z) :
    (u.mask h).gen f b z = difZ (f b) z (u.point (key h .mask), 0) := by
  rw [Pulse.Action.gen, ← difZ_line (x := z)]
  simp only [mask_act, along]

namespace Knob

variable {u} {w : ℝ} {h : Hue m} {T : Sheet β ι ρ → Sheet β ι ρ}
variable {f g : Sheet β ι ρ} {b b' : β} {z z' : Site ι ρ}

/-- Depends only on the circle profile. -/
theorem congr (k : u.Knob w h T)
    (e : ∀ t : K, u.turn (t • key h .mask) f b z = u.turn (t • key h .mask) g b' z') :
    T f b z = T g b' z' := by
  cases k <;> simp only [Pulse.Action.gen, Stop.prim, Pulse.Action.conv, mask_act, e]

theorem factor [ArcTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    (k : u.Knob w h T) (hg : HolAt (g b') z') (c : KC)
    (e : ∀ t : K, u.turn (t • key h .mask) f b z = u.turn (t • key h .mask) g b' z' * c) :
    T f b z = T g b' z' * c := by
  cases k
  · rw [mask_gen, mask_gen]
    have h0 := hasDifZ_line_iff.mpr (hg.hasDifZ (u.point (key h .mask), 0))
    simp only [along] at h0
    rw [← difZ_line (x := z)]
    simp only [along, e]
    exact (h0.linear (LinearMap.mulRight K c)).difZ
  · simp only [Stop.prim, mask_act, e, ← mul_assoc]
    exact integral_mul ..
  · simp only [Pulse.Action.conv, mask_act, e, ← mul_assoc]
    exact integral_mul ..

theorem turn (k : u.Knob w h T) (ξ) (f) : u.turn ξ (T f) = T (u.turn ξ f) := by
  funext b z
  refine k.congr ?_
  intro t
  exact congrFun (congrFun (show u.turn ξ (u.turn (t • key h .mask) f) =
      u.turn (t • key h .mask) (u.turn ξ f) by rw [turn_turn, turn_turn, add_comm]) b) z

theorem loop (k : u.Knob w h T) (p : u.Loop f) : u.Loop (T f) := by
  rw [loop_iff] at *
  intro ξ hξ
  rw [k.turn, p ξ hξ]

end Knob

omit [LinearOrder α] in
theorem pairZ_key (k : Tone m) (h p) : pairZ k (key h p) = k (pin h p) := by
  simp [pairZ_pi, pairZ_k, key, Pi.single_apply]

/-! ### Uniformity; integral operations -/

/-- Uniform width on a sheet. -/
abbrev Wide (r : ℝ) (f : Sheet β ι ρ) : Prop := ∀ b, UniformZ r (f b)

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {r : ℝ} {f : Sheet β ι ρ}

omit [Finite ρ] in
theorem wide_turn (hw : Wide r f) (ξ) : Wide r (u.turn ξ f) := by
  have hf : Hull.Good f := fun b => (hw b).lifts
  intro b
  refine ⟨u.good_turn hf ξ b, fun z g hg hd => ?_⟩
  refine (hw b).hol (z.1 + u.point ξ, z.2) ((hg.fst.add (.const _)).pair hg.snd)
    (fun t ht => ?_)
  change High r (((g t).1 + _, (g t).2) - _)
  rw [Prod.mk_sub_mk, add_sub_add_right_eq_sub]
  exact hd ht

theorem wide_tune [IntegrationTheory] [HullTheory] (hw : Wide r f) (A q) :
    Wide r (u.tune A q f) :=
  u.mem_tune A q (Hull.stable_uniform r) (fun _ => u.wide_turn hw _)

variable (h : Hue m)

@[no_expose] private def wheel (μ : MeasureZ K) (ψ : K → KC) (d : K)
    (f : Sheet β ι ρ) : Sheet β ι ρ :=
  Hull.bary μ (fun t => ψ t • u.turn ((d * t) • key h .mask) f)

section Wheel
variable (μ : MeasureZ K) {ψ : K → KC} (d : K)

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
private theorem joint_wheel (hf : Hull.Good f) (hψ : Lifts ψ) :
    Hull.Joint μ (fun t => ψ t • u.turn ((d * t) • key h .mask) f) := by
  intro b
  exact .mul (hψ.comp LiftsOn.id.fst (fun _ _ => trivial))
    ((hf b).comp (.pair (.add LiftsOn.id.snd.fst
      (u.liftsOn_point (.smul (.mul (.const _) LiftsOn.id.fst) (.const _)))) LiftsOn.id.snd.snd)
      (fun _ _ => trivial))

variable [HullTheory] [μ.Finite]

private theorem normal_wheel (hψ : Lifts ψ) :
    Hull.IsNormal (u.wheel h μ ψ d : Sheet β ι ρ → _) :=
  Hull.normal_kernel μ (fun b => b)
    (k := fun _ _ t => ψ t)
    (u := fun _ (z : Site ι ρ) t => (z.1 + u.point ((d * t) • key h .mask), z.2))
    (fun _ => hψ.comp LiftsOn.id.snd (fun _ _ => trivial))
    (fun _ => .pair (.add LiftsOn.id.fst.fst
      (u.liftsOn_point (.smul (.mul (.const _) LiftsOn.id.snd) (.const _)))) LiftsOn.id.fst.snd)

private theorem wide_wheel (hψ : Lifts ψ) (hw : Wide r f) :
    Wide r (u.wheel h μ ψ d f) :=
  (Hull.stable_uniform r).integral
    (u.joint_wheel h μ d ((Hull.stable_uniform r).good hw) hψ)
    (fun _ _ => (Hull.stable_uniform r).smul _ (u.wide_turn hw _))

private theorem coeff_wheel [FourierTheory] [IntegrationTheory]
    (hψ : Lifts ψ) (hf : Hull.Good f) (pf : u.Loop f)
    {k} (hk : CartInt k) :
    u.coeff (u.wheel h μ ψ d f) k =
      (∫ᶻ t, ψ t * KC.wave ((d * t) * k (pin h .mask)) ∂μ) • u.coeff f k := by
  have joint := u.joint_wheel h μ d hf hψ
  have good := (u.normal_wheel h μ d hψ).good hf
  rw [wheel, ((u.normal_coeff β ρ k).map_bary joint
    (fun _ _ => Hull.stable_good.smul _ (u.good_turn hf _)) good).2]
  simp only [coeff_smul, u.coeff_turn hf pf _ hk, waveZ, pairZ_smul_right, pairZ_key,
    ← mul_smul]
  funext b z
  exact integral_mul μ _ _

end Wheel

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
private theorem prim_eq :
    u.prim h = (u.wheel h (boxZ 0 1) (fun t => t - 1/2) 1 : Sheet β ι ρ → _) := by
  funext f b z
  simp only [prim, mask_act, wheel, Hull.bary, one_mul]
  rfl

omit [Request] [Design] [Forecast] [E.Size] in
private theorem lifts_saw : Lifts (fun t : K => (t : KC) - 1/2) :=
  .sub (.ofK .id) (.const _)

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
private theorem conv_eq [IntegrationTheory] {ψ : K → KC}
    (hψ : Lifts ψ) (hs : ∀ t, ψ t ≠ 0 → |t| < 2) (d : K) (hf : Hull.Good f) :
    (u.mask h).conv ψ d f = u.wheel h (boxZ (-2) 2) ψ d f := by
  funext b z
  simp only [Pulse.Action.conv, mask_act]
  exact volumeZ_eq_boxZ
    (.mul hψ ((hf b).comp (.pair (.add (.const _) (u.liftsOn_point
      (.smul (.mul (.const _) .id) (.const _)))) (.const _)) (fun _ _ => trivial)))
    (show Cart.LE (-2 : K) 2 from fun _ => (show (-2 : K) ≤ 2 from by norm_num))
    (fun t ht => by
      rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
      exact abs_le.mp (hs t (left_ne_zero_of_mul ht)).le)

namespace Knob
variable [HullTheory] [IntegrationTheory]
variable {u h} {w : ℝ} {T : Sheet β ι ρ → Sheet β ι ρ}

theorem normal (k : u.Knob w h T) (r : ℝ) : Hull.NormalOn (Wide r) T := by
  have s : Hull.Stable (Wide r : Sheet β ι ρ → Prop) := Hull.stable_uniform r
  cases k with
  | gen =>
      refine (s.normalOn_difZ (u.point (key h .mask), 0) (w := r) (fun _ p => p)).congr ?_
      intro _ _; funext b z; rw [mask_gen]
  | prim =>
      rw [prim_eq]
      exact (u.normal_wheel h _ _ lifts_saw).mono (fun _ => s.good)
  | conv wide support d =>
      refine Hull.NormalOn.congr ((u.normal_wheel h (boxZ (-2) 2) d wide.lifts).mono
        (fun _ => s.good)) ?_
      exact fun _ p => (u.conv_eq h wide.lifts support d (s.good p)).symm

theorem wide [ArcTheory] (k : u.Knob w h T) (hw : Wide r f) : Wide r (T f) := by
  have hg := (k.normal r).good hw
  cases k with
  | gen =>
      intro b
      refine ⟨hg b, fun z => ?_⟩
      rw [funext (u.mask_gen f h b)]
      exact ((hw b).hol z).hol_difZ_const (.disc _ _) _
  | prim =>
      rw [prim_eq]
      exact u.wide_wheel h _ _ lifts_saw hw
  | conv wide support d =>
      rw [u.conv_eq h wide.lifts support d ((Hull.stable_uniform r).good hw)]
      exact u.wide_wheel h _ _ wide.lifts hw

end Knob

/-! ### Symbols -/

section
variable [FourierTheory]

theorem coeff_gen [ArcTheory] (hf : Hull.Good f) (pf : u.Loop f)
    (hol : ∀ b z, HolAt (f b) z)
    (good : Hull.Good ((u.mask h).gen f)) {k} (hk : CartInt k) :
    u.coeff ((u.mask h).gen f) k =
      (KC.I * 2 * K.pi * (k (pin h .mask) : KC)) • u.coeff f k := by
  funext b z
  have diff (ξ) : HasDifZ (u.line f b z) ξ (key h .mask)
      (u.line ((u.mask h).gen f) b z ξ) := by
    rw [line, mask_gen]
    refine ((hol b (u.write z ξ)).hasDifZ _).congr_line (Filter.Eventually.of_forall ?_)
    intro t
    rw [u.along f]
    exact congrFun (u.line_turn f _ b z) ξ
  have e := fourierCoeffZ_of_hasDifZ (u.lifts_line hf ..) (pf b z)
    (u.lifts_line good ..) diff hk
  rw [coeff, e, pairZ_key, KC.ofK_mul, KC.ofK_mul, KC.ofK_ofNat,
    ← mul_assoc, ← mul_assoc]
  rfl

variable [IntegrationTheory] [HullTheory]

omit [Request] [Design] [Forecast] [E.Size] [IntegrationTheory] [HullTheory] in
private theorem saw_wave [ChirpPair.CloudTheory] {n : K} (hn : CartInt n) :
    (∫ᶻ t : K in 0..1, ((t : KC) - 1/2) * KC.wave (t * n)) =
      (KC.I * 2 * K.pi * n)⁻¹ := by
  let I := ∫ᶻ t : K in 0..1, ((t : KC) - 1/2) * waveZ n t
  have h (θ) : ChirpPair.circlePrimitive (waveZ n) θ = I • waveZ n θ := by
    simp only [ChirpPair.circlePrimitive, add_comm θ, waveZ_add_right, ← mul_assoc]
    exact integral_mul ..
  have e := ChirpPair.CloudTheory.coeff_circle
    (.wave (.pairZ (.const n) .id)) (periodicZ_waveZ hn) (cartInt_k.mp hn)
  change fourierCoeffZ (ChirpPair.circlePrimitive (waveZ n)) n =
    _ * fourierCoeffZ (waveZ n) n at e
  rw [funext h, fourierCoeffZ_smul, fourierCoeffZ_waveZ hn hn, ite_eq_left rfl,
    smul_eq_mul, mul_one, mul_one] at e
  simpa only [I, waveZ, pairZ_k, mul_comm n] using e

theorem coeff_prim [ChirpPair.CloudTheory] (hf : Hull.Good f) (pf : u.Loop f)
    {k} (hk : CartInt k) :
    u.coeff (u.prim h f) k =
      ((KC.I * 2 * K.pi * k (pin h .mask))⁻¹ : KC) • u.coeff f k := by
  rw [prim_eq, u.coeff_wheel h _ _ lifts_saw hf pf hk]
  simp only [one_mul, saw_wave (cartInt_pi.mp hk _)]

variable [ArcTheory] [ChirpPair.CloudTheory]

/-- A scalar Fourier multiplier depending on the mask harmonic alone. -/
theorem Knob.multiplier {u : Stop m ι} {w h} {T : Sheet β ι ρ → Sheet β ι ρ}
    (a : u.Knob w h T) :
    ∃ c : K → KC, ∀ (g : Sheet β ι ρ), Hull.Good g → u.Loop g →
      (∀ b z, HolAt (g b) z) → Hull.Good (T g) → ∀ k, CartInt k →
        u.coeff (T g) k = c (k (pin h .mask)) • u.coeff g k := by
  cases a with
  | gen =>
      exact ⟨fun n => KC.I * 2 * K.pi * n, fun _ hf pf h0 good _ hk =>
        u.coeff_gen h hf pf h0 good hk⟩
  | prim =>
      exact ⟨fun n => (KC.I * 2 * K.pi * n)⁻¹, fun _ hf pf _ _ _ hk =>
        u.coeff_prim h hf pf hk⟩
  | @conv ψ wide support d =>
      refine ⟨fun n => ∫ᶻ t : K in (-2)..2, ψ t * KC.wave (d * t * n), ?_⟩
      intro g hf pf _ _ k hk
      rw [u.conv_eq h wide.lifts support d hf]
      exact u.coeff_wheel h _ _ wide.lifts hf pf hk

end

/-! ## Differentiation in spacetime -/

theorem coeff_dx [ArcTheory] [IntegrationTheory] (hf : Hull.Good f)
    (hol : ∀ b z, HolAt (f b) z)
    (i) (hd : Hull.Good (f.dx i)) (k) :
    u.coeff (f.dx i) k = Sheet.dx i (u.coeff f k) := by
  funext b z
  let v : K4 := Pi.single i 1
  let s (t : K) : Site ι ρ := (z.1, z.2.1, z.2.2 + t • v)
  let g (a : Sheet β ι ρ) (t : K) (ξ : Tone m) :=
    waveZ (-k) ξ * a b (u.write (s t) ξ)
  have hl (a) (ha : Hull.Good a) :
      LiftsOn (Function.uncurry (g a)) (Set.univ ×ˢ unitZ.set) :=
    .mul (.wave (.pairZ (.const _) LiftsOn.id.snd))
      ((ha b).comp (u.liftsOn_write
        (.pair (.const _) (.pair (.const _) (.add (.const _) (.smul LiftsOn.id.fst (.const _)))))
        LiftsOn.id.snd) (fun _ _ => trivial))
  have step (t ξ) : HasDifZ (fun r => f b (u.write (s r) ξ)) t 1
      (f.dx i b (u.write (s t) ξ)) := by
    let y := u.write (s t) ξ
    have hy := (hol b y).hasDifZ (0, 0, v)
    have hx : HasDifZ (fun x => f b (y.1, y.2.1, x)) y.2.2 v (difZ (f b) y (0, 0, v)) :=
      hy.congr_line (Filter.Eventually.of_forall (fun _ => by simp [y, s, write]))
    rw [Sheet.dx, hx.difZ]
    exact hx.congr_line (Filter.Eventually.of_forall (fun _ => by
      simp [write, y, s, add_smul, add_assoc]))
  have e : HasDifZ (fun t => u.coeff f k b (s t)) 0 1 (u.coeff (f.dx i) k b (s 0)) := by
    simp only [coeff, fourierCoeffZ_apply]
    change HasDifZ (fun t => ∫ᶻ ξ, g f t ξ ∂unitZ) 0 1 (∫ᶻ ξ, g (f.dx i) 0 ξ ∂unitZ)
    exact hasDifZ_integralZ (f := g f) (g := g (f.dx i)) (.univ) (hl f hf) (hl _ hd)
      (fun t _ ξ _ => (step t ξ).linear (LinearMap.mulLeft K (waveZ (-k) ξ)))
  rw [show s 0 = z by simp [s]] at e
  symm
  exact (hasDifZ_line_iff (f := fun x => u.coeff f k b (z.1,z.2.1,x))
    (x := z.2.2) (v := v)).mp e |>.difZ

end Stop

/-! ## Zero frequency and sparsity -/

namespace Stop

variable [LinearOrder α] (u : Stop m ι)

theorem mean_add (f g : Sheet β ι ρ) : u.mean (f + g) = u.mean f + u.mean g :=
  u.coeff_add ..

theorem mean_sub (f g : Sheet β ι ρ) : u.mean (f - g) = u.mean f - u.mean g :=
  u.coeff_sub ..

theorem mean_zero : u.mean (0 : Sheet β ι ρ) = 0 :=
  u.coeff_zero _

/-- Independent of the clock. -/
def Still (f : Sheet β ι ρ) : Prop := ∀ ξ, u.turn ξ f = f

theorem still_coeff (f : Sheet β ι ρ) (k) : u.Still (u.coeff f k) := by
  intro ξ
  funext b z
  rw [turn_apply, line, coeff_write]

theorem still_mean (f : Sheet β ι ρ) : u.Still (u.mean f) :=
  u.still_coeff f 0

section

variable {u} {f g : Sheet β ι ρ}

theorem Still.loop (h : u.Still f) : u.Loop f :=
  (u.loop_iff f).mpr fun _ _ => h _

theorem Still.line (h : u.Still f) (b z ξ) : u.line f b z ξ = f b z := by
  have := u.turn_apply f (ξ - u.dialAt z.1) b z
  rw [h, add_sub_cancel] at this
  exact this.symm

theorem Still.mean (h : u.Still f) : u.mean f = f := by
  funext b z
  simp only [mean_apply, h.line]
  exact unitZ_const _

theorem Still.skip (h : u.Still f) (A) : u.Skip A f :=
  fun _ => h _

theorem Still.coeff_mul (h : u.Still g) (f : Sheet β ι ρ) (k) :
    u.coeff (f * g) k = u.coeff f k * g := by
  funext b z
  simp only [coeff, fourierCoeffZ_apply, Pi.mul_apply, Stop.line, smul_eq_mul]
  have e (ξ) : g b (u.write z ξ) = g b z := h.line ..
  simp only [e, ← mul_assoc]
  exact integral_mul ..

theorem Still.right (h : u.Still g) (f : Sheet β ι ρ) :
    u.mean (f * g) = u.mean f * g := h.coeff_mul f 0

variable (u)

theorem still_iff : u.Still f ↔ ∀ b, Clocks.Skip u.note (f b) := by
  constructor
  · intro h b θ t x
    have := h.line b (θ, x) (t ∘ u.index.symm)
    simpa only [line, write, set, emit, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using this
  · intro h ξ
    funext b z
    rw [turn_apply]
    exact h b _ _ _

@[simp] theorem mean_mean (f : Sheet β ι ρ) : u.mean (u.mean f) = u.mean f :=
  (u.still_mean f).mean

theorem mean_add_osc (f : Sheet β ι ρ) : u.mean f + u.osc f = f :=
  add_sub_cancel ..

@[simp] theorem mean_osc (f : Sheet β ι ρ) : u.mean (u.osc f) = 0 := by
  rw [osc, mean_sub, mean_mean, sub_self]

end

section

open Hull
variable [HullTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {V : Sheet β ι ρ → Prop}

theorem stable_skip (s : Stable V) (A) :
    Stable (fun f => V f ∧ u.Skip A f) := by
  unfold Skip
  exact s.forall_of_and (fun ξ => s.comap_eq
    ((u.normal_turn β ρ (strip A ξ)).on s) (isNormal_id.on s))

theorem stable_loop (s : Stable V) :
    Stable (fun f => V f ∧ u.Loop f) := by
  simp only [loop_iff]
  exact s.forall_of_and (fun ξ => s.forall_of_and (fun _ =>
    s.comap_eq ((u.normal_turn β ρ ξ).on s) (isNormal_id.on s)))

variable [IntegrationTheory]

theorem stable_modes (s : Stable V) (P) :
    Stable (fun f => V f ∧ u.Modes f P) := by
  have key : Stable (fun f => V f ∧ ∀ k, CartInt k → ¬ P k → u.coeff f k = 0) :=
    s.forall_of_and (fun k => s.forall_of_and (fun _ => s.forall_of_and (fun _ =>
      s.comap stable_eq_zero ((u.normal_coeff β ρ k).on s))))
  exact key.congr (fun _ => and_congr_right (fun _ =>
    forall_congr' (fun _ => forall_congr' (fun _ => not_imp_comm))))

theorem normal_osc : IsNormal (u.osc : Sheet β ι ρ → _) :=
  isNormal_id.sub (u.normal_mean β ρ)

end

namespace Skip

variable {u} {f g : Sheet β ι ρ} {A D : Set (Fin (dim m))}

theorem inv (h : u.Skip A f) {ξ} (hξ : ∀ i ∉ A, ξ i = 0) :
    u.turn ξ f = f := by
  have e : strip A ξ = ξ := by
    funext i
    by_cases hi : i ∈ A
    · exact strip_of_mem _ hi
    · rw [strip_of_notMem _ hi, hξ i hi]
  exact e ▸ h ξ

theorem mono (h : u.Skip A f) (hD : D ⊆ A) : u.Skip D f :=
  fun _ => h.inv (fun _ hi => strip_of_notMem _ (fun hd => hi (hD hd)))

theorem turn (h : u.Skip A f) (ξ) : u.Skip A (u.turn ξ f) := by
  intro ψ
  rw [turn_turn, add_comm, ← turn_turn, h]

theorem map₂ (hf : u.Skip A f) (hg : u.Skip A g) (t : KC → KC → KC) :
    u.Skip A (fun b z => t (f b z) (g b z)) := by
  intro ξ
  change (fun b z => t (u.turn (strip A ξ) f b z) (u.turn (strip A ξ) g b z)) = _
  rw [hf, hg]

theorem mul (hf : u.Skip A f) (hg : u.Skip A g) : u.Skip A (f * g) :=
  hf.map₂ hg (· * ·)

theorem sub (hf : u.Skip A f) (hg : u.Skip A g) : u.Skip A (f - g) :=
  hf.map₂ hg (· - ·)

theorem dx (hf : u.Skip A f) (i) : u.Skip A (f.dx i) := by
  intro ξ
  change Sheet.dx i (u.turn (strip A ξ) f) = _
  rw [hf]

theorem knob {w h T} (hf : u.Skip A f) (k : u.Knob w h T) : u.Skip A (T f) := by
  intro ξ
  rw [k.turn, hf]

theorem tune_mul (hg : u.Skip A g) (f : Sheet β ι ρ) (q) :
    u.tune A q (f * g) = u.tune A q f * g := by
  funext b z
  have e (ξ) : u.turn (strip A ξ) (f * g) b z =
      u.turn (strip A ξ) f b z * g b z := by
    change u.turn (strip A ξ) f b z * u.turn (strip A ξ) g b z = _
    rw [hg]
  simp only [Stop.tune, fourierCoeffZ_apply, smul_eq_mul, Pi.mul_apply, e, ← mul_assoc]
  exact integral_mul ..

end Skip

end Stop

section

variable {s t : Set (Hue m)} {h : Hue m}

omit [Zoom] in
theorem rows_mono (e : s ⊆ t) : rows s ⊆ rows t := by
  rintro _ ⟨h, hh, q⟩
  exact ⟨h, e hh, q⟩

omit [Zoom] in
theorem pegs_sub (s) : pegs s ⊆ rows (m := m) s := by
  rintro _ ⟨h, hh, p, i, rfl⟩
  exact ⟨h, hh, _, rfl⟩

omit [Zoom] in
theorem pin_mem_rows (p) : pin h p ∈ rows s ↔ h ∈ s := by
  constructor
  · rintro ⟨g, hg, q, e⟩
    have := Sum.inl.inj ((dial m).injective e)
    cases this
    exact hg
  · exact fun hh => ⟨h, hh, p, rfl⟩

omit [Zoom] in
theorem rows_disjoint (d : Disjoint s t) : rows s ⊆ (rows t)ᶜ := by
  rintro _ ⟨h, hh, p, rfl⟩ ht
  exact Set.disjoint_left.mp d hh ((pin_mem_rows _).mp ht)

theorem strip_eq (A) (ξ ψ : Tone m) :
    strip A ξ = strip A ψ ↔ ∀ i ∈ A, ξ i = ψ i := by
  constructor
  · intro h i hi
    rw [← strip_of_mem ξ hi, h, strip_of_mem ψ hi]
  · intro h; funext i
    by_cases hi : i ∈ A
    · rw [strip_of_mem _ hi, strip_of_mem _ hi]; exact h i hi
    · rw [strip_of_notMem _ hi, strip_of_notMem _ hi]

theorem strip_pegs (ξ ψ : Tone m) :
    strip (pegs s) ξ = strip (pegs s) ψ ↔ ∀ a ∈ s,
      ((Head.Score.readDial ξ).hard a).knot = ((Head.Score.readDial ψ).hard a).knot := by
  rw [strip_eq]
  constructor
  · intro e a ha; funext p i
    exact e _ ⟨a, ha, p, i, rfl⟩
  · rintro e _ ⟨a, ha, p, i, rfl⟩
    exact congrFun (congrFun (e _ ha) p) i

theorem strip_pegs_zero (ξ : Tone m) :
    strip (pegs {h}) ξ = 0 ↔ h ∉ (Head.Score.readDial ξ).pegs := by
  rw [← strip_zero (pegs {h}), strip_pegs]
  simp [Head.Score.pegs, Hard.play]
  rfl

end

namespace Stop

variable [LinearOrder α] {u : Stop m ι} {f : Sheet β ι ρ}
variable {s t : Set (Hue m)} {h : Hue m}

theorem blank_iff [FourierTheory] (hf : Hull.Good f) (pf : u.Loop f) :
    u.Blank h f ↔ u.Modes f (fun k => h ∉ (Head.Score.readDial k).pegs) := by
  simp only [Blank, u.skip_iff hf pf, strip_pegs_zero]

theorem Uses.more (e : s ⊆ t) (hf : u.Uses s f) : u.Uses t f :=
  hf.mono (Set.compl_subset_compl.mpr (rows_mono e))

theorem Uses.skips (hf : u.Uses s f) (hn : h ∉ s) : u.Skip (rows {h}) f :=
  hf.mono (rows_disjoint (Set.disjoint_singleton_left.mpr hn))

theorem Skip.mask (hf : u.Skip (rows {h}) f) (t : K) :
    u.turn (t • key h .mask) f = f :=
  hf.inv fun i hi => by
    have hn : i ≠ pin h .mask := fun e => hi ⟨h, rfl, .mask, e⟩
    simp [key, hn]

theorem Skip.blank (hf : u.Skip (rows {h}) f) : u.Blank h f :=
  hf.mono (pegs_sub _)

/-- No conditions to verify on a silent color. -/
theorem panel_auto {w} {V : Sheet β ι ρ → Prop} (st : Hull.Stable V)
    (hs : ∀ f, V f → u.Skip (rows {h}) f) : u.Panel w h V := by
  constructor
  · intro f hf ξ
    rw [(hs _ hf).blank ξ]
    exact hf
  intro T k f hf _
  have e := (hs _ hf).mask
  cases k with
  | gen =>
      have : (u.mask h).gen f = 0 := by
        funext b z
        simp only [Pulse.Action.gen, mask_act, e, difZ_const]
        rfl
      rw [this]
      exact st.zero
  | prim =>
      have : u.prim h f = (∫ᶻ t : K in 0..1, (t : KC) - 1/2) • f := by
        funext b z
        simp only [prim, mask_act, e]
        exact integral_mul ..
      rw [this]
      exact st.smul _ hf
  | @conv ψ _ _ d =>
      have : (u.mask h).conv ψ d f = (∫ᶻ t, ψ t) • f := by
        funext b z
        simp only [Pulse.Action.conv, mask_act, e]
        exact integral_mul ..
      rw [this]
      exact st.smul _ hf

/-! ## Mask average -/

variable (u) [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

def maskMean (h : Hue m) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => ∫ᶻ t : K, u.turn (t • key h .mask) f b z ∂unitZ

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
private theorem maskMean_eq (h : Hue m) :
    u.maskMean h = (u.wheel h unitZ (fun _ => 1) 1 : Sheet β ι ρ → _) := by
  funext f b z
  simp only [maskMean, wheel, one_mul, one_smul]

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem loop_maskMean (pf : u.Loop f) (h) : u.Loop (u.maskMean h f) := by
  simp only [loop_iff] at *
  intro ξ hξ
  funext b z
  unfold turn maskMean
  apply integralZ_congr
  intro t _
  change u.turn ξ (u.turn _ f) _ _ = _
  rw [turn_turn, add_comm, ← turn_turn, pf _ hξ]

variable [IntegrationTheory] [HullTheory]

theorem good_maskMean (hf : Hull.Good f) (h) : Hull.Good (u.maskMean h f) := by
  rw [maskMean_eq]
  exact (u.normal_wheel h _ _ (.const _)).good hf

variable [FourierTheory]

theorem coeff_maskMean (hf : Hull.Good f) (pf : u.Loop f) (h)
    {k} (hk : CartInt k) :
    u.coeff (u.maskMean h f) k =
      if k (pin h .mask) = 0 then u.coeff f k else 0 := by
  rw [maskMean_eq, u.coeff_wheel h _ _ (.const _) hf pf hk]
  have nw := unitZ_waveZ (cartInt_pi.mp hk (pin h .mask))
  simp only [waveZ, pairZ_k, mul_comm (k _)] at nw
  simp only [one_mul, nw]
  split
  · exact one_smul _ _
  · exact zero_smul _ _

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [IntegrationTheory] [HullTheory] in
theorem coeff_mean (f : Sheet β ι ρ) {k} (hk : CartInt k) :
    u.coeff (u.mean f) k = if k = 0 then u.coeff f k else 0 := by
  by_cases hz : k = 0
  · subst k; rw [ite_eq_left rfl]; exact u.mean_mean f
  rw [ite_eq_right hz]
  funext b z
  rw [coeff, funext ((u.still_mean f).line b z), fourierCoeffZ_const _ hk, ite_eq_right hz]
  rfl

theorem maskMean_eq_mean (hf : Hull.Good f) (pf : u.Loop f)
    (sp : u.Modes f (fun k => k (pin h .mask) = 0 → k = 0)) :
    u.maskMean h f = u.mean f := by
  apply u.ext_coeff (u.good_maskMean hf h) (u.loop_maskMean pf h)
    ((u.normal_mean β ρ).good hf) (u.still_mean f).loop
  intro k hk
  rw [u.coeff_maskMean hf pf h hk, u.coeff_mean _ hk]
  by_cases hn : u.coeff f k = 0
  · simp only [hn, ite_self]
  · exact if_congr ⟨sp k hk hn, fun hz => hz ▸ rfl⟩ rfl rfl

end Stop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave
