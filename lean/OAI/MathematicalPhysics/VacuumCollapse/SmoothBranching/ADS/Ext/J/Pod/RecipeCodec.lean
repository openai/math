module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ghost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Pod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Retaining spectral bookkeeping when computing with jets

In the junction recursion we compute, inter alia, the
Einstein density graded by factors **and** resolved by
beat and station wave multiset (`Beat` and `Ink`). Wave
multisets have bounded cardinality in each grade (we truncate
the calculation at a standard grade).

For this we can still benefit from all the lemmas on the density
over arbitrary rings, and specifically formal series over arbitrary
rings (see also `Raw.Trench`). Simply use **functions** as the
coefficient ring, synthesizing a signal in three dummy variables and
reading out its spectrum. One variable for a Sidon labeling of the ink
(`Raw.Ghost.Code`); two Fourier variables for the beat. These are
dummy variables, not spacetime coordinates — for derivatives in
the density we explicitly feed in the jets.

This file sets up the codec, proves linearity lemmas, and gives
the codec contract `RecipeTheory`. All the laws of multiplication
and faithfulness require only finite-band support (standard ink
bound; possibly hyperfinite numbers of waves; possibly hyperfinite
beat bound) and liftability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

/-- First the ink coding variable, then two angles (in radians). -/
abbrev Dials := K × K × K

/-- Coefficient ring. -/
abbrev Coil := Dials → K4 → KC

/-- Ring for the graded calculations. -/
abbrev Roll (σ : Type) := Series σ Coil

/-- Beat spectrum for one ink. -/
abbrev Bin := Beat → K4 → KC

/-- Full spectrum. -/
abbrev Cellar (b : Book) := Ink b.Wave → Bin

/-- Beat factor for the synthesis. -/
def trill (i : Beat) (α : K × K) : KC :=
  KC.phase (i.pair.1 * α.1 + i.pair.2 * α.2)

open Classical in
/-- Put a field at zero beat. -/
def dc (u : K4 → KC) : Bin :=
  fun i => if i = 0 then u else 0

open Classical in
/-- Put a field at the empty ink and zero beat. -/
def ground (b : Book) (u : K4 → KC) : Cellar b :=
  fun m => if m = 0 then dc u else 0

variable [Request] [Design] [Forecast]

def spool (s : Stage) (b : Book) (F : Cellar b) : Coil :=
  fun a X => Ghost.synth s.shelves (fun m => ∫ᶻ i, trill i a.2 * F m i X ∂s.beats) a.1

/-- Read the spectral coefficient of a signal. -/
def listen (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) (f : Dials → KC) : KC :=
  fourierCoeffZ (fun α : K × K =>
    Ghost.rd s.shelves (fun θ => f (θ, (2 * K.pi) • α)) m) i.pair

/-- Analyze the signal into its spectrum. -/
def monitor (s : Stage) (b : Book) (x : Coil) : Cellar b :=
  fun m i X => listen s b m i (fun a => x a X)

def fuse (s : Stage) (F G : Bin) : Bin :=
  fun i X => ∫ᶻ j, F j X * G (i - j) X ∂s.beats

open Classical in
/-- Positive multiset splits, counting each pair just once. -/
def tears {A : Type} (m : Ink A) : Finset (Ink A × Ink A) :=
  m.antidiagonal.toFinset

/-- The full multiplication law on spectra. -/
def cask (s : Stage) {b : Book} (F G : Cellar b) : Cellar b :=
  fun m => ∑ p ∈ tears m, fuse s (F p.1) (G p.2)

/-- Reassemble with a phase, or other multiplier, on each ink. -/
def mont (s : Stage) (b : Book) (χ : Ink b.Wave → KC) (x : Coil) (X : K4) : KC :=
  ∫ᶻ m, ∫ᶻ i, χ m * monitor s b x m i X ∂s.beats ∂Ink.countZ b.Wave s.shelves

structure Binned (s : Stage) (F : Bin) : Prop where
  lifts : Lifts (fun t : Beat × K4 => F t.1 t.2)
  width {i} : F i ≠ 0 → s.Allows s.fullWidth i

structure Stocked (s : Stage) (b : Book) (n : ℕ) (F : Cellar b) : Prop where
  lifts : Lifts (fun t : Ink b.Wave × Beat × K4 => F t.1 t.2.1 t.2.2)
  width {m i} : F m i ≠ 0 → s.Allows s.fullWidth i
  card {m} : F m ≠ 0 → m.card ≤ n

structure Spun (s : Stage) (b : Book) (n : ℕ) (x : Coil) : Prop where
  stocked : Stocked s b n (monitor s b x)
  spool : spool s b (monitor s b x) = x

structure Splitter (b : Book) (χ : Ink b.Wave → KC) : Prop where
  zero : χ 0 = 1
  add (m n) : χ (m + n) = χ m * χ n
  lifts : Lifts χ

section Contract

/-- Laws of the codec. -/
class RecipeTheory : Prop where
  -- With an arbitrary parameter
  lifts_spool {s : Stage} {b : Book} {P R : Type} [Reps P R] {f : P → Cellar b} :
    Lifts (fun t : P × Ink b.Wave × Beat × K4 => f t.1 t.2.1 t.2.2.1 t.2.2.2) →
    Lifts (fun t : P × Dials × K4 => spool s b (f t.1) t.2.1 t.2.2)
  lifts_monitor {s : Stage} {b : Book} {P R : Type} [Reps P R] {f : P → Coil} :
    Lifts (fun t : P × Dials × K4 => f t.1 t.2.1 t.2.2) →
    Lifts (fun t : P × Ink b.Wave × Beat × K4 => monitor s b (f t.1) t.2.1 t.2.2.1 t.2.2.2)
  ground {s : Stage} {u : K4 → KC} :
    s.Valid → Lifts u → ∀ (b : Book),
      Stocked s b 0 (Pod.ground b u) ∧ spool s b (Pod.ground b u) = (fun _ => u)
  read {s : Stage} {b : Book} {n : ℕ} {F : Cellar b} :
    s.Valid → Stocked s b n F → n ≤ s.shelves → monitor s b (spool s b F) = F
  product {s : Stage} {b : Book} {n l : ℕ} {x y : Coil} :
    s.Valid → Spun s b n x → Spun s b l y → n + l ≤ s.shelves →
    Spun s b (n + l) (x * y) ∧ monitor s b (x * y) = cask s (monitor s b x) (monitor s b y)
  reassemble_ground {s : Stage} {b : Book} {χ : Ink b.Wave → KC} {u : K4 → KC} :
    s.Valid → χ 0 = 1 → Lifts u → mont s b χ (fun _ => u) = u
  reassemble_mul {s : Stage} {b : Book} {n l : ℕ} {x y : Coil} {χ : Ink b.Wave → KC} :
    s.Valid → Splitter b χ → Spun s b n x → Spun s b l y → n + l ≤ s.shelves →
    mont s b χ (x * y) = mont s b χ x * mont s b χ y

end Contract

/-! ## Unconditional linear algebra -/

variable (s : Stage) (b : Book)

omit [Request] [Design] [Forecast] in
theorem integralZ_mul_l {α : Type} (μ : MeasureZ α) (z : KC) (f : α → KC) :
    ∫ᶻ x, z * f x ∂μ = z * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mul K KC z)).symm

omit [Request] [Design] [Forecast] [Zoom] in
@[simp]
theorem mem_tears {A : Type} {m : Ink A} {p : Ink A × Ink A} :
    p ∈ tears m ↔ p.1 + p.2 = m := by
  simp [tears]

omit [Request] [Design] [Forecast] in
@[simp] theorem dc_zero (u : K4 → KC) : dc u 0 = u := by simp [dc]

omit [Request] [Design] [Forecast] in
theorem dc_ne (u : K4 → KC) {i} (h : i ≠ 0) : dc u i = 0 := ite_eq_right h

omit [Request] [Design] [Forecast] in
@[simp] theorem ground_zero (u : K4 → KC) :
    ground b u 0 = dc u := by simp [ground]

omit [Request] [Design] [Forecast] in
theorem ground_ne (u : K4 → KC) {m} (h : m ≠ 0) :
    ground b u m = 0 := ite_eq_right h

@[simp] theorem spool_zero : spool s b 0 = 0 := by
  funext a X; simp [spool, Ghost.synth]

theorem spool_add (F G) : spool s b (F + G) = spool s b F + spool s b G := by
  funext a X; simp [spool, Ghost.synth, mul_add, integralZ_add]

theorem spool_neg (F) : spool s b (-F) = -spool s b F := by
  funext a X; simp [spool, Ghost.synth, integralZ_neg]

theorem spool_mul_left (u : K4 → KC) (F : Cellar b) :
    spool s b (fun m i => u * F m i) = (fun _ => u) * spool s b F := by
  funext a X
  simp only [spool, Ghost.synth, Pi.mul_apply, mul_left_comm _ (u X), integralZ_mul_l]

/-- Listening is linear even without any liftability hypotheses. -/
def listenLinear (m : Ink b.Wave) (i : Beat) : (Dials → KC) →ₗ[KC] KC where
  toFun := listen s b m i
  map_add' f g := by
    by_cases h : m.card ≤ s.shelves
    · simp only [listen, Ghost.rd, h, ite_true, fourierCoeffZ_apply, Pi.add_apply, mul_add,
        integralZ_add, smul_add]
    · simp [listen, Ghost.rd, h, fourierCoeffZ_apply]
  map_smul' z f := by
    by_cases h : m.card ≤ s.shelves
    · simp only [listen, Ghost.rd, h, ite_true, fourierCoeffZ_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul, mul_left_comm _ z, integralZ_mul_l]
    · simp [listen, Ghost.rd, h, fourierCoeffZ_apply]

@[simp] theorem monitor_zero : monitor s b 0 = 0 := by
  funext m i X; exact map_zero (listenLinear s b m i)

theorem monitor_add (x y) : monitor s b (x + y) = monitor s b x + monitor s b y := by
  funext m i X
  exact map_add (listenLinear s b m i) (fun a => x a X) (fun a => y a X)

theorem monitor_neg (x) : monitor s b (-x) = -monitor s b x := by
  funext m i X
  exact map_neg (listenLinear s b m i) (fun a => x a X)

theorem monitor_sub (x y) : monitor s b (x - y) = monitor s b x - monitor s b y := by
  rw [sub_eq_add_neg, monitor_add, monitor_neg, sub_eq_add_neg]

theorem monitor_mul_left (u : K4 → KC) (x : Coil) :
    monitor s b ((fun _ => u) * x) = fun m i => u * monitor s b x m i := by
  funext m i X
  exact (listenLinear s b m i).map_smul (u X) (fun a => x a X)

@[simp] theorem mont_zero (χ) : mont s b χ 0 = 0 := by
  funext X
  simp [mont]

theorem mont_add (χ x y) : mont s b χ (x + y) = mont s b χ x + mont s b χ y := by
  funext X
  simp only [mont, monitor_add, Pi.add_apply, mul_add, integralZ_add]

theorem mont_neg (χ x) : mont s b χ (-x) = -mont s b χ x := by
  funext X
  simp only [mont, monitor_neg, Pi.neg_apply, mul_neg, integralZ_neg]

@[simp] theorem fuse_zero_left (F : Bin) : fuse s 0 F = 0 := by
  funext i X; simp [fuse]

@[simp] theorem fuse_zero_right (F : Bin) : fuse s F 0 = 0 := by
  funext i X; simp [fuse]

variable {s b} {F G : Cellar b} {x y : Coil} {n l : ℕ} {u : K4 → KC}

theorem Stocked.binned (h : Stocked s b n F) (m) : Binned s (F m) where
  lifts := ((LiftsOn.const m).pair .id).post h.lifts
  width := h.width

theorem Stocked.vanish (h : Stocked s b n F) {m : Ink b.Wave} (big : ¬ m.card ≤ n) :
    F m = 0 := by
  by_contra hz; exact big (h.card hz)

theorem Stocked.zero : Stocked s b n 0 :=
  ⟨LiftsOn.const _, fun hz => (hz rfl).elim, fun hz => (hz rfl).elim⟩

theorem Stocked.mono (h : Stocked s b n F) (le : n ≤ l) : Stocked s b l F :=
  ⟨h.lifts, h.width, fun hz => le_trans (h.card hz) le⟩

theorem Stocked.neg (h : Stocked s b n F) : Stocked s b n (-F) where
  lifts := h.lifts.neg
  width hz := h.width (mt (neg_eq_zero.mpr) hz)
  card hz := h.card (mt (neg_eq_zero.mpr) hz)

theorem Stocked.add (h : Stocked s b n F) (g : Stocked s b n G) :
    Stocked s b n (F + G) where
  lifts := h.lifts.add g.lifts
  width {m i} hz := by
    by_cases z : F m i = 0
    · exact g.width (by simpa only [Pi.add_apply, z, zero_add] using hz)
    · exact h.width z
  card {m} hz := by
    by_cases z : F m = 0
    · exact g.card (by simpa only [Pi.add_apply, z, zero_add] using hz)
    · exact h.card z

theorem Stocked.mul_left (h : Stocked s b n F) (hu : Lifts u) :
    Stocked s b n (fun m i => u * F m i) where
  lifts := (LiftsOn.id.snd.snd.post hu).mul h.lifts
  width hz := h.width (right_ne_zero_of_mul hz)
  card {m} hz := h.card fun z => hz (by rw [z]; exact funext fun i => mul_zero u)

theorem Spun.zero : Spun s b n 0 := by
  constructor
  · rw [monitor_zero]
    exact .zero
  · rw [monitor_zero, spool_zero]

theorem Spun.mono (h : Spun s b n x) (le : n ≤ l) : Spun s b l x :=
  ⟨h.stocked.mono le, h.spool⟩

theorem Spun.neg (h : Spun s b n x) : Spun s b n (-x) := by
  constructor
  · rw [monitor_neg]
    exact h.stocked.neg
  · rw [monitor_neg, spool_neg, h.spool]

theorem Spun.add (h : Spun s b n x) (g : Spun s b n y) : Spun s b n (x + y) := by
  constructor
  · rw [monitor_add]
    exact h.stocked.add g.stocked
  · rw [monitor_add, spool_add, h.spool, g.spool]

theorem Spun.sub (h : Spun s b n x) (g : Spun s b n y) : Spun s b n (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem Spun.mul_left (h : Spun s b n x) (hu : Lifts u) :
    Spun s b n ((fun _ => u) * x) := by
  constructor
  · rw [monitor_mul_left]
    exact h.stocked.mul_left hu
  · rw [monitor_mul_left, spool_mul_left, h.spool]

theorem Spun.ext (h : Spun s b n x) (g : Spun s b l y)
    (e : monitor s b x = monitor s b y) : x = y :=
  h.spool.symm.trans ((congrArg _ e).trans g.spool)

/-! ## Consequences of the laws -/

variable [RecipeTheory]

theorem Stocked.monitor_spool (hs : s.Valid) (h : Stocked s b n F) (le : n ≤ s.shelves) :
    monitor s b (spool s b F) = F :=
  RecipeTheory.read hs h le

theorem Stocked.spun (hs : s.Valid) (h : Stocked s b n F) (le : n ≤ s.shelves) :
    Spun s b n (spool s b F) := by
  constructor
  · rwa [h.monitor_spool hs le]
  · rw [h.monitor_spool hs le]

theorem monitor_static (hs : s.Valid) (hu : Lifts u) :
    monitor s b (fun _ => u) = ground b u := by
  obtain ⟨h, r⟩ := RecipeTheory.ground hs hu b
  rw [← r]
  exact h.monitor_spool hs (Nat.zero_le _)

theorem Spun.static (hs : s.Valid) (hu : Lifts u) :
    Spun s b n (fun _ => u) := by
  obtain ⟨h, r⟩ := RecipeTheory.ground hs hu b
  rw [← r]
  exact (h.spun hs (Nat.zero_le _)).mono (Nat.zero_le _)

theorem Spun.mul (hs : s.Valid) (h : Spun s b n x) (g : Spun s b l y)
    (le : n + l ≤ s.shelves) : Spun s b (n + l) (x * y) :=
  (RecipeTheory.product hs h g le).1

theorem Spun.monitor_mul (hs : s.Valid) (h : Spun s b n x) (g : Spun s b l y)
    (le : n + l ≤ s.shelves) :
    monitor s b (x * y) = cask s (monitor s b x) (monitor s b y) :=
  (RecipeTheory.product hs h g le).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
