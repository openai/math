module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadLit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook

/-!
# Catalog decompositions at a junction

Shared notions for ADS jbelt (and station verifications, dstations).

* `Book.Cane` is the condition on a one-mode coefficient, after stripping
  a clock modulation; `δ` is the temporal offset.
* `Speed` describes this modulation by its possible velocity tones.
* `Stage.Faint`: a temporal signal using only certain beats.
  This naturally arises after stripping the fast linear phases and the
  modulation; the latter has small derivative but can itself
  have significant winding.
* `FaintTheory`: Fourier API on beats and speeds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

namespace Book
variable (b : Book)

/-- Nominal frequency plus a temporal offset. -/
def strand (m : Ink b.Wave) (δ : K) : Freq := b.charge m.word + (δ, 0)

variable [Request] [Design] [Forecast] (s : Stage)

abbrev tine (m : Ink b.Wave) (δ : K) : Label := s.frame.lab (b.strand m δ)

variable {A T : Type} [Arcs A] [Reps A T] [Zero A] [SMul KC A]

/-- One profile at a temporal offset. Requiring a sector captures the
locality condition for hard interactions. -/
structure Cane (m : Ink b.Wave) (δ : K) (f : K4 → A) : Prop
    extends s.Lit (b.sites s) (b.tine s m δ) f where
  sector : f ≠ 0 → b.Sector s m

end Book

/-! ## Beat restriction -/

namespace Clk
variable (c : Clk) {A : Type}

/-- Temporal frequency is on the mesh. -/
def onGrid (ω : K) : Prop := IntK (ω / c.mesh)

def Per (f : K → A) : Prop :=
  ∀ t k, IntK k → f (t + c.period * k) = f t

/-- Fourier coefficient (used on the mesh). -/
def pick [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [SMul KC A]
    (f : K → A) (ω : K) : A :=
  ∫ᶻ x, KC.phase (-(ω * (c.period * x))) • f (c.period * x) ∂unitZ

end Clk

namespace Stage
variable [Request] [Design] [Forecast] (s : Stage)

/-- Box, with duplicates removed in case of vanishing slow frequency. -/
def Guard (u : Beat) : Prop :=
  u ∈ Beat.box s.topBeat ∧ (s.slow = 0 → u.2 = 0)

/-- Temporal beat support condition (absolute units). -/
structure Faint (l : ℝ) (f : K → KC) : Prop where
  lifts : Lifts f
  periodic : s.Per f
  support (ω : K) : s.onGrid ω → s.pick f ω ≠ 0 → ∃ u, s.Allows l u ∧ ω = s.sound u

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [SMul KC A]

open Classical in
/-- Beat coefficient, restricted to the guard. -/
def readBeat (f : K → A) (u : Beat) : A :=
  if s.Guard u then s.pick f (s.sound u) else 0

/-- Synthesis from beat coefficients. -/
def synth (f : Beat → A) (t : K) : A :=
  ∫ᶻ u, KC.phase (s.sound u * t) • f u ∂s.beats

end Stage

/-! ## Modulation -/

/-- Velocity beats, including DC. -/
@[ext] structure Speed (b : Book) where
  entry : b.Wave → Beat → KC

namespace Speed
variable {b : Book} (v : Speed b)

def part (w : Word b.Wave) (u : Beat) : KC :=
  w.dot fun i => v.entry i u

/-- Constant beat of the velocity. -/
def dc (w : Word b.Wave) : K := (v.part w 0).re

variable [Request] [Design] [Forecast] (s : Stage)

/-- The velocity. -/
def rate (w : Word b.Wave) (t : K) : K :=
  (s.synth (v.part w) t).re

/-- Modulating angle on the temporal cover. -/
def phase (w : Word b.Wave) (t : K) : K :=
  ∫ᶻ x in 0..t, v.rate s w x

/-- Angle less its linear drift. -/
def swing (w : Word b.Wave) (t : K) : K :=
  v.phase s w t - v.dc w * t

/-- Conditions at absolute width `l`. -/
structure Valid (l : ℝ) : Prop where
  lifts : Lifts (Function.uncurry v.entry)
  sym (i : b.Wave) (u : Beat) : v.entry i (-u) = conj (v.entry i u)
  allowed (i : b.Wave) (u : Beat) : v.entry i u ≠ 0 → s.Allows l u
  slow (i : b.Wave) (u : Beat) : v.entry i u ≠ 0 → u.1 = 0
  clean (m : Ink b.Wave) : b.Clear m → v.part m.word = 0
  mesh (i : b.Wave) : s.onGrid (v.entry i 0).re
  mean (i : b.Wave) : Price (s.fy 100) (v.entry i 0)
  weak (i : b.Wave) (u : Beat) : u ≠ 0 → Price (s.fy (s.v 231.3)) (v.entry i u)

end Speed

/-! ## Linearities

We collect some elementary algebra; the operations below are total.
-/

section

-- Faster typeclass search on Cartesian variables

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

namespace Clk

variable {A : Type}
variable (c : Clk)

theorem onGrid_zero : c.onGrid 0 := by
  simpa only [onGrid, zero_div] using IntK.zero

variable {c} {a b : K}

theorem onGrid.add (ha : c.onGrid a) (hb : c.onGrid b) : c.onGrid (a + b) := by
  rw [onGrid, add_div]; exact IntK.add ha hb

theorem onGrid.neg (ha : c.onGrid a) : c.onGrid (-a) := by
  rw [onGrid, neg_div]; exact IntK.neg ha

theorem onGrid.sub (ha : c.onGrid a) (hb : c.onGrid b) : c.onGrid (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

variable {B : Type}

theorem per_const (c : Clk) (x : A) : c.Per (fun _ => x) := fun _ _ _ => rfl

theorem Per.postcomp {f : K → A} (h : c.Per f) (g : A → B) : c.Per (fun t => g (f t)) :=
  fun t k hk => congrArg g (h t k hk)

theorem Per.pair {f : K → A} {g : K → B} (hf : c.Per f) (hg : c.Per g) :
    c.Per (fun t => (f t, g t)) :=
  fun t k hk => Prod.ext (hf t k hk) (hg t k hk)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A]
variable (c)

@[simp] theorem pick_zero (t : K) : c.pick (fun _ => (0 : A)) t = 0 := by
  simp [pick]

theorem pick_add (f g : K → A) (t : K) :
    c.pick (fun x => f x + g x) t = c.pick f t + c.pick g t := by
  simp only [pick, smul_add, integralZ_add]

theorem pick_neg (f : K → A) (t : K) :
    c.pick (fun x => -f x) t = -c.pick f t := by
  simp only [pick, smul_neg, integralZ_neg]

theorem pick_sub (f g : K → A) (t : K) :
    c.pick (fun x => f x - g x) t = c.pick f t - c.pick g t := by
  simp only [pick, smul_sub, integralZ_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_pick (L : A →ₗ[KC] B) (f : K → A) (t : K) :
    L (c.pick f t) = c.pick (fun x => L (f x)) t := by
  simp only [pick, ← L.restrictScalars_apply K]
  rw [map_integralZ]
  simp only [LinearMap.restrictScalars_apply, map_smul]

theorem pick_smul (z : KC) (f : K → A) (t : K) :
    c.pick (fun x => z • f x) t = z • c.pick f t :=
  (c.map_pick (z • (LinearMap.id : A →ₗ[KC] A)) f t).symm

end Clk

namespace Stage
variable [Request] [Design] [Forecast] (s : Stage)
variable {A B : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A]

section

@[simp] theorem readBeat_zero (t : Beat) : s.readBeat (fun _ => (0 : A)) t = 0 := by
  simp [readBeat]

theorem readBeat_add (f g : K → A) (t : Beat) :
    s.readBeat (fun x => f x + g x) t = s.readBeat f t + s.readBeat g t := by
  by_cases h : s.Guard t <;> simp [readBeat, h, Clk.pick_add]

theorem readBeat_neg (f : K → A) (t : Beat) :
    s.readBeat (fun x => -f x) t = -s.readBeat f t := by
  by_cases h : s.Guard t <;> simp [readBeat, h, Clk.pick_neg]

theorem readBeat_sub (f g : K → A) (t : Beat) :
    s.readBeat (fun x => f x - g x) t = s.readBeat f t - s.readBeat g t := by
  by_cases h : s.Guard t <;> simp [readBeat, h, Clk.pick_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_readBeat (L : A →ₗ[KC] B) (f : K → A) (t : Beat) :
    L (s.readBeat f t) = s.readBeat (fun x => L (f x)) t := by
  by_cases h : s.Guard t <;> simp [readBeat, h, Clk.map_pick]

theorem readBeat_smul (z : KC) (f : K → A) (t : Beat) :
    s.readBeat (fun x => z • f x) t = z • s.readBeat f t :=
  (s.map_readBeat (z • (LinearMap.id : A →ₗ[KC] A)) f t).symm

end

@[simp] theorem synth_zero (t : K) : s.synth (fun _ => (0 : A)) t = 0 := by
  simp [synth]

theorem synth_add (f g : Beat → A) (t : K) :
    s.synth (fun x => f x + g x) t = s.synth f t + s.synth g t := by
  simp only [synth, smul_add, integralZ_add]

theorem synth_neg (f : Beat → A) (t : K) :
    s.synth (fun x => -f x) t = -s.synth f t := by
  simp only [synth, smul_neg, integralZ_neg]

theorem synth_sub (f g : Beat → A) (t : K) :
    s.synth (fun x => f x - g x) t = s.synth f t - s.synth g t := by
  simp only [synth, smul_sub, integralZ_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_synth (L : A →ₗ[KC] B) (f : Beat → A) (t : K) :
    L (s.synth f t) = s.synth (fun x => L (f x)) t := by
  simp only [synth, ← L.restrictScalars_apply K]
  rw [map_integralZ]
  simp only [LinearMap.restrictScalars_apply, map_smul]

theorem synth_smul (z : KC) (f : Beat → A) (t : K) :
    s.synth (fun x => z • f x) t = z • s.synth f t :=
  (s.map_synth (z • (LinearMap.id : A →ₗ[KC] A)) f t).symm

end Stage

end

namespace Speed

variable {b : Book} (v : Speed b)

@[simp] theorem part_zero (u : Beat) : v.part 0 u = 0 := by
  simp [part]

@[simp] theorem part_add (w w' : Word b.Wave) (u : Beat) :
    v.part (w + w') u = v.part w u + v.part w' u := by
  simp [part]

@[simp] theorem part_neg (w : Word b.Wave) (u : Beat) :
    v.part (-w) u = -v.part w u := by
  simp [part]

@[simp] theorem part_sub (w w' : Word b.Wave) (u : Beat) :
    v.part (w - w') u = v.part w u - v.part w' u := by
  rw [sub_eq_add_neg, part_add, part_neg, ← sub_eq_add_neg]

@[simp] theorem dc_zero : v.dc 0 = 0 := by
  simp [dc]

@[simp] theorem dc_add (w w' : Word b.Wave) :
    v.dc (w + w') = v.dc w + v.dc w' := by
  simp [dc]

@[simp] theorem dc_neg (w : Word b.Wave) :
    v.dc (-w) = -v.dc w := by
  simp [dc]

@[simp] theorem dc_sub (w w' : Word b.Wave) :
    v.dc (w - w') = v.dc w - v.dc w' := by
  rw [sub_eq_add_neg, dc_add, dc_neg, ← sub_eq_add_neg]

variable [Request] [Design] [Forecast] (s : Stage)

@[simp] theorem rate_zero (t : K) : v.rate s 0 t = 0 := by
  simp [rate, Stage.synth, integralZ_zero]

@[simp] theorem rate_add (w w' : Word b.Wave) (t : K) :
    v.rate s (w + w') t = v.rate s w t + v.rate s w' t := by
  simp [rate, Stage.synth, mul_add, integralZ_add]

@[simp] theorem rate_neg (w : Word b.Wave) (t : K) :
    v.rate s (-w) t = -v.rate s w t := by
  simp [rate, Stage.synth, integralZ_neg]

@[simp] theorem rate_sub (w w' : Word b.Wave) (t : K) :
    v.rate s (w - w') t = v.rate s w t - v.rate s w' t := by
  rw [sub_eq_add_neg, rate_add, rate_neg, ← sub_eq_add_neg]

@[simp] theorem phase_zero (t : K) : v.phase s 0 t = 0 := by
  simp [phase, integralZ_zero]

@[simp] theorem phase_add (w w' : Word b.Wave) (t : K) :
    v.phase s (w + w') t = v.phase s w t + v.phase s w' t := by
  simp [phase, integralZ_add]

@[simp] theorem phase_neg (w : Word b.Wave) (t : K) :
    v.phase s (-w) t = -v.phase s w t := by
  simp [phase, integralZ_neg]

@[simp] theorem phase_sub (w w' : Word b.Wave) (t : K) :
    v.phase s (w - w') t = v.phase s w t - v.phase s w' t := by
  rw [sub_eq_add_neg, phase_add, phase_neg, ← sub_eq_add_neg]

@[simp] theorem swing_zero (t : K) : v.swing s 0 t = 0 := by
  simp [swing]

@[simp] theorem swing_add (w w' : Word b.Wave) (t : K) :
    v.swing s (w + w') t = v.swing s w t + v.swing s w' t := by
  simp only [swing, phase_add, dc_add, add_mul]; abel

@[simp] theorem swing_neg (w : Word b.Wave) (t : K) :
    v.swing s (-w) t = -v.swing s w t := by
  simp only [swing, phase_neg, dc_neg, neg_mul]; abel

@[simp] theorem swing_sub (w w' : Word b.Wave) (t : K) :
    v.swing s (w - w') t = v.swing s w t - v.swing s w' t := by
  rw [sub_eq_add_neg, swing_add, swing_neg, ← sub_eq_add_neg]

end Speed

/-! ## Speed on words -/

omit [Zoom] in
/-- Additive induction on words. -/
@[elab_as_elim]
theorem byWord {A : Type} {motive : Word A → Prop} (w : Word A)
    (zero : motive 0)
    (one : ∀ i, motive (Word.one i))
    (add : ∀ v w, motive v → motive w → motive (v + w))
    (neg : ∀ v, motive v → motive (-v)) :
    motive w := by
  refine Finsupp.induction_linear (motive := motive) w zero add ?_
  intro a k
  induction k using Int.induction_on with
  | zero => simpa using zero
  | succ _ ih =>
    rw [Finsupp.single_add]
    exact add _ _ ih (one a)
  | pred _ ih =>
    rw [Finsupp.single_sub, sub_eq_add_neg]
    exact add _ _ ih (neg _ (one a))

namespace Speed

variable {b : Book} {v : Speed b}

@[simp] theorem part_one (v : Speed b) (i : b.Wave) (u : Beat) :
    v.part (Word.one i) u = v.entry i u := by simp [part]

theorem of_part_ne_zero {w : Word b.Wave} {u : Beat} (h : v.part w u ≠ 0) :
    ∃ i, v.entry i u ≠ 0 := by
  contrapose! h
  simp [part, Word.dot_def, h]

theorem price_part (w : Word b.Wave) {p : ℝ} {u : Beat} (h : ∀ i, Price p (v.entry i u)) :
    Price p (v.part w u) := by
  induction w using byWord with
  | zero => rw [part_zero]; exact .zero
  | one i => rw [part_one]; exact h i
  | add _ _ a b => rw [part_add]; exact a.add b
  | neg _ a => rw [part_neg]; exact a.neg

variable [Request] [Design] [Forecast] {s : Stage} {l : ℝ}
variable (hv : v.Valid s l)

namespace Valid
include hv

theorem part_sym (w : Word b.Wave) (u : Beat) : v.part w (-u) = conj (v.part w u) := by
  simp only [part, Word.dot_def, map_sum, map_zsmul, hv.sym]

theorem cast_dc (w : Word b.Wave) : (v.dc w : KC) = v.part w 0 := by
  have h := hv.part_sym w 0
  rw [neg_zero] at h
  have h' := congrArg KC.im h
  rw [KC.conj_im] at h'
  apply KC.ext
  · rw [KC.ofK_re, dc]
  · rw [KC.ofK_im, neg_eq_self.mp h'.symm]

theorem part_allowed (w : Word b.Wave) (u : Beat) (h : v.part w u ≠ 0) : s.Allows l u :=
  let ⟨i, hi⟩ := of_part_ne_zero h
  hv.allowed i u hi

theorem part_slow (w : Word b.Wave) (u : Beat) (h : v.part w u ≠ 0) : u.1 = 0 :=
  let ⟨i, hi⟩ := of_part_ne_zero h
  hv.slow i u hi

theorem dc_mesh (w : Word b.Wave) : s.onGrid (v.dc w) := by
  induction w using byWord with
  | zero => rw [dc_zero]; exact s.onGrid_zero
  | one i => rw [dc, part_one]; exact hv.mesh i
  | add _ _ a b => rw [dc_add]; exact a.add b
  | neg _ a => rw [dc_neg]; exact a.neg

theorem part_mean (w : Word b.Wave) : Price (s.fy 100) (v.part w 0) :=
  price_part w hv.mean

theorem price_dc (w : Word b.Wave) : Price (s.fy 100) (v.dc w) :=
  (hv.part_mean w).re

theorem part_weak (w : Word b.Wave) (u : Beat) (h : u ≠ 0) :
    Price (s.fy (s.v 231.3)) (v.part w u) :=
  price_part w fun i => hv.weak i u h

variable {m : Ink b.Wave}

theorem dc_clear (hm : b.Clear m) : v.dc m.word = 0 := by
  simp [dc, hv.clean m hm]

theorem rate_clear (hm : b.Clear m) (t : K) : v.rate s m.word t = 0 := by
  simp [rate, hv.clean m hm, Stage.synth]

theorem phase_clear (hm : b.Clear m) (t : K) : v.phase s m.word t = 0 := by
  simp [phase, hv.rate_clear hm]

theorem swing_clear (hm : b.Clear m) (t : K) : v.swing s m.word t = 0 := by
  simp [swing, hv.phase_clear hm, hv.dc_clear hm]

end Valid

end Speed

namespace Book
variable (b : Book)

theorem strand_fst (m : Ink b.Wave) (δ : K) : (b.strand m δ).1 = (b.charge m.word).1 + δ :=
  rfl

theorem strand_snd (m : Ink b.Wave) (δ : K) : (b.strand m δ).2 = (b.charge m.word).2 :=
  add_zero _

@[simp] theorem strand_zero (δ : K) : b.strand 0 δ = (δ, 0) := by
  simp [strand, charge]

theorem strand_add (m n : Ink b.Wave) (δ ε : K) :
    b.strand (m + n) (δ + ε) = b.strand m δ + b.strand n ε := by
  simp only [strand, charge, Ink.word_add, Word.add_dot]
  rw [show (δ + ε, (0 : K)) = (δ, 0) + (ε, 0) from Prod.ext rfl (add_zero 0).symm]
  exact add_add_add_comm ..

theorem strand_flip (m : Ink b.Wave) (δ : K) :
    b.strand m.flip (-δ) = -b.strand m δ := by
  simp only [strand, charge, Ink.word_flip, Word.neg_dot, neg_add]
  simp

end Book

/-! ## Fourier interface

In each width `l` up to the full width we use beat support as a stable
notion of temporal regularity. Multiplication amplifies neither `l`
nor the phase-space cost of a beat. This is a consequence of working with
actual Fourier coefficients in K.
-/

variable [Request] [Design] [Forecast]

namespace Stage

variable (s : Stage)

/-- Tone calculus. -/
structure Hearing : Prop where
  grid_wave {ω : K} : s.onGrid ω → s.Per (fun t => KC.phase (ω * t))
  pick_translate {f : K → KC} {ω : K} (a : K) :
    Lifts f → s.Per f → s.onGrid ω →
    s.pick (fun t => f (t + a)) ω = KC.phase (ω * a) * s.pick f ω
  pick_support {f : K → KC} {ω : K} {q : ℝ} :
    UniformZ q f → s.Per f → s.onGrid ω → s.pick f ω ≠ 0 → Price (-q) ω
  guard_lifts : Lifts s.Guard
  read_allowed {l : ℝ} {f : K → KC} {i : Beat} :
    l ≤ s.fullWidth → s.Faint l f → s.readBeat f i ≠ 0 → s.Allows l i
  read_synth {l : ℝ} {f : Beat → KC} :
    l ≤ s.fullWidth → Lifts f → (∀ i, f i ≠ 0 → s.Allows l i) →
    s.readBeat (s.synth f) = f
  synth_read {l : ℝ} {f : K → KC} :
    l ≤ s.fullWidth → s.Faint l f →
    s.synth (s.readBeat f) = f
  uniform {l : ℝ} {f : K → KC} :
    s.Faint l f → UniformZ (l + s.fy (s.b' / 10)) f
  wave {l : ℝ} {i : Beat} :
    s.Allows l i → s.Faint l (fun t => KC.phase (s.sound i * t))
  const (l : ℝ) (z : KC) : s.Faint l (fun _ => z)
  add {l : ℝ} {f g : K → KC} :
    s.Faint l f → s.Faint l g → s.Faint l (fun t => f t + g t)
  mul {l : ℝ} {f g : K → KC} :
    l ≤ s.fullWidth → s.Faint l f → s.Faint l g → s.Faint l (fun t => f t * g t)
  conjugate {l : ℝ} {f : K → KC} :
    s.Faint l f → s.Faint l (fun t => conj (f t))
  translate {l : ℝ} {f : K → KC} (a : K) :
    s.Faint l f → s.Faint l (fun t => f (t + a))
  integral {l : ℝ} {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite] {f : I → K → KC} :
    LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ) →
    (∀ i ∈ μ.set, s.Faint l (f i)) → s.Faint l (fun t => ∫ᶻ i, f i t ∂μ)
  /-- Restriction from screw periodicity. -/
  round {l : ℝ} {f : K → K → KC} :
    Lifts (Function.uncurry f) →
    (∀ t v a b, IntK (s.fast * a / (2 * K.pi)) → IntK ((b + s.slow * a) / (2 * K.pi)) →
      f (t + a) (v + b) = f t v) →
    (∀ t v, Hol (fun x => f x v) (disc (l - s.fy (s.b' / 10)) t)) →
    (∀ t v, Hol (f t) (disc l v)) →
    s.Faint l (fun t => f t 0)
  /-- Frequencies of modulated signals. -/
  mixed {l : ℝ} {f g : K → KC} {ω : K} :
    l ≤ s.fullWidth → s.Faint l f → Lifts g → s.Per g → s.onGrid ω →
    s.pick (fun t => f t * g t) ω ≠ 0 →
    ∃ i, s.Allows l i ∧ s.pick f (s.sound i) ≠ 0 ∧ s.pick g (ω - s.sound i) ≠ 0

end Stage

namespace Speed
variable {b : Book} (v : Speed b) (s : Stage)

/-- Drift facts. In particular:
* The velocity differs from its DC by a very high price.
* Even so, its integral can have large amplitude.
* Lipschitz comparison of the phase factors with a slow-period loss.
* During a short translation one can treat the phase difference via
  beat support, not this lossy estimate.
-/
structure Motion (l : ℝ) : Prop where
  lifts_part : Lifts (Function.uncurry v.part)
  lifts_rate : Lifts (Function.uncurry (v.rate s))
  lifts_phase : Lifts (Function.uncurry (v.phase s))
  rate_real (w : Word b.Wave) (t : K) :
    (v.rate s w t : KC) = s.synth (v.part w) t
  weak (w : Word b.Wave) (t : K) :
    Price (s.fy (s.v 231.29)) (v.rate s w t - v.dc w)
  slope (w : Word b.Wave) (t : K) :
    difZ (v.phase s w) t 1 = v.rate s w t
  periodic (w : Word b.Wave) :
    s.Per (fun t => KC.phase (v.phase s w t))
  uniform_phase (w : Word b.Wave) :
    UniformZ (-s.fy 100) (v.phase s w)
  uniform_exp (w : Word b.Wave) :
    UniformZ (-s.fy 100) (fun t => KC.phase (v.phase s w t))
  delay (w : Word b.Wave) (a : K) :
    Price (-s.fy 10) a →
    s.Faint l (fun t => KC.phase (v.phase s w (t + a) - v.phase s w t))
  lip {v' : Speed b} (hv' : v'.Valid s l) (w : Word b.Wave) {p : ℝ} :
    v.dc w = v'.dc w →
    (∀ i u, Price p (v.entry i u - v'.entry i u)) →
    ∀ t, Price (p - s.fy (s.v 235.51)) (KC.phase (v.phase s w t) - KC.phase (v'.phase s w t))

end Speed

end

open ZoomCalc

/-- Beat and drift API. -/
class FaintTheory : Prop where
  hearing [Request] [Design] [Forecast] [Zoom] {s : Stage} : s.Valid → s.Hearing
  motion [Request] [Design] [Forecast] [Zoom] {s : Stage} {l : ℝ} {b : Book} {v : Speed b} :
    s.Valid → v.Valid s l → l ≤ s.fullWidth → v.Motion s l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
