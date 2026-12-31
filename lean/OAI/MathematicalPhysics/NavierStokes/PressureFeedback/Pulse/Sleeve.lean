module

public import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.TiltSecants
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Signed secants to positive tilted probes

Turning §RO.w secant controls into actual, clearing book atoms. First general grid accounting,
then the key padding argument (strict positive slack), then reductions for the axial and
mixed synthesis blocks.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Summing

/-!
## Grid sums and prices

Use full rectangular grids and unnormalized sums. Later blend
coefficients will themselves cost the inverse size of the grid.
-/

variable [Scale]

open Route
open scoped Rates

/-- Integral indices vary over a rectangular grid. -/
abbrev Cell := 𝓡 × 𝓡

namespace Grid.Good

variable [p : Params] {g : Grid} (h : g.Good)
include h

theorem large : 1 ≤ ‖g.size‖ := one_le_norm_int h.integer h.pos.ne'

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  {f k : Cell → E}

theorem flat (hf : NearlyInternalOn f g.keys) :
    NearlyInternalOn (fun i => f (g.pair i)) (irange 0 (g.size - 1)) :=
  hf.comp h.ni h.pair

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

omit [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
theorem congr (he : EqOn f k g.keys) : g.total f = g.total k :=
  isum_congr (fun _ hi => he (h.pair hi))

theorem add (hf : NearlyInternalOn f g.keys) (hk : NearlyInternalOn k g.keys) :
    g.total (fun i => f i + k i) = g.total f + g.total k :=
  isum_add (h.flat hf) (h.flat hk)

theorem sub (hf : NearlyInternalOn f g.keys) (hk : NearlyInternalOn k g.keys) :
    g.total (fun i => f i - k i) = g.total f - g.total k :=
  isum_sub (h.flat hf) (h.flat hk)

theorem map {D : Type} {D₀ : ℕ → Type} [Model D D₀]
    [NormedAddCommGroup D] [NormedSpace 𝓡 D] [ModelVectorSpace D D₀]
    (hf : NearlyInternalOn f g.keys) {L : E → D} (hL : NearlyInternal L)
    (hsub : ∀ x y, L (x - y) = L x - L y) :
    g.total (fun i => L (f i)) = L (g.total f) :=
  isum_map (h.flat hf) hL hsub

theorem smul (hf : NearlyInternalOn f g.keys) (c : 𝓡) :
    g.total (fun i => c • f i) = c • g.total f :=
  isum_smul (h.flat hf) c

theorem scale {f : Cell → 𝓡} (hf : NearlyInternalOn f g.keys) (c : E) :
    g.total (fun i => f i • c) = g.total f • c :=
  h.map hf (NearlyInternalOn.id.smul (NearlyInternalOn.const c)) (fun _ _ => sub_smul ..)

theorem norm (hf : NearlyInternalOn f g.keys) {A}
    (hb : ∀ i ∈ g.keys, ‖f i‖ ≤ A) :
    ‖g.total f‖ ≤ ‖g.size‖ * A := by
  have e := norm_isum_bound (h.flat hf) (fun _ hi => hb _ (h.pair hi))
  rwa [isize_zero h.integer h.pos.le] at e

theorem total_fee {f : 𝓡 → Cell → E} {t u A}
    (ht : NearlyInternalOn (f t) g.keys) (hu : NearlyInternalOn (f u) g.keys)
    (hb : ∀ i ∈ g.keys, fee t u (fun t => f t i) ≤ A) :
    fee t u (fun t => g.total (f t)) ≤ ‖g.size‖ * A := by
  apply fee_le (h.norm ht fun _ hi => fee_left (hb _ hi))
    (h.norm hu fun _ hi => fee_right (hb _ hi))
  rw [← h.sub ht hu, _root_.mul_assoc]
  exact h.norm (ht.sub hu) fun _ hi => fee_sub (hb _ hi)

theorem total_intervalIntegral {a b} {f : Cell → 𝓡 → E}
    (hf : NearlyInternalOn (fun p => f p.2 p.1) (uIcc a b ×ˢ g.keys)) :
    g.total (fun i => intervalIntegral a b (f i)) =
      intervalIntegral a b (fun t => g.total (fun i => f i t)) :=
  (intervalIntegral_isum (g := fun t i => f (g.pair i) t) (h.flatten hf)).symm

end

theorem total_mulVec {f : Cell → AsymptoticMatrix3}
    (hf : NearlyInternalOn f g.keys) (v : AsymptoticVector3) :
    g.total f *ᵥ v = g.total (fun i => f i *ᵥ v) :=
  (h.map hf (NearlyInternalOn.id.mulVec (.const v)) (fun _ _ => sub_mulVec ..)).symm

theorem total_dot {f : Cell → AsymptoticVector3}
    (hf : NearlyInternalOn f g.keys) (v : AsymptoticVector3) :
    v ⬝ᵥ g.total f = g.total (fun i => v ⬝ᵥ f i) :=
  (h.map hf ((NearlyInternalOn.const v).dot NearlyInternalOn.id) (fun _ _ => dotProduct_sub ..)).symm

variable {s : Scene} {c : Charge} {δ : ℝ} {W : Set AsymptoticVector3} {Z : Cell → StressField}

/-- Total stress entry, paying grid size times unit price. -/
theorem entry (hs : Session s c δ W)
    (hn : NearlyInternalOn (fun p => Z p.1 p.2) (g.keys ×ˢ (s.run.U ×ˢ s.run.Ω)))
    {A} (ha : 0 ≤ A) (hz : ∀ i ∈ g.keys, Entry s δ W (Z i) A) :
    Entry s δ W (fun p => g.total (fun i => Z i p)) (‖g.size‖ * A) where
  file := by
    apply (LineExtensionBound.isum (S := s.desk δ W)
      (f := fun p i => Z (g.pair i) p) ?_ ha ?_).filed
    · exact h.flatten hn.swapPair
    · intro i hi
      have e := hz _ (h.pair hi)
      apply hs.soft.pay e.file ha
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      trop [e.value hx (at_depth ht), hs.run.one_le (at_depth ht), ha]
  through {x R t u} hx ht hu := by
    rw [mul_div_assoc]
    have ni (t) (ht : s.run.At R t) : NearlyInternalOn (fun i => Z i (t, x)) g.keys :=
      hn.holdRight (y := (t, x)) ⟨ht.mem, hx⟩
    exact h.total_fee (ni t ht) (ni u hu) fun i hi => (hz i hi).through hx ht hu

end Grid.Good

/-- Coefficients indexed by cells and labels. -/
abbrev Tab := Cell → AsymptoticVector3 → 𝓡

/-- Account for static grid coefficients. Like `Paid`, but before flattening. -/
structure Tallied (s : Scene) (W : Set AsymptoticVector3) (g : Grid) (w : Tab) (A : ℝ) : Prop where
  price : 0 ≤ A
  ni : NearlyInternalOn (fun p => w p.1 p.2) (g.keys ×ˢ s.run.Ω)
  loan : ∀ i ∈ g.keys, MovingDomain.LineExtensionBound (s.run.land W) (w i) A

namespace Tallied
variable {s : Scene} {W : Set AsymptoticVector3} {g : Grid}
  {u v : Tab} {A B : ℝ} (h : Tallied s W g u A)
include h

theorem mono (ha : A ≤ B) : Tallied s W g u B :=
  ⟨h.price.trans ha, h.ni, fun _ hi => (h.loan _ hi).mono ha⟩

theorem here {x} (hx : x ∈ s.run.Ω) :
    NearlyInternalOn (fun i => u i x) g.keys :=
  h.ni.holdRight hx

theorem bound {i x} (hi : i ∈ g.keys) (hx : x ∈ s.run.Ω) :
    ‖u i x‖ ≤ A := (h.loan _ hi).bound hx

theorem add (k : Tallied s W g v B) :
    Tallied s W g (fun i x => u i x + v i x) (max A B) :=
  ⟨h.price.trans (le_max_left ..), h.ni.add k.ni,
    fun _ hi => (h.loan _ hi).add (k.loan _ hi)⟩

theorem neg :
    Tallied s W g (fun i x => -u i x) A :=
  ⟨h.price, h.ni.neg, fun _ hi => (h.loan _ hi).neg⟩

theorem mul (k : Tallied s W g v B) :
    Tallied s W g (fun i x => u i x * v i x) (A * B) :=
  ⟨mul_nonneg h.price k.price, h.ni.mul k.ni,
    fun _ hi => (h.loan _ hi).mul (k.loan _ hi)⟩

section

omit h

theorem indexed (s W) (ha : 0 ≤ A) {f : Cell → 𝓡} (hf : NearlyInternalOn f g.keys)
    (hb : ∀ i ∈ g.keys, ‖f i‖ ≤ A) :
    Tallied s W g (fun i _ => f i) A :=
  ⟨ha, hf.liftLeft, fun _ hi => (LineExtensionBound.const ..).mono (hb _ hi)⟩

theorem const (s W g) (c : 𝓡) :
    Tallied s W g (fun _ _ => c) ‖c‖ :=
  ⟨norm_nonneg _, NearlyInternalOn.const _, fun _ _ => LineExtensionBound.const ..⟩

theorem zero (ha : 0 ≤ A) :
    Tallied s W g (fun _ _ => 0) A :=
  (const ..).mono (by simpa)

end

end Tallied

abbrev Row := Cell → StressField

/-- Stress linear combination with static coefficients. -/
def Grid.emit (g : Grid) (Z : Row) (u : Tab) : StressField :=
  fun p => g.total (fun i => u i p.2 • Z i p)

variable [p : Params] {s : Scene} {c : Charge} {δ : ℝ} {W : Set AsymptoticVector3} {g : Grid}

/-- Grid of stresses with individual entries and enough regularity to allow summing. -/
structure Tuned (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3)
    (g : Grid) (Z : Row) (A : ℝ) : Prop where
  price : 0 ≤ A
  ni : NearlyInternalOn (fun p => Z p.1 p.2) (g.keys ×ˢ (s.run.U ×ˢ s.run.Ω))
  entry : ∀ i ∈ g.keys, Entry s δ W (Z i) A

namespace Tuned
variable {Z : Row} {A B C : ℝ} {u v : Tab} (h : Tuned s δ W g Z A)
include h

/-- Put the stress combination into protocol. -/
theorem emit (hg : g.Good) (hs : Session s c δ W)
    (hu : Tallied s W g u B) :
    Entry s δ W (g.emit Z u) (‖g.size‖ * (B * A)) := by
  apply hg.entry (Z := fun i p => u i p.2 • Z i p) hs _ (mul_nonneg hu.price h.price)
  · intro i hi
    have e := h.entry i hi
    refine ⟨((Session.static (hu.loan i hi).filed).loan.smul e.file.loan).filed,
      fun hx ht hv => ?_⟩
    trop [e.through hx ht hv, hu.bound hi hx, h.price, hu.price, hs.run.one_le ht]
  · exact (hu.ni.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
      (fun _ hp => ⟨hp.1, hp.2.2⟩)).smul h.ni

variable {x : AsymptoticVector3} {t : 𝓡}

theorem here (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    NearlyInternalOn (fun i => Z i (t, x)) g.keys :=
  h.ni.holdRight (y := (t, x)) ⟨ht, hx⟩

variable (hg : g.Good) (hu : Tallied s W g u B)
include hg hu

theorem emit_add (hv : Tallied s W g v C) (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    g.emit Z (fun i x => u i x + v i x) (t, x) =
      g.emit Z u (t, x) + g.emit Z v (t, x) := by
  have k := h.here hx ht
  simp only [Grid.emit, add_smul]
  exact hg.add ((hu.here hx).smul k) ((hv.here hx).smul k)

theorem column_emit (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    column s (g.emit Z u) (t, x) =
      g.total (fun i => u i x • column s (Z i) (t, x)) := by
  rw [column, Grid.emit, hg.total_mulVec ((hu.here hx).smul (h.here hx ht))]
  simp only [column, smul_mulVec]

theorem level_emit (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    level s (g.emit Z u) (t, x) =
      g.total (fun i => u i x • level s (Z i) (t, x)) := by
  change _ ⬝ᵥ column s (g.emit Z u) (t, x) = _
  rw [h.column_emit hg hu hx ht]
  have k : NearlyInternalOn (fun i => column s (Z i) (t, x)) g.keys :=
    (h.here hx ht).mulVec (NearlyInternalOn.const _)
  rw [hg.total_dot ((hu.here hx).smul k)]
  simp only [level, axial, column, dotProduct_smul]

end Tuned

omit [Params] in
theorem Grid.emit_zero (g : Grid) (Z) :
    g.emit Z (fun _ _ => 0) = fun _ => 0 := by
  funext p
  simp [emit, total]

/-- Internal convex partition across the slope grid. -/
structure Partition (g : Grid) (w : Cell → 𝓡) : Prop where
  ni : NearlyInternalOn w g.keys
  nonneg : ∀ i ∈ g.keys, 0 ≤ w i
  total : g.total w = 1

namespace Partition

variable {w : Cell → 𝓡} (h : Partition g w) (hg : g.Good)
include h hg

theorem const {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] (x : E) :
    g.total (fun i => w i • x) = x := by
  rw [hg.scale h.ni, h.total, one_smul]

/-- With a positive partition, the usual price proportional to grid size
is not incurred (even for any errors dominated cellwise by partition weights). -/
theorem bound {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : Cell → E} {A : ℝ} (ha : 0 ≤ A) (hf : NearlyInternalOn f g.keys)
    (hb : ∀ i ∈ g.keys, ‖f i‖ ≤ A * ‖w i‖) :
    ‖g.total f‖ ≤ A := by
  rw [← mul_one A, ← norm_one (α := 𝓡), ← h.total]
  exact norm_isum_le_norm_isum (hg.flat hf) (hg.flat h.ni)
    (fun _ hi => h.nonneg _ (hg.pair hi)) ha (fun _ hi => hb _ (hg.pair hi))

end Partition

end Summing

section Packing

/-!
## Packing signed sleeve weights into books

The single-template calculations now work on a static grid. Each
grid cell is a template (four-stroke prefix and a probe key).
In the receipt the tilt samples give three actual atoms per cell.

-/

variable [Scale]

open Route
open scoped Rates

theorem TiltCode.center : TiltCode 0 := .inl rfl
theorem TiltCode.plus : TiltCode 1 := .inr (.inl rfl)
theorem TiltCode.minus : TiltCode (-1) := .inr (.inr rfl)

/-- Fixed atom data except tilt. -/
structure Template where
  key : Fin 4 → 𝓡
  rate : Fin 4 → AsymptoticVector3 → 𝓡
  j : 𝓡

/-- A stock family of stress panels on the grid. Centering and all other uses
of time or target in synthesis will be in how we *weight* these atoms. -/
structure Sleeve (s : Scene) (l : Lattice) where
  g : Grid
  get : Cell → Template

variable {s : Scene} {l : Lattice}

namespace Sleeve

section
variable (d : Sleeve s l)

def atom (c : 𝓡) (i : Cell) : Atom :=
  ⟨(d.get i).key, (d.get i).rate, (d.get i).j, c⟩

def raw (c : 𝓡) : Row := fun i => s.sound l (d.atom c i)

def ρ (i) := l.angle (d.get i).j

def panel (i : Cell) (x : AsymptoticVector3) : Panel :=
  ⟨d.ρ i, fun c t => d.raw c i (t, x)⟩

def lin : Row := fun i p => first (d.ρ i) (fun c => d.raw c i p)

def quad : Row := fun i p => second (d.ρ i) (fun c => d.raw c i p)

/-- Cell coefficient after folding the second difference. -/
def factor (i) := (2 * d.ρ i ^ 2)⁻¹

def page (c : 𝓡) (reserve : Tab) : Album :=
  ⟨d.g.book (d.atom c), d.g.weights reserve⟩

/-- Assemble inventory as three pages of atoms (+ tilt, − tilt, zero tilt).
Same reserve on each; it counts only on the first two. -/
def album (reserve : Tab) : Album :=
  ((d.page 1 reserve).join (d.page (-1) reserve)).join (d.page 0 reserve)

/-- Coefficient at tilt −1 for producing secants. -/
def minus (v : Tab) : Tab := fun i x => d.factor i * v i x

/-- Coefficient at tilt +1 for producing secants. (Center balances these.) -/
def plus (u v : Tab) : Tab :=
  fun i x => (d.ρ i)⁻¹ * u i x + d.minus v i x

end

variable [p : Params]

/-- A sleeve at price A (through cap for secants). -/
structure Good (d : Sleeve s l) (c : Charge) (A : ℝ) : Prop where
  scene : s.Good
  lattice : l.Good
  grid : d.g.Good
  price : 0 ≤ A
  ink {b} : TiltCode b → AtomArray d.g.keys s.run.Ω l (d.atom b)
  rate {i} : i ∈ d.g.keys → ∀ j, MovingDomain.LineExtensionBound
    (s.run.land (ball 404.5)) ((d.get i).rate j) (cost 325)
  clear {i x} : i ∈ d.g.keys → x ∈ s.run.Ω → c.vort x + ∑ j, (d.get i).rate j x = 0
  safe {i x} : i ∈ d.g.keys → x ∈ s.run.Ω → (d.panel i x).Safe s.run A
  file {δ i} : s.Wide δ → i ∈ d.g.keys → PanelFiles s.run δ 5 (d.panel i)

namespace Good
variable {d : Sleeve s l} {c : Charge} {A : ℝ} (h : d.Good c A) {i : Cell} {b : 𝓡}
include h

theorem probe (hi : i ∈ d.g.keys) : (d.get i).j ∈ l.keys :=
  ((h.ink .center).atoms _ hi).probe

theorem slow (hb : TiltCode b) :
    SlowBook s l c (d.g.book (d.atom b)) where
  valid := h.grid.valid (h.ink hb)
  rates _ hi := h.rate (h.grid.pair hi)
  cleared _ hi _ _ hx := h.clear (h.grid.pair hi) hx

variable [Separated p]

theorem angle (hi : i ∈ d.g.keys) : ‖d.ρ i‖ = (cost 365)⁻¹ :=
  h.lattice.angle (h.probe hi)

theorem ne (hi : i ∈ d.g.keys) : d.ρ i ≠ 0 :=
  (h.lattice.angle_pos (h.probe hi)).ne'

theorem factor_pos (hi : i ∈ d.g.keys) : 0 < d.factor i :=
  inv_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (h.ne hi)))

theorem factor_size (hi : i ∈ d.g.keys) :
    ‖d.factor i‖ = cost 365 ^ 2 := by
  unfold factor
  trop [h.angle hi]

theorem ni_ρ : NearlyInternalOn d.ρ d.g.keys :=
  (NearlyInternalOn.const _).div (Family.ν l (h.ink .center).probe)
    (fun _ hi => (h.lattice.ν_pos (h.probe hi)).ne')

theorem ni_inv : NearlyInternalOn (fun i => (d.ρ i)⁻¹) d.g.keys :=
  h.ni_ρ.inv (fun _ hi => h.ne hi)

theorem ni_factor : NearlyInternalOn d.factor d.g.keys :=
  ((NearlyInternalOn.const _).mul (h.ni_ρ.pow 2)).inv
    (fun _ hi => mul_ne_zero (by norm_num) (pow_ne_zero _ (h.ne hi)))

variable {δ : ℝ} {W : Set AsymptoticVector3}

theorem tally_factor :
    Tallied s W d.g (fun i _ => d.factor i) (cost 365 ^ 2) :=
  Tallied.indexed s W (by tfast) h.ni_factor (fun _ hi => (h.factor_size hi).le)

theorem tally_inv :
    Tallied s W d.g (fun i _ => (d.ρ i)⁻¹) (cost 365) :=
  Tallied.indexed s W (by tfast) h.ni_inv (fun _ hi => by trop [h.angle hi])

theorem ni_raw (hb : TiltCode b) :
    NearlyInternalOn (fun p => d.raw b p.1 p.2) (d.g.keys ×ˢ (s.run.U ×ˢ s.run.Ω)) :=
  (h.ink hb).sound h.scene h.lattice

section
variable (hs : Session s c δ W)
include hs

theorem raw (hi : i ∈ d.g.keys) (hb : ‖b‖ ≤ 1) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (d.raw b i) :=
  (h.file hs.wide hi b hb).restrict (hs.sub (by decide))

theorem lin : Tuned s δ W d.g d.lin A where
  price := h.price
  ni := h.ni_inv.liftLeft.smul ((h.ni_raw .plus).sub (h.ni_raw .center))
  entry _ hi := by
    refine ⟨?_, fun hx ht hu => (h.safe hi hx).lin.through ht hu⟩
    have x := (h.raw hs hi (b := 1) (by simp)).loan
    have y := (h.raw hs hi (b := 0) (by simp)).loan
    exact ((LineExtensionBound.const _ _).smul (x.sub y)).filed

theorem quad : Tuned s δ W d.g d.quad A where
  price := h.price
  ni := by
    have k := h.ni_raw .center
    exact h.ni_factor.liftLeft.smul
      (((h.ni_raw .plus).sub k).sub (k.sub (h.ni_raw .minus)))
  entry _ hi := by
    refine ⟨?_, fun hx ht hu => (h.safe hi hx).quad.through ht hu⟩
    have x := (h.raw hs hi (b := 1) (by simp)).loan
    have y := (h.raw hs hi (b := 0) (by simp)).loan
    have z := (h.raw hs hi (b := -1) (by simp)).loan
    exact ((LineExtensionBound.const _ _).smul ((x.sub y).sub (y.sub z))).filed

end

variable {m : Option ℝ} {u v reserve : Tab}

omit [Separated p] in
private theorem page (hb : TiltCode b)
    (hu : Tallied s W d.g u (cost 365.5))
    (e : b ≠ 0 → ∀ i ∈ d.g.keys, ∀ x ∈ s.run.Ω, Bond m (reserve i x) (u i x)) :
    Receipt s l c m W (d.page b reserve) (d.g.emit (d.raw b) u) := by
  exact ⟨h.slow hb, _, h.grid.paid hu.ni hu.loan,
    fun _ hi hn => e hn _ (h.grid.pair hi), fun x _ t _ => Grid.delivery ..⟩

omit h [Params] in
private theorem fold (i : Cell) (p : 𝓡 × AsymptoticVector3) :
    d.plus u v i p.2 • d.raw 1 i p +
      d.minus v i p.2 • d.raw (-1) i p +
      (-(d.plus u v i p.2 + d.minus v i p.2)) • d.raw 0 i p =
      u i p.2 • d.lin i p + v i p.2 • d.quad i p := by
  simp only [Sleeve.lin, Sleeve.quad, plus, minus, factor, first, second]
  module

private theorem weighted (hb : TiltCode b)
    (hu : Tallied s W d.g u (cost 365.5))
    {x t} (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    NearlyInternalOn (fun i => u i x • d.raw b i (t, x)) d.g.keys :=
  (hu.here hx).smul (show NearlyInternalOn (fun i => d.raw b i (t, x)) d.g.keys from
    (h.ink hb).here h.scene h.lattice hx ht)

variable (hs : Session s c δ W)
include hs

/-- Receipt for a row combination (coefficients u for linear, v for quadratic)
given tilted bond tests. Just the secant definitions cellwise (fold); row sums
are nearly-internal re-summations. -/
theorem receipt (hu : Tallied s W d.g u (cost 350))
    (hv : Tallied s W d.g v (cost 350))
    (he : ∀ i ∈ d.g.keys, ∀ x ∈ s.run.Ω,
      Bond m (reserve i x) (d.minus v i x) ∧ Bond m (reserve i x) (d.plus u v i x)) :
    Receipt s l c m W (d.album reserve)
      (fun p => d.g.emit d.lin u p + d.g.emit d.quad v p) := by
  have wm : Tallied s W d.g (d.minus v) (cost 365.5) :=
    (h.tally_factor.mul hv).mono (by tfast)
  have wp : Tallied s W d.g (d.plus u v) (cost 365.5) :=
    ((h.tally_inv.mul hu).add wm).mono (by tfast)
  have wz := (wp.add wm).neg.mono (le_of_eq (max_self _))
  refine (Receipt.add h.scene h.lattice (Receipt.add h.scene h.lattice
    (h.page .plus wp (fun _ i hi x hx => (he i hi x hx).2))
    (h.page .minus wm (fun _ i hi x hx => (he i hi x hx).1)))
    (h.page .center wz (fun hn => (hn rfl).elim))).congr ?_
  intro x hx t ht
  have p := h.weighted .plus wp hx ht
  have q := h.weighted .minus wm hx ht
  unfold Grid.emit
  rw [← h.grid.add p q, ← h.grid.add (p.add q) (h.weighted .center wz hx ht),
    ← h.grid.add ((hu.here hx).smul ((h.lin hs).here hx ht))
      ((hv.here hx).smul ((h.quad hs).here hx ht))]
  exact h.grid.congr fun i _ => fold i (t, x)

end Good
end Sleeve

variable [p : Params]

abbrev mark (q : ℚ) : 𝓡 := cpowN (p.B q)
theorem mark_pos (q : ℚ) : 0 < mark q := cpowN_pos _

/-- Universal positivity slack; no need to select signs by label. -/
abbrev penny : 𝓡 := (mark 340)⁻¹

theorem penny_pos : 0 < penny := inv_pos.mpr (mark_pos _)

def padded (w : Tab) : Tab := fun i x => w i x + penny

namespace Sleeve

/-- Reserve for padded receipts: v is the reference (nonnegative) quadratic
coefficient; work may perturb v under tracking. -/
def paddedAlbum (d : Sleeve s l) (v : Tab) :=
  d.album (d.minus (padded v))

/-- The price in actual stress of adding penny to every quadratic coefficient. -/
def cushion (d : Sleeve s l) := d.g.emit d.quad (fun _ _ => penny)

namespace Good

variable [Separated p] {c : Charge} {m : Option ℝ}
variable {d : Sleeve s l} {A : ℝ} (h : d.Good c A)
include h

/-- Key padding argument. Quadratic coefficient (after conversion to atom weight)
gains two inverse tilt steps while linear gains only one; even the padding penny
alone overwhelms any cost-350 linear issue. So the reference reserve is strictly
positive, and both tilted weights can honor their bonds.

Here x is a nonnegative reference quadratic coefficient (before padding),
y a requested quadratic coefficient tracked against x, z a converted linear weight. -/
private theorem protect (hm : Ticket m) {i} (hi : i ∈ d.g.keys)
    {x y z : 𝓡} (hx : 0 ≤ x) (ht : Tracks m x y) (hz : ‖z‖ ≤ cost 365 * cost 350) :
    Bond m (d.factor i * (x + penny)) (z + d.factor i * (y + penny)) := by
  have f := h.factor_size hi
  have e := norm_add_of_nonneg hx penny_pos.le
  cases m with
  | none =>
    change y = x at ht
    subst y
    have a := mul_pos (h.factor_pos hi) (add_pos_of_nonneg_of_pos hx penny_pos)
    have b : ‖z‖ < ‖d.factor i * (x + penny)‖ := by trop [e, f, hz]
    have u : ‖d.factor i * (x + penny)‖ ≤ ‖z + d.factor i * (x + penny)‖ := by trop [b]
    refine ⟨u, ?_, by trop [u, e, f]⟩
    rw [add_comm, ← neg_lt_iff_pos_add]
    exact col_lt a.le (by rwa [norm_neg])
  | some L =>
    change ‖y‖ ≤ _ at ht
    unfold Bond
    trop [hm L rfl, ht, e, f, hz]

variable {δ : ℝ} {W : Set AsymptoticVector3} {u v r : Tab}
  (hs : Session s c δ W)
include hs

theorem cushion (ha : A ≤ cost 325) :
    Entry s δ W d.cushion (cost 339)⁻¹ :=
  ((h.quad hs).emit h.grid hs (Tallied.const ..)).mono
    (by trop [ha, h.price, h.grid.price])

/-- Now only the secant costs and nonnegative tracking remain as tests.
The delivered stress adds a fixed cushion. -/
theorem padded_receipt (hm : Ticket m)
    (hu : Tallied s W d.g u (cost 350))
    (hv : Tallied s W d.g v (cost 350))
    (hr : ∀ i ∈ d.g.keys, ∀ x ∈ s.run.Ω,
      0 ≤ r i x ∧ Tracks m (r i x) (v i x)) :
    Receipt s l c m W (d.paddedAlbum r)
      (fun p => d.g.emit d.lin u p + d.g.emit d.quad v p + d.cushion p) := by
  have hw := Tallied.const s W d.g penny
  have hvp : Tallied s W d.g (padded v) (cost 350) :=
    (hv.add hw).mono (by trop [])
  refine (h.receipt hs hu hvp ?_).congr ?_
  · intro i hi x hx
    obtain ⟨a, b⟩ := hr i hi x hx
    constructor
    · rw [← zero_add (d.minus (padded v) i x)]
      exact h.protect hm hi a b (by trop [])
    · exact h.protect hm hi a b (z := (d.ρ i)⁻¹ * u i x)
        (by trop [h.angle hi, hu.bound hi hx])
  · intro x hx t ht
    rw [add_assoc]
    exact congrArg (_ + ·) ((h.quad hs).emit_add h.grid hv hw hx ht)

end Good
end Sleeve

/-! ### Reduction of both block constructions

We now need only an accurate issue from the appropriate secant, and the
axial nonnegative tracking condition. In each case the stress produced
is that secant issue plus the small cushion; both terms have protocol
entries at their own prices; combine entries and bound cushion impact on
the block target. -/

theorem Sleeve.Good.ax [Separated p]
    {c : Charge} {d : Sleeve s l}
    (h : d.Good c (cost 317.1)) (r : Tab)
    (play : ∀ {δ W m Z}, Session s c δ W → Ticket m → Ask s c δ W m Z →
      ∃ v, Tallied s W d.g v (cost 317.5 / ‖d.g.size‖) ∧
        (∀ i ∈ d.g.keys, ∀ x ∈ s.run.Ω, 0 ≤ r i x ∧ Tracks m (r i x) (v i x)) ∧
        ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
          ‖level s (d.g.emit d.quad v) (t, x) - level s Z (t, x)‖ ≤ (cost 316.85)⁻¹) :
    AxBlock s l c (d.paddedAlbum r) := by
  intro δ W m Z hs hm hz
  obtain ⟨v, hv, hr, e⟩ := play hs hm hz
  have a := h.padded_receipt hs hm (Tallied.zero (by tfast)) (hv.mono (by trop [h.grid.large])) hr
  simp only [Grid.emit_zero, zero_add] at a
  have b := (h.quad hs).emit h.grid hs hv
  have c' := h.cushion hs (by tfast)
  refine ⟨_, a, (b.mono (by trop [h.grid.large])).add (c'.mono (by tfast)), ?_⟩
  intro x hx t ht
  simp only [level, axial, add_mulVec, dotProduct_add]
  rw [add_sub_right_comm]
  have g := h.scene.poise hx (at_depth ht) (at_depth ht)
  have k := e x hx t ht
  simp only [level, axial] at k
  trop [k, c'.value hx (at_depth ht), fee_left g.hat_d, g.depth]

theorem Sleeve.Good.mix [Separated p]
    {c : Charge} {d : Sleeve s l}
    (h : d.Good c (cost 320.1)) {i : 𝓡}
    (play : ∀ {δ W V}, Session s c δ W → Drives s δ W V →
      ∃ u, Tallied s W d.g u (cost 320.5 / ‖d.g.size‖) ∧
        ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
          ‖column s (d.g.emit d.lin u) (t, x) - swell s (l.b i) V (t, x)‖ ≤ (cost 316.6)⁻¹) :
    MixBlock s l c i (d.paddedAlbum (fun _ _ => 0)) := by
  intro δ W m V hs hm hv
  obtain ⟨u, hu, e⟩ := play hs hv
  have hr : Tracks m 0 0 := by cases m <;> simp [Tracks]
  have a := h.padded_receipt hs hm (hu.mono (by trop [h.grid.large]))
    (Tallied.zero (by tfast)) (r := fun _ _ => 0) (fun _ _ _ _ => ⟨le_rfl, hr⟩)
  simp only [Grid.emit_zero, add_zero] at a
  have b := (h.lin hs).emit h.grid hs hu
  have c' := h.cushion hs (by tfast)
  refine ⟨_, a, (b.mono (by trop [h.grid.large])).add (c'.mono (by tfast)), ?_⟩
  intro x hx t ht
  simp only [column, add_mulVec]
  rw [add_sub_right_comm]
  have g := h.scene.poise hx (at_depth ht) (at_depth ht)
  have k := e x hx t ht
  simp only [column] at k
  trop [k, c'.value hx (at_depth ht), fee_left g.hat_d, g.depth]

end Packing

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
