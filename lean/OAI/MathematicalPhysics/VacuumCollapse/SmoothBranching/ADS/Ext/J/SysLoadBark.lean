module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadCane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Rules for profiles in mixed bands

API for manipulation of the bands of `Load.Lit` and `Load.Cane`
(ADS jbelt).

* `Stage.Bark`: behavior under linear operations. Some convenient
  tests and width readings that apply equally well to soft or hard
  profiles as appropriate.
* `Book.Bark`: the mixed bands with book frequencies close under
  multiplication. As in the manuscript, localization handles the
  combinatorial label issue in this assertion. Also broad estimates.

Use `hs.bark` (given valid stage) or `hb.bark hs` (with also valid book).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section

variable [Request] [Design] [Forecast] [Zoom]

namespace Params

variable (p : Params)

/-- The field is supported in the garth. -/
def Stored {A : Type} [Zero A] (f : K4 → A) : Prop :=
  ∀ X, f X ≠ 0 → X 2 ∈ p.garth

/-- Offset price for `Cane` rules. -/
abbrev seed (δ : K) : Prop := Price (-p.fy (40 * p.b')) δ

theorem Rad.anti {p : Params} {Z Z' : Set K} {d : K} {r : ℝ}
    (h : p.Rad Z d r) (hz : Z' ⊆ Z) : p.Rad Z' d r :=
  ⟨h.sill, h.far, fun hd z hm => h.site hd z (hz hm)⟩

end Params

namespace Stage

variable {s : Stage}
variable {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A]
variable {Z Z' : Set K} {l : Label} {f : K4 → A}

theorem Lit.mono (h : s.Lit Z l f) (hz : Z ⊆ Z') : s.Lit Z' l f :=
  ⟨h.reg, h.flo, h.hard, fun hq d r hd hr => h.soft hq d r hd (hr.anti hz)⟩

theorem lit_of_hard (h : s.hard l f) (hq : l.q ≠ 0) : s.Lit Z l f :=
  ⟨h.reg, h.flo, fun _ => h, fun e => (hq e).elim⟩

end Stage

/-! ## Tests near the junction -/

namespace Stage
variable (s : Stage)

-- Coordinate statements for the soft test. We keep scalar elementary
-- operations in `Bark`; for coordinate statements any output shape is OK.

structure Aperture : Prop where
  wide (Z : Set K) (d : K) : s.Rad Z d s.bandN
  easing {Z : Set K} {d : K} {r : ℝ} :
    s.Rad Z d r → s.fy (s.β - (1 - s.β) / 2) ≤ r ∧ Low r (1 + |d|)
  nudge {Z : Set K} {d d' : K} {r : ℝ} :
    s.Rad Z d r → Price (r - s.fy (0.01 * s.w)) (d' - d) → s.Rad Z d' r
  /-- If good even at fixed normal coordinate. -/
  of_shell {A : Type} [Arcs A] {f : K4 → A} :
    (∀ x u : K, x ∈ s.garth →
      Hol (onSlice f) (disc s.sill x ×ˢ disc s.bandN u)) →
    ∀ d r, d ∈ s.garth → s.sill ≤ r → s.LitAt d r f
  /-- If lit, a width on the slice at the center or far out. -/
  edge {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A]
      {f : K4 → A} {Z : Set K} {l : Label} :
    s.Lit Z l f → l.q = 0 →
    ∀ x u, x ∈ s.garth → (Price 0 x ∨ ¬ Price (-s.pitchR) x) →
      Hol (onSlice f) (disc s.bandN x ×ˢ disc s.bandN u)
  full {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A]
      {f : K4 → A} {Z : Set K} {l : Label} :
    s.Lit Z l f → s.Stored f →
    Profile l f ∧ (l.q = 0 → ∀ d r, s.Rad Z d r → s.LitAt d r f)

/-- Linear operations on lit fields. -/
structure Bark : Prop extends s.Aperture where
  matrix {ι κ : Type} [Finite ι] [Finite κ]
      {Z : Set K} {l : Label} {f : K4 → Matrix ι κ KC} :
    s.Lit Z l f ↔ ∀ i j, s.Lit Z l (fun X => f X i j)
  zero (Z : Set K) (l : Label) :
    s.Lit Z l (fun _ => (0 : KC))
  add {Z : Set K} {l : Label} {f g : K4 → KC} :
    s.Lit Z l f → s.Lit Z l g → s.Lit Z l (fun X => f X + g X)
  smul {Z : Set K} {l : Label} {f : K4 → KC} (c : KC) :
    s.Lit Z l f → s.Lit Z l (fun X => c * f X)
  star {Z : Set K} {l : Label} {f : K4 → KC} :
    s.Lit Z l f → s.Lit Z (-l) (fun X => conj (f X))
  reversal {Z : Set K} {l : Label} {f : K4 → KC} :
    s.Lit Z l f → s.Lit Z (-l) (fun X => f (rev X))
  diff {Z : Set K} {l : Label} {f : K4 → KC} (h : K4) :
    s.Lit Z l f → s.Lit Z l (fun X => difZ f X h)
  integral {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite]
      {Z : Set K} {l : Label} {f : I → K4 → KC} :
    LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ) →
    Reg (fun X => ∫ᶻ i, f i X ∂μ) →
    (∀ i ∈ μ.set, s.Lit Z l (f i)) → s.Lit Z l (fun X => ∫ᶻ i, f i X ∂μ)

end Stage

/-! ## Phase convention for stripped profiles

Useful in the proof of multiplication, and for transferring widths to
chamber fields.
-/

def Plane.twig (p : Plane) (σ : K) : K := difZ p.ξ σ 1 * p.ξ σ
def Plane.bough (p : Plane) (σ : K) : K := p.twig σ + p.W σ
def Label.strut (l : Label) : K := l.q * l.pitch ^ 2 / 2

/-- Carrier to strip. For hard charge, corresponds to centering at
pitch; leaves an envelope independent of Y,U. In Penrose
coordinates take d = x / ξ(σ).
-/
def Plane.scar (p : Plane) (l : Label) (Y U d σ : K) : K :=
  l.q * U + l.b * Y + l.b * d * p.twig σ - l.strut * p.bough σ

/-- Energy localization of a profile, stated at adjusted radius d. -/
def Params.Energy (p : Params) (l : Label) (d : K) : Prop :=
  Price (-p.bandN) (l.q * (d - l.pitch) ^ 2)

namespace Stage
variable (s : Stage)

/-- Stripped section. -/
def sparedSlice (l : Label) (f : K4 → KC) (z : K × K) : KC :=
  KC.phase (-s.scar l 0 0 z.1 z.2) * f (s.nook z)

/-- Common band character for both soft and hard charges. -/
structure Spared (Z : Set K) (l : Label) (f : K4 → KC) : Prop where
  energy (X) : f X ≠ 0 → s.Energy l (X 2 / s.ξ (X 3))
  hol {d r} : d ∈ s.garth → s.Rad Z d r → ∀ σ,
    Hol (s.sparedSlice l f) (disc r d ×ˢ disc s.bandN σ)

end Stage

/-! ## Book geometry -/

namespace Book

variable (b : Book) (s : Stage)

/-- Nonlinear operations and widths. -/
structure Bark : Prop where
  stage : s.Bark
  star {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → b.Cane s m.flip (-δ) (fun X => conj (f X))
  reversal {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → b.Cane s m.flip (-δ) (fun X => f (rev X))
  wave {δ : K} : s.seed δ → b.Cane s 0 δ (fun X => KC.phase (δ * s.frame.t X))
  mul {m n : Ink b.Wave} {δ ε : K} {f g : K4 → KC} :
    b.Cane s m δ f → b.Cane s n ε g → s.seed δ → s.seed ε →
    (m + n).card ≤ s.shelves → b.Cane s (m + n) (δ + ε) (fun X => f X * g X)
  near {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → s.seed δ → m.card ≤ s.shelves → (b.tine s m δ).q ≠ 0 →
    s.Stored f ∧ ∀ X, f X ≠ 0 → Price (-s.pitchR) (X 2)
  centered {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → s.seed δ → m.card ≤ s.shelves →
    ∀ y X, Price (-s.fy 0.01) y → Price 0 (X 2) →
      Hol (s.centered y f) (disc s.bandN X)
  centered_lifts {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → ∀ y, Lifts (s.centered y f)
  broad {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → s.seed δ → m.card ≤ s.shelves →
    ∀ X, X 2 ∈ s.garth → Hol f (disc s.bandR X)
  uniform {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Cane s m δ f → s.seed δ → m.card ≤ s.shelves →
    s.Stored f → UniformZ s.bandR f

  /- Carrier estimates -/

  spared_iff {m : Ink b.Wave} {δ : K} {f : K4 → KC} :
    b.Sector s m → s.seed δ → m.card ≤ s.shelves →
    Reg f → Flo (b.tine s m δ) f →
    (s.Spared (b.sites s) (b.tine s m δ) f ↔ b.Cane s m δ f)
  energy_radius {m : Ink b.Wave} {δ d : K} :
    b.Sector s m → s.seed δ → m.card ≤ s.shelves →
    let l := b.tine s m δ
    l.q ≠ 0 → s.Energy l d →
    Price (-s.pitchR) d ∧
    ∀ r, s.Rad (b.sites s) d r ↔ Low (r - s.bandN) (1 + |d - l.pitch|)
  interference {m n : Ink b.Wave} {δ ε d : K} :
    b.Sector s m → b.Sector s n → s.seed δ → s.seed ε → (m + n).card ≤ s.shelves →
    let l := b.tine s m δ
    let l' := b.tine s n ε
    let l'' := b.tine s (m + n) (δ + ε)
    s.Energy l d → s.Energy l' d →
      b.Sector s (m + n) ∧ s.Energy l'' d ∧ Price (-s.bandN) (l''.strut - l.strut - l'.strut)

end Book
end

class BarkTheory : Prop where
  lit [Request] [Design] [Forecast] [Zoom] {s : Stage} :
    s.Valid → s.Bark
  cane [Request] [Design] [Forecast] [Zoom] {s : Stage} {b : Book} :
    s.Valid → b.Valid s → b.Bark s

variable [Request] [Design] [Forecast] [Zoom] {s : Stage} {b : Book}

theorem Stage.Valid.bark [BarkTheory] (hs : s.Valid) : s.Bark :=
  BarkTheory.lit hs

theorem Book.Valid.bark [BarkTheory] (hb : b.Valid s) (hs : s.Valid) : b.Bark s :=
  BarkTheory.cane hs hb

/-! ## Additional methods -/

namespace Stage.Bark

variable (S : s.Bark) {Z : Set K} {l : Label} {f g : K4 → KC}

include S

theorem neg (hf : s.Lit Z l f) : s.Lit Z l (fun X => -f X) := by
  simpa only [neg_one_mul] using S.smul (-1) hf

theorem sub (hf : s.Lit Z l f) (hg : s.Lit Z l g) :
    s.Lit Z l (fun X => f X - g X) := by
  simp only [sub_eq_add_neg]
  exact S.add hf (S.neg hg)

theorem sum {I : Type} {u : Finset I} {w : I → K4 → KC}
    (hw : ∀ i ∈ u, s.Lit Z l (w i)) :
    s.Lit Z l (fun X => ∑ i ∈ u, w i X) := by
  classical
  induction u using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using S.zero Z l
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact S.add (hw _ (Finset.mem_insert_self ..))
      (ih fun j hj => hw _ (Finset.mem_insert_of_mem hj))

end Stage.Bark

namespace Book.Bark

variable (B : b.Bark s) {m : Ink b.Wave} {δ : K} {f g : K4 → KC}

include B

omit B in
private theorem sector {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A] {f : K4 → A}
    (hf : b.Cane s m δ f) (h : ¬ b.Sector s m) : f = fun _ => 0 :=
  of_not_not fun hn => h (hf.sector hn)

theorem zero (m : Ink b.Wave) (δ : K) :
    b.Cane s m δ (fun _ => (0 : KC)) :=
  ⟨B.stage.zero _ _, fun h => (h rfl).elim⟩

theorem add (hf : b.Cane s m δ f) (hg : b.Cane s m δ g) :
    b.Cane s m δ (fun X => f X + g X) := by
  refine ⟨B.stage.add hf.toLit hg.toLit, fun h => ?_⟩
  by_contra hn
  apply h
  rw [sector hf hn, sector hg hn]
  simp only [add_zero]
  rfl

theorem smul (z : KC) (hf : b.Cane s m δ f) :
    b.Cane s m δ (fun X => z * f X) := by
  refine ⟨B.stage.smul z hf.toLit, fun h => ?_⟩
  by_contra hn
  apply h
  rw [sector hf hn]
  simp only [mul_zero]
  rfl

theorem neg (hf : b.Cane s m δ f) : b.Cane s m δ (fun X => -f X) := by
  simpa only [neg_one_mul] using B.smul (-1) hf

theorem sub (hf : b.Cane s m δ f) (hg : b.Cane s m δ g) :
    b.Cane s m δ (fun X => f X - g X) := by
  simp only [sub_eq_add_neg]
  exact B.add hf (B.neg hg)

theorem sum {I : Type} {u : Finset I} {w : I → K4 → KC}
    (hw : ∀ i ∈ u, b.Cane s m δ (w i)) :
    b.Cane s m δ (fun X => ∑ i ∈ u, w i X) := by
  classical
  induction u using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using B.zero m δ
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact B.add (hw _ (Finset.mem_insert_self ..))
      (ih fun j hj => hw _ (Finset.mem_insert_of_mem hj))

theorem diff (h : K4) (hf : b.Cane s m δ f) :
    b.Cane s m δ (fun X => difZ f X h) := by
  refine ⟨B.stage.diff h hf.toLit, fun hn => ?_⟩
  by_contra hs
  apply hn
  rw [sector hf hs]
  simp only [difZ_const]
  rfl

theorem integral {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite] {f : I → K4 → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (hr : Reg (fun X => ∫ᶻ i, f i X ∂μ))
    (h : ∀ i ∈ μ.set, b.Cane s m δ (f i)) :
    b.Cane s m δ (fun X => ∫ᶻ i, f i X ∂μ) := by
  refine ⟨B.stage.integral hf hr (fun i hi => (h i hi).toLit), fun hn => ?_⟩
  by_contra hs
  apply hn
  funext X
  simp only [Pi.zero_apply]
  rw [← integralZ_zero μ]
  exact integralZ_congr fun i hi => congrFun (sector (h i hi) hs) X

theorem matrix {ι κ : Type} [Finite ι] [Finite κ] {f : K4 → Matrix ι κ KC} :
    b.Cane s m δ f ↔ ∀ i j, b.Cane s m δ (fun X => f X i j) := by
  constructor
  · intro hf i j
    refine ⟨B.stage.matrix.mp hf.toLit i j, fun hn => ?_⟩
    by_contra hs
    apply hn
    rw [sector hf hs]
    rfl
  · intro hf
    refine ⟨B.stage.matrix.mpr (fun i j => (hf i j).toLit), fun hn => ?_⟩
    by_contra hs
    apply hn
    funext X
    exact Matrix.ext fun i j => congrFun (sector (hf i j) hs) X

end Book.Bark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
