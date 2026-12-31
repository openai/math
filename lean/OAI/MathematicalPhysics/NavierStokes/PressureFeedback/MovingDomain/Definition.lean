module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds


open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField
open scoped FastCol

section

variable [Scale]

open Filter

def hueBox (launch gate : 𝓡) :=
  Icc launch gate ×ˢ {z : 𝓡 | ‖z‖ < 1}

/-- Postulates on the scalar algebra for one test in a color.
The important features: it contains Tate functions of the disc variable,
returns Tate functions at endpoints, and permits time integration
with **running endpoint** as well as separate parameter operations. -/
structure Hue (a b : 𝓡) where
  le : a ≤ b
  glows : (𝓡 × 𝓡 → 𝓡) → Prop
  congr {f g} : glows f → EqOn g f (hueBox a b) → glows g
  ni {f} : glows f → ∀ z, ‖z‖ < 1 → NearlyInternalOn (fun t => f (t, z)) (Icc a b)
  bounded {f} : glows f → ∃ A, ∀ p ∈ hueBox a b, ‖f p‖ ≤ A
  static {f A} : BDisc f A → glows (fun p => f p.2)
  ends {f} : glows f → ∀ t ∈ ({a, b} : Set 𝓡), ∃ A, BDisc (fun z => f (t, z)) A
  add {f g} : glows f → glows g → glows (fun p => f p + g p)
  mul {f g} : glows f → glows g → glows (fun p => f p * g p)
  prim {f} : glows f → glows (fun p => intervalIntegral a p.1 fun t => f (t, p.2))
  paramCI {f : 𝓡 → 𝓡 × 𝓡 → 𝓡} {c d : 𝓡} {A : ℝ} :
    (∀ x ∈ uIcc c d, glows (f x)) →
    (∀ z, ‖z‖ < 1 → NearlyInternalOn (fun xt => f xt.1 (xt.2, z)) (uIcc c d ×ˢ Icc a b)) →
    (∀ x ∈ uIcc c d, ∀ p ∈ hueBox a b, ‖f x p‖ ≤ A) →
    glows (fun p => intervalIntegral c d fun x => f x p)
  closed {f : ℕ → 𝓡 × 𝓡 → 𝓡} {g} :
    (∀ n, glows (f n)) → TendstoUniformlyOn f g atTop (hueBox a b) → glows g

/-- A family of hue tests, indexed by a range of speeds of traversal. -/
structure Color where
  launch : 𝓡
  gate : 𝓡
  ordered : launch ≤ gate
  width : ℝ
  hue : ∀ {d : 𝓡}, ‖d‖ < width → Hue launch gate

def Color.period (c : Color) := Icc c.launch c.gate

/-- Set up color tests on a domain: evaluate at labels displaced
in a specified direction. -/
structure Sky (X : Type) where
  color : Color
  axis : X
  dom : Set X

variable {X Y : Type}

def Sky.box (S : Sky X) := S.color.period ×ˢ S.dom

variable [AddCommGroup X] [Module 𝓡 X]

/-- Stability of spatial domain under axial shifts through width. -/
def Sky.Stable (S : Sky X) : Prop :=
  ∀ ⦃x⦄, x ∈ S.dom → ∀ ⦃d : 𝓡⦄, ‖d‖ < S.color.width → x + d • S.axis ∈ S.dom

/-- Evaluate along a line of labels, through the prefix. -/
def Sky.line (S : Sky X) (x : X) (d : 𝓡) (p : 𝓡 × 𝓡) :=
  (p.1, x + (p.2 * d) • S.axis)

variable [AddCommGroup Y] [Module 𝓡 Y]

-- Dummy final argument for the jets tactic (which expects an output price to compute).
/-- Vector values in a hue algebra. -/
def Glow {a b : 𝓡} (H : Hue a b) (f : 𝓡 × 𝓡 → Y) (_ : Unit := ()) : Prop :=
  ∀ L : Y →ₗ[𝓡] 𝓡, H.glows fun p => L (f p)

/-- Illuminated: passes all tests in prefix at labels of interest. -/
def Lit (S : Sky X) (f : 𝓡 × X → Y) (_ : Unit := ()) : Prop :=
  ∀ ⦃x⦄, x ∈ S.dom → ∀ ⦃d : 𝓡⦄ (h : ‖d‖ < S.color.width),
    Glow (S.color.hue h) (fun p => f (S.line x d p))

/-- Awake placement: Lit and inverse regularized distance passes Glow
for simultaneous shifts of both points. -/
structure Awake (S : Sky X) (F : 𝓡 × X → AsymptoticVector3) : Prop where
  lit : Lit S F
  dist : ∃ r : ℝ, 0 < r ∧ ∀ δ : 𝓡, δ ≠ 0 → ‖δ‖ < r →
    ∀ x ∈ S.dom, ∀ y ∈ S.dom, ∀ (d : 𝓡) (h : ‖d‖ < S.color.width),
      Glow (S.color.hue h) (fun p =>
        let u := F (S.line x d p) - F (S.line y d p)
        (csqrt (u ⬝ᵥ u + δ ^ 2))⁻¹)

end

/-!
## A simple color for dwell regularity

Besides directional tests, we can certify ordinary temporal bandwidth at
fixed labels with the same machinery, via a second color.

`Dwell` gives the characterization we need for fields **constant**
in the unused disc variable (use axis zero). In the construction
we start with fields separately analytic at the appropriate radii.
-/

section

variable [Scale]

/-- Open-disc bounds within the interval: all lines at rates at most `r`, so
long as they stay in the interval. -/
def SlowTime (a b : 𝓡) (r : ℝ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (f : 𝓡 → Y) : Prop :=
  ∀ t h : 𝓡, ‖h‖ ≤ r → (∀ z : 𝓡, ‖z‖ < 1 → t + z * h ∈ Icc a b) →
    ∃ A, BDisc (fun z => f (t + z * h)) A

/-- Temporal bandwidth via a second color. -/
structure Color.Dwell (c : Color) (r : ℝ) : Prop where
  glow {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
      [FiniteDimensional 𝓡 Y] {Y₀} [Model Y Y₀] [ModelVectorSpace Y Y₀]
      (f : 𝓡 → Y) {d : 𝓡} (h : ‖d‖ < c.width) :
    Glow (c.hue h) (fun p => f p.1) ↔
    NearlyInternalOn f c.period ∧ SlowTime c.launch c.gate r f

/-- Fixed-label tests. -/
theorem Color.Dwell.lit {X Y : Type} [AddCommGroup X] [Module 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [FiniteDimensional 𝓡 Y]
    {Y₀} [Model Y Y₀] [ModelVectorSpace Y Y₀] {S : Sky X} {r : ℝ}
    (hd : S.color.Dwell r) (hw : 0 < S.color.width) (he : S.axis = 0)
    (f : 𝓡 × X → Y) :
    Lit S f ↔ ∀ x ∈ S.dom,
      NearlyInternalOn (fun t => f (t, x)) S.color.period ∧
      SlowTime S.color.launch S.color.gate r (fun t => f (t, x)) := by
  simp only [Lit, Sky.line, he, smul_zero, add_zero]
  constructor
  · intro h x hx
    exact (hd.glow _ (by simpa using hw : ‖(0 : 𝓡)‖ < _)).mp (h hx _)
  · exact fun h _ hx _ hd' => (hd.glow _ hd').mpr (h _ hx)

end

/-!
## Epoch ledger

A regime with potentially one jump of the spatial cap of a ledger.
(In a no-jump case, one can use it even with *no* skies.)
There is a launch and a terminal time, and the clock covers this
interval and some more. Every color used starts at launch and ends
at some time after which we have wide cap through the end. At least
one color allows us to justify a jump (if any).

In such a regime, being filed and illuminated has good algebraic
properties including taking primitives from either end.
-/

section
variable [Scale]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Allowed spatial moves at t. -/
def Ledger.pet (L : MovingDomain.Ledger X) (t : 𝓡) := {v | ‖L.cap t v‖ < 1}

/-- Ledger regime with two widths. See especially `jump`: if needed,
one sky promotion testing all directions of the wider width, modulo
already admissible motions. -/
structure Epoch (L : MovingDomain.Ledger X) (a b : 𝓡) (stars : Set (Sky X)) : Prop where
  ok : L.OK
  start : a ∈ L.clock.dom
  stop : b ∈ L.clock.dom
  le : a ≤ b
  connected : L.clock.dom.OrdConnected
  product : L.dom = L.clock.dom ×ˢ (L.slice a).dom
  mono {t u} : t ∈ L.clock.dom → u ∈ L.clock.dom → t ≤ u → (Ledger.pet L) t ⊆ (Ledger.pet L) u
  dichotomy {t} : t ∈ L.clock.dom → (Ledger.pet L) t =
    (Ledger.pet L) a ∨ (Ledger.pet L) t = (Ledger.pet L) b
  dom {s} : s ∈ stars → s.dom = (L.slice a).dom
  launch {s} : s ∈ stars → s.color.launch = a
  gate {s} : s ∈ stars → s.color.gate ≤ b
  wide {s} : s ∈ stars → (Ledger.pet L) s.color.gate = (Ledger.pet L) b
  width {s} : s ∈ stars → ∀ d : 𝓡, ‖d‖ < s.color.width → d • s.axis ∈ (Ledger.pet L) b
  jump : (Ledger.pet L) a = (Ledger.pet L) b ∨
    ∃ s ∈ stars, ∀ v ∈ (Ledger.pet L) b, ∃ d :
      𝓡, ‖d‖ < s.color.width ∧ v - d • s.axis ∈ (Ledger.pet L) a

/-- Constant spatial widths define the degenerate epoch, with no colors to track. -/
theorem Epoch.fixed {L : MovingDomain.Ledger X} {t : 𝓡} (ok : L.OK) (start : t ∈ L.clock.dom)
    (ord : L.clock.dom.OrdConnected) {D : Set X}
    (product : L.dom = L.clock.dom ×ˢ D)
      (pet : ∀ u ∈ L.clock.dom, Ledger.pet L u = (Ledger.pet L) t) :
    Epoch L t t ∅ where
  ok := ok
  start := start
  stop := start
  le := le_rfl
  connected := ord
  product := by
    have hd : (L.slice t).dom = D := by
      ext x
      change (t, x) ∈ L.dom ↔ _
      rw [product]
      exact and_iff_right start
    rwa [hd]
  mono ht hu _ := (pet _ ht).le.trans (pet _ hu).ge
  dichotomy ht := .inl (pet _ ht)
  dom h := h.elim
  launch h := h.elim
  gate h := h.elim
  wide h := h.elim
  width h := h.elim
  jump := .inl rfl

end

/-!
## Epoch API

Compatibility of skies and ledgers, closure properties of Lit with Filing
(but no particular prices asserted). For proofs see other files.

The base point for `prim` may be the launch (`prim_start`) or any time
after all gates (for instance the terminal time of the epoch).
-/

section
variable [Scale]

def Sky.over {X : Type} (D : Set X) (s : Sky X) := { s with dom := D }

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A sky room with uniform clearance for derivatives. -/
structure Sky.Fit (s : Sky X) (L : MovingDomain.Ledger X) : Prop where
  ok : L.OK
  stable : s.Stable
  sub : s.box ⊆ L.dom
  thick : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s.dom, Metric.ball x r ⊆ s.dom

namespace Epoch

variable {L : MovingDomain.Ledger X} {a b} {stars} (h : Epoch L a b stars)
include h

theorem mk_mem {t x} : (t, x) ∈ L.dom ↔ t ∈ L.clock.dom ∧ x ∈ (L.slice a).dom :=
  iff_of_eq (congrArg ((t, x) ∈ ·) h.product)

theorem slice_dom {t} (ht : t ∈ L.clock.dom) : (L.slice t).dom = (L.slice a).dom :=
  Set.ext fun _ => (mk_mem h).trans (and_iff_right ht)

theorem widest {t} (ht : t ∈ L.clock.dom) : (Ledger.pet L) t ⊆ (Ledger.pet L) b := by
  rcases h.dichotomy ht with e | e
  · rw [e]
    exact h.mono h.start h.stop h.le
  · exact e.subset

theorem narrowest {t} (ht : t ∈ L.clock.dom) : (Ledger.pet L) a ⊆ (Ledger.pet L) t := by
  rcases h.dichotomy ht with e | e
  · exact e.ge
  · rw [e]
    exact h.mono h.start h.stop h.le

theorem move {x} (hx : x ∈ (L.slice a).dom) {v} (hv : v ∈ (Ledger.pet L) b) :
    x + v ∈ (L.slice a).dom := by
  refine ((mk_mem h).mp (h.ok.mem ((mk_mem h).mpr ⟨h.stop, hx⟩)
    (q := (b, x + v)) ⟨h.ok.clock.refl h.stop, ?_⟩)).2
  simp only [add_sub_cancel_left]
  exact hv

theorem stable {s} (hs : s ∈ stars) : s.Stable := by
  intro x hx d hd
  rw [h.dom hs] at *
  exact move h hx (h.width hs d hd)

theorem period {s} (hs : s ∈ stars) : s.color.period ⊆ L.clock.dom := by
  rw [Color.period, h.launch hs]
  exact (Icc_subset_Icc le_rfl (h.gate hs)).trans (h.connected.out h.start h.stop)

theorem gate_mem {s} (hs : s ∈ stars) : s.color.gate ∈ L.clock.dom :=
  period h hs ⟨s.color.ordered, le_rfl⟩

theorem fit_of {s : Sky X} (dom : s.dom = (L.slice a).dom)
    (period : s.color.period ⊆ L.clock.dom) (stable : s.Stable) : s.Fit L := by
  refine ⟨h.ok, stable, ?_, ?_⟩
  · rw [Sky.box, h.product, dom]
    exact prod_mono period Subset.rfl
  · rw [dom]
    obtain ⟨C, hC⟩ := h.ok.upper
    have cp : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
    refine ⟨1 / max C 1, div_pos zero_lt_one cp, fun x hx y hy => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀' cp] at hy
    rw [← add_sub_cancel x y]
    exact move h hx ((hC b h.stop _).trans_lt
      ((mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)).trans_lt hy))

theorem fit {s} (hs : s ∈ stars) : s.Fit L :=
  h.fit_of (h.dom hs) (h.period hs) (h.stable hs)

theorem resize (D : Set X)
    (hD : ∀ x ∈ D, ∀ v ∈ (Ledger.pet L) b, x + v ∈ D) :
    Epoch (L.restrict (L.clock.dom ×ˢ D)) a b (Sky.over D '' stars) := by
  have dom : ((L.restrict (L.clock.dom ×ˢ D)).slice a).dom = D :=
    Set.ext fun _ => and_iff_right h.start
  refine ⟨?_, h.start, h.stop, h.le, h.connected, ?_, h.mono, h.dichotomy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine { h.ok with time := fun hp => hp.1, mem := ?_ }
    intro p q hp e
    refine ⟨h.ok.clock.mem hp.1 e.1, ?_⟩
    rw [← add_sub_cancel p.2 q.2]
    exact hD _ hp.2 _ (widest h hp.1 e.2)
  · rw [dom]; rfl
  · rintro _ ⟨s, _, rfl⟩; exact dom.symm
  · rintro _ ⟨s, hs, rfl⟩; exact h.launch (s := s) hs
  · rintro _ ⟨s, hs, rfl⟩; exact h.gate (s := s) hs
  · rintro _ ⟨s, hs, rfl⟩; exact h.wide (s := s) hs
  · rintro _ ⟨s, hs, rfl⟩; exact h.width (s := s) hs
  · rcases h.jump with e | ⟨s, hs, k⟩
    · exact .inl e
    · exact .inr ⟨s.over D, mem_image_of_mem _ hs, k⟩
end Epoch
end

/-- Operations for combining illumination with the ledger.
For instance, `at_start` upgrades the initial slice at **launch** to
the wider cap corresponding to the **terminal** slice, and
`static` lets us fill the whole epoch with such a slice. -/
class EpochTools [Scale]
    (X : Type) {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (Y : Type) {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] : Prop where
  dirDerivWithin_space {s : Sky X} {L} {f : 𝓡 × X → Y} (h : Lit s f) (hs : s.Fit L)
      (hf : MovingDomain.HasLineExtensionBound L f) (v : X) :
    Lit s (dirDerivWithin univ (0, v) f)
  dirDerivWithin_slice {s : Sky X} {L} {f : 𝓡 × X → Y} (h : Lit s f) (hs : s.Fit L)
      (hf : MovingDomain.HasLineExtensionBound L f) (v : X) :
    Lit s (fun p => dirDerivWithin univ v (fun x => f (p.1, x)) p.2)
  shift {s : Sky X} {L} {f : 𝓡 × X → Y} (h : Lit s f) (hs : s.Fit L)
      (hf : MovingDomain.HasLineExtensionBound L f) {g} (hg : Lit s g)
      (small : ∃ r : ℝ, r < 1 ∧ ∀ p ∈ s.box, ‖L.cap p.1 (g p)‖ ≤ r) :
    Lit s (fun p => f (p.1, p.2 + g p))

  at_start {L : MovingDomain.Ledger X} {a b stars} (h : Epoch L a b stars)
      {f : 𝓡 × X → Y} (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f) :
    MovingDomain.HasLineExtensionBound (L.slice b) (fun x => f (a, x))
  static {L : MovingDomain.Ledger X} {a b stars} (h : Epoch L a b stars)
      {f : X → Y} (hf : MovingDomain.HasLineExtensionBound (L.slice b) f) :
    MovingDomain.HasLineExtensionBound L.sheet (fun p => f p.2) ∧ ∀ s ∈ stars, Lit s (fun p => f p.2)
  prim {L : MovingDomain.Ledger X} {a b stars} (h : Epoch L a b stars)
      {f : 𝓡 × X → Y} (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f)
      {c} (hc : c ∈ L.clock.dom) (hc' : c = a ∨ ∀ s ∈ stars, s.color.gate ≤ c) :
    MovingDomain.HasLineExtensionBound L.sheet (fun p => intervalIntegral c p.1 fun t => f (t, p.2)) ∧
    ∀ s ∈ stars, Lit s (fun p => intervalIntegral c p.1 fun t => f (t, p.2))

namespace Epoch
export EpochTools (at_start static prim)
end Epoch

namespace Lit
export EpochTools (dirDerivWithin_space dirDerivWithin_slice shift)
end Lit

/-- Operations in any finite-dimensional modeled spaces. -/
class EpochAPI : Prop where
  tools [Scale]
    (X : Type) {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [FiniteDimensional 𝓡 X]
    (Y : Type) {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 Y] :
    EpochTools X Y

attribute [instance] EpochAPI.tools

namespace Epoch

variable [Scale]
  {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [EpochTools X Y]
  {L : MovingDomain.Ledger X} {a b stars} (h : Epoch L a b stars)
  {f : 𝓡 × X → Y} (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f)

include h hf hl

theorem prim_start :
    MovingDomain.HasLineExtensionBound L.sheet (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) ∧
    ∀ s ∈ stars, Lit s (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) :=
  h.prim hf hl h.start (.inl rfl)

end Epoch

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
