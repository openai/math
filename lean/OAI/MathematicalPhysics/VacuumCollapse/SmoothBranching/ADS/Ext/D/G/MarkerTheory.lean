module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPISprig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.ShellUsage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Stack

/-!
# Marker warranty

Package by color and by version of the shutter. For the long-band
construction there's also a comparison to the full construction:
the region where the short bands are absent can serve as the overlap.

* `Yard.Struck`: a certified packet, including pure-TT clearance.
* `Issue.Returns`: displacement criterion (compare Cartesian
  displacements).
* `Issue.Warranty`: for this recipe and its version with extra bands,
  claims on a leaf even with ink, and claims on packets of waves.

For the overlap identity, see `Warranty.cold`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Yard

open Ultra ZoomCalc Lyre Head Geo DSL
open scoped ComplexConjugate

/-! ## Conjugation and rotation -/

section
open Rotate

variable [Zoom]

/-- Symmetrizing at one vertex. -/
theorem duo (i : Iso) (X X' : KM)
    (h : X' = (Map.mk i false).mat X) (star : Bool) :
    X' + X'.map conj = (Map.mk i star).mat (X + X.map conj) := by
  rw [h, Map.mat_apply, Map.mat_apply]
  have C : (conj : KC → KC) = (Map.mk i true).scalar :=
    funext fun _ => (Map.scalar_apply ⟨i, true⟩ _).symm
  rw [C, Map.scalar_map_mat, ← Iso.mat_add]
  refine congrArg i.mat (Matrix.ext ?_)
  intro j k
  simp only [Matrix.add_apply, Matrix.map_apply, Map.scalar_apply]
  cases star <;> simp [add_comm]

end

variable [Request] [Design] [Forecast] [Zoom] [E.Size] {m : Menu} {ρ : Type}

section
open Rotate
variable {ρ' : Type}

theorem bell_move {P : Post m K} {a : K} {h : Hue m} {y : Yard m ρ} {y' : Yard m ρ'}
    (i : Iso) {z z'}
    (move : ∀ l ∈ Leaf.batch h, y'.seed P l 1 z' = (Map.mk i false).mat (y.seed P l 1 z))
    (star : Bool) :
    y'.bell P a h z' = (Map.mk i star).mat (y.bell P a h z) := by
  rw [bell_apply, bell_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro l hl
  dsimp only
  rw [duo i _ _ (move l hl) star, Map.mat_smul, Map.scalar_ofK]

theorem bell_off {P : Post m K} {a : K} {h : Hue m} {y : Yard m ρ} {z}
    (off : ∀ l ∈ Leaf.batch h, y.seed P l 1 z = 0) :
    y.bell P a h z = 0 := by
  rw [bell_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [off l hl]

end

/-! ## Quiet algebra -/

abbrev Paint (m : Menu) (ρ : Type) :=
  Mode m K × (ρ → K) × K4 → KM

namespace Quiet

variable {y : Yard m ρ} {f g : Paint m ρ}

private theorem flip (k z) :
    Clock.mode (fun u => (f u).map conj) k z = (Clock.mode f (-k) z).map conj := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Clock.mode_entry, Clock.mode_entry]
  rw [Clock.mode, Clock.mode, conj_fourierCoeffZ, neg_neg]
  rfl

theorem zero_map (y : Yard m ρ) : y.Quiet 0 where
  zero _ _ := by rw [Clock.mode_zero]; rfl
  buzz k _ _ := by rw [Clock.mode_zero]; exact (y.kit.linear_buzz k).map_zero
  idle _ _ _ _ hx := by rw [Clock.mode_zero]; exact .zero hx

theorem add (h : y.Quiet f) (h' : y.Quiet g) : y.Quiet (f + g) where
  zero _ _ := by simp [Clock.mode_add, h.zero, h'.zero]
  buzz k hk σ := by
    rw [Clock.mode_add]
    exact Eq.trans ((y.kit.linear_buzz k).map_add _ _)
      (congrArg₂ (· + ·) (h.buzz k hk σ) (h'.buzz k hk σ))
  idle k hk σ x hx := by
    rw [Clock.mode_add]
    exact (h.idle k hk σ x hx).add (h'.idle k hk σ x hx)

theorem smul (h : y.Quiet f) (c : KC) : y.Quiet (c • f) where
  zero _ _ := by simp [Clock.mode_smul, h.zero]
  buzz k hk σ := by
    rw [Clock.mode_smul]
    exact Eq.trans ((y.kit.linear_buzz k).map_smul c _) (congrArg (c • ·) (h.buzz k hk σ))
  idle k hk σ x hx := by rw [Clock.mode_smul]; exact (h.idle k hk σ x hx).smul c

theorem «conj» (h : y.Quiet f) : y.Quiet (fun z => (f z).map conj) where
  zero _ _ := by simp [flip, h.zero]
  buzz k hk σ := by
    simp only [flip]
    funext x
    simpa only [neg_neg, h.buzz _ hk.neg] using!
      y.kit.buzz_neg (-k) (fun z => Clock.mode f (-k) (σ, z)) x
  idle k hk σ x hx := by
    simp only [flip]
    simpa only [neg_neg] using! (h.idle _ hk.neg σ x hx).conj

theorem sum {α : Type*} {s : Finset α} {f : α → Paint m ρ}
    (h : ∀ j ∈ s, y.Quiet (f j)) : y.Quiet (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero_map _) h

end Quiet

/-! ## The certificate -/

/-- Certified seed, price p. The regularity and price are separate. -/
structure Struck (y : Yard m ρ) (p : ℝ) (f : Paint m ρ) : Prop where
  price (z) : Price p (f z)
  uniform : UniformZ y.skin.cost f
  symm (z) : (f z).IsSymm
  periodic : Clock.Periodic f
  grows (i j) : y.Grows (fun z => f z i j)
  quiet : y.Quiet f

namespace Struck

variable {y : Yard m ρ} {p q : ℝ} {f g : Paint m ρ}

theorem mono (h : y.Struck p f) (le : q ≤ p) : y.Struck q f :=
  { h with price := fun z => (h.price z).mono le }

theorem zero (l : y.Law) : y.Struck p 0 where
  price _ := .zero
  uniform := ⟨LiftsOn.const _, fun _ => Hol.const _⟩
  symm _ := Matrix.isSymm_zero
  periodic _ _ _ _ := rfl
  grows _ _ := l.stable.zero
  quiet := Quiet.zero_map y

theorem add (l : y.Law) (h : y.Struck p f) (g' : y.Struck p g) : y.Struck p (f + g) where
  price z := (h.price z).add (g'.price z)
  uniform :=
    ⟨h.uniform.lifts.add g'.uniform.lifts, fun z => (h.uniform.hol z).add (g'.uniform.hol z)⟩
  symm z := (h.symm z).add (g'.symm z)
  periodic x u v hv := congrArg₂ (· + ·) (h.periodic x u v hv) (g'.periodic x u v hv)
  grows i j :=
    l.stable.add (f := fun _ z => f z i j) (g := fun _ z => g z i j) (h.grows i j) (g'.grows i j)
  quiet := h.quiet.add g'.quiet

theorem sum {α : Type*} {s : Finset α} {f : α → Paint m ρ} (l : y.Law)
    (h : ∀ j ∈ s, y.Struck p (f j)) : y.Struck p (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add l) (zero l) h

theorem smul (l : y.Law) (h : y.Struck p f) {c : KC} (hc : Price q c) :
    y.Struck (q + p) (c • f) where
  price z := hc.smul (h.price z)
  uniform :=
    ⟨LiftsOn.smul (.const c) h.uniform.lifts, fun z => Hol.smul' (.const c) (h.uniform.hol z)⟩
  symm z := (h.symm z).smul c
  periodic x u v hv := congrArg (c • ·) (h.periodic x u v hv)
  grows i j := l.stable.smul (f := fun _ z => f z i j) c (h.grows i j)
  quiet := h.quiet.smul c

open Rotate in
theorem «conj» (l : y.Law) (h : y.Struck p f) : y.Struck p (fun z => (f z).map conj) where
  price z := fun i j => ((h.price z).entry i j).conj
  uniform := by
    have e : (conj : KC → KC) = (Map.mk .ident true).scalar :=
      funext fun _ => (Map.scalar_apply ⟨_, true⟩ _).symm
    rw [e]
    let L : KM →ₗ[K] KM := (Map.mk .ident true).scalar.mapMatrix.toLinearMap
    exact ⟨h.uniform.lifts.linear L, fun _ => (h.uniform.hol _).linear L⟩
  symm z := (h.symm z).map _
  periodic x u v hv := congrArg (·.map conj) (h.periodic x u v hv)
  grows i j := l.star (h.grows i j)
  quiet := h.quiet.conj

end Struck

/-! ## From positive markers to one color -/

variable {y : Yard m ρ} {P : Post m K} {e : Leaf m} {I : Ink ρ} {p q : ℝ}

theorem Planted.struck (h : y.Planted P e I) (fee : ∀ z, Price p (y.seed P e I z)) :
    y.Struck p (y.seed P e I) :=
  ⟨fee, h.uniform, h.symm, h.periodic, h.grows, h.quiet⟩

theorem bell_struck (l : y.Law) {h : Hue m} {a : K}
    (price : Price q a) (seed : ∀ e ∈ Leaf.batch h, y.Struck p (y.seed P e 1)) :
    y.Struck (q + p) (y.bell P a h) :=
  Struck.sum l fun e he =>
    let s := seed e he
    (s.add l (s.conj l)).smul l price.ofK

end Yard
end

/-! ## The warranty -/

open Ultra ZoomCalc Lyre Head Geo DSL
open scoped ComplexConjugate

variable [Request] [Design] [Forecast]

section
variable [Zoom]

namespace Issue

variable (i : Issue)

/-- Agreement with the first displacement t, z, when the second
is made at already displaced points. -/
def Returns (a b t z t' z' : K) : Prop :=
  IntK ((a + t' - t) / (2 * K.pi)) ∧ IntK (i.h.mz * (b + z' - z) / (2 * K.pi))

/-- Guaranteed marker price (leaves without extra ink, at parity). -/
abbrev postage : ℝ := 0.95 * (i.y.f * Spice.leaf i.menu)

variable [Flute] (e : Option EChi)

/-- Pocket slot after slide (the spindle is the same for both shutters). -/
def sent (a b : K) (h : Hue i.menu) (l : Launch K) : Launch K :=
  let s := i.base.b.spindle h
  l + s.delta (s.center l) (i.drift a b).1 (i.drift a b).2

structure Permit {ρ : Type} [Finite ρ] (y : Yard i.menu ρ) : Prop where
  proper : y.Proper
  skin : y.skin = i.skin e
  fixed : y.fixed = none

variable [E.Size]

structure Warranty : Prop where
  -- individual markers and claims over a yard
  length : i.post.Length (i.skin e).f
  unit {ρ : Type} [Finite ρ] {y : Yard i.menu ρ} :
    i.Permit e y → ∀ {l : Leaf i.menu}, l.Valid → y.skin.enjoys l.hue →
    y.Launches i.post l 1
  witness {ρ : Type} [Finite ρ] {y : Yard i.menu ρ} :
    i.Permit e y → ∀ {h x}, x ∈ y.patch h → ∃ r, y.Witness h x r
  price {ρ : Type} [Finite ρ] {y : Yard i.menu ρ} :
    i.Permit e y → ∀ {l I}, y.Launches i.post l I → ∀ {x σ q},
      (x ∈ y.patch l.hue → ∃ r, y.Witness l.hue x r ∧
        ∀ v, |v| ≤ 2 → Price q (I σ r.1 v)) →
      ∀ θ, Price (q - y.skin.cost) (y.seed i.post l I (θ, σ, x))
  slide {ρ ρ' : Type} [Finite ρ] [Finite ρ'] {y : Yard i.menu ρ} {y' : Yard i.menu ρ'} :
    i.Permit e y → i.Permit e y' →
    ∀ {l I I'}, y.Launches i.post l I → y'.Launches i.post l I' →
    ∀ {a b t z t' z'}, i.Returns a b t z t' z' → ∀ {σ σ'},
    y.wind σ = i.drift t z → y'.wind σ' = i.drift t' z' → ∀ {x},
    (x ∈ y.patch l.hue → ∃ r, y.Witness l.hue x r ∧
      ∀ v, |v| ≤ 2 → I' σ' (i.sent a b l.hue r.1) v = I σ r.1 v) →
    let φ : Rotate.Map := ⟨.az a b, false⟩
    ∀ θ, y'.seed i.post l I' (θ, σ', φ.iso.pos x) = φ.mat (y.seed i.post l I (θ, σ, x))
  bell {ρ : Type} [Finite ρ] {y : Yard i.menu ρ} :
    i.Permit e y → ∀ h, y.skin.enjoys h → y.Struck i.postage (y.bell i.post i.parity h)
  -- static claims, no yard hypotheses
  pile_price (t z h) : (i.skin e).enjoys h → ∀ u, Price i.postage (i.pile e t z h u)
  pile_support (t z h) : (i.skin e).enjoys h → ∀ θ x, i.pile e t z h (θ, x) ≠ 0 →
    x ∈ (i.skin e).shutter ∧ x ∈ (i.skin e).footprint h
  pile_shift (h) : (i.skin e).enjoys h →
    ∀ {a b t z t' z'}, i.Returns a b t z t' z' →
    ∀ star, let φ : Rotate.Map := ⟨.az a b, star⟩
    ∀ θ x, i.pile e t' z' h (θ, φ.iso.pos x) = φ.mat (i.pile e t z h (θ, x))
  cold {d} : e = some d → ∀ t z θ x, x ∈ i.cold →
    i.parade d t z (θ, x) = ∑ j, i.seat t z j (θ, x)

end Issue

end

variable [E.Size]

variable [Flute]

class Marker : Prop where
  warranty [Zoom] {i : Issue} {e} : i.Credible → i.Usage e → i.Warranty e

namespace Issue.Credible
alias warranty := Marker.warranty
end Issue.Credible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
