module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ExcursionAddresses
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Folding spools

Core geometry at the sharp scale. Imagine tube coordinates, two
transverse followed by one longitudinal. A `Fold` expands
longitudinally, contracts transversely, and imprints some transverse
displacement (a function of longitude); `Good` gives high-order
control in a buffer zone. It should transport a `Leaf`, a family of
(almost longitudinal) local shifts, to another one in output space.

`Single` specializes to regular winding: repeated steps with chosen
angles, constant rates, explicit transverse memory sum. This file
abstracts away physical motion and placement (for those see Ambient).
Coordinates are lifted; periodicity uses the sharp integers.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic

open Set
open scoped FastCol

variable [Scale]

namespace Wind

/-! ## Strips -/

/-- The longitudinally infinite strip of square cross-section. -/
def strip (r : 𝓡) : Set AsymptoticVector3 := {p | |p 0| ≤ r ∧ |p 1| ≤ r}

/-- Translation in longitude. -/
def shift (a : 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 := p + mk3 0 a

/-- Equal modulo deck shifts (these points coincide in the circular chart). -/
def Same (p q : AsymptoticVector3) : Prop :=
  ∃ n ∈ cInt, shift n p = q

def Repeats {Y : Type*} (u : AsymptoticVector3 → Y) : Prop :=
  ∀ n ∈ cInt, ∀ p, u (shift n p) = u p

section
variable {r s : 𝓡} {p q : AsymptoticVector3}

theorem strip_mono (h : r ≤ s) : strip r ⊆ strip s :=
  fun _ hp => ⟨hp.1.trans h, hp.2.trans h⟩

theorem shift_mem_strip_iff (a) : shift a p ∈ strip r ↔ p ∈ strip r := by
  simp [strip, shift]

theorem shift_mem_strip (a) (hp : p ∈ strip r) : shift a p ∈ strip r :=
  (shift_mem_strip_iff a).mpr hp

theorem hor_of_strip (hr : ‖r‖ ≤ 1) (hp : p ∈ strip r) : ‖hor p‖ ≤ 1 := by
  have h {a} (ha : |a| ≤ r) : ‖a‖ ≤ 1 :=
    (norm_le_norm_of_abs_le_abs (ha.trans (le_abs_self _))).trans hr
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ⟨h hp.1, h hp.2⟩)

theorem strip_near (hp : p ∈ strip r) (hq : ‖q - p‖ < 1)
    (lt : r < s) (gap : 1 ≤ ‖s - r‖) : q ∈ strip s := by
  have h (i) (hi : |p i| ≤ r) : |q i| ≤ s := by
    have d : |q i - p i| < |s - r| :=
      lt_of_not_ge fun hb => ((norm_le_pi_norm (q - p) i).trans_lt (hq.trans_le gap)).not_ge
        (norm_le_norm_of_abs_le_abs hb)
    rw [abs_of_pos (sub_pos.mpr lt)] at d
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans d.le) |>.trans
      ((add_le_add le_rfl hi).trans_eq (sub_add_cancel _ _))
  exact ⟨h 0 hp.1, h 1 hp.2⟩

end

/-! ## Leafwise discs

The analogue of the low-longitudinal-bandwidth condition on slowly tilted
coordinates, without forcing the horizontal labels to have low frequencies.
Compare Paper I § tail and Paper II's spool conormal bounds. Two fields
may obey a common leafwise condition even if they would exhibit quite
different ordinary longitudinal frequencies; the condition is stable
under various nonlinear operations.
-/

/-- Tangential shifts along a strand. No group property. -/
structure Leaf where
  disp : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  reg : RegularOn (Function.uncurry disp) {v | ‖v.1‖ < 1}
  axial : ∀ τ, ‖τ‖ < 1 → ∀ p, disp τ p 2 = τ
  small : ∀ τ, ‖τ‖ < 1 → ∀ p, ‖disp τ p‖ ≤ ‖τ‖
  lip : ∀ τ, ‖τ‖ < 1 → ∀ p q, ‖disp τ p - disp τ q‖ ≤ ‖τ‖ * ‖p - q‖
  jet : ∀ τ, ‖τ‖ < 1 → ∀ p, JetBound {v | ‖v‖ ≤ 1} (disp · p) τ 1

/-- Shift a point along its leaf. -/
def Leaf.fly (T : Leaf) (τ : 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 := p + T.disp τ p

def Leaf.Periodic (T : Leaf) : Prop :=
  ∀ τ, ‖τ‖ < 1 → Repeats (T.disp τ)

/-- Analytic along the open unit disc of shifts, through every label. -/
def Leaf.On {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (T : Leaf) (f : AsymptoticVector3 → E) : Prop :=
  ∀ p, Disc (fun t => f (T.fly t p))

/-! ## Folds -/

/-- The lifted formula `(x, z) ↦ (h(z)x + c(z), f(z))`. -/
@[ext] structure Fold where
  h : 𝓡 → 𝓡
  c : 𝓡 → AsymptoticVector2
  f : 𝓡 → 𝓡

namespace Fold

variable (F : Fold)

def toFun (p : AsymptoticVector3) : AsymptoticVector3 :=
  mk3 (F.h (p 2) • hor p + F.c (p 2)) (F.f (p 2))

instance : CoeFun Fold (fun _ => AsymptoticVector3 → AsymptoticVector3) := ⟨toFun⟩

/-- Longitudinal expansion. -/
def g := dirDerivWithin univ 1 F.f

/-- Adjustment of input longitude corresponding to an output adjustment. -/
def delta (z τ : 𝓡) : 𝓡 := Classical.epsilon fun d =>
  ‖d‖ < 1 ∧ F.f (z + d) - F.f z = τ

/-- Enlarge to a union of open unit discs. -/
def box (Z : Set 𝓡) : Set 𝓡 := {b | ∃ a ∈ Z, ‖b - a‖ < 1}

/-- Regularity on the longitudinal set, allowing shifts of norm less than 1. -/
structure Good (Z : Set 𝓡) : Prop where
  regular_h : Regular F.h
  regular_c : Regular F.c
  regular_f : Regular F.f
  h_pos : ∀ z ∈ box Z, 0 < F.h z
  g_pos : ∀ z ∈ box Z, 0 < F.g z
  fast : ∀ z ∈ box Z, 1 ≤ ‖F.g z‖
  match_norm : ∀ z ∈ box Z, ‖F.h z‖ ^ 2 * ‖F.g z‖ = 1
  h_jet : ∀ z ∈ box Z, JetBound {v | ‖v‖ ≤ 1} F.h z ‖F.h z‖
  g_jet : ∀ z ∈ box Z, JetBound {v | ‖v‖ ≤ 1} F.g z ‖F.g z‖
  c_jet : ∀ z ∈ box Z, JetBound {v | ‖v‖ ≤ ‖F.g z‖⁻¹} F.c z 1

/-- Normalized transport, with ambient output leaf `S`. -/
def Push (D : Set AsymptoticVector3) (T S : Leaf) : Prop :=
  ∀ p ∈ D, ∀ δ, ‖δ‖ < ‖F.g (p 2)‖⁻¹ →
    S.fly (F.f (p 2 + δ) - F.f (p 2)) (F p) = F (T.fly δ p)

end Fold

/-! ## Returning -/

/-- Return to a core. Used at several different gates in the geometry. -/
structure Returns (D C : Set AsymptoticVector3) (n : Hyper ℕ)
    (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  self : n = 0 → ∀ p ∈ D, F p = p
  core : 0 < n → MapsTo F D C

section
variable {D C D' C' : Set AsymptoticVector3} {n : Hyper ℕ} {F : AsymptoticVector3 → AsymptoticVector3}

theorem Returns.mono (h : Returns D C n F) (a : D' ⊆ D) (b : C ⊆ C') :
    Returns D' C' n F where
  self e _ hp := h.self e _ (a hp)
  core e := (h.core e).mono a b

theorem Returns.mapsTo (h : Returns D C n F) (a : D' ⊆ D) (b : C ⊆ D') :
    MapsTo F D' D' := by
  intro p hp
  rcases (show 0 ≤ n from zero_le).eq_or_lt with e | g
  · rwa [h.self e.symm _ (a hp)]
  · exact b (h.core g (a hp))

end

end Wind

/-! ## Regular winding memory -/

open scoped Hyper

def Hyper.toRealAng (θ : Hyper Ang) : Hyper ℝ := ⌜Ang.real ↧θ⌝

/-- Canonical angle, lifted to Col (lies in the closed unit interval). -/
def Hyper.colAng (θ : Hyper Ang) : 𝓡 := (toRealAng θ).col

namespace Wind

/-- One step. Degree `m` (slow-growing but infinite), room growth `σ`,
transverse contraction `α` and center curve `c`. The center curve will
be the same irrespective of which room we are winding. -/
structure Single where
  m : Hyper ℕ
  σ : Hyper ℝ
  α : Hyper ℝ
  c : 𝓡 → AsymptoticVector2
  m_small : m.Small
  m_big : m.Big
  α_pos : 0 < α
  det : σ ^ 3 * α ^ 2 * m.up = 1
  σ_ge : 10 ≤ σ
  σ_le (k : ℕ) : σ ^ k ≤ m.up
  regular_c : Regular c
  periodic_c {n} : n ∈ cInt → Function.Periodic c n
  jet_c (z) : JetBound {v | ‖v‖ ≤ 1} c z 1

namespace Single
variable (s : Single)

/-- The depth is affordable: total length has polynomial growth. -/
def fits (a : Hyper ℕ) : Prop := (s.m.ipow a).Poly

/-- Total longitudinal expansion. -/
def len (a : Hyper ℕ) : 𝓡 := (s.m.ipow a).colNat

/-- Transverse contraction. -/
def wid (a : Hyper ℕ) : 𝓡 := (s.α.ipow a).col

/-- Size of resized physical room. -/
def size (a : Hyper ℕ) : 𝓡 := (s.σ.ipow a).col

/-- Imprinted transverse displacement with the chosen list of absolute angles. -/
def memory (l : Hyper (List Ang)) (z : 𝓡) : AsymptoticVector2 :=
  l.length.range.sum fun i =>
    s.wid (l.length - 1 - i) • s.c (s.len i * z + (Hyper.colAng (l.get i)))

/-- Cumulative fold with no final angle: horizontal memory, vertical
output `m^length z`. Concatenation just composes (at affordable depths). -/
def fold (l : Hyper (List Ang)) : Fold where
  h _ := s.wid l.length
  c := s.memory l
  f z := s.len l.length * z

/-- Offset to add to final longitude in physical coordinates. -/
def off (l : Hyper (List Ang)) : 𝓡 :=
  l.length.range.sum fun i => (s.m.colNat - 1) * (Hyper.colAng (l.get i))

/-- Rotate the next step by this angle to implement the chosen absolute angle. -/
def tilt (l : Hyper (List Ang)) (θ : Hyper Ang) : 𝓡 :=
  s.off l - (Hyper.colAng θ)

/-- Well packed: lands in a narrower strip, injective modulo deck shifts. -/
structure Filled : Prop where
  image {l} (hl : s.fits (Hyper.length l)) (hn : 0 < l.length) :
    MapsTo (s.fold l) (strip 1) (strip 0.4)
  same {l} (hl : s.fits (Hyper.length l)) {p q}
      (hp : p ∈ strip 1) (hq : q ∈ strip 1) :
    Same (s.fold l p) (s.fold l q) ↔ Same p q

/-- Geometric guarantees on the advertised domain. In fact `Filled`
suffices (for `good` we don't need even that). -/
structure Law : Prop extends s.Filled where
  good {l} (hl : s.fits (Hyper.length l)) : (s.fold l).Good univ
  push {l} (hl : s.fits (Hyper.length l)) (T : Leaf) (hT : T.Periodic) :
    ∃ S : Leaf, S.Periodic ∧ (s.fold l).Push (strip 0.9) T S

end Single
end Wind
end VorticityPreparation.Asymptotic

end

end OAI.MathematicalPhysics.NavierStokes
