module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change

/-!
# Curvature reduction and estimates

For the continuation and no-escape arguments in ADS `xlocal`.

In a book, take the Weyl form from the **raw**, not the split variables.
This curvature has the geometric (first order Bianchi) equation without
derivative-losing terms in the wave potential. Pack it as a spin array.
We use the same Dirac-with-PEC formulation as for wall evolution,
here written directly on the cylinder. On actual slabs the passage to
Dirac and reconstruction are exact (and on the pump, accurate through
all orders); the wall condition is exact even on the pump.

Two key estimates:

* `temporal`: conservative energy up to explicit errors, through high
  temporal derivatives, for the empty lower-order term.
* `spatial`: recover full spacetime norms.

These also apply to **differences**; PEC here includes vanishing of
the auxiliary component. For comparisons over long times the estimates
can thus be localized to subintervals (arbitrarily thin in `temporal`),
with product/commutator costs charged on surrounding slabs.

The coefficient parameter carried around is the entire connection
departure `a` (one-form). In particular only its solder part enters the
principal operator; the `c` field enters the lower-order coefficient
via the raw connection. All coefficient functions are adapted to the
small regime; we take smooth extensions everywhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open CEFE Ultra Years Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed
open Adapter (NL)

abbrev Signal := Frm LorAlg
abbrev Gap := Frm TAlg

class System where
  band : ℝ
  encode : Gap → NL (Two LorAlg) Signal
  reco : Gap → NL Signal (Two LorAlg)
  sym : Gap → Fin 4 → NL Signal Signal
  low : Gap → NL Gap (NL Signal Signal)
  pec : ESU → Signal → Prop
  aligned : ESU → Gap → Prop
  fuel : Gap → Signal → ℝ

export Height.System (band encode reco sym low pec aligned fuel)

def W (f : ESU → Phase) (p : ESU) := (toRaw f p).r

/-- L²-Sobolev sum on a time interval times physical half. -/
abbrev cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (I : Set ℝ) (u : ESU → E) := dNorm k (iSlabVol I) u

def north : Set S3 := {q | 0 ≤ S3.z q}

variable [System]

def Z (f : ESU → Phase) (p : ESU) := encode (f p).a (W f p)

def B (f : ESU → Phase) (p : ESU) := low (f p).a (toRaw f p).A

def B₀ := low 0 ESU.A₀

def dir (a : ESU → Gap) (u : ESU → Signal) (p : ESU) : Signal :=
  ∑ i, sym (a p) i (Ederiv i u p)

def force (a : ESU → Gap) (u : ESU → Signal) (p : ESU) :=
  dir a u p - B₀ (u p)

def recoError (f : ESU → Phase) (p : ESU) := W f p - reco (f p).a (Z f p)

def dirError (f : ESU → Phase) (p : ESU) :=
  dir (fun x => (f x).a) (Z f) p - B f p (Z f p)

/-- Slice energy after `j` temporal derivatives. -/
def tank (j : ℕ) (a : ESU → Gap) (u : ESU → Signal) (t : ℝ) :=
  ∫ q in north, fuel (a (t,q)) (Ederivs (List.replicate j 0) u (t,q)) ∂area3

/-- Coefficient control on the ambient interval. -/
structure Control (k : ℕ) (C : ℝ) (r s : ℝ) (a : ESU → Gap) : Prop where
  width : 1/4 ≤ s-r
  smooth : Cm ESU ∞ a
  small : ∀ p ∈ iSlab (Icc r s), ‖a p‖ ≤ band
  bound : cost k (Icc r s) a ≤ C

class API : Prop where
  band_pos : 0 < band
  smooth_encode : ContDiff ℝ ∞ encode
  smooth_reco : ContDiff ℝ ∞ reco
  smooth_sym : ContDiff ℝ ∞ sym
  smooth_low : ContDiff ℝ ∞ low
  pec_sub {p x y} : pec p x → pec p y → pec p (x-y)

  /- Slice energy, including comparison after time integration. -/
  smooth_fuel : ContDiff ℝ ∞ (Function.uncurry fuel)
  fuel_bounds : ∃ C : ℝ, 0 < C ∧ ∀ a : Gap, ‖a‖ ≤ band →
    ∀ x, fuel a x ≤ C * ‖x‖^2 ∧ ‖x‖^2 ≤ C * fuel a x
  continuous_tank (j) {a u} (ha : Continuous a) (hu : Cm ESU ∞ u) :
    Continuous (tank j a u)
  tank_nonneg {t} {a : ESU → Gap} (ha : ∀ q ∈ north, ‖a (t,q)‖ ≤ band)
      (j u) : 0 ≤ tank j a u t
  tank_cost : ∃ C : ℝ, 0 < C ∧ ∀ j {a u}, Continuous a → Cm ESU ∞ u →
    ∀ r s, (∀ p ∈ iSlab (Icc r s), ‖a p‖ ≤ band) →
    let n := cost 0 (Icc r s) (Ederivs (List.replicate j 0) u)
    (∫ t in Icc r s, tank j a u t) ≤ C * n^2 ∧
    n^2 ≤ C * ∫ t in Icc r s, tank j a u t

  /- Reduction on the physical slab. -/
  book [RM.Period] [StagePt] {f t₀ t} (hb : Background pump)
      (hf : Book t₀ t f) (hlt : t₀ < t)
      (p : ESU) (hp : p ∈ iSlab (Icc t₀ t))
      (ha : ‖(f p).a‖ ≤ band)
      (hw : ESU.z p = 0 → BackgroundWall pump p) :
    aligned p (f p).a ∧ pec p (Z f p) ∧ recoError f p = 0 ∧ dirError f p = 0
  background [RM.Period] {g} (hb : Background g)
      (p : ESU) (ha : ‖(g p).a‖ ≤ band)
      (hw : ESU.z p = 0 → BackgroundWall g p) :
    aligned p (g p).a ∧ pec p (Z g p)

  /- Estimates. In `temporal` PEC and alignment are local on the inner interval. -/
  temporal {k : ℕ} (hk : 12 ≤ k) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ {r s a u},
      Control k C₀ r s a → Cm ESU ∞ u →
      ∀ x y, r ≤ x → x ≤ y → y ≤ s →
      (∀ p ∈ iSlab (Icc x y), aligned p (a p)) →
      (∀ p ∈ iSlab (Icc x y), pec p (u p)) →
      tank j a u y ≤ tank j a u x +
        C * cost j (Icc x y) u * (cost j (Icc x y) (force a u) +
          cost k (Icc r s) a * cost j (Icc r s) u)
  spatial {k : ℕ} (hk : 12 ≤ k) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j < k, ∀ {r s a u},
      Control k C₀ r s a → Cm ESU ∞ u →
      ∀ x, r ≤ x → x ≤ s →
      (∀ p ∈ iSlab (Icc x s), pec p (u p)) →
      cost (j+1) (Icc r s) u ≤ C *
        (cost 0 (Icc r s) (Ederivs (List.replicate (j+1) 0) u) +
        cost j (Icc r s) u + cost j (Icc r s) (dir a u) +
        cost (j+1) (Icc r x) u)

  /-- Accuracy of the pump. -/
  pumpError [Request] [Design] [Scene] [Pace] [Stage] [StageOK] [StageActive]
      (w : List (Fin 4)) (j : ℕ) :
    Ev (∀ p ∈ iSlab active,
      ‖Ederivs w (recoError pump) p‖ ≤ m ^ j ∧
      ‖Ederivs w (dirError pump) p‖ ≤ m ^ j)

  /- Regularity. -/
  cm_W {f} : Cm ESU ∞ f → Cm ESU ∞ (W f)
  cm_Z {f} : Cm ESU ∞ f → Cm ESU ∞ (Z f)
  cm_B {f} : Cm ESU ∞ f → Cm ESU ∞ (B f)
  cm_recoError {f} : Cm ESU ∞ f → Cm ESU ∞ (recoError f)
  cm_dirError {f} : Cm ESU ∞ f → Cm ESU ∞ (dirError f)
  cm_dir {a u} : Cm ESU ∞ a → Cm ESU ∞ u → Cm ESU ∞ (dir a u)
  cm_force {a u} : Cm ESU ∞ a → Cm ESU ∞ u → Cm ESU ∞ (force a u)

  /-- Auxiliary multiplier estimate. -/
  multiplier {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (L : E →L[ℝ] F →L[ℝ] G) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ r s : ℝ, 1/4 ≤ s-r →
      ∀ {u v}, Cm ESU ∞ u → Cm ESU ∞ v →
      cost j (Icc r s) (fun p => L (u p) (v p)) ≤
        C * cost k (Icc r s) u * cost j (Icc r s) v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height
