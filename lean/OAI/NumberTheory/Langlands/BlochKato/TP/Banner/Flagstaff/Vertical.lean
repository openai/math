module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Scan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Witness
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Arena
import all OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Arena

/-!
# The vertical reading problem for a flag
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Aura Gait Horizontal

variable {A : Aura K} {R : Rates K}
variable {d : Type} [Fintype d] {χ : Chime K d}

lemma mg_lower (n) : 2 ≤ mg n := Aura.enough n

/-- Rink at this epoch, built from the chosen song. -/
def field (h : A.StageLights R) {B : Braid A.D A.dye} (song : Song B χ R)
    {z} (hz : A.b z = 1) : A.Rink R χ where
  z := z
  lamp := h.lampOf _ B.oil
  k := song.k
  play n := song.Z z (mg n)
  laws n := song.laws hz (mg_lower n)

variable {I : Batch} {S : Finset (Place ℚ)} {s : A.Shines R} {a : A.Alloy} {r : A.Rink R χ}

local notation "d₀" => Cadre.baseline A.D S

/-- At each swift stage and active axis, we can read the Goalie fund
(at some sufficiently deep index). Criterion: a representative on
the scalar side is lifted to the tower, and a page represented by
the reduction of the corresponding pole output. We ask this for
individual labels of weight one. -/
def Vertical (f : Flag A.D S d) (g : r.Goalie s a I.alloySize S) : Prop :=
  ∀ {x}, r.active x → ∀ k, swift k →
  ∃ (h : HB I) (n : ℕ) (le : -badge S x h ≤ (d₀).bill I x k),
    1 ≤ h ∧ h ≤ HB.natScale ^ (n + 1) ∧
    ∀ (p : d), OnPitch χ (label p) →
    ∀ (tf : A.Tableau ((d₀).Page I x k) (fun n _ => rect ((d₀).page x (k n))))
      (lift : A.T.Obj (fun n => I n → (A.D.piano 0).Full))
      (t : r.lamp.Slides I) (page : (A.dust I).X.W ((d₀).Page I x k)),
    (r.lamp.drum I).Rep 1 (A.T.flock (fun n _ => (A.D.piano 0).proj (mg n)) lift) t →
    (s.rubbing I.alloySize tf).Rep Flash
      (A.T.flock (fun n _ => (A.D.tower ((d₀).page x (k n))).proj (mg n))
        (A.T.flock (fun n _ => f.pole x p (k n) (flash n)) lift)) page →
    ((A.dust I).X.up ∅ le).H 1 (g.fund x (label p) h t) =
      (d₀).codec (A.dust I).X x ((d₀).stripe I k) page

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
