module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet

/-!
# Boosted jets at writes: API

As in Mt4. A write is the readout of the longitudinal exact coordinate
at a given red event (up to positive scaling); an optical function.
Here we measure the spatial jet of its spatial gradient. If full ray
return jets (about that event and frequency) converge to linearization
in boosted units, so do these spatial jets. Cf. Mt4 for passing to
spacetime jets by eikonal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

structure Write where
  P : ℝ
  g : Met
  e : Phase
  r : Rates
  t : ℝ
  v : V 4 → ℝ

namespace Write

variable (w : Write)

def x : V 3 := (ray w.g 0 w.e w.t).1

def p (y : V 3) : V 3 := sp (grad w.v (tx w.t y))

def center : Phase := (w.x, w.p w.x)

/-- Period passage, no frequency renormalization. -/
def passage (f : Phase) : Phase := ray w.g w.t f (w.t + w.P)

structure Valid (a k : ℕ) : Prop where
  red : Red a w.P w.g w.e w.r
  reg : RayReg w.P w.g w.e (k + a + 5 : ℕ)
  optical : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 (point w.g w.e w.t),
    w.v z = c * Frame.optical w.g w.r (readSlots a w.P w.g w.e unitNorms) z

end Write

def boost {E F : Type} [Add E] [SMul ℝ E] [Sub F] [SMul ℝ F]
    (ε : ℝ) (f : E → F) (x y : E) : F :=
  ε⁻¹ • (f (x + ε • y) - f x)

variable {ι : Type}

structure WritePlot (a k : ℕ) (L : Filter ι) (wi : ι → Write)
    (ε : ι → ℝ) (w : Write) : Prop where
  valid : w.Valid a k
  eventually_valid : ∀ᶠ i in L, (wi i).Valid a k
  ne : ∀ᶠ i in L, ε i ≠ 0
  periods : Tendsto (fun i => (wi i).P) L (𝓝 w.P)
  speeds : Tendsto (fun i => (wi i).r.speed) L (𝓝 w.r.speed)
  passage : TendsJet k L (fun i => boost (ε i) (wi i).passage (wi i).center) (fun _ => 0)
    (fderiv ℝ w.passage w.center) 0

class BoostAPI : Prop where
  boost_write {ι : Type} {a k : ℕ} {L : Filter ι}
      {wi : ι → Write} {ε : ι → ℝ} {w : Write}
      (hk : 1 ≤ k) (h : WritePlot a k L wi ε w) :
      TendsJet k L (fun i => boost (ε i) (wi i).p (wi i).x) (fun _ => 0)
        (fderiv ℝ w.p w.x) 0

export BoostAPI (boost_write)

variable [BoostAPI] {a k : ℕ} {L : Filter ι} {wi : ι → Write} {ε : ι → ℝ} {w : Write}

/-- Weaker scaling, with convergence of the momentum itself. -/
lemma WritePlot.tends_p (h : WritePlot a k L wi ε w) (hk : 1 ≤ k)
    (he : Tendsto ε L (𝓝 0))
    (hp : Tendsto (fun i => (wi i).p (wi i).x) L (𝓝 (w.p w.x))) :
    TendsJet k L (fun i y => (wi i).p ((wi i).x + ε i • y)) (fun _ => 0)
      (fun _ => w.p w.x) 0 := by
  refine (((TendsJet.const he).smul (boost_write hk h)).add (TendsJet.const hp)).congr ?_ ?_
  · refine h.ne.mono fun i hi => .of_forall fun y => ?_
    simp only [boost, smul_smul, mul_inv_cancel₀ hi, one_smul, sub_add_cancel]
  · exact .of_forall fun _ => by simp only [zero_smul, zero_add]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
