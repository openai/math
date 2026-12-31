module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsSample
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI

/-!
# Characteristic preparation: Interface

For small perturbations (here: infinitesimal through all standard orders)
of the center news, we can prescribe formal jets of a solution along the
entire past cone. Through two derivatives the jets are controlled uniformly,
including in weighted norms toward spatial infinity; so is the gauge in
the bulk. These are the estimates we'll need to realize the jets by a
genuine solution of the reduced system.

Cf. CLK NF-NP. Here we use the Yang–Mills reduction instead.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Cartan Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable (r : Rig)

def Rig.w0 : WField := fun z => encode (r.b z) (r.A0 z)
def Rig.h0 : HField := drive r.b r.w0

/-- A preparation with formal solution `w`, second jet represented by `v`,
and bulk gauge `h`. -/
structure Prepared (w v : WField) (h : HField) : Prop where
  gauge (x) : x ∈ r.S → ContDiffAt ℝ ∞ h x
  germ (x) : x ∈ scri → ∀ᶠ y in 𝓝 x, FieldsAt r.b w h y
  char (x) : x ∈ scri → bil (inverse (r.b x) (w x)) (nu x) (nu x) = 0
  formal (x) : x ∈ scri → ∀ l, pds l (residual r.b w h) x = 0
  cd (x) : x ∈ scri → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y
  trace (x) : x ∈ scri → ∀ l : List (Fin 4), l.length ≤ 2 → pds l w x = pds l v x
  /-- Fourth-order agreement at vertex (with grading weights). -/
  tip (l : List (Fin 4)) (i : Slot) :
    l.length + (grade i).val < 4 → pds l (w - r.w0) 0 i = 0

/-- Estimates on differences from the center: all standard orders for
gauge difference (bulk) and for a representative of the second jets
(cone). Scaled bounds at both ends. -/
def PrepBounds (ε : Hy ℝ) (v : Hy WField) (h : Hy HField) : Prop :=
  ∀ (q : ℝ) (d : Hy ℝ) (F : V 4 → V 4) (x : Hy (V 4)), Sample r q d F x →
    AllJetAt .base (ε * d ^ q) (zoomH d ((h - r.h0) ∘ F)) x ∧
    (Ev (F (d • x) ∈ scri) →
      AllJetAt .base (ε * d ^ q) (zoomW d ((v - r.w0) ∘ F)) x)

/-! ### The reduced-system reference fields at scaled points -/

def Rig.modelB (q : ℝ) : Mat 4 4 := coframe (r.model q)
def Rig.modelW (q : ℝ) : WVal := encode (r.modelB q) (r.model q)

def Rig.bAt (d : ℝ) (F : V 4 → V 4) : BField := zoom d (pullB r.b F)
def Rig.wAt (d : ℝ) (F : V 4 → V 4) : WField := zoomW d (r.w0 ∘ F)
def Rig.hAt (d : ℝ) (F : V 4 → V 4) : HField := zoomH d (r.h0 ∘ F)

/-- Regularity and bounds near a scaled point. -/
structure BaseAt (b : Hy BField) (w : Hy WField) (h : Hy HField) (x : Hy (V 4)) :
    Prop where
  good : Ev (∀ᶠ y in 𝓝 x, FieldsAt b w h y ∧ residual b w h y = 0)
  boundB : AllJetAt .base 1 b x
  boundW : AllJetAt .base 1 w x
  boundH : AllJetAt .base 1 h x
  det : (b x).det ≐ 1
  reg : ∃ B W, RegularPair B W ∧ Near (𝓝 B) (b x) ∧ Near (𝓝 W) (w x)

class RefAPI : Prop where
  fields {r : Rig} (hr : r.Good) (x) (hx : x ∈ r.S) :
    FieldsAt r.b r.w0 r.h0 x ∧ cx r.b r.w0 x = r.A0 x ∧ residual r.b r.w0 r.h0 x = 0

  sample {r : Rig} (hr : r.Good) {q} {d : Hy ℝ} {F} {x : Hy (V 4)}
      (hx : Sample r q d F x) :
    BaseAt (r.bAt d F) (r.wAt d F) (r.hAt d F) x

  model {r : Rig} (hr : r.Good) (q : ℝ) :
    RegularPair (r.modelB q) (r.modelW q) ∧
    inverse (r.modelB q) (r.modelW q) = eta 4 ∧
    ∀ d : ℝ, 0 < d → scaleW d (r.modelW q) = r.modelW q

  ends {r : Rig} (hr : r.Good) {q} {d : Hy ℝ} {F} {x : Hy (V 4)}
      (hx : Sample r q d F x) (hd : d ≺ 1) :
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => r.bAt d F y - r.modelB q) x ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => r.wAt d F y - r.modelW q) x ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (r.hAt d F) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
