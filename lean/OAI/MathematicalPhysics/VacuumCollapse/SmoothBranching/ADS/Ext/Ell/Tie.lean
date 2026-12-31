module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Hull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide

/-!
# Supported stress tie at zoom

This is the K counterpart of the tie idea (see also `TieRaw`), in the
perturbative regime. It preserves analyticity at the working bandwidth.
There is also a motion principle for any slide (see `Slide`) at slightly
reduced amplitude. The motion is local to a disc away from the terminal
region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra EE.Spot

def kDiffConn [Zoom] (g g₀ : KFieldM) (S : KFieldM) : KFieldV :=
  divDen g S - divDen g₀ S

namespace KTie

variable [Zoom]

structure Data where
  h : K
  a : K
  Λ : K
  T : KFieldM
  H : KFieldV
  w : ℝ
  e : ℝ
  W : Hy (Set (V 4))
  D : Hy (Set (V 4))
  gd : KFieldM
  P : KFieldM
  Vt : KFieldM
  f : KFieldV
  q : ℝ

variable [KRespond]

def Data.anchor (d : Data) : KFieldM := kcr d.h d.a d.Λ d.T d.H

def Data.corrected (d : Data) (B : KFieldM) : KFieldM :=
  kcr d.h d.a d.Λ (d.T + B) d.H

structure Valid [Respond] (d : Data) : Prop where
  anchor : Light d.w d.h d.a d.Λ d.T d.H
  zone : PathZone d.h d.a d.e d.W d.D d.gd
  close : KX d.h (5 * tieLoss * d.e) (d.anchor - d.gd)
  sourceP : KSourceM d.w d.P
  sourceVt : KSourceM d.w d.Vt
  sourceF : KSourceV d.w d.f
  supportP : Function.support d.P ⊆ hull d.W
  supportVt : Function.support d.Vt ⊆ hull d.D
  supportF : Function.support d.f ⊆ hull d.W
  width : tieLoss * d.e ≤ d.w
  smallP : KY d.h (5 * tieLoss * d.e) d.P
  smallVt : ∃ p > 0, KY d.h p d.Vt
  smallF : KY d.h d.q d.f
  enough : 10 * tieLoss * d.e ≤ d.q

structure Goal (d : Data) (B : KFieldM) : Prop where
  source : KSourceM d.w B
  support : Function.support B ⊆ hull d.W
  bound : KY d.h (d.q - tieLoss * d.e) B
  light : Light d.w d.h d.a d.Λ (d.T + B) d.H
  equation : divDen (d.corrected B) B =
    d.f - kDiffConn (d.corrected B) d.anchor (d.P + d.Vt)
  motion {p : ℝ} {x : KV 4} {m} :
    x ∈ kBelt → tieLoss * d.e ≤ p →
    Disjoint (disc p x) (hull d.D) →
    Slide p x m →
    (∀ t ∈ delta, ∀ y ∈ disc p x, Price (p + tieLoss * d.e) (m t y)) →
    Moves p x m d.T → Moves p x m d.H → Moves p x m d.P → Moves p x m d.f →
    Moves p x m B

end KTie

class TieTheory [Respond] [KRespond] : Prop where
  tie [Zoom] (d : KTie.Data) : KTie.Valid d → ∃ B, KTie.Goal d B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
