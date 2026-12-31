module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.APPhysicalBondi
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Extracting AP fields from a metric in Bondi gauge

Assume `[ExtractAPI]` (supplied by `Phy.extractProvider`). Given a conformally
compactified solution in Bondi coordinates, this picks the full AP frame,
connection and curvature by radial parallel transport, with an initial gauge
normalization at past null infinity.

Local-in-angle formulation. All regularity and bounds are local along the closed
segment from past null infinity. The `tends_extract_ram` assertion is for
convergence after reparametrizing the depth variable (to handle conormal
estimates in families).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Kerr (polar x ang)
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Set Filter
open scoped Topology

namespace BondiChart

def atDepth (p : Pt) (w : ℝ) : Pt := ((p.v, w), p.u)

/-- Local hypotheses on the nonnegative side of scri, along the segment. -/
def Along (P : Pt → Prop) (p : Pt) : Prop :=
  ∀ w ∈ Icc 0 p.w, ∀ᶠ q in 𝓝 (atDepth p w), 0 ≤ q.w → P q

def Good (b : BondiChart) (p : Pt) : Prop :=
  p.u ≠ 0 ∧ 0 ≤ p.w ∧ p.w < 2 ∧ Along (fun q => b.GoodAt (event q)) p

/-- Desired conclusions at a point on a ray: AP equations with
the correct metric and scri frame normalization. -/
structure Represents (b : BondiChart) (s : Pt → State) (p : Pt) : Prop where
  cd : ContDiffAt ℝ 2 s p
  full : FullAt 1 (fun _ => 1) s p
  metric : cg (fun _ => 1) s (event p) = b.h (event p)
  z : p.w = 0 → (s p).z 0 = basis 1
  k : p.w = 0 → (s p).k 0 = 0

end BondiChart

open BondiChart (atDepth Along)

class ExtractAPI where
  extract : BondiChart → Pt → State

  isEquiv_extract (b : BondiChart) : IsEquiv (extract b)

  represents_extract {b : BondiChart} {p : Pt} (hb : b.Good p) :
    b.Represents (extract b) p

  extract_unique {b : BondiChart} {p : Pt} (hb : b.Good p)
      {s : Pt → State} (he : IsEquiv s) (hs : Along (b.Represents s) p) :
    s p = extract b p

  /-- If input rescaled Weyl vanishes at a point so does extracted ψ. -/
  zero_extract {b : BondiChart} {p : Pt} (hd : b.d (event p) = 0) :
    (extract b p).ψ = 0

  cd_extract {k : ℕ∞ω} (hk : k ≤ ∞)
      {b : BondiChart} {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2)
      (hn : ∀ w ∈ uIcc 0 p.w, (b.h (event (atDepth p w))).det ≠ 0)
      (hc : ∀ w ∈ uIcc 0 p.w, ContDiffAt ℝ (k + 3) b.h (event (atDepth p w)))
      (hd : ∀ w ∈ uIcc 0 p.w, ContDiffAt ℝ k b.d (event (atDepth p w))) :
    ContDiffAt ℝ k (extract b) p

  tends_extract_ram {ι : Type} {l : Filter ι} {k : ℕ∞ω} (hk : k ≤ ∞)
      {bs : ι → BondiChart} {b : BondiChart} {p : Pt} {m : ℕ} (hm : 0 < m)
      (hb : b.Good (Pt.power m p))
      (hc3 : ∀ w ∈ uIcc 0 p.w, ∀ᶠ y in l ×ˢ 𝓝 (atDepth p w),
        ContDiffAt ℝ 3 (bs y.1).h (event (Pt.power m y.2)))
      (hc : ∀ w ∈ uIcc 0 p.w, TendsCAt (k + 1) l
        (fun i => (bs i).h ∘ event ∘ Pt.power m) (b.h ∘ event ∘ Pt.power m) (atDepth p w))
      (hc1 : ∀ w ∈ uIcc 0 p.w, ∀ a, TendsCAt (k + 1) l
        (fun i => pd a (bs i).h ∘ event ∘ Pt.power m) (pd a b.h ∘ event ∘ Pt.power m) (atDepth p w))
      (hc2 : ∀ w ∈ uIcc 0 p.w, ∀ a c, TendsCAt (k + 1) l
        (fun i => pd a (pd c (bs i).h) ∘ event ∘ Pt.power m)
        (pd a (pd c b.h) ∘ event ∘ Pt.power m) (atDepth p w))
      (hd : ∀ w ∈ uIcc 0 p.w, TendsCAt k l
        (fun i => (bs i).d ∘ event ∘ Pt.power m) (b.d ∘ event ∘ Pt.power m) (atDepth p w)) :
    TendsCAt k l (fun i => extract (bs i) ∘ Pt.power m) (extract b ∘ Pt.power m) p

export ExtractAPI (extract isEquiv_extract represents_extract extract_unique
  zero_extract cd_extract tends_extract_ram)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
