module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein

/-!
# Local geometric uniqueness (API)

Vacuum germs (also allowing a cosmological constant) along a spacelike slice through
corresponding points are isometric
if the induced metric and second fundamental form agree along the slice.
This is the local PDE ingredient of Choquet-Bruhat–Geroch uniqueness.

Proof via wave coordinates; see `PDE.Harmonic`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

class LocalUnq : Prop where
  exists_isoEmbΛ {Λ : ℝ}
      {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N} {k : ℕ∞ω}
      (hk : 30 ≤ k) (hk' : k ≤ ∞) (hg : g.Einstein Λ k U) (hh : h.Einstein Λ k W)
      {f : V 3 → M} {f' : V 3 → N} {S : Set (V 3)} (hS : IsOpen S)
      (hf : CdOn (flat 3) M 30 f S) (hf' : CdOn (flat 3) N 30 f' S)
      (hm : MapsTo f S U) (hm' : MapsTo f' S W)
      (hp : ∀ x ∈ S, (g.first (flat 3) f x).PosDef)
      (hfirst : EqOn (g.first (flat 3) f) (h.first (flat 3) f') S)
      (hkData : EqOn (g.dataK (flat 3) f) (h.dataK (flat 3) f') S)
      {x : V 3} (hx : x ∈ S) :
      ∃ D F, f x ∈ D ∧ D ⊆ U ∧ g.IsoEmb h k D W F ∧ F ∘ f =ᶠ[𝓝 x] f'

theorem LocalUnq.exists_isoEmb [self : LocalUnq]
    {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N} {k : ℕ∞ω}
    (hk : 30 ≤ k) (hk' : k ≤ ∞) (hg : g.Vacuum k U) (hh : h.Vacuum k W)
    {f : V 3 → M} {f' : V 3 → N} {S : Set (V 3)} (hS : IsOpen S)
    (hf : CdOn (flat 3) M 30 f S) (hf' : CdOn (flat 3) N 30 f' S)
    (hm : MapsTo f S U) (hm' : MapsTo f' S W)
    (hp : ∀ x ∈ S, (g.first (flat 3) f x).PosDef)
    (hfirst : EqOn (g.first (flat 3) f) (h.first (flat 3) f') S)
    (hkData : EqOn (g.dataK (flat 3) f) (h.dataK (flat 3) f') S)
    {x : V 3} (hx : x ∈ S) :
    ∃ D F, f x ∈ D ∧ D ⊆ U ∧ g.IsoEmb h k D W F ∧ F ∘ f =ᶠ[𝓝 x] f' :=
  LocalUnq.exists_isoEmbΛ hk hk' hg.einstein hh.einstein hS hf hf' hm hm' hp hfirst hkData hx

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
