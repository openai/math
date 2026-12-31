module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.PhysicalPhase
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalFanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalCanonical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.Signal

/-!
# Visibility in the constructed solution

Interface from the auxiliary uniformized spacetime and optical
analysis, before detailed study of event horizon generators.
Provider in `Sight.Proof`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

set_option autoImplicit false
public section

open SmoothBranching
open Set Filter Topology Kerr Area
variable {S : Scene}

/-- Signal package for one restored deck. Here `d` supplies the metric of
its late cylinder and `b` the position relative to contact `C`. -/
structure Sight (D : Deck S) (p : Place S.N) (d : Backdrop) (b C : ℝ) : Prop where
  signal : (D.sky p).Signal p.g univ

  /-- Canonicity inputs. Only the extra accounting of light rays for
  short Scri remains. -/
  separated : (D.sky p).Separated univ
  shield : (D.sky p).Shield p.g univ
  full : C ≤ b → (D.sky p).Full
  extra : (D.sky p).Account S.scri → (D.sky p).Extra univ S.A (S.A ∩ S.W)

  finite : b < C → ∃ l : sph 2 → ℝ, Continuous l ∧ ∀ θ, (D.sky p).last θ = l θ

  /-- Visible region stays away from exit wall. -/
  away : D.Away (closure (D.sky p).seen ∩ S.R)
  compact (T) : Slice p.g univ T → IsCompact (T ∩ (D.sky p).horizon univ)
  black (T) : Slice p.g univ T → IsCompact (T \ (D.sky p).visible)

  /-- Late visibility in the complete case is positive gap.
  In particular all such points are retained. -/
  seen_gap : C ≤ b → ∀ x ∈ S.L ∩ S.W, (x ∈ (D.sky p).seen ↔ 0 < d.h.gap (D.c x))

  /-- Bridge to fan analysis. -/
  seen_late {x} : x ∈ S.L → x ∈ S.W →
    (x ∈ (D.sky p).seen ↔ D.c x ∈ D.cyl.vis D.cap)
  hor_late {x} : x ∈ S.L → x ∉ S.E →
    (x ∈ (D.sky p).hor ↔ D.c x ∈ D.cyl.rim D.cap)
  rim : MapsTo (p.e ∘ D.c.symm) (D.cyl.rim D.cap) ((D.sky p).horizon univ)
  iso : D.phys.IsoEmb p.g 40 (D.cyl.ok D.cap) univ (p.e ∘ D.c.symm)
  escape : Fan.Escape D.cyl D.cap (p.e ∘ D.c.symm)
  base : b < C → Fan.Base D.cyl D.f

  /-- Visibility of tip paths, and emitter signals. -/
  tip : b ≤ C → ∀ q, S.IsTip q → q 0 ∈ S.R → q 0 ∈ (D.sky p).seen
  exposed : b ≤ C → ∀ i, ∀ t ∈ S.I i, ∀ x, p.g.Causal univ x (p.e (S.emit i t)) →
    x ∈ (D.sky p).visible ∧ ∀ θ, ∃ u, (D.sky p).first x θ u
  approach (i) : ∀ K ⊆ (D.sky p).dom, IsCompact K →
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ z ∈ K, ∀ u, (D.sky p).first (p.e (S.emit i t)) z.2 u → z.1 < u

  /-- Visibility in the early piece factors through a visible seam point. -/
  seam {x} : x ∈ S.E → x ∈ (D.sky p).seen →
    ∃ y ∈ S.G ∩ (D.sky p).seen, S.h.Causal S.D x y

class SightAPI : Prop where
  sight : ∃ U ∈ Backdrop.spinning, ∀ {S : Scene} {D : Deck S} {p : Place S.N}
    {d : Backdrop} {b B C : ℝ} {f : News},
    d ∈ U → D.m = d.cyl.g → d.Phase D.f b B C → D.Ok →
    S.Restored p f → Emission S.g S.R S.a S.γ → D.Proper p → D.Sight p d b C

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
