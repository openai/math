module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceEcho
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.SeedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.JTObjective

/-!
# Trap microscope: late-side and echo horizon API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
@[expose] public section

noncomputable section
open SmoothBranching

open Set Filter Topology
open scoped Matrix ContDiff

/-!
## Trap microscope at the Kerr cylinder edge

The late cell is just the closure of the retained late physical region.
This gives the JT objective on the late side of each edge point. Clean mark
density follows by looking at nearby winning edge points. The stain must be
confined in the limit to the possibly non-winning angle, along one causal
ray (we record just the causal bound).
-/

section
namespace JT

open Kerr Optics

/-- Wins: the edge point sends to a first arrival. -/
def WinsAt {S : Scene} (d : Deck S) (n : V 3) : Prop :=
  ∃ Q, d.cyl.Front d.cap Q ∧ d.cyl.Causal (edgePt d.f n) Q

variable {F : Film} (d : ∀ i, Deck (F.S i))

def late : Objective F where
  e i := (d i).c.symm
  cell i := closure ((d i).half ∩ (d i).c.symm ⁻¹' (F.S i).R)

structure NearBirth (n : V 3) : Prop where
  ok : ∀ i, (d i).Ok
  tends : Cyl.Tends 6 100 beam (fun i => (d i).cyl) (d 0).cyl
  edge : Cyl.EdgeTends 6 beam (fun i => (d i).cyl) (d 0).cyl
    (fun i => (d i).f) (d 0).f
  scale : Tendsto (fun i => (d i).R) beam (𝓝 (d 0).R)
  visible : ∀ x ∈ (F.S 0).R, ∃ y ∈ (F.S 0).D ∩ (F.S 0).scri, (F.S 0).h.Chron (F.S 0).A x y
  rare : ∀ U ∈ 𝓝 n, ∀ᶠ i in beam, ∀ m, rad m = 1 → m ∉ U → WinsAt (d i) m
  seed : ∀ᶠ i in beam, Barrier.Seed (F.S i) (F.K i)

structure Lit (n : V 3) : Prop where
  start : ∃ m, rad m = 1 ∧ edgePt (d 0).f m ∈ trace (late d).speck
  focused : ∀ m, rad m = 1 →
    (late d).Focused (edgePt (d 0).f m) {q | 0 ≤ q 0}
  stain : ∀ m, rad m = 1 → ∀ U ∈ 𝓝 (edgePt (d 0).f m),
    ∀ᶠ q in 𝓝 (edgePt (d 0).f m), q ∈ trace (late d).stain →
      m = n ∧ ((late d).met 0).Causal U (edgePt (d 0).f m) q
  base : ∀ i q, q 0 = 0 → x q ∈ Ioo 0 wallX →
    (q ∈ (late d).cell i ↔ x q ≤ (d i).f (ang q))
  safe : ∀ᶠ i in beam, ∀ m, rad m = 1 → WinsAt (d i) m →
    (d i).edgeAt m ∉ F.Spoiled i

class KerrAPI : Prop where
  lit {F : Film} {d : ∀ i, Deck (F.S i)} {n : V 3} : NearBirth d n → Lit d n

end JT
end

/-!
## Expansion of the echo horizon

Growth of the late area in the limiting discrete self-similarity model
implies positive expansion on every cut.
-/

namespace Barrier

class GlowAPI : Prop where
  glow {ρ : ℝ} {c : ADS.Star.Core} {g : V 4 → Mat 4 4} {h : Graph.Horizon} :
    Law.Echo ρ c g h →
    ∀ p, h.gap p = 0 → Expanding (Lor.ofSlice g) p h.gap (fun x => x 0)

end Barrier

/-!
## Helpers for points on the seam edge
-/

namespace Barrier

open Kerr Optics

variable {S : Scene} {D : Deck S} {n : V 3} {z : V 4}

lemma edge_mem_closure [Deck.API] (h : D.Ok) (hn : rad n = 1) :
    D.edgeAt n ∈ closure (S.G ∩ S.R) := by
  have hw : D.edgeAt n ∈ S.A ∩ S.W := ⟨S.LA (h.edge_cap hn).1.2, h.edge_W hn⟩
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp (h.edge_closure hn)).and_eventually
    (h.regular.isOpen.mem_nhds hw)).mono fun _ a => ⟨a.1.1, S.E0D a.1.2, a.2.2⟩

lemma edge_eq {f : V 3 → ℝ} (ht : z 0 = 0) (hx : x z = f (ang z)) :
    edgePt f (ang z) = z := by
  rw [edgePt, ← hx, ← ht, polar_repr]

lemma edge_eval (h : D.Late) (hn : rad n = 1) :
    x (edgePt D.f n) = D.f n ∧ ang (edgePt D.f n) = n := by
  have hlt := (h.edge.val _ hn).2.trans wallX_lt_two
  exact ⟨x_polar _ hlt hn, ang_polar _ hlt hn⟩

end Barrier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
