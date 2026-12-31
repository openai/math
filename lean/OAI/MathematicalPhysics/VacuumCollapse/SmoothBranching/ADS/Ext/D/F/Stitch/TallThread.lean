module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Widths from pocket coordinates

As in `Stitch`, for descending an emission step (ADS demit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Set Geo

variable [Zoom] [ArcTheory] {b : Ann K} {w p : ℝ}
variable (r : b.Regular w) (hp : 6*w ≤ p)
include r hp

/-- A local section of the pocket chart over a Cartesian disc. -/
theorem thread {u : KV 4} (hu : High w (u 2)) :
    ∃ g, Hol g (disc p (b.pocketChart u)) ∧
      ∀ Y ∈ disc p (b.pocketChart u),
        g Y ∈ b.pocketBand ∧ b.pocketChart (g Y) = Y ∧ g Y ∈ disc (p - 3*w) u := by
  refine ⟨fun Y => Spring.patch b (u, Y - b.pocketChart u), ?_, ?_⟩
  · refine ((Spring.patch_rate r).hol (u, 0) ⟨Cove.band r hu, rfl⟩).comp
      ((Hol.const u).pair (Hol.id.sub (.const _))) ?_
    rw [disc_prod]
    refine fun Y hY => ⟨mem_disc_self, ?_⟩
    change High _ (_ - 0)
    rw [sub_zero]
    exact (mem_disc.mp hY).mono hp
  · intro Y hY
    have e := Spring.patch_lifts r hu (mem_disc.mp hY) (by linarith only [hp, r.width])
    rw [add_sub_cancel] at e
    exact e

variable {A B : Type} [Arcs A] [Arcs B] {S : Set A} {f : A × KV 4 → B}

/-- Descend over one disc. -/
theorem through {u : KV 4} (hu : High w (u 2))
    (hf : Hol (fun z => f (z.1, b.pocketChart z.2))
      (S ×ˢ (disc (p - 3*w) u ∩ b.pocketBand))) :
    Hol f (S ×ˢ disc p (b.pocketChart u)) := by
  obtain ⟨g, hg, e⟩ := thread r hp hu
  have sndG : Hol (fun z => g z.2) (S ×ˢ disc p (b.pocketChart u)) :=
    hg.comp Hol.id.snd (fun _ h => h.2)
  refine (hf.comp (Hol.id.fst.pair sndG) ?_).congr ?_
  · exact fun _ h => ⟨h.1, (e _ h.2).2.2, (e _ h.2).1⟩
  · intro z hz
    dsimp only
    rw [(e _ hz.2).2.1]

/-- Global version for narrow support. -/
theorem weave [Zero B]
    (hf : ∀ u ∈ b.pocketBand, High w (u 2) →
      Hol (fun z => f (z.1, b.pocketChart z.2)) (S ×ˢ (disc (p - 3*w) u ∩ b.pocketBand)))
    (supp : ∀ t : A × KV 4, t.1 ∈ S → f t ≠ 0 → High w (b.level t.2))
    (X) : Hol f (S ×ˢ disc p X) := by
  by_cases h : ∃ t ∈ S ×ˢ disc p X, f t ≠ 0
  · obtain ⟨⟨a, Y⟩, ⟨ha, hY⟩, n⟩ := h
    have s : High w (b.level Y) := supp (_, _) ha n
    rw [← disc_eq hY]
    obtain ⟨u, m, rfl⟩ := Door.exists_pocket r (Cove.tube r s)
    have hu := s
    rw [Door.level_chart r m] at hu
    exact through r hp hu (hf u m hu)
  · push Not at h
    exact (Hol.const 0).congr fun _ hz => (h _ hz).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch
