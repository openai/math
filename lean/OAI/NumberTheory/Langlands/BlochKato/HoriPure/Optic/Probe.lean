module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Optic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Matched probes for an optic

Using fresh epochs, cover the q slot by many tiny probes which pair with
large probes on the other side of the seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {A : Slots G ι S}
  {i : Bool} {q : Chart G ι}

namespace Optic

open Langlands

variable {r : Room A i q} (o : Optic r)

def length (k : ZIdx) : ℝ := (o.band.big k).mass

theorem lim_length : Tendsto (fun k => o.length k / zMass k) thinU.f (𝓝 1) :=
  o.band.big_lim

variable (k : ZIdx)

/-- Matched probes on p and q. -/
structure Match (X Y : MP G ι) : Prop where
  width : X.mass = o.length k
  sum : (X ⊔ o.gauge k).mass = X.mass + (o.gauge k).mass
  slot_le : A.slot r.p X ⊓ A.slot q Y ≤ o.seam k

theorem Match.le {o : Optic r} {k X Y} (m : o.Match k X Y) : (X ⊔ o.gauge k).mass ≤ 1 := by
  rw [m.sum, m.width, o.gauge_mass]
  exact (add_le_add (o.band.big_le k) le_rfl).trans (add_sub_cancel ..).le

private theorem rect (X Y : MP G ι) :
    A.rect r.p q X Y = A.slot r.p X ⊓ A.slot q Y := by
  have x := (r.passive_p X).has
  have y := (r.passive_q Y).has
  rw [Slots.rect, r.up.obj, r.uq.obj,
    Ivl.rect_eq x y Ivl.bare_unit Ivl.unit.supported.unitK.ivlI, Ivl.cyl_unit x, Ivl.cyl_unit y]

variable [Infinite ι]

private theorem exists_match (Z : MP G ι) :
    ∃ X Y, o.Match k X Y ∧ (Z ⊔ Y).mass = Z.mass + (o.band.tiny k).mass := by
  classical
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (Z.support ∪ (o.gauge k).support)
  have hj' := not_or.mp (mt Finset.mem_union.mpr hj)
  have d (W : MP G ι) (hw : j ∉ W.support) (f : Profile G) :
      Disjoint W.support (Finsupp.single j f).support :=
    (Finset.disjoint_singleton_right.mpr hw).mono_right Finsupp.support_single_subset
  refine ⟨.single j (o.band.big k).profile, .single j (o.band.tiny k).profile,
    ⟨MP.mass_single .., MP.mass_sup_epochs (d _ hj'.2 _).symm, ?_⟩, ?_⟩
  · rw [← rect]
    exact A.tile_le_tri _ _ j (o.band.test k)
  · rw [MP.mass_sup_epochs (d _ hj'.1 _), MP.mass_single]
    rfl

/-- Cover the q unit by probes. It suffices to test probe targets and show
the qualifying profiles are closed under join. -/
theorem span [T2Space G] (R : MP G ι → Prop)
    (hs : ∀ Y Y', R Y → R Y' → R (Y ⊔ Y'))
    (h : ∀ X Y, o.Match k X Y → R Y) :
    ∃ Z, R Z ∧ A.slot q Z = Cut.unit := by
  let d := (o.band.tiny k).mass
  have pos : 0 < d := Strip.mass_pos _
  have build (n : ℕ) : ∃ Z, R Z ∧ n * d ≤ Z.mass := by
    induction n with
    | zero =>
      obtain ⟨X, Y, m, -⟩ := o.exists_match k 0
      exact ⟨Y, h X Y m, by rw [Nat.cast_zero, zero_mul]; exact Y.mass_nonneg⟩
    | succ n ih =>
      obtain ⟨Z, hz, le⟩ := ih
      obtain ⟨X, Y, m, e⟩ := o.exists_match k Z
      refine ⟨_, hs Z Y hz (h X Y m), ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, e]
      exact add_le_add le le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  obtain ⟨Z, hz, le⟩ := build n
  exact ⟨Z, hz, slot_full r (((div_lt_iff₀ pos).mp hn).le.trans le)⟩

end Optic

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
