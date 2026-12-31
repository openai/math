module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Step

/-!
# Localizing a high average corner to a test-sized corner
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q : Chart G ι} {X Y : Cut S}
  {d e : ℝ} {W K : Chart G ι → Cut S}

namespace Scene

open Langlands

variable [Infinite ι] [A.DetectionLaws] (h : A.Scene) (hk : A.Invariant e K)

include h hk

theorem cell_null (f : Profile G) {X : MP G ι} (hx : X.mass = 0) (d : ℝ) :
    A.corner f d e (A.cell X) K = 0 := by
  obtain ⟨P,rfl⟩ := Chart.exists_width G ι d
  obtain ⟨_, v⟩ := h.variation_trace hk f.dual
  have zero : A.cell X P = (A.obj P).lo := by
    apply (h.mds.has_slot P X).size_eq_zero.mp
    rw [h.mds.size_slot, hx, min_eq_right (le_max_right ..)]
  rw [h.corner_trace_dual (h.inv_cell ..) hk f (P := P) rfl, zero, v.lo]

theorem local_test [T2Space G] [A.DivisorAlgebra]
    {f v : Profile G} {c α : ℝ} {i : ι} {X : Profile G}
    (hc : 0 < c) (hx : X.mass ≤ d-c)
    (hr : α * X.mass < A.corner f d e (A.cell (.single i X)) K)
    {s t : Strip G} (test : Test v s t) (hs : s.mass ≤ c) :
    ∃ u ≤ X, 0 < u.mass ∧ α * u.mass < A.corner f c e (A.cell (.single i u)) K ∧
      ∃ s' t', Test v s' t' ∧ u ≤ s'.profile ∧ s'.mass = s.mass ∧ t'.mass = t.mass := by
  let W (u : Profile G) := A.corner f d e (A.cell (.single i u)) K
  have w0 : W 0 = 0 := h.cell_null hk f (by simp) _
  have i0 : W 0 - α*(0 : Profile G).mass < W X - α*X.mass := by simpa [w0]
  obtain ⟨Y, u, l, r, s', t', ht, hu, hs', ht'⟩ :=
    step_test test (fun p => W p - α*p.mass) i0
  have yu : u ≤ X := le_add_self.trans l
  have my := Profile.mass_le_mass (show Y ≤ X from le_self_add.trans l)
  have my' : (Finsupp.single i Y).mass ≤ d-c := by
    rw [MP.mass_single]
    exact my.trans hx
  have mu : (Finsupp.single i u).mass ≤ c := by
    rw [MP.mass_single]
    exact (Profile.mass_le_mass hu).trans (hs'.trans_le hs)
  have r' : α*u.mass < W (Y+u) - W Y := by
    rw [Profile.mass_add, mul_add] at r
    linarith
  have k := h.cell_increment hk f (.single i Y) (.single i u) (d := d) (by linarith)
  rw [← Finsupp.single_add] at k
  have k' := r'.trans_le (k.trans (h.cell_width hk f hc (by linarith) mu))
  refine ⟨u,yu,u.mass_nonneg.lt_of_ne ?_,k',s',t',ht,hu,hs',ht'⟩
  intro e
  rw [h.cell_null hk f ((MP.mass_single ..).trans e.symm), ← e, mul_zero] at k'
  exact k'.false

end Scene
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
