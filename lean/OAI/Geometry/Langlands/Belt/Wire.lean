module

public import OAI.NumberTheory.Langlands.Meter.Proj
public import OAI.NumberTheory.Langlands.Meter.Joint
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Intertwining meters by generators
-/

@[expose] public noncomputable section

open Filter Topology
namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands


open scoped Ac
open MeasurableSpace

variable {C : Ac} [Abel C] [Measured C] {X Y : C}
variable {S : Type*} [MeasurableSpace S]

/-- Intertwines all cell projectors (see Wire.proj). -/
def Wire (f : Mor X Y) (m : Meter (Sb X) S) (n : Meter (Sb Y) S) :=
  ∀ a, f.push (m.cell a) ≤ n.cell a

namespace Wire
variable {f : Mor X Y} {m : Meter (Sb X) S} {n : Meter (Sb Y) S}

theorem proj (h : Wire f m n) (a) : m.proj a ≫ₐ f = f ≫ₐ n.proj a := by
  by_cases ha : MeasurableSet a
  · exact m.proj_natural n ha (Mor.sends_iff_push.mpr (h _)) (Mor.sends_iff_push.mpr (h _))
  · simp [m.proj_not_meas ha, n.proj_not_meas ha]

theorem of_gen {G : Set (Set S)} (hG : generateFrom G = ‹MeasurableSpace S›)
    (h : ∀ a ∈ G, f.push (m.cell a) ≤ n.cell a ∧ f.push (m.cell aᶜ) ≤ n.cell aᶜ) :
    Wire f m n := by
  intro s
  by_cases hs : MeasurableSet s
  swap
  · simp [m.cell_not_meas hs]
  let p := fun a ↦ f.push (m.cell a) ≤ n.cell a
  refine (Meter.event_induction hG (fun a ↦ p a ∧ p aᶜ) h
    (by simp [p]) ?_ ?_ ?_ s hs).1
  · intro a _ ha; simpa using ha.symm
  · intro a b ha hb ia ib
    unfold p
    rw [m.cell_union ha hb, n.cell_union ha hb, Mor.push_sup,
      Set.compl_union, m.cell_inter ha.compl hb.compl, n.cell_inter ha.compl hb.compl]
    exact ⟨sup_le_sup ia.1 ib.1, le_inf
      ((f.push_mono inf_le_left).trans ia.2)
      ((f.push_mono inf_le_right).trans ib.2)⟩
  · intro u hu hm ih
    let : OrderClosedTopology (Sb Y) := RankMetric.orderClosedTopology _
    have km := m.tendsto_cell_iUnion hu hm
    have kn := n.tendsto_cell_iUnion hu hm
    exact ⟨le_of_tendsto_of_tendsto' (f.continuous_push.continuousAt.tendsto.comp km)
      kn (fun i ↦ (ih i).1),
      le_of_tendsto_of_tendsto' (f.continuous_push.continuousAt.tendsto.comp
        (m.tendsto_cell_compl hu (.iUnion hu) km))
        (n.tendsto_cell_compl hu (.iUnion hu) kn) (fun i ↦ (ih i).2)⟩

theorem of_marginals {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    {m : Meter (Sb X) (∀ i, S i)} {n : Meter (Sb Y) (∀ i, S i)}
    (h : ∀ i, Wire f (m.marginal i) (n.marginal i)) :
    Wire f m n := by
  apply of_gen Meter.generateFrom_pi_coords
  rintro _ ⟨i,t,ht,rfl⟩
  rw [← Set.preimage_compl, ← m.cell_marginal i ht, ← n.cell_marginal i ht,
    ← m.cell_marginal i ht.compl, ← n.cell_marginal i ht.compl]
  exact ⟨h i _, h i _⟩

end Wire

end OAI.Geometry.Langlands.Belt
