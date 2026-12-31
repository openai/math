module

public import OAI.CategoryTheory.Langlands.Fishing.Trap
public import OAI.NumberTheory.Langlands.Meter.Joint
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Beacon halo
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

structure Bays (G : Type) [TopologicalSpace G] where
  u : ℕ → Set G
  opened (n) : IsOpen (u n)
  refines {x : G} {V} : V ∈ 𝓝 x → ∃ n, x ∈ u n ∧ u n ⊆ V

section

variable {H : Type} [TopologicalSpace H]

/-- Points all of whose basic neighborhoods reported a hit. -/
def Bays.halo (B : Bays H) (z : ℕ → Bool) : Set H :=
  {x | ∀ n, x ∈ B.u n → z n = true}

theorem Bays.closed (B : Bays H) (z) : IsClosed (B.halo z) := by
  apply isClosed_iff_frequently.mpr
  intro x hx n hx'
  obtain ⟨y, hy, hy'⟩ := (hx.and_eventually ((B.opened n).mem_nhds hx')).exists
  exact hy n hy'

instance [Nonempty H] [SecondCountableTopology H] : Nonempty (Bays H) := by
  obtain ⟨b, hb, -, h⟩ := exists_countable_basis H
  obtain ⟨t, ht, -⟩ := h.mem_nhds_iff.mp (univ_mem (f := 𝓝 (Classical.ofNonempty : H)))
  obtain ⟨u, rfl⟩ := hb.exists_eq_range ⟨t, ht⟩
  refine ⟨⟨u, fun n => h.isOpen (mem_range_self n), ?_⟩⟩
  intro x V hx
  obtain ⟨_, ⟨n, rfl⟩, he⟩ := h.mem_nhds_iff.mp hx
  exact ⟨n, he⟩

end

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem Bays.meas (B : Bays G) (n) : MeasurableSet (B.u n) :=
  (B.opened n).measurableSet

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e) (B : Bays G)

def lights : S.Label X (ℕ → Bool) :=
  Meter.pi (fun n => (lamp h (B.meas n)).signal) (fun _ _ => signal_commute h _ _)

theorem lights_read (n) :
    (lights h B).Read (lamp h (B.meas n)).signal (· n) := pi_read ..

theorem lights_left : ((lights h B).cyl X).Commute e := by
  rw [commute_pi_iff]
  intro n
  have he : ((lights h B).cyl X).marginal n = (lamp h (B.meas n)).signal.cyl X :=
    ((lights_read h B n).push (S.rankCyl X)).2
  rw [he]
  exact signal_left h (B.meas n)

end OAI.CategoryTheory.Langlands.Fishing
