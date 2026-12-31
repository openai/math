module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Beacon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Backwind

/-! Single-axis earnings: it suffices to fill vertex charges via
action of even one edge lift, modulo a negligible-at-low ideal. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)


variable [∀ i, Measured (C i)]
variable {s : Station I} {factor : I → ℝ} {m : I → Marker}

private theorem tiny_flow (nn : ∀ i, 0 ≤ factor i) (x : ∀ i, Arena (C i) 1)
    (f : ∀ i, Mor ((x i).obj ⊥) ((x i).obj ⊤))
    (J : ∀ i, Sb ((x i).obj ⊤))
    (small : Tiny s factor m (fun i => len _ ((J i).defect ((x i).lo ⊤))))
    (agree : ∀ᶠ i in s.U.f, ∀ z, f i z - (x i).edge _ _ Arena.one_edge z ∈ J i)
    (reaches : ∀ v, Tiny s factor m (fun i =>
      max 0 (len _ (((x i).hi v).defect ((x i).lo v)) -
        len _ (((f i).push ((x i).hi ⊥)).defect ((x i).lo ⊤))))) (k : ℕ) :
    Tiny s factor m (fun i => (x i).cost (len _) k) := by
  refine ((Tiny.sum reaches).add small).smaller nn (fun i => Arena.cost_nonneg ..) ?_
  filter_upwards [agree] with i h
  apply Arena.single_cost
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
      ((len _).nonneg _)
  intro v


  rw [add_assoc, add_comm (len _ ((J i).defect _))]
  apply le_trans _ (add_le_add le_rfl (Arena.edge_bound (len _) _ _ _ _ _ h))
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ v))
  exact le_max_right ..

variable {q : Motion M 1} {base : I → Grade} {yaw : Vtx 1 → D}

def target (u : Hop M i 1) (base : Grade) (d : Vtx 1 → D) (v) :=
  len _ ((p.high (d v) (seat u base v)).defect (p.low (d v) _))

def current (u : Hop M i 1) (base : Grade) (d : Vtx 1 → D)
    (f : Mor (p.room (seat u base ⊥)) (p.room (seat u base ⊤))) :=
  len _ ((f.push (p.high (d ⊥) _)).defect (p.low (d ⊤) _))

theorem regen (nn : ∀ i, 0 ≤ factor i)
    (ok : ∀ᶠ i in s.U.f, p.Ok (q i))
    (J : ∀ i, Sb (p.room (seat (q i) (base i) ⊤)))
    (small : Tiny s factor m (fun i => len _ ((J i).defect (p.low (yaw ⊤) _))))
    (f : ∀ i, Mor (p.room (seat (q i) (base i) ⊥)) (p.room (seat (q i) (base i) ⊤)))
    (agree : ∀ᶠ i in s.U.f, ∀ d g,
      p.takes ((p.arc (q i) (base i)).step ⊥ ⊤ d) g → ∀ z, f i z - g z ∈ J i)
    (reaches : ∀ v, Tiny s factor m (fun i =>
      max 0 (p.target (q i) (base i) yaw v - p.current _ _ yaw (f i)))) (k : ℕ) :
    p.Sure s factor m q base yaw k := by
  refine tiny_flow nn (fun i => p.panel (q i) (base i) yaw) f J small ?_ reaches k

  filter_upwards [ok,agree] with i h e
  exact e _ _ (p.choose_flies h _ ⊥ ⊤ Arena.one_edge)

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
