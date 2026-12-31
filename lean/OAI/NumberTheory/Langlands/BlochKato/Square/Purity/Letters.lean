module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Express
public import OAI.NumberTheory.Langlands.BlochKato.Square.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.Square.Tint
public import Mathlib.Order.CompleteSublattice
import OAI.NumberTheory.Langlands.BlochKato.Square.Unwind

/-!
# The two generators

Assuming the two generators are available in a complete sublattice J
of fronds, the joint evaluations of J satisfy the Alphabet condition.
We allow for a permutation (fixing row posts) to bring dye wires into the
user lane, as required for tinting.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Set
open scoped Pointwise

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

private theorem dye {s : Set Wire} (ls : Local s) {g : Sym}
    (send : g • s ⊆ range user)
    {X : Cut S} (h : Ivl.unit.Has X) (sx : Supports s X) :
    ∃ u, token u = g • X := by
  have t := sx.smul g
  rw [← image_preimage_eq_of_subset send] at t
  obtain ⟨Y, -, e⟩ := user.exists_act (lane_local _ (ls.smul _)) t
  have hi : Y ≤ Cut.unit := by
    obtain ⟨f, a⟩ := user.exists_act_eq Y.supported
    rw [← Cut.smul_le_smul f, ← a, e, Cut.smul_unit]
    exact ((Cut.smul_le_smul g).mpr (show X ≤ Cut.unit from h.2)).trans_eq (Cut.smul_unit g)
  obtain ⟨z,rfl⟩ := (Cut.le_place_top.mp hi).exists_place
  exact ⟨OrderDual.toDual z, e⟩

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S}
variable [DivisorTheory] [GeometryTheory]
variable [Setup A]
variable [Zoom] [ZoomGeometry] [SeamTheory] [Amplification]

/-- Closure assumption in integral ambient: the two generators. -/
structure Includes (J : CompleteSublattice (Fronds A)) : Prop where
  pigments (u) : wash A u ∈ J
  slots (i V) : sliver A i V ∈ J

theorem letters {κ : Type} {J : CompleteSublattice (Fronds A)} (h : Includes J)
    {P : κ → Post G ι} (ins : ∀ i, Inside (P i))
    {s : Set Wire} (ls : Local s) {g : Sym}
    (fixes : ∀ i, g • P i = P i)
    (send : g • s ⊆ range user) :
    Alphabet A P s (fun X => ∃ x ∈ J, ∀ i, ev x (ins i) = g • X i) where
  dye {X} hx sx := by
    obtain ⟨u,e⟩ := dye ls send hx sx
    refine ⟨_, h.pigments u, fun i => ?_⟩
    change _ = g • tint ((P i).box A) X
    rw [ev_wash, e, tint_smul, (P i).smul_box bs, fixes]
  slot b V := ⟨_, h.slots b V, fun i => by rw [ev_sliver, (P i).smul_slot bs, fixes]⟩
  sup := by
    rintro X Y ⟨x,hx,a⟩ ⟨y,hy,b⟩
    exact ⟨_, J.infClosed hx hy, fun i => by rw [ev_inf, a, b, Pi.sup_apply, Cut.smul_sup]⟩
  inf := by
    rintro X Y ⟨x,hx,a⟩ ⟨y,hy,b⟩
    exact ⟨_, J.supClosed hx hy, fun i => by rw [ev_sup, a, b, Pi.inf_apply, Cut.smul_inf]⟩
  lub := by
    intro I ne X Y a e
    choose x hx f using a
    refine ⟨⨅ j, x j, J.sInfClosed (range_subset_iff.mpr hx), fun i => ?_⟩
    apply le_antisymm
    · have t (j) : ev (x j) (ins i) ≤ g • Y i := by
        rw [f, Cut.smul_le_smul]
        exact (e i).1 (mem_range_self j)
      exact (ev_iInf_le _).mpr ⟨(ev_has ..).1.trans (t ne.some), t⟩
    · rw [← Cut.smul_le_smul g⁻¹, inv_smul_smul]
      apply (e i).2
      rintro _ ⟨j,rfl⟩
      rw [← Cut.smul_le_smul g, smul_inv_smul, ← f, ev_le]
      exact (iInf_le x j) _

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
