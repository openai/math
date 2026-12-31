module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelLine
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cup

/-!
# Combining axial lamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Keel

variable {b : W.Booth T} {i : Bool}

def Carries (H : b.Keel i) (x : Trayful b.F i) : Prop :=
  ∀ M, M ≤ H.model ↔ M ≤ b.F.free ∧ ∀ p, M ≤ (x p).model

variable [W.slots.DivisorAlgebra] [b.F.Sound] [BasicAPI] [AxisAPI]

omit [BasicAPI] in
theorem pair (H K' : b.Keel i) :
    ∃ L : b.Keel i, L.model = H.model ⊓ K'.model := by
  have e : T.mass (H.c + K'.c) ≤ H.d + K'.d := by
    rw [map_add]
    exact add_le_add H.path.small K'.path.small
  have l := H.path.near.union K'.path.near
  have x := H.path.extend Set.subset_union_left (le_add_of_nonneg_right K'.nonneg)
    (le_add_of_nonneg_right K'.path.nonneg) l e
  have y := K'.path.extend Set.subset_union_right (le_add_of_nonneg_left H.nonneg)
    (le_add_of_nonneg_left H.path.nonneg) l e
  exact ⟨⟨_,_,_,_,_,x.inf y⟩,rfl⟩
theorem bundle [Fintype T.Bad] (x : Trayful b.F i)
    (h : ∀ p, ∃ H : b.Keel i, H.model = (x p).model) :
    ∃ H : b.Keel i, H.Carries x := by
  classical
  have t (v : Finset T.Bad) : ∃ H : b.Keel i, ∀ M, M ≤ H.model ↔
      M ≤ b.F.free ∧ ∀ p ∈ v, M ≤ (x p).model := by
    induction v using Finset.induction_on with
    | empty => exact ⟨blank b i, fun M => by simp⟩
    | @insert p v hp ih =>
      obtain ⟨H,e⟩ := ih
      obtain ⟨R,a⟩ := h p
      obtain ⟨L,s⟩ := pair R H
      refine ⟨L,fun M => ?_⟩
      rw [s,a,le_inf_iff,e,Finset.forall_mem_insert]
      exact and_left_comm
  simpa only [Finset.mem_univ, true_implies, Carries] using t Finset.univ

end Keel
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
