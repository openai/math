module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
public import OAI.NumberTheory.Langlands.CutLimit

/-!
# Tensor through bounded spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Topology

namespace Cut

open Langlands

variable {S : Space} {ι : Type*} {f : ι → Cut S} {M : Cut S}

/-- Tensoring a bare span with an independent passenger. -/
theorem tensor_span (b : BddAbove (range f)) (u : (span f).Bare)
    (a : Apart M (span f)) (d : ∀ i, Apart M (f i)) :
    M ⊗ᵤ span f = span (fun i => M ⊗ᵤ f i) := by
  classical
  let g i := M ⊗ᵤ f i
  have le (i) : g i ≤ M ⊗ᵤ span f := tensor_mono le_rfl (le_span b i)
  have part (s : Finset ι) : (s.sup f).Bare :=
    u.of_le (Finset.sup_le fun i _ => le_span b i)
  have k (s : Finset ι) : Apart M (s.sup f) ∧ M ⊗ᵤ s.sup f = s.sup g := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, tensor_bot, Finset.sup_empty]
      exact ⟨a.mono (fun _ _ _ _ _ => Cut.smul_bot ..), rfl⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert,
        tensor_sup (u.of_le (le_span b i)) (part s) (d i) ih.1, ih.2]
      exact ⟨(d i).supK ih.1, rfl⟩
  symm
  refine Cut.eq_of_le_of_rk_ge (span_le le) ?_
  rw [rk_tensor u a.symm]
  exact (tendsto_nhds_unique ((tendsto_span b).cut_rk.const_mul M.rk)
    ((tendsto_span (bdd_range _ le)).cut_rk.congr'
      (.of_forall fun s => by rw [← (k s).2, rk_tensor (part s) (k s).1.symm]))).le

theorem span_tensor (b : BddAbove (range f)) (u : (span f).Bare)
    (a : Apart M (span f)) (d : ∀ i, Apart M (f i)) :
    span f ⊗ᵤ M = span (fun i => f i ⊗ᵤ M) := by
  rw [tensor_comm, tensor_span b u a d]
  exact congrArg span (funext fun _ => tensor_comm ..)

theorem sup_tensor_left {X Y : Cut S} (x : X.Bare) (y : Y.Bare)
    (a : Apart M X) (b : Apart M Y) :
    (X ⊔ Y) ⊗ᵤ M = X ⊗ᵤ M ⊔ Y ⊗ᵤ M := by
  rw [tensor_comm, tensor_sup x y a b, tensor_comm M, tensor_comm M]

end Cut

theorem Upright.assoc {S : Space} {p q : Pack} {X Y M : Cut S}
    (x : Upright p X) (y : Upright q Y) (w : p.wire ≠ q.wire)
    (a : Apart p.wire M) (b : Apart q.wire M) :
    (X ⊗ᵤ Y) ⊗ᵤ M = X ⊗ᵤ (Y ⊗ᵤ M) := by
  have d := y.apart ((apart_singleton.mpr (apart_wire_wire.mpr w.symm)).of_support
    (Local.singleton _) x.supports)
  rw [Cut.tensor_comm, Cut.tensor_comm X, Cut.tensor_comm Y M,
    ← Cut.tensor_assoc y.bare x.bare (y.apart b).symm (x.apart a).symm d, Cut.tensor_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
