module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2

variable {S T : Type*}

theorem BitCode.map [DecidableEq T] {I O : Type*} [LT O]
    {A : I → Finset S} {B : O → Finset S} (h : BitCode A B)
    (f : S → T) :
    BitCode (fun i => (A i).image f) (fun o => (B o).image f) := by
  obtain ⟨y, inj, pred⟩ := h
  refine ⟨y, inj, ?_⟩
  intro o t ht x x' know
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact pred o s hs x x' (fun i hi => know i (Finset.mem_image_of_mem _ hi))


namespace BitIneq

theorem pullback [DecidableEq T] {w : Finset T → ℝ} (h : BitIneq w) (f : S → T) :
    BitIneq fun A => w (A.image f) := by
  intro I O _ _ _ A B code
  exact h _ _ (code.map f)

theorem closed : IsClosed {w : Finset S → ℝ | BitIneq w} := by
  simp only [BitIneq, _root_.Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  apply isClosed_le <;> fun_prop

theorem of_tendsto {w : Finset S → ℝ} {W : T → Finset S → ℝ} {F : Filter T} [F.NeBot]
    (h : ∀ A, Tendsto (fun i => W i A) F (𝓝 (w A))) (hW : ∀ᶠ i in F, BitIneq (W i)) :
    BitIneq w :=
  closed.mem_of_tendsto (tendsto_pi_nhds.mpr h) hW

end BitIneq
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
