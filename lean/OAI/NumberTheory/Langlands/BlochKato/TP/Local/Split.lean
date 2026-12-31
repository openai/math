module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pens
import Mathlib.LinearAlgebra.Span.Defs

/-! # Splitting arguments for sweeps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Sweep

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

/-- Splitting across an intermediate frequency, on a preserved submodule M. -/
theorem Sweeping.split {S : Sweep R V} {a : ℝ} (h : Sweeping S a)
    {s t : ℝ} (hst : s ≤ t) {M : Submodule R V}
    (hm : ∀ {v}, v ∈ M → S s v ∈ M) :
    M ⊓ S.low s ⊔ M ⊓ S.band s t = M ⊓ S.low t ∧
    Disjoint (M ⊓ S.low s) (M ⊓ S.band s t) := by
  refine ⟨le_antisymm
    (sup_le (inf_le_inf_left _ (h.low_mono hst))
      (inf_le_inf_left _ inf_le_right)) ?_, ?_⟩
  · intro v hv
    exact Submodule.mem_sup.mpr
      ⟨_, ⟨hm hv.1, h.low s v⟩, _,
       ⟨M.sub_mem hv.1 (hm hv.1), h.high s v,
          (S.low t).sub_mem hv.2 (h.low_mono hst (h.low s v))⟩, S.plus_rest s v⟩
  · exact Submodule.disjoint_def.mpr fun _ h₁ h₂ => S.kill h₁.2 h₂.2.1

variable {A : Type} [Zero A] [One A]
variable {P : Pens A R V} {x : ℕ} {M : Submodule R V}

def Pens.Stable (P : Pens A R V) (x : ℕ) (M : Submodule R V) : Prop :=
  ∀ n, ∀ {v}, v ∈ M → P.run x n v ∈ M

/-- Translation in frequency. -/
def PenLaws.shift (hp : PenLaws P) (hm : P.Stable x M)
    {l t} (h : FitsMark x l t) :
    ↥(M ⊓ (P.cut x).low t) ≃ₗ[R] ↥(M ⊓ (P.cut x).band l (l+t)) where
  toFun v := ⟨P.put x l t v,hm (.put l t) v.property.1,hp.put_band h _⟩
  invFun v := ⟨P.read x 1 t v,hm (.read 1 t) v.property.1,hp.read_low ..⟩
  left_inv v := Subtype.ext ((hp.read_put_apply h _).trans (hp.read_fix 1 v.property.2))
  right_inv v := Subtype.ext (hp.put_read_apply h v.property.2)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
