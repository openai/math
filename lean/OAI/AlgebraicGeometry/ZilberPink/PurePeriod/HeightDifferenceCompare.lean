module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightDifference
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeightProjection
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity

/-!
# Comparing prices on a compact variety
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

open Filter

variable {X : Type} [Var X] [CompactSpace X]
variable [Finite ι] [Finite κ]

private lemma proj_heightDiff (v : X → ι → ℂ) (f : κ → ι)
    (n : ∀ x, v x ∘ f ≠ 0)
    (h : ∀ x, ∃ c : X → ℂ, c x ≠ 0 ∧ MorphAt (fun y => c y • v y) x) :
    ∃ B, ∀ x, Seen (v x) → |alt (v x) - alt (v x ∘ f)| ≤ B := by
  have vn x : v x ≠ 0 := fun e => n x (by rw [e]; rfl)
  cases isEmpty_or_nonempty X
  · exact ⟨0,fun x => isEmptyElim x⟩
  have : Nonempty ι := has_coord (vn (Classical.arbitrary X))
  let p x := CP.proj (v x)
  have r x : Rep (p x) (v x) := CP.rep_proj (vn x)
  have m : Morph p := by
    refine .of_morphAt ?_
    intro x
    obtain ⟨c,cn,k⟩ := h x
    apply MorphAt.of_rep k
    filter_upwards [k.tendsto (zc_singleton.compl.mem_znhds (smul_ne_zero cn (vn x)))]
      with y hy
    exact CP.rep_smul (r y) (left_ne_zero_of_smul hy)
  have hc := m.zk_range.zc (isCompact_range m.continuous).isClosed
  obtain ⟨B,b⟩ := alt_proj_closed hc f (by
    rintro w ⟨_,⟨x,rfl⟩,hw⟩
    obtain ⟨a,rfl⟩ := (r x).exists_unit_smul hw
    exact smul_ne_zero a.ne_zero (n x))
  exact ⟨B,fun x => b _ ⟨_,mem_range_self x,r x⟩⟩

namespace HeightDifference

lemma compare (P Q : X → HeightDifference ι κ)
    (h : ∀ x, ∃ v, RegularScale P v x ∧ RegularScale Q v x) :
    ∃ B, ∀ x u, (P x).Clear u → (Q x).Clear u → (Q x).heightDiff ≤ (P x).heightDiff + B := by
  obtain ⟨B,b⟩ := proj_heightDiff (fun x => (P x).crossCoordinates (Q x)) Sum.inr
    (fun x => tie_ne (Q x).na (P x).nb)
    (fun x => by obtain ⟨_,p,q⟩ := h x; exact crossCoordinates_local p q)
  refine ⟨B,fun x u p q => ?_⟩
  have s := p.crossCoordinates q
  have e := (sub_le_sub (alt_proj s Sum.inl) le_rfl).trans (abs_le.mp (b x s)).2
  change alt (tie _ _) - alt (tie _ _) ≤ _ at e
  rw [alt_tie p.seen.1 q.seen.2 (P x).na (Q x).nb,alt_tie q.seen.1 p.seen.2
    (Q x).na (P x).nb] at e
  unfold heightDiff
  linarith

end HeightDifference
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
