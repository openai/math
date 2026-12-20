module
public import OAI.NumberTheory.EllipticRank.Flux.Packing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

variable {K : NSA.Obj.{0}} [z.G.Small K]
open Classical Scale

/-- Packing via integer matrices on disjoint coordinates. -/
theorem slots (p : Job m) (h : hcard I * hcard J ≤ hcard K) :
    ∃ f, Packing (fun _ : I => p.deck J) (p.deck K) f := by
  have hi := z.G.small_hFinite I
  have hj := z.G.small_hFinite J
  have hk := z.G.small_hFinite K
  obtain ⟨g,hg⟩ : ∃ g : I ⟶ᵢ J ⟶ᵢ K,
      ∀ i t i' t', g i t = g i' t' → i = i' ∧ t = t' := by
    standardize with hi hj hk h
    rw [← Nat.card_prod] at h
    let e := (Finite.equivFin (I × J)).toEmbedding.trans
      ((Fin.castLEEmb h).trans (Finite.equivFin K).symm.toEmbedding)
    exact ⟨fun i t => e (i,t),fun _ _ _ _ u => Prod.mk.inj (e.injective u)⟩
  let pick (i : I) := MatZ.pick z.G (fun t => g i t)
  let run (i) := Hom.actZ le_rfl p.V (pick i).transpose
  have : Legal run := by unfold run pick; legal
  refine ⟨Hom.copi run, by legal, fun i => ?_, fun i => ?_⟩
  · rw [Hom.copi_comp_single]; exact Moves.actZ ..
  refine ⟨_,Moves.actZ p.base le_rfl (pick i), ?_⟩
  refine Hom.pi_left_ext ?_
  intro i'
  rw [Hom.comp_assoc, Hom.copi_comp_single]
  unfold run
  rw [← Hom.actZ_comp]
  by_cases e : i = i'
  · subst i'
    have eq : (pick i).comp (pick i).transpose = MatZ.id z.G J := by
      apply MatZ.eq_of_entries; intro t u
      rw [MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.id_entry]
      by_cases eq : t = u
      · subst u; rw [ite_eq_left rfl,ite_eq_left rfl]
      · rw [ite_eq_right (fun h => eq (hg _ _ _ _ h).2.symm),ite_eq_right eq]
    rw [eq, Hom.actZ_id]
    apply Hom.ext
    simp (disch := licit)
  · have eq : (pick i).comp (pick i').transpose = 0 := by
      apply MatZ.eq_of_entries; intro t u
      rw [MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.zero_entry]
      exact ite_eq_right (fun h => e (hg _ _ _ _ h).1.symm)
    rw [eq, Hom.actZ_zero]
    apply Hom.ext
    intro x; rw [Hom.zero_apply, Hom.comp_apply, Hom.eval_apply]
    symm
    exact Hom.eval_single_of_ne e
