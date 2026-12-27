module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpLogic

/-! Information comparison on the ultraproduct. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter CategoryTheory
open scoped NNReal ENNReal Topology

namespace BSD.Probe.Stone

variable {P : Probe} {B : P.Stone} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
variable {U : (P.upScale F w).C} {A : Type*}

theorem Rep.price {x : (B.upScale F w).L U A} {y : ∀ i, B.L (U i) A}
    (h : Rep x y) (q : ℕ → B.Privacy) :
    (Privacy.star F w q).price x = Up.scale F w (fun i => (q i).price (y i)) := by
  rw [Privacy.star, Channel.price_eq]
  let p (i) {V} (a : V ⟶ U i) := (q i).read (B.pull a (y i))
  change _ = Up.scale F w (fun i => cost (p i))
  rw [← Up.transfer_cost p]
  · exact le_antisymm (cost_mono fun a => ((h.pull a).respects q).mpr)
      (cost_mono fun a => ((h.pull a).respects q).mp)
  · exact Eventually.of_forall fun i _ =>
      ⟨P.k.term,(P.k.nonempty_hom ..).some,(q i).read_quiet P.k.quiet_term _⟩

namespace Privacy

variable (F w)

theorem info_star_le (S q : ℕ → B.Privacy) (A : Type*) :
    (star F w S).info (star F w q) A ≤ Up.scale F w (fun i => (S i).info (q i) A) := by
  rw [star, Channel.info_eq]
  refine amount_le _ ?_
  intro U x hx
  obtain ⟨y,hy⟩ := exists_rep x
  rw [hy.price]
  exact Up.scale_mono (((hy.respects S).mp hx).mono fun _ hr => price_le_info _ _ hr)

theorem info_star (S q : ℕ → B.Privacy) (A : Type*) [Finite A] :
    (star F w S).info (star F w q) A = Up.scale F w (fun i => (S i).info (q i) A) := by
  cases isEmpty_or_nonempty A
  · simp
  refine le_antisymm (info_star_le ..) (le_of_forall_lt_imp_le_of_dense ?_)
  intro r hr
  have h : ∀ᶠ i in F, r < w i * (S i).info (q i) A :=
    (Up.tendsto_scale F w _).eventually (lt_mem_nhds hr)
  simp only [info, amount, ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨z,hz⟩ := Up.eventually_choose
    (fun i => ⟨P.k.term,_,(S i).read_const Classical.ofNonempty⟩) h
  let U : (P.upScale F w).C := Up.mkObj (fun i => (z i).1)
  let y : ∀ i, B.L (U i) A := fun i => (z i).2.val
  obtain ⟨x,hx⟩ := exists_of_finite y
  apply le_trans _ (price_le_info _ _ (hx.read_of S (Eventually.of_forall fun i => (z i).2.property)))
  rw [hx.price]
  exact ge_of_tendsto (Up.tendsto_scale ..) (hz.mono fun _ hi => hi.le)

theorem info_up_impl (S q : B.Privacy) (A : Type*) [Finite A] :
    S.up.info q.up A = S.info q A := by
  unfold up
  rw [info_star, Up.scale_one]
  exact tendsto_const_nhds.limUnder_eq

end Privacy

end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
