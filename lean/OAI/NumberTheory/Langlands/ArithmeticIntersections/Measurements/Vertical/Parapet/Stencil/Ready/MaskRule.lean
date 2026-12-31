module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Stencil.Masking

/-!
# Price control for literal masks

The term `debit` is the normalization. Robust costs, less strip baseline
and debit, lie between zero and fee on the input (its integrated positive
deficit for the threshold).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Stencil

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {a : Apt N} {w v : World D} {τ : ℝ}
variable {s : Stencil} {X : Raw p Ls} {T : Rig w a s.rack}

variable [Engine] [Nontrivial N] (M) [Good M]

lemma Ready.earns (h : s.Ready X T) (ht : τ ≤ 0) :
    Rig.Earns M T (body X T) s.claim τ := by
  intro j v p prev
  -- To see that arm j attains the capped extra, note that everyone else does.
  let price := capped s.d τ (s.low j.succ)
  let H := funds M a v price
  have low : price ≤ fun _ => s.d := fun _ => min_le_left ..
  have all : (∑ i, T.c.x i) ∈ H := by
    have x := h.input.up p.le
    have z := (tail_rides h.input T.c ht).up p.over
    rw [show (∑ i, T.c.x i) = X - tail X T.c by simp [tail]]
    exact H.sub_mem ⟨x.live 0,(x.post M a).mono low⟩
      ⟨z.live 0,(h.yields M ht p).mono fun q => (min_le_right ..).trans
        (add_le_add_left (s.low_head j.succ q) τ)⟩
  have others (i : Fin s.n) (hi : i ≠ j) : T.c.x i ∈ H := by
    refine ⟨(p.rides i).live 0,?_⟩
    rcases hi.lt_or_gt with e|e
    · exact (prev i e).mono low
    · exact (p.yields h.rig M i).mono fun q =>
        (min_le_right ..).trans (add_le_add_left (s.low_arm j.succ i e q) τ)
  have self : T.c.x j ∈ H := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at all
    exact (H.add_mem_cancel_right (H.sum_mem fun i hi =>
      others i (Finset.mem_erase.mp hi).1)).mp all
  refine ((p.yields h.rig M j).max self.2).mono fun q => ?_
  simp only [price, capped, claim, ← max_add_add_right]
  rw [inf_sup_left]
  exact max_le_max (min_le_right ..) le_rfl

lemma Ready.head_price (h : s.Ready X T) (p : T.Active 0 v) :
    v.Afford (body X T 0)
      (fee a (M.val w 0 X) s.target s.r.cell + changeBy s.r s.target (s.head.ask s.d)) := by
  have z := (tail_zero h.input T.c).up p.over
  have drop := fee_shrinks (a := a) (M := M) s.r (s.rate 0) (h.input.live 0) p.le
  refine bid_afford (s.head.legal z)
    ((((h.input.up p.le).acquire (s.rate 0)).mono drop).bind fun u k x => ?_)
  have pu : T.Active 0 u := ⟨p.over.trans k,p.arms.extend k⟩
  have base : tail X T.c ∈ funds M a u s.target :=
    (funds ..).sub_mem ⟨(h.input.up pu.le).live 0,x⟩ (sum_target M h.rig pu)
  exact ((z.up k).buy (s.rate 0) (s.head.rate _) (s.low_head 0) base.2).map fun _ l =>
    s.head.has (z.up (k.trans l)) h.rig.fast (h.late.extend (pu.over.trans l))

theorem Ready.bounds (h : s.Ready X T) :
    T.Bounds (body X T) s.debit (s.debit + fee a (M.val w 0 X) s.target s.r.cell) := by
  apply Rig.bounds
  · rw [← claim_credit]
    exact h.ok.lower s.rate_claim ((eventually_le_atBot 0).mono fun _ => h.earns M)
  · rw [debit,add_assoc]
    nth_rw 2 [add_comm]
    exact h.rig.upper M (fun _ => h.head_price M)

lemma Ready.cost (h : s.Ready X T) :
    w.Cost h.run (fee a (M.val w 0 X) s.target s.r.cell) := by
  simpa [Ready.run] using (h.bounds M).cost h.ok

/-- Free (also matching lower and upper normalizations in Ready.bounds)
if input meets threshold even just volume-a.e. on ribbon. -/
theorem Ready.free (h : s.Ready X T)
    (g : Stock a (M.val w 0 X) s.r.cell s.target) :
    w.Free h.run := by
  have post := h.input.posted (s.rate 0).cont g
  exact (h.cost M).mono (post.fee_zero _).le

end Stencil

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
