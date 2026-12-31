module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Booth

/-!
# Bell injectivity through plentiful tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable {B : Box (Pole K)} {r s : ℝ}

include b

theorem detect {c : L} (le : c ≤ W B)
    (h : ∀ j i, Gleam p e m F A S j i → c ≤ W (cut B x i)) :
    c ≤ ⊥ := by
  obtain ⟨n,i,cost,l,all⟩ := b.many _ (le_max_right ((t.atBox B).w x) 0)
  exact b.rect.exhaust_one l (cost.symm ▸ le_max_left _ _) le
    (fun k => h _ _ (all k).choose_spec)

theorem inj_u (w : (t.atBox B).w z = p.mass + m) : Disjoint (b.U B) (b.bell B) := by
  intro c le den
  apply b.detect (den.trans sieve_le)
  intro j i g
  have hit : c ≤ pane W (cut B z A) z x j i := by
    rw [← b.rect.pane_trace b.zx (cut_le b.nnA)]
    · exact le_inf (le.trans sieve_le) (den.trans (sieve_hit g))
    · rw [cut_at, sub_sub_cancel]
      exact g.apartJ.symm
    · rw [cut_away b.zx, sub_self]
      exact apart_zero g.apartI.left
  rw [pane, b.rect.zero, bot_sup_eq] at hit
  · exact hit.trans (b.rect.mono (cut_mono (cut_le b.nnA)))
  · rw [t.w_cut, w, b.widthA, g.width, add_sub_cancel_left]

theorem inj_v [Fine K] [HaveEdgeGeometry]
    (w : (t.atBox B).w z = p.mass + m) : Disjoint (b.V B) (b.bell B) := by
  intro c le den
  apply b.detect (den.trans sieve_le)
  intro j i g
  have hit : c ≤ pane W (cut B x A) z x j i := by
    rw [← b.rect.pane_trace b.zx (cut_le b.nnA)]
    · exact le_inf (le.trans sieve_le) (den.trans (sieve_hit g))
    · rw [cut_away b.zx.symm, sub_self]
      exact apart_zero g.apartJ.left
    · rw [cut_at, sub_sub_cancel]
      exact g.apartI.symm
  rw [pane_swap] at hit
  have both : c ≤ pane (soak W z y p) (cut B x A) x z i j := by
    rw [← b.price.cross_pane b.zy b.hush b.zx.symm b.zx b.xy.symm
      g.apartI.left g.apartJ.left]
    exact le_inf le hit
  have cost : ((t.drench z y p).atBox (cut B x A)).w z ≤ mass j := by
    rw [Weight.w_away _ b.zx.symm, t.drench_atBox, Weight.drench_i _ b.zy,
      w, g.width, add_sub_cancel_left]
  rw [pane, (b.price.soak_rect b.zy b.hush).zero cost, sup_bot_eq] at both
  exact (both.trans sieve_le).trans (b.rect.mono (cut_mono (cut_le b.nnA)))

/-- The two placements jointly: image in bell tests is detected by disc
tests plus y probes. The shortfall in total y probe mass from the full
y width is made up by the common penalty at each gleam. -/
theorem bell_bound [HaveEdgeGeometry]
    (ht : b.Height B r s) (w : Straw p e s) (sl : ∑ k, w.y k ≤ S) :
    gap (b.U B ⊔ b.V B) (b.bell B) ≤
      ∑ k, gap (b.U B ⊔ b.V B) (shadow W z x F B ⊔ W (cut B y (w.y k))) := by
  apply gap_detect
  intro c le all
  apply le_sieve.mpr
  refine ⟨le.trans (sup_le b.le_u b.le_v), fun j i g => ?_⟩
  obtain ⟨v,h1,h2,cost,ap⟩ := g.common
  refine b.rect.exhaust b.toAx g.apartJ.left g.apartI.left w.loose
    (ap.of_right (Finset.sum_nonneg (fun k _ => w.loose.nn k)) sl)
    (by rw [ht.wy,w.total,cost]; linarith) ?_ ?_
  · exact le.trans (sup_le
      ((b.hit_u h1).trans (sup_le_sup paneR le_rfl))
      ((b.hit_v h2).trans (sup_le_sup paneL le_rfl)))
  · obtain ⟨_,_,hj,hi,test,rfl,rfl⟩ := g.tests
    exact fun k => (all k).trans (sup_le_sup (b.rect.reads_hit b.zx hj hi test) le_rfl)

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
