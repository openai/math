module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Booth.Bell

/-!
# Paying joint comparison costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

/-- Rectangle xz cost slope × m. As e→0, rate tends to r. -/
def slope (e r : ℝ) := (r + 7*e)*(1+e) + e

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L]
namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable {B : Box (Pole K)} {r s : ℝ}

variable [OrderBot L] {x₀ x₁ x₂ v : Pole K}
include b

/-- Pay two eroded penalties jointly, from either placement. -/
private theorem pay [HaveEdgeGeometry] [Valley L]
    (ht : b.Height B r s) (grip : p.Grip x₀ v)
    (ra : Rebate R F p.mass e A x₁) (rb : Rebate R F p.mass e x₀ x₂) :
    b.U B ⊔ b.V B ≤ W (cut B x (x₁+x₂)) ⊔ (shadow W z x F B ⊔ W (cut B y v)) := by
  have use_penalties {X i j : Pole K} (eq : x₁+x₂ = j+i)
      (rbt : Rebate R F p.mass e X i) (nj : 0 ≤ j) (wj : mass j = p.mass - 3*e) :
      W (cut (cut B x j) z X) ≤
        W (cut B x (x₁+x₂)) ⊔ (shadow W z x F B ⊔ W (cut B y v)) := by
    rw [eq, cut_add]
    refine (b.price.redeem b.zx b.disc rbt b.ea ?_ ?_).trans (sup_le ?_ le_sup_left)
    · rw [t.w_away b.zx.symm, ht.wz]
      exact le_add_of_nonneg_right b.disc.pos.le
    · rw [t.w_cut, wj, ht.wx]
      linarith [ht.large, b.ap, b.pos]
    · exact (b.rect.sieve_mono (cut_le nj)).trans (le_sup_left.trans le_sup_right)
  apply sup_le
  · refine (sieve_hit grip).trans (sup_le ?_ ?_)
    · rw [cut_comm]
      exact (b.rect.mono (cut_mono (cut_anti rb.le))).trans
        (use_penalties (add_comm ..) ra rb.nn rb.width)
    · exact (b.rect.mono (cut_mono (cut_le b.nnA))).trans (le_sup_right.trans le_sup_right)
  · refine (sieve_hit grip).trans (sup_le ?_ ?_)
    · exact (b.rect.mono (cut_mono (cut_anti ra.le))).trans
        (use_penalties rfl rb ra.nn ra.width)
    · exact (b.rect.mono (cut_mono (cut_le b.nnA))).trans (le_sup_right.trans le_sup_right)

/-- Shadow cost after both payments in y-probe rectangle. -/
private theorem cost {C : Box (Pole K)} {q : ℝ}
    (wx : (t.atBox C).w x = r - p.mass + 6*e)
    (wy : (t.atBox C).w y = q) (nq : 0 ≤ q)
    (wz : (t.atBox C).w z = p.mass + m) (lt : 4*p.mass ≤ r) :
    gap (W C) (shadow W z x F C) ≤
      q * (slope e r * m * (t.atBox C).coeff {y,z,x}) := by
  rw [b.price.shadow_gap b.zx b.disc (by linarith [b.disc.pos,b.ea])
    (by linarith [b.pos,b.ea]), b.toAx.coeff_y,
    wz, wx, wy, max_eq_left nq, b.disc.width]
  rw [mul_left_comm q]
  have sum : p.mass + m + (r - p.mass + 6*e) ≤ r+7*e := by linarith [b.disc.small]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg nq (Weight.coeff_nn ..))
  have pos := mul_nonneg (by linarith [b.pos] : 0 ≤ 1+e) b.disc.pos.le
  unfold slope
  linarith [mul_le_mul_of_nonneg_right sum pos, sq_nonneg ((1+e)*m), b.disc.energy]

variable [Valley L] [HaveEdgeGeometry]

theorem probe_cost
    (ht : b.Height B r s) (grip : p.Grip x₀ v)
    (nv : 0 ≤ v) (small : mass v ≤ s + p.flip.mass)
    (rb : Rebate R F p.mass e x₀ x₂) :
    gap (b.U B ⊔ b.V B) (shadow W z x F B ⊔ W (cut B y v)) ≤
      mass v * (slope e r * m * (t.atBox B).coeff {y,z,x}) := by
  obtain ⟨x₁,ra⟩ := b.rebate
  let D := cut B x (x₁+x₂)
  obtain ⟨q,g⟩ := glass ((t.atBox D).w y) nv
  let C := cut D y q
  have le : D ≤ B := cut_le (add_nonneg ra.nn rb.nn)
  have le' : C ≤ B := (cut_le g.apart.right).trans le
  calc
    _ ≤ gap (W D) _ := gap_le (pay b ht grip ra rb)
    _ ≤ gap (W C) _ := gap_le <| (b.rect.span g).ge.trans <| sup_le
      ((b.rect.mono (cut_mono le)).trans (le_sup_right.trans le_sup_right)) le_sup_left
    _ ≤ gap (W C) (shadow W z x F C) :=
      gap_anti_right ((b.rect.sieve_mono le').trans le_sup_left) _
    _ ≤ _ := by
      have eq : (t.atBox C).coeff {y,z,x} = (t.atBox B).coeff {y,z,x} := by
        rw [t.coeff_cut (by simp), t.coeff_cut (by simp)]
      rw [← eq]
      refine cost b ?_ ?_ (money nv) ?_ ht.large
      · rw [t.w_away b.xy.symm,t.w_cut,map_add,ra.width,rb.width,ht.wx]; ring
      · rw [t.w_cut,g.size,t.w_away b.xy,ht.wy,max_eq_left (sub_nonneg.mpr small)]
        ring
      · rw [t.w_away b.zy.symm,t.w_away b.zx.symm,ht.wz]

theorem joint (ht : b.Height B r s) (got : Receipt R p e s S F) :
    gap (b.U B ⊔ b.V B) (b.bell B) ≤
      (s+e) * (slope e r * m * (t.atBox B).coeff {y,z,x}) := by
  obtain ⟨w,sl,all⟩ := got
  apply (b.bell_bound ht w sl).trans
  rw [← w.total, Finset.sum_mul]
  refine Finset.sum_le_sum (fun k hk => ?_)
  obtain ⟨_,rb⟩ := all k
  apply b.probe_cost ht (w.grip k) (w.loose.nn k) _ rb
  exact (Finset.single_le_sum (fun j _ => money (w.loose.nn j)) hk).trans
    (w.total.trans_le (by linarith [b.b]))

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
