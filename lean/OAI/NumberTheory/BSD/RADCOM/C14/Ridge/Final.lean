module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Placement
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Table
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor

/-!
# The simultaneous comparison from the one-tag inequality

Inactive inputs folded into ridge. One schedule aided by
a budget handling the cap and common step size.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Here] {R : Type} [Fintype R]
variable {L : Lodge W R} {P : Placement W R} {Z : Ridge W R} {D : Drum W}
variable {p : Param} {c d ρ budget M : ℝ} {H x : R → W.G.Back.NFlag} {A : W.C.Ob}

private theorem score_thicken {rel : Setoid R} (z : Z.Good D rel)
    (u : Offer rel A x) (z' : (thicken Z D A x M).Good (D.extend A) rel) (H) :
    Z.score (fun r => x r * H r) = (thicken Z D A x M).score H := by
  funext s B w
  apply le_antisymm
  · rw [z.score_le]
    intro r t
    apply (u.test r).simple.rec_cut_mul (H r) (s-t) (fun U => Z.tier r t B w * U ≤ _)
    · intro a
      rw [← mul_assoc, sub_sub]
      apply le_trans _ (z'.le_score r (t+a))
      apply mul_le_mul' _ le_rfl
      exact le_trans (by rw [add_sub_cancel_left]) (z.le_branch t)
    · intro _ _ l l'
      rw [Cut.mul_sup_cut]
      exact sup_le l l'
  · rw [z'.score_le]
    intro r t
    simp only [thicken, branch_apply]
    rw [Cut.finset_sup_mul]
    refine Finset.sup_le fun j _ => ?_
    apply le_trans _ (z.le_score r j)
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (NFlag.le_cut_mul _ _ (by linarith))

variable [AddCommGroup R]

private theorem bound [OneTag]
    (l : L.Good D.v) (h : D.Good) (hl : logPrime D.p ≤ p.T * p.P) (z : Z.Good D L.rel)
    (pl : P.Good L p D Z c budget) (tags : L.Tags p ρ H) (hc : 0 < c)
    (hρ : 0 ≤ ρ) (hd : 0 < d) (sm : d ≤ c / p.P^2)
    (size : Z.M + 3*(c*p.T*p.L^3) ≤ budget)
    (k : ℝ) :
    L.due D.v p.T (D.T d)
        ((p.P / (0.1*c)) •
          ((D.extend L.pkt).wave (Z.score (fun r => (c * p.alpha) • H r)) d).shift k)
      ≤ W.fee p.T L.sep L.X + 10*ρ + 1/p.L :=
  OneTag.bound (n := ⟨L,D,Z,P,p,c,ρ,H,d,budget⟩)
    ⟨l,h,hl,z,pl,tags,hc,hρ,hd,sm,size⟩ k

variable [BackAPI] [BackLocal] [DrumAPI] [OneTag]

private theorem inactive
    (l : L.Good D.v) (h : D.Good) (hl : logPrime D.p ≤ p.T * p.P) (z : Z.Good D L.rel)
    (pl : P.Good L p D Z c budget) (tags : L.Tags p ρ H) (hc : 0 < c)
    (hρ : 0 ≤ ρ) (hd : 0 < d) (sm : d ≤ c / p.P^2)
    (xok : Bid L.rel A x M) (mn : 0 ≤ M)
    (size : Z.M + p.alpha * M + 3*(c*p.T*p.L^3) ≤ budget) :
    L.due D.v p.T (D.T d * A)
        ((p.P * p.alpha / (0.1*c)) •
          eval D Z d p.alpha (A * L.pkt) (fun r => x r * (c • H r)))
      ≤ W.fee p.T L.sep L.X + 10*ρ + 1/p.L := by
  have ap := p.alpha_pos
  have pp := p.P_pos
  have u := scale p.alpha xok.toOffer
  have z' := thick_good z h u (fun r => by
    simpa only [mul_neg] using (xok.cap r).smul ap.le) (mul_nonneg ap.le mn)
  have w := widen_good h l z pl u (p.alpha*M)
  have eq (r) : p.alpha • (x r * (c • H r)) = p.alpha • x r * ((c*p.alpha) • H r) := by
    rw [NFlag.smul_mul, NFlag.smul_smul ap.le hc.le, mul_comm p.alpha c]
  rw [eval, NFlag.smul_smul (by positivity) (by positivity),
    show p.P * p.alpha / (0.1*c) * p.alpha⁻¹ = p.P / (0.1*c) by field_simp,
    funext eq, score_thicken z u z' (fun r => (c*p.alpha) • H r),
    ← extend_extend, ← T_extend]
  exact bound (D := D.extend A) l (h.extend u.register) hl z' w tags hc hρ hd sm size _

public theorem simultaneous [TapeComparison] [RidgePack] : Simultaneous where
  winPrice {W} _ {R} _ _ {L} {p} {pr} base {ρ} hρ H tags s ne hs M mn := by
    obtain ⟨c,hc,low⟩ := s.exists_min_image (fun c => c / p.P^2) ne
    have pp := p.P_pos
    have hd : 0 < c / p.P^2 := div_pos (hs c hc) (by positivity)
    obtain ⟨b,_,high⟩ := s.exists_max_image (fun c => 3*(c*p.T*p.L^3)) ne
    obtain ⟨D,Z,h,hp,z,supply⟩ := base.supply s ne hs
      (max 1 (p.alpha * M + 3*(b*p.T*p.L^3))) (lt_of_lt_of_le zero_lt_one (le_max_left ..))
    subst pr
    have fair : Fair D Z L.rel (c / p.P^2) p.alpha := ⟨h,z,hd,p.alpha_pos⟩
    refine ⟨table D Z (c / p.P^2) p.alpha, fair.table_good, ?_⟩
    intro c' hc' A x xu
    obtain ⟨P,pl⟩ := supply c' hc'
    refine inactive (D := D) base.toGood h base.log_le z pl tags (hs c' hc') hρ hd
      (low c' hc') xu mn ?_
    rw [add_assoc]
    exact add_le_add le_rfl (le_trans (add_le_add le_rfl (high c' hc')) (le_max_right ..))

end OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
