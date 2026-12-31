module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.TotalMargin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossUse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-! # Total fees satisfy the price framework -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open BlochKato.Convolution Arith
open scoped Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W} [M.Quality]
    {g : M.space.Gauge}

/-- Unadjusted height satisfies `SumLaw` (any labels). -/
theorem Realizes.sumLaw [HaveCross] (r : M.Realizes g) (u v : Set Wire) :
    Price.SumLaw (fun X => ↑(g.cut X)) (fun X => ↑(g.cut X)) (fun X => ↑(g.cut X)) u v := by
  intro K L A B e f ba _ X Y hX hY d hx hy
  dsimp only at hx hy ⊢
  have hx' : g.cut X ≠ ⊤ := fun h => hx (by rw [h, EReal.coe_ennreal_top])
  have hy' : g.cut Y ≠ ⊤ := fun h => hy (by rw [h, EReal.coe_ennreal_top])
  have ha : g.cut A = 0 := by rw [e, RawPP.Height.cut_axis]
  have hb : g.cut B = 0 := by rw [f, RawPP.Height.cut_axis]
  rw [r.height_cross hX hY d.snd.symm.snd.symm (.inl ba)
    (ha.symm ▸ ENNReal.zero_ne_top) (hb.symm ▸ ENNReal.zero_ne_top) hx' hy',
    ha, hb, ENNReal.toReal_zero, mul_zero, zero_mul, add_zero, add_zero,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_ennreal_toReal hx',
    EReal.coe_ennreal_toReal hy']

private theorem deduct (a b c d : ENNReal) (f g h j : ℝ)
    (hp : a + b + ENNReal.ofReal (h + j - (f + g)) ≤ c + d) :
    (a : EReal) - (f : EReal) + ((b : EReal) - (g : EReal)) ≤
      (c : EReal) - (h : EReal) + ((d : EReal) - (j : EReal)) := by
  have h₁ : (a : EReal) + b + ↑(h + j - (f + g)) ≤ (c : EReal) + d := by
    have t : (↑(a + b + ENNReal.ofReal (h + j - (f + g))) : EReal) ≤ ↑(c + d) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hp
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
      EReal.coe_ennreal_ofReal] at t
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_left ..))).trans t
  change (a : EReal) + -↑f + ((b : EReal) + -↑g) ≤
    (c : EReal) + -↑h + ((d : EReal) + -↑j)
  rw [add_add_add_comm, add_add_add_comm (c : EReal)]
  simp only [← EReal.coe_neg, ← EReal.coe_add]
  rw [show -f + -g = h + j - (f + g) + (-h + -j) by ring, EReal.coe_add, ← add_assoc]
  exact add_le_add h₁ le_rfl

variable [HaveCross] [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {ι : Type*} {v : ι → M.S.Place}
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]

/-- Cross rule for totals if the family factors across all relevant splits. -/
theorem Realizes.totalMargin_correctCross (r : M.Realizes g) (I : Finset ι)
    (Z L R : M.Locals v)
    {u w : Set Wire} (hu : Local u) (hw : Local w)
    (pair : ∀ z, Zone z → Zone zᶜ → u ⊆ z → w ⊆ zᶜ → ∀ c : M.Split z,
      ∀ i, ∃ p q, Z i = c.pointLR p q ∧ L i = c.pointL p ∧ R i = c.pointR q) :
    Price.CorrectCross g (M.totalMargin s I Z) (M.totalMargin s I L) (M.totalMargin s I R) u w := by
  intro A B X Y hX hY ba _ d ha hb hx hy
  obtain ⟨z,hz,hc,hl,hr,⟨c⟩⟩ := M.exists_split d
  have cr := HaveCross.cross c r hX hY (.inl ba) hl.snd.fst hr.snd.fst hl.snd.snd hr.snd.snd
    ha hb hx hy
  have huz : u ⊆ z := by
    obtain ⟨_,h,h',e⟩ := hl.fst
    exact Set.Subset.trans ((h.supports_iff hu).mp e) h'
  have hwz : w ⊆ zᶜ := by
    obtain ⟨_,h,h',e⟩ := hr.fst
    exact Set.Subset.trans ((h.supports_iff hw).mp e) h'
  simp only [totalMargin, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨p,q,e,f,g'⟩ := pair z hz hc huz hwz c i
  rw [e,f,g',cr.marginLaw (s i)]
  ring

theorem Realizes.totalMargin_correct (r : M.Realizes g)
    (hv : Pairwise (fun i j => (v i).Coprime (v j))) (I : Finset ι)
    (Z : M.Locals v) (bounded : ∀ i, IsScalarBound 0 (Z i))
    {u : Set Wire} (hu : Local u)
    (carry : ∀ z, Zone z → Zone zᶜ → u ⊆ z → ∀ c : M.Split z,
      ∀ i, ∃ p, Z i = c.pointL p) :
    ∃ C, Price.Correct g (M.totalMargin s I Z) u C := by
  obtain ⟨C,hc,lip⟩ := M.totalMargin_lip s I Z bounded
  refine ⟨C, hu, hc, fun X Y => deduct _ _ _ _ _ _ _ _ (r.margin_loss s hv I Z X Y),
    M.totalMargin_prod s I Z, M.totalMargin_axis s I Z, lip, ?_, ?_⟩
  · intro X d hx
    obtain ⟨z,hz,hc,hl,hr,⟨c⟩⟩ := M.exists_split d
    obtain ⟨_,h,h',e⟩ := hl
    have huw := Set.Subset.trans ((h.supports_iff hu).mp e) h'
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨p,hp⟩ := carry z hz hc huw c i
    have hx' : g.cut X ≠ ⊤ := by rw [show g.cut X = 0 from hx]; exact ENNReal.zero_ne_top
    rw [hp, r.margin_zero (s i) p hr hx', mul_zero]
  · let N : M.Locals v := fun _ => 0
    have he : M.totalMargin s I N = fun _ => 0 := by
      funext X; simp [N, totalMargin]
    rw [← he]
    apply r.totalMargin_correctCross s I Z Z N hu Local.empty
    intro z hz hc huz _ c i
    obtain ⟨p,hp⟩ := carry z hz hc huz c i
    exact ⟨p, 0, by rw [hp, c.pointLR_zero_right], hp, (Port.sys_zero ..).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
