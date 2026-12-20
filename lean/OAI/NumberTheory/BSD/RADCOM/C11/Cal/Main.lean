module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI

/-!
# From planes, products and projection to Stage B
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter Market
open scoped Topology

private lemma tendsto_bill {f : Filter ℕ} {m : ℕ → Menu} {a K l t} (hs : Sale f m a K l t)
    (z : ℕ → Spot → ℝ)
    (idle : ∀ s, ¬ Live s → ∀ n, z n s = 0)
    (hz : ∀ s, Tendsto (fun n => z n s) f (𝓝 0)) :
    Tendsto (fun n => bill (t n) (z n)) f (𝓝 0) := by
  unfold bill
  rw [show (0:ℝ) = ∑ _ : Spot, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun s _ => ?_
  by_cases h : Live s
  · obtain ⟨c,b⟩ := hs.bounded s h
    apply squeeze_zero_norm' _ (show Tendsto (fun n => c * ‖z n s‖) f (𝓝 0) by
      simpa using (hz s).norm.const_mul c)
    filter_upwards [b] with n hn
    simpa [norm_mul, abs_of_nonneg (hs.nonneg n s)] using
      mul_le_mul_of_nonneg_right hn (norm_nonneg (z n s))
  · simp [idle s h, tendsto_const_nhds]

private lemma noMix {m : Menu} (hm : m.Valid) {s : Spot} (hs : s ≠ (none,true)) (x y) :
    (m s).gram false true x y = 0 := by
  obtain ⟨p,b⟩ := s
  cases b
  · simp [Lot.gram, Lot.avg, hm.safe]
  cases p
  · exact (hs rfl).elim
  simp [Lot.gram, Lot.avg, hm.quiet]

private lemma silent {m : Menu} (hm : m.Valid) {s} (hs : ¬ Live s) (i j x y) :
    (m s).gram i j x y = 0 := by
  obtain ⟨_|_, _|_⟩ := s <;> simp [Live] at hs
  cases i <;> simp [Lot.gram, Lot.avg, hm.quiet, hm.safe]

private lemma corr {l : Lot} {m : Menu} {t : Time}
    (h : ∀ i j x y, l.gram i j x y = bill t (fun s => (m s).gram i j x y))
    (k i x y) :
    l.corr k i x y = bill t (fun s => (m s).corr k i x y) := by
  simp only [Lot.corr, polar, h, bill, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma synthesize
    {C : Sheet} [C.Ab] [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
    [SectionBasic] {β : Beta} {G : Guard C} {f α P}
    (h : Prepared β G f α P)
    {l t K}
    (hs : Sale f (fun n => (P n).menu) (β.val⁻¹ / α) K l t)
    (hc : ∀ n, (P n).Claim β G (l n) (t n)) :
    ∃ D p, Calibrated β G f K D p := by
  choose D p hD hp ready hl he hh hd using hc
  have eq : l = (fun n => (p n).lot) := (funext hl).symm
  subst l
  have fee (i x) : Tendsto (fun n => (bill (t n) (fun s => (P n).fee s i x) : EReal))
      f (𝓝 0) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]
    exact tendsto_bill hs _ (fun s h0 n => by rw [(h.idle s h0 n).2]; rfl)
      (fun s => h.fee s i x)
  refine ⟨D, p, hD, hp, hs.valid, ready, ?_, ?_,
    fun n x => ((hh n x).trans_lt (EReal.coe_lt_top _)).ne,
    fun x => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (fee false x)
      (fun n => (hp n).vh_nonneg (hD n) _) (fun n => hh n x),
    fun y hy => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (fee true y)
      (fun n => (hp n).vd_nonneg _) (fun n => hd n y hy), hs.fourth, hs.cube, hs.corners⟩
  · intro i x y
    have idle (s) (h0 : ¬ Live s) (n) : ((P n).p s).defect β i x y = 0 := by
      have e : ∀ i j x y, ((P n).p s).lot.gram i j x y = 0 :=
        silent (h.input.valid n) h0
      simp [Ticket.defect, (h.idle s h0 n).1, Lot.corr, polar, e]
    apply (tendsto_bill hs (fun n s => ((P n).p s).defect β i x y) idle
      (fun s => h.defect s i x y)).congr
    intro n
    cases i <;> simp [Ticket.defect, he, corr (hs.gram n), bill,
      mul_sub, Program.menu, Finset.sum_sub_distrib]
  · intro x y
    rw [show β.val⁻¹ * (x ⬝ᵥ y)^2 = β.val⁻¹ / α * (α * (x ⬝ᵥ y)^2) from
          by rw [← mul_assoc (β.val⁻¹ / α), div_mul_cancel₀ _ h.pos.ne']]
    apply (hs.time.mul (h.mix x y)).congr
    intro n
    rw [hs.gram]
    symm
    apply Finset.sum_eq_single_of_mem (none,true) (Finset.mem_univ _)
    intro s _ hs
    exact mul_eq_zero_of_right _ (noMix (h.input.valid n) hs x y)

public theorem calibrated
    [Planes] [Products] [Market.Closing] [Launch] [SectionBasic] : AtoB where
  produce {C} _ _ _ _ _ _ _ _ _ _ {β u G A} hu hG ha hold := by
    obtain ⟨α, P, hp⟩ := Planes.prepare hu ha hold
    choose R hR claim using fun n => Products.run hG (hp.valid n)
    obtain ⟨K, l, t, hr, sale⟩ := Market.Closing.sell hu hp.input hR
      (div_pos (inv_pos.mpr β.pos) hp.pos)
    obtain ⟨D,p,h⟩ := synthesize hp sale (fun n => claim n _ _ (hr n))
    exact Launch.produce hu h

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
