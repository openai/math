module
public import OAI.NumberTheory.BSD.RADCOM.ST.SeparatorBridge
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.ST.Cheap
import OAI.NumberTheory.BSD.RADCOM.ST.WindowLoss
import OAI.NumberTheory.BSD.RADCOM.ST.CrossVanish
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.PhaseTape
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma

namespace OAI.NumberTheory.BSD.RADCOM.ST
open OAI.NumberTheory.HeckeWeil.AR PhaseRF Sheet

private theorem num {ρ g t D x b₀ b y y' L z a M : ℝ}
    (p : 0 < ρ)
    (lower : t * g ≤ L)
    (loss : L = z + y' - x - y)
    (hz : z ≤ 0)
    (upper : y' - y ≤ b₀ + D * g)
    (ha : -x / ρ ≤ a)
    (hb : b₀ / ρ ≤ b + M) :
    g / ρ * (t - D) ≤ a + b + M := by
  rw [div_mul_eq_mul_div, div_le_iff₀ p]
  linarith [(div_le_iff₀ p).mp ha, (div_le_iff₀ p).mp hb]

private theorem crossing [EvalTheory] [SlotTheory] [KernelTheory] [PrSlotTheory]
    {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    {R : Rotation (W.evalBase S) G} (h : F.Seeded R) {p} (hp : p ∈ S) (w : ℝ) :
    CrossingBound R w (logPrime p) F.intensity F.Regular (fun B => F.charge B 0)
      (F.h w) (fun P => len (F.ker w P) / F.fam.ρ) := by
  intro P a hP ha B hm U hU Q b hQ hs hb f n thick
  have bound := hs.trans (B.sector_le_profile U)

  have x := h.k.reg_ker hP w
  have y := hQ.reg B w
  have he := h.rf.valid.eval B w
  have lo := R.window_le_loss he x y f n B.nuLo_pos.le
    (cross_vanish h n w hU hs thick)

  have ym := hQ.reg B B.mass
  have z := (x.map y.bundle he).sup y
  have epi := h.rf.maxEval.eval_epi (le_refl B.mass)
  have up := h.rf.deg_interval_le hp hm epi ym
    (h.k.map_slotKer_rad B hp hm Q) z le_sup_right
  rw [← gap_eq_sup] at up
  have depth : B.highDepth p (w - B.mass) ≤ B.nuHi * (w + B.h * logPrime p) := by
    rw [Box.highDepth, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (sub_le_self _ B.mass_nonneg) _) B.nuHi_pos.le
  have up' := up.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right depth (gap_nonneg ..)))

  have hz := (h.rf.tape.neutral w).le (x.inf (y.comap x.bundle he))
  rw [h.k.h_eq x, EReal.coe_le_coe_iff] at ha

  have e : len (F.ker w P) - len (F.ker w (P ⊔ Q)) =
      gap ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q) := by
    rw [h.k.ker_sup, h.k.ker_of_le_box bound, Arr.gap_map]
    · rfl
    · rw [W.η.src_arr, he.src]
      exact x.le
  dsimp only
  rw [← sub_div, e]
  refine num h.ρ_pos lo (W.cutLoss_eq he ..) hz up' ha ?_
  rw [Coh.qdeg, ← EReal.coe_le_coe_iff, ← F.charge_of_reg ym,
    h.charge_shift bound, EReal.coe_add]
  exact add_le_add hb le_rfl

public theorem cheapProof [EvalTheory] [SlotTheory] [KernelTheory] [PrSlotTheory] :
    CheapService where
  cheap {_} _ {S _ _ R} h {_} hu {_} hw := by
    obtain ⟨p, hp⟩ := S.exists_mem
    have l := h.tapeLaws hw
    exact cheap (h.sep hw) l.r_anti l.r_subadd (crossing h hp _) hu (R.vague_σ hu)
  negativeSep h _ hw := (h.sep hw).negativeSep

end OAI.NumberTheory.BSD.RADCOM.ST
