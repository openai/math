module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow

/-!
# Exact transfer, scalar energy

The energy scales by the same positive constant as lengths and degrees,
by directly pushing and lifting competitors. Likewise calls.
The optimizer in the finite energy setting transports, by
uniqueness of supporting flag.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg.Transfer

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set
variable {L M : Type*} [RankLat L] [RankLat M]
  {d : Deg L ℝ} {e : Deg M ℝ} {c : ℝ} {f : L → M}
  (h : d.Transfer e c f)
include h

lemma obj {x : F L} (hx : d.FinReg x) :
    e.obj (pushF f x) = c * d.obj x := by
  rw [Deg.obj, h.fd hx, smul_eq_mul, h.size_pushF_sq, Deg.obj]
  ring

omit h in
lemma emul_le_emul (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  refine ⟨fun hab => ?_, fun hab =>
    mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc.le)⟩
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
    using mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))

lemma energy : e.energy = (c : EReal) * d.energy := by
  apply le_antisymm
  · refine energy_le_iff.mpr fun y hy => ?_
    obtain ⟨x,hx,rfl⟩ := h.exists_finReg hy
    rw [h.obj hx, EReal.coe_mul, emul_le_emul h.pos]
    exact hx.obj_le_energy
  · rw [← emul_le_emul (inv_pos.mpr h.pos), ← mul_assoc, ← EReal.coe_mul,
      inv_mul_cancel₀ h.pos.ne', EReal.coe_one, one_mul, energy_le_iff]
    intro x hx
    rw [← emul_le_emul h.pos, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul,
      mul_inv_cancel₀ h.pos.ne', EReal.coe_one, one_mul, ← h.obj hx]
    exact (h.finReg.mpr hx).obj_le_energy

lemma s : e.s = c * d.s := by
  unfold Deg.s
  rw [h.energy, EReal.toReal_mul, EReal.toReal_coe]

lemma sigma : e.sigma = √c * d.sigma := by
  unfold Deg.sigma
  rw [h.s, mul_left_comm, Real.sqrt_mul h.nonneg]

lemma small : e.Small ↔ d.Small := by
  simp only [Small, Ne, ← top_le_iff]
  exact not_congr (by
    rw [← emul_le_emul h.pos (b := d.energy), EReal.mul_top_of_pos (EReal.coe_pos.mpr h.pos),
      h.energy])

lemma eFin : e.EFin ↔ d.EFin :=
  ⟨fun he => ⟨h.eBase.mp he.toEBase, h.small.mp he.small⟩,
   fun hd => ⟨h.eBase.mpr hd.toEBase, h.small.mpr hd.small⟩⟩

lemma eGood : e.EGood ↔ d.EGood :=
  ⟨fun he => ⟨h.eFin.mp he.toEFin, h.eClosed.mp he.closed⟩,
   fun hd => ⟨h.eFin.mpr hd.toEFin, h.eClosed.mpr hd.closed⟩⟩

lemma opt (hd : d.EFin) : e.opt = pushF f d.opt := by
  apply (h.eFin.mpr hd).opt_eq_of_support
  · rw [h.size_pushF, hd.size_opt, h.sigma]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.exists_finReg hy
    rw [h.fd hx, h.pair_pushF]
    exact mul_le_mul_of_nonneg_left (hd.support (hd.adm hx)) h.nonneg

lemma score (t : ℝ) {x} (hx : d.Reg x) :
    e.score t (f x) = c * d.score t x := by
  rw [Deg.score, h.deg hx, h.len_eq, Deg.score, smul_eq_mul]
  ring

open scoped Pointwise in
lemma H (t : ℝ) : e.H t = c * d.H t := by
  have hset : e.score t '' {y | e.Reg y} = c • (d.score t '' {x | d.Reg x}) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := h.exists_reg hy
      exact ⟨_, ⟨x,hx,rfl⟩, (h.score t hx).symm⟩
    · rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
      exact ⟨_, h.reg hx, h.score t hx⟩
  rw [Deg.H, hset, Real.sSup_smul_of_nonneg h.nonneg]
  rfl

lemma opt_iff {t x} : e.Opt t (f x) ↔ d.Opt t x := by
  rw [Opt, Opt, h.iff]
  exact and_congr_right (fun hx => by rw [h.score t hx, h.H, mul_right_inj' h.pos.ne'])

lemma good : e.Good ↔ d.Good := by
  constructor
  · intro he
    refine { toLaw := h.law.mp he.toLaw, closed := h.eClosed.mp he.closed, bdd := ?_ }
    obtain ⟨s,hs⟩ := he.bdd
    refine ⟨s / c, fun x hx => (le_div_iff₀' h.pos).mpr ?_⟩
    simpa only [h.deg hx, smul_eq_mul] using hs (h.reg hx)
  · intro hd
    refine { toLaw := h.law.mpr hd.toLaw, closed := h.eClosed.mpr hd.closed, bdd := ?_ }
    obtain ⟨s,hs⟩ := hd.bdd
    refine ⟨c*s, fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := h.exists_reg hy
    rw [h.deg hx]
    exact mul_le_mul_of_nonneg_left (hs hx) h.nonneg

lemma full : e.Full ↔ d.Full :=
  ⟨fun he => { toGood := h.good.mp he.toGood, top := h.reg_top.mp he.top },
   fun hd => { toGood := h.good.mpr hd.toGood, top := h.reg_top.mpr hd.top }⟩

lemma shift (t : ℝ) : (d.shift t).Transfer (e.shift t) c f :=
  h.plus (fun x _ => by rw [h.len_eq, smul_eq_mul, mul_left_comm])

end OAI.NumberTheory.BSD.RADCOM.Deg.Transfer
