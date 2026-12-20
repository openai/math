module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Sample
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Project
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Calls
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Matrix
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Loss

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Sheet Filter C11EC
open scoped Topology

namespace Calibrated
variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Ab] [SectionBasic]
  [C.Rectangle] {β : Beta} {G : Guard C} {u : Ultrafilter ℕ}
  {K : ℕ} {D : ℕ → Desk C} {p : ∀ n, Ticket (D n)}
  (h : Calibrated β G u K D p)
include h

theorem loss {m : ℕ → ℕ} {P : ∀ n, PiData (D n).W}
    (inf : Tendsto (fun n => (m n : ℝ)) u atTop)
    (proj : ∀ n, (p n).Projected (m n) (P n)) :
    PiData.ValidSeq u (shades K) (fun n => (p n).sample β K) P where
  symm := shades_symm _
  valid n := (proj n).valid
  tendsto_loss a w L d V hw hL large R sub card := by
    let t (n : ℕ) (i : (p n).c.ι) :=
      quadM (realM ((p n).lot.tint K i)) (liftW w)
    let err (n) := (p n).lot.avg (fun i => |t n i - (p n).lot.g true (liftW w) i|)
    let fee (n : ℕ) := 2 / (m n : ℝ)^2
    have e : Tendsto err u (𝓝 0) := h.moments.error _
    have f : Tendsto fee u (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp inf)
    apply tendsto_order.2
    constructor
    · intro z hz
      refine Eventually.of_forall fun n => hz.trans_le ?_
      exact Finset.sum_nonneg fun i _ => siteLoss_nonneg _ _ _ _ ((p n).c.le i)
    intro ε pos
    let s := ε/3
    have sp : 0 < s := by unfold s; positivity
    have ev : ∀ᶠ n in (u : Filter ℕ), (p n).vd (liftW w) < ((s^2 : ℝ) : EReal) :=
      (h.vd _ (whole_liftW w)).eventually (gt_mem_nhds (by exact_mod_cast pow_pos sp 2))
    filter_upwards [ev, e.eventually (gt_mem_nhds sp), f.eventually (gt_mem_nhds sp)]
      with n vn en fn
    let sets := fun i => R ((p n).lot.tint K i)
    have ht (i) : t n i ≤ (sets i).card - (d:ℝ) := by
      have c : (sets i).card = (d:ℝ) + t n i := by
        unfold t liftW
        rw [quadM_realM]
        have c := card _ ((p n).lot.tint_mem K i)
        change ((sets i).card : ℤ) = _ + quadM _ w at c
        exact_mod_cast c
      exact le_of_eq (by rw [c]; ring)
    refine lt_of_le_of_lt ((proj n).bound a w hw hL large.pos V sets
      (fun i => sub _ ((p n).lot.tint_mem K i)) _ ht) ?_
    let calls := ∑ i, (((p n).d (liftW w)).layerD (p n).c i).H (t n i)
    have b := ((p n).d_base (liftW w)).sum_call_bound (Ticket.dReg (h.valid n) _) sp (t n)
    have c := b.trans_lt vn
    change ((2*s*(calls - err n) - s^2 * (D n).W.rk : ℝ) : EReal) < ↑(s^2 : ℝ) at c
    rw [(h.desk n).raw.rk, EReal.coe_lt_coe_iff] at c
    have gain : calls - err n < s := by
      apply lt_of_mul_lt_mul_left _ sp.le
      linarith only [c]
    change calls + fee n < ε
    linarith only [gain, en, fn, show s = ε/3 from rfl]

end Calibrated

public theorem launch [SectionBasic] [Projection.Service] : Launch where
  produce := by
    intro C _ _ _ _ _ _ _ _ _ _ β G u K D p free h
    choose m hm P proj using
      (fun n => Ticket.project (h.desk n) (h.valid n) (h.ready n) n)
    have inf : Tendsto m u atTop :=
      (tendsto_atTop_mono (fun n => (hm n).le) tendsto_id).mono_left free
    exact ⟨_, fun n => (p n).sample β K, P, shades_nonempty K, h.sample,
      fun n => (h.valid n).strict, fun n => (h.desk n).guard,
      h.loss (tendsto_natCast_atTop_atTop.comp inf) proj⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
