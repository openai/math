module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

abbrev lip (z : Input) := z.G.res z.L
abbrev disc (z : Input) := z.G.res z.d

theorem lip_nonneg : 0 ≤ lip z := by unfold lip; rtrop
theorem disc_nonneg : 0 ≤ disc z := by unfold disc; rtrop

theorem reads_slack_zero (ω : Oracle.Eye) (a : z.Reg) :
    Reads z ω (iconst _ (slack a)) 0 :=
  ⟨Oracle.bounded_const _, by rw [Oracle.Observer.eval_const]; unfold slack; rtrop⟩

namespace Batch

variable (ω : Oracle.Eye) (x y : Batch a)

/-- Total fee reader. -/
@[internal] def wallet : Oracle.Read :=
  ★[F := z.f](fun w => x.l.total (F.reader.fee w))

def amount := score z ω x.wallet

theorem bounded : Oracle.Bounded x.wallet := by
  fqstd
  exact Capped.sum (fun i => F.reader.spend_capped (x.l.slot i)) _

theorem wallet_nn (w) : 0 ≤ x.wallet w := by
  fqstd; exact Finset.sum_nonneg fun _ _ => (F.reader.cap w).nn _

@[simp] theorem wallet_pad : (pad a).wallet = iconst _ 0 := by
  std_named [F := z.f,a := a.val,h := show z.sz a ≤ z.M from by trop]
  funext w; rw [Coin.total]; exact Coin.fee_pad F a h w

@[simp] theorem wallet_chart (f : z.sig.Arr a b) : (x.chart f).wallet = x.wallet := by
  have e : (x.chart f).wallet = x.wallet + (pad b).wallet := by
    standardize; funext w; simp [slot_simp]
  rw [e,wallet_pad]; standardize; funext; simp

@[internal] def reset : Oracle.Read :=
  z.L • (x.diffRead y - x.stage.rateRead + (x.diffRead y - y.stage.rateRead)) +
    iconst _ (slack a)

variable {x y}

theorem reset_reads (h : x.Ready) (k : y.Ready) :
    Reads z ω (x.reset y)
      (lip z * ((y.sale ω k).leak (x.sale ω h) + (x.sale ω h).leak (y.sale ω k))) := by
  rw [← add_zero (lip z * _), HX.Zone.leak_eq,HX.Zone.leak_eq,sup_comm]
  exact ((((diff_reads ω h k).sub (dim_reads ..)).add
    ((diff_reads ω h k).sub (dim_reads ..))).mul (by trop)).add (reads_slack_zero ..)

open Inv.Palette.Trade

theorem on_reset (h : x.Ready) (k : y.Ready) :
    On z fun w => y.wallet w ≤ (x.wallet + x.reset y) w := by
  unfold On
  std_named [F := z.f, a := a.val, g := h.good, k' := k.good]
  refine ⟨.trade (.reset x y g k'),trivial,?_⟩
  intro w t
  change Honest _ _ _ at t
  simp only [Honest,payout,input,output,payoff,one_mul] at t
  rw [show vol (.reset x y g k') = a.vol from x.vol.symm] at t
  change y.l.total (F.reader.fee w) ≤ x.l.total (F.reader.fee w) +
    (F.s.L * ((F.reader.table w).diff x y - x.l.total (F.reader.table w).rkey +
      ((F.reader.table w).diff x y - y.l.total (F.reader.table w).rkey)) +
      F.s.slack a.vol)
  linarith

/-- Moderate evaluation via comparison with pad. -/
theorem wallet_reads (h : x.Ready) : Reads z ω x.wallet (x.amount ω) := by
  have rp : Reads z ω (pad a).wallet 0 := by rw [wallet_pad]; exact reads_zero
  exact reads_between reads_zero (rp.add (reset_reads ω (pad_ready _) h)) x.bounded
    (on_reset (pad_ready _) h) fun w t =>
      ⟨by rw [iconst_apply]; exact x.wallet_nn w, t⟩

theorem amount_nn (h : x.Ready) : 0 ≤ x.amount ω :=
  reads_zero.le (wallet_reads ω h) on_true fun w _ => by
    rw [iconst_apply]; exact x.wallet_nn w

/-- Lipschitz by Reset ticket (again lengths via differences). -/
theorem change_le (h : x.Ready) (k : y.Ready) :
    x.amount ω ≤ y.amount ω +
      lip z * ((x.sale ω h).leak (y.sale ω k) + (y.sale ω k).leak (x.sale ω h)) :=
  (wallet_reads ω h).le ((wallet_reads ω k).add (reset_reads ω k h)) (on_reset k h) fun _ t => t

theorem amount_eq (h : x.Ready) (k : y.Ready) (e : x.sale ω h = y.sale ω k) :
    x.amount ω = y.amount ω := by
  have zero : (y.sale ω k).leak (y.sale ω k) = 0 := HX.Zone.leak_eq_zero.mpr le_rfl
  exact le_antisymm (by simpa [e,zero] using change_le ω h k)
    (by simpa [e,zero] using change_le ω k h)

end Batch

/-- Total fee on a batch presenting zone; well defined. -/
def ht (U : (C z).Zone a) := (emblem U).batch.amount Oracle.master

theorem Batch.ht_zone (x : Batch a) (h : x.Ready) :
    ht (x.zone h) = x.amount Oracle.master :=
  amount_eq _ (emblem_ready _) h (zone_emblem _)

theorem Batch.ht_reads (x : Batch a) (h : x.Ready) :
    Reads z Oracle.master x.wallet (ht (x.zone h)) := by
  rw [ht_zone]; exact wallet_reads _ h

@[legal] theorem legal_ht : Legal (@ht z) := by
  legal_intro P a ha U hu
  obtain ⟨x,h,k,rfl⟩ := present_batch (plot_iff_legal.mp ha) (plot_iff_legal.mp hu)
  exact plot_reads (r := fun p => (x p).wallet) (by legal) fun p => (x p).ht_reads (h p)

theorem ht_change (U V : (C z).Zone a) :
    ht U ≤ ht V + lip z * (U.leak V + V.leak U) := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [Batch.ht_zone,Batch.ht_zone]
  exact Batch.change_le _ h k

theorem ht_prod (U : (C z).Zone a) (V : (C z).Zone b) :
    ht (U.prod V) = ht U + ht V := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [← Batch.zone_pair]
  refine (Batch.ht_reads ..).eq ((x.ht_reads h).add (y.ht_reads k)) on_true ?_
  standardize; simp [slot_simp]
