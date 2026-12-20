module
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Lineup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

variable (m : q.cast.Meets)
open _root_.OAI.NumberTheory.EllipticRank.Inv

lemma cost {F : t.Frame r} {a : Shape (t.g r)} {x : F.Track a} {p}
    (l : Matched x p) : p.ht ≤ (q.trip m).spent F.τ := by
  apply le_sub_iff_add_le.mpr
  change p.ht + ∑ v : t.retain, wt t.K * F.τ.earned v.val ≤ _
  rw [← Finset.mul_sum,Finset.sum_coe_sort]
  exact l.cost t.retain

/-- Coupon noise uses plain slots only. -/
def Soft (d : Coupon (t.cat r) t.roll) := ∀ i, t.plain r (d.noise.slots.slot i)

lemma soft {d} (h : q.cast.Accept d) : Soft d := by
  cases h with
  | award => exact fun _ => trivial
  | pad => exact nofun

variable (d : Coupon (t.cat r) t.roll) (s : Soft d)
include s

lemma listen_msg (z : (q.trip m).Fresh d.noise.slots) (w) :
    (q.trip m).label d.noise.ctx z w = q.supplier.msg d (z.sym w) :=
  congrArg d.noise.ctx.symbols.symm
    (funext fun i => congrFun (q.plain (s i) (z.seat i)) w)

lemma point_cash {F : t.Frame r} (x : F.Track d.src)
    (z : (q.trip m).Fresh d.noise.slots) (fresh : Disjoint F.τ.roots z.roots)
    {p} (l : Matched x p) (i) :
    (q.supplier.invoice d).ask i p ≤
      (F.τ.enlarge z.roots).H (F.deck + tap z.sym)
        (fun w r => d.test i (x.sig w r, (q.trip m).label d.noise.ctx z w r)) := by
  let b := q.supplier.bill d
  let w : b.Screen := z
  simp only [q.listen_msg m d s]
  change b.receipt.ask i p ≤
      (F.τ.enlarge z.roots).H _ (fun u => b.eat i (x.sig u,w.fog u))
  rw [← Hw_batch z F.good fresh ((left_Lw x.live).map₂ (right_Lw w.display.live)
      (fun u v => b.eat i (u,v))), Receipt.ask,← b.eat_deck]
  exact l.fee w.display fresh _

omit s in
private lemma settle {L H c u v S fee spent : ℝ} (nn : 0 ≤ 2*L)
    (h : -c + L*H - 2*L*u ≤ S + fee) (e : u ≤ v) (p : c ≤ spent) :
    L*H - 2*L*v - S - fee ≤ spent := by
  linarith only [h,p,mul_le_mul_of_nonneg_left e nn]

/-- To pay in frame, cash the track and compare with fresh noise. -/
lemma pay {fee}
    (h : ∀ p, (q.supplier.invoice d).score p ≤ d.S + fee)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck d fee := by
  intro f tune live z fresh
  let x : F.Track d.src := ⟨f,tune,live⟩
  obtain ⟨p,l⟩ := Matched.obtain x
  have i := h p
  rw [Receipt.score,l.entropy] at i
  exact settle (L := t.I.L) (by gpay t) i
    (Finset.expect_le_expect fun _ _ => q.point_cash m d s x z fresh l _)
    (q.cost m l)

omit s

/-- Redeem up to I.H coupons together via ledger. -/
lemma pay_lot [WAPI] [PrismAPI] (h : t.toTheater.House)
    (l : SlotList (Coupon (t.cat r) t.roll)) (good : l.All q.cast.Accept)
    (len : (l.size : ℝ) ≤ t.I.H)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck (Coupon.pi l.slot)
      (l.total fun d => t.I.fee d.src.vol) :=
  q.pay m (Coupon.pi l.slot) (fun i => q.soft (good i.1) i.2)
    (q.supplier.ledger h.rolling h.social l.slot (by exact_mod_cast len)
      (fun j => q.honors (good j))) F
