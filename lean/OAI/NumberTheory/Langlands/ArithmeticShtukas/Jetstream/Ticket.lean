module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn

/-!
# Issuing bills

Ticket prices grow proportionally to spectator rank. We specify not only
the prices needed when testing a cube, but also their provenance (in this
inductive type) so that for instance the cost can refer to a lift, not an
intrinsic operation of the boosted cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

inductive Ticket (a : Dose M D) {i : I} (yaw : Vtx n → D) (k : ℕ) :
   Hop M i n → Grade → ℝ → Prop
| issue (q : Hop M i n) (anchor) : a.ok i q →
    Ticket a yaw k q anchor (a.score i q anchor yaw k)
| spur {q price} (x : Atom (M.N i) Grade) (anchor) :
    Ticket a yaw k q (anchor + x.g) price →
    Ticket a yaw k (boost x q) anchor ((M.bench i).rank x.aux * price)

/-- Badge year's total bill is paid in tickets, with the total tending to zero.
The rate per row may be tiny and there may be very many rows. -/
def Paid (a : Dose M D) (U : UFrame I) (t : Train M D n) (k : ℕ) :=
  ∃ price : ∀ i, t.idx i → ℝ,
    (∀ᶠ i in U.f, ∀ j,
      Ticket a (fun v => (t.tag v).yaw) k (t.car i j) 0 (price i j)) ∧
    Tendsto (fun i => ∑ j, price i j) U.f (𝓝 0)

-- Economy from motion sequences
inductive Haul {i : I} (q : Hop M i n) : Grade → Hop M i n → Prop
| here : Haul q 0 q
| more {shift car} (x) : Haul q shift car → Haul q (x.g + shift) (boost x car)


variable {i : I} {q car : Hop M i n} {shift : Grade}

lemma Haul.gain (h : Haul q shift car) (v : Vtx n) : car.gain v = shift + q.gain v := by
  induction h with
  | here => simp
  | more x _ ih => simp [boost, ih, add_assoc]

lemma Haul.ticket {a : Dose M D}
    (hq : a.ok i q) (hr : (M.bench i).rank q.ped = 1)
    (h : Haul q shift car) (yaw : Vtx n → D) (k : ℕ) (anchor : Grade) :
    Ticket a yaw k car anchor
      ((M.bench i).rank car.ped * a.score i q (anchor + shift) yaw k) := by
  induction h generalizing anchor with
  | here => rw [add_zero, hr, one_mul]; exact .issue _ _ hq
  | @more shift car x _ ih =>
    change Ticket _ _ _ _ _ ((M.bench i).rank (x.aux ⊗ₒ car.ped) * _)
    rw [Bench.rank_tensor, mul_assoc, ← add_assoc]
    exact .spur _ _ (ih _)


section

variable {a : Dose M D} {s : Station I}

open Payroll (Pick)

lemma Paid.of_haul
    {m : I → Marker} (adj : s.Adjusted) (t : Train M D n) (k : ℕ)
    (marked : ∀ v, Marked s m (t.board.obj v))
    (seed : ∀ i, t.idx i → Hop M i n) (shift : ∀ i, t.idx i → Grade)
    (tows : ∀ i j, Haul (seed i j) (shift i j) (t.car i j))
    (play : ∀ q : Motion M n, (∀ᶠ i in s.U.f, ∃ j, seed i j = q i) →
      RankOne M s.U (ped q) ∧ a.Plays s (fun v => (t.tag v).width) (fun v => (t.tag v).yaw) q k) :
    Paid a s.U t k := by
  let w i j := (M.bench i).rank (t.car i j).ped
  have wnn (i j) : 0 ≤ w i j := (M.bench i).rank_nonneg _
  let yaw v := (t.tag v).yaw
  let cost i j := a.score i (seed i j) (shift i j) yaw k
  have pick (d : Pick s.U (fun i => t.idx i)) :
      (∀ᶠ i in s.U.f, ∀ h, Ticket a yaw k (t.car i (d.at h)) 0 (w i (d.at h) * cost i (d.at h))) ∧
      ∃ c : I → ℝ, (∀ᶠ i in s.U.f, ∀ h, cost i (d.at h) = c i) ∧
        Tendsto (fun i => (∑ j, w i j) * c i) s.U.f (𝓝 0) := by
    obtain ⟨q,eqn⟩ := d.make (fun i => ⟨levelMotion M n i⟩) seed
    obtain ⟨rank,ok,tiny⟩ := play q ((d.live.and eqn).mono fun _ he => ⟨_,(he.2 he.1).symm⟩)
    constructor
    · filter_upwards [rank,eqn,ok] with i hr he hok
      intro h
      change (M.bench i).rank (q i).ped = 1 at hr
      rw [he h] at hr hok
      simpa only [zero_add] using (tows i (d.at h)).ticket hok hr yaw k 0
    obtain ⟨b,be⟩ := d.make (fun i => ⟨(0:Grade)⟩) shift
    let c i := a.score i (q i) (b i) yaw k
    refine ⟨c, ?_, ?_⟩
    · filter_upwards [eqn,be] with i ei bi
      intro h
      exact congrArg₂ (fun p x => a.score i p x yaw k) (ei h).symm (bi h).symm
    choose A r aw slotAuth cell using fun v =>
      Payroll.slot adj (marked v) (Office.forms _ _) d
    apply Payroll.paid (fun i => s.unit_pos m i)
      (fun i => Finset.sum_nonneg (fun j _ => wnn i j)) (marked ⊥).mass
    refine tiny b m A ⟨fun v => (aw v).ok, fun v => (aw v).toFoot, ?_⟩
    filter_upwards [eqn,be,d.live,eventually_all.mpr cell] with i qi bi h slots
    intro v
    rw [bi h, qi h]
    exact (slots v h).degree.trans ((tows i (d.at h)).gain v)
  refine ⟨fun i j => w i j * cost i j, Pick.test (fun d => (pick d).1), ?_⟩
  refine Payroll.assay w (fun i j z => cost i j = z) wnn ?_ (fun d => (pick d).2)
  exact Eventually.of_forall fun _ _ hh =>
    Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hh j)

end


variable {a : Dose M D} {s : Station I} {m : I → Marker} {k : ℕ} [AddCommGroup D]

lemma Paid.convoy {e : Edict M D ι}
    (adj : e.st.Adjusted) {c : Convoy M D n}
    (hc : e.loom.Candidate c) (x : Sheet M.N D)
    (marked : ∀ v, Marked e.st m (x * c.board.obj v))
    (live : ∀ v, e.head.Live (x.tag + (c.board.obj v).tag))
    (earns : ∀ q : Motion M n, e.motion c.fee q → a.Earns e.st e.head c.fee q) :
    Paid a e.st.U ((Train.convoy c).wl x) k := by
  apply Paid.of_haul adj ((Train.convoy c).wl x) k marked
    (fun i j => c.hop i j.2)
    (fun i j => ((x.box i).term j.1).g + (((c.base.box i).term j.2).g + 0))
    (fun i j => .more _ (.more _ .here))
  intro q sel
  have sound : Sound e.st q := by
    filter_upwards [sel, hc.sound] with i si ei
    obtain ⟨j, hj⟩ := si
    exact hj ▸ (ei j.2).1
  refine ⟨sound.mono (fun _ h => h.rank), ?_⟩
  have motion := hc.motion q (sel.mono fun _ ⟨j,h⟩ => ⟨j.2,h⟩)
  have ac (v) := live v
  change ∀ v, e.head.live
    (x.tag.width + (c.base.tag.width + level v • c.fee.width))
    (x.tag.yaw + (c.base.tag.yaw + level v • c.fee.yaw)) at ac
  simp only [← add_assoc] at ac
  have play := earns q motion sound _ _ ac k
  simp only [add_assoc] at play
  exact play


lemma Paid.single (adj : s.Adjusted) (x : Sheet M.N D) (tag : Vtx n → Entry I D)
    (q : Motion M n)
    (marked : ∀ v, Marked s m (x * (Train.single tag q).board.obj v))
    (rank : RankOne M s.U (ped q))
    (play : a.Plays s (fun v => x.tag.width + (tag v).width)
      (fun v => x.tag.yaw + (tag v).yaw) q k) :
    Paid a s.U ((Train.single tag q).wl x) k := by
  apply Paid.of_haul adj ((Train.single tag q).wl x) k marked
    (fun i _ => q i)
    (fun i j => ((x.box i).term j.1).g + 0)
    (fun i j => .more _ .here)
  intro q' sel
  have eq : ∀ᶠ i in s.U.f, q i = q' i := sel.mono fun _ ⟨_,h⟩ => h
  refine ⟨?_, play.congr eq⟩
  filter_upwards [rank, eq] with i hi eqi
  exact show (M.bench i).rank (q' i).ped = 1 from eqi ▸ hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

