module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Bounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Tape

/-- One slot; one start depth. -/
@[implicit_reducible]
def peg (α : W → Type) (u : W) (a : ℝ) {P : Ports} : Block α P :=
  (step (.single α u) a).block

theorem blank_peg (c : Ctx α) (s : c.I → ℝ) (P : Ports) :
    (blank c s : Tape c P).block.Same
      (.pi (fun i => peg α (c.slot i) (s i))) := by
  let A (i : c.I) : Block α P := peg α (c.slot i) (s i)
  let r : c.Reindex (Block.pi A).c :=
    ⟨(⟨fun i => ⟨i,()⟩,fun i => i.1,fun _ => rfl,fun _ => rfl⟩ :
      c.I ≃ (Block.pi A).c.I),
      c.symbols,fun _ => rfl,fun _ _ => rfl⟩
  have h : (Block.pi A).t = 0 :=
    Finset.sum_eq_zero (f := fun i => (A i).t.pull
      (fun x : (Block.pi A).c.Ω => x i)) fun _ _ => rfl
  exact Block.Same.of_eq r (fun _ => rfl) (show 0 = (Block.pi A).t.pull r.b by rw [h]; rfl)

end Tape

end OAI.NumberTheory.EllipticRank.Gems
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)
include hw

/-- Pay by slot rates plus errors for bounded starts. -/
theorem blank_bound (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (s : c.I → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    w.q.fare none (.blank c s) ≤ ∑ i, (s i * wrate (c.slot i) + werr (c.slot i)) := by
  have r := Tape.blank_peg c s Clock.dry
  apply le_trans (hw.cold_same r).le
  exact (hw.cold_pi _ (h.of_bag r.symm.bag)).trans
    (Finset.sum_le_sum fun i _ => hw.rate _ (h.slot i) _ (hs i))

theorem step_unit (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (a : ℝ) (ha : |a| ≤ 1) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + c.total werr := by
  unfold SlotList.total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact hw.blank_bound _ h _ (fun _ => ha)

theorem step_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + |a| * c.total werr := by
  obtain ⟨d,hd,e⟩ : ∃ d : ℝ, |d| ≤ 1 ∧ |a| * d = a := by
    rcases le_total 0 a with u|u
    · exact ⟨1,by simp,by rw [abs_of_nonneg u,mul_one]⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonpos u]; simp⟩

  have f := (hw.core _ h).fare_step _ d (abs_nonneg a)
  rw [e] at f
  rw [f]
  exact (mul_le_mul_of_nonneg_left (hw.step_unit c h d hd) (abs_nonneg a)).trans
    (by rw [mul_add, ← mul_assoc, e])

/-- For synchronized starts: scale the bound, and stitch with opposite step for lower bound. -/
theorem step_range (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    |w.q.fare none (.step c a) - a * c.total wrate| ≤ |a| * c.total werr := by
  have j := hw.core _ h
  have t := j.merge (v := none) (Tape.step_stitch c a (-a) 0 (add_neg_cancel a).ge)
  rw [show Tape.step (P := P.K.ports none) c 0 = 0 from rfl,j.fare_zero] at t
  have lo := hw.step_upper c h (-a)
  rw [abs_neg] at lo
  cash only [t,lo,hw.step_upper c h a]

theorem tap_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    0 ≤ w.q.fare v (.tap c a f) :=
  (hw.core _ h).fare_zero v ▸ hw.invariant.fare_mono (Tape.zero_le_tap c a f)

/-- Hot price no greater than cold for a tap. -/
theorem tap_cool (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    w.q.fare v (.tap c a f) ≤ w.q.fare none (.tap c a f) := by
  have j := hw.core _ h
  have t := j.merge (v := v) (Tape.tap_stitch a f)
  rwa [j.fare_zero,zero_add] at t

theorem tap_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) (a : ℝ) (ha : 0 ≤ a) :
    w.q.fare none (.tap c a f) ≤ a * (c.total wrate + c.total werr) := by
  have s := hw.step_upper c h a
  rw [abs_of_nonneg ha,← mul_add] at s
  refine (hw.invariant.fare_mono ?_).trans s
  rw [Tape.tap_scene]
  exact Test.add_le.mpr ⟨(Tape.step_le c 0).trans
    ((Test.exact_mono ha).trans (Tape.step_read ..)),Tape.step_read ..⟩

theorem ent_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    0 ≤ w.q.ent c f :=
  hw.tap_nn c h none f 1

theorem ent_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    w.q.ent c f ≤ c.total wrate + c.total werr :=
  (hw.tap_upper c h f 1 zero_le_one).trans_eq (one_mul _)

theorem ent_full (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) :
    |w.q.ent c id - c.total wrate| ≤ c.total werr := by
  apply abs_le.mpr
  constructor
  · have lo := (abs_le.mp (hw.step_range c h 1)).1
    rw [one_mul,abs_one,one_mul] at lo
    have up : w.q.fare none (.step c 1) ≤ w.q.fare none (.tap c 1 id) :=
      hw.invariant.fare_mono ((Tape.step_le ..).trans (Tape.tap_read ..))

    exact lo.trans (sub_le_sub up le_rfl)
  · exact sub_le_iff_le_add'.mpr (hw.ent_upper c h id)

/-- Full bundle entropy within summed error of summed rate. -/
theorem full_range {α : Shape P.g} (x : Bundle P.W α) (h : w.Has x.slots) :
    |w.q.full x - wr x| ≤ we x :=
  hw.ent_full x.ctx h

theorem rate_range (s : P.W.Slot) (h : w.Has (.single s)) :
    |w.q.rate s - wrate s| ≤ werr s := by
  have t := hw.ent_full (.single _ s) h
  rw [Ctx.slots_single,SlotList.total_single,SlotList.total_single] at t
  exact t

theorem rate_nn (s : P.W.Slot) (h : w.Has (.single s)) :
    0 ≤ w.q.rate s :=
  hw.ent_nn _ h id

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
