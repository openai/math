module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Launch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic

/-!
Uniform variant of `Mask.launch`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Oscillator Filter Literal Mask

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

variable [Fintype I] [Fintype J] [Fintype W] [Finite M]
variable {r : Config I J W} {t : Tape I M (QpBar p)}

variable {s : OC.Scale} {F : Frame s} {n : ℕ}
variable [Nontrivial N] [GateAPI] [Process] [Helpers]

variable (hr : r.Valid) (ht : t.Valid r.h) (a : Apt N)
variable (hn : r.Long n)
include hr ht hn

omit [Fintype J] in
private lemma shop (f : I × Bool ↪ Var) (S : Finset (I × Bool)) :
    ∃ K : Kit s p N M,
      K.Good ∧
      (∀ o, o ∈ K.osc.dom ↔ ∃ j ∈ S, f j = o) ∧
      (∀ j ∈ S, (r.flight n j.1 j.2).Installed K (f j) (t.ink j.1)) ∧
      K.stock = r.scroll a ∧
      ∀ d : FixedScene F p N,
      bill d.toLocalScene K .one = (r.index a d.toLocalScene M).val.shift
        (↑(∑ j ∈ S, (r.flight n j.1 j.2).fee F.m)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Kit.empty.add (r.scroll a), Kit.good_empty.add Kit.legal_slates, by simp, by simp,
      Set.empty_union _, fun d => ?_⟩
    rw [Config.scroll,bill_slates Kit.good_empty Stamp.legal_one,bill_empty_one]
    simp [Config.index]
  | @insert i S hi k =>
    obtain ⟨K,h,hd,hf,hs,hb⟩ := k
    have g := hn.good i.1 i.2
    have hc : K.Control (0,0) (t.y i.1) := by
      obtain ⟨w,hw⟩ := hr.zero_mem
      have := Kit.control_slate ((Config.slate_scroll w).trans hs.ge)
      rw [hw,Apt.site_zero] at this
      exact fun _ _ he => congrArg _ (this he)
    obtain ⟨_,_,here⟩ := g.exists_ready h (Kit.live_control_C hc)
    have fresh : f i ∉ K.osc.dom := by simpa [hd]
    refine ⟨_, h.insert fresh here, ?_, ?_, hs, fun d => ?_⟩
    · intro o
      simp [hd,eq_comm]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact g.insert fresh
      · exact (hf j hj).extend Kit.sub_insert
    · have k := g.cut h fresh here (Tape.supply (c := d.toLocalScene) (P := 1) hr ht hs.ge h i.1)
      refine k.receipt.trans ?_
      rw [hb,Probe.shift_shift,Finset.sum_insert hi,EReal.coe_add,add_comm]

structure Bundle (F : Frame s) (r : Config I J W) (t : Tape I M (QpBar p)) (a : Apt N) (n : ℕ) where
  hr : r.Valid
  ht : t.Valid r.h
  long : r.Long n
  wire : Wire I J ↪ Var
  core : Kit s p N M
  good : core.Good
  dom (o) : o ∈ core.osc.dom ↔ ∃ i u, wire (i,u,none) = o
  fly (i u) : (r.flight n i u).Installed core (wire (i,u,none)) (t.ink i)
  stock : core.stock = r.scroll a
  cost (d : FixedScene F p N) : bill d.toLocalScene core .one =
    (r.index a d.toLocalScene M).val.shift (r.fuel n F.m)

def Bundle.run {a : Apt N} (b : Bundle F r t a n) (d : FixedScene F p N) (m : ℕ) :
    Run r t a d.toLocalScene m n := { b with cost := b.cost d }

set_option backward.isDefEq.respectTransparency.types false in
lemma bundle (F : Frame s) : Nonempty (Bundle F r t a n) := by
  let f : Wire I J ↪ Var := (Pad.exists_names _ ∅).choose
  let g : I × Bool ↪ Var :=
    ⟨fun i => f (i.1,i.2,none), by rintro ⟨_,_⟩ ⟨_,_⟩; simp⟩
  obtain ⟨K,h,hd,hf,hs,hb⟩ := shop (F := F) hr ht a hn g Finset.univ
  refine ⟨⟨hr,ht,hn,f,K,h,fun o => ?_,fun i u => hf (i,u) (Finset.mem_univ _), hs, fun d => ?_⟩⟩
  · simp [hd,g]
  · rw [hb,Fintype.sum_prod_type]
    rfl

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
