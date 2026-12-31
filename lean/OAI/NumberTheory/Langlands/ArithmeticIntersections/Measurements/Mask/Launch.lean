module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.VCut.VCutCost

/-!
Existence of runs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {n : ℕ}

lemma Config.slate_scroll {s : Scale} (w) :
    slate (a.site (r.w w)) id ⊆ (r.scroll a : Set (Offer s p N L)) :=
  fun _ hu => Set.mem_iUnion.mpr ⟨w,hu⟩

variable {K : Kit c.s p N L}

lemma Config.ink_control (hr : r.Valid) (hs : r.scroll a ⊆ K.stock) (i) :
    K.Control (0,0) (t.y i) := by
  obtain ⟨w,hw⟩ := hr.zero_mem
  have := Kit.control_slate ((slate_scroll w).trans hs)
  rw [hw,Apt.site_zero] at this
  exact fun _ _ he => congrArg _ (this he)

variable [Process] [Helpers] [Fintype I] [Finite L]

lemma Tape.supply (hr : r.Valid) (ht : t.Valid r.h) (hs : r.scroll a ⊆ K.stock)
    (h : K.Good) {P : Probe c.D.data L} (i) :
    Supply c P K (0,0) (t.ink i) (r.cut i) :=
  .control_C h (Config.ink_control hr hs i) fun l =>
    Grade.mono (by simpa [Grade] using ht.letter i l) (hr.cut_neg i).le

variable [Nontrivial N] [GateAPI]

private lemma fleet [Finite W] (hr : r.Valid) (ht : t.Valid r.h) (a : Apt N)
    (c : LocalScene p N) (hn : r.Long n) (f : I × Bool ↪ Var) (S : Finset (I × Bool)) :
    ∃ K : Kit c.s p N L,
      K.Good ∧
      (∀ o, o ∈ K.osc.dom ↔ ∃ j ∈ S, f j = o) ∧
      (∀ j ∈ S, (r.flight n j.1 j.2).Installed K (f j) (t.ink j.1)) ∧
      K.stock = r.scroll a ∧
      bill c K .one = (r.index a c L).val.shift
        (↑(∑ j ∈ S, (r.flight n j.1 j.2).fee c.frame.m)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Kit.empty.add (r.scroll a), Kit.good_empty.add Kit.legal_slates, by simp, by simp,
      Set.empty_union _, ?_⟩
    rw [Config.scroll,bill_slates Kit.good_empty Stamp.legal_one,bill_empty_one]
    simp [Config.index]
  | @insert i S hi k =>
    obtain ⟨K,h,hd,hf,hs,hb⟩ := k
    have g := hn.good i.1 i.2
    obtain ⟨_,_,here⟩ := g.exists_ready h
      (Kit.live_control_C (Config.ink_control (t := t) hr hs.ge i.1))
    have fresh : f i ∉ K.osc.dom := by simpa [hd]
    have k := g.cut h fresh here (Tape.supply (P := 1) hr ht hs.ge h i.1)
    refine ⟨_, k.target, ?_, ?_, hs, ?_⟩
    · intro o
      simp [hd,eq_comm]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact g.insert fresh
      · exact (hf j hj).extend k.sub
    · rw [k.receipt,hb,Probe.shift_shift,Finset.sum_insert hi,EReal.coe_add,add_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma launch [Fintype W] [Fintype J] (hr : r.Valid) (ht : t.Valid r.h)
    (a : Apt N) (c : LocalScene p N) (m) (hn : r.Long n) (f : Wire I J ↪ Var) :
    ∃ x : Run r t a c m n, x.wire = f := by
  let g : I × Bool ↪ Var :=
    ⟨fun i => f (i.1,i.2,none), by rintro ⟨_,_⟩ ⟨_,_⟩; simp⟩
  obtain ⟨K,h,hd,hf,hs,hb⟩ := fleet hr ht a c hn g Finset.univ
  refine ⟨⟨hr,ht,hn,f,K,h,fun o => ?_,fun i s => hf (i,s) (Finset.mem_univ _), hs, ?_⟩,rfl⟩
  · simp [hd,g]
  · rw [hb,Fintype.sum_prod_type]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
