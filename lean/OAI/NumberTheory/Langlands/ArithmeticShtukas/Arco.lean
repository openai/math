module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays
public import OAI.NumberTheory.Langlands.Jensen.MarkWindow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Edges
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Generic paths

Static and moving cuts share a regularity criterion that gives marking
at harmonic widths and comparison from high samples, without needing
the jump hypothesis for this comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc Jensen Rack BLine Set Filter Topology

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {p : ℕ} [Fact p.Prime] {M : Mixer p C} {A : FB C}

structure Arco (M : Mixer p C) (x : K p → Sb (gen C A)) : Prop where
  mood (d : ℝ) : 0 ≤ d → M.Mood (fun z => lamp (x z) (d*v z))
  rank : ∃ c, ∀ z, Good z → rk (x z) = c

namespace Arco

variable [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]
  {x y : K p → Sb (gen C A)}

lemma const (vM : M.Valid) (x : Sb (gen C A)) : Arco M (fun _ => x) := by
  refine ⟨fun d hd => ?_,_, fun _ _ => rfl⟩
  apply Mixer.Cadence.mood (i := .pos) _ vM ((rk x - len C (win 1 A)) * d)
  · intro z hz
    rw [rk_lamp _ (mul_nonneg hd hz.vpos.le),mul_assoc]
  · obtain ⟨_,_,i,_,h,rfl⟩ := gen_lift_cut x
    refine (Mixer.Mood.base.pos.push (Mixer.Mood.base.move vM (-d)).pos i).congr vM
      fun z hz => ?_
    rw [lamp, genRed_range h.mono,BL.ofSb_range (mul_nonneg hd hz.vpos.le),neg_mul]

/-- Mixed gap bound propagates at the generic fiber. -/
lemma sustain (h : Arco M x) (k : Arco M y) (vM : M.Valid)
    {I : Type*} {Z : I → K p} (hp : Peaks Z) (c : ℝ)
    (b : ∀ i, gap (x (Z i)) (y (Z i)) ≤ c)
    (z) (hz : Good z) : gap (x z) (y z) ≤ c := by
  have e := (tendsto_gap_genRed (x z) (y z)).comp (tendsto_id.atTop_mul_const hz.vpos)
  apply le_of_tendsto e
  filter_upwards [eventually_gt_atTop 0] with d hd
  simp only [Function.comp_apply, id_eq, div_le_iff₀ (mul_pos hd hz.vpos)]
  rw [← BL.gap_ofSb (mul_pos hd hz.vpos).le, ← mul_assoc]
  refine ((h.mood d hd.le).pos.gap (k.mood d hd.le).neg vM).le hp ?_ z hz
  intro i
  have w := (mul_pos hd (hp.good i).vpos).le
  rw [lamp,lamp,BL.gap_ofSb w]
  apply ((genRedMono _ _).gap_le ..).trans
  rw [genRedMono_scale,max_eq_left w,mul_assoc c,mul_comm c]
  exact mul_le_mul_of_nonneg_left (b i) w

omit [Subsingleton (Eval C)] in
lemma mark (h : Arco M x) (vM : M.Valid) {U V g} (w : M.watch V g)
    (sub : U ⊆ V) (ho : IsOpen U) {d} (hd : Height U d) :
    MarkW U g (fun z => genRed (d z) (x z)) := by
  let t z := extend d z / depth z
  have cont z (hz : z ∈ U) : ContinuousAt t z :=
    let p := (vM.domain w).2 (sub hz)
    (hd.harm z hz).continuousAt.div (continuousAt_depth p.1) (depth_pos p).ne'
  have main K (hk : K ⊆ U) (ck : IsCompact K) :
      MarkBL K g (fun z => lamp (x z) (d z)) := by
    obtain ⟨c,b⟩ := ck.bddAbove_image (f := t) fun z hz => (cont z (hk hz)).continuousWithinAt
    obtain ⟨a,ha⟩ := exists_gt (max c 0)
    let W := {z ∈ U | t z < a}
    have inc : K ⊆ W := fun z hz =>
      ⟨hk hz, (b (mem_image_of_mem t hz)).trans_lt ((le_max_left ..).trans_lt ha)⟩
    have wu : W ⊆ U := fun _ h => h.1
    have wo : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
      (ho.eventually_mem hz.1).and ((cont z hz.1).eventually (gt_mem_nhds hz.2))
    have wg z (hz : pt z ∈ W) : Good z := vM.good w (sub (wu hz))
    suffices m : MarkBL W g (fun z => lamp (x z) (d z)) from fun e => (m e).mono inc
    have m : MarkBL W g (fun z => lamp (x z) (a*v z)) := by
      have m := (h.mood a ((le_max_right ..).trans ha.le)).mark w 1
      simp only [Function.comp_def,Cyc.pow_one_apply] at m
      exact fun e => (m e).mono (wu.trans sub)
    refine (((m.signed .pos).sup
      ((SignedBL.const (BL.base A)).move (hd.harm.neg.mono wu))).congr wo ?_).mark ?_
    · intro z hz
      refine head_lamp _ (hd.nonneg z (wu hz)) ?_
      have e := hz.2.le
      unfold t at e
      rwa [(hd.harm _ (wu hz)).extend_pt,depth_pt, div_le_iff₀ (wg z hz).vpos] at e
    · obtain ⟨r,hr⟩ := h.rank
      refine ((hd.harm.mono wu).const_mul (r - len C (win 1 A))).congr fun z hz => ?_
      filter_upwards [(tendsto_pt_cn z).eventually (wo.eventually_mem hz)] with y hy
      rw [rk_lamp _ (hd.nonneg _ (wu hy)),hr _ (wg _ hy)]
  intro e
  exact ⟨⟨fun _ hz => (main _ (singleton_subset_iff.mpr hz) isCompact_singleton e).reg.cont _
      (mem_singleton _),
    fun _ hz => (main _ (singleton_subset_iff.mpr hz) isCompact_singleton e).reg.bounded _
      (mem_singleton _)⟩,
    fun {b} hb => (main _ hb b.isCompact e).mark Subset.rfl⟩

end Arco
end OAI.NumberTheory.Langlands.ArithmeticShtukas
