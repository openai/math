module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Descend
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Backward
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Tame
import Mathlib.Tactic.Linarith

/-! Assembling the kit target. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c q a b l : ℝ} {w : Wave D I}

lemma filt (hw : High w c) : k.slots.Filtered c w where
  cut_pure hb ha := k.cut_pure hw hb ha
  cut_self ha := k.cut_self hw ha
  cut_cut hl hb ha := k.cut_cut hw hl hb ha
  cut_epic hb ha := k.cut_epic hw hb ha
  ins_pure hb ha := k.ins_pure hw hb ha
  ins_monic hb ha := k.ins_monic hw hb ha
  ins_range hb ha := k.ins_range hw hb ha
  ins_cut hs hb ha := k.ins_cut hw hs hb ha

lemma regular : k.slots.Regular where
  rank ha := k.rank ha
  filtered hw := k.filt (high hw)
  cut_cross hw hv e hl hb ha cap := k.cut_cross (high hw) (high hv) e hl hb ha cap

lemma order : k.slots.Order G.pod where
  upper hw _ ha d _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) ha f rfl]
    exact k.upper (high hw) ha f d
  lower hc _ hz _ ha d _ _ _ _ hf := by
    obtain ⟨f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (.fixed hc hz.le) ha f rfl]
    exact k.lower hc hz.le ha f d
  cut_ker hw _ _ hb ha d _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) (hb.trans_le ha) f rfl]
    exact k.cut_kernel (high hw) hb ha d f
  cross_ker hw hv e _ _ hb ha _ cap _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) (hb.trans_le ha) f rfl]
    exact k.cross_kernel (high hw) (high hv) e hb ha cap f

lemma ready : k.slots.Ready G.pod where
  rank_ae ha := k.h.rank_ae ha
  rank_patch_ae ha := k.h.rank_patch_ae ha
  tame_cut hc _ _ hb ha := k.cut_tame hc hb ha
  tame_proj hc _ ha := k.proj_tame hc ha
  backward := by
    intro c q d hc hq hd a b hb ha cap
    have ha0 := hb.trans ha
    obtain ⟨l,hl,cap'⟩ := pad hq a d
    have hl0 := ha0.trans hl
    have lt : l < l+b := by linarith
    have bt : b ≤ l+b := by linarith
    refine ⟨_, _, _, _, _,
      k.ins_tame hc hl0 lt,
      seq_tame (k.incl_tame hc hb bt) (k.rad_tame hc ha0.le (hl0.trans lt)),
      k.cut_origin_tame hc ha0 hl.le, ?_⟩
    intro w hw e _ _ _ hf
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) hb f rfl, k.reads (.origin hc) ha0 f rfl]
    exact k.backward (high hw) e hq hd hb ha hl cap cap' f

lemma thin : k.slots.Thin G.pod where
  rank_patch ha _ _ hg := k.rank_patch ha hg
  proj_iso := by
    intro c hc u d n ε he
    filter_upwards [k.joint_small hc (max c u) d n he] with _ h x hw hu
    exact h c hc (le_max_left ..) x
      (fun i => ⟨(high hw).deep i, (hu i).trans (le_max_right ..)⟩)
  proj_eval := by
    intro c hc _ d _ _ _ _ hf ε he
    obtain ⟨f,rfl⟩ := hf
    filter_upwards [self_mem_nhdsWithin, miss_at k.h f d he] with a ha h x hw hu g hg
    dsimp only [slots]
    rw [k.reads (high hw) ha f rfl]
    exact (k.leak_cmp (high hw) ha f g d).trans (h x g hg)
  limit_eval := by
    intro c hc u d _ _ _ _ hf ε he
    obtain ⟨f,rfl⟩ := hf
    filter_upwards [self_mem_nhdsWithin, k.near hc u f d he] with a ha h z hz hu
    dsimp only [slots]
    rw [k.reads (.fixed hc hz.le) ha f rfl]
    exact h c z le_rfl hz.le hu

include k in
theorem done : G.pod.HasSlots U := by
  refine ⟨k.slots, ⟨k.regular, k.action, k.order, k.thin, k.ready, k.law⟩, ?_⟩
  rintro _ _ _ ⟨f,rfl⟩ ε he
  filter_upwards [self_mem_nhdsWithin, k.zero_level f he] with a ha h d hd c hc z hz
  dsimp only [slots]
  rw [k.reads (.fixed hc hz.le) ha f rfl]
  exact h d hd c hc z hz.le

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
