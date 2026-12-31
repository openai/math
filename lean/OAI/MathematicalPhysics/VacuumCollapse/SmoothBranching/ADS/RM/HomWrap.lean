module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm

/-!
# Periodization from a cell

This file proves smoothness of the periodic extension of a smooth cylinder
function whose two endpoint germs match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

variable [Period] {E : Type*}

/-- Extend the function periodically from the cell (c,c+len]. -/
def wrap (c : ℝ) (f : ESU → E) (p : ESU) : E :=
  f (toIocMod Period.len_pos c p.1, p.2)

variable {c : ℝ} {f : ESU → E} {p : ESU}

theorem per_wrap (c) (f : ESU → E) : Per (wrap c f) := by
  intro p
  simp only [wrap, ESU.shift, toIocMod_add_right]

theorem wrap_eq (f : ESU → E) (hp : p.1 ∈ Ioc c (c + Period.len)) :
    wrap c f p = f p := by
  rw [wrap, (toIocMod_eq_self _).mpr hp]

omit [Period] in
private theorem cdShift (s : ℝ) {k} : Cd ESU ESU k (ESU.shift s) := by
  intro p
  have h : CdAt ESU ESU k id p := reg_line.prod (sph.reg _ _) p
  exact ((h.fst.cmAt.add cmAt_const).cdAt line).prodMk h.snd

/-- Matching endpoint germs. -/
def Wraps (c : ℝ) (f : ESU → E) : Prop :=
  ∀ p, p.1 = c → (f ∘ ESU.shift Period.len) =ᶠ[𝓝 p] f

namespace Wraps

private theorem bottom (h : Wraps c f) (hp : p.1 = c) : wrap c f =ᶠ[𝓝 p] f := by
  have ht : p.1 ∈ Ioo (c - Period.len) (c + Period.len) :=
    hp.symm ▸ ⟨sub_lt_self _ Period.len_pos, lt_add_of_pos_right _ Period.len_pos⟩
  filter_upwards [h p hp, continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
    with q hq hmem
  rcases lt_or_ge c q.1 with hlo | hlo
  · exact wrap_eq f ⟨hlo, hmem.2.le⟩
  · rw [← per_wrap c f q, wrap_eq f ⟨sub_lt_iff_lt_add.mp hmem.1,
      add_le_add_left hlo Period.len⟩]
    exact hq

theorem eventuallyEq (h : Wraps c f) (hp : p.1 ∈ Icc c (c + Period.len)) :
    wrap c f =ᶠ[𝓝 p] f := by
  rcases hp.1.eq_or_lt with he | hlo
  · exact h.bottom he.symm
  rcases hp.2.lt_or_eq with hhi | he
  · exact (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hlo hhi)).mono
      fun _ hx => wrap_eq f ⟨hx.1, hx.2.le⟩
  have hc : ContinuousAt (ESU.shift (-Period.len)) p :=
    (cdShift (k := 1) _ p).continuousAt
  have hx : (ESU.shift (-Period.len) p).1 = c := by
    change p.1 + -Period.len = c
    rw [he, add_neg_cancel_right]
  filter_upwards [hc.eventually (h.bottom hx), hc.eventually (h _ hx)]
    with q hq hq'
  have e := (per_wrap c f _).trans (hq.trans hq'.symm)
  simpa only [Function.comp_apply, ESU.shift, neg_add_cancel_right, Prod.mk.eta] using e

theorem of_zero [Zero E]
    (hl : ∀ p : ESU, p.1 = c → f =ᶠ[𝓝 p] 0)
    (hr : ∀ p : ESU, p.1 = c + Period.len → f =ᶠ[𝓝 p] 0) :
    Wraps c f := by
  intro p hp
  have hc := (cdShift (k := 1) Period.len p).continuousAt
  exact ((hr _ (congrArg (· + Period.len) hp)).comp_tendsto hc).trans (hl _ hp).symm

theorem of_supp [Zero E] {a b : ℝ} (hl : c < a) (hr : b < c + Period.len)
    (hf : ∀ p, f p ≠ 0 → p.1 ∈ Icc a b) : Wraps c f := by
  apply of_zero
  · intro p hp
    exact (continuous_fst.continuousAt.eventually (gt_mem_nhds (hp.trans_lt hl))).mono
      fun _ hx => not_ne_iff.mp fun hne => not_le.mpr hx (hf _ hne).1
  · intro p hp
    exact (continuous_fst.continuousAt.eventually (lt_mem_nhds (hr.trans_eq hp.symm))).mono
      fun _ hx => not_ne_iff.mp fun hne => not_le.mpr hx (hf _ hne).2

theorem cm [NormedAddCommGroup E] [NormedSpace ℝ E] {k}
    (h : Wraps c f) (hf : Cm ESU k f) : Cm ESU k (wrap c f) := by
  intro p
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ioc Period.len_pos p.1 c).exists
  have hx : (ESU.shift (n • Period.len) p).1 ∈ Icc c (c + Period.len) :=
    ⟨hn.1.le, hn.2⟩
  have hh := (hf _).congr_of_eventuallyEq (h.eventuallyEq hx)
  exact (hh.comp p (cdShift _ p)).congr_of_eventuallyEq
    (.of_forall fun q => ((per_wrap c f).zshift n q).symm)

end Wraps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
