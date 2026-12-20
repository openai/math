module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Transform

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set

variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

namespace Deg

section Cone

variable [LenZero M] [PseudoMetricSpace M] [DistRank M]

/-- Lipschitz cone centered on any regular x. The put of the left
segment and call of the right segment measure errors. -/
theorem FullOn.deg_le_cone (h : D.FullOn u) (hx : D.Reg x) {y : M} (hy : D.Reg y) (t : ℝ) :
    D.deg y ≤ D.deg x + ((D.seg ⊥ x).put (-t) + (D.seg x u).call t) + t * d1 x y := by
  rw [(h.left hx).put, (h.right hx).call]
  have hl := (h.left hx).score_le ⟨h.inf hx hy, bot_le, inf_le_left⟩ (-t)
  have hr := (h.right hx).score_le ⟨h.sup hx hy, le_sup_left,
    sup_le (h.le hx) (h.le hy)⟩ t
  rw [d1_eq_sub]
  unfold score at hl hr ⊢
  linear_combination hl + hr + h.supermod hx hy

end Cone

section Def
variable [∀ i, TopologicalSpace (L i)] [TopologicalSpace M]

/-- A relaxed degree full on both sides and with top representatives
recovering. -/
structure FullRelax (U : Ultrafilter ι) (us : ∀ i, L i) (u : M)
    (R : (∀ i, L i) → M → Prop)
    (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop extends Relaxed U us u R d D where
  src : ∀ᶠ i in U, (d i).FullOn (us i)
  tgt : D.FullOn u
  recover_top : Recover U R d D us u

theorem Relax.of_recover_top
    (h : Relax U R d D) (hc : ValCone U us u R)
    (hs : ∀ᶠ i in U, (d i).FullOn (us i)) (ht : D.FullOn u)
    (hr : Recover U R d D us u) :
    FullRelax U us u R d D :=
  ⟨⟨h,hc,hs.mono fun _ hi _ => hi.le,u,ht.top⟩,hs,ht,hr⟩

variable (h : FullRelax U us u R d D)
include h

theorem FullRelax.recover_bot : Recover U R d D ⊥ ⊥ where
  rep := h.cone.bot
  reg := h.tgt.bot
  ev := h.src.mono fun _ hi => hi.bot
  lim := by
    rw [h.tgt.deg_bot]
    exact tendsto_const_nhds.congr' (h.src.mono fun _ hi => hi.deg_bot.symm)

theorem FullRelax.law : ∀ᶠ i in U, (d i).Law :=
  h.src.mono fun _ hi => hi.toLaw

theorem FullRelax.onSeg [Strict M]
    {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Relaxed U us u R (fun i => (d i).onSeg (ls i) (rs i)) (D.onSeg l r) :=
  h.restrict_Icc h.law hl hr le

theorem FullRelax.plus_full {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (bdd : ∃ c : ℝ, ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x)))
    (hs : ∀ᶠ i in U, ((d i).plus (f i)).FullOn (us i))
    (ht : (D.plus F).FullOn u) :
    FullRelax U us u R (fun i => (d i).plus (f i)) (D.plus F) :=
  ⟨h.plus bdd cont, hs, ht, (recover_plus cont).mpr h.recover_top⟩

end Def

variable [∀ i, LenZero (L i)] [∀ i, PseudoMetricSpace (L i)] [∀ i, DistRank (L i)]

theorem relaxBdd_of_ui {l : Filter ι} (hs : ∀ᶠ i in l, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) l) : RelaxBdd l d := by
  obtain ⟨c,hc⟩ := ui.call 0
  refine ⟨c, ?_⟩
  filter_upwards [hs,hc] with i hi hci
  intro x hx
  rw [hi.call] at hci
  simpa only [score_zero] using (hi.score_le_H 0 hx).trans hci

namespace Relax

variable (h : Relax U R d D) (hc : ValCone U us u R)
    (hs : ∀ᶠ i in U, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) U)
include h hc hs

/-- At a cut, UI of both intervals implies recovery (no global UI
needed in hypothesis). -/
theorem recover_of_ui (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (left : SLaw.UI (fun i => (d i).seg ⊥ (xs i)) U)
    (right : SLaw.UI (fun i => (d i).seg (xs i) (us i)) U) :
    Recover U R d D xs x := by
  obtain ⟨a,ha⟩ := left.ultralimit
  obtain ⟨b,hb⟩ := right.ultralimit
  have hd : Tendsto (fun i => (d i).deg (xs i)) U (𝓝 a.moment) := by
    refine ha.slMoment.congr' ?_
    filter_upwards [hs, ev] with i hi hi' using
      (hi.left hi').moment.trans (by rw [hi.deg_bot, sub_zero])
  obtain ⟨hx',hle⟩ := h.lower hx ev hd
  suffices D.deg x ≤ a.moment from
    ⟨hx,hx',ev,(hle.antisymm this) ▸ hd⟩
  obtain ⟨ys, hy⟩ := h.upper hx'
  have hxy : Tendsto (fun i => d1 (xs i) (ys i)) U (𝓝 0) := by
    simpa only [one_mul, d1_self] using hc.tendsto_d1 hx hy.rep
  have hcone (t : ℝ) : D.deg x ≤ a.moment + (a.put (-t) + b.call t) := by
    have lim := (hd.add ((ha.slPut (-t)).add (hb.slCall t))).add (hxy.const_mul t)
    rw [mul_zero, add_zero] at lim
    apply le_of_tendsto_of_tendsto hy.lim lim
    filter_upwards [hs,ev,hy.ev] with i hi hi' hy' using hi.deg_le_cone hi' hy' t
  simpa only [add_zero] using ge_of_tendsto ((a.put_neg_tail.add b.call_tail).const_add a.moment)
    (.of_forall hcone)

include ui

theorem recover_top_of_ui : Recover U R d D us u :=
  h.recover_of_ui hc hs hc.top (hs.mono fun _ hi => hi.top)
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.top).symm))

theorem recover_bot_of_ui : Recover U R d D ⊥ ⊥ :=
  h.recover_of_ui hc hs hc.bot (hs.mono fun _ hi => hi.bot)
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.bot).symm))
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))

/-- When fullness on both sides is known. -/
theorem fullRelax [TopologicalSpace M] (ht : D.FullOn u) :
    FullRelax U us u R d D :=
  h.of_recover_top hc hs ht (h.recover_top_of_ui hc hs ui)

/-- Derive fullness as well. -/
theorem fullRelax' [MetricSpace M] [DistRank M] [FreeUl U] :
    FullRelax U us u R d D := by
  refine h.fullRelax hc hs ui ?_
  exact {
    toGood := h.good hc DistRank.eq (hs.mono fun _ hi => hi.toLaw) (h.recover_bot_of_ui hc hs ui)
    top := (h.recover_top_of_ui hc hs ui).reg
    le := fun hx => by
      obtain ⟨xs,hxs⟩ := h.upper hx
      exact hc.tgt hxs.rep
  }

end Relax

/-- Existence and fullness of relaxation for UI inputs. -/
theorem fullRelax_relax [MetricSpace M] [DistRank M] [FreeUl U]
    (hc : ValCone U us u R) (hs : ∀ᶠ i in U, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) U) :
    FullRelax U us u R d (relax U R d) :=
  ((relaxBdd_of_ui hs ui).relax hc DistRank.eq).fullRelax' hc hs ui

namespace FullRelax

variable [LenZero M] [PseudoMetricSpace M] [DistRank M]
variable (h : FullRelax U us u R d D)
include h

/-- Slope laws converge. -/
theorem tendsto_slope : Tendsto (fun i => (d i).slope) U (𝓝 D.slope) := by
  refine SLaw.tendsto_iff.mpr ⟨fun t => ?_, fun t => ?_⟩
  · rw [h.tgt.call]
    exact (h.tendsto_H tendsto_const_nhds).congr'
      (h.src.mono fun _ hi => (hi.call t).symm)
  · rw [h.tgt.put]
    exact ((h.tendsto_H tendsto_const_nhds).sub
      (h.tendsto_score h.recover_top tendsto_const_nhds)).congr'
      (h.src.mono fun _ hi => (hi.put t).symm)

theorem ui : SLaw.UI (fun i => (d i).slope) U :=
  SLaw.UI.of_tendsto h.tendsto_slope

variable [Strict M]

/-- Segment slopes converge for recovering endpoints. -/
theorem tendsto_seg {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Tendsto (fun i => (d i).seg (ls i) (rs i)) U (𝓝 (D.seg l r)) := by
  have tgt := h.tgt.segment hl.reg hr.reg (h.cone.le hl.rep hr.rep le)
  have src : ∀ᶠ i in U, (d i).Segment (ls i) (rs i) := by
    filter_upwards [h.src, hl.ev, hr.ev, le] with i hi hl hr hle using hi.segment hl hr hle
  have rlx := h.onSeg hl hr le
  refine SLaw.tendsto_iff.mpr ⟨fun t => ?_, fun t => ?_⟩
  · rw [tgt.call]
    exact ((rlx.tendsto_H tendsto_const_nhds).sub (h.tendsto_score hl tendsto_const_nhds)).congr'
      (src.mono fun _ hi => (hi.call t).symm)
  · rw [tgt.put]
    exact ((rlx.tendsto_H tendsto_const_nhds).sub (h.tendsto_score hr tendsto_const_nhds)).congr'
      (src.mono fun _ hi => (hi.put t).symm)

theorem recover_iff :
    Recover U R d D xs x ↔
      R xs x ∧ (∀ᶠ i in U, (d i).Reg (xs i)) ∧
      SLaw.UI (fun i => (d i).seg ⊥ (xs i)) U ∧
      SLaw.UI (fun i => (d i).seg (xs i) (us i)) U :=
  ⟨fun hx => ⟨hx.rep, hx.ev,
    SLaw.UI.of_tendsto (h.tendsto_seg h.recover_bot hx (.of_forall fun _ => bot_le)),
    SLaw.UI.of_tendsto (h.tendsto_seg hx h.recover_top (h.cone.src hx.rep))⟩,
   fun ⟨hx,ev,l,r⟩ => h.relax.recover_of_ui h.cone h.src hx ev l r⟩

end FullRelax
end Deg
end OAI.NumberTheory.BSD.RADCOM
