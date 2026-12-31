module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Causality up to a future boundary

In a C¹ spacetime, a C¹ pure-exit boundary makes its region a past set in an
open enlargement; this transfers chronology and push-up results to the region.
Used for the scri collars in §JG3, §JG8.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

public section

open Set Filter
open scoped Topology Matrix

variable {M : Mfd 4} {g : Lor M} {D : Set M} {Ω : M → ℝ} {x y : M}

/-- Future boundary of a C¹ spacetime region, tested by timelike directions
only. Defined locally so the region can have other (non-attached) ends. -/
structure Outflow (g : Lor M) (D : Set M) (Ω : M → ℝ) : Prop where
  half : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ D ↔ 0 ≤ Ω y
  cd : ∀ x ∈ D, CdAt M line 1 Ω x
  reg : ∃ U, D ⊆ U ∧ g.Regular 1 U
  exit : ∀ x ∈ D, Ω x = 0 → ∀ v, g.time x v → (jac M line Ω x *ᵥ v) 0 < 0

/-- Timelike exit gives a strict past set test first. -/
private lemma exit_chron [PathTheory] {U : Set M} (hg : g.GoodOn U)
    (hc : ∀ x ∈ U, CdAt M line 1 Ω x)
    (ht : ∀ x ∈ U, Ω x = 0 → ∀ v, g.time x v → (jac M line Ω x *ᵥ v) 0 < 0)
    (hxy : g.Chron U x y) : 0 ≤ Ω y → 0 < Ω x := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  let I := Icc (0:ℝ) 1
  let f := Ω ∘ p
  refine chain_Icc (fun a b => 0 ≤ f b → 0 < f a) zero_lt_one
    (fun ab bc h => ab (bc h).le) ?_
  intro t ht'
  have C := hc _ (m ht')
  have c : ContinuousWithinAt f I t :=
    C.continuousAt.comp_continuousWithinAt (hp.continuousOn _ ht')
  rcases lt_trichotomy (f t) 0 with h|h|h
  · filter_upwards [c.eventually (gt_mem_nhds h)] with s hs
    exact ⟨fun _ k => (h.not_ge k).elim, fun _ k => (hs.not_ge k).elim⟩
  · have aux {J : Set ℝ} (htJ : t ∈ J) (htp : g.TimelikeGerm p J t) :
        ∀ᶠ s in 𝓝 t, s ∈ J \ {t} → slope f t s < 0 := by
      obtain ⟨v, hv, hv'⟩ := htp.velocity htJ (hg.good _ (m ht'))
      have d := hasVelWithinAt_line_iff.mp
        ((C.hasJacAt le_rfl).comp_hasVelWithinAt t hv)
      exact eventually_nhdsWithin_iff.mp <|
        (hasDerivWithinAt_iff_tendsto_slope.mp d).eventually
          (gt_mem_nhds (ht _ (m ht') h _ hv'))
    have l := aux (J := I ∩ Iic t) ⟨ht', le_refl t⟩ (hp.left t ht')
    have r := aux (J := I ∩ Ici t) ⟨ht', le_refl t⟩ (hp.right t ht')
    filter_upwards [self_mem_nhdsWithin, (l.and r).filter_mono nhdsWithin_le_nhds]
      with s hs hlr
    constructor
    · intro lt _
      have z := hlr.1 ⟨⟨hs, lt.le⟩, lt.ne⟩
      rwa [slope_def_field, h, sub_zero, div_lt_iff_of_neg (sub_neg.mpr lt), zero_mul] at z
    · intro lt hk
      have z := hlr.2 ⟨⟨hs, lt.le⟩, lt.ne'⟩
      rw [slope_def_field, h, sub_zero] at z
      exact (z.not_ge (div_nonneg hk (sub_nonneg.mpr lt.le))).elim
  · filter_upwards [c.eventually (lt_mem_nhds h)] with _ hs
    exact ⟨fun _ _ => hs, fun _ _ => h⟩

namespace Outflow

variable (h : Outflow g D Ω)
include h

lemma nonneg (hx : x ∈ D) : 0 ≤ Ω x :=
  (h.half _ hx).self_of_nhds.mp hx

lemma mem_interior (hx : x ∈ D) (hΩ : 0 < Ω x) : x ∈ interior D := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.half _ hx, (h.cd _ hx).continuousAt.eventually (lt_mem_nhds hΩ)]
    with _ hy hΩ'
  exact hy.mpr hΩ'.le

lemma restrict {S : Set M} (hs : S ⊆ D) (ho : ∀ x ∈ S, S ∈ 𝓝[D] x) :
    Outflow g S Ω where
  half x hx := by
    filter_upwards [h.half _ (hs hx), eventually_nhdsWithin_iff.mp (ho _ hx)] with _ he hy
    exact ⟨fun k => he.mp (hs k), fun k => hy (he.mpr k)⟩
  cd _ hx := h.cd _ (hs hx)
  reg := let ⟨_, s, hr⟩ := h.reg; ⟨_, hs.trans s, hr⟩
  exit _ hx := h.exit _ (hs hx)

lemma goodOn : g.GoodOn D :=
  let ⟨_, s, hr⟩ := h.reg; hr.toGoodOn.mono s

private lemma nbd : ∃ U, D ⊆ U ∧ g.Regular 1 U ∧
    (∀ x ∈ U, CdAt M line 1 Ω x) ∧ (∀ x ∈ U, x ∈ D ↔ 0 ≤ Ω x) := by
  obtain ⟨S, s, hr⟩ := h.reg
  let U := S ∩ interior {x | CdAt M line 1 Ω x ∧ (x ∈ D ↔ 0 ≤ Ω x)}
  exact ⟨U, fun _ hx => ⟨s hx, mem_interior_iff_mem_nhds.mpr <|
      ((h.cd _ hx).eventually M.reg_one line.reg_one (by decide)).and (h.half _ hx)⟩,
    hr.mono (hr.isOpen.inter isOpen_interior) inter_subset_left,
    fun _ hx => (interior_subset hx.2).1,
    fun _ hx => (interior_subset hx.2).2⟩

lemma locallyClosed : IsLocallyClosed D := by
  obtain ⟨U, s, hr, hc, he⟩ := h.nbd
  refine ⟨U, closure D, hr.isOpen, isClosed_closure,
    Subset.antisymm (subset_inter s subset_closure) ?_⟩
  intro x hx
  rw [he _ hx.1]
  let := mem_closure_iff_nhdsWithin_neBot.mp hx.2
  exact ge_of_tendsto ((hc _ hx.1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := D))) <| eventually_nhdsWithin_of_forall (fun _ => h.nonneg)

variable [PathTheory] [PushAPI]

/-- Future boundary region is a past set in an open enlargement. -/
lemma new_open : ∃ U, D ⊆ U ∧ g.Regular 1 U ∧ g.PastSet U D := by
  obtain ⟨U, s, hr, hc, he⟩ := h.nbd
  refine ⟨U, s, hr, ?_⟩
  intro x y hxy hy
  rw [he _ hxy.left_mem]
  refine ge_of_tendsto_of_frequently (hc _ hxy.left_mem).continuousAt ?_
  exact (hr.toGoodOn.frequent_chron (hr.isOpen.mem_nhds hxy.left_mem)).2.mono fun _ hz =>
    (exit_chron hr.toGoodOn hc
      (fun _ hu h0 => h.exit _ ((he _ hu).mpr h0.ge) h0)
      (hr.pushUp.left hz hxy) (h.nonneg hy)).le

lemma pushUp : g.PushUp D :=
  let ⟨_, s, hr, hp⟩ := h.new_open; hp.pushUp s hr.toGoodOn hr.pushUp

omit [PushAPI] in lemma pos (hxy : g.Chron D x y) : 0 < Ω x :=
  exit_chron h.goodOn h.cd h.exit hxy (h.nonneg hxy.right_mem)

lemma eventually_left (hxy : g.Chron D x y) :
    ∀ᶠ z in 𝓝 x, g.Chron D z y := by
  obtain ⟨_, s, hr, hp⟩ := h.new_open
  exact ((hxy.mono s).eventually_left hr.toGoodOn hr.isOpen).mono
    fun _ hz => hp.chron hr.toGoodOn hz hxy.right_mem

lemma eventually_right (hxy : g.Chron D x y) :
    ∀ᶠ z in 𝓝[D] y, g.Chron D x z := by
  obtain ⟨_, s, hr, hp⟩ := h.new_open
  exact eventually_nhdsWithin_iff.mpr <|
    ((hxy.mono s).eventually_right hr.toGoodOn hr.isOpen).mono
      fun _ hz => hp.chron hr.toGoodOn hz

lemma frequent (hx : x ∈ D) : ∃ᶠ z in 𝓝 x, g.Chron D z x := by
  obtain ⟨_, s, hr, hp⟩ := h.new_open
  exact (hr.toGoodOn.frequent_chron (hr.isOpen.mem_nhds (s hx))).2.mono
    fun _ hz => hp.chron hr.toGoodOn hz hx

omit [PushAPI] in lemma interior_iff : x ∈ interior D ↔ x ∈ D ∧ 0 < Ω x :=
  ⟨fun hx =>
    let ⟨_, hz⟩ := (h.goodOn.frequent_chron (mem_interior_iff_mem_nhds.mp hx)).1.exists
    ⟨interior_subset hx, h.pos hz⟩, fun hx => h.mem_interior hx.1 hx.2⟩

lemma past : g.PastSet D (interior D) := by
  intro _ _ hxy hy
  obtain ⟨_, hz⟩ := (h.goodOn.frequent_chron (mem_interior_iff_mem_nhds.mp hy)).1.exists
  exact h.mem_interior hxy.left_mem (h.pos (h.pushUp.right hxy hz))

end Outflow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
