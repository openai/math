module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.ThirdPacketResolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorNominalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Engage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Recording

-- internal

/-!
# The slot resolver theorem

See `Resolution` (units, replies).
This file contains the Neumann-series part of ECouple: reduce
resolution to a single pass for one box of sources. For that atomic
problem see `Weave.Box`; the actual construction reaches us through
`Weave.Engage` (atomic solution given Canvas) and
`Weave.Recording` (Canvas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Price Tactic.Generic
open ER Fourth.I

namespace Resolver
open scoped Epoch

public section
variable [Epoch]

/-- Class of first responses at rate zero supported for mixed response. -/
def First (x : ℋ XState) : Prop := /-impl-/ ∃ m, Served Atom m @x

/-- A special subclass with extra structure for EDrop. -/
def Clean (x : ℋ XState) : Prop := /-impl-/ Served Atom .low @x

/-- Resolver conclusions on the wedge. `solve` for any supported growth rate;
`first`, `clean` choose special replies at rate zero for mixed compatibility;
`soft` exploits the cleaner structure on clear regions. -/
structure Book : Prop where
  solve {γ : ℋ ℝ} {y : ℋ XState} : Weight γ → Wide γ y →
    ∃ x : ℋ XState, Reply γ 0.011 x y
  first {y : ℋ XState} : Wide 0 y →
    ∃ x : ℋ XState, First x ∧ Reply 0 0.011 x y
  clean {y : ℋ XState} : Input 0 y →
    ∃ x : ℋ XState, Clean x ∧ Reply 0 0.011 x y
  first_of_clean {x : ℋ XState} : Clean x → First x
  band {x : ℋ XState} : First x → (wedS 50 0).Band root (2*p) 0.011 x
  soft {x : ℋ XState} : Clean x →
    ((wed 50 0).restrict Clear).Band 0 Region.interior.soft 0.011 x.h
  mixed {s t : ℋ XState} : First s → First t →
    ∃ x : ℋ XState, Reply 0 0.034 x (-crossState s t)

end

-- begin internal

/-! ## Pricing algebra -/

lemma zw : Weight 0 := ⟨Ev.all le_rfl, 0, Ev.all le_rfl⟩

lemma refund [Cur] (c : ℝ) : pay c * pay (-c) = 1 := by
  unfold pay
  rw [← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]

lemma pay_bound (c : ℝ) : K.Bd c (pay c) := (K.pow_mag c).bd

epoch_bundle Column where
  resid := nominalLinear
  mixed := cross_bounds 1 zero_lt_one

section
variable [Epoch] {γ : ℋ ℝ} {x y x' y' : ℋ XState} {c c' e e' : ℝ}

namespace Works

lemma grow (h : Works γ c e x y) (hc : c ≤ c') (he : e ≤ e') :
    Works γ c' e' x y := ⟨h.bound.grow hc, h.defect.grow he⟩

lemma of_eq (h : Works γ c e x y) (g : Ev (y = y')) :
    Works γ c e x y' :=
  ⟨h.bound, h.defect.congr (g.mono fun he => congrArg _ he)⟩

lemma of_err (h : Works γ c e x y) (g : Bounded γ e (y-y')) :
    Works γ c e x y' :=
  ⟨h.bound, (h.defect.add g).congr <| Ev.all (sub_add_sub_cancel _ _ _)⟩

lemma reply (h : Works γ c e x y) (hc : c ≤ c') (he : e ≤ -50*theta) :
    Reply γ c' x y := ⟨h.bound.grow hc, h.defect.grow he⟩

variable [Ladder] [Column]

lemma add (h : Works γ c e x y) (g : Works γ c e x' y') (hw : Weight γ) :
    Works γ c e (x+x') (y+y') := by
  have z := (Column.resid γ hw).add
    (h.bound.cap.mono (by price only)) (g.bound.cap.mono (by price only))
  exact ⟨h.bound.add g.bound, (z.band.add (h.defect.add g.defect)).congr <| Ev.all (by intro; abel)⟩

lemma scale (h : Works γ c e x y) (hw : Weight γ) (r : ℝ) :
    Works γ (r+c) (r+e) (pay r • x) (pay r • y) := by
  have p := pay_bound r
  have z := (Column.resid γ hw).smul (h.bound.cap.mono (by price only)) p.modt
  refine ⟨h.bound.const_smul p, (z.band.add (h.defect.const_smul p)).congr ?_⟩
  evt []
  rw [smul_sub, sub_add_sub_cancel]

end Works
end

/-! ## Geometric series -/

section
variable [Epoch] {Box Atom : Mode → (ℋ ℝ) → (ℋ XState) → Prop}
variable (A : Atomic Box Atom) {m : Mode} {γ : ℋ ℝ} (hw : Weight γ)
include A hw

omit A hw in
lemma gain_pos : 0 < gain := mul_pos (by norm_num) a_pos

lemma hull_band {x : ℋ XState} (h : Hull (Atom m γ) @x) : Bounded γ 0.0001 x := by
  induction h with
  | basic h => exact A.band hw h
  | add _ _ hx hy => exact hx.add hy
  | scale _ hx =>
    exact (hx.const_smul (pay_bound (-gain))).grow (add_le_of_nonpos_left (neg_nonpos.mpr gain_pos.le))

variable [Ladder] [Column]

/-- Iterate backwards in the desired error exponent. Geometric shrinkage
pays to leave the final boxed residual unresolved. -/
lemma iterate_full : ∀ {y : ℋ XState}, Box m γ y →
    ∃ x : ℋ XState, Hull (Atom m γ) x ∧ Works γ 0.0001 (-200*theta) x y := by
  refine arch_back (fun r => ∀ {y : ℋ XState}, Box m γ y →
    ∃ x : ℋ XState, Hull (Atom m γ) x ∧ Works γ 0.0001 r x y) gain_pos 1 ?_ ?_
  · intro r hr y h
    obtain ⟨x, z, ax, bz, px⟩ := A.solve hw h
    refine ⟨x, .basic ax, (px.grow le_rfl (by price only [hr])).of_err ?_⟩
    have hz := (A.bounded hw bz).const_smul (pay_bound (-gain))
    exact (hz.neg.grow (by price only [hr])).congr (Ev.all (by intro; abel))
  · intro r hr ih y h
    obtain ⟨x, z, ax, bz, px⟩ := A.solve hw h
    obtain ⟨x', ax', px'⟩ := ih bz
    refine ⟨_, .add (.basic ax) (.scale ax'), ?_⟩
    simpa only [sub_add_cancel] using
      (px.grow le_rfl hr).add ((px'.scale hw (-gain)).grow (by price only) (by price only)) hw

lemma reply_scaled {y : ℋ XState} (h : Box m γ (pay (-0.01) • y)) :
    ∃ x : ℋ XState, Hull (Atom m γ) x ∧ Reply γ 0.011 (pay 0.01 • x) y := by
  obtain ⟨x, ax, hx⟩ := iterate_full A hw h
  refine ⟨x, ax, ?_⟩
  have z := hx.scale hw 0.01
  simp only [smul_smul, refund, one_smul] at z
  exact z.reply (by price only) (by price only)

end

/-! ## Cross terms

Extend the atomic mixed reply by (approximate) bilinearity, to give the
`Duo` pairing on hulls. Atomic mixed leaves a residual; correct that
following `iterate_full` just like in the first-response case. -/

section
variable [Epoch]

def Duo (c e : ℝ) (s t : ℋ XState) : Prop :=
  ∃ x : ℋ XState, Works 0 c e x (-crossState s t)

abbrev Eligible := (wedS 50 0).Cap (ι := IdS) (2*p)

namespace Duo
variable {s s' t : ℋ XState} {c e : ℝ} [Column]

lemma symm (h : Duo c e s t) : Duo c e t s := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.of_eq ((Column.mixed.wide.swap s t).mono fun he => congrArg _ he)⟩

variable [Ladder]

lemma add (h : Duo c e s t) (h' : Duo c e s' t) (hs : Eligible s) (hs' : Eligible s')
    (ht : Eligible t) : Duo c e (s+s') t := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x', hx'⟩ := h'
  refine ⟨_, (hx.add hx' zw).of_err ?_⟩
  exact (Column.mixed.wide.add_left hs hs' ht).band.congr (Ev.all (by intro; abel))

lemma scale (h : Duo c e s t) (r : ℝ) : Duo (r+c) (r+e) (pay r • s) t := by
  obtain ⟨x, hx⟩ := h
  refine ⟨_, (hx.scale zw r).of_eq ?_⟩
  exact (Column.mixed.wide.scale_left (pay r) s t).mono fun he => by rw [he, smul_neg]

end Duo

variable [Ladder] [Column]
variable {Box Atom : Mode → (ℋ ℝ) → (ℋ XState) → Prop}
variable (A : Atomic Box Atom)
include A

variable {m n : Mode} {s t : ℋ XState}

lemma span {c e : ℝ} (ht : Eligible t) (basic : ∀ s : ℋ XState, Atom m 0 s → Duo c e s t)
    (hs : Hull (Atom m 0) @s) : Duo c e s t := by
  induction hs with
  | basic h => exact basic _ h
  | add hs hs' ih ih' =>
    exact ih.add ih' (hull_band A zw hs).cap (hull_band A zw hs').cap ht
  | scale _ ih =>
    obtain ⟨x, hx⟩ := ih.scale (-gain)
    exact ⟨x, hx.grow (by price only) (by price only)⟩

lemma duets (hs : Hull (Atom m 0) s) (ht : Hull (Atom n 0) t) :
    Duo 0.012 (-190*theta) s t := by
  refine span A (hull_band A zw ht).cap ?_ hs
  intro x hx
  refine (span A (A.band zw hx).cap ?_ ht).symm
  intro y hy
  obtain ⟨u, z, hz, hu⟩ := A.mixed hy hx
  obtain ⟨v, -, hv⟩ := iterate_full A zw hz
  refine ⟨u + pay 0.011 • v, ?_⟩
  simpa only [sub_add_cancel] using
    (hu.grow (c' := 0.012) (e' := -190*theta) (by price only) (by price only)).add
      ((hv.scale zw 0.011).grow (by price only) (by price only)) zw

lemma served_mixed (hs : Served Atom m @s) (ht : Served Atom n @t) :
    ∃ x : ℋ XState, Reply 0 0.034 x (-crossState s t) := by
  obtain ⟨s, hs, rfl⟩ := hs
  obtain ⟨t, ht, rfl⟩ := ht
  obtain ⟨x, hx⟩ := ((duets A ht hs).scale 0.01).symm.scale 0.01
  exact ⟨x, hx.reply (by price only) (by price only)⟩

end

-- end internal

end Resolver

open Resolver in
public theorem resolver : Usually Resolver.Book := /-impl-/ by
  generic e =>
    have : Column := demand% Column.usually
    have : Ladder := demand% ladder
    have A := ((demand% engine) (demand% Resolver.construction).2).1
    refine ⟨?_, ?_, ?_, fun hx => ⟨_, hx⟩, ?_, ?_, ?_⟩
    · intro γ y hw hy
      obtain ⟨x, -, hx⟩ := reply_scaled A hw (A.wide hw hy)
      exact ⟨_, hx⟩
    · intro y hy
      obtain ⟨x, px, hx⟩ := reply_scaled A zw (A.wide zw hy)
      exact ⟨_, ⟨_, x, px, rfl⟩, hx⟩
    · intro y hy
      obtain ⟨x, px, hx⟩ := reply_scaled A zw (A.narrow hy)
      exact ⟨_, ⟨x, px, rfl⟩, hx⟩
    · intro x
      change First @x → _
      rintro ⟨_, v, h, rfl⟩
      exact ((hull_band A zw h).const_smul (pay_bound 0.01)).grow (by price only)
    · intro x
      change Clean @x → _
      rintro ⟨v, h, rfl⟩
      have hv : ((wed 50 0).restrict Clear).Band 0 Region.interior.soft 0.0001 v.h := by
        change Hull _ @v at h
        induction h with
        | basic h => exact A.soft h
        | add _ _ x y => exact x.add y
        | scale _ x => exact (x.const_smul (pay_bound (-gain))).grow (by price only)
      exact (hv.const_smul (pay_bound 0.01)).grow (by price only)
    · rintro s t ⟨_, hs⟩ ⟨_, ht⟩
      exact served_mixed A hs ht

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
