module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory

/-!
# Compass

Retaining the TT part of the unknown while solving for the complementary part
(cf. F D10). Helpers on window responses and weights.

* `Window.Good.answers_rest`: The response in the complementary block is local.
* `Plan.Trim`: Allow trimming a waveform, e.g., removing TT. This respects weights
  without any loss (the weights have a premium for the complementary block).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Raw SW

variable [Zoom]

namespace Window

/-! ## TT algebra -/

variable (w : Window)

def mark (z : K4) (x : KM) : SW.Lane KC :=
  (w.amp z)⁻¹ • readTT (w.u z) (w.h z) x

/-- Project away from TT in the secular case; identity otherwise. -/
def project (z : K4) (x : KM) : KM :=
  if w.secular then x - w.render z (w.mark z x) else x

theorem label_eq (y : MF) (z : K4) : w.label y z = w.mark z (w.Y y z) := rfl

theorem rest_eq (y : MF) (z : K4) : w.rest y z = w.project z (w.Y y z) := rfl

theorem lin_mark (z : K4) : IsLinearMap KC (w.mark z) where
  map_add x y := by rw [mark, mark, mark, (lin_readTT _ _).map_add, smul_add]
  map_smul c x := by rw [mark, mark, (lin_readTT _ _).map_smul, smul_comm]

theorem lin_project (z : K4) : IsLinearMap KC (w.project z) where
  map_add x y := by
    rw [project, project, project]
    split
    · rw [(w.lin_mark z).map_add, (w.lin_render z).map_add, add_sub_add_comm]
    · rfl
  map_smul c x := by
    rw [project, project]
    split
    · rw [(w.lin_mark z).map_smul, (w.lin_render z).map_smul, smul_sub]
    · rfl

namespace Good

variable {w} (hw : w.Good) {z : K4} (hz : z ∈ w.S) (hs : w.secular = true)
include hw hz

include hs in section

theorem mark_render (a : SW.Lane KC) : w.mark z (w.render z a) = a := by
  rw [mark, render, (lin_readTT _ _).map_smul, (hw.frame hs z hz).read_write,
    inv_smul_smul₀ (hw.amp_ne hs z hz)]

theorem render_mark (x : KM) :
    w.render z (w.mark z x) = writeTT (w.h z) (readTT (w.u z) (w.h z) x) := by
  rw [render, mark, (lin_writeTT _).map_smul, smul_inv_smul₀ (hw.amp_ne hs z hz)]

theorem render_tt (a : SW.Lane KC) :
    TT (w.u z) (w.p z) (w.v z) (w.render z a) :=
  ((hw.frame hs z hz).tt_writeTT _).smul _

theorem project_render (a : SW.Lane KC) : w.project z (w.render z a) = 0 := by
  rw [project, ite_eq_left hs, hw.mark_render hz hs, sub_self]

theorem mark_project (x : KM) : w.mark z (w.project z x) = 0 := by
  rw [project, ite_eq_left hs, (w.lin_mark z).map_sub, hw.mark_render hz hs, sub_self]

end

theorem project_project (x : KM) : w.project z (w.project z x) = w.project z x := by
  rw [project]
  split
  · rename_i hs
    rw [hw.mark_project hz hs, (w.lin_render z).map_zero, sub_zero]
  · rfl

theorem slice_project {x : KM} (h : Slice (w.v z) x) : Slice (w.v z) (w.project z x) := by
  rw [project]
  split
  · rename_i hs
    exact h.sub (hw.render_tt hz hs _).slice
  · exact h

variable [SW.Theory]

include hs in
theorem mark_principal (f : MF) : w.mark z (w.principal f z) = 0 := by
  have hu := hw.setup z hz
  have hq := hw.null hs z hz
  have hd := hw.frame hs z hz
  rw [principal, ite_eq_left hs, (w.lin_mark z).map_smul, mark]
  have : readTT (w.u z) (w.h z)
      (complement (w.m z) (w.p z) (w.v z) (w.F f z)) = 0 := by
    funext j
    rw [readTT, SW.Theory.pair_tt_complement hu hq (hd.tt j), mul_zero]
    rfl
  rw [this, smul_zero, smul_zero]

theorem project_principal (f : MF) : w.project z (w.principal f z) = w.principal f z := by
  rw [project]
  split
  · rename_i hs
    rw [hw.mark_principal hz hs, (w.lin_render z).map_zero, sub_zero]
  · rfl

theorem slice_principal (f : MF) : Slice (w.v z) (w.principal f z) := by
  have hu := (hw.setup z hz).gauge
  rw [principal]
  apply Slice.smul
  split
  · exact SW.Theory.slice_complement hu ..
  · exact SW.Theory.slice_virtual hu ..

end Good

/-! ## Responses -/

variable {w} {y f a seed : MF}

theorem Good.answers_along (hw : w.Good) (ha : w.Answers y f a) {z} (hz : z ∈ w.S)
    (hs : w.secular = true) {r} (hr : w.rail z = some r) :
    w.Y a z = w.taper z •
      (w.algebraic y f z - w.render z (r.average (fun b => w.label y (r.curve b)) +
        r.take (fun b => w.make f (r.curve b)) r.now)) := by
  have h : w.Y a (r.curve r.now) = w.taper (r.curve r.now) • w.along y f r r.now :=
    (ha.along hs z hz r hr).mem
  rwa [along, (hw.rail hs z hz r hr).here] at h

theorem Good.answers_secular (hw : w.Good) (ha : w.Answers y f a) {z} (hz : z ∈ w.S)
    (hs : w.secular = true) :
    ∃ t, w.Y a z = w.taper z • (w.algebraic y f z - w.render z t) := by
  cases hr : w.rail z with
  | none => exact ⟨_, ha.plugged hs z hz hr⟩
  | some r => exact ⟨_, hw.answers_along ha hz hs hr⟩

section
variable [SW.Theory]

theorem Good.answers_sliced (hw : w.Good) (ha : w.Answers y f a) : w.Sliced a := by
  intro z hz
  have h : Slice (w.v z) (w.algebraic y f z) :=
    (SW.Theory.slice_cut (hw.setup z hz).gauge _).sub (hw.slice_principal hz _)
  cases hs : w.secular
  · rw [ha.virtual hs z hz]
    exact h.smul _
  · obtain ⟨t, ht⟩ := hw.answers_secular ha hz hs
    rw [ht]
    exact (h.sub (hw.render_tt hz hs t).slice).smul _

theorem Good.answers_rest (hw : w.Good) (ha : w.Answers y f a) {z} (hz : z ∈ w.S) :
    w.rest a z = w.taper z • (w.project z (w.slice y z) - w.principal f z) := by
  have hl := w.lin_project z
  rw [rest_eq]
  cases hs : w.secular
  · rw [ha.virtual hs z hz, algebraic, hl.map_smul, hl.map_sub, hw.project_principal hz]
  · obtain ⟨t, ht⟩ := hw.answers_secular ha hz hs
    rw [ht, algebraic, hl.map_smul, hl.map_sub, hl.map_sub,
      hw.project_render hz hs, hw.project_principal hz, sub_zero]

theorem slice_eq {z} (h : Slice (w.v z) (w.Y y z)) : w.slice y z = w.Y y z :=
  SW.Theory.cut_slice _ h

theorem Good.answers_rest_of_slice (hw : w.Good) (ha : w.Answers y f a)
    {z} (hz : z ∈ w.S) (hy : Slice (w.v z) (w.Y y z)) :
    w.rest a z = w.taper z • (w.rest y z - w.principal f z) := by
  rw [hw.answers_rest ha hz, slice_eq hy]
  rfl

theorem Good.answers_principal (hw : w.Good) (ha : w.Answers y f a)
    {z} (hz : z ∈ w.S) (hy : Slice (w.v z) (w.Y y z))
    (ht : w.taper z = 1)
    (hy' : w.rest y z = w.rest seed z + w.rest a z) :
    w.principal f z = w.rest seed z := by
  rw [hw.answers_rest_of_slice ha hz hy, ht, one_smul,
    add_comm, sub_add_eq_add_sub, eq_sub_iff_add_eq] at hy'
  exact add_left_cancel hy'

end

/-! ## Tests -/

namespace Good

variable (hw : w.Good) {z : K4} (hz : z ∈ w.S)
include hw hz

theorem fine_exact : ExactPrice 0 (w.fine z) := by
  have h : High 0 (w.fine z - 1) := (hw.fine z hz).high (by have := hw.fee; positivity)
  simpa only [add_sub_cancel] using ExactPrice.one.add h

theorem fineTT_exact (hs : w.secular = true) : ExactPrice 0 (w.fineTT z) := by
  have h : High 0 (w.fineTT z - 1) :=
    (hw.fineTT hs z hz).high (by have := hw.fee; have := hw.rate; positivity)
  simpa only [add_sub_cancel] using ExactPrice.one.add h

variable [SW.Theory]

/-- With the complementary block solved (zero principal response),
testing reduces to TT. -/
theorem tested_of_principal (hp : w.principal f z = 0) :
    w.tested f z =
      if w.secular then
        ∑ j, (EE.half * EE.pair (w.h z j) (w.F f z)) • EE.raise (w.u z) (w.h z j)
      else 0 := by
  rw [principal] at hp
  have hp' := (smul_eq_zero.mp hp).resolve_left (mul_ne_zero
    (hw.fine_exact hz).ne_zero
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hw.n) (hw.vol z hz))))
  have hu := hw.setup z hz
  have h0 : EE.symbol (w.m z) (w.u z) (w.p z) 0 = 0 := by
    simpa only [(lin_sym _).map_zero] using
      SW.Theory.symbol_gauge hu.g_symm hu.inv (w.p z) 0
  rw [tested]
  split
  · rename_i hs
    rw [ite_eq_left hs] at hp'
    rw [← sub_eq_zero, ← SW.Theory.symbol_complement hu (hw.null hs z hz) (hw.frame hs z hz),
      hp', h0]
  · rename_i hs
    rw [ite_eq_right hs, q] at hp'
    rw [← SW.Theory.symbol_virtual hu (inv_mul_cancel₀ (hw.virtual
      (Bool.eq_false_iff.mpr hs) z hz)), hp', h0]

theorem tested_zero_of_principal (hp : w.principal f z = 0)
    (ht : w.secular = true → ∀ j, EE.pair (w.h z j) (w.F f z) = 0) :
    w.tested f z = 0 := by
  rw [hw.tested_of_principal hz hp]
  split
  · rename_i hs
    exact Finset.sum_eq_zero fun j _ => by rw [ht hs j, mul_zero, zero_smul]
  · rfl

theorem price_tested_of_principal (hp : w.principal f z = 0)
    {p} (ht : w.secular = true → ∀ j, Price p (EE.pair (w.h z j) (w.F f z))) :
    Price (p - 3 * w.fee) (w.tested f z) := by
  rw [hw.tested_of_principal hz hp]
  split
  · rename_i hs
    apply Price.sum
    intro j _
    have hu := hw.light_u z hz
    have hh : Price _ (w.h z j) := hw.light_h hs z hz j
    have hd : Price 0 (EE.half : KC) := by
      simpa only [EE.half, map_inv₀, map_ofNat] using Price.complex 2⁻¹
    exact ((hd.mul (ht hs j)).smul ((hu.mul hh).mul hu)).mono (le_of_eq (by ring))
  · exact Price.zero

end Good

/-! ## Weights -/

/-- Trimming option at a point: leave unchanged, remove TT, or erase. -/
def Trim (w : Window) (x y : MF) (z : K4) : Prop :=
  w.Y y z = w.Y x z ∨ w.Y y z = w.rest x z ∨ w.Y y z = 0

theorem Good.trim_slice (hw : w.Good) {x y z} (hz : z ∈ w.S)
    (h : w.Trim x y z) (hx : Slice (w.v z) (w.Y x z)) :
    Slice (w.v z) (w.Y y z) := by
  rcases h with h | h | h
  · rw [h]; exact hx
  · rw [h]; exact hw.slice_project hz hx
  · rw [h]; exact slice_zero _

theorem Good.trim_weight (hw : w.Good) {D} (hd : D ⊆ w.S)
    {x y} (h : ∀ z ∈ D, w.Trim x y z) {p} (hx : w.Weight D p x) :
    w.Weight D p y where
  main z hz := by
    rcases h z hz with h | h | h
    · rw [h]; exact hx.main z hz
    · rw [h]
      by_cases hs : w.secular
      · have : 0 ≤ w.premium :=
          add_nonneg hw.rate (mul_nonneg (by positivity) hw.fee.le)
        exact (hx.rest hs z hz).mono (le_add_of_nonneg_right this)
      · rw [rest, ite_eq_right hs]
        exact hx.main z hz
    · rw [h]; exact Price.zero
  rest hs z hz := by
    rw [rest_eq]
    rcases h z hz with h | h | h
    · rw [h]
      exact hx.rest hs z hz
    · rw [h, rest_eq, hw.project_project (hd hz)]
      exact hx.rest hs z hz
    · rw [h, (w.lin_project z).map_zero]
      exact Price.zero

end Window

namespace Plan

variable {i : Type} [Finite i]

/-- Trimming seen through all windows. -/
def Trim (m : Plan i) (x y : MP i) : Prop :=
  ∀ k, m.Has k → ∀ w ∈ m.windows k, ∀ z ∈ w.S, w.Trim (Clock.mode x k) (Clock.mode y k) z

namespace Calibrated

variable {m : Plan i} {h : Horn i} (hh : m.Calibrated h) {x y : MP i} {c ε p : ℝ}
include hh

theorem trim_sliced (ht : m.Trim x y) (hx : m.Sliced x) : m.Sliced y :=
  fun k hk w hw z hz =>
    (hh.good k hk w hw).trim_slice hz (ht k hk w hw z hz) (hx k hk w hw z hz)

variable [Axis.Theory]

theorem trim_wtOn {U r} (hs : m.Stable U r c ε) (hx : m.Basic x) (hy : m.Basic y)
    (ht : m.Trim x y) (hwt : m.wtOn U r c p x) : m.wtOn U r c p y := by
  apply (hh.wtOn_iff hs hy).mpr
  intro k w D hr
  have hk := hs.has k w D hr
  have hw := hs.window k w D hr
  have hd := hs.subset k w D hr
  exact (hh.good k hk w hw).trim_weight hd (fun z hz => ht k hk w hw z (hd hz))
    ((hh.wtOn_iff hs hx).mp hwt k w D hr)

theorem trim_wt (hs : m.Stable Set.univ m.all c ε) (hx : m.Basic x) (hy : m.Basic y)
    (ht : m.Trim x y) (hwt : m.wt c p x) : m.wt c p y :=
  hh.trim_wtOn hs hx hy ht hwt

end Calibrated
end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis
