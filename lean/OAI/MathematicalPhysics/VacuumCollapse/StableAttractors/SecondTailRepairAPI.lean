module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- internal

/-!
# Canonical extensions from wedges

Interfaces to CK extension and deterministic operations on wedge smooth
fields (`repair` for raw extension, `regPart` to pick a regular part).

* Pointwise properties: one-sidedness, periodicity preservation, and qualitative
  regularity of the extension.
* `sym_extend_past`: also uniform symbols with time weights.
* Application to wedge smoothness: with positive order (or on core, where
  the error is simply zero), the mended values give continuity at axis points
  too, permitting extension. In particular `repair` then preserves wedge
  smoothness and gives ambient regularity to any integer below the order by
  at least one. For `regPart` we get full regularity and a canonical split
  (all orders).

Cf. [V] H2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

namespace Tail

-- begin internal

open Filter Topology WSmooth
open scoped Accelerate

-- end internal

open Wedge Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## Retarded extension -/

section
variable {s : Set (X 4)}

/-- The set permits retarded CK extension. -/
@[expose] def Repairable (s : Set (X 4)) := IsClosed s ∧ ∃ a, CKCones s dirs a a

theorem read_past {x y : X 4} {r : ℝ} (h : y ∈ ckReads s dirs r x) :
    y 0 ≤ x 0 := /-impl-/ by
  obtain ⟨t, ht, v, hv, rfl⟩ := h.2.2
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1.le hv)

namespace Repairable

theorem aperture_ge {a : ℝ} (h : CKCones s dirs a a) : a/2 ≤ aperture s := /-impl-/
  div_le_div_of_nonneg_right
    (le_csSup ⟨1, fun _ h => CKCones.ale h⟩ h) zero_le_two

variable (hs : Repairable s)
include hs

theorem cones : CKCones s dirs (aperture s) (aperture s) := /-impl-/ by
  obtain ⟨a, h⟩ := hs.2
  have hp := lt_of_lt_of_le (half_pos h.apos) (aperture_ge h)
  have hl : aperture s < sSup {a | CKCones s dirs a a} :=
    half_lt_self ((div_pos_iff_of_pos_right zero_lt_two).mp hp)
  obtain ⟨b, hb, e⟩ := exists_lt_of_lt_csSup
    (show {a | CKCones s dirs a a}.Nonempty from ⟨a, h⟩) hl
  exact CKCones.mono hb Subset.rfl ⟨hp, e.le⟩ ⟨hp, e.le⟩

theorem eqOn (f : X 4 → E) : EqOn (extend s f) f s := /-impl-/
  (hs.cones.ckExtend_eqOn f).mono subset_closure

theorem past (x : X 4) (f g : X 4 → E)
    (h : ∀ y ∈ s, y 0 ≤ x 0 → f y = g y) :
    extend s f x = extend s g x := /-impl-/ by
  by_cases hx : x ∈ s
  · rw [hs.eqOn _ hx, hs.eqOn _ hx, h x hx le_rfl]
  · exact hs.cones.ckExtend_congr (by rwa [hs.1.closure_eq]) fun y hy =>
      h y (interior_subset hy.1) (read_past hy)

theorem zero : extend s (0 : X 4 → E) = 0 := /-impl-/
  hs.cones.ckExtend_zero

theorem shift {z : X 4} (hz : ∀ y, y + z ∈ s ↔ y ∈ s)
    (f : X 4 → E) (x : X 4) :
    extend s f (x+z) = extend s (fun y => f (y+z)) x := /-impl-/
  hs.cones.ckExtend_period hz f x

theorem periodic {L : ℝ} (hz : ∀ y, y + X.cons L 0 ∈ s ↔ y ∈ s)
    {f : X 4 → E} (hf : Cyl.Periodic f L) :
    Cyl.Periodic (extend s f) L := /-impl-/ by
  intro x
  rw [hs.shift hz]
  exact hs.past x _ _ fun y _ _ => hf y

theorem extend_ck {x : X 4} {k : ℕ} {f : X 4 → E}
    (hx : x ∈ closure s → CKAt k f s x)
    (hf : ContinuousOn f (ckReads s dirs (aperture s) x)) :
    CAt k (extend s f) x := /-impl-/
  hs.cones.ckExtend_cAt hx hf

theorem con {k : ℕ∞} {I : Set ℝ} (hi : Past I) {f : X 4 → E}
    (hf : COn k f {x | x ∈ s ∧ x 0 ∈ I}) :
    COn k (extend s f) {x | x 0 ∈ I} := /-impl-/ by
  intro x hx
  have aux (n : ℕ) (hn : n ≤ k) : CAt n (extend s f) x := by
    apply hs.extend_ck
    · rw [hs.1.closure_eq]
      exact fun h => ((hf _ ⟨h, hx⟩).lower hn).ckAt _
    · intro y hy
      exact (hf _ ⟨interior_subset hy.1, hi.lower (read_past hy) hx⟩).continuousAt.continuousWithinAt
  cases k with
  | top => exact contDiffAt_infty.mpr fun n => aux n le_top
  | coe k => exact aux k le_rfl

end Repairable

/-! ## Repair on wedge and core -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones.ck_quarter {δ : ℝ} (h : StableAttractors.Aug.HCones s δ) (hδ : 0 < δ) :
    CKCones s dirs (min δ 1 / 4) (min δ 1 / 4) := /-impl-/ by
  have hc := (h.mono (min_le_left _ 1)).ck (by positivity) (min_le_right ..)
  exact hc.mono (fun w h => (show w 0 ≤ 0 from le_of_lt h))
    ⟨hc.apos, div_le_self hc.rpos.le (by norm_num)⟩ ⟨hc.apos, le_rfl⟩

theorem Repairable.of_cones (h : IsClosed s) (hc : ∃ δ > 0, Aug.HCones s δ) :
    Repairable s := /-impl-/
  let ⟨_, hd, hc⟩ := hc
  ⟨h, _, hc.ck_quarter hd⟩

-- begin internal

private theorem drum_repair {D : Drum} {δ : ℝ} (h : D.Sturdy δ) (hs : D.DrumSet s) :
    Repairable s :=
  .of_cones (h.closed hs) ⟨_, h.pos, h.hCones hs⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem mend_punct {D : Drum} (f : X 4 → E) {x} (hx : x ∈ D.punct) :
    mend D f x = f x := ite_eq_left hx

-- end internal

theorem wedge_repairable {D : Drum} {δ : ℝ} (h : D.Sturdy δ) : Repairable D.wedge := /-impl-/
  drum_repair h .wedge

theorem core_repairable {D : Drum} {δ : ℝ} (h : D.Sturdy δ) : Repairable D.core := /-impl-/
  drum_repair h h.drumSet_core

theorem repair_eqOn {D : Drum} {δ : ℝ} (h : D.Sturdy δ) (f : X 4 → E) :
    EqOn (repair D f) f (D.wedge ∩ D.punct) := /-impl-/
  fun _ hx => ((wedge_repairable h).eqOn _ hx.1).trans (mend_punct f hx.2)

theorem regPart_eqOn {D : Drum} {δ : ℝ} (h : D.Sturdy δ) (f : X 4 → E) :
    EqOn (regPart D f) f (D.core ∩ D.punct) := /-impl-/
  fun _ hx => ((core_repairable h).eqOn _ hx.1).trans (mend_punct f hx.2)

-- begin internal

private theorem axis_path (D : Drum) (t : ℝ) :
    Tendsto (fun v => D.pt t v 0) (𝓝[<] 0) (𝓝 (D.axis t)) := by
  rw [← D.pt_zero]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  apply Continuous.tendsto
  unfold Drum.pt
  fun_prop

private theorem below_axis {D : Drum} (hd : D.Sound) (t : ℝ) :
    ∀ᶠ v in 𝓝[<] (0 : ℝ), D.pt t v 0 ∈ D.cove D.tail ∧ D.pt t v 0 ∈ D.core ∧
      D.pt t v 0 ∈ D.punct := by
  filter_upwards [(axis_path D t) (PBH.cove_near hd t hd.tail_pos),
    self_mem_nhdsWithin] with v c (l : v < 0)
  have a : D.v (D.pt t v 0) < D.lo (D.θ (D.pt t v 0)) := by simpa using l
  exact ⟨c, (hd.core_cove c).mpr a.le, PBH.bay_punct a⟩

section
variable {D : Drum} (h : D.Sound) (hs : Repairable s) (hc : D.core ⊆ s)

include hs in
private theorem filled_zero : extend s (mend D (0 : X 4 → E)) = 0 := by
  have e : mend D (0 : X 4 → E) = 0 := by
    funext x
    simp [mend, tendsto_const_nhds.limUnder_eq]
  rw [e, hs.zero]

include h hs hc

private theorem filled_past
    (x : X 4) (f g : X 4 → E) (hfg : ∀ y ∈ s ∩ D.punct, y 0 ≤ x 0 → f y = g y) :
    extend s (mend D f) x = extend s (mend D g) x := by
  apply hs.past
  intro y hy le
  by_cases p : y ∈ D.punct
  · rw [mend_punct _ p, mend_punct _ p]
    exact hfg y ⟨hy, p⟩ le
  simp only [mend, ite_eq_right p]
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [below_axis h (y 0)] with v hv
  exact hfg _ ⟨hc hv.2.1, hv.2.2⟩ (by simpa using le)

private theorem filled_periodic {L : ℝ} {f : X 4 → E}
    (hf : ∀ y ∈ s ∩ D.punct, f (y + X.cons L 0) = f y)
    (hz : ∀ y, y + X.cons L 0 ∈ s ↔ y ∈ s) :
    Cyl.Periodic (extend s (mend D f)) L := by
  intro x
  have commute : (fun y => mend D f (y + X.cons L 0)) = mend D (fun y => f (y + X.cons L 0)) := by
    funext y
    simp [mend, Drum.punct, Drum.pt, ← X.cons_add]
  rw [hs.shift hz, commute]
  exact filled_past h hs hc x _ _ fun y hy _ => hf y hy

end

-- end internal

theorem repair_past {D : Drum} {δ : ℝ} (h : D.Sturdy δ)
    (x : X 4) (f g : X 4 → E) (hfg : ∀ y ∈ D.wedge ∩ D.punct, y 0 ≤ x 0 → f y = g y) :
    repair D f x = repair D g x := /-impl-/
  filled_past h.toSound (wedge_repairable h) h.core_subset_wedge x f g hfg

theorem repair_zero {D : Drum} {δ : ℝ} (h : D.Sturdy δ) :
    repair D (0 : X 4 → E) = 0 := /-impl-/
  filled_zero (wedge_repairable h)

theorem repair_periodic {D : Drum} {δ : ℝ} (h : D.Sturdy δ)
    {L : ℝ} (hz : Cyl.Periodic D.r L) {f : X 4 → E}
    (hf : ∀ y ∈ D.wedge ∩ D.punct, f (y + X.cons L 0) = f y) :
    Cyl.Periodic (repair D f) L := /-impl-/ by
  apply filled_periodic h.toSound (wedge_repairable h) h.core_subset_wedge hf
  exact fun _ => D.wedge_echo _ hz

theorem regPart_past {D : Drum} {δ : ℝ} (h : D.Sturdy δ)
    (x : X 4) (f g : X 4 → E) (hfg : ∀ y ∈ D.core ∩ D.punct, y 0 ≤ x 0 → f y = g y) :
    regPart D f x = regPart D g x := /-impl-/
  filled_past h.toSound (core_repairable h) Subset.rfl x f g hfg

theorem regPart_zero {D : Drum} {δ : ℝ} (h : D.Sturdy δ) :
    regPart D (0 : X 4 → E) = 0 := /-impl-/
  filled_zero (core_repairable h)

theorem regPart_periodic {D : Drum} {δ : ℝ} (h : D.Sturdy δ)
    {L : ℝ} (hz : Cyl.Periodic D.r L) {f : X 4 → E}
    (hf : ∀ y ∈ D.core ∩ D.punct, f (y + X.cons L 0) = f y) :
    Cyl.Periodic (regPart D f) L := /-impl-/ by
  apply filled_periodic h.toSound (core_repairable h) Subset.rfl hf
  intro y
  simp [Drum.core, Drum.cutAt, Drum.below, Drum.full, Drum.rel,
    Drum.v, Drum.θ, hz y, Cyl.tube, Cyl.rad]

end

/-! ## Extension of symbol bounds -/

variable {G : Gauge} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {rate : ℝ}
variable {f : ℋ (X 4 → E)} {D : ℋ Drum}

/-- Uniform version: no significant loss in the aperture. -/
@[expose] def GoodRepair (G : Gauge) (s : ℋ (Set (X 4))) : Prop :=
  Ev (Repairable s) ∧ G.Dom (1 : ℋ ℝ) (aperture s)

theorem GoodRepair.of_cones {s : ℋ (Set (X 4))}
    (h : Ev (IsClosed s)) (hc : ∃ δ > 0, Ev (Aug.HCones s δ)) :
    GoodRepair G s := /-impl-/ by
  obtain ⟨c, hp, hc⟩ := hc
  refine ⟨(h.and hc).mono (fun h => .of_cones h.1 ⟨c, hp, h.2⟩), ?_⟩
  apply Gauge.Dom.of_const (C := (min c 1 / 4 / 2)⁻¹)
  evt [hc] with h
  rw [norm_one, le_inv_mul_iff₀ (by positivity), mul_one]
  exact (Repairable.aperture_ge (h.ck_quarter hp)).trans (le_abs_self _)

-- begin internal

private theorem drum_good {s : ℋ (Set (X 4))} (h : Tidy G D)
    (hs : Ev (D.DrumSet s)) {G' : Gauge} : GoodRepair G' s := by
  obtain ⟨c, hc⟩ := h.sturdy
  exact .of_cones ((hc.and hs).mono fun h => h.1.closed h.2)
    ⟨c, Ev.const_iff.mp (hc.mono fun h => h.pos), (hc.and hs).mono fun h => h.1.hCones h.2⟩

-- end internal

theorem Tidy.wedge (h : Tidy G D) : GoodRepair G D.wedge := /-impl-/
  drum_good h (Ev.all .wedge)

theorem Tidy.core_other (h : Tidy G D) {G' : Gauge} : GoodRepair G' D.core := /-impl-/
  drum_good h (h.sound.mono fun d => d.drumSet_core)

theorem Tidy.core (h : Tidy G D) : GoodRepair G D.core := /-impl-/
  h.core_other

/-- `w` need only have upper growth control on unit backward intervals.
No positivity needed, nor moderate cost `R`. -/
theorem sym_extend_past {s : ℋ (Set (X 4))} (hs : GoodRepair G s)
    {k : ℕ∞} {R : ℋ ℝ} (hr : G.Dom (1 : ℋ ℝ) R) (hi : Ev (Past I))
    (hw : ∀ t u : ℋ ℝ, Ev (t ∈ I) → Ev (t-u ∈ Icc 0 1) → G.Dom (w u) (w t))
    (hc : Ev (ContinuousOn f {x | x ∈ s ∧ x 0 ∈ I}))
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ interior s ∧ x 0 ∈ I) →
      G.Sym (k+1) f x (fun _ => R) (w (x 0)))
    (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) :
    G.Sym k (extend s f) x (fun _ => R) (w (x 0)) := /-impl-/ by
  have r : G.Dom (aperture s)⁻¹ 1 := by
    simpa using hs.2.inv_real (Ev.all one_ne_zero)
  refine Gauge.sym_ckExtend_past 0 (hs.1.mono fun h => h.cones) (r.trans hr) r
    (Ev.all fun _ h => h) (hi.mono fun h => h.open_set) (hi.mono fun h => h.lower) hw ?_ hf hx
  evt [hs.1, hc] with h c
  rw [h.1.closure_eq]; exact c

/-! ## Mending axis values

A wedge smooth field, with positive order (or restricted to the core),
has a continuous extension over the axis. We argue qualitatively, at
ordinary points. Near the axis we write it as regular part plus tail.
The falloff of the latter is controlled uniformly on short time intervals
(the envelope condition bounds all the time weights there by the one at the
right endpoint, up to a factor).
-/

theorem Envelope.short (hw : Envelope G rate I w) {A : ℝ} (t u : ℋ ℝ)
    (ht : Ev (t ∈ I)) (hu : Ev (t-u ∈ Icc 0 A)) :
    G.Dom (w u) (w t) := /-impl-/ by
  apply (hw.past ((hu.mono fun h => sub_nonneg.mp h.1).and ht)).trans
  apply Gauge.Dom.of_const (C := Real.exp (|rate| * A))
  evt [hu] with h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) h.1).trans
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)))

-- begin internal

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem mend_near {D : Drum} (f : X 4 → E) {x} (hx : x ∈ D.punct) :
    mend D f =ᶠ[𝓝 x] f :=
  (D.isOpen_punct.eventually_mem hx).mono fun _ h => mend_punct f h

section
variable {b : ℝ}
omit [CompleteSpace E]

section
omit [NormedSpace ℝ E]
variable {D : Drum} {I : Set ℝ} {f a : X 4 → E}

private def Falloff (D : Drum) (I : Set ℝ) (f a : X 4 → E) (b : ℝ) : Prop :=
  ∀ t ∈ I, ∃ C ≥ 0, ∀ y : X 4, y ∈ D.strip ∧ y ∈ D.punct ∧ t-y 0 ∈ Icc 0 1 →
    ‖f y - a y‖ ≤ C * D.ρ y ^ b

variable (hd : D.Sound)
  (ha : ∀ x : X 4, x 0 ∈ I ∧ x ∈ D.cove D.tail → ContinuousAt a x)
include hd ha

private theorem mend_core (he : Matches D I f a)
    {x : X 4} (i : x 0 ∈ I) (c : x ∈ D.cove D.tail) (l : x ∈ D.core) :
    mend D f x = a x := by
  by_cases p : x ∈ D.punct
  · exact (mend_punct f p).trans (he _ i c l p)
  rw [mend, ite_eq_right p]
  apply Tendsto.limUnder_eq
  have path := axis_path D (x 0)
  rw [not_punct p] at path
  apply ((ha x ⟨i, c⟩).tendsto.comp path).congr'
  filter_upwards [below_axis hd (x 0)] with v hv
  exact (he _ (by simpa using i) hv.1 hv.2.1 hv.2.2).symm

private theorem mend_static (he : Matches D I f a)
    (hi : Past I) (hm : Falloff D I f a b)
    (hf : ∀ x : X 4, x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct → ContinuousAt f x)
    {s : Set (X 4)} (hs : s ⊆ D.wedge) (hb : s ⊆ D.core ∨ 0 < b) :
    ContinuousOn (mend D f) {x | x ∈ s ∧ x 0 ∈ I} := by
  rintro x ⟨hx, hix⟩
  by_cases p : x ∈ D.punct
  · exact ((hf x ⟨hix, hs hx, p⟩).congr (mend_near f p).symm).continuousWithinAt
  have xc : D.cove D.tail ∈ 𝓝 x := by
    rw [← not_punct p]
    exact PBH.cove_near hd _ hd.tail_pos
  have c := mem_of_mem_nhds xc
  have v := ha x ⟨hix, c⟩
  rw [ContinuousWithinAt, mend_core hd ha he hix c
    (not_punct p ▸ hd.axis_mem hd.drumSet_core _)]
  rcases hb with h|h
  · apply (v.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds xc] with y ys yc
    exact (mend_core hd ha he ys.2 yc (h ys.1)).symm
  · -- Take the interval ending just after x 0.
    obtain ⟨t, ht, lt, gt⟩ := (Eventually.and
      (mem_nhdsWithin_of_mem_nhds (hi.open_set.mem_nhds hix))
      (Ioo_mem_nhdsGT (lt_add_one (x 0)))).exists
    have n : ∀ᶠ y in 𝓝 x, t-y 0 ∈ Icc 0 1 :=
      (continuous_const.sub (continuous_apply _)).continuousAt.eventually
        (Icc_mem_nhds (sub_pos.mpr lt) (sub_lt_iff_lt_add'.mpr gt))
    obtain ⟨C, cp, bound⟩ := hm t ht
    have r : D.ρ x = 0 := by rw [← not_punct p, Drum.ρ_axis]
    have k := ((hd.ρ_reg.continuous.tendsto x).rpow_const (Or.inr h.le)).const_mul C
    rw [r, Real.zero_rpow h.ne', mul_zero] at k
    -- Bound the distance to the regular part. On the core the distance
    -- is zero; elsewhere (near the axis) we are on the strip.
    refine (v.tendsto.mono_left nhdsWithin_le_nhds).congr_dist
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (k.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds xc,
      mem_nhdsWithin_of_mem_nhds n] with y ys yc yt
    by_cases l : y ∈ D.core
    · rw [mend_core hd ha he ys.2 yc l, dist_self]
      exact mul_nonneg cp (Real.rpow_nonneg (hd.ρ_nonneg y) _)
    · have q : y ∈ D.punct := by
        by_contra hn
        exact l (not_punct hn ▸ hd.axis_mem hd.drumSet_core _)
      rw [mend_punct f q, dist_comm, dist_eq_norm]
      exact bound y ⟨⟨yc.1, le_of_not_ge (mt (hd.core_cove yc).mpr l),
        (wedge_cove hd yc).mp (hs ys.1)⟩, q, yt⟩

end

private theorem falloff {a : ℋ (X 4 → E)} (ha : CoveSplit G D I w b f a)
    (hd : Ev D.Sound) (hi : Ev (Past I)) (hw : Envelope G rate I w) :
    Ev (Falloff D I f a b) := by
  simp only [Falloff, Ev.forall_iff, Ev.imp_iff]
  intro t ht
  obtain ⟨C, _, bound⟩ := Gauge.Dom.uniform (G := G)
    (x := fun y => f y - a y) (a := fun y => w t * D.ρ y ^ b)
    (p := fun y : X 4 => y ∈ D.strip ∧ y ∈ D.punct ∧ t-y 0 ∈ Icc 0 1) (by
      intro y hy
      have u : Ev (y 0 ∈ I ∧ y ∈ D.strip ∧ y ∈ D.punct) := by
        evt [hi, hy, ht] with i j t
        exact ⟨i.lower (sub_nonneg.mp j.2.2.1) t, j.1, j.2.1⟩
      exact (ha.pure.band y u).val.trans ((hw.short t (y 0) ht hy.wr.wr).mul_right _))
  evt [hd, bound] with d h
  refine ⟨C * |w t|, mul_nonneg (zero_le_one.trans h.1) (abs_nonneg _), fun y hy => ?_⟩
  refine (h.2 y hy).trans_eq ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (d.ρ_nonneg y) _), mul_assoc]

end

-- end internal

namespace WSmooth
open scoped Price

variable {b : ℝ} (h : WSmooth G D I w b f) (hd : Tidy G D)
  (hi : Ev (Past I)) (hw : Envelope G rate I w)
include h hd hi hw

-- begin internal

section
variable {s : ℋ (Set (X 4))} (hs : Ev (s ⊆ D.wedge)) (hb : Ev (s ⊆ D.core ∨ 0 < b))
include hs hb

omit [CompleteSpace E] in
private theorem mend_cont : Ev (ContinuousOn (mend D f) {x | x ∈ s ∧ x 0 ∈ I}) := by
  obtain ⟨a, ha⟩ := h.split
  have va : Ev (∀ x : X 4, x 0 ∈ I ∧ x ∈ D.cove D.tail → ContinuousAt a x) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun x hx => (ha.regular x hx).uc.continuous
  have vf : Ev (∀ x : X 4, x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct → ContinuousAt f x) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hx => (h.ucAt hd.sound hx).continuous
  evt [hd.sound, va, matches_core ha hd.sound, hi, falloff ha hd.sound hi hw, vf, hs, hb]
    with d va e hi m vf hs hb
  exact mend_static d va e hi m vf hs hb

private theorem sym_filled (hg : GoodRepair G s) {k : ℕ∞}
    (hf : ∀ y : ℋ (X 4), Ev (y 0 ∈ I ∧ y ∈ interior s ∧ y ∈ D.punct) →
      G.Sym (k+1) f y 1 (w (y 0)))
    (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) :
    G.Sym k (extend s (mend D f)) x 1 (w (x 0)) := by
  refine sym_extend_past hg .refl hi hw.short (h.mend_cont hd hi hw hs hb) ?_ x hx
  intro y hy
  have v : Ev (y 0 ∈ I ∧ y ∈ interior s ∧ y ∈ D.punct) := by
    evt [hd.sound, hs, hy] with d hs hy
    exact ⟨hy.2, hy.1, d.interior_punct_wedge (interior_mono hs hy.1)⟩
  exact (hf y v).congr (v.mono fun k => mend_near f k.2.2)

end

-- end internal

/-! ## Repair for positive tail order -/

theorem repair (hb : 0 < b) :
    WSmooth G D I w b (Tail.repair D f) := /-impl-/ by
  apply h.congr hd hi
  · obtain ⟨_, t⟩ := hd.sturdy
    evt [t] with d
    exact fun _ _ w p => (repair_eqOn d f ⟨w, p⟩).symm
  · intro x hx n _
    have c := h.mend_cont hd hi hw (s := D.wedge) (Ev.all fun h => h) (Ev.all (.inr hb))
    have u := (h.ucAt hd.sound hx).congr (hx.mono fun k => mend_near f k.2.2)
    evt [hd.wedge.1, hi, hx, c, u n le_top] with r i k c m
    exact r.extend_ck (fun _ => m.ckAt _) (c.mono fun _ hy =>
      ⟨interior_subset hy.1, i.lower (read_past hy) k.1⟩)

/-- Ambient bounds below the order by a margin. -/
theorem sym_repair {k : ℕ} (hk : k + 1 ≤ b)
    (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) :
    G.Sym k (Tail.repair D f) x 1 (w (x 0)) := /-impl-/ by
  have hb : 0 < b := (add_pos_of_nonneg_of_pos k.cast_nonneg one_pos).trans_le hk
  refine h.sym_filled hd hi hw (Ev.all fun h => h) (Ev.all (.inr hb)) hd.wedge ?_ x hx
  rw [← Nat.cast_succ]
  exact fun _ hy => h.raw hd.sound (by simpa using hk)
    (hy.mono fun t => ⟨t.1, interior_subset t.2.1, t.2.2⟩)

/-! ## Canonical regular part (no positivity needed) -/

/-- Global symbol bounds for the canonical regular part. -/
theorem sym_regPart (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (regPart D f) x 1 (w (x 0)) := /-impl-/ by
  refine h.sym_filled hd hi hw (hd.sound.mono fun d => d.core_subset_wedge)
    (Ev.all (.inl Subset.rfl)) hd.core ?_ x hx
  rw [top_add]
  intro y hy
  apply h.outside
  evt [hd.sound, hy] with d hy
  exact ⟨hy.1, d.core_subset_wedge (interior_subset hy.2.1), d.interior_core_not_strip hy.2.1⟩

-- begin internal

/-! ### Canonicity

Replacing a regular part by the canonical one only costs flat errors in the strip.
Indeed the two agree on the part of the cove below the lower graph; from there
estimate along vertical segments (no time variation).
-/

omit [CompleteSpace E] h hw in
private theorem flat_strip (hr : Regular G D I w f) (he : Ev (Matches D I f 0))
    {x : ℋ (X 4)} (hx : Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct)) (b : ℝ) :
    G.Sym ⊤ f x (D.cost x) (w (x 0) * D.ρ x ^ b) := by
  have s := hd.sound
  have c := strip_cove s hx
  have flat : G.Sym ⊤ f x 1 (w (x 0) * (1 * D.ρ x)^⌈b⌉₊) := by
    refine hd.vertical_gain c.wr ?_ ?_ .refl (hd.strip_v hx.wr.wl)
    · intro y e hy
      rw [top_add]
      have t : Ev (y 0 ∈ I) := by evt [e, hx]; rw [e]; exact hx.1
      exact (hr y (t.and hy)).mono (.congr_right .refl (e.mono fun e => congrArg w e))
    · evt [s, hi, hx, he] with d i k e
      exact fun y t => e.thick d i (t.symm ▸ k.1)
  simp only [one_mul] at flat
  refine (flat.cost (cost_widen s hx.wr)).mono (.mul_left (.of_le ?_) _)
  evt [s, hx] with d k
  price +logs only [d.strip_ρ k.2.1 k.2.2]

-- end internal

omit hw [CompleteSpace E] in
/-- Criterion to switch to any proposed regular part: regularity and
agreement below suffice (no need to test tail bounds again). -/
theorem switch {B : ℋ (X 4 → E)} (hr : Regular G D I w B)
    (he : Ev (∀ x : X 4, x 0 ∈ I → x ∈ D.cove D.tail → x ∈ D.punct →
      D.v x ≤ D.lo (D.θ x) → B x = f x)) :
    CoveSplit G D I w b f B := /-impl-/ by
  have s := hd.sound
  have e : Ev (Matches D I f B) := by
    evt [s, he] with d e
    exact fun x t c l p => (e x t c p ((d.core_cove c).mp l)).symm
  refine split_of _ s hr (fun _ hx => h.ucAt s hx) e ?_
  intro x hx
  obtain ⟨a, ha⟩ := h.split
  have v : Regular G D I w (a - B) :=
    fun _ hx => (ha.regular _ hx).sub (hr _ hx)
  have m : Ev (Matches D I (a - B) 0) := by
    evt [e, matches_core ha s] with e j
    exact fun x t c l p => sub_eq_zero.mpr ((j x t c l p).symm.trans (e x t c l p))
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    (ha.pure.band x hx).add (flat_strip hd hi v m hx b)

/-- The canonical regular part indeed qualifies. -/
theorem canonical : CoveSplit G D I w b f (regPart D f) := /-impl-/ by
  apply h.switch hd hi (fun _ hx => h.sym_regPart hd hi hw _ hx.wl)
  obtain ⟨_, t⟩ := hd.sturdy
  evt [t] with d
  exact fun _ _ c p l => regPart_eqOn d f ⟨(d.core_cove c).mpr l, p⟩

end WSmooth

theorem WSmooth.classic {D : Drum} {I : Set ℝ} {w : ℝ → ℝ} {b : ℝ}
    {δ : ℝ} {f : X 4 → E} (h : WSmooth ordinary D I w b f) (hd : D.Sturdy δ)
    (hi : Past I) (hw : Envelope ordinary rate I w) :
    ClassicalWSmooth D I w b f := /-impl-/ by
  exact ⟨⟨regPart D f, h.canonical (.const _ hd) (Ev.all hi) hw⟩, h⟩

end Tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
