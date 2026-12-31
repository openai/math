module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
# Beam jacket

We put a single `Next.Beam` jacket over a fleet of rays, continuing it to
the expansion annulus. In I it cuts out the lanes and its phase agrees
there (through size 13). In E we use only its eikonal, ray invariant
and age function to propagate out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open Next Bichar World Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise

def trim (v : ℝ) : ℝ :=
  v + Real.smoothTransition (v - 13) * (14 - v)

def amp (v : ℝ) : ℝ :=
  1 - Real.smoothTransition (v - 13)

/-- Read a beam on the other side. -/
def swap (j : Beam) : Beam :=
  ⟨j.ρ ∘ switch, j.φ ∘ switch, j.age ∘ switch⟩

/-- Capture the aperture of a fleet. No age needed here. -/
structure Wears {n : ℕ} (f : Fleet n) (j : Beam) : Prop where
  lane {x} (h : x ∈ f.lanes) :
    j.ρ x = trim (f.size (f.label x)) ∧ j.φ x = amp (f.size (f.label x)) * f.phase x
  bare {x} (h : x ∈ f.field) (hn : x ∉ f.lanes) :
    j.ρ x = 14 ∧ j.φ x = 0

/-- Beam conditions at a point, for a metric. The eikonal and lock
(at low values of the aperture function) allow transport of narrow
wave-packets, using the flight time to see that no through-packet ray
can linger in a compact, periodic zone where these conditions hold. -/
structure At (j : Beam) (g : Met) (m : ℕ) (x : V 4) : Prop where
  cd_ρ : ContDiffAt ℝ m j.ρ x
  cd_φ : ContDiffAt ℝ m j.φ x
  cd_age : ContDiffAt ℝ m j.age x
  nonneg : 0 ≤ j.ρ x
  wav : j.ρ x < 13 → Wav (g x) (grad j.φ x)
  invariant : j.ρ x < 13 → fderiv ℝ j.ρ x (-((g x)⁻¹ *ᵥ grad j.φ x)) = 0
  duration : j.ρ x < 13 → 0 < fderiv ℝ j.age x (-((g x)⁻¹ *ᵥ grad j.φ x))

structure BeamPer (j : Beam) (P : ℝ) : Prop where
  per_ρ : Function.Periodic j.ρ (tx P 0)
  per_φ : Function.Periodic j.φ (tx P 0)
  per_age : Function.Periodic j.age (tx P 0)

/-- The jacket extends to an annulus in expansion chamber E, with
*exact* switch compatibility for all three functions. -/
structure Jacket {n : ℕ} (f : Fleet n) (j : Beam) (m : ℕ) (red : Set (V 4))
    (e : Met) (R : ℝ) : Prop extends Wears f j, BeamPer j f.P where
  west {x} : x ∈ f.field → x ∈ f.exterior → x ∉ red → At j f.g m x
  east {x : V 4} : rad (sp x) ∈ Icc 0.114 R → At (swap j) e m x
  bounded {x : V 4} : rad (sp x) ∈ Icc 0.114 R →
    (swap j).ρ x < 13 → ((swap j).φ x)^2 ≤ f.width ^ 2 * (swap j).ρ x

/-! ### Trim -/

variable {v c : ℝ}

lemma trim_small (h : v ≤ 13) : trim v = v := by
  rw [trim, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, add_zero]

lemma trim_large (h : 14 ≤ v) : trim v = 14 := by
  rw [trim, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

lemma amp_small (h : v ≤ 13) : amp v = 1 := by
  rw [amp, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), sub_zero]

lemma amp_large (h : 14 ≤ v) : amp v = 0 := by
  rw [amp, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma trim_ge : min v 14 ≤ trim v := by
  rcases le_total 14 v with hv | hv
  · rw [trim_large hv]
    exact min_le_right ..
  exact (min_le_left ..).trans (le_add_of_nonneg_right
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hv)))

lemma trim_le (h : c ≤ 13) : trim v ≤ c ↔ v ≤ c := by
  refine ⟨fun hv => ?_, fun hv => (trim_small (hv.trans h)).le.trans hv⟩
  exact (min_le_iff.mp (trim_ge.trans hv)).resolve_right
    (not_le.mpr (h.trans_lt (by norm_num)))

lemma trim_lt (h : c ≤ 13) : trim v < c ↔ v < c := by
  refine ⟨fun hv => ?_, fun hv => (trim_small (hv.le.trans h)).trans_lt hv⟩
  rwa [trim_small (((trim_le h).mp hv.le).trans h)] at hv

lemma cd_trim {m : ℕ∞} : ContDiff ℝ m trim :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

lemma cd_amp {m : ℕ∞} : ContDiff ℝ m amp :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-! ### Wearing -/

namespace Wears

variable {n : ℕ} {f : Fleet n} {j : Beam} {x : V 4} (W : Wears f j)
include W

lemma le (hx : x ∈ f.field) (hc : c ≤ 13) :
    j.ρ x ≤ c ↔ x ∈ f.lanes ∧ f.size (f.label x) ≤ c := by
  by_cases hl : x ∈ f.lanes
  · rw [(W.lane hl).1, trim_le hc, and_iff_right hl]
  · rw [(W.bare hx hl).1]
    exact iff_of_false (not_le.mpr (hc.trans_lt (by norm_num))) (fun h => hl h.1)

lemma lt (hx : x ∈ f.field) (hc : c ≤ 13) :
    j.ρ x < c ↔ x ∈ f.lanes ∧ f.size (f.label x) < c := by
  by_cases hl : x ∈ f.lanes
  · rw [(W.lane hl).1, trim_lt hc, and_iff_right hl]
  · rw [(W.bare hx hl).1]
    exact iff_of_false (not_lt.mpr (hc.trans (by norm_num))) (fun h => hl h.1)

lemma low (hl : x ∈ f.lanes) (hs : f.size (f.label x) ≤ 13) :
    j.ρ x = f.size (f.label x) ∧ j.φ x = f.phase x := by
  rw [(W.lane hl).1, (W.lane hl).2, trim_small hs, amp_small hs, one_mul]
  exact ⟨rfl, rfl⟩

lemma clear (hx : x ∈ f.field) (hs : j.ρ x ≤ 13) :
    x ∈ f.lanes ∧ j.ρ x = f.size (f.label x) ∧ j.φ x = f.phase x := by
  obtain ⟨hl, h⟩ := (W.le hx le_rfl).mp hs
  exact ⟨hl, W.low hl h⟩

lemma high (hx : x ∈ f.field) (hs : x ∈ f.lanes → 14 ≤ f.size (f.label x)) :
    j.ρ x = 14 ∧ j.φ x = 0 := by
  by_cases hl : x ∈ f.lanes
  · rw [(W.lane hl).1, (W.lane hl).2, trim_large (hs hl), amp_large (hs hl), zero_mul]
    exact ⟨rfl, rfl⟩
  · exact W.bare hx hl

lemma off (G : f.Geometry) (hx : x ∈ f.field) (hf : f.LocFinite x)
    (he : x ∈ f.exterior) (hn : x ∉ f.lanes) :
    ∀ᶠ y in 𝓝 x, j.ρ y = 14 ∧ j.φ y = 0 := by
  filter_upwards [G.field_open.mem_nhds hx, G.off_ext hx hf he hn (c := 14) (by norm_num)]
    with y hy h
  exact W.high hy fun h' => (h h').le

lemma cd_lane {m : ℕ∞} (G : f.Geometry) (hl : x ∈ f.lanes)
    (h : ContDiffAt ℝ m f.label x) :
    ContDiffAt ℝ m j.ρ x ∧ ContDiffAt ℝ m j.φ x := by
  have near : ∀ᶠ x in 𝓝 x, x ∈ f.lanes := G.lanes_open.mem_nhds hl
  have size := f.cd_size.contDiffAt.comp x h
  exact ⟨(cd_trim.contDiffAt.comp x size).congr_of_eventuallyEq
      (near.mono fun _ hl => (W.lane hl).1),
    ((cd_amp.contDiffAt.comp x size).mul h.fst).congr_of_eventuallyEq
      (near.mono fun _ hl => (W.lane hl).2)⟩

lemma cd {m : ℕ∞} (G : f.Geometry) (hx : x ∈ f.field) (hf : f.LocFinite x)
    (he : x ∈ f.exterior) (h : x ∈ f.lanes → ContDiffAt ℝ m f.label x) :
    ContDiffAt ℝ m j.ρ x ∧ ContDiffAt ℝ m j.φ x := by
  by_cases hl : x ∈ f.lanes
  · exact W.cd_lane G hl (h hl)
  have h' := W.off G hx hf he hl
  exact ⟨contDiffAt_const.congr_of_eventuallyEq (h'.mono fun _ h => h.1),
    contDiffAt_const.congr_of_eventuallyEq (h'.mono fun _ h => h.2)⟩

lemma cd_core {D} (G : f.Core D) (hx : x ∈ D) (he : x ∈ f.exterior) :
    ContDiffAt ℝ ∞ j.ρ x ∧ ContDiffAt ℝ ∞ j.φ x :=
  W.cd G.toGeometry (G.subset (subset_closure hx)) (G.finite hx) he fun hl => G.smoothD.label hl hx

end Wears

/-! ### Beam criteria -/

variable {j : Beam} {P : ℝ}

lemma swap_swap (j : Beam) : swap (swap j) = j := by
  have h (f : Scalar) : (f ∘ switch) ∘ switch = f := funext fun x => by simp
  unfold swap
  simp only [h]

lemma BeamPer.east (h : BeamPer j P) : BeamPer (swap j) P := by
  have pull {f : Scalar} (hf : Function.Periodic f (tx P 0)) :
      Function.Periodic (f ∘ switch) (tx P 0) := fun x => by
    simp only [Function.comp_apply, switch_add (sp_tx ..), hf.sub_eq]
  exact ⟨pull h.per_ρ, pull h.per_φ, pull h.per_age⟩

lemma At.optical {g a : Met} {x : V 4} {m : ℕ}
    (h : At j g m x) (hρ : j.ρ x < 13)
    (ha : ∃ s : ℝ, s ≠ 0 ∧ a x = s • (g x)⁻¹) :
    j.Optical a x := by
  obtain ⟨s, hs, eq⟩ := ha
  have k := h.wav hρ
  let v := -((g x)⁻¹ *ᵥ grad j.φ x)
  have hv : 0 < v 0 := neg_pos.mpr k.neg
  have ev : j.vec a x = (-s) • v := by
    rw [Beam.vec, eq, Matrix.smul_mulVec]
    exact (neg_smul_neg _ _).symm
  constructor
  · rw [show WJ.symb (a x) (grad j.φ x) = bil (a x) (grad j.φ x) (grad j.φ x) by
      simp [WJ.symb, WJ.boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum,
        mul_left_comm]]
    rw [eq, bil, Matrix.smul_mulVec, dotProduct_smul, ← bil, k.null, smul_zero]
  · have e : fderiv ℝ j.ρ x v = 0 := h.invariant hρ
    rw [ev, map_smul, e, smul_zero]
  · rw [ev, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_mul_mul_comm, neg_mul_neg]
    exact mul_pos (mul_self_pos.mpr hs) (mul_pos hv (h.duration hρ))

lemma BeamPer.valid {g a : Met} {m q : ℕ} {A : Set Sp}
    (h : BeamPer j P) (hq : q ≤ m)
    (at' : ∀ x ∈ closure A, At j g m x)
    (ha : ∀ x ∈ closure A, ∃ s : ℝ, s ≠ 0 ∧ a x = s • (g x)⁻¹) :
    j.Valid A a P q := by
  have le : (q : ℕ∞ω) ≤ m := by exact_mod_cast hq
  exact ⟨h.per_ρ, h.per_φ, h.per_age,
    fun x hx => (at' x hx).cd_ρ.of_le le,
    fun x hx => (at' x hx).cd_φ.of_le le,
    fun x hx => (at' x hx).cd_age.of_le le,
    fun x hx hl => (at' x hx).optical (hl.trans (by norm_num)) (ha x hx)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray
