module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Sampling in the two chambers

Points and scales at which we work in bounded size coordinates, and model
limits of the reference connection and scale at both ends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
section
namespace Ultra
open scoped Topology

/-! ## Passing to shadows in bounded estimates -/

variable {E : Type*} [NormedAddCommGroup E] {x : Hy E} {a : E}

lemma Near.boundOne_norm (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, -, hc⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, hc.mono fun hc => (abs_of_nonneg (norm_nonneg _)).le.trans hc.le⟩

lemma Near.boundOne {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) : x ≲ 1 :=
  (abs_same _).2.trans h.boundOne_norm

lemma Near.orderOne_iff {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) : x ≐ 1 ↔ a ≠ 0 := by
  constructor
  · rintro hx rfl
    exact near_zero_iff.mp h hx.2
  · exact fun ha => ⟨h.boundOne, not_not.mp fun hn => ha (h.unique (near_zero_iff.mpr hn))⟩

lemma Near.orderOne {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) (ha : a ≠ 0) : x ≐ 1 :=
  h.orderOne_iff.mpr ha

lemma Near.orderOne_norm (h : Near (𝓝 a) x) (ha : a ≠ 0) : ‖x‖ ≐ 1 :=
  h.norm.orderOne (norm_ne_zero_iff.mpr ha)

lemma Bound.shadowOne_norm [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, hc⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (hc.mono fun hc => (le_abs_self _).trans hc)

lemma SameOrder.shadowOne_norm [ProperSpace E] (h : ‖x‖ ≐ 1) : ∃ a, a ≠ 0 ∧ Near (𝓝 a) x := by
  obtain ⟨a, ha⟩ := h.1.shadowOne_norm
  exact ⟨a, norm_ne_zero_iff.mp (ha.norm.orderOne_iff.mp h), ha⟩

lemma Bound.shadowOne {x : Hy ℝ} (h : x ≲ 1) : ∃ a, Near (𝓝 a) x :=
  h.abs.shadowOne_norm

lemma SameOrder.shadowOne {x : Hy ℝ} (h : x ≐ 1) : ∃ a, a ≠ 0 ∧ Near (𝓝 a) x :=
  ((abs_same _).trans h).shadowOne_norm

lemma SameOrder.shadowOne_pos {x : Hy ℝ} (h : x ≐ 1) (hp : Ev (0 < x)) :
    ∃ a, 0 < a ∧ Near (𝓝 a) x := by
  obtain ⟨a, hn, ha⟩ := h.shadowOne
  exact ⟨a, lt_of_le_of_ne ((Near.const 0).le ha (hp.mono fun hx => hx.le)) hn.symm, ha⟩

lemma SameOrder.divOne {x y : Hy ℝ} (h : x ≐ y) (hy : Ev (y ≠ 0)) : x / y ≐ 1 := by
  simp only [div_eq_mul_inv]
  exact (h.mul .rfl).trans (.of_ev_eq (hy.mono fun hy => mul_inv_cancel₀ hy))

lemma SameOrder.rpow_pos {x y : Hy ℝ} (h : x ≐ y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) (q : ℝ) :
    x ^ q ≐ y ^ q := by
  obtain ⟨a, ha, hn⟩ := (h.divOne (hy.mono fun h => h.ne')).shadowOne_pos
    ((hx.and hy).mono fun h => div_pos h.1 h.2)
  have hnear : Near (𝓝 (a ^ q)) ((x / y) ^ q) :=
    hn.map_nhds (continuousAt_id.rpow_const (Or.inl ha.ne'))
  have he := hnear.orderOne (Real.rpow_pos_of_pos ha _).ne'
  have he' := he.mul (SameOrder.refl (y ^ q))
  simp only [one_mul] at he'
  refine SameOrder.trans (.of_ev_eq ?_) he'
  filter_upwards [hx, hy] with _ hx hy
  rw [Real.div_rpow hx.le hy.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']

end Ultra
end

namespace NP

open Cartan Ultra Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-- A sample is in one of two coordinate systems, with scale `d`. So
`y = d • x` is the point in that system and `F y` is the point in
the main chart. `q` will be the weight used in estimates at the two
ends. The vertex itself is excluded. -/
structure Sample (r : Rig) (q : ℝ) (d : Hy ℝ) (F : V 4 → V 4) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < d)
  unit : ‖x‖ ≐ 1
  cases :
    (d ≺ 1 ∧ F = id ∧ q = 3.8) ∨
    (d ≺ 1 ∧ F = r.YZ ∧ Ev (x ∈ r.zonePlus) ∧ q = 0.8 ∧ gap x ≐ 1) ∨
    (d ≐ 1 ∧ F = id ∧ ∃ z ∈ r.S, Near (𝓝 z) (d • x))

namespace Rig

/-- Constant flat model at the vertex or spatial end. -/
def model (r : Rig) (q : ℝ) : Fiber :=
  if q = 3.8 then decode 1 (scaleW 0 (encode 1 (r.A0 0))) else r.flat

/-- Coefficient of model quadratic vacuum scale. -/
def coeff (r : Rig) (q : ℝ) : ℝ :=
  if q = 3.8 then -(r.I0 0 1) else 1

def quad (r : Rig) (q : ℝ) (x : V 4) : ℝ := r.coeff q * bil (eta 4) x x / 2

def modelI (r : Rig) (q : ℝ) (x : V 4) : V 6 :=
  tx (r.quad q x) (tx (-(r.coeff q)) (r.coeff q • (coframe (r.model q) *ᵥ x)))

end Rig

variable {r : Rig} {q : ℝ} {d : Hy ℝ} {F : V 4 → V 4} {x : Hy (V 4)}

/-- Rig estimates as used in the News proof. -/
class SampleAPI : Prop where
  model : ∀ {r : Rig}, r.Good → ∀ q,
    Cartan.Good (r.model q) ∧ metric (r.model q) = eta 4 ∧
    (∀ h : ℝ, 0 < h → boostA h (r.model q) = r.model q) ∧
    r.coeff q ≠ 0

  bounds : ∀ {r : Rig}, r.Good → ∀ {q} {d : Hy ℝ} {F} {x : Hy (V 4)}, Sample r q d F x →
    AllJetAt .base 1 (fun y => boostA d (pullback r.A0 F (d • y))) x ∧
    AllJetAt .base 1 (fun y => boostI d (r.I0 (F (d • y)))) x ∧
    AllJetAt .base 1 (fun y => r.Ω0 (F (d • y)) / d ^ 2) x ∧
    (metric (boostA d (pullback r.A0 F (d • x)))).det ≐ 1

  ends : ∀ {r : Rig}, r.Good → ∀ {q} {d : Hy ℝ} {F} {x : Hy (V 4)}, Sample r q d F x → d ≺ 1 →
    AllJetAt .base (d ^ (0.8 : ℝ))
      (fun y => boostA d (pullback r.A0 F (d • y)) - r.model q) x ∧
    AllJetAt .base (d ^ (0.8 : ℝ))
      (fun y => boostI d (r.I0 (F (d • y))) - r.modelI q y) x ∧
    AllJetAt .base (d ^ (0.8 : ℝ))
      (fun y => r.Ω0 (F (d • y)) / d ^ 2 - r.quad q y) x

namespace Sample

lemma bound (h : Sample r q d F x) : d ≲ 1 := by
  rcases h.cases with h | h | h <;> exact h.1.bound

lemma exponent_pos (h : Sample r q d F x) (hd : d ≺ 1) : 0 < q := by
  rcases h.cases with h | h | h
  · rw [h.2.2]; norm_num
  · rw [h.2.2.2.1]; norm_num
  · exact (hd h.1.2).elim

lemma rpow_bound (h : Sample r q d F x) : d ^ q ≲ 1 := by
  by_cases hd : d ≺ 1
  · exact ((near_zero_iff.mpr hd).map_nhds
      (continuousAt_id.rpow_const (Or.inr (h.exponent_pos hd).le))).boundOne
  · obtain ⟨a, ha, he⟩ := SameOrder.shadowOne ⟨h.bound, not_not.mp hd⟩
    exact (he.map_nhds (continuousAt_id.rpow_const (Or.inl ha))).boundOne

lemma near_vertex (hd : d ≺ 1) (hx : ‖x‖ ≲ 1) : Near (𝓝 0) (d • x) := by
  obtain ⟨a, ha⟩ := hx.shadowOne_norm
  simpa only [zero_smul] using (near_zero_iff.mpr hd).smul ha

lemma near_end (hd : d ≺ 1) (hx : ‖x‖ ≲ 1) :
    Near (𝓝 topTime) (late (d • x)) := by
  have ht := (near_vertex hd hx).map_nhds continuous_late.continuousAt
  simpa [late, gap] using ht

lemma early (h : Sample r q d F x) (he : Near (𝓝 0) (F (d • x))) :
    d ≺ 1 ∧ F = id ∧ q = 3.8 := by
  rcases h.cases with he' | ⟨hd, rfl, _⟩ | ⟨hd, rfl, _⟩
  · exact he'
  · have ht : Near (𝓝 0) (late (d • x)) := he.apply 0
    exact absurd (ht.unique (near_end hd h.unit.1)) (by norm_num [topTime])
  · obtain ⟨a, ha, ha'⟩ := hd.shadowOne
    obtain ⟨b, hb, hb'⟩ := h.unit.shadowOne_norm
    exact (smul_ne_zero ha hb ((ha'.smul hb').unique he)).elim

lemma ne_zero (h : Sample r q d F x) : Ev (F (d • x) ≠ 0) := by
  rw [ev_not]
  intro hz
  have hn : Near (𝓝 0) (F (d • x)) := (Near.const _).congr (hz.mono fun h' => h'.symm)
  obtain ⟨_, rfl, _⟩ := h.early hn
  have hx : Ev (‖x‖ ≠ 0) := h.unit.2.nz (.of_forall one_ne_zero)
  refine ev_not.mp ?_ hz
  filter_upwards [hx, h.pos] with _ hx hd
  exact smul_ne_zero hd.ne' (norm_ne_zero_iff.mp hx)

lemma buffer (hr : r.Good) (hp : Ev (0 < d)) (hd : d ≺ 1) (hx : ‖x‖ ≲ 1)
    (hz : Ev (x ∈ r.zonePlus)) :
    Ev (d • x ∈ r.buffer) := by
  have hcap : gap 0 < r.cap + r.κ := by simpa [gap] using add_pos hr.cap_pos hr.κ_pos
  have hnear := (near_vertex hd hx).map_nhds continuous_gap.continuousAt
  filter_upwards [hp, hz, hnear.ev_lt (Near.const _) hcap] with _ hp hz hcap
  refine ⟨?_, hcap⟩
  rw [Rig.zonePlus, Set.mem_ofPred, sp_smul, rad_smul, abs_of_pos hp, Pi.smul_apply,
    smul_eq_mul, mul_left_comm (-(1 + r.κ)), mul_left_comm (r.a + r.κ)]
  exact ⟨mul_pos hp hz.1, mul_lt_mul_of_pos_left hz.2.1 hp, mul_lt_mul_of_pos_left hz.2.2 hp⟩

lemma mem (h : Sample r q d F x) (hr : r.Good) : Ev (F (d • x) ∈ r.S) := by
  rcases h.cases with ⟨hd, rfl, _⟩ | ⟨hd, rfl, hz, _⟩ | ⟨_, rfl, z, hz, hn⟩
  · exact (near_vertex hd h.unit.1).open hr.isOpen
      (hr.sub (hr.lower (by simp [scri, topTime])))
  · exact (buffer hr h.pos hd h.unit.1 hz).mono (fun hb => hr.maps_YZ hb)
  · exact hn.open hr.isOpen hz

lemma local_chart (h : Sample r q d F x) (hr : r.Good) :
    Ev (∀ᶠ y in 𝓝 (d • x), ContDiffAt ℝ ∞ F y ∧ (jacmat F y).det ≠ 0) := by
  have hid (y : V 4) : ContDiffAt ℝ ∞ id y ∧ (jacmat id y).det ≠ 0 :=
    ⟨contDiffAt_id, by simp [jacmat_id]⟩
  rcases h.cases with ⟨_, rfl, _⟩ | ⟨hd, rfl, hz, _⟩ | ⟨_, rfl, _⟩
  · exact .of_forall (.of_forall hid)
  · filter_upwards [buffer hr h.pos hd h.unit.1 hz] with _ hb
    filter_upwards [r.isOpen_buffer.mem_nhds hb] with y hy
    exact ⟨hr.cd_YZ y hy, hr.det_YZ y hy⟩
  · exact .of_forall (.of_forall hid)

end Sample
end NP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
