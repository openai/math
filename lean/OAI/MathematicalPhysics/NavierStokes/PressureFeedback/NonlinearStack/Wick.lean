module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Ribbons of apertures

Paper III (slot geometry).
An aperture layout for a slot at a label and prior angular position
either allows no dependence on the current angles, or allows dependence
through one specific mode. In the latter case say the wick is lit.
Encode this choice with a *ribbon mask* and a mode selector.
This is the choice the slot gate enforces: other, additional masking
may apply to the actual launch.

The geometry costs here are elementary; notably **no bound** is needed
on the mode index to keep gates wide. Indeed the selected mode has
integral entries where lit.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale] {I : Type} {J : ℕ}

/-- An aperture layout in one slot. Designates a pivot index `tick`,
a mask `χ`, and a mode selector (an extension off the lit region). -/
structure Wick (I : Type) where
  tick : I
  χ : Banner.Z I → 𝓡
  mode : Banner.Z I → I → 𝓡

namespace Wick

variable (r : Wick I) (b : Banner I J) (i : Slot J)

def lit (z : Banner.Z I) : Prop := ‖r.χ z‖ = 1

variable [Fintype I]

def allow (z : Banner.Z I) (a : I → 𝓡) : Prop :=
  r.lit z → r.mode z ⬝ᵥ a = 0

/-- Gate of this slot. -/
def gate (slot : I → Slot J) (i : Slot J) (a : I → 𝓡) : Set (Banner.Z I) :=
  {z | (∀ k, slot k ≠ i → a k = 0) ∧ r.allow z a}

/-- Gate declaration. -/
def Uses : Prop := b.gate i = r.gate b.slot i

variable [DecidableEq I]

/-- Quality of a wick, intrinsic to the workspace/slotting
and rates. No assumptions on the gates themselves here. -/
structure Good : Prop where
  tick : b.slot r.tick = i
  mask : b.Nice r.χ
  bound : ∀ z ∈ b.S, ‖r.χ z‖ ≤ 1
  early : b.Early i.castSucc r.χ
  reg : RegularOn r.mode b.S
  earlier (k) : b.Early i.castSucc (fun z => r.mode z k)
  integer : ∀ z ∈ b.S, r.lit z → ∀ k, r.mode z k ∈ cInt
  slot : ∀ z ∈ b.S, r.lit z → ∀ k, b.slot k ≠ i → r.mode z k = 0
  one : ∀ z ∈ b.S, r.lit z → r.mode z r.tick = 1

/-- Wick in service. -/
structure SetUp : Prop extends r.Good b i where
  uses : r.Uses b i

/-- Single-slot gate conditions of Banner.OK. -/
structure Laws (b : Banner I J) (i : Slot J) : Prop where
  shift {a x θ} : x ∈ b.W → (x, θ) ∈ b.gate i a → ∀ k, b.slot k ≠ i → a k = 0
  gate (a) : IsOpen (b.gate i a ∩ b.S)
  cylinder {a x θ θ'} : x ∈ b.W → (x, θ) ∈ b.gate i a →
    (∀ k, b.slot k < i → θ' k = θ k) → (x, θ') ∈ b.gate i a

/-- Gate conditions on all slots. -/
def Covers (b : Banner I J) : Prop := ∀ i, ∃ r : Wick I, r.SetUp b i

variable {r b i}

omit [DecidableEq I] in
lemma Uses.mem (h : r.Uses b i) {a z} :
    z ∈ b.gate i a ↔ (∀ k, b.slot k ≠ i → a k = 0) ∧ r.allow z a := by
  rw [h]
  rfl

end Wick

/-! ## The petite widths -/

namespace Banner

/-- Radius at banner spatial widths. -/
lemma xdirs_le {B : Banner I J} {s : ℝ} (hs : 0 < s)
    (hb : ∀ i, s ≤ ‖B.dx i‖) {v : AsymptoticVector3} (hv : v ∈ B.xdirs) :
    ‖v‖ ≤ s⁻¹ := by
  rw [← one_div]
  exact (dx_lower hs hb _).trans (div_le_div_of_nonneg_right hv hs.le)

/-- Spatial thickness condition, usable before gate laws. -/
def Thick (b : Banner I J) : Prop :=
  ∀ ⦃x y⦄, x ∈ b.W → ‖b.dx * y‖ < 1 → x+y ∈ b.W

variable [Fintype I] {b : Banner I J}

namespace Thick

variable (h : b.Thick)
include h

theorem add {z v} (hz : z ∈ b.S) (hv : ‖b.cap v‖ < 1) : z + v ∈ b.S :=
  ⟨h hz.1 ((le_max_left _ _).trans_lt hv), trivial⟩

private theorem region₀ : JetThick b.S b.dirs := by
  intro z hz v hv t ht
  apply h.add hz
  rw [b.cap_linear.map_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ht

theorem region : DiscRegion 𝓡 b.S b.dirs := by
  refine ⟨?_, fun _ _ hz hv _ ht => h.region₀ _ hz _ hv _ ht⟩
  have : Continuous b.cap := by unfold cap; fun_prop
  exact mem_of_superset ((isOpen_lt this.norm (continuous_const (y := 1))).mem_nhds
    (by simp [cap])) (fun v hv => show ‖b.cap v‖ ≤ 1 from le_of_lt hv)

theorem open_S : IsOpen b.S := h.region₀.isOpen h.region.1

omit h in
private theorem cap_step {v} (hv : ‖b.cap v‖ < 1) {t : 𝓡} (ht : t ∈ Icc 0 1) :
    ‖b.cap (t • v)‖ < 1 := by
  rw [b.cap_linear.map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le ht)).trans_lt hv

theorem seg {z v} (hz : z ∈ b.S) (hv : ‖b.cap v‖ < 1) (t : 𝓡) (ht : t ∈ Icc (0 : 𝓡) 1) :
    z+t • v ∈ b.S :=
  h.add hz (cap_step hv ht)

variable [DecidableEq I]

theorem jet {f A} (hf : b.Nice f) (ha : ∀ z ∈ b.S, ‖f z‖ ≤ A) :
    ∀ z ∈ b.S, JetBound b.dirs f z A :=
  let ⟨_, hj⟩ := hf.jet
  hf.reg.interp h.open_S subset_rfl h.region₀.step hj ha

/-- Small changes for bounded symbols on static petite widths. -/
theorem tiny {f} (hf : b.Nice f) (ha : ∀ z ∈ b.S, ‖f z‖ ≤ 1)
    {z v} (hz : z ∈ b.S) (hv : ‖b.cap v‖ < 1) :
    ‖f (z+v) - f z‖ < 1 := by
  obtain ⟨s, hs, hu⟩ := exists_between hv
  have sp := (norm_nonneg _).trans_lt hs
  obtain ⟨c, cn⟩ := exists_norm_col_eq (inv_pos.mpr sp)
  have cp : c ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
  refine lt_of_le_of_lt (hf.reg.step h.open_S (h.seg hz hv) ?_) hu
  intro t ht
  have hy := h.seg hz hv t ht
  have hc : c • v ∈ b.dirs := by
    show ‖_‖ ≤ 1
    rw [b.cap_linear.map_smul, norm_smul, cn, inv_mul_le_iff₀ sp, mul_one]
    exact hs.le
  simpa only [cn, one_div, inv_inv] using ((h.jet hf ha _ hy).dirDerivWithin_of_smul_mem cp hc).norm

end Thick
end Banner

/-! ## The selector is discrete -/

namespace Wick

variable [Fintype I] [DecidableEq I]
variable {r : Wick I} {b : Banner I J} {i : Slot J}

omit [DecidableEq I] [Fintype I] in
private theorem lit_iff {z y} (h : ‖r.χ y - r.χ z‖ < 1) :
    r.lit y ↔ r.lit z := by
  unfold lit
  refine ⟨fun hy => ?_, fun hz => (um_eq_of_near (h.trans_eq hz.symm)).trans hz⟩
  rw [norm_sub_rev] at h
  exact (um_eq_of_near (h.trans_eq hy.symm)).trans hy

private def Same (r : Wick I) (z y : Banner.Z I) :=
  (r.lit z ↔ r.lit y) ∧ (r.lit z → r.mode z = r.mode y)

variable (g : r.Good b i)
include g

private theorem same_near (o : IsOpen b.S) {z} (hz : z ∈ b.S) :
    ∀ᶠ y in 𝓝 z, y ∈ b.S ∧ Same r z y := by
  have h := o.mem_nhds hz
  filter_upwards [h, (g.mask.reg.continuousOn.continuousAt h)
    (Metric.ball_mem_nhds _ one_pos), (g.reg.continuousOn.continuousAt h)
    (Metric.ball_mem_nhds _ one_pos)] with y hy hc hm
  have e : ‖r.χ y - r.χ z‖ < 1 := by rwa [← dist_eq_norm]
  have d : ‖r.mode z - r.mode y‖ < 1 := by rwa [norm_sub_rev, ← dist_eq_norm]
  exact ⟨hy, (lit_iff e).symm, fun l => funext fun k =>
    cInt_eq (g.integer z hz l k) (g.integer y hy ((lit_iff e).mpr l) k)
      (col_abs_lt zero_le_one (by simpa using (pi_norm_lt_iff one_pos).mp d k))⟩

/-- Local constancy → width-scale constancy. Move along a segment:
the mask cannot switch the light off; hence the selector has zero derivative. -/
private theorem same_width (h : b.Thick) {z v} (hz : z ∈ b.S)
    (hv : ‖b.cap v‖ < 1) : Same r z (z+v) := by
  have e {u} (hu : ‖b.cap u‖ < 1) : r.lit z ↔ r.lit (z+u) :=
    (lit_iff (h.tiny g.mask g.bound hz hu)).symm
  refine ⟨e hv, fun l => (sub_eq_zero.mp (norm_le_zero_iff.mp ?_)).symm⟩
  refine g.reg.step h.open_S (h.seg hz hv) ?_
  intro t ht
  have ly : r.lit (z+t • v) := (e (Banner.Thick.cap_step hv ht)).mp l
  have heq : r.mode =ᶠ[𝓝 (z+t • v)] fun _ => r.mode (z+t • v) :=
    (same_near g h.open_S (h.seg hz hv _ ht)).mono fun _ hy => (hy.2.2 ly).symm
  rw [dirDerivWithin, heq.filter_mono nhdsWithin_le_nhds |>.fderivWithin_eq rfl]
  simp

private theorem same_early {x θ θ'} (hx : x ∈ b.W)
    (he : ∀ k, b.slot k < i → θ k = θ' k) :
    Same r (x, θ) (x, θ') :=
  ⟨by unfold lit; rw [g.early x hx θ θ' he],
   fun _ => funext fun k => g.earlier k x hx _ _ he⟩

private theorem stable (h : b.Thick) {x θ y θ'} (hx : x ∈ b.W)
    (hy : ‖b.dx * (y-x)‖ < 1)
    (ha : ∀ k, b.slot k < i → ‖b.da k * (θ' k - θ k)‖ < 1) :
    Same r (x, θ) (y, θ') := by
  let ψ k := if b.slot k < i then θ k else θ' k
  have s := same_early g (θ := θ) (θ' := ψ) hx (fun k hk => by simp [ψ, hk])
  have d : ‖b.da * (θ' - ψ)‖ < 1 := by
    refine (pi_norm_lt_iff one_pos).mpr (fun k => ?_)
    by_cases hk : b.slot k < i
    · simpa [ψ, hk] using ha k hk
    · simp [ψ, hk]
  have t := same_width g h (z := (x, ψ)) (v := (y, θ') - (x, ψ)) ⟨hx, trivial⟩ (max_lt hy d)
  rw [add_sub_cancel] at t
  exact ⟨s.1.trans t.1, fun l => (s.2 l).trans (t.2 (s.1.mp l))⟩

omit g
variable (h : r.SetUp b i)
include h

/-! ## Conclusions -/

private theorem transfer {z y} (s : Same r z y) {a} (hz : z ∈ b.gate i a) :
    y ∈ b.gate i a := by
  obtain ⟨hg, ha⟩ := h.uses.mem.mp hz
  refine h.uses.mem.mpr ⟨hg, fun l => ?_⟩
  rw [← s.2 (s.1.mpr l)]
  exact ha (s.1.mpr l)

private theorem kill {x θ m} (hm : LayerMatching.Licensed b i m x θ)
    (a : I → 𝓡) (ha : ∀ k, b.slot k ≠ i → a k = 0)
    (hn : r.allow (x, θ) a) :
    m ⬝ᵥ a = 0 := by
  by_contra ne
  let c := (1/2 : 𝓡) / (m ⬝ᵥ a)
  have he : (x, θ) ∈ b.gate i (c • a) :=
    h.uses.mem.mpr ⟨fun k hk => by simp [ha k hk], fun l => by
      rw [dotProduct_smul, hn l, smul_zero]⟩
  have hu := hm _ he
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at hu
  exact (by norm_num : (1 : 𝓡) / 2 ≠ 0) (cInt_eq_zero hu (by norm_num))

/-- Clock check: nonzero licensed current-slot modes are visible at the pivot.
Indeed the available shifts include `e_k - mode_k e_tick` for each current k,
and all multiples; so a licensed mode is determined by its pivot value. -/
theorem SetUp.license {x θ m} (hx : x ∈ b.W) (hm : LayerMatching.Licensed b i m x θ)
    (ha : ∀ k, b.slot k ≠ i → m k = 0) (nz : m ≠ 0) :
    m r.tick ≠ 0 := by
  intro n
  refine nz (funext fun k => ?_)
  by_cases hk : b.slot k = i
  · have hz : (x, θ) ∈ b.S := ⟨hx, trivial⟩
    have := kill h hm ((Pi.single k 1 : I → 𝓡) - r.mode (x, θ) k • (Pi.single r.tick 1 : I → 𝓡))
      (fun j hj => by
        have hjk : j ≠ k := by rintro rfl; exact hj hk
        have hjt : j ≠ r.tick := by rintro rfl; exact hj h.tick
        simp [hjk, hjt])
      (fun l => by simp [dotProduct_sub, dotProduct_smul, h.one _ hz l])
    simpa [dotProduct_sub, dotProduct_smul, n] using this
  · exact ha k hk

theorem SetUp.laws (op : IsOpen b.W) : Laws b i where
  shift := fun _ ha => (h.uses.mem.mp ha).1
  gate := fun _ => isOpen_iff_mem_nhds.mpr fun _ hz =>
    (same_near h.toGood (op.prod isOpen_univ) hz.2).mono fun _ hy =>
      ⟨transfer h hy.2 hz.1, hy.1⟩
  cylinder := fun hx ha he =>
    transfer h (same_early h.toGood hx (fun k hk => (he k hk).symm)) ha

/-- The wick is lit iff nontrivial restrictions on current-slot shifts. -/
theorem SetUp.active {z} (hz : z ∈ b.S) :
    (∃ a, (∀ k, b.slot k ≠ i → a k = 0) ∧ z ∉ b.gate i a) ↔ r.lit z := by
  constructor
  · rintro ⟨a, ha, hn⟩
    by_contra nl
    exact hn (h.uses.mem.mpr ⟨ha, fun l => (nl l).elim⟩)
  · intro l
    refine ⟨Pi.single r.tick 1, fun k hk => Pi.single_eq_of_ne
      (fun (e : k = r.tick) => hk (e ▸ h.tick)) _, fun hd => ?_⟩
    simpa [h.one _ hz l] using (h.uses.mem.mp hd).2 l

omit h

theorem Covers.gates (hc : Covers b) (o : IsOpen b.W) : b.Gates :=
  have f (i : Slot J) : Laws b i := let ⟨_, h⟩ := hc i; h.laws o
  ⟨(f _).shift, fun i => (f i).gate, (f _).cylinder⟩

theorem Covers.stable {ρ : ℝ} (hc : Covers b) (ok : b.OK)
    (hx : ‖b.dx‖ * ρ < 1) (ha : ‖b.da‖ * ρ < 1) : b.Stable ρ := by
  intro x y θ θ' i a hz hg hy ht
  obtain ⟨r, h⟩ := hc i
  refine transfer h (Wick.stable h.toGood (@ok.w_add) hz ?_ ?_) hg
  · exact (norm_mul_le ..).trans_lt
      ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt hx)
  · intro k hk
    rw [norm_mul]
    exact (mul_le_mul (norm_le_pi_norm _ k) (ht k hk) (norm_nonneg _) (norm_nonneg _)).trans_lt ha

end Wick
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
