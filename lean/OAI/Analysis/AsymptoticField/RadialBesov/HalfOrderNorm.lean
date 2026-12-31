module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2
public import OAI.Analysis.AsymptoticField.CIWidth
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Representatives


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace RadialBesov

open Set Filter
open scoped Topology FastCol

section

variable [Scale] {X : Type}

/-- A regularized difference quotient in two copies of the radial variable. -/
def bDiff (h : 𝓡) (f : X × 𝓡 → 𝓒) (p : X × 𝓡 × 𝓡) : 𝓒 :=
  let y := p.2.1
  let s := p.2.2
  (((h + |y - s|)⁻¹ : 𝓡) : 𝓒) * (f (p.1, y) - f (p.1, s))

/-- Integrate the last variable from the left endpoint to a variable point. -/
def CIvl.primitive (I : CIvl) (f : X × 𝓡 → 𝓒) (p : X × 𝓡) : 𝓒 :=
  intervalIntegral I.lo p.2 (fun y => f (p.1, y))

variable {X₀ : ℕ → Type} [Model X X₀]

/-- Radial positive half-order bound: L² of function and difference quotients. -/
structure BPlus (μ : CMeasure X) (I : CIvl) (f : X × 𝓡 → 𝓒) (A : ℝ) : Prop where
  ni : NearlyInternalOn f (μ.base ×ˢ I.set)
  l2 : (μ.prod I.vol).l2 f ≤ A
  diff (h : 𝓡) (hh : 0 < h) : (μ.prod (I.vol.prod I.vol)).l2 (bDiff h f) ≤ A

/-- Radial negative half-order bound: primitive satisfies positive bound. -/
structure BMinus (μ : CMeasure X) (I : CIvl) (f : X × 𝓡 → 𝓒) (A : ℝ) : Prop where
  ni : NearlyInternalOn f (μ.base ×ˢ I.set)
  prim : BPlus μ I (CIvl.primitive I f) A

end

/-! ## Basic operations -/

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
variable {μ : CMeasure X} {ν : CMeasure Y} {I : CIvl}
variable {f g : X × 𝓡 → 𝓒} {A B : ℝ}

theorem norm_bDiff {h : 𝓡} (hh : 0 < h) (p : X × 𝓡 × 𝓡) :
    ‖bDiff h f p‖ = ‖f (p.1, p.2.1) - f (p.1, p.2.2)‖ / max ‖h‖ ‖p.2.1 - p.2.2‖ := by
  rw [bDiff, norm_mul, norm_algebraMap', norm_inv, div_eq_inv_mul,
    um_add_nonneg hh.le (abs_nonneg _), norm_abs_eq_norm]

theorem NearlyInternalOn.bDiff {h : 𝓡} {s : Set X} {t : Set 𝓡} (hf : NearlyInternalOn f (s ×ˢ t))
    (hh : 0 < h) : NearlyInternalOn (bDiff h f) (s ×ˢ t ×ˢ t) := by
  exact ((((NearlyInternalOn.const h).add
    (NearlyInternalOn.id.snd.fst.sub NearlyInternalOn.id.snd.snd).abs).inv
    (fun _ _ => (add_pos_of_pos_of_nonneg hh (abs_nonneg _)).ne')).ofReal).mul
    ((hf.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst)
      (fun _ hp => ⟨hp.1, hp.2.1⟩)).sub
      (hf.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
        (fun _ hp => ⟨hp.1, hp.2.2⟩)))

namespace BPlus

theorem nonneg (hf : BPlus μ I f A) : 0 ≤ A :=
  ((μ.prod I.vol).l2_nonneg _).trans hf.l2

theorem mono (hf : BPlus μ I f A) (h : A ≤ B) : BPlus μ I f B :=
  ⟨hf.ni, hf.l2.trans h, fun r hr => (hf.diff r hr).trans h⟩

theorem congr (hf : BPlus μ I f A) (h : EqOn g f (μ.base ×ˢ I.set)) : BPlus μ I g A :=
  ⟨hf.ni.congr h,
    ((μ.prod I.vol).l2_congr h).le.trans hf.l2,
    fun r hr => ((μ.prod (I.vol.prod I.vol)).l2_congr (g := bDiff r f) (by
      intro p hp
      have h₁ : g (p.1, p.2.1) = _ := h ⟨hp.1, hp.2.1⟩
      have h₂ : g (p.1, p.2.2) = _ := h ⟨hp.1, hp.2.2⟩
      simp only [bDiff, h₁, h₂])).le.trans (hf.diff r hr)⟩

theorem zero (μ : CMeasure X) (I : CIvl) : BPlus μ I (fun _ => 0) 0 := by
  refine ⟨.const _, (CMeasure.l2_zero _).le, fun _ _ => ?_⟩
  unfold bDiff
  simp

theorem add (hf : BPlus μ I f A) (hg : BPlus μ I g B) :
    BPlus μ I (fun p => f p + g p) (max A B) where
  ni := hf.ni.add hg.ni
  l2 := ((μ.prod I.vol).l2_add hf.ni hg.ni).trans (max_le_max hf.l2 hg.l2)
  diff h hh := by
    have e : bDiff h (fun p => f p + g p) = fun p => bDiff h f p + bDiff h g p := by
      funext p
      dsimp only [bDiff]
      rw [add_sub_add_comm, mul_add]
    rw [e]
    exact ((μ.prod (I.vol.prod I.vol)).l2_add (NearlyInternalOn.bDiff hf.ni hh)
      (NearlyInternalOn.bDiff hg.ni hh)).trans
      (max_le_max (hf.diff h hh) (hg.diff h hh))

theorem const_mul (hf : BPlus μ I f A) (c : 𝓒) :
    BPlus μ I (fun p => c * f p) (‖c‖ * A) where
  ni := (.mul (.const _) hf.ni)
  l2 := by
    rw [CMeasure.l2_const_mul]
    exact mul_le_mul_of_nonneg_left hf.l2 (norm_nonneg _)
  diff h hh := by
    have e : bDiff h (fun p => c * f p) = fun p => c * bDiff h f p := by
      funext p
      dsimp only [bDiff]
      rw [← mul_sub, mul_left_comm]
    rw [e, CMeasure.l2_const_mul]
    exact mul_le_mul_of_nonneg_left (hf.diff h hh) (norm_nonneg _)

theorem neg (hf : BPlus μ I f A) : BPlus μ I (fun p => -f p) A := by
  simpa using hf.const_mul (-1)

theorem sub (hf : BPlus μ I f A) (hg : BPlus μ I g B) :
    BPlus μ I (fun p => f p - g p) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pull (hf : BPlus μ I f A) {φ : Y → X} (h : IsCPull ν μ φ B) :
    BPlus ν I (fun p => f (φ p.1, p.2)) (B * A) := by
  have k := h.prod_fst I.vol
  have k' := h.prod_fst (I.vol.prod I.vol)
  exact ⟨hf.ni.comp k.ni k.maps, (k.cost hf.ni).trans (mul_le_mul_of_nonneg_left hf.l2 h.nonneg),
    fun r hr => (k'.cost (NearlyInternalOn.bDiff hf.ni hr)).trans
      (mul_le_mul_of_nonneg_left (hf.diff r hr) h.nonneg)⟩

/-- Constant in the radial variable. -/
theorem flat (hI : I.Unit) {g : X → 𝓒} (hg : NearlyInternalOn g μ.base)
    (h : μ.l2 g ≤ A) : BPlus μ I (fun p => g p.1) A := by
  refine ⟨hg.liftLeft, ?_, fun _ _ => ?_⟩
  · rwa [CMeasure.l2_prod_left, CIvl.mass_vol, hI, Real.sqrt_one, mul_one]
  · unfold bDiff
    simpa using (μ.l2_nonneg _).trans h

/-- Closure under uniform approximation. -/
theorem approx (hf : NearlyInternalOn f (μ.base ×ˢ I.set)) (ha : 0 ≤ A)
    (h : ∀ B > A, ∀ ε > 0, ∃ g, BPlus μ I g B ∧
      ∀ p ∈ μ.base ×ˢ I.set, ‖f p - g p‖ ≤ ε) :
    BPlus μ I f A := by
  refine ⟨hf, CMeasure.l2_approx_uniform _ hf ha ?_,
    fun r hr => CMeasure.l2_approx_uniform _ (NearlyInternalOn.bDiff hf hr) ha ?_⟩
  · intro B hB ε he
    obtain ⟨g, hg, d⟩ := h B hB ε he
    exact ⟨g, hg.ni, hg.l2, d⟩
  · intro B hB ε he
    have nr := norm_pos_iff.mpr hr.ne'
    obtain ⟨g, hg, d⟩ := h B hB _ (mul_pos he nr)
    refine ⟨_, NearlyInternalOn.bDiff hg.ni hr, hg.diff r hr, fun p hp => ?_⟩
    have e : bDiff r f p - bDiff r g p = bDiff r (fun p => f p - g p) p := by
      dsimp only [bDiff]
      rw [← mul_sub, sub_sub_sub_comm]
    rw [e, norm_bDiff hr, div_le_iff₀ (lt_max_of_lt_left nr)]
    exact (um_sub (d (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (d (p.1, p.2.2) ⟨hp.1, hp.2.2⟩)).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) he.le)

end BPlus

theorem CIvl.uIcc_sub {u v : 𝓡} (hu : u ∈ I.set) (hv : v ∈ I.set) :
    uIcc u v ⊆ I.set := uIcc_subset_Icc hu hv

theorem CIvl.uIcc_lo_sub {y : 𝓡} (hy : y ∈ I.set) : uIcc I.lo y ⊆ I.set :=
  uIcc_subset_Icc (left_mem_Icc.mpr I.le) hy

theorem NearlyInternalOn.radial_primitive {s : Set X} (hf : NearlyInternalOn f (s ×ˢ I.set)) :
    NearlyInternalOn (CIvl.primitive I f) (s ×ˢ I.set) :=
  NearlyInternalOn.ci (hf.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, CIvl.uIcc_lo_sub hp.1.2 hp.2⟩))
    (.const _) NearlyInternalOn.id.snd

namespace BMinus

theorem nonneg (hf : BMinus μ I f A) : 0 ≤ A := hf.prim.nonneg

theorem mono (hf : BMinus μ I f A) (h : A ≤ B) : BMinus μ I f B :=
  ⟨hf.ni, hf.prim.mono h⟩

theorem congr (hf : BMinus μ I f A) (h : EqOn g f (μ.base ×ˢ I.set)) : BMinus μ I g A := by
  exact ⟨hf.ni.congr h, hf.prim.congr fun _ hp =>
    intervalIntegral_congr fun y hy => h ⟨hp.1, CIvl.uIcc_lo_sub hp.2 hy⟩⟩

theorem zero (μ : CMeasure X) (I : CIvl) : BMinus μ I (fun _ => 0) 0 := by
  exact ⟨.const _, (BPlus.zero μ I).congr fun _ _ => by simp [CIvl.primitive]⟩

theorem add (hf : BMinus μ I f A) (hg : BMinus μ I g B) :
    BMinus μ I (fun p => f p + g p) (max A B) :=
  ⟨hf.ni.add hg.ni, (hf.prim.add hg.prim).congr fun _ hp =>
    intervalIntegral_add ((hf.ni.holdLeft hp.1).mono (CIvl.uIcc_lo_sub hp.2))
      ((hg.ni.holdLeft hp.1).mono (CIvl.uIcc_lo_sub hp.2))⟩

theorem const_mul (hf : BMinus μ I f A) (c : 𝓒) :
    BMinus μ I (fun p => c * f p) (‖c‖ * A) := by
  exact ⟨.mul (.const _) hf.ni, (hf.prim.const_mul c).congr fun _ hp =>
    intervalIntegral_const_mul ((hf.ni.holdLeft hp.1).mono (CIvl.uIcc_lo_sub hp.2)) c⟩

theorem neg (hf : BMinus μ I f A) : BMinus μ I (fun p => -f p) A := by
  simpa using hf.const_mul (-1)

theorem sub (hf : BMinus μ I f A) (hg : BMinus μ I g B) :
    BMinus μ I (fun p => f p - g p) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pull (hf : BMinus μ I f A) {φ : Y → X} (h : IsCPull ν μ φ B) :
    BMinus ν I (fun p => f (φ p.1, p.2)) (B * A) := by
  have k := h.prod_fst I.vol
  exact ⟨hf.ni.comp k.ni k.maps, hf.prim.pull h⟩

/-- Closure under uniform approximation. -/
theorem approx (hf : NearlyInternalOn f (μ.base ×ˢ I.set)) (ha : 0 ≤ A)
    (h : ∀ B > A, ∀ ε > 0, ∃ g, BMinus μ I g B ∧
      ∀ p ∈ μ.base ×ˢ I.set, ‖f p - g p‖ ≤ ε) :
    BMinus μ I f A := by
  refine ⟨hf, BPlus.approx (NearlyInternalOn.radial_primitive hf) ha ?_⟩
  intro B hB ε he
  have n : 0 < max 1 ‖I.len‖ := lt_max_of_lt_left one_pos
  obtain ⟨g, hg, d⟩ := h B hB _ (div_pos he n)
  refine ⟨_, hg.prim, fun p hp => ?_⟩
  have s := CIvl.uIcc_lo_sub hp.2
  have nf := (hf.holdLeft hp.1).mono s
  have ng := (hg.ni.holdLeft hp.1).mono s
  have b : ‖p.2 - I.lo‖ ≤ ‖I.len‖ :=
    col_step (I.uIcc_eq ▸ hp.2)
  rw [CIvl.primitive, CIvl.primitive, ← intervalIntegral_sub nf ng]
  exact (norm_intervalIntegral_le (nf.sub ng) fun y hy => d _ ⟨hp.1, s hy⟩).trans
    ((mul_le_mul_of_nonneg_right (le_max_of_le_right b) (div_pos he n).le).trans
      (mul_div_cancel₀ _ n.ne').le)

end BMinus

/-! ## Multiplication -/

/-- A C¹-type bound in the radial variable certifies a multiplier
for both signs. (Derivative is given explicitly.) -/
structure BMultiplier (μ : CMeasure X) (I : CIvl) (g g' : X × 𝓡 → 𝓒) (B : ℝ) : Prop where
  ni : NearlyInternalOn g (μ.base ×ˢ I.set)
  ni' : NearlyInternalOn g' (μ.base ×ˢ I.set)
  nonneg : 0 ≤ B
  bound : ∀ p ∈ μ.base ×ˢ I.set, ‖g p‖ ≤ B
  bound' : ∀ p ∈ μ.base ×ˢ I.set, ‖g' p‖ ≤ B
  deriv : ∀ x ∈ μ.base, ∀ y ∈ I.set,
    HasDerivWithinAt (fun s => g (x, s)) (g' (x, y)) I.set y

theorem CMeasure.l2_mul_est (μ : CMeasure X) {f g : X → 𝓒}
    (nf : NearlyInternalOn f μ.base) (ng : NearlyInternalOn g μ.base) (ha : 0 ≤ A)
    (hf : ∀ x ∈ μ.base, ‖f x‖ ≤ A) (hg : μ.l2 g ≤ B) :
    μ.l2 (fun x => f x * g x) ≤ A * B :=
  (μ.l2_le_mul (nf.mul ng) ng ha (fun x hx =>
    (norm_mul ..).trans_le (mul_le_mul_of_nonneg_right (hf x hx) (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left hg ha)

theorem BPlus.mul (hf : BPlus μ I f A) (hI : I.Unit)
    {g'} (m : BMultiplier μ I g g' B) :
    BPlus μ I (fun p => g p * f p) (B * A) := by
  refine ⟨m.ni.mul hf.ni, CMeasure.l2_mul_est _ m.ni hf.ni m.nonneg m.bound hf.l2,
    fun r hr => ?_⟩
  let ρ := μ.prod (I.vol.prod I.vol)
  have d : ∀ p ∈ ρ.base, ‖bDiff r g p‖ ≤ B := by
    rintro ⟨x, y, s⟩ ⟨hx, hy, hs⟩
    rw [norm_bDiff hr, div_le_iff₀ (lt_max_of_lt_left (norm_pos_iff.mpr hr.ne')), mul_comm]
    have sub := CIvl.uIcc_sub hs hy
    exact (((m.ni.holdLeft hx).mono sub).norm_sub_le'
      (fun a ha => (m.deriv x hx a (sub ha)).mono sub)
      (fun a ha => m.bound' _ ⟨hx, sub ha⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) m.nonneg)
  have nf : NearlyInternalOn (fun p => f (p.1, p.2.1)) ρ.base :=
    hf.ni.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst) (fun _ hp => ⟨hp.1, hp.2.1⟩)
  have ng : NearlyInternalOn (fun p => g (p.1, p.2.2)) ρ.base :=
    m.ni.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd) (fun _ hp => ⟨hp.1, hp.2.2⟩)
  have e : bDiff r (fun p => g p * f p) = fun p =>
      bDiff r g p * f (p.1, p.2.1) + g (p.1, p.2.2) * bDiff r f p := by
    funext p
    dsimp only [bDiff]
    ring
  rw [e]
  refine (ρ.l2_add ((NearlyInternalOn.bDiff m.ni hr).mul nf)
    (ng.mul (NearlyInternalOn.bDiff hf.ni hr))).trans (max_le ?_ ?_)
  · refine CMeasure.l2_mul_est ρ (NearlyInternalOn.bDiff m.ni hr) nf m.nonneg d ?_
    refine (CMeasure.l2_assoc _ _ _ (fun p => f p.1)).symm.trans_le ?_
    rw [CMeasure.l2_prod_left, CIvl.mass_vol, hI, Real.sqrt_one, mul_one]
    exact hf.l2
  · exact CMeasure.l2_mul_est ρ ng (NearlyInternalOn.bDiff hf.ni hr) m.nonneg
      (fun _ hp => m.bound _ ⟨hp.1, hp.2.2⟩) (hf.diff r hr)

/-!
## Diagonal trace

We prove a slightly more general trace estimate in which the point of
evaluation may itself depend on the other variables of integration.
Use normalized averages on intervals shrunk towards that point; the
change between two consecutive scales is controlled by the double
differences. In ultrametric norm one pays the worst such change, so we
reach the endpoint exponent.
-/

namespace BPlus

private def shrink (z h y : 𝓡) : 𝓡 := (1 - h) * z + y * h

private theorem shrink_maps {z h} (hz : z ∈ I.set) (hh : h ∈ Icc (0 : 𝓡) 1) :
    MapsTo (shrink z h) I.set I.set := by
  intro y hy
  rw [shrink, mul_comm y]
  exact (convex_Icc (𝕜 := 𝓡) _ _) hz hy (sub_nonneg.mpr hh.2) hh.1 (sub_add_cancel ..)

private theorem shrink_dist (hI : I.Unit) {z} (hz : z ∈ I.set) (h : 𝓡)
    {y} (hy : y ∈ I.set) : ‖shrink z h y - z‖ ≤ ‖h‖ := by
  have e : shrink z h y - z = h * (y - z) := by unfold shrink; ring
  rw [e]
  exact um_mul_right le_rfl ((col_span (I.uIcc_eq ▸ CIvl.uIcc_sub hz hy)).trans hI.le)

/-- Average on the shrunken interval (up to a constant factor of norm one). -/
private def mean (I : CIvl) (f : X × 𝓡 → 𝓒) (Z : X → 𝓡) (h : 𝓡) (x : X) : 𝓒 :=
  I.vol.intC (fun y => f (x, shrink (Z x) h y))

/-- Estimate for change between two scales, before integrating in x. -/
private theorem pointwise (hf : NearlyInternalOn f (μ.base ×ˢ I.set)) (hI : I.Unit)
    (Z : X → 𝓡) {x} (hx : x ∈ μ.base) (hz : Z x ∈ I.set)
    {h k : 𝓡} (h₁ : h ≤ 1) (hk : k ≤ h) (hk₀ : 0 < k) :
    ‖mean I f Z k x - mean I f Z h x‖ ≤ (‖h‖ / ‖k‖) *
      (I.vol.prod I.vol).l2 (fun p => bDiff h f (x, p)) := by
  have hh₀ := hk₀.trans_le hk
  have pk := norm_pos_iff.mpr hk₀.ne'
  have le := norm_mono hk₀.le hk
  have kh := CIvl.pull_affine hk₀.ne' (shrink_maps hz ⟨hk₀.le, hk.trans h₁⟩)
  have hh := CIvl.pull_affine hh₀.ne' (shrink_maps hz ⟨hh₀.le, h₁⟩)
  let ν := I.vol.prod I.vol
  -- Evaluate a difference of f between points at two scales.
  let φ (p : 𝓡 × 𝓡) := (shrink (Z x) k p.1, shrink (Z x) h p.2)
  have pull : IsCPull ν ν φ ‖k‖⁻¹ := by
    apply (kh.prod hh).mono
    exact (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (inv_anti₀ pk le)) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (inv_nonneg.mpr pk.le)).le
  let d (p : 𝓡 × 𝓡) := f (x, (φ p).1) - f (x, (φ p).2)
  let b (p : 𝓡 × 𝓡) := bDiff h f (x, p)
  have nd : NearlyInternalOn d ν.base :=
    (((hf.holdLeft hx).liftLeft).sub (hf.holdLeft hx).liftRight).comp pull.ni pull.maps
  have nb : NearlyInternalOn b ν.base := (NearlyInternalOn.bDiff hf hh₀).holdLeft hx
  have nm : ‖I.vol.mass‖ = 1 := by rwa [CIvl.mass_vol]
  have term (p : 𝓡 × 𝓡) (hp : p ∈ ν.base) :
      ‖d p‖ ≤ ‖h‖ * ‖b (φ p)‖ := by
    have dist : ‖(φ p).1 - (φ p).2‖ ≤ ‖h‖ := by
      exact um_trans' ((shrink_dist hI hz k hp.1).trans le) (shrink_dist hI hz h hp.2)
    have eq : ‖b (φ p)‖ = ‖d p‖ / ‖h‖ :=
      (norm_bDiff hh₀ (x, φ p)).trans (by rw [max_eq_left dist])
    rw [eq, mul_div_cancel₀ _ (pk.trans_le le).ne']
  -- Its mean controls the desired change; estimate it in L² using b.
  have e : ν.intC d = (I.vol.mass : 𝓒) * (mean I f Z k x - mean I f Z h x) := by
    unfold ν d
    rw [CMeasure.intC_sub, CMeasure.intC_prod, CMeasure.intC_prod, mul_sub]
    dsimp only [φ, mean]
    simp_rw [CMeasure.intC_const, CMeasure.intC_const_mul]
  calc
    _ = ‖ν.intC d‖ := by rw [e, norm_mul, norm_algebraMap', nm, one_mul]
    _ ≤ ν.l2 d := by
      refine (ν.norm_intC_le_l2 nd).trans ?_
      have : √‖ν.mass‖ = 1 := by
        rw [show ν.mass = _ from CMeasure.mass_prod _ _, norm_mul, nm, one_mul, Real.sqrt_one]
      rw [this, one_mul]
    _ ≤ ‖h‖ * ν.l2 (fun p => b (φ p)) :=
      ν.l2_le_mul nd (nb.comp pull.ni pull.maps) (norm_nonneg _) term
    _ ≤ ‖h‖ * (‖k‖⁻¹ * ν.l2 b) :=
      mul_le_mul_of_nonneg_left (pull.cost nb) (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

/-- Evaluation on any NI graph costs a half-derivative. -/
theorem diag (hf : BPlus μ I f A) (hI : I.Unit) {Z : X → 𝓡}
    (nz : NearlyInternalOn Z μ.base) (hz : MapsTo Z μ.base I.set) :
    μ.l2 (fun x => f (x, Z x)) ≤ A := by
  -- Comparing the endpoints h=1 (full interval) and h=0 (point)
  have ni : NearlyInternalOn (fun p => mean I f Z p.1 p.2) (Icc (0 : 𝓡) 1 ×ˢ μ.base) := by
    apply I.vol.intC_niOn
    unfold shrink
    apply hf.ni.comp
    · exact NearlyInternalOn.id.fst.snd.prod
        ((((NearlyInternalOn.const 1).sub NearlyInternalOn.id.fst.fst).mul
          nz.liftRight.liftLeft).add (NearlyInternalOn.id.snd.mul NearlyInternalOn.id.fst.fst))
    · exact fun _ hp => ⟨hp.1.2, shrink_maps (hz hp.1.2) hp.1.1 hp.2⟩
  have nm : ‖I.vol.mass‖ = 1 := by rwa [CIvl.mass_vol]
  have endZero : μ.l2 (mean I f Z 0) = μ.l2 (fun x => f (x, Z x)) := by
    unfold mean
    simp only [shrink, mul_zero, add_zero, sub_zero, one_mul, CMeasure.intC_const]
    rw [CMeasure.l2_const_mul, norm_algebraMap', nm, one_mul]
  have endOne : μ.l2 (mean I f Z 1) ≤ A := by
    have e : mean I f Z 1 = fun x => I.vol.intC (fun y => f (x, y)) := by
      funext x
      simp [mean, shrink]
    rw [e]
    refine (μ.l2_intC I.vol hf.ni).trans ?_
    simpa only [nm, Real.sqrt_one, one_mul] using hf.l2
  rw [← endZero]
  -- It suffices to lose an arbitrary factor c > 1.
  rw [← one_mul A]
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi (1 : ℝ)) tendsto_id).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc : 1 < c := hc
  have cp := zero_lt_one.trans hc
  obtain ⟨d, dp, dn⟩ := exists_col_pos (inv_pos.mpr cp)
  have ds : ‖d‖ < 1 := dn.trans_lt (inv_lt_one_of_one_lt₀ hc)
  have dl : d ≤ 1 := (col_lt zero_le_one (ds.trans_eq norm_one.symm)).le
  have hd (n : ℕ) : d ^ n ∈ Icc (0 : 𝓡) 1 := ⟨pow_nonneg dp.le _, pow_le_one₀ dp.le dl⟩
  have tend : Tendsto (fun n : ℕ => d ^ n) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one ds, Eventually.of_forall hd⟩
  have ct := μ.continuousOn_l2 ni 0 (left_mem_Icc.mpr zero_le_one)
  -- By continuity in h, it now suffices to treat h=d ^ n.
  apply le_of_tendsto (ct.tendsto.comp tend)
  apply Eventually.of_forall
  intro n
  change μ.l2 (mean I f Z (d ^ n)) ≤ c * A
  induction n with
  | zero =>
    rw [pow_zero]
    exact endOne.trans (le_mul_of_one_le_left hf.nonneg hc.le)
  | succ n ih =>
    let h := d ^ n
    let k := d ^ (n + 1)
    have hp : 0 < h := pow_pos dp _
    have kp : 0 < k := pow_pos dp _
    have e : k = h * d := pow_succ d n
    have kh : k ≤ h := e.trans_le (mul_le_of_le_one_right hp.le dl)
    have factor : ‖h‖ / ‖k‖ = c := by
      rw [e, norm_mul, dn, ← div_eq_mul_inv, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hp.ne')]
    have nh : NearlyInternalOn (mean I f Z h) μ.base := ni.holdLeft (hd n)
    have nk : NearlyInternalOn (mean I f Z k) μ.base := ni.holdLeft (hd (n + 1))
    have dif : μ.l2 (fun x => mean I f Z k x - mean I f Z h x) ≤ c * A :=
      (μ.l2_le_prod (I.vol.prod I.vol) (nk.sub nh)
        (NearlyInternalOn.bDiff hf.ni hp) cp.le (fun x hx =>
        factor ▸ pointwise hf.ni hI Z hx (hz hx) (hd n).2 kh kp)).trans
          (mul_le_mul_of_nonneg_left (hf.diff h hp) cp.le)
    simpa only [sub_add_cancel] using
      (μ.l2_add (nk.sub nh) nh).trans (max_le dif ih)

/-- Evaluation at a single radius costs a half-derivative. -/
theorem trace (hf : BPlus μ I f A) (hI : I.Unit)
    {y} (hy : y ∈ I.set) : μ.l2 (fun x => f (x, y)) ≤ A :=
  hf.diag hI (.const y) (fun _ _ => hy)

end BPlus

namespace BMinus

/-- Changing endpoint of primitive does not affect bound. -/
theorem primitive (hf : BMinus μ I f A) (hI : I.Unit) {s : 𝓡} (hs : s ∈ I.set) :
    BPlus μ I (fun p => intervalIntegral s p.2 (fun y => f (p.1, y))) A := by
  have hs' := BPlus.flat hI (hf.prim.ni.holdRight hs) (hf.prim.trace hI hs)
  refine ((hf.prim.sub hs').mono (max_le le_rfl le_rfl)).congr fun p hp => ?_
  exact eq_sub_of_add_eq' (intervalIntegral_add_adjacent
    ((hf.ni.holdLeft hp.1).mono (CIvl.uIcc_lo_sub hs))
    ((hf.ni.holdLeft hp.1).mono (CIvl.uIcc_sub hs hp.2)))

end BMinus

end RadialBesov

end

end OAI.Analysis.AsymptoticField
