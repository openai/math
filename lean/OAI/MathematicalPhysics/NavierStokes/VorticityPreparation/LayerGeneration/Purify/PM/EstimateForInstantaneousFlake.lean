module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.FrozenKernel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.BothEquationsInCellCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.PressureOnPanel
import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Estimate for the instantaneous flake

Estimate the expression entering the **derivative of the parametrix
prediction**. Offsets `w` parameterize integration against a cloud
(frozen heat kernel), with cloud center, frame, law depending on a
reference point `X`; thus we can quote the whole panel at `x` (close
to `X`) *inside* the integral.

* Flux formulas: taking inspiration from the derivative, pair dynamics
  against a test (cloud law); integrate out derivatives on the fields;
  cancel the frozen terms. This gives the `flake`: the actual integrand
  to price.
* Mismatches: quote the instantaneous coefficients and the differences
  from frozen, in two coordinate systems simultaneously. These quotes
  are a priori except for the self velocity.
* Flake estimate: combine. Loss uses log-det speed (pace for one
  derivative in kernel coordinates). Every mismatch gain survives
  into the spectral estimate.

On the output side `Bid.flake` is precisely a `Quote`. Price
requirements on the input fields are gathered in `Bid`.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

/-! ## Flux formulas for testing

Moving convection and diffusion onto a test, via explicit divergences.
Here and later `K` is a compact set in offsets `w` (it can be a
very eccentric ellipsoid), and fields are evaluated at `y + w`.
-/

section
open Scene

namespace IBP
variable {K : Set R3}

/-- Has zero integral. -/
def Null (K : Set R3) (f : R3 → R3) :=
  IntegrableOn f K ∧ ∫ x in K, f x = 0

namespace Null
variable {f g : R3 → R3}

lemma congr (h : Null K f) (hm : MeasurableSet K) (he : EqOn g f K) : Null K g :=
  ⟨h.1.congr_fun he.symm hm, (setIntegral_congr_fun hm he).trans h.2⟩

lemma add (hf : Null K f) (hg : Null K g) :
    Null K (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

lemma zero : Null K (fun _ => 0) := ⟨integrable_zero .., integral_zero ..⟩

lemma smul (hf : Null K f) (c : ℝ) : Null K (fun x => c • f x) :=
  ⟨hf.1.integrable.smul c, by rw [integral_smul, hf.2, smul_zero]⟩

lemma sum {f : Fin 3 → R3 → R3} (hf : ∀ i, Null K (f i)) :
    Null K (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hf _).add (hf _)).add (hf _)

lemma partial_zero (hc : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hs : ∀ x ∉ K, f x = 0)
    (i) : Null K (partialDeriv i f) := by
  have hz (x) (hx : x ∉ K) : f =ᶠ[𝓝 x] fun _ => 0 :=
    Eventually.mono (hc.isClosed.isOpen_compl.mem_nhds hx) hs
  have ha : ContDiff ℝ 1 f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ K
    · exact hf _ hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx)
  have hp := HasCompactSupport.of_support_subset_isCompact hc
    (fun x (h : f x ≠ 0) => by_contra fun hx => h (hs _ hx))
  refine ⟨(contDiff_partialDeriv ha i (m := 0)
    (by simp)).continuous.continuousOn.integrableOn_compact hc, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_partialDeriv_zero ha hp]
  intro x hx
  rw [partialDeriv, (hz x hx).fderiv_eq]; simp

end Null

abbrev D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) := fderiv ℝ f

private lemma divergence (hc : IsCompact K) {u f : R3 → R3}
    (hu : ∀ w ∈ K, ContDiffAt ℝ 1 u w)
    (hf : ∀ w ∈ K, ContDiffAt ℝ 1 f w)
    (hs : ∀ w ∉ K, f w = 0) :
    Null K (fun w => coordDivergence u w • f w + D f w (u w)) := by
  have hj (i) : Null K (partialDeriv i (fun w => u w i • f w)) :=
    Null.partial_zero hc (fun w hw => (contDiffAt_vec_coord (hu w hw) _).smul (hf w hw))
      (fun w hw => by simp [hs w hw]) i
  refine (Null.sum hj).congr hc.measurableSet ?_
  intro w hw
  have hd := (hu w hw).differentiableAt (by decide)
  have he := (hf w hw).differentiableAt (by decide)
  dsimp only
  simp_rw [partialDeriv_smul _ (differentiableAt_vec_coord hd _) he, partialDeriv_val _ hd,
    Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [D, ← advect_eq_fderiv]
  rfl

variable {y : R3} {u f : R3 → R3} {g : R3 → ℝ}

/-- Transport on a test. -/
def along (y) (u : R3 → R3) (g : R3 → ℝ) (w) := D g w (u (y + w))

private lemma D_smul {w} (hg : DifferentiableAt ℝ g w) (hf : DifferentiableAt ℝ f w)
    (v) : D (g • f) w v = g w • D f w v + D g w v • f w := by
  rw [D, fderiv_smul hg hf]
  rfl

private lemma D_shift (f : R3 → R3) (y w) : D (f ∘ (y + ·)) w = D f (y + w) :=
  fderiv_comp_add_left _

private lemma flip (hc : IsCompact K)
    (hg : ∀ w ∈ K, ContDiffAt ℝ 1 g w)
    (hs : ∀ w ∉ K, g w = 0)
    (hu : ∀ w ∈ K, ContDiffAt ℝ 1 u (y + w))
    (hf : ∀ w ∈ K, ContDiffAt ℝ 1 f (y + w)) :
    Null K (fun w =>
      g w • D f (y + w) (u (y + w)) +
        (along y u g w + coordDivergence u (y + w) * g w) • f (y + w)) := by
  have hadd (w) : HasFDerivAt (y + ·) (ContinuousLinearMap.id ℝ _) w :=
    (hasFDerivAt_id w).const_add y
  refine (divergence hc
    (fun w hw => (hu w hw).comp w (contDiffAt_const.add contDiffAt_id))
    (fun w hw => (hg w hw).smul ((hf w hw).comp w (contDiffAt_const.add contDiffAt_id)))
    (fun w hw => by simp [hs w hw])).congr hc.measurableSet ?_
  intro w hw
  have hd := ((hf w hw).differentiableAt (by decide)).comp w (hadd w).differentiableAt
  dsimp only
  have he : coordDivergence (u ∘ (y + ·)) w = coordDivergence u (y + w) := by
    rw [divg_trace, Function.comp_def, fderiv_comp_add_left, ← divg_trace]
  rw [he, D_smul ((hg w hw).differentiableAt (by decide)) hd, D_shift]
  simp only [along, Function.comp_apply, add_smul, mul_smul]
  abel

structure Test (K : Set R3) (g : R3 → ℝ) : Prop where
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ g
  support (w) : w ∉ K → g w = 0

lemma Test.low (hg : Test K g) (w) (_ : w ∈ K) :
    ContDiffAt ℝ 1 g w :=
  (hg.smooth.of_le (by simp)).contDiffAt

def lowOne (b) (u : R3 → R3) (x z) :=
  mtrace (D u x) • z - coeff b (D u x) z

/-- Moved `-lie`. -/
def singleFlux (b) (u : R3 → R3) (g : R3 → ℝ) (w x z) :=
  D g w (u x) • z + g w • lowOne b u x z

lemma transport (b) (hg : Test K g)
    (hu : ∀ w ∈ K, ContDiffAt ℝ 1 u (y + w))
    (hf : ∀ w ∈ K, ContDiffAt ℝ 1 f (y + w)) :
    Null K (fun w => g w • lie b u f (y + w) +
      singleFlux b u g w (y + w) (f (y + w))) := by
  refine (flip hg.compact hg.low hg.support hu hf).congr hg.compact.measurableSet ?_
  intro w _
  dsimp only
  rw [lie_eq, singleFlux, lowOne, along, add_smul, smul_add, smul_sub, smul_smul, mul_comm (g w),
    divg_trace]
  unfold D
  abel

def lowTwo (b) (u : R3 → R3) (g : R3 → ℝ) (w x z) :=
  D g w (D u x (u x)) • z -
  (2 * D g w (u x)) • coeff b (D u x) z +
  g w • (coeff b (D u x) (coeff b (D u x) z) -
    coeff b (D (D u) x (u x)) z)

/-- Moved square when solenoidal. -/
def doubleFlux (b) (u : R3 → R3) (g : R3 → ℝ) (w x z) :=
  D (D g) w (u x) (u x) • z + lowTwo b u g w x z

namespace Test
variable (hg : Test K g)
include hg

private lemma low_along (w) (hu : ContDiffAt ℝ 1 u (y + w)) :
    ContDiffAt ℝ 1 (along y u g) w :=
  (hg.smooth.contDiffAt.fderiv_right (by decide)).clm_apply
    (hu.comp w (contDiffAt_const.add contDiffAt_id))

private lemma supp_along (w) (hw : w ∉ K) : along y u g w = 0 := by
  have hz : g =ᶠ[𝓝 w] fun _ => 0 :=
    Eventually.mono (hg.compact.isClosed.isOpen_compl.mem_nhds hw) hg.support
  rw [along, D, hz.fderiv_eq]; simp

end Test

lemma D_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : R3 → E →L[ℝ] F} {f : R3 → E} {x}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (v) :
    D (fun z => A z (f z)) x v = A x (D f x v) + D A x v (f x) := by
  rw [D, fderiv_clm_apply hA hf]
  rfl

private lemma D_along (hg : Test K g) (w) (hu : ContDiffAt ℝ 1 u (y + w)) (v) :
    D (along y u g) w v = D g w (D u (y + w) v) + D (D g) w v (u (y + w)) := by
  have hd : DifferentiableAt ℝ (D g) w :=
    (hg.smooth.fderiv_right (m := ∞) (by decide)).differentiable (by decide) _
  have he := (hu.differentiableAt (by decide)).comp w
    (differentiableAt_id.const_add y)
  exact (D_apply hd he v).trans (by rw [D_shift]; rfl)

private def lower (b) (u f : R3 → R3) (x) := coeff b (D u x) (f x)

private lemma smooth_lower {x} (hu : ContDiffAt ℝ 2 u x)
    (hf : ContDiffAt ℝ 2 f x) (b) :
    ContDiffAt ℝ 1 (lower b u f) x :=
  ((coeff b).contDiff.contDiffAt.comp x (hu.fderiv_right le_rfl)).clm_apply
    (hf.of_le (by decide))

private lemma D_lower {x} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x)
    (b v) :
    D (lower b u f) x v =
      coeff b (D u x) (D f x v) + coeff b (D (D u) x v) (f x) := by
  have h := (coeff b).hasFDerivAt.comp (f := D u) x
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)).hasFDerivAt
  refine (D_apply h.differentiableAt (hf.differentiableAt (by decide)) v).trans ?_
  rw [show D _ x = _ from h.fderiv]
  rfl

private lemma self (w) (hg : Test K g) (hu : ContDiffAt ℝ 1 u (y + w)) :
    along y u (along y u g) w =
      D g w (D u (y + w) (u (y + w))) + D (D g) w (u (y + w)) (u (y + w)) :=
  D_along hg w hu _

-- Flip the outer then inner advection, with the product-rule
-- correction from differentiating the lower order term.
lemma square (b) (hg : Test K g)
    (hu : ∀ w ∈ K, ContDiffAt ℝ 2 u (y + w))
    (hf : ∀ w ∈ K, ContDiffAt ℝ 2 f (y + w))
    (hd : ∀ w ∈ K, coordDivergence u (y + w) = 0) :
    Null K (fun w => g w • lie b u (lie b u f) (y + w) -
      doubleFlux b u g w (y + w) (f (y + w))) := by
  have hl w hw := (hu w hw).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have ha := flip hg.compact hg.low hg.support hl
    (fun w hw => contDiffAt_trAdv (lie_op b) (hu w hw) (hf w hw) le_rfl)
  have hn := flip hg.compact (fun w hw => hg.low_along w (hl w hw)) hg.supp_along hl
    (fun w hw => (hf w hw).of_le (by decide))
  have hc := flip hg.compact hg.low hg.support hl
    (fun w hw => smooth_lower (hu w hw) (hf w hw) b)
  refine ((ha.add (hn.smul (-1))).add hc).congr hg.compact.measurableSet ?_
  intro w hw
  dsimp only
  rw [hd w hw, self w hg (hl w hw), D_lower (hu w hw) (hf w hw)]
  simp only [zero_mul, add_zero, neg_smul, one_smul, lie_eq, doubleFlux, lowTwo, two_mul,
    add_smul, map_add, smul_add, smul_sub, along, lower, D]
  abel

lemma Null.neg {f : R3 → R3} (h : Null K f) : Null K (fun w => -f w) := by
  simpa using h.smul (-1)

lemma exchange {f g : R3 → R3}
    (hf : IntegrableOn f K) (h : Null K (fun w => f w - g w)) :
    IntegrableOn g K ∧ ∫ w in K, f w = ∫ w in K, g w := by
  have hg := hf.sub (g := f - g) h.1
  rw [sub_sub_cancel] at hg
  exact ⟨hg, sub_eq_zero.mp ((integral_sub hf hg).symm.trans h.2)⟩

end IBP

/-! ### The aggregate flux identity -/

namespace Scene
open IBP

variable {p : TierBudgets} (l : Scene p)

def pushed (b : Bool) (t : ℝ) (g : R3 → ℝ) (w x : R3) :=
  if b then singleFlux true (l.u t) g w x (l.Z true t x)
  else g w • l.source false t x

/-- RHS moved off of the pair. -/
def moved (b) (t : ℝ) (g : R3 → ℝ) (w x : R3) :=
  l.visc • (∑ i, doubleFlux b (l.ray t i) g w x (l.Z b t x)) +
    singleFlux b (l.wind t) g w x (l.Z b t x) +
    l.pushed b t g w x + g w • l.leak b t x

lemma move [KernelTheory] {K : Set R3} {g} {t : ℝ} {y}
    (hg : Test K g) (ht : t ∈ l.I)
    (hy : ∀ w ∈ K, y + w ∈ l.S.dom) (b) :
    Null K (fun w => g w • l.rhs b t (y + w) - l.moved b t g w (y + w)) := by
  have hz w hw := l.pair_reg ht (hy w hw)
  have hd := transport b hg (fun w hw => (l.wind_reg ht (hy w hw)).of_le (by decide))
    (fun w hw => (hz w hw b).of_le (by decide))
  have he := Null.sum (fun i => square b hg (fun w hw =>
      (l.ray_reg ht (hy w hw) i).of_le (by decide))
    (fun w hw => hz w hw b) (fun w hw => l.divg_ray t i (hy w hw)))
  have hs : Null K (fun w => g w • l.source b t (y + w) - l.pushed b t g w (y + w)) := by
    cases b
    · simp only [pushed, Bool.false_eq_true, ↓reduceIte, sub_self]
      exact Null.zero
    · refine (transport true hg (fun w hw => (l.u_reg ht (hy w hw)).of_le (by decide))
        (fun w hw => (hz w hw true).of_le (by decide))).neg.congr hg.compact.measurableSet ?_
      intro w _
      simp [source, pushed, lie]; abel
  refine (((he.smul l.visc).add hd.neg).add hs).congr hg.compact.measurableSet ?_
  intro w _
  simp only [rhs, conduction, moved, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_add, smul_sub]
  rw [smul_comm (g w)]
  abel

/-- If `note`, record the impulse response (we use this only for b=false). -/
def taken (note : Bool) (t : ℝ) (x : R3) :=
  if note then l.source false t x else 0

variable (b note : Bool) (X : R3) (t : ℝ) (P : Frame)

/-- Wind contribution, after subtracting constant transport. -/
def breeze (w x : R3) :=
  D (P.law p) w (l.wind t x - l.wind t X) • l.Z b t x +
    P.law p w • lowOne b (l.wind t) x (l.Z b t x)

/-- Diffusion contribution, after subtracting frozen. -/
def swirl (i : Fin 3) (w x : R3) :=
  let u := l.ray t i
  let g := P.law p
  let H := D (D g) w
  (l.visc * H (u x) (u x) - H (u X) (u X)) • l.Z b t x +
    l.visc • lowTwo b u g w x (l.Z b t x)

/-- Instantaneous error integrand. -/
def flake (w x : R3) :=
  P.defect p (l.Y t X) (l.wind t X) w • l.Z b t x +
    (∑ i, l.swirl b X t P i w x) + l.breeze b X t P w x +
    (l.pushed b t (P.law p) w x - P.law p w • l.taken note t x) +
    P.law p w • l.leak b t x

private lemma swirl_sum (w x) :
    ∑ i, l.swirl b X t P i w x =
      l.visc • (∑ i, doubleFlux b (l.ray t i) (P.law p) w x (l.Z b t x)) -
      (∑ i, D (D (P.law p)) w (l.ray t i X) (l.ray t i X)) • l.Z b t x := by
  rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [swirl, doubleFlux, smul_add, smul_smul, sub_smul]
  abel

lemma flake_eq (w x) :
    l.flake b note X t P w x =
      cloudDt p P.cov P.d (l.Y t X) (l.wind t X) w • l.Z b t x +
      l.moved b t (P.law p) w x - P.law p w • l.taken note t x := by
  rw [flake, l.swirl_sum, moved, breeze, singleFlux, map_sub, sub_smul, Frame.defect,
    add_smul, add_smul]
  unfold D ray
  abel

end Scene
end

/-! ## Instantaneous column mismatches

Here we price fields such as the ray (a diffusion column) or wind
(ambient transport) at a source, including their spatial derivatives
and mismatch from frozen. In particular we need prices **in kernel
coordinates**, to contract against derivatives of the test. We make
use of two sets of stretched-coordinate jet bounds (`Silk`), one for
the field (amplitude ∼ bleach) and one after applying the change of
frame (amplitude ∼ pace).
-/

section
open Screen IBP
variable {p : TierBudgets}

namespace Scene
variable {l : Scene p} {t : ℝ} {X x y : R3} {n : Panel p} {P : Frame}

def dim (l : Scene p) := fade p l.o

def pace (l : Scene p) (X : R3) (t : ℝ) (P : Frame) :=
  1 + Real.sqrt (speed P.cov (l.Y t X))

@[scoped trop_rule]
lemma pace_one : Tropical.Trop.Trigger (l.pace X t P) (1 ≤ l.pace X t P) :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

attribute [scoped trop_rule] dim.eq_1

lemma pace_B (l : Scene p) (X t) (P : Frame) :
    ‖P.B * l.Y t X‖ ≤ 3 * l.pace X t P :=
  (P.norm_speed _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by norm_num))

namespace Now
variable (j : l.Now n t)

@[scoped trop_rule]
lemma paid : Tropical.Trop.Trigger j.β (j.β * j.size ≤ l.dim) :=
  j.snap.toSlot.swept_fade l.h_pos

/-- Source center compared with a frozen center. -/
structure Site (X x : R3) : Prop where
  room : l.d.Room X
  distance : ‖x - X‖ ≤ 101
  shift : ‖j.low (x - X)‖ ≤ p.tierBudget 170100 * l.dim

lemma site {w : R3} (hX : l.d.Room X)
    (hx : l.o.offset (x - X)) (hw : ‖w‖ ≤ l.cut) :
    j.Site X (x + w) := by
  refine ⟨hX, ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact (norm_add_le ..).trans ((add_le_add hx.1
      (show ‖w‖ ≤ 1 by payfund [hw])).trans (by norm_num))
  · rw [add_sub_right_comm, map_add]
    have hr : j.size * l.cut ≤ p.tierBudget 170000 * l.dim :=
      j.snap.toSlot.radius_fade l.h_pos
    have hu : ‖j.low (x - X)‖ ≤ l.dim := j.snap.toSlot.offset l.h_pos hx
    payfund [hr, hu, hw, j.norm_low]

namespace Site

variable {j} (s : j.Site X x)
include s

lemma center : X ∈ l.S.dom := s.room (mem_ball_self (by norm_num))

lemma near {y} (hy : ‖y - x‖ ≤ 6) : y ∈ ball X 200 := by
  rw [mem_ball, dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub y x X).trans_lt
    ((add_le_add hy s.distance).trans_lt (by norm_num))

lemma domain {y} (hy : ‖y - x‖ ≤ 6) : y ∈ l.S.dom := s.room (s.near hy)

lemma face {y} (hy : y ∈ n.face x) : y ∈ l.S.dom :=
  s.domain ((n.face_norm hy).trans (by norm_num))

lemma plot_shift {z} (hz : z ∈ cube2 3) :
    ‖j.low (x + n.embed z - X)‖ ≤ p.tierBudget 170200 * l.dim := by
  rw [add_sub_right_comm, map_add]
  have hu : ‖j.low (n.embed z)‖ ≤ j.beam * ‖n.embed z‖ :=
    j.snap.toSlot.mark l.h_pos (n.embed_plane z) (n.embed_axis z)
  payfund [hu, n.m.embed_bound hz, s.shift]

end Site

lemma oscillation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {A r} (hr : 0 < r)
    (hf : ∀ y ∈ l.S.dom, j.Shot r f y A)
    (hX : l.d.Room X) (hy : y ∈ ball X 200) :
    ‖f y - f X‖ ≤ A / r * ‖j.low (y - X)‖ :=
  shot_lip (fun _ hz => hf _ (hX hz)) l.h_pos j.ord hr (convex_ball _ _) hy
    (mem_ball_self (by norm_num))

structure Silk (X : R3) (P : Frame) (f : R3 → R3) : Prop where
  absolute (y : R3) : y ∈ l.S.dom → j.Shot (p.tierBudget 229100)⁻¹ f y (p.tierBudget 229100 * j.β)
  changed (y : R3) : y ∈ l.S.dom →
    j.Shot (p.tierBudget 229100)⁻¹ (P.B ∘ f) y (p.tierBudget 229100 * l.pace X t P)

lemma shot_amb (hy : y ∈ l.S.dom) :
    j.Shot (p.tierBudget 229100)⁻¹ (l.amb t) y 1 :=
  ((j.snap.view.shot_comp l.regular hy (by payfund []) (by payfund [])
    (by payfund []) (fun k => l.driven.jet j.snap.time k hy)).smul p.V).mono le_rfl
      (by payfund [])

lemma shot_Y (hy : y ∈ l.S.dom) :
    j.Shot (p.tierBudget 229100)⁻¹ (l.Y t) y (p.tierBudget 229100 * j.β) :=
  (j.snap.view.shot_Y l.h_pos hy).mono (by payfund [])
    (by change j.β * _ ≤ _; payfund [])

lemma Y_eq (hX : X ∈ l.S.dom) (x : R3) :
    l.Y t x = l.Y t X * j.R X * (j.R x).inverse := by
  have hz (x) : l.Y t x = (p.V⁻¹ • j.lift) * (j.R x).inverse := by
    unfold Y
    rw [j.snap.view.Y_eq l.h_pos]; rfl
  rw [hz, hz, mul_assoc _ _ (j.R X), mat_inverse_mul (j.det_ne hX), mul_one]

lemma shot_BY (P : Frame) (hX : X ∈ l.S.dom) (hy : y ∈ l.S.dom) :
    j.Shot (p.tierBudget 229100)⁻¹ (fun z => P.B * l.Y t z) y
      (p.tierBudget 229100 * l.pace X t P) := by
  refine (((j.shot_inv_R hy).compose (P.B * l.Y t X * j.R X)).mono
    (by payfund []) ?_).congr (Eventually.of_forall fun z => ?_)
  · payfund [norm_mul_le (P.B * l.Y t X) (j.R X), l.pace_B X t P, (j.shot_R hX).norm_le]
  · dsimp only; rw [j.Y_eq hX z, ← mul_assoc, ← mul_assoc]; rfl

lemma silk_from (P : Frame) (hX : X ∈ l.S.dom) {c : R3 → R3}
    (hc : ∀ y ∈ l.S.dom, j.Shot (p.tierBudget 229100)⁻¹ c y 1) :
    j.Silk X P (fun y => l.Y t y (c y)) where
  absolute y hy k := ((j.shot_Y hy k).clm_apply (hc y hy k)).weaken (mul_one _).le
  changed y hy k := ((j.shot_BY P hX hy k).clm_apply (hc y hy k)).weaken (mul_one _).le

lemma silk_ray (hX : X ∈ l.S.dom) (P i) : j.Silk X P (l.ray t i) :=
  j.silk_from P hX (fun _ _ _ => (JetBoundAt.const _).weaken (norm_unitVec _).le)

lemma silk_wind (hX : X ∈ l.S.dom) (P) : j.Silk X P (l.wind t) :=
  j.silk_from P hX (fun _ => j.shot_amb)

namespace Silk

variable [FeeRule p] {j} {f} (h : j.Silk X P f) (s : j.Site X x)
include h s

lemma value : n.Quote x f (p.tierBudget 229200 * j.β) :=
  (j.slow (by payfund []) (fun _ hy => h.absolute _ (s.domain hy))).mono (by payfund [])

lemma changed_value :
    n.Quote x (fun z => P.B (f z)) (p.tierBudget 229200 * l.pace X t P) :=
  (j.slow (by payfund []) (fun _ hy => h.changed _ (s.domain hy))).mono (by payfund [])

lemma deriv : n.Quote x (D f) (p.tierBudget 229200 * l.dim) :=
  (j.slow (by payfund []) (fun _ hy => (h.absolute _ (s.domain hy)).fderiv
    l.h_pos j.ord (by payfund []))).mono (by payfund [j.norm_low])

lemma hess : n.Quote x (D (D f)) (p.tierBudget 229200 * l.dim) :=
  (j.slow (by payfund []) (fun _ hy =>
    ((h.absolute _ (s.domain hy)).fderiv l.h_pos j.ord (by payfund [])).fderiv
      l.h_pos j.ord (by payfund []))).mono (by payfund [j.norm_low])

lemma acceleration :
    n.Quote x (fun z => P.B (D f z (f z))) (p.tierBudget 229300 * l.pace X t P * l.dim) := by
  have ha := j.slow (X := x) (by payfund []) (fun _ hy =>
    (h.changed _ (s.domain hy)).fderiv l.h_pos j.ord (by payfund []))
  refine ((ha.app (h.value s)).mono (by payfund [j.norm_low])).congr ?_
  intro z hz
  have hd := ((h.absolute _ (s.face hz)).diff l.h_pos j.ord (by payfund []))
  dsimp only
  rw [(P.B.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  rfl

lemma mismatch :
    n.Quote x (fun z => P.B (f z - f X))
      (p.tierBudget 229300 * l.pace X t P * l.dim) := by
  simp_rw [map_sub]
  let A := p.tierBudget 229200 * l.pace X t P * l.dim
  refine Panel.Quote.mono (A := p.tierBudget 227000 * A) ?_ (by unfold A; payfund [])
  have hX := (h.changed _ s.center).norm_le
  refine j.slow_sup (r := (p.tierBudget 229100)⁻¹) (by payfund []) fun z hz hy => ⟨?_, fun k => ?_⟩
  · exact (j.oscillation (by payfund []) h.changed s.room
      (s.near hy)).trans (by unfold A; payfund [s.plot_shift hz])
  · exact ((h.changed _ (s.domain hy) k).sub (JetBoundAt.const ((P.B ∘ f) X))).weaken
      (by unfold A; payfund [hX])

end Silk

variable [FeeRule p]

include j in
lemma quote_u {A}
    (hd : ∀ y, ‖y - x‖ ≤ 6 → y ∈ l.S.dom) (h : l.SpeedPrice n t x A) :
    n.Quote x (l.u t) (p.tierBudget 227200 * A) := by
  rw [l.u_eq]
  exact ((j.quote_Y hd).app h.1).mono (by payfund [h.1.nonneg])

namespace Site

variable {j} (s : j.Site X x) {A}
include s

lemma u_changed (P : Frame) (h : l.SpeedPrice n t x A) :
    n.Quote x (fun y => P.B (l.u t y)) (p.tierBudget 229200 * l.pace X t P * A) := by
  rw [l.u_eq]
  have hb := j.slow (by payfund []) (fun _ hy => j.shot_BY P s.center (s.domain hy))
  exact (hb.app h.1).mono (by payfund [h.1.nonneg])

lemma Du [KernelTheory] (h : l.SpeedPrice n t x A) :
    n.Quote x (D (l.u t)) (p.tierBudget 229300 * A) := by
  have hd : n.Quote x (D (l.Y t)) (p.tierBudget 229200) :=
    (j.slow (by payfund []) (fun _ hy => (j.shot_Y (s.domain hy)).fderiv
      l.h_pos j.ord (by payfund []))).mono (by payfund [j.norm_low])
  refine (Panel.Quote.columns (A := p.tierBudget 229250 * A) ?_).mono
    (by payfund [h.1.nonneg])
  intro v hv
  have hc := ((j.quote_Y (fun _ => s.domain)).app (h.2.eval v)).add
    ((hd.eval v).app h.1)
  refine (hc.mono (by payfund [hv, h.1.nonneg])).congr ?_
  intro y hy
  have hm := s.face hy
  rw [l.u_eq]
  exact D_apply ((j.shot_Y hm).diff l.h_pos j.ord (by payfund []))
    (show DifferentiableAt ℝ (l.selfVec t) y from
      (l.diff_pull j.snap.time hm l.L_pos).const_smul p.V) v

end Site

end Now

/-! ### Cruder estimates -/

namespace Now
variable (j : l.Now n t)

private lemma cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {r A} (hr : (p.tierBudget 230000)⁻¹ ≤ r) (h : j.Shot r f y A) :
    JetBoundAt 1 2 p.V⁻¹ f y A := by
  exact h.unstretched l.h_pos j.ord _ (by payfund [j.norm_low, hr])

include j

lemma pre_jet (hy : y ∈ l.S.dom) :
    JetBoundAt 1 2 p.V⁻¹ (l.pre t) y (p.tierBudget 299100) := by
  have hc : ‖transpCLM (n := 3) (m := 3) ℝ‖ ≤ 1 := norm_transpCLM_le
  exact (((j.cell (by payfund []) (j.shot_J hy)).map (transpCLM ℝ)).const_smul
    l.adjust).weaken (by payfund [hc])

lemma co_jet (hy : y ∈ l.S.dom) :
    JetBoundAt 1 2 p.V⁻¹ (l.co t) y (p.tierBudget 299100) := by
  have he : l.co t = fun y => (p.a⁻¹ * p.V) • l.Y t y := by
    funext y
    rw [Y, Screen.Y, smul_smul, mul_assoc, mul_inv_cancel₀ (by payfund []), mul_one]; rfl
  rw [he]
  exact ((j.cell (by payfund []) (j.shot_Y hy)).const_smul _).weaken (by payfund [])

lemma Z_jet (hy : y ∈ l.S.dom) (b) :
    JetBoundAt 1 2 p.V⁻¹ (l.Z b t) y (p.tierBudget 299200) := by
  have hs : ContDiffAt ℝ (1 : ℕ) (l.Φ t) y := (l.smooth_Φ t hy).of_le (by decide)
  have hr : jetSeminorm 1 2 p.V⁻¹ (l.Φ t) y ≤ 1 := by
    refine jetSeminorm_le_fderiv.trans ?_
    rw [jetNorm_zero_order, (l.has_Φ t hy).fderiv, max_eq_right (by payfund [])]
    payfund [(j.shot_J hy).norm_le]
  cases b
  · have hm := (l.crude_m j.snap.time (l.Φ t y)).mono (l := 1) (τ := 2)
      (by decide) (by norm_num) le_rfl
    exact ((j.pre_jet hy).clm_apply (hm.comp' hs hr)).weaken (by payfund [])
  · have hc := (l.crude_curl j.snap.time (l.Φ t y)).mono (l := 1) (τ := 2)
      (by decide) (by norm_num) le_rfl
    exact ((j.co_jet hy).clm_apply (hc.comp' hs hr)).weaken (by payfund [])

lemma leak (s : j.Site X x) (b) : n.Quote x (l.leak b t) l.dim := by
  refine Panel.negligible (by payfund []) (fun y hy => ?_)
  have hy := s.face hy
  have he := l.driven.err_tiny j.snap.time hy
  cases b
  · exact (ContinuousLinearMap.le_opNorm (l.pre t y) (l.err t (l.S.place l.F t y))).trans
      (by payfund [he, (j.pre_jet hy).norm_le])
  · exact (ContinuousLinearMap.le_opNorm (l.co t y) (curl (l.err t) (l.S.place l.F t y))).trans
      (by payfund [he, (j.co_jet hy).norm_le])

end Now

lemma Z_slope (l : Scene p) (ht : t ∈ l.I) (hX : l.d.Room X)
    (hx : x ∈ ball X 200) (hy : y ∈ ball X 200) (b) :
    ‖l.Z b t y - l.Z b t x‖ ≤ p.tierBudget 299300 * ‖y - x‖ := by
  obtain ⟨j⟩ := l.now (Panel.basicPanel p) ht (fun h => (h rfl).elim)
  have hd : JetBoundOn 1 2 p.V⁻¹ (l.Z b t) (ball X 200) (p.tierBudget 299200) :=
    fun _ hz => j.Z_jet (hX hz) b
  exact (hd.norm_sub_le (by payfund []) le_rfl (convex_ball _ _) hy hx).trans
    (mul_le_mul_of_nonneg_right (by payfund []) (norm_nonneg _))

end Scene
end

/-! ## Flake estimate -/

open IBP Scene

variable {p : TierBudgets}

namespace Panel.Quote
variable {n : Panel p} {x : R3} {A B : ℝ}
variable {f g : R3 → R3}

lemma coefficient [Purse p] {m : R3 → Mat 3 3} (hm : n.Quote x m A) (b) :
    n.Quote x (fun z => coeff b (m z)) (p.tierBudget 1 * A) := by
  cases b
  · exact hm.transp.mono (by payfund [hm.nonneg])
  · have he : ‖(1 : Mat 3 3)‖ ≤ 1 :=
      norm_one.le
    have hh := (hm.trace.smul (n.const x (1 : Mat 3 3))).sub hm
    exact hh.mono (by payfund [hm.nonneg, he])

lemma low [Purse p] {u : R3 → R3} (hu : n.Quote x (D u) A)
    (hf : n.Quote x f B) (b) :
    n.Quote x (fun z => lowOne b u z (f z)) (p.tierBudget 2 * A * B) :=
  ((hu.trace.smul hf).sub ((hu.coefficient b).app hf)).mono
    (by payfund [hu.nonneg, hf.nonneg])

lemma snow (hf : n.Quote x f A) (P : Frame) (w) :
    n.Quote x (fun z => P.law p w • f z) (256 / P.vol * A) :=
  (hf.csmul _).mono (mul_le_mul_of_nonneg_right (P.law_bound p w) hf.nonneg)

variable {P : Frame}

lemma grad (hf : n.Quote x (fun z => P.B (f z)) A) (w) :
    n.Quote x (fun z => D (P.law p) w (f z)) (p.tierBudget 156002 / P.vol * A) := by
  unfold D
  rw [P.grad]
  exact hf.map_le _ (P.grad_bound p _)

lemma hess (hf : n.Quote x (fun z => P.B (f z)) A)
    (hg : n.Quote x (fun z => P.B (g z)) B) (w) :
    n.Quote x (fun z => D (D (P.law p)) w (f z) (g z))
      (p.tierBudget 156002 / P.vol * A * B) := by
  simp only [D, P.hess]
  exact (hf.map_le _ (P.hess_bound p _)).app hg

end Panel.Quote

namespace Scene

variable [FeeRule p] [Purse p]
variable {l : Scene p} {n : Panel p} {t : ℝ} {j : l.Now n t} {X x : R3} {P : Frame}

namespace Now.Silk

variable {u : R3 → R3} (h : j.Silk X P u) (s : j.Site X x)
include h s

variable {f : R3 → R3} {H : ℝ}

private lemma low2tail (hf : n.Quote x f H) (w : R3) (b) :
    n.Quote x (fun z => P.law p w •
        (coeff b (D u z) (coeff b (D u z) (f z)) -
          coeff b (D (D u) z (u z)) (f z)))
      (p.tierBudget 229300 * l.dim * H / P.vol) := by
  have h1 := (h.deriv s).coefficient b
  have h2 := ((h.hess s).app (h.value s)).coefficient b
  exact (((h1.app (h1.app hf)).sub (h2.app hf)).snow P w).mono
    (by payfund [hf.nonneg])

lemma low2 (hf : n.Quote x f H) (w : R3) (b) :
    n.Quote x (fun z => lowTwo b u (P.law p) w z (f z))
      (p.tierBudget 229400 * l.pace X t P * l.dim * H / P.vol) := by
  have h1 := ((h.acceleration s).grad w).smul hf
  have h2 := (((h.changed_value s).grad w).csmul 2).smul (((h.deriv s).coefficient b).app hf)
  exact ((h1.sub h2).add (h.low2tail s hf w b)).mono (by payfund [hf.nonneg])

omit [Purse p] in
lemma shift_hess (w) :
    let L := D (D (P.law p)) w
    n.Quote x (fun z => l.visc * L (u z) (u z) - L (u X) (u X))
      (p.tierBudget 229400 * l.pace X t P ^ 2 * l.dim / P.vol) := by
  have hx := (h.changed _ s.center).norm_le
  have hf := h.changed_value s
  have he := h.mismatch s
  have hr : |l.visc - 1| ≤ l.dim := l.driven.visc.trans (by payfund [])
  have hc : n.Quote x (fun _ => P.B (u X)) (p.tierBudget 229100 * l.pace X t P) :=
    (n.const _ _).mono hx
  dsimp only
  refine (((((hf.hess hf w).csmul (l.visc - 1)).add (he.hess hf w)).add
    (Panel.Quote.hess (f := fun _ => u X) hc he w)).mono (by payfund [hr])).congr ?_
  intro z _
  dsimp only
  rw [map_sub, sub_apply, map_sub, smul_eq_mul, sub_mul, one_mul]
  abel

end Now.Silk

/-- Quotes needed at any source. If recording the response term
(`note`, used only on the impulse), no quote required on velocity. -/
structure Bid (l : Scene p) (n : Panel p) (note : Bool) (t : ℝ)
    (x : R3) (H F : ℝ) : Prop where
  pair : l.PairPrice n t x H
  one : 1 ≤ H
  error : l.dim ≤ F
  speed : note = false → l.SpeedPrice n t x F

namespace Bid

variable {note : Bool} {H F : ℝ}
variable (h : l.Bid n note t x H F) (s : j.Site X x)
include h s

lemma breeze (b) (P : Frame) (w) :
    n.Quote x (l.breeze b X t P w)
      (p.tierBudget 229400 * l.pace X t P * l.dim * H / P.vol) := by
  have c := j.silk_wind s.center P
  exact ((((c.mismatch s).grad w).smul (h.pair b)).add
    (((c.deriv s).low (h.pair b) b).snow P w)).mono (by payfund [h.one])

lemma swirl (b) (P : Frame) (i w) :
    n.Quote x (l.swirl b X t P i w)
      (p.tierBudget 229500 * l.pace X t P ^ 2 * l.dim * H / P.vol) := by
  have c := j.silk_ray s.center P i
  have hv : |l.visc| ≤ 2 := by
    have hd : |l.visc - 1| ≤ 1 := l.driven.visc.trans (by payfund [])
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  exact (((c.shift_hess s w).smul (h.pair b)).add
    ((c.low2 s (h.pair b) w b).csmul l.visc)).mono (by payfund [hv, h.one])

variable [KernelTheory]

lemma self_term {b} (hn : note = true → b = false) (P : Frame) (w) :
    n.Quote x (fun z =>
      l.pushed b t (P.law p) w z - P.law p w • l.taken note t z)
      (p.tierBudget 229400 * l.pace X t P * F * H / P.vol) := by
  cases note
  · have hd := h.speed rfl
    simp only [taken, Bool.false_eq_true, ↓reduceIte, smul_zero, sub_zero]
    cases b
    · exact (((j.quote_u (fun _ => s.domain) hd).cross (h.pair true)).snow P w).mono
        (by payfund [h.one, h.error])
    · exact ((((s.u_changed P hd).grad w).smul (h.pair true)).add
        (((s.Du hd).low (h.pair true) true).snow P w)).mono
          (by payfund [h.one, h.error])
  · simp only [hn rfl, taken, pushed, Bool.false_eq_true, ↓reduceIte, sub_self]
    exact (n.const _ 0).mono (by rw [norm_zero]; payfund [h.one, h.error])

omit h s [Purse p] [FeeRule p] [KernelTheory] in
private lemma pace_sq :
    l.pace X t P ^ 2 ≤ 2 * (1 + PM.speed P.cov (l.Y t X)) := by
  unfold pace
  nlinarith [Real.sq_sqrt (P.speed_nonneg (l.Y t X)),
    sq_nonneg (Real.sqrt (PM.speed P.cov (l.Y t X)) - 1)]

lemma flake {b} (hn : note = true → b = false) (P : Frame) {w}
    (hw : w ∈ P.point '' disk p) :
    n.Quote x (l.flake b note X t P w)
      (p.tierBudget 229600 * (1 + PM.speed P.cov (l.Y t X)) * F * H / P.vol) := by
  have hd := (h.pair b).csmul (P.defect p (l.Y t X) (l.wind t X) w)
  have hc := Panel.Quote.three (fun i => h.swirl s b P i w)
  have hb := h.breeze s b P w
  have hu := h.self_term s hn P w
  have he := (j.leak s b).snow P w
  refine ((((hd.add hc).add hb).add hu).add he).mono ?_
  obtain ⟨_, hz, rfl⟩ := hw
  payfund [P.defect_bound p (l.Y t X) (l.wind t X) hz, h.one, h.error,
    P.speed_nonneg (l.Y t X), pace_sq (l := l) (X := X) (t := t) (P := P)]

end Bid
end Scene

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
