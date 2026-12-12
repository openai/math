module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingBoundaryEstimates
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingLocalCurrent
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Single-valued functions for two waves
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open Matrix FiberVariation Set
variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

namespace FormPair
variable (D : FormPair C)

def H (p : ℤ) (x : Y) := high C.B p (C.F x) (D.γ x)
def L (p : ℤ) (x : Y) := low C.B p (C.F x) (D.γ x)
def φ (p : ℤ) := Function.extend C.z (fun x => C.B.h (D.L p x) (D.L p x)) 0
def b (x : Y) := star (D.R.a x)
def ψ := Function.extend C.z (fun x => C.B.h (D.b x) (D.γ x)) 0

def W (p : ℤ) (z : ℂ) := ∂ₚ (D.φ p) z + D.ψ z

def corrFn := Function.extend C.z (fun x => corr C.B (D.t x) (D.u x)) 0

def localCurrent (p : ℤ) (y : ℂ → Y) : LocalCurrent n := ⟨C.B, C.F ∘ y, p, D.γ ∘ y, D.b ∘ y⟩

variable [TopologicalSpace Y] {D} (h : C.Good) (d : D.Sound)
include h d

namespace Sound

variable {p : ℤ} {z : ℂ} {y : ℂ → Y}

omit d in
lemma smooth_aux {a : Y → n → ℂ} (hy : Branch C.z y z)
    (ha : ∀ z, Branch C.z y z → DifferentiableAt ℂ (a ∘ y) z) :
    ContDiffAt ℝ ∞ (a ∘ y) z :=
  ((analyticAt_iff_eventually_differentiableAt.mpr
    ((branch_near h hy).mono ha)).contDiffAt).restrict_scalars ℝ

lemma smooth (hy : Branch C.z y z) : ContDiffAt ℝ ∞ (D.γ ∘ y) z := by
  have ho : IsOpen {z | Branch C.z y z} :=
    isOpen_iff_mem_nhds.mpr fun z => branch_near h
  apply ContDiffOn.contDiffAt _ (ho.mem_nhds hy)
  rw [contDiffOn_infty_iff_fderiv_of_isOpen ho, contDiffOn_clm_apply]
  refine ⟨fun z hz => (d.d hz).1.differentiableWithinAt, fun v => ?_⟩
  let g := fun z => v • D.A.a (y z) - star (v • D.R.a (y z))
  refine ContDiffOn.congr (f := g) (fun z hz => ?_) (fun z hz => (d.d hz).2 v)
  exact (((smooth_aux h hz (fun _ => d.left.hol)).const_smul v).sub
    (smooth_star ((smooth_aux h hz (fun _ => d.right.hol)).const_smul v))).contDiffWithinAt

omit h in
lemma dp (hy : Branch C.z y z) : ∂ₚ (D.γ ∘ y) z = D.A.a (y z) := by
  simp [dd, ddL_def, (d.d hy).2, ddI, star_smul, smul_smul]
  module

omit h in
lemma dm (hy : Branch C.z y z) : ∂ₘ (D.γ ∘ y) z = -D.b (y z) := by
  simp [dd, ddL_def, (d.d hy).2, ddI, star_smul, smul_smul, b]
  module

lemma ok (p) (hy : Branch C.z y z) : (D.localCurrent p y).Ok C.w z where
  anti _ := h.anti _
  hor := h.horizontal hy
  smooth := d.smooth h hy
  sm_b := smooth_star (smooth_aux h hy (fun _ => d.right.hol))
  dm := d.dm hy
  dp := by
    change ∂ₚ (fun z => star ((D.R.a ∘ y) z)) z = 0
    rw [dd_star, Bool.not_false, dm_zero (d.right.hol hy), star_zero]

lemma oks (p) (hy : Branch C.z y z) :
    ∀ᶠ z in 𝓝 z, (D.localCurrent p y).Ok C.w z :=
  (branch_near h hy).mono fun _ => d.ok h p

lemma high_agrees (p) : C.Agrees (D.H p) := by
  intro x y e
  rw [FormPair.H, h.flag x y e, d.agrees x y e]
  exact high_push (h.anti x).1 (h.isom x y e)

lemma low_agrees (p) : C.Agrees (D.L p) := agree_sub d.agrees (d.high_agrees h p)

lemma φ_val (p x) : D.φ p (C.z x) = C.B.h (D.L p x) (D.L p x) := by
  apply Function.FactorsThrough.extend_apply
  exact fun _ _ => desc_h h (d.low_agrees h p) (d.low_agrees h p)

lemma ψ_val (x) : D.ψ (C.z x) = C.B.h (D.b x) (D.γ x) := by
  apply Function.FactorsThrough.extend_apply
  exact fun _ _ => desc_h h (agree_star h d.right.agrees) d.agrees

lemma corr_val (x) : D.corrFn (C.z x) = corr C.B (D.t x) (D.u x) := by
  apply Function.FactorsThrough.extend_apply
  exact fun _ _ e => congrArg₂ (· + ·) (desc_h h (d.u h) (d.res h) e) (desc_h h d.t (d.u h) e)

lemma φ_there (p) (hy : Branch C.z y z) :
    D.φ p =ᶠ[𝓝 z] (D.localCurrent p y).φ := by
  filter_upwards [hy.2] with z hz
  exact (congrArg _ hz.symm).trans (d.φ_val h p (y z))

lemma there (p) (hy : Branch C.z y z) :
    D.W p =ᶠ[𝓝 z] (D.localCurrent p y).W := by
  filter_upwards [hy.2, dd_congr' false (d.φ_there h p hy)] with z hz he
  exact congrArg₂ (· + ·) he ((congrArg _ hz.symm).trans (d.ψ_val h (y z)))

lemma corr_there (hy : Branch C.z y z) :
    D.corrFn =ᶠ[𝓝 z] fun z => corr C.B (D.t (y z)) (D.u (y z)) := by
  filter_upwards [hy.2] with z hz
  exact (congrArg _ hz.symm).trans (d.corr_val h (y z))

lemma φ_smooth (p x) : ContDiffAt ℝ ∞ (D.φ p) (C.z x) := by
  obtain ⟨y, hy, -⟩ := branch h x
  exact (d.ok h p hy).φ_sm.congr_of_eventuallyEq (d.φ_there h p hy)

lemma W_smooth (p x) : ContDiffAt ℝ ∞ (D.W p) (C.z x) := by
  obtain ⟨y, hy, -⟩ := branch h x
  exact (d.ok h p hy).W_sm.congr_of_eventuallyEq (d.there h p hy)

lemma corr_smooth (x) : ContDiffAt ℝ ∞ D.corrFn (C.z x) := by
  obtain ⟨y, hy, -⟩ := branch h x
  have hf := smooth_aux h hy (fun _ e => (d.left.derivative e).differentiableAt)
  have hu := smooth_aux h hy (fun _ e => (d.right.derivative e).differentiableAt)
  exact (corr_sm C.B ((d.smooth h hy).sub hf) (smooth_star hu)).congr_of_eventuallyEq
    (d.corr_there h hy)

lemma real (p x) : (∂ₘ (D.W p) (C.z x)).im = 0 := by
  obtain ⟨y, hy, -⟩ := branch h x
  rw [dd_congr _ (d.there h p hy)]
  exact LocalCurrent.real (d.oks h p hy)

lemma sign (ha : D.A.High p) (hr : D.R.High (C.w+1-p)) (hy : Branch C.z y z) :
    let c := -((-1:ℝ)^p * (∂ₘ (D.W p) z).re)
    0 ≤ c ∧ (c = 0 → HasDerivAt (D.H p ∘ y) (D.A.a (y z)) z) := by
  dsimp only
  have e : ∂ₚ (D.localCurrent p y).γ z = D.A.a (y z) := d.dp hy
  have eH : D.H p ∘ y = (D.localCurrent p y).H := rfl
  rewrite [dd_congr _ (d.there h p hy), ← e, eH]
  rewrite [show (-1:ℝ)^p = (-1:ℝ)^(D.localCurrent p y).p from
    congrArg ((-1:ℝ)^·) (show p = (D.localCurrent p y).p from rfl)]
  have hb : ReturnEstimates C.B (C.F (y z)) (p+1) (D.b (y z)) :=
    (low_star_iff (h.anti _) (by omega)).mpr (hr (y z)).1
  have ⟨hn, hd⟩ := LocalCurrent.signed (d.oks h p hy) (by rw [e]; exact (ha _).1) hb
  exact ⟨hn, fun h0 => LocalCurrent.deriv_high (d.ok h p hy) (hd h0).1 (hd h0).2⟩

lemma corr_filter (ha : D.A.High p) (hr : D.R.High (C.w+1-p)) (x) :
    D.φ p (C.z x) + D.corrFn (C.z x) =
      C.B.h (low C.B p (C.F x) (D.res x)) (low C.B p (C.F x) (D.res x)) := by
  rw [d.φ_val h, d.corr_val h]
  exact corr_filtered (h.anti x).1 (ha x).2
    ((low_star_iff (h.anti x) (by omega)).mpr (hr x).2)

omit h d [TopologicalSpace Y] in
lemma diff_eq (x) : D.R.differential D.A x =
    C.B.h (D.b x) (D.A.f x) - C.B.h (D.u x) (D.A.a x - D.A.df x) := by
  unfold Wave.differential
  simp [b, FormPair.u, OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing.h]

lemma ψ_shift (x) : D.ψ (C.z x) =
    D.R.differential D.A x + ∂ₚ D.corrFn (C.z x) +
    C.B.h (star ((D.R.a - D.R.df) x)) (D.res x) := by
  obtain ⟨y, hy, he⟩ := branch h x
  have hf := d.left.derivative hy
  have hu := d.right.derivative hy
  have dm : ∂ₘ (D.u ∘ y) (C.z x) = star (D.R.df x) := by
    change ∂ₘ (fun z => star ((D.R.f ∘ y) z)) _ = _
    rw [dd_star, Bool.not_true, dp_deriv hu, he]
  have dp : ∂ₚ (D.u ∘ y) (C.z x) = 0 := by
    change ∂ₚ (fun z => star ((D.R.f ∘ y) z)) _ = _
    rw [dd_star, Bool.not_false, dm_zero hu.differentiableAt, star_zero]
  have hs := shift C.B (d.d hy).1 hf.differentiableAt
    (u := D.u ∘ y) (hu.differentiableAt.restrictScalars ℝ).star dp (d.dm hy)
  rw [d.dp hy, dp_deriv hf, dm] at hs
  simp only [Function.comp_apply, he] at hs
  rewrite [d.ψ_val h, diff_eq, dd_congr _ (d.corr_there h hy), Pi.sub_apply, star_sub]
  exact hs
