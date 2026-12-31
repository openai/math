module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Short transverse propagation test

Tool for Hm3, based on V.M3 (also the red-tip crossing there, as in V.I2).

The forcing is the oscillatory spacetime test `start` localized on a monad. Propagate along
a short Hamiltonian arc `P`. Our approximation to an inverse under the wave operator
(or its transpose) is `u`. Its image is `start` minus an analogous terminal test, up to
negligible error on `F`. For a passage through a singularity the terminal test misses
`F` (acting on a wedge).

Here we use an auxiliary flow parameter `s` instead of splitting roots for each launch time.
Thus `u` is a single integral of oscillatory tests. This module defines the output,
called a shard, including control of the phase and amplitude in this representation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open WJ MeasureTheory

@[expose] public section

/-- Wavelength regime. -/
structure Mid (ω : Scale) (b : Hy ℝ) : Prop where
  pos : Ev (0 < b)
  small : b ≺[ω.sub] 1
  lower : 1 ≲[ω.poly] b

variable {ι : Type}

/-- Differential operator P=A∂²+B∂+C (negative residual; no symmetry or normalization
assumed here), or its formal transpose if `τ`. -/
def crossOp [Fintype ι] (τ : Bool) (e : V 4 → LC ι ℂ) (u : V 4 → ι → ℂ)
    (x : V 4) : ι → ℂ :=
  match τ with
  | false => -(e x).resid (j2 u x)
  | true =>
    (∑ i, ∑ j, pd j (pd i (fun y => (e y).a i j • u y)) x) -
    (∑ i, pd i (fun y => ((e y).b i)ᵀ *ᵥ u y) x) +
    (e x).cᵀ *ᵥ u x

/-- Amplitude-phase data of the test. -/
structure Wavelet (ι : Type) where
  r : V 5 → ι → ℂ
  φ : V 5 → ℝ

def start (b : ℝ) (ξ : V 4 → ℝ) (c : V 4 → ι → ℂ) (x : V 4) : ι → ℂ :=
  Complex.exp (Complex.I * ((b⁻¹ : ℝ) : ℂ) * (ξ x : ℂ)) • c x

namespace Wavelet

variable (w : Wavelet ι)

def q (b : ℝ) (z : V 5) : ι → ℂ :=
  Complex.exp (Complex.I * ((b⁻¹ : ℝ) : ℂ) * (w.φ z : ℂ)) • w.r z

def u [Fintype ι] (P : Passage) (b : ℝ) (x : V 4) : ι → ℂ :=
  (-Complex.I * (P.σ : ℂ) * (b : ℂ)) • ∫ s in Set.Icc 0 P.H, w.q b (tx s x)

def err [Fintype ι] (P : Passage) (τ : Bool) (e : V 4 → LC ι ℂ)
    (b : ℝ) (x : V 4) : ι → ℂ :=
  crossOp τ e (w.u P b) x - w.q b (tx 0 x) + w.q b (tx P.H x)

end Wavelet

structure TinyJet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : Scale) (k : ℕ) (f : Hy (E → F))
    (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  tiny : jnorm k f x ≺[ω.poly] 1

variable [Fintype ι]

structure Shard (ω : Scale) (P : Passage) (τ : Bool) (L : Set ℕ) (F : Hy (Set (V 4)))
    (e : Hy (V 4 → LC ι ℂ)) (b : Hy ℝ) (ξ : Hy (V 4 → ℝ)) (c : Hy (V 4 → ι → ℂ))
    (w : Hy (Wavelet ι)) : Prop where
  launch : Ev (∀ x, w.q b (tx 0 x) = start b ξ c x)
  supp (z : Hy (V 5)) : P.Here z → Ev (z ∈ tsupport w.r) → P.Halo z
  tracks (z : Hy (V 5)) : P.Here z → Ev (z ∈ tsupport w.r) →
    ‖cov w.φ z - P.p (z 0)‖ ≺ 1
  jet_r (n : ℕ) (_ : n ∈ L) (z : Hy (V 5)) : P.Here z →
    JetAt ω.poly (n+2) 1 w.r z
  jet_q (n : ℕ) (_ : n ∈ L) (z : Hy (V 5)) : P.Here z →
    JetAt ω.poly (n+2) 1 (w.q b) z
  jet_φ (n : ℕ) (_ : n ∈ L) (z : Hy (V 5)) : P.Here z → Ev (z ∈ tsupport w.r) →
    JetAt ω.poly (n+2) 1 w.φ z
  supp_u (x : Hy (V 4)) : Ev (x ∈ tsupport (w.u P b)) →
    ∃ s : Hy ℝ, P.Halo (tx s x)
  jet_u (n : ℕ) (_ : n ∈ L) (x : Hy (V 4)) : JetAt ω.poly (n+2) 1 (w.u P b) x
  error (n : ℕ) (_ : n ∈ L) (x : Hy (V 4)) : Ev (x ∈ F) →
    TinyJet ω n (w.err P τ e b) x

/-- Full all-order symbol bounds at a clean point. -/
structure Clean (ω : Scale) (w : Hy (Wavelet ι)) (z : Hy (V 5)) : Prop where
  r : AllJetAt ω.sub 1 w.r z
  φ : Ev (z ∈ tsupport w.r) → AllJetAt ω.sub 1 w.φ z

/-- Symbol bounds after restriction to a curve. For a comoving readout at the tip. -/
structure Gentle (ω : Scale) (k : ℕ) (w : Hy (Wavelet ι))
    (z : Hy (ℝ → V 5)) (t : Hy ℝ) : Prop where
  r (l : List (Fin 5)) (_ : l.length ≤ k) : AllJetAt ω.sub 1 (pds l w.r ∘ z) t
  φ (l : List (Fin 5)) (_ : l.length ≤ k) : Ev (z t ∈ tsupport w.r) →
    AllJetAt ω.sub 1 (pds l w.φ ∘ z) t

namespace Mid
open scoped Ultra.Grow

variable {ω : Scale} {b : Hy ℝ} (h : Mid ω b)
include h

theorem poly : b ≐[ω.poly] 1 := by ugrow [h.small, h.lower, ω.sub_le]

theorem props : Ev (0 < b) ∧ b ≺[ω.sub] 1 ∧ b ≐[ω.poly] 1 :=
  ⟨h.pos, h.small, h.poly⟩

theorem scale_eq : Huge 0 (b⁻¹) ∧ Budget.poly 0 (b⁻¹) = ω.poly ∧
    Budget.subpow 0 (b⁻¹) = ω.sub :=
  ω.huge.scale_eq (by ugrow [h.pos]) (by ugrow [h.small, h.pos])
    (by ugrow [h.lower])

theorem poly_strict {x y : Hy ℝ} (hxy : x ≲[ω.poly] y) (hy : Ev (y ≠ 0)) :
    ∃ n : ℕ, b ^ n * x ≺[ω.sub] y := by
  let s : Scale := ⟨b⁻¹, h.scale_eq.1⟩
  rw [← h.scale_eq.2.1] at hxy
  obtain ⟨n, hn⟩ := s.poly_iff.mp hxy
  change Ev (|x| ≤ b⁻¹ ^ n * |y|) at hn
  refine ⟨n+1, ?_⟩
  ugrow [hn, h.small, h.pos, hy,
    show Ev (b⁻¹ ^ n = (b ^ n)⁻¹) from .of_forall (inv_pow ..),
    show Ev (b ^ (n+1) = b ^ n * b) from .of_forall (pow_succ ..),
    show Ev (0 < b ^ n) from h.pos.mono fun p => pow_pos p _]

theorem negl {x y : Hy ℝ} (hy : Ev (y ≠ 0))
    (hx : ∀ n : ℕ, x ≲[ω.sub] b ^ n * y) : x ≺[ω.poly] y := by
  intro g
  obtain ⟨n, hn⟩ := h.poly_strict g (by ugrow [hy, g])
  exact hn (hx n)

theorem negl_of_poly {x A : Hy ℝ} (hA : A ≲[ω.poly] 1)
    (hx : ∀ n : ℕ, x ≲[ω.sub] b ^ n * A) : x ≺[ω.poly] 1 := by
  obtain ⟨n, hn⟩ := h.poly_strict hA (.of_forall one_ne_zero)
  exact h.negl (.of_forall one_ne_zero) fun m => by
    ugrow [hx (n+m), hn, show Ev (b ^ (n+m) = b ^ n * b ^ m) from .of_forall (pow_add ..)]

end Mid

end

/-! ## The transpose pairing -/

open scoped _root_.ContDiff FastInstances.Normed

variable {ι : Type} [Fintype ι]

structure SameIntegral (f g : V 4 → ℂ) : Prop where
  left : Integrable f
  right : Integrable g
  eq : ∫ x, f x = ∫ x, g x

theorem SameIntegral.add {f g f' g' : V 4 → ℂ}
    (h : SameIntegral f g) (h' : SameIntegral f' g') :
    SameIntegral (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.left.add h'.left, h.right.add h'.right, by
    rw [integral_add h.left h'.left, integral_add h.right h'.right, h.eq, h'.eq]⟩

theorem SameIntegral.sum {f g : ι → V 4 → ℂ} (h : ∀ i, SameIntegral (f i) (g i)) :
    SameIntegral (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).left,
    integrable_finsetSum _ fun i _ => (h i).right,
    by
      rw [integral_finsetSum _ (fun i _ => (h i).left),
          integral_finsetSum _ (fun i _ => (h i).right)]
      exact Finset.sum_congr rfl fun i _ => (h i).eq⟩

variable {S : Set (V 4)} {u v : V 4 → ι → ℂ} {n : ℕ∞ω}

@[expose] public def dotL : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℂ :=
  bundle₂ dotProduct add_dotProduct (fun _ r _ => smul_dotProduct r _ _)
    dotProduct_add (fun _ r _ => dotProduct_smul r _ _)

def HereCD (S : Set (V 4)) (n : ℕ∞ω) (u : V 4 → ι → ℂ) :=
  ∀ x ∈ S, ContDiffAt ℝ n u x

theorem HereCD.all (hv : HereCD S n v) (sv : tsupport v ⊆ S) (x : V 4) :
    ContDiffAt ℝ n v x := by
  by_cases h : x ∈ S
  · exact hv x h
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hx => h (sv hx)))

theorem HereCD.pd {m : ℕ∞ω} (hu : HereCD S n u) (i : Fin 4) (h : m+1 ≤ n) :
    HereCD S m (pd i u) := fun x hx => (hu x hx).pd i h

theorem HereCD.mono {m : ℕ∞ω} (hu : HereCD S n u) (h : m ≤ n) :
    HereCD S m u := fun x hx => (hu x hx).of_le h

theorem intDot (hS : IsCompact S) {m : ℕ∞ω}
    (hu : HereCD S n u) (hv : HereCD S m v) (sv : tsupport v ⊆ S) :
    Integrable fun x => u x ⬝ᵥ v x := by
  have hs : Function.support (fun x => u x ⬝ᵥ v x) ⊆ S := by
    intro x hx
    by_contra h
    apply hx
    change u x ⬝ᵥ v x = _
    rw [image_eq_zero_of_notMem_tsupport (fun h' => h (sv h')), dotProduct_zero]
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_)
    (HasCompactSupport.of_support_subset_isCompact hS hs)
  intro x
  by_cases h : x ∈ S
  · exact (dotL.continuous.continuousAt.comp (hu x h).continuousAt).clm_apply
      (hv x h).continuousAt
  · exact continuousAt_const.congr ((notMem_tsupport_iff_eventuallyEq.mp
      (fun hx => h (closure_minimal hs hS.isClosed hx))).symm)

theorem pd_swap (hS : IsCompact S) (i : Fin 4)
    (hu : HereCD S 1 u) (hv : HereCD S 1 v) (sv : tsupport v ⊆ S) :
    SameIntegral (fun x => pd i u x ⬝ᵥ v x) (fun x => -(u x ⬝ᵥ pd i v x)) := by
  have i₁ := intDot hS (n := 0) (hu.pd i (by decide)) hv sv
  have i₂ := intDot hS (m := 0) hu (hv.pd i (by decide))
    ((tsupport_fderiv_apply_subset ..).trans sv)
  refine ⟨i₁, i₂.neg, ?_⟩
  rw [integral_neg]
  apply Eq.symm
  rw [neg_eq_iff_eq_neg]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := dotL (ι := ι)) (f := u) (g := v) (v := Pi.single i 1) i₁ i₂ (intDot hS hu hv sv)
    (fun x hx => (hu x (sv hx)).differentiableAt one_ne_zero)
    (fun x _ => (hv.all sv x).differentiableAt one_ne_zero)

theorem pd2_swap (hS : IsCompact S) (i j : Fin 4)
    (hu : HereCD S 2 u) (hv : HereCD S 2 v) (sv : tsupport v ⊆ S) :
    SameIntegral (fun x => pd i (pd j u) x ⬝ᵥ v x) (fun x => u x ⬝ᵥ pd j (pd i v) x) := by
  have h := pd_swap hS i (hu.pd j (by decide)) (hv.mono (by decide)) sv
  have h' := pd_swap hS j (hu.mono (by decide)) (hv.pd i (by decide))
    ((tsupport_fderiv_apply_subset ..).trans sv)
  exact ⟨h.left, integrable_neg_iff.mp h'.right, by
    rw [h.eq, integral_neg, h'.eq, integral_neg, neg_neg]⟩

@[expose] public def mtL : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  bundle₂ (fun m u => mᵀ *ᵥ u)
    (fun _ _ _ => by rw [Matrix.transpose_add, Matrix.add_mulVec])
    (fun _ _ _ => by rw [Matrix.transpose_smul, Matrix.smul_mulVec])
    (fun _ _ _ => Matrix.mulVec_add ..) (fun _ _ _ => Matrix.mulVec_smul ..)

public theorem mt_pair (m : Matrix ι ι ℂ) (a b : ι → ℂ) :
    m *ᵥ a ⬝ᵥ b = a ⬝ᵥ mᵀ *ᵥ b := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem mt_cd {m : V 4 → Matrix ι ι ℂ} (hm : ∀ x ∈ S, ContDiffAt ℝ n m x)
    (hv : HereCD S n v) :
    HereCD S n (fun x => (m x)ᵀ *ᵥ v x) := fun x hx =>
  ((mtL (ι := ι)).contDiff.comp_contDiffAt x (hm x hx)).clm_apply (hv x hx)

theorem mt_support (m : V 4 → Matrix ι ι ℂ) :
    tsupport (fun x => (m x)ᵀ *ᵥ v x) ⊆ tsupport v := by
  apply closure_mono
  intro x hx hv
  exact hx (by dsimp; rw [hv, Matrix.mulVec_zero])

variable {e : V 4 → LC ι ℂ}

theorem same (hS : IsCompact S)
    (he : ∀ x ∈ S, ContDiffAt ℝ 2 e x)
    (hu : HereCD S 2 u) (hv : HereCD S 2 v) (sv : tsupport v ⊆ S) :
    SameIntegral (fun x => crossOp false e u x ⬝ᵥ v x)
      (fun x => u x ⬝ᵥ crossOp true e v x) := by
  simp only [crossOp, LC.resid, neg_neg, boxJet, LC.lower, add_dotProduct, dotProduct_add,
    sub_eq_add_neg, dotProduct_neg, sum_dotProduct, dotProduct_sum, ← Finset.sum_neg_distrib,
    ← add_assoc]
  refine SameIntegral.add (SameIntegral.add (SameIntegral.sum fun i =>
    SameIntegral.sum fun j => ?_) (SameIntegral.sum fun i => ?_)) ?_
  · simp only [smul_dotProduct, ← dotProduct_smul]
    refine pd2_swap hS i j hu (fun x hx =>
      (contDiffAt_matrix.mp (he x hx).fst i j).smul (hv x hx)) ?_
    refine Set.Subset.trans (closure_mono ?_) sv
    intro x hx h
    exact hx (by dsimp; rw [h, smul_zero])
  · simp only [mt_pair]
    refine pd_swap hS i (hu.mono (by decide)) ((mt_cd (fun x hx =>
      contDiffAt_pi.mp (he x hx).snd.fst i) hv).mono (by decide))
      ((mt_support _).trans sv)
  · simp only [mt_pair]
    have h := intDot hS hu (mt_cd (m := fun x => (e x).c)
      (fun x hx => (he x hx).snd.snd) hv) ((mt_support _).trans sv)
    exact ⟨h, h, rfl⟩

public theorem integral_crossOp
    (hc : HasCompactSupport v)
    (he : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 e x)
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 v x) :
    ∫ x, crossOp false e u x ⬝ᵥ v x =
      ∫ x, u x ⬝ᵥ crossOp true e v x :=
  (same hc he hu hv .rfl).eq

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
