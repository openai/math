module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tril
import OAI.Probability.Langlands.CovarianceDiagonalization
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tallying the response of a meter

Squared thermal speed per coordinate `r`, scalar probes. Charts
read off flat derivatives. Rectangular compression estimates for
picking out an individual tag; used in SR §§26,34.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cal Cov

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Response to heating a meter, at diagonal covariance with log radii `z`.
Includes the word speed factor, so in units of the actual assay rewards,
not normalized. -/
def tally (r : ℝ) (f : Point ι → ℝ) (z : ι → ℝ) (a : α → ι) : ℝ :=
  ink (response (-f) (diag z).frame) a * r

omit [Fintype α] in
lemma sel_frame {z : ι → ℝ} {a : α → ι} {s} (h : ∀ i, z (a i) = s) :
    sel a * (diag z).frame.val = Real.exp s • sel a := by
  rw [sel_mul,Point.coe_frame,Cov.root,pow_diag]
  ext i j
  by_cases e : a i = j
  · subst j
    simp [sel,h]; exact Matrix.one_apply_eq _
  · simp [e,sel]

omit [Fintype α] in
lemma sel_dual {z : ι → ℝ} {a : α → ι} {s} (h : ∀ i, z (a i) = s) :
    sel a * ((diag z).frame⁻¹ : Frame ι).valᴴ = Real.exp (-s) • sel a := by
  have t : (diag z).frame.valᴴ = (diag z).frame.val := by rw [Point.coe_frame]; simp
  calc
    _ = (Real.exp (-s) • sel a) * (diag z).frame.valᴴ * ((diag z).frame⁻¹ : Frame ι).valᴴ := by
      rw [t,Matrix.smul_mul,sel_frame h,smul_smul,←Real.exp_add]
      simp
    _ = _ := by rw [Matrix.mul_assoc,←Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one]

structure Readout (r : ℝ) (f : Point ι → ℝ) (d : ℝ) : Prop where
  pos : 0 < r
  tangent (F) : Tangent f d F (response (-f) F)

namespace Readout
variable {r : ℝ} {f : Point ι → ℝ} {d : ℝ} (h : Readout r f d)
include h

lemma nonneg (z a) : 0 ≤ tally r f z (a : α → ι) :=
  mul_nonneg ((h.tangent _).gain_nonneg a) h.pos.le

lemma cap (unit : Fintype.card α * r = 1) (z a) :
    tally r f z (a : α → ι) ≤ d :=
  (mul_le_mul_of_nonneg_right ((h.tangent _).gain_le a) h.pos.le).trans
    (by rw [mul_assoc,unit,mul_one])

lemma rate (z v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => f (diag (z-t • v)) * r)
      ((∑ i, ((response (-f) (diag z).frame).val i i).re * v i) * r) 0 := by
  simpa [frame_diag_smul, sub_eq_add_neg] using ((h.tangent (diag z).frame).rate (-v)).mul_const r

lemma all (z) :
    HasDerivAt (fun t : ℝ => f (diag (fun i => z i - t)) * r)
      (tally r f z id) 0 := by
  simpa [tally,ink,show ∀ t : ℝ, z - t • (fun _ => 1) = (fun i => z i - t) by
    intro; funext; simp] using h.rate z (fun _ => 1)

lemma concave (z v : ι → ℝ) :
    ConcaveOn ℝ Set.univ (fun t : ℝ => f (diag (z-t • v)) * r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb e => ?_⟩
  have u := (h.tangent 1).concave (diag (z-x • v)) (diag (z-y • v)) b ⟨hb,by linarith⟩
  obtain rfl : a = 1-b := by linarith
  rw [line_diag,show z-x • v + b • (z-y • v - (z-x • v)) =
      z - ((1-b)*x+b*y) • v by funext; simp; ring] at u
  simp only [smul_eq_mul]
  have := h.pos
  linear_combination r*u

end Readout

variable [DecidableEq α]

lemma Readout.squad {r : ℝ} {f : Point (ι × α) → ℝ} {d : ℝ} (h : Readout r f d)
    (z) (v : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t : ℝ => f (diag (z-t • (fun i => v i.1))) * r)
      (inner ℝ (WithLp.toLp 2 fun j => tally r f z (Prod.mk j)) v) 0 := by
  convert h.rate z (fun i => v i.1) using 1
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [tally,ink,←Finset.sum_mul]
  ring

variable {I κ : Type} {q : Filter I} {W : I → Type}
    [∀ i, CommRing (W i)]
    {E : κ → Type} {L : I → Lab finiteKit}
    {C : Circuit q W E} {p : Cal.Ports L ι W}
    {S : Stack E ι} {T : Stack E α}
    {t : Probes L} {d : ℝ} {f : Point ι → ℝ}
    {r : ℝ} (h : Reaction C S p t d f) (hr : 0 < r)
include h hr

lemma readout : Readout r f d :=
  ⟨hr, tangent_of h⟩

variable {a b c : α → ι} {z : ι → ℝ}

lemma tally_lower (unit : Fintype.card α * r = 1)
    {s u v} (ha : ∀ i, z (a i) = s) (hb : ∀ i, z (b i) = u) (hc : ∀ i, z (c i) = v)
    {B M N} (l : C S T B (sel a - (M * sel b + N * sel c)))
    (hot : ∀ t' < d, ∀ᶠ i in q, ∀ x y,
      B i *ᵥ (p i).read x ≠ B i *ᵥ (p i).read y → t' ≤ t i x y) :
    d - tally r f z a ≤
      2 * ‖Real.exp (u-s) • M‖^2 * (d - tally r f z b) +
      2 * ‖Real.exp (v-s) • N‖^2 * (d - tally r f z c) := by
  let F := (diag z).frame
  have w (a : α → ι) :
      d - tally r f z a = ink (d • 1 - response (-f) F) a * r := by
    rw [ink_gap, sub_mul, mul_assoc,unit,mul_one]; rfl
  rw [w,w,w, ←mul_assoc,←mul_assoc _ (ink _ c),←add_mul]
  apply mul_le_mul_of_nonneg_right _ hr.le
  apply pinch (h.bound F) (compress h l hot F) (Real.exp (-s) • 1)
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,sel_frame ha,sel_frame hb,sel_frame hc]
  simp [smul_smul,←Real.exp_add,sub_eq_add_neg,add_comm _ (-s)]
  abel

lemma tally_upper
    {s u} (ha : ∀ i, z (a i) = s) (hb : ∀ i, z (b i) = u)
    {B M} (l : C T S B ((sel a - M * sel b)ᴴ))
    (cold : ∀ t' > 0, ∀ᶠ i in q, ∀ x v, t i x ((p i).shift x (B i *ᵥ v)) ≤ t') :
    tally r f z a ≤ 2 * ‖Real.exp (s-u) • M‖^2 * tally r f z b := by
  let F := (diag z).frame
  rw [tally,tally,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  apply pinch_one (h.nonneg F) (suppress h l cold F) (Real.exp s • 1)
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_assoc, sel_dual ha,sel_dual hb]
  simp [smul_smul,←Real.exp_add,sub_eq_add_neg]

lemma tally_zero
    {s} (ha : ∀ i, z (a i) = s)
    {B} (l : C T S B (sel a)ᴴ)
    (cold : ∀ t' > 0, ∀ᶠ i in q, ∀ x v, t i x ((p i).shift x (B i *ᵥ v)) ≤ t') :
    tally r f z a = 0 :=
  le_antisymm (by simpa using tally_upper h hr ha ha (M := 0) (T := T) (by simpa using l) cold)
    ((readout h hr).nonneg ..)

end OAI.NumberTheory.Langlands.BlochKato.SR
