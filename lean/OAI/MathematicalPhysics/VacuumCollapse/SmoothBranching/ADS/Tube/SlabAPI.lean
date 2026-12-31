module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabScale

/-!
# Main estimates on slab kernels

The more involved wavelet estimates used in tube continuation.
Here in interface form; see also `Scale` (direct proofs of the simpler
bounds). This estimates the particular kernels and fields of interest,
without developing general PDO calculus.

We use deterministic statements for estimates needed in continuous
wellposedness; most applications use the uniform (`≲` or `Size`) versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll RealArith
section

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable [Setup]

/-- On quiet fields: one-derivative gain, uniform in exponential weight.
The scale limit R may be shrunk to shorten nonlocality. -/
def Smoothing (W : Wavelet E F) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span → ∀ {Λ R}, 0 ≤ Λ → 0 ≤ R →
    ∀ {f}, Quiet f → ∀ i,
    mass Λ (W.run R (pd i f)) ≤ C * mass Λ f

namespace SlabTests

/-! The Fourier exclusion estimate used for space-time boxes.

This is a statement about the symbol of a short Cartan kernel, applied
after cutoff. Expressed in terms of slab Fourier coefficients; scale R
small enough not to run into the upper edge. -/

variable [UIdx]

def wave (k : Axis) (x : V 4) : ℝ := Micro.freq k ⬝ᵥ x

def ray (k : Axis) : V 4 := ‖Micro.freq k‖⁻¹ • Micro.freq k

def cc (k : Axis) (u : Fld E) : E :=
  ∫ x, Real.cos (wave k x) • u x ∂svol

def ss (k : Axis) (u : Fld E) : E :=
  ∫ x, Real.sin (wave k x) • u x ∂svol

def curl (k : Axis) (u : Frm E) : Two E := d₁ (fun i => ray k i • u)

end SlabTests
open SlabTests

def Exclusion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span → ∀ {R}, 0 ≤ R → ∀ {u : Fld (Frm E)},
    Quiet u → (∀ x ∈ slab, topTime - 2*R < x 0 → u x = 0) → ∀ k,
    ‖cc k (H₂.run R (edge₁ u))‖ + ‖ss k (H₂.run R (edge₁ u))‖ ≤
      C * (‖curl k (cc k u)‖ + ‖curl k (ss k u)‖)

/-- Uniform commutator estimates. Note the use of derivatives on the coefficient
but not on the right-hand input, even for second-order input. -/
structure SlabComm (L : E →L[ℝ] F →L[ℝ] G) : Prop where
  skim {Λ R A : Hy ℝ} {a : HF E} {f : HF F} :
    Ev Span → Ev (0 ≤ Λ) → Ev (0 ≤ R) →
    Ev (Fine a) → Ev (Quiet f) →
    (∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i a x‖ ≲ A) →
    mass Λ (muff.skim R (fun x => L (a x) (f x)) -
      (fun x => L (a x) (muff.skim R f x))) ≲ R * A * mass Λ f
  run {Λ R A : Hy ℝ} {a : HF E} {f : HF F} :
    Ev Span → Ev (0 ≤ Λ) → Ev (0 ≤ R) →
    Ev (Fine a) → Ev (Quiet f) →
    (∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i a x‖ ≲ A) →
    ∀ j i : Fin 4,
      mass Λ ((brick j).run R (fun x => L (a x) (pd i f x)) -
        (fun x => L (a x) ((brick j).run R (pd i f) x))) ≲ R * A * mass Λ f
  second {Λ A : Hy ℝ} {a : HF E} {f : HF F} :
    Ev Span → Ev (0 ≤ Λ) →
    Ev (Fine a) → Ev (Quiet f) →
    (∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i a x‖ ≲ A) →
    (∀ i j (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i (pd j a) x‖ ≲ A) →
    ∀ k i j : Fin 4,
      mass Λ ((brick k).send (fun x => L (a x) (pd i (pd j f) x)) -
        (fun x => L (a x) ((brick k).send (pd i (pd j f)) x))) ≲ A * mass Λ f

end

class SlabAPI : Prop where
  smoothing [Setup] {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (W : Wavelet E F) : Smoothing W
  exclusion [Setup] (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
      Exclusion E
  comm [Setup] {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (L : E →L[ℝ] F →L[ℝ] G) : SlabComm L
  scalar [Setup] {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (W : Wavelet E F) {Λ R A : Hy ℝ} {a : HF ℝ} {f : HF E} :
    Ev Span → Ev (0 ≤ Λ) → Ev (0 ≤ R) →
    Ev (Fine a) → Ev (Quiet f) →
    (∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i a x‖ ≲ A) →
    ∀ i : Fin 4,
      mass Λ (W.run R (fun x => a x • pd i f x) -
        (fun x => a x • W.run R (pd i f) x)) ≲ R * A * mass Λ f

/-- Codimension-two localization for the primitive. Both input and output estimates.
No derivative gain here. -/
class LocAPI : Prop where
  vol [Setup] [Ready] [Pick] {d : ℝ} (hd : 0 < d) (s : Bool) :
    svol.real (tube s (w^d)) ≲ (w^d)^2
  input [Setup] [Ready] [Pick] {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (W : Wavelet E F) {d : ℝ} {Λ : Hy ℝ} {f : HF E} :
    0 < d → Ev (0 ≤ Λ) → Ev (Quiet f) →
    mass Λ (W.send f) ≲[loss]
      w^d * mass Λ f + localMass (awayZone d) Λ f
  output [Setup] [Ready] [Pick] {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (W : Wavelet E F) {d : ℝ} {Λ : Hy ℝ} {f : HF E} :
    0 < d → Ev (0 ≤ Λ) → Ev (Quiet f) → ∀ s,
    localMass (tube s (w^d)) Λ (W.send f) ≲[loss] w^d * mass Λ f

/-! ## Adapters -/

variable [Setup]

section
open ContinuousLinearMap

def Wavelet.pre (W : Wavelet E F) (L : G →L[ℝ] E) : Wavelet G F where
  density v := (W.density v).comp L
  cd := W.cd.clm_comp contDiff_const
  off v hv := by rw [W.off v hv]; rfl

variable [UIdx]

lemma Wavelet.pre_act [CompleteSpace F] (W : Wavelet E F) (L : G →L[ℝ] E)
    (m : Mode) {f : Fld G} (hf : Fine f) :
    (W.pre L).act m f = W.act m (fun x => L (f x)) :=
  ((W.pre L).act_map m W L (.id ..) (fun _ _ => rfl) hf).symm

lemma Wavelet.act_edge₃ [CompleteSpace F] (W : Wavelet E F) (m : Mode)
    {f : Fld (Tri E)} (hf : Quiet f) :
    W.act m (edge₃ f) = ∑ i, pd i ((W.pre (proj i)).act m f) := by
  let p (i : Fin 4) : Tri E →L[ℝ] E := proj i
  have he : edge₃ f = ∑ i : Fin 4, fun x => p i (pd i f x) := by
    funext x
    rw [Finset.sum_apply, Fin.sum_univ_four]
    rfl
  rw [he, W.act_sum m _ (fun i _ => (hf.toFine.pd i).lin (p i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (W.pre_act (p i) m (hf.toFine.pd i)).symm.trans
    ((W.pre (p i)).act_pd m hf i)

end

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (W : Wavelet E F)
variable {f : HF E} {Λ R A : Hy ℝ} {v : ℝ}

section
variable [SlabAPI]

namespace Wavelet

lemma bound_run_pd (h : Ev Span) (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f))
    (i : Fin 4) :
    mass Λ (W.run R (pd i f)) ≲ mass Λ f := by
  obtain ⟨_,_,hc⟩ := SlabAPI.smoothing W
  exact le_bound (.of_forall mass_nonneg) (filter_all _ => hc ¡h ¡hΛ ¡hR ¡hf i)

lemma bound_send_pd (h : Ev Span) (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) (i : Fin 4) :
    mass Λ (W.send (pd i f)) ≲ mass Λ f :=
  W.bound_run_pd h hΛ (.of_forall reach_pos.le) hf i

lemma bound_pd_send (h : Ev Span) (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) (i : Fin 4) :
    mass Λ (pd i (W.send f)) ≲ mass Λ f :=
  .trans (.of_abs_le (filter_all _ => by rw [W.send_pd ¡hf])) (W.bound_send_pd h hΛ hf i)

end Wavelet

namespace Fathom

variable {K : Budget}

lemma run_pd (h : Ev Span) (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R))
    (hq : Ev (Quiet f)) (hf : Fathom K slab Λ A f) (i : Fin 4) :
    Fathom K slab Λ A (W.run R (pd i f)) :=
  ⟨filter_all _ => W.fine_act (.range R) ((¡hf.fine).pd _),
    (K.of_bound (W.bound_run_pd h hΛ hR hq i)).trans hf.bound⟩

lemma send_pd (h : Ev Span) (hΛ : Ev (0 ≤ Λ))
    (hq : Ev (Quiet f)) (hf : Fathom K slab Λ A f) (i : Fin 4) :
    Fathom K slab Λ A (W.send (pd i f)) :=
  hf.run_pd W h hΛ (.of_forall reach_pos.le) hq i

lemma pd_send (h : Ev Span) (hΛ : Ev (0 ≤ Λ))
    (hq : Ev (Quiet f)) (hf : Fathom K slab Λ A f) (i : Fin 4) :
    Fathom K slab Λ A (pd i (W.send f)) :=
  (hf.send_pd W h hΛ hq i).congr (filter_all _ => W.send_pd ¡hq i)

end Fathom

namespace Surf
variable [Ready]

lemma run_pd (hR : Ev (0 ≤ R)) (hq : Ev (Quiet f)) (hf : Sea v f) (i : Fin 4) :
    Sea v (W.run R (pd i f)) :=
  (hf.fathom.run_pd W span (.of_forall le_rfl) hR hq i).surf

lemma send_pd (hq : Ev (Quiet f)) (hf : Sea v f) (i : Fin 4) :
    Sea v (W.send (pd i f)) :=
  hf.run_pd W (.of_forall reach_pos.le) hq i

lemma pd_send (hq : Ev (Quiet f)) (hf : Sea v f) (i : Fin 4) :
    Sea v (pd i (W.send f)) :=
  (hf.fathom.pd_send W span (.of_forall le_rfl) hq i).surf

end Surf
end

namespace Surf
variable [Ready] [Pick] [LocAPI] {d : ℝ}

lemma send_local (hd : 0 < d) (hq : Ev (Quiet f)) (hf : Sea v f)
    (ha : Surf (awayZone d) (d+v) f) :
    Sea (d+v) (W.send f) := by
  apply Fathom.surf
  refine ⟨(hf.send W hq).fine, (LocAPI.input W hd (.of_forall le_rfl) hq).trans
    (.add ?_ ha.bound)⟩
  simp only [wp_add]
  exact .mul (.refl _) hf.bound

lemma send_local' (hd : 0 < d) (hq : Ev (Quiet f)) (hf : Sea v f)
    (ha : ∀ c, 0 < c → c < d → Surf (awayZone c) (c+v) f) :
    Sea (d+v) (W.send f) := by
  refine ofLt fun b hb => ?_
  obtain ⟨c,hc,hcd⟩ := exists_between (max_lt hd (show b-v < d by rarith [hb]))
  obtain ⟨hcp,hbc⟩ := max_lt_iff.mp hc
  exact (hf.send_local W hcp hq (ha c hcp hcd)).mono (by rarith [hbc])

lemma send_tube (hd : 0 < d) (hq : Ev (Quiet f)) (hf : Sea v f) (s : Bool) :
    Surf (tube s (w^d)) (d+v) (W.send f) := by
  apply Fathom.surf
  simp only [wp_add]
  exact ⟨(hf.send W hq).fine, (LocAPI.output W hd (.of_forall le_rfl) hq s).trans
    (.mul (.refl _) hf.bound)⟩

end Surf

end

open Tube.Extensions SmoothBranching.Extensions
open scoped Ultra.Grow
open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

/-! ## A transport estimate -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def advect (v : Fld (V 4)) (f : Fld E) : Fld E :=
  fun x => ∑ i, v x i • pd i f x

lemma Fine.component {v : Fld (V 4)} (hv : Fine v) (i : Fin 4) :
    Fine (fun x => v x i) :=
  hv.lin (ContinuousLinearMap.proj i)

protected lemma Fine.advect {v : Fld (V 4)} {f : Fld E} (hf : Fine f) (hv : Fine v) :
    Fine (advect v f) := by
  unfold advect
  rw [← Finset.sum_fn]
  exact .sum fun i _ => (hv.component i).bilin (ContinuousLinearMap.lsmul ℝ ℝ) (hf.pd i)

lemma advect_lin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Fld E} (hf : Fine f) (v : Fld (V 4)) :
    advect v (fun x => L (f x)) = fun x => L (advect v f x) := by
  funext x
  have he (i : Fin 4) : pd i (fun x => L (f x)) x = L (pd i f x) :=
    (L.hasFDerivAt.comp x (hf.diff x).hasFDerivAt).pd
  simp only [advect, map_sum, map_smul, he]

variable [Setup]

lemma mass_advect_real [UIdx] (h : Span) {v : Fld (V 4)} {f : Fld ℝ} {Λ : ℝ}
    (hf : Quiet f) (hv : Fine v) (ht : ∀ x ∈ slab, v x 0 = 1)
    (hd : ∀ x ∈ slab, ∑ i, pd i v x i ≤ Λ) :
    Λ * mass Λ f ≤ 2 * mass Λ (advect v f) := by
  let sqf : Fld ℝ := f * f
  let g (i : Fin 4) : Fld ℝ := (fun x => v x i) * sqf
  have hq : Fine sqf := hf.toFine.bilin (ContinuousLinearMap.mul ℝ ℝ) hf.toFine
  have hg i : Fine (g i) := (hv.component i).bilin (ContinuousLinearMap.mul ℝ ℝ) hq
  have eg x (hx : x ∈ slab) : g 0 x = ‖f x‖^2 := by
    simp only [g,sqf, Pi.mul_apply, ht x hx, one_mul, Real.norm_eq_abs, ← sq, sq_abs, Pi.pow_apply]
  have en := weighted_div_le h Λ hg
    (fun x => by rw [eg _ ⟨le_rfl,h.order.le⟩,hf.first,norm_zero]; exact zero_pow (by decide))
    (fun x => by rw [eg _ ⟨h.order.le,le_rfl⟩]; exact sq_nonneg _)
  have e : ∫ x, wt Λ (x 0)^2 * g 0 x ∂svol = mass Λ f ^ 2 := by
    rw [mass_sq]
    exact integral_congr_ae (ae_slab.mono fun x hx => by simp only [eg x hx,mul_pow])
  rw [e] at en
  let a := advect v f
  have ca := (hf.toFine.advect hv).cont
  have cw := (cont_wt Λ).pow 2
  have hw : ∫ x, wt Λ (x 0)^2 * ∑ i, pd i (g i) x ∂svol ≤
      Λ * mass Λ f ^ 2 + 2 * ∫ x, wt Λ (x 0)^2 * (‖f x‖ * ‖a x‖) ∂svol := by
    have i₁ : Continuous (fun x => Λ * (wt Λ (x 0)^2 * g 0 x)) :=
      continuous_const.mul (cw.mul (hg 0).cont)
    have i₂ : Continuous (fun x => 2 * (wt Λ (x 0)^2 * (‖f x‖ * ‖a x‖))) :=
      continuous_const.mul (cw.mul (hf.cont.norm.mul ca.norm))
    rw [← e, ← integral_const_mul, ← integral_const_mul, ← integral_add
      i₁.integrable_svol i₂.integrable_svol]
    refine integral_mono_ae (cw.mul (continuous_finsetSum _ fun i _ =>
      ((hg i).pd i).cont)).integrable_svol (i₁.add i₂).integrable_svol ?_
    filter_upwards [ae_slab] with x hx
    have eqi i : pd i (g i) x = pd i v x i * ‖f x‖^2 + (2 * f x) * (v x i * pd i f x) := by
      have hv' : pd i (fun x => v x i) x = pd i v x i :=
        ((ContinuousLinearMap.proj i).hasFDerivAt.comp x (hv.diff x).hasFDerivAt).pd
      unfold g
      rw [pd_mul ((hv.component i).diff _) (hq.diff _), hv', Real.norm_eq_abs, sq_abs]
      unfold sqf
      rw [pd_mul (hf.diff _) (hf.diff _), Pi.mul_apply]
      rarith
    have hl : ∑ i, pd i (g i) x ≤ Λ * ‖f x‖^2 + 2 * (‖f x‖ * ‖a x‖) := by
      simp only [eqi, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (hd x hx) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ((le_abs_self (f x * a x)).trans (abs_mul ..).le)
          (by rarith))
    rw [eg x hx]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans (by rarith)
  have hc := integral_cauchy (Λ := Λ) hf.cont ca
  rcases mass_nonneg (Λ := Λ) (f := f) |>.eq_or_lt with h₁|h₁
  · rw [← h₁, mul_zero]; exact mul_nonneg (by rarith) mass_nonneg
  exact le_of_mul_le_mul_left (by unfold a at *; rarith [hw,en,hc]) h₁

variable [FiniteDimensional ℝ E]

lemma mass_advect (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, ∀ [UIdx], Span → ∀ {v : Fld (V 4)} {f : Fld E} {Λ : ℝ},
      0 ≤ Λ → Quiet f → Fine v →
      (∀ x ∈ slab, v x 0 = 1) →
      (∀ x ∈ slab, ∑ i, pd i v x i ≤ Λ) →
      Λ * mass Λ f ≤ C * mass Λ (advect v f) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let b := e.symm.toContinuousLinearMap
  let p i := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  refine ⟨‖b‖ * (∑ i, 2 * ‖p i‖), ?_⟩
  intro _ h v f Λ hΛ hf hv ht hd
  let g (i : Fin (Module.finrank ℝ E)) (x : V 4) := p i (f x)
  have hg i : Quiet (g i) := hf.lin (p i)
  have cg i := (hg i).cont
  have hb : mass Λ f ≤ ‖b‖ * (∑ i, mass Λ (g i)) := by
    have he : (fun x => b (fun i => g i x)) = f := funext fun _ => e.symm_apply_apply _
    exact (le_of_eq (congrArg (mass Λ) he.symm)).trans
      ((localMass.lin b (continuous_pi cg)).trans
        (mul_le_mul_of_nonneg_left (localMass.pi cg) (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left hb hΛ).trans ?_
  rw [mul_left_comm, mul_assoc ‖b‖, Finset.mul_sum, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
  refine (mass_advect_real h (hg i) hv ht hd).trans ?_
  unfold g
  rw [advect_lin _ hf.toFine, mul_assoc]
  exact mul_le_mul_of_nonneg_left (localMass.lin _ (hf.toFine.advect hv).cont) (by rarith)

lemma bound_advect (h : Ev Span) {v : HF (V 4)} {f : HF E} {Λ : Hy ℝ}
    (hΛ : Ev (0 ≤ Λ)) (hbig : 1 ≺ Λ)
    (hf : Ev (Quiet f)) (hv : Ev (Fine v))
    (ht : Ev (∀ x ∈ slab, v x 0 = 1))
    (hd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i v x‖ ≲ 1) :
    Λ * mass Λ f ≲ mass Λ (advect v f) := by
  have hh : Ev (∀ x ∈ slab, ∑ i, pd i v x i ≤ Λ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hb : ∑ i, pd i v x i ≲ 1 := by
      refine Bound.sum fun i _ => .trans (.of_abs_le ?_) (hd i x hx)
      exact .of_forall ((norm_le_pi_norm (pd i v x) i).trans (le_abs_self _))
    have hs : ∑ i, pd i v x i ≺ Λ := by vgrow [hb,hbig]
    exact filter_all _ => (le_abs_self _).trans ((¡hs.lt).le.trans (abs_of_nonneg ¡hΛ).le)
  obtain ⟨_,hc⟩ := mass_advect E
  exact le_bound (filter_all _ => mul_nonneg ¡hΛ mass_nonneg)
    (filter_all _ => hc ¡h ¡hΛ ¡hf ¡hv ¡ht ¡hh)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
