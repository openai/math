module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Flat
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalConnection
import all Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Bundle physical equations and gauge transformations

`VacAt` is invariant under pullback, conjugation and spin gauge change.

`vac_iff`: Away from w=0 the AP curvature equation is equivalent to
`VacAt` with the physical coframe and Weyl spinor. Proof via the Poincaré
connection `Phy.genForm`. Keep its Lorentz part as physical spin connection,
reading in 2 × 2 matrices. Shift the origin; the translation part then gives
the physical solder form. The curvature of the new Poincaré connection has
the same Lorentz part but zero torsion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

noncomputable section

open scoped CR

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Spin-frame calculus -/

@[expose] public section Gauge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev OneForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] M2

/-- Physical vacuum equations for a spin connection, a solder
form, and a Weyl spinor. No assumption here on dimension of the
domain or rank of the solder form. -/
structure VacAt (A T : OneForm E) (f : E → W) (p : E) : Prop where
  conn : DifferentiableAt ℝ A p
  solder : DifferentiableAt ℝ T p
  trace (d) : (A p d).tr = 0
  herm (d) : (T p d).star = T p d
  curv (d e) : extD A p d e + (A p d * A p e - A p e * A p d) =
    W.curvature (f p) (T p d) (T p e)
  torsion (d e) : extD T p d e +
    (A p d * T p e - A p e * T p d) +
    (T p e * (A p d).star - T p d * (A p e).star) = 0

variable {A A' T T' : OneForm E} {f f' : E → W} {p : E}

lemma VacAt.congr (h : VacAt A T f p) (ha : A' =ᶠ[𝓝 p] A) (ht : T' =ᶠ[𝓝 p] T)
    (hf : f' p = f p) : VacAt A' T' f' p where
  conn := h.conn.congr_of_eventuallyEq ha
  solder := h.solder.congr_of_eventuallyEq ht
  trace d := ha.eq_of_nhds.symm ▸ h.trace d
  herm d := ht.eq_of_nhds.symm ▸ h.herm d
  curv d e := by
    rw [extD_congr ha, ha.eq_of_nhds, hf, ht.eq_of_nhds]
    exact h.curv d e
  torsion d e := by
    rw [extD_congr ht, ha.eq_of_nhds, ht.eq_of_nhds]
    exact h.torsion d e

lemma VacAt.pullback {q : F} {g : F → E} (hg : ContDiffAt ℝ 2 g q)
    (h : VacAt A T f (g q)) : VacAt (pull g A) (pull g T) (f ∘ g) q where
  conn := diff_pull hg h.conn
  solder := diff_pull hg h.solder
  trace d := h.trace _
  herm d := h.herm _
  curv d e := by
    rw [extD_pull hg h.conn]
    simp only [pull, ContinuousLinearMap.comp_apply, Function.comp_apply, h.curv]
  torsion d e := by
    rw [extD_pull hg h.solder]
    simp only [pull, ContinuousLinearMap.comp_apply, h.torsion]

def bar (A : OneForm E) : OneForm E := fun p => M2.cjL.comp (A p)

lemma bar_apply (A : OneForm E) (p d : E) : bar A p d = (A p d).cj := rfl

lemma extD_bar (h : DifferentiableAt ℝ A p) (d e : E) :
    extD (bar A) p d e = (extD A p d e).cj :=
  extD_post M2.cjL h d e

lemma VacAt.conjugate (h : VacAt A T f p) :
    VacAt (bar A) (bar T) (fun q => W.bar (f q)) p where
  conn := (differentiableAt_const M2.cjL).clm_comp h.conn
  solder := (differentiableAt_const M2.cjL).clm_comp h.solder
  trace d := by rw [bar_apply]; apring [h.trace d]
  herm d := by rw [bar_apply, ← M2.cj_star, h.herm]
  curv d e := by
    rw [extD_bar h.conn]
    simp only [bar_apply, ← M2.cj_mul, ← M2.cj_sub, ← M2.cj_add,
      W.curvature_bar, h.curv]
  torsion d e := by
    rw [extD_bar h.solder]
    simp only [bar_apply, ← M2.cj_star, ← M2.cj_mul, ← M2.cj_sub, ← M2.cj_add,
      h.torsion]
    exact map_zero M2.cjL

namespace Gauge

/-- Left and right multiplications on a one-form. -/
def L (g : E → M2) (A : OneForm E) : OneForm E :=
  fun p => (M2.mulL (g p)).comp (A p)

def R (A : OneForm E) (g : E → M2) : OneForm E :=
  fun p => (M2.mulL.flip (g p)).comp (A p)

/-- Change spin frame. The formulas here also reverse the sign
of the solder form, as needed for a time reversal at spatial infinity. -/
def conn (g : E → M2) (A : OneForm E) : OneForm E :=
  R (fun p => L g A p - fderiv ℝ g p) (fun p => (g p).adj)

def solder (g : E → M2) (T : OneForm E) : OneForm E :=
  fun p => -R (L g T) (fun p => (g p).star) p

variable {g : E → M2}

lemma conn_apply (d : E) :
    conn g A p d = (g p * A p d - fderiv ℝ g p d) * (g p).adj := rfl

lemma solder_apply (d : E) :
    solder g T p d = -(g p * T p d * (g p).star) := rfl

lemma L_diff (hg : DifferentiableAt ℝ g p) (ha : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (L g A) p :=
  (M2.mulL.differentiableAt.comp p hg).clm_comp ha

lemma R_diff (ha : DifferentiableAt ℝ A p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (R A g) p :=
  (M2.mulL.flip.differentiableAt.comp p hg).clm_comp ha

lemma L_extD (hg : DifferentiableAt ℝ g p) (ha : DifferentiableAt ℝ A p)
    (d e : E) :
    extD (L g A) p d e = fderiv ℝ g p d * A p e - fderiv ℝ g p e * A p d +
      g p * extD A p d e := by
  refine (extD_comp (M2.mulL.differentiableAt.comp p hg) ha d e).trans ?_
  rw [fderiv_comp p M2.mulL.differentiableAt hg, M2.mulL.fderiv]
  rfl

lemma R_extD (ha : DifferentiableAt ℝ A p) (hg : DifferentiableAt ℝ g p)
    (d e : E) :
    extD (R A g) p d e = A p e * fderiv ℝ g p d - A p d * fderiv ℝ g p e +
      extD A p d e * g p := by
  refine (extD_comp (M2.mulL.flip.differentiableAt.comp p hg) ha d e).trans ?_
  rw [fderiv_comp p M2.mulL.flip.differentiableAt hg, M2.mulL.flip.fderiv]
  rfl

lemma conn_diff (hg : ContDiffAt ℝ 2 g p) (ha : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (conn g A) p := by
  have h := hg.differentiableAt (by decide)
  exact R_diff ((L_diff h ha).fun_sub
    ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)))
    (M2.adjL.differentiableAt.comp p h)

lemma conn_intertwine (h : (g p).det = 1) (d) :
    conn g A p d * g p = g p * A p d - fderiv ℝ g p d := by
  rw [conn_apply, mul_assoc, M2.adj_left_one h, mul_one]

def curvature (A : OneForm E) (p d e : E) :=
  extD A p d e + (A p d * A p e - A p e * A p d)

lemma curvature_conn (hg : ContDiffAt ℝ 2 g p) (ha : DifferentiableAt ℝ A p)
    (hd : ∀ᶠ q in 𝓝 p, (g q).det = 1) (d e : E) :
    curvature (conn g A) p d e = g p * curvature A p d e * (g p).adj := by
  have hc : R (conn g A) g =ᶠ[𝓝 p] (fun q => L g A q - fderiv ℝ g q) :=
    hd.mono fun q hq => ContinuousLinearMap.ext (fun b => conn_intertwine hq b)
  have hx := congrFun (congrFun (extD_congr hc) d) e
  have h := hg.differentiableAt (by decide)
  rw [R_extD (conn_diff hg ha) h, extD_sub (L_diff h ha)
    ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)),
    extD_fderiv hg, sub_zero, L_extD h ha] at hx
  have hd0 := hd.self_of_nhds
  suffices hcov : curvature (conn g A) p d e * g p = g p * curvature A p d e by
    rw [← hcov, mul_assoc, M2.adj_right_one hd0, mul_one]
  have dgm (b : E) : fderiv ℝ g p b = g p * A p b - conn g A p b * g p := by
    rw [conn_intertwine hd0]; abel
  rw [dgm, dgm e] at hx
  have hcurv := eq_sub_of_add_eq' hx
  unfold curvature
  rw [add_mul, hcurv]
  simp only [mul_add, mul_sub, sub_mul, mul_assoc]
  abel

lemma solder_diff (hg : DifferentiableAt ℝ g p) (ht : DifferentiableAt ℝ T p) :
    DifferentiableAt ℝ (solder g T) p :=
  (R_diff (L_diff hg ht) (M2.starL.differentiableAt.comp p hg)).neg

lemma extD_neg (d e : E) :
    extD (fun q => -A q) p d e = -extD A p d e := by
  simp only [extD, fderiv_fun_neg, neg_apply]
  abel

def torsion (A T : OneForm E) (p d e : E) :=
  extD T p d e +
    (A p d * T p e - A p e * T p d) +
    (T p e * (A p d).star - T p d * (A p e).star)

lemma torsion_conn (hg : DifferentiableAt ℝ g p) (ht : DifferentiableAt ℝ T p)
    (hd : (g p).det = 1) (d e : E) :
    torsion (conn g A) (solder g T) p d e = -(g p * torsion A T p d e * (g p).star) := by
  have hs : DifferentiableAt ℝ (fun q => (g q).star) p :=
    M2.starL.differentiableAt.comp p hg
  have hl := L_diff hg ht
  unfold torsion
  simp only [solder_apply]
  unfold solder
  rw [extD_neg, R_extD hl hs, L_extD hg ht]
  have hstar (b : E) :
      fderiv ℝ (fun q => (g q).star) p b = (fderiv ℝ g p b).star := by
    change fderiv ℝ (M2.starL ∘ g) p b = _
    rw [fderiv_comp p M2.starL.differentiableAt hg, M2.starL.fderiv]
    rfl
  have dgm (b : E) : fderiv ℝ g p b = g p * A p b - conn g A p b * g p := by
    rw [conn_intertwine hd]; abel
  have hlval (b : E) : L g T p b = g p * T p b := rfl
  simp only [hstar, dgm, hlval, M2.star_sub, M2.star_mul,
    add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, mul_assoc]
  abel

end Gauge

namespace M2

lemma fderiv_det (x y : M2) : fderiv ℝ det x y = (y * x.adj).tr := by
  change fderiv ℝ (fun z => aL z * dL z - bL z * cL z) x y = _
  rw [fderiv_fun_sub (aL.differentiableAt.fun_mul dL.differentiableAt)
      (bL.differentiableAt.fun_mul cL.differentiableAt),
    fderiv_fun_mul aL.differentiableAt dL.differentiableAt,
    fderiv_fun_mul bL.differentiableAt cL.differentiableAt,
    aL.fderiv, dL.fderiv, bL.fderiv, cL.fderiv]
  apring

lemma contDiff_det {m : ℕ∞ω} : ContDiff ℝ m det :=
  (aL.contDiff.mul dL.contDiff).sub (bL.contDiff.mul cL.contDiff)

lemma fderiv_det_const {g : E → M2} (hg : DifferentiableAt ℝ g p)
    (hd : ∀ᶠ q in 𝓝 p, (g q).det = 1) (d : E) :
    (fderiv ℝ g p d * (g p).adj).tr = 0 := by
  have h : det ∘ g =ᶠ[𝓝 p] fun _ => 1 := hd
  have hh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((contDiff_det (m := 1)).contDiffAt.differentiableAt (by decide)) hg,
    fderiv_fun_const] at hh
  rw [← fderiv_det]
  exact DFunLike.congr_fun hh d

end M2

open Gauge in
lemma VacAt.gauge (h : VacAt A T f p) {g : E → M2} (hg : ContDiffAt ℝ 2 g p)
    (hd : ∀ᶠ q in 𝓝 p, (g q).det = 1) :
    VacAt (Gauge.conn g A) (Gauge.solder g T)
      (fun q => W.pull (g q).adj (f q)) p where
  conn := conn_diff hg h.conn
  solder := solder_diff (hg.differentiableAt (by decide)) h.solder
  trace d := by
    have hf := M2.fderiv_det_const (hg.differentiableAt (by decide)) hd d
    have ts (x y : M2) : (x - y).tr = x.tr - y.tr := by apring
    rw [conn_apply, sub_mul, ts, hf, sub_zero,
      mul_assoc, M2.tr_comm, mul_assoc, M2.adj_left_one hd.self_of_nhds,
      mul_one, h.trace]
  herm d := by
    rw [solder_apply, M2.star_neg, M2.star_mul, M2.star_mul, h.herm, M2.star_star, mul_assoc]
  curv d e := by
    change curvature (Gauge.conn g A) p d e = _
    rw [curvature_conn hg h.conn hd]
    have hc : curvature A p d e = _ := h.curv d e
    rw [hc, solder_apply, solder_apply, W.curvature_transform ..]
    exact hd.self_of_nhds
  torsion d e := by
    change Gauge.torsion (Gauge.conn g A) _ _ _ _ = _
    have ht : Gauge.torsion A T p d e = 0 := h.torsion d e
    rw [torsion_conn (hg.differentiableAt (by decide)) h.solder hd.self_of_nhds, ht,
      mul_zero, zero_mul, neg_zero]

end Gauge

/-! ## Shifting the origin in a Poincaré connection -/

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def postStar (A : OneForm E) : OneForm E := fun p => M2.starL.comp (A p)

/-- Change origin in the translation part of a Poincaré connection. -/
def shift (A T : OneForm E) (v : E → M2) : OneForm E := fun p =>
  T p + fderiv ℝ v p + R A v p + L v (postStar A) p

lemma shift_apply (A T : OneForm E) (v : E → M2) (p d : E) :
    shift A T v p d = T p d + fderiv ℝ v p d + A p d * v p + v p * (A p d).star := rfl

variable {A T : OneForm E} {v : E → M2} {p : E}

lemma diff_postStar (ha : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (postStar A) p :=
  (differentiableAt_const M2.starL).clm_comp ha

lemma diff_shift (ha : DifferentiableAt ℝ A p) (ht : DifferentiableAt ℝ T p)
    (hv : ContDiffAt ℝ 2 v p) : DifferentiableAt ℝ (shift A T v) p := by
  have h := hv.differentiableAt (by decide)
  have hd := (hv.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  exact ((ht.add hd).add (R_diff ha h)).add (L_diff h (diff_postStar ha))

lemma torsion_shift (ha : DifferentiableAt ℝ A p) (ht : DifferentiableAt ℝ T p)
    (hv : ContDiffAt ℝ 2 v p) (d e : E) :
    torsion A (shift A T v) p d e =
      torsion A T p d e + (curvature A p d e * v p + v p * (curvature A p d e).star) := by
  have h := hv.differentiableAt (by decide)
  have hd := (hv.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hp := diff_postStar ha
  have hex : extD (postStar A) p d e = (extD A p d e).star := extD_post M2.starL ha d e
  have hb (b) : postStar A p b = (A p b).star := rfl
  unfold torsion curvature
  simp only [shift_apply]
  unfold shift
  rw [extD_add ((ht.fun_add hd).fun_add (R_diff ha h)) (L_diff h hp),
      extD_add (ht.fun_add hd) (R_diff ha h), extD_add ht hd, extD_fderiv hv,
      R_extD ha h, L_extD h hp, hex]
  simp only [hb, M2.star_add, M2.star_sub, M2.star_mul, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  abel

end Gauge

/-! ## Reading the AP Poincaré connection -/

open Phy

/-- Physical spin connection. -/
@[expose] public def conn (s : Pt → State) : OneForm Pt :=
  fun p => M2.packL (af s p) (bf s p) (cf s p) (-(af s p))

/-- Hermitian matrix (when y and q real). -/
@[expose] public def hm (y t q : ℂ) := mat y t (conj t) q

-- Two projections of a Poincaré generator.

def projA : Gen →L[ℝ] M2 :=
  fdCLM (fun d => mat d.1 d.2.1 d.2.2.1 (-d.1)) (by intros; apring) (by intros; apring)

def projT : Gen →L[ℝ] M2 :=
  fdCLM (fun d => hm d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2) (by intros; apring) (by intros; apring)

lemma proj_eq {u v : Gen} : u = v ↔ projA u = projA v ∧ projT u = projT v := by
  exact ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by rintro ⟨a, b⟩; apring [a, b]⟩

def post (L : Gen →L[ℝ] M2) (P : Pt → Pt →L[ℝ] Gen) : OneForm Pt := fun p => L.comp (P p)

lemma post_diff {P : Pt → Pt →L[ℝ] Gen} {p} (h : DifferentiableAt ℝ P p) (L) :
    DifferentiableAt ℝ (post L P) p :=
  (differentiableAt_const L).clm_comp h

lemma curvature_proj {P : Pt → Pt →L[ℝ] Gen} {p} (h : DifferentiableAt ℝ P p) (d e) :
    projA (curvature P p d e) = Gauge.curvature (post projA P) p d e ∧
    projT (curvature P p d e) = Gauge.torsion (post projA P) (post projT P) p d e := by
  unfold curvature Gauge.curvature Gauge.torsion post
  rw [extD_post _ h, extD_post _ h]
  simp only [ContinuousLinearMap.comp_apply]
  generalize extD P p d e = c, P p d = u, P p e = v
  constructor <;> apring

/-! ## Physical fields -/

def E11 := hm 0 0 1

/-- Position of the physical origin. -/
def radial (p : Pt) := (-(p.w)⁻¹) • E11

/-- Physical solder form. -/
public def coframe (l : Pt → ℝ) (s : Pt → State) : OneForm Pt :=
  Gauge.shift (conn s) (post projT (genForm l s)) radial

/-- Physical Weyl spinor. -/
@[expose] public def spinorW (s : Pt → State) (p : Pt) : W := fun j =>
  (p.w : ℂ) ^ (1 + j.val) * (s p).psi j

variable {p : Pt}

lemma contDiffAt_radial {m : ℕ∞ω} (hw : p.w ≠ 0) :
    ContDiffAt ℝ m radial p :=
  (((contDiffAt_id.fst.snd).inv hw).neg).smul contDiffAt_const

lemma fderiv_radial (hw : p.w ≠ 0) (d : Pt) :
    fderiv ℝ radial p d = (p.w⁻¹ ^ 2 * d.w) • E11 := by
  let w : Pt →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst _ _ _)
  have h := ((hasDerivAt_inv (show w p ≠ 0 from hw)).comp_hasFDerivAt p
    w.hasFDerivAt).neg.smul_const E11
  refine (DFunLike.congr_fun h.fderiv d).trans ?_
  change (-(-(p.w ^ 2)⁻¹ * d.w)) • E11 = _
  rw [neg_mul, neg_neg, inv_pow]

variable (l : Pt → ℝ) (s : Pt → State)

-- rescale a conformal coframe to physical

def physical (w : ℝ) (h : Herm) :=
  hm h.1 ((w⁻¹ : ℝ) * h.2.1) (((w⁻¹ : ℝ) : ℂ) ^ 2 * h.2.2)

lemma conn_proj : conn s = post projA (genForm l s) := rfl

lemma coframe_herm (hw : p.w ≠ 0) (d) :
    coframe l s p d = physical p.w (hermForm l s p d) := by
  rw [← solder_genForm, coframe, Gauge.shift_apply, conn_proj l, fderiv_radial hw]
  simp only [post, ContinuousLinearMap.comp_apply]
  generalize genForm l s p d = g
  apring [mul_inv_cancel₀ hw]

/-- Physical coframe in AP components. -/
public lemma coframe_apply (hw : p.w ≠ 0) (d : Pt) :
    coframe l s p d =
      hm (yf l p d) ((p.w⁻¹ : ℝ) * zf s p d) (((p.w⁻¹ : ℝ) : ℂ) ^ 2 * xf s p d) := by
  rw [coframe_herm l s hw]
  change physical p.w ((yf l p d).re, zf s p d, (xf s p d).re) = _
  simp only [physical, xf_real, yf_eq, Complex.ofReal_re]

lemma coframe_star (hw : p.w ≠ 0) (d) : (coframe l s p d).star = coframe l s p d := by
  rw [coframe_herm l s hw]
  generalize hermForm l s p d = h
  apring

/-! ## Physical equations

Identifying the prescribed curvature on both sides after the origin shift.
-/

lemma curvature_spinorW (hw : p.w ≠ 0) (d e) :
    W.curvature (spinorW s p) (coframe l s p d) (coframe l s p e) =
      projA (cap p.w (hank (s p).psi (biv (hermForm l s p d) (hermForm l s p e)))) := by
  rw [coframe_herm l s hw, coframe_herm l s hw]
  generalize hermForm l s p d = h, hermForm l s p e = k
  unfold spinorW
  generalize (s p).psi = f
  apring [mul_inv_cancel₀ hw]

lemma torsion_cap (hw : p.w ≠ 0) (χ : Biv) :
    projA (cap p.w χ) * radial p + radial p * (projA (cap p.w χ)).star =
      -projT (cap p.w χ) := by
  apring [mul_inv_cancel₀ hw]

variable {l s}

lemma flat_physical_iff (hd : DifferentiableAt ℝ (genForm l s) p) (hw : p.w ≠ 0) (d e) :
    Flat l s p d e ↔
      Gauge.curvature (conn s) p d e =
        W.curvature (spinorW s p) (coframe l s p d) (coframe l s p e) ∧
      Gauge.torsion (conn s) (coframe l s) p d e = 0 := by
  obtain ⟨a, t⟩ := curvature_proj hd d e
  rw [← genForm_eq_iff _ _ _ _ _ hd, proj_eq, a, t,
    curvature_spinorW l s hw, coframe, conn_proj l,
    Gauge.torsion_shift (post_diff hd _) (post_diff hd _) (contDiffAt_radial hw)]
  apply and_congr_right
  intro h
  rw [h, torsion_cap hw, ← sub_eq_add_neg, sub_eq_zero]

public lemma vac_iff (hp : p.u ≠ 0) (hw : p.w ≠ 0)
    (hl : ContDiffAt ℝ 1 l p) (hs : ContDiffAt ℝ 1 s p) (il : InvAt l p) (es : EquivAt s p) :
    VacAt (conn s) (coframe l s) (spinorW s) p ↔ (∀ i j, F 1 l s p i j = 0) := by
  have hd := (cd_genForm hp hl hs).differentiableAt one_ne_zero
  have ha : DifferentiableAt ℝ (conn s) p := post_diff hd projA
  have ht : DifferentiableAt ℝ (coframe l s) p :=
    Gauge.diff_shift ha (post_diff hd projT) (contDiffAt_radial hw)
  rw [← flat_all_iff hp (hl.differentiableAt one_ne_zero) il (hs.differentiableAt one_ne_zero) es]
  simp only [flat_physical_iff hd hw]
  exact ⟨fun h d e => ⟨h.curv d e, h.torsion d e⟩, fun h =>
    ⟨ha, ht, fun _ => add_neg_cancel _, coframe_star l s hw,
      fun d e => (h d e).1, fun d e => (h d e).2⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
