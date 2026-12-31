module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftAPI
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Soft Maxwell symbol and its right inverse

The Maxwell slot in the soft retarded equations. For a transverse
covector the symbol is right invertible (ADS); we
use the linear numerator of the right inverse to construct a
transverse primitive. As preparation:

* regular coefficient fields on spacetime, for computing with this
  right inverse;
* some algebra, including for a leading aligned current. We exploit
  that its Maxwell extraction annihilates the ray, in proving the
  wave speed cancellation in the soft solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Size.Extensions SmoothBranching.Extensions
open scoped Extensions.Matrix PolyFamily VRing
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

/-! ## Background regularity toolkit -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Setup]

/-- Regular coefficient. Derivative costs only paid above order n. -/
structure Firm (n : ℕ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  bounds {x : Hy (V 4)} : Ev (x ∈ slab) → SeasonAt q₀ n f x

namespace Firm
open scoped FilterAll

variable {n : ℕ} {f : HF E} {g : HF F}

lemma mono {k : ℕ} (hf : Firm n f) (hk : k ≤ n) : Firm k f :=
  ⟨hf.fine, fun hx => (hf.bounds hx).mono hk⟩

lemma pair (hf : Firm n f) (hg : Firm n g) : Firm n (fun x => (f x, g x)) :=
  ⟨filter_all _ => Fine.pair ¡hf.fine ¡hg.fine,
   fun hx => (hf.bounds hx).pair (hg.bounds hx)⟩

lemma const (v : E) : Firm n (fun _ => v) :=
  ⟨.of_forall (Fine.const v), fun _ => SeasonAt.const (.const _)⟩

lemma post [FiniteDimensional ℝ E] {C : E → F} (hf : Firm n f)
    (h : ContDiff ℝ ∞ C) : Firm n (fun x => C (f x)) :=
  ⟨filter_all _ => Fine.post ¡hf.fine fun _ => h.contDiffAt,
   fun hx => (hf.bounds hx).smooth h⟩

lemma spot (hf : Firm n f) : Spot slab q₀ 0 f :=
  .ofTilt hf.fine fun _ hx => by
    simp only [Real.rpow_zero]
    exact (hf.bounds hx).tilt.mono_budget loss.base_le

protected lemma pd (hf : Firm (n+1) f) (i : Fin 4) : Firm n (pd i f) :=
  ⟨filter_all _ => Fine.pd ¡hf.fine i,
   fun hx => (hf.bounds hx).pd i⟩

lemma parts (hf : Firm (n+1) f) : Firm n (CEFE.parts f) :=
  ⟨filter_all _ => Fine.parts ¡hf.fine, fun hx => (hf.bounds hx).parts⟩

lemma ofStatic [Pick] {C : [UIdx] → [Load] → Fld E} (h : Lines.Static C) :
    Firm 19 C :=
  ⟨h.spot.fine, h.season⟩

end Firm
end

variable [Setup]

lemma firm_ref [Ready] [Pick] : Firm 20 refSol :=
  ⟨loaded.mono (·.refFine), fun hx => given.refTame.season hx
    (loaded.mono fun h => h.refFine.cd.contDiffAt)⟩

lemma firm_frame [Ready] [Pick] : Firm 20 frame :=
  firm_ref.post Rules.linear.Split.cof.tubeCL.contDiff

/-! ## Coefficients of the pole inverse -/

open CEFE.Wave

def legInv := blanket port.range (fun m => m⁻¹)

lemma legInv_cd : ContDiff ℝ ∞ legInv := blanket_cd

lemma legInv_eq {m : Mtx} (h : m ∈ port.range) : legInv m = m⁻¹ :=
  (blanket_agree (U := {l : Mtx | l.det ≠ 0}) port.compact
    (isOpen_ne_fun continuous_id.matrix_det continuous_const)
    (fun _ hl => (port_vertical hl).det) (fun _ hl => contDiffAt_matrix_inv hl)
    m h).eq_of_nhds

/-- Maxwell extractor on the curl. -/
def checkCurl (m : Mtx) : Two LorAlg →L[ℝ] MaxA :=
  Lines.asCL fun f => anti (pull₂ (legInv m) f)

lemma checkCurl_eq {m : Mtx} (h : m ∈ port.range) (f : Two LorAlg) :
    checkCurl m f = antiAt m f := by
  change anti (pull₂ (legInv m) f) = _
  rw [legInv_eq h]
  rfl

lemma checkCurl_cd : ContDiff ℝ ∞ checkCurl := by
  refine contDiff_clm_apply_iff.mpr fun f => ?_
  exact (show ContDiff ℝ ∞ (fun n : Mtx => anti (pull₂ n f))
    from by poly_fam).comp legInv_cd

/-- Extractor on the current. -/
def checkCurrent (m : Mtx) : Tri HP →L[ℝ] MaxA :=
  Lines.asCL fun h => readH (pull₃ (legInv m) h)

lemma checkCurrent_eq {m : Mtx} (h : m ∈ port.range) (f : Tri HP) :
    checkCurrent m f = readAt m f := by
  change readH (pull₃ (legInv m) f) = _
  rw [legInv_eq h]
  rfl

lemma checkCurrent_cd : ContDiff ℝ ∞ checkCurrent := by
  refine contDiff_clm_apply_iff.mpr fun f => ?_
  exact (show ContDiff ℝ ∞ (fun n : Mtx => readH (pull₃ n f))
    from by poly_fam).comp legInv_cd

/-- Pole numerator of ADS, in the Maxwell row. Use the pulled-internal
covector as argument ξ. -/
def principal (m : Mtx) (ξ : V 4) : MaxA →L[ℝ] Pot :=
  Lines.asCL fun u => pull₁ m (poleContract (raiseSlot ξ) u)

omit [Setup] in
lemma principal_cd :
    ContDiff ℝ ∞ (fun p : Mtx × V 4 => principal p.1 p.2) := by
  refine contDiff_clm_apply_iff.mpr fun u => ?_
  change ContDiff ℝ ∞ (fun p : Mtx × V 4 => pull₁ p.1 (poleContract (raiseSlot p.2) u))
  poly_fam

def wire (m : Mtx) (k : V 4) : V 4 :=
  pull₁ (legInv m) k

lemma wire_cd : ContDiff ℝ ∞ (fun p : Mtx × V 4 => wire p.1 p.2) := by
  have a : ContDiff ℝ ∞ (fun p : Mtx × V 4 => pull₁ p.1 p.2) := by poly_fam
  exact a.comp ((legInv_cd.comp contDiff_fst).prodMk contDiff_snd)

lemma check_principal {m : Mtx} (hm : m ∈ port.range)
    (k ξ : V 4) (u : MaxA) :
    checkCurl m (wedgeK k (principal m ξ u)) =
      maxSymb (wire m k) (poleContract (raiseSlot ξ) u) := by
  rw [checkCurl_eq hm, antiAt_wedgeK]
  have hi := (port_vertical hm).mul_inv
  change maxSymb _ (pull₁ _ (pull₁ m _)) = _
  rw [← pull₁_mul, hi, pull₁_one, wire, legInv_eq hm]

omit [Setup] in
private lemma cliff (ξ : V 4) (u : MaxA) :
    maxSymb ξ (poleContract (raiseSlot ξ) u) = mdot ξ ξ • u := by vring

omit [Setup] in
private lemma cliff₂ (ξ η : V 4) (u : MaxA) :
    maxSymb ξ (poleContract (raiseSlot η) u) + maxSymb η (poleContract (raiseSlot ξ) u) =
    mdot ξ η • u + mdot η ξ • u := by
  have h := cliff (ξ+η) u
  rw [Rules.linear.Wave.raiseSlot.map_add, Rules.bi.Wave.poleContract.add_left,
      Rules.bi.maxSymb.add_left, Rules.bi.maxSymb.add_right, Rules.bi.maxSymb.add_right,
      Rules.bi.mdot.add_left, Rules.bi.mdot.add_right, Rules.bi.mdot.add_right,
      add_smul, add_smul, add_smul, cliff, cliff] at h
  apply add_right_cancel (b := mdot η η • u)
  apply add_left_cancel (a := mdot ξ ξ • u)
  simpa only [add_assoc] using h

/-- Pole cancellation for two transverse differentiations,
assuming symmetric Hessian data. -/
lemma pole_cross {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Mtx} (hm : m ∈ port.range)
    (k l : V 4) (M : E →L[ℝ] MaxA) (xx xy yy : E) :
    let ξ := wire m k
    let η := wire m l
    checkCurl m (
        wedgeK k (principal m ξ (M xx) + principal m η (M xy)) +
        wedgeK l (principal m ξ (M xy) + principal m η (M yy))) =
      M (mdot ξ ξ • xx + mdot ξ η • xy + mdot η ξ • xy + mdot η η • yy) := by
  dsimp only
  rw [Rules.bi.wedgeK.add_right, Rules.bi.wedgeK.add_right]
  simp only [map_add, map_smul, check_principal hm, cliff]
  rw [add_assoc, ← add_assoc (maxSymb _ _), cliff₂, ← add_assoc, ← add_assoc]

omit [Setup] in
private lemma vanish_pole {L : LorAlg →ₗ[ℝ] V 4} {u : MaxA}
    (h : ∀ i, L (u i) = 0) (h' : ∀ i, L (u i).dual = 0) (v : V 4) (i : Fin 4) :
    L (poleContract v u i) = 0 := by
  have t i : L (rotA (tail v) u i) = 0 := by
    dsimp only [rotA, cross3, w11Sp, row3]
    split_ifs <;> simp only [Rules.linear.LorAlg.dual.map_sub, Rules.linear.LorAlg.dual.map_smul,
      map_sub, map_smul, h', smul_zero, sub_self]
  have hh i : L ((v 0 • u - rotA (tail v) u) i) = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, h, t, smul_zero, sub_self]
  unfold poleContract join row4
  split
  · simp only [contract3, sum3, map_neg, map_add, map_smul, h, smul_zero, add_zero, neg_zero]
  · split_ifs <;> exact hh _

omit [Setup] in
lemma acts_principal {u : MaxA} {P : V 4} (hu : ∀ i, Sym.Kills P (u i))
    (m : Mtx) (ξ : V 4) (j : Fin 4) :
    (principal m ξ u j).act P = 0 := by
  let L := (show IsLinearMap ℝ (fun a : LorAlg => a.act P) by poly_fam).mk' _
  have h := vanish_pole (L := L) (fun i => (hu i).1) (fun i => (hu i).2)
  change L (pull₁ m (poleContract _ u) j) = 0
  simp only [pull₁, push, sum4, map_add, map_smul, h, smul_zero, add_zero]

/-! ## The projected source of an aligned current

The Ward reduction contains a correction involving the divergence of
a processed current. In the relevant case with input an aligned
current, the latter is tangent to the optical rays (on the slab collar).
Moreover the original Maxwell source (before this divergence
correction) has a useful algebraic vanishing.
-/

open Panel

private def perBoth (m : Mtx) : HP →L[ℝ] HP :=
  Lines.asCL (both m)

def perEach (m : Mtx) : Tri HP →L[ℝ] Tri HP :=
  Lines.asCL (each m)

def packTrail (m : Mtx) : Tri HP →L[ℝ] Tri HP :=
  Lines.asCL (trail m)

def unpack (m : Mtx) : Tri HP →L[ℝ] Tri HP :=
  perEach (unsealMat m)

omit [Setup] in
lemma packTrail_cd : ContDiff ℝ ∞ packTrail := by
  refine contDiff_clm_apply_iff.mpr fun h => ?_
  change ContDiff ℝ ∞ fun m => trail m h
  poly_fam

lemma unpack_cd : ContDiff ℝ ∞ unpack := by
  have a : ContDiff ℝ ∞ perEach := by
    refine contDiff_clm_apply_iff.mpr fun h => ?_
    change ContDiff ℝ ∞ fun m => each m h
    poly_fam
  exact a.comp (show ContDiff ℝ ∞ unsealMat from blanket_cd)

private lemma unseal_mul {m : Mtx} (hm : m ∈ port.range) :
    unsealMat m * sealMat m = 1 := by
  have e : unsealMat m = (m.det ^ 2)⁻¹ • m :=
    (blanket_agree (f := fun n : Mtx => (n.det ^ 2)⁻¹ • n) (U := {l : Mtx | l.det ≠ 0}) port.compact
      (isOpen_ne_fun continuous_id.matrix_det continuous_const)
      (fun _ hl => (port_vertical hl).det)
      (fun _ hl => ((contDiffAt_id.matrix_det.pow _).inv (pow_ne_zero _ hl)).smul contDiffAt_id)
      m hm).eq_of_nhds
  rw [e, sealMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul m.det, ← sq, inv_smul_smul₀ (pow_ne_zero _ (port_vertical hm).det)]

lemma unpack_file {m : Mtx} (hm : m ∈ port.range) (h : Tri HP) :
    unpack m (fileAt m h) = h := by
  change each _ (each _ h) = _
  funext i
  simp only [each, both, Matrix.mulVec_mulVec, unseal_mul hm, Matrix.one_mulVec]

omit [Setup] in
lemma pack_allowed {m : Mtx} {h : Tri HP} (hh : lowSlot (colegs m) h = 0) :
    packTrail m h = fileAt m h := by
  change fileAt m h - stain m _ = _
  rw [hh, (show IsLinearMap ℝ (stain m) by poly_fam).map_zero, sub_zero]

section
variable [Load]

/-- Amplitude of the sealed current along the beam. -/
def cap (s : Bool) (x : V 4) : HP :=
  both (sealMat (frame x)) (0, Lines.time s x • Lines.inside s x)

/-- Maxwell source coefficient for an aligned current. -/
def tap (s : Bool) (x : V 4) : ℝ →L[ℝ] MaxA :=
  Lines.asCL fun r => r • checkCurrent (frame x) (pp s x)

variable {s : Bool} {x : V 4} (hx : Lines.Illuminated s x)

include hx

lemma pp_eq : pp s x = Sym.ppH (frame x) (optic s x) := by
  unfold pp
  rw [hx.whole_eq]
  rfl

variable [Sym.API]

lemma pp_file :
    packTrail (frame x) (pp s x) = fileAt (frame x) (pp s x) :=
  pack_allowed ((pp_eq hx).symm ▸ Sym.API.pp_allowed hx.light)

lemma pack_pp :
    packTrail (frame x) (pp s x) = long4 (beam s x) (cap s x) := by
  rw [pp_file hx]
  funext i
  change perBoth _ (0, Lines.whole s x i) =
    beam s x i • perBoth _ (0, Lines.time s x • Lines.inside s x)
  rw [hx.whole, Pi.smul_apply, ← map_smul]
  congr 1
  rw [Prod.smul_mk, smul_zero, smul_comm (beam s x i)]
  rfl

lemma unpack_pp (hm : frame x ∈ port.range) :
    unpack (frame x) (packTrail (frame x) (pp s x)) = pp s x := by
  rw [pp_file hx, unpack_file hm]

lemma tap_pole (hm : frame x ∈ port.range) (ξ : V 4) (r : ℝ) (j : Fin 4) :
    (principal (frame x) ξ (tap s x r) j).act (Lines.inside s x) = 0 := by
  change (principal _ _ (r • checkCurrent (frame x) (pp s x)) j).act _ = _
  rw [map_smul, Pi.smul_apply, Rules.bi.LorAlg.act.smul_left, checkCurrent_eq hm,
      pp_eq hx, hx.inside_eq, acts_principal (Sym.API.pp_kills hx.light), smul_zero]

end

section
variable [Ready] [Pick] [SymAPI]

lemma cap_firm (s : Bool) : Firm 19 (cap s) := by
  have h : ContDiff ℝ ∞ (fun p : Mtx × ℝ × V 4 =>
      both (sealMat p.1) (0, p.2.1 • p.2.2)) := by poly_fam
  exact ((firm_frame.mono (Nat.le_succ _)).pair
    ((Firm.ofStatic (SymAPI.time s)).pair (Firm.ofStatic (SymAPI.inside s)))).post h

lemma pp_firm (s : Bool) : Firm 19 (pp s) :=
  (Firm.ofStatic (SymAPI.whole s)).post
    (show ContDiff ℝ ∞ (fun p : Current => (fun i => (0,p i)) : Current → Tri HP)
     from by poly_fam)

lemma tap_firm (s : Bool) : Firm 19 (tap s) := by
  let g (p : Mtx × Tri HP) : ℝ →L[ℝ] MaxA :=
    Lines.asCL fun r => r • checkCurrent p.1 p.2
  apply Firm.post ((firm_frame.mono (Nat.le_succ _)).pair (pp_firm s)) (C := g)
  exact contDiff_clm_apply_iff.mpr fun r => contDiff_const.smul
    ((checkCurrent_cd.comp contDiff_fst).clm_apply contDiff_snd)

end

/-! ## Speed response: pointwise algebra

To calculate the leading coframe response to a null-square current,
one goes through:

* a Maxwell primitive using the pole numerator;
* a potential via Cartan gauge;
* the linearized F equation (for U), through a Cartan primitive;
* speed functional on U.

Here are two contractions on forms along the way (`hit`, `flash`).
If the first contraction vanishes on the primitive, as predicted by
`tap_pole`, we will gain on this contraction on the potential and so
(after the F equation) on the second contraction on U.
-/

section
open scoped Toll.Tactic

def hit (P : V 4) (a : LorAlg) : V 4 := a.act P

def flash (P : V 4) (t : TAlg) : ℝ := mdot P t.e

variable {E F G : Type}

def onOne (B : E → F → G) (p : E) (t : Frm F) : Frm G :=
  fun i => B p (t i)

def onTwo (B : E → F → G) (p : E) (t : Two F) : Two G :=
  map₂ (B p) t

def link (a e : Frm (V 4)) : Two ℝ := w11 mdot a e

omit [Setup]

@[toll_rule] theorem bi_hit : IsBilinearMap ℝ hit := by poly_fam
@[toll_rule] theorem bi_flash : IsBilinearMap ℝ flash := by poly_fam
@[toll_rule] theorem bi_link : IsBilinearMap ℝ link := by poly_fam

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] {B : E → F → G}

@[toll_rule]
theorem bi_onOne (h : IsBilinearMap ℝ B) : IsBilinearMap ℝ (onOne B) where
  add_left _ _ _ := funext fun _ => h.add_left ..
  smul_left _ _ _ := funext fun _ => h.smul_left ..
  add_right _ _ _ := funext fun _ => h.add_right ..
  smul_right _ _ _ := funext fun _ => h.smul_right ..

@[toll_rule]
theorem bi_onTwo (h : IsBilinearMap ℝ B) : IsBilinearMap ℝ (onTwo B) where
  add_left _ _ _ := Prod.ext (funext fun _ => h.add_left ..) (funext fun _ => h.add_left ..)
  smul_left _ _ _ := Prod.ext (funext fun _ => h.smul_left ..) (funext fun _ => h.smul_left ..)
  add_right _ _ _ := Prod.ext (funext fun _ => h.add_right ..) (funext fun _ => h.add_right ..)
  smul_right _ _ _ :=
    Prod.ext (funext fun _ => h.smul_right ..) (funext fun _ => h.smul_right ..)

private lemma speed_dot (P : V 4) (u : Frm TAlg) (v : V 4) :
    mdot P (legsMat (legs u) *ᵥ v) =
    contract4 v (onOne flash P u) := by vring

private lemma fℓ_flash (P : V 4) (I : Tcr) (e : Frm (V 4)) (a : Pot) :
    onTwo flash P (-Fℓ I (kinetic e a)) = I.Ω • link (onOne hit P a) e := by vring

theorem fixR (h : IsBilinearMap ℝ B) (y : F) : IsLinearMap ℝ (fun x => B x y) :=
  ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩

theorem fixL (h : IsBilinearMap ℝ B) (x : E) : IsLinearMap ℝ (B x) :=
  ⟨fun _ _ => h.add_right .., fun _ _ => h.smul_right ..⟩

theorem zeroL (h : IsBilinearMap ℝ B) (y : F) : B 0 y = 0 :=
  (fixR h y).map_zero

theorem zeroR (h : IsBilinearMap ℝ B) (x : E) : B x 0 = 0 :=
  (fixL h x).map_zero

private lemma fb_flash (P : V 4) (I : Tcr) (z : Two LorAlg) :
    onTwo flash P (Fb I z) = 0 := by vring

lemma low_flash (P : V 4) (u v : Split)
    (hi : v.I = 0) (hu : v.U = 0) :
    onTwo flash P (-(low₁ u v).F) =
      u.I.Ω • link (onOne hit P v.a) u.e := by
  have he : v.e = 0 := congrArg legs hu
  change onTwo flash P (-(Fc _ _ + Fb _ _ + Fℓ _ _ +
      (Fc _ _ + Fb _ _ + Fℓ _ (ell₁ u v)))) = _
  rw [hi, hu, ell₁, he]
  simp only [zeroL Rules.bi.Fc, zeroL Rules.bi.Fb, zeroL Rules.bi.Fℓ, zeroR Rules.bi.Fc,
    zeroL Rules.bi.kinetic, add_zero, zero_add]
  rw [neg_add, (bi_onTwo bi_flash).add_right,
    (fixL (bi_onTwo bi_flash) P).map_neg, fb_flash, neg_zero, zero_add, fℓ_flash]

end

lemma speed_flash [Load] {s : Bool} {x : V 4} (hx : Lines.Illuminated s x) (u : Frm TAlg) :
    Lines.speed s x (legs u) =
      contract4 (beam s x) (onOne flash (Lines.inside s x) u) := by
  rw [hx.speed_eq, Sym.speed, Sym.sweep, speed_dot, hx.inside_eq, ← hx.time_eq, hx.vec_eq,
    Rules.bi.contract4.smul_left, smul_eq_mul, mul_div_cancel_left₀ _ hx.time_ne]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft
