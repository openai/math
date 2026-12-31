module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacCompass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTRotate

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Cartan formula and the eye signals

Evaluate the compact Lie action on closed curvature forms, in the
electric/magnetic representation. Compare ADS charge calibration.

* We prove Cartan's formula in the cylinder frame, specialized to
  our time + rotation generators. The bracket correction removes
  both the connection and a constant internal rotation; together with
  the rotation on form slots this leaves a simple rotation on both
  indices of the electric and magnetic tensors. For the concrete
  polynomial identity we project to a scalar form.
* Apply to two closed forms from a free solution in regular variables,
  both obtained from the same signal by linking in the tractor.
* By differentiating along the drift (quaternion exponential) we
  identify this action with that on graviton coefficients.
* We also record C¹ bounds for the low-band eye signals. For the two
  helicities separately, we estimate Sobolev norms via the same signed
  calculus used in the energy calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VRing
section
open scoped PolyFamily

open CEFE KV Action
open scoped ContDiff FastInstances FastInstances.Normed

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-! ## Cartan formula -/

def along (y : V 4) (dv : Frm E) : E :=
  sum4 fun i => y i • dv i

lemma along_eq (y : V 4) (dv : Frm E) : along y dv = ∑ i, y i • dv i := by
  rw [Fin.sum_univ_four]; rfl

def inside (y : V 4) (P : Two E) : Frm E :=
  fun j => along y fun i => P.get i j

def insideTri (y : V 4) (T : Tri E) : Two E :=
  (row3 (y 3 • T 2 - y 2 • T 3)
    (y 1 • T 3 - y 3 • T 1) (y 2 • T 1 - y 1 • T 2),
   fun i => y i.succ • T 0 - y 0 • T i.succ)

def onForms (b : V 3) (P : Two E) : Two E :=
  d₁ fun i => inside ((rotSlot b).γ.act (ESU.leg i)) P

lemma inside_bil : IsBilinearMap ℝ (@inside E _ _) := by poly_fam

end

def fieldDerivative (b : V 3) (y : V 4) : Frm (V 4) :=
  fun i => (-(ESU.A₀ i).br (along y ESU.A₀ + rotSlot b)).e

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- `Q` are the frame derivatives of a 2-form `P`,
`R` are four copies of the form with the connection action applied. -/
def dP (P : Two E) (Q R : Frm (Two E)) : Tri E :=
  d₂ (fun i => Q i - two fun j k => sum4 fun l =>
    ESU.gamma i j l • P.get l k + ESU.gamma i k l • P.get j l)
    + cyc (fun i j k => (R i).get j k)

def dInterior (b : V 3) (y : V 4) (P : Two E) (Q R : Frm (Two E)) : Two E :=
  d₁ (fun i j =>
    inside (fieldDerivative b y i) P j + inside y (Q i) j -
      along (ESU.gamma i j) (inside y P))
    + d₁ (fun i => inside y (R i))

lemma cartan_real (b : V 3) (y : V 4) (P : Two ℝ) (Q R : Frm (Two ℝ)) :
    dInterior b y P Q R + insideTri y (dP P Q R) =
      along y Q + along y R + onForms b P := by
  vring

variable {F : Type} [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F)

lemma map_along (y a) :
    g (along y a) = along y (fun i => g (a i)) := by
  simp only [along_eq, map_sum, map_smul]

lemma map_get (P : Two E) i j : g (P.get i j) = (map₂ g P).get i j :=
  (FormCalc.get_map g.isLinear ..).symm

lemma map_inside y P i :
    g (inside y P i) = inside y (map₂ g P) i := by
  simp only [inside, map_along, map_get]

lemma map₂_two (r) :
    map₂ g (two r) = two (fun i j => g (r i j)) := by
  refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
  fin_cases i <;> rfl

lemma map₂_add P Q : map₂ g (P+Q) = map₂ g P + map₂ g Q :=
  Prod.ext (funext fun _ => map_add g _ _) (funext fun _ => map_add g _ _)

lemma map₂_sub P Q : map₂ g (P-Q) = map₂ g P - map₂ g Q :=
  Prod.ext (funext fun _ => map_sub g _ _) (funext fun _ => map_sub g _ _)

lemma map₂_along y Q :
    map₂ g (along y Q) = along y (fun i => map₂ g (Q i)) := by
  let u : Two E →ₗ[ℝ] Two F := ⟨⟨map₂ g, map₂_add g⟩, fun _ _ =>
    Prod.ext (funext fun _ => map_smul g _ _) (funext fun _ => map_smul g _ _)⟩
  exact map_along u y Q

lemma map_cyc r i :
    g (cyc r i) = cyc (fun i j k => g (r i j k)) i :=
  congrFun (FormCalc.tri_lin g.isLinear r) i

lemma via_map₂ {P Q : Two E} (h : ∀ g : E →ₗ[ℝ] ℝ, map₂ g P = map₂ g Q) : P = Q := by
  apply Two.ext
  let c := Module.Free.chooseBasis ℝ E
  intro i j
  refine c.ext_elem fun k => ?_
  change (c.coord k) _ = (c.coord k) _
  rw [map_get, map_get, h]

lemma cartan (b : V 3) (y : V 4) (P : Two E) (Q R : Frm (Two E)) (hc : dP P Q R = 0) :
    dInterior b y P Q R = along y Q + along y R + onForms b P := by
  apply via_map₂
  intro f
  have h : dP (map₂ f P) (fun i => map₂ f (Q i)) (fun i => map₂ f (R i)) = 0 := by
    funext i
    have h := congrArg f (congrFun hc i)
    simpa only [dP, Pi.add_apply, d₂, map_add, map_cyc, map_get, map₂_sub, map₂_two,
      sum4_eq, map_sum, map_smul, Pi.zero_apply, map_zero] using h
  have k := cartan_real b y (map₂ f P) (fun i => map₂ f (Q i)) (fun i => map₂ f (R i))
  rw [h, show insideTri y (0 : Tri ℝ) = 0 by vring, add_zero] at k
  simp only [dInterior, onForms, map₂_add, map₂_along, d₁, map₂_two, map_add,
    map_sub, map_along, map_inside]
  exact k

end

lemma map₂_along_left {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {m : E → F → G} (hm : IsBilinearMap ℝ m) (y : V 4) (u : Frm E) (v : Two F) :
    map₂ (m (along y u)) v = along y (fun i => map₂ (m (u i)) v) :=
  map_along ((FormCalc.lft (FormCalc.bil02 hm) v).mk') y u

lemma compact_cartan [TractorAPI] [GeoExterior]
    (a : ℝ) (b : V 3) {P : ESU → Two TAlg} {p}
    (hs : CmAt ESU 1 P p) (hc : connDiff₂ P p = 0) :
    compactLie a b P p =
      along (compactField a b p) (Ed P p) + onForms b (P p) - map₂ (rotSlot b).br (P p) := by
  let z : ChargeVec := (a,b,0,0)
  let X := genAt z
  let Y := fun q => (X q).e
  let y := Y p
  rw [← TractorAPI.compact_e]
  have hx : X p = along y ESU.A₀ + rotSlot b := by
    rw [along_eq, show y = compactField a b p from TractorAPI.compact_e ..]
    exact TractorAPI.compact ..
  let v := fun q => inside (Y q) (P q)
  have he : Ed v p = fun i =>
      inside (fieldDerivative b y i) (P p) + inside y (Ed P p i) := by
    have h : IsBilinearMap ℝ (fun x : TAlg => fun P : Two TAlg => inside x.e P) := by poly_fam
    refine (Ed_bilinear h ((TractorAPI.smooth z p).of_le (by simp)) hs).trans ?_
    funext i
    have ht : Ed X p i = - (ESU.A₀ i).br (along y ESU.A₀ + rotSlot b) := by
      rw [← hx]; exact eq_neg_of_add_eq_zero_left (TractorAPI.parallel ..)
    rw [ht]; rfl
  have br : IsBilinearMap ℝ TAlg.br := by poly_fam
  let R := fun i => map₂ (ESU.A₀ i).br (P p)
  have hc' : dP (P p) (Ed P p) R = 0 := by
    simp only [dP, R, FormCalc.get_map (FormCalc.rgt br _)]
    unfold connDiff₂ Ed₂ ED₂ w12 at hc
    unfold Ed
    exact hc
  have h : connDiff v p = dInterior b y (P p) (Ed P p) R := by
    unfold connDiff Ed₁ dInterior
    congr 1
    · congr 1
      funext i j
      change Ed v p i j - _ = _
      rw [he]; rfl
    · have hb : (fun i j => (ESU.A₀ i).br (v p j)) =
          fun i => inside y (R i) := funext fun i => funext fun j =>
        map_inside (FormCalc.rgt br (ESU.A₀ i)).mk' y (P p) j
      rw [← hb]; rfl
  have heq : compactLie a b P p = connDiff v p - map₂ (X p).br (P p) := by
    unfold v inside
    simp only [along_eq, compactLie, Y, X, z]
  rw [heq, h, cartan b y _ _ _ hc', hx, (FormCalc.bil02 br).add_left,
    map₂_along_left br]
  abel

/-! ## Inserting the tractor -/

lemma map_forms {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F) b P :
    map₂ g (onForms b P) = onForms b (map₂ g P) := by
  simp only [onForms, d₁, map₂_two, map_sub, map_inside]

def link : Bool → Tcr → LorAlg → TAlg
  | false => insertJ
  | true => fun I m => -insertJ I m.dual

lemma link_bil (c) : IsBilinearMap ℝ (link c) := by
  cases c <;> rw [link] <;> poly_fam

lemma link_rot (c I m b) :
    (rotSlot b).br (link c I m) =
      link c ((rotSlot b).act I) m + link c I ((rotSlot b).γ.br m) := by
  cases c <;> vring

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def wind (f : ESU → E) (p : ESU) (a : ℝ) (b : V 3) : E :=
  along (compactField a b p) (Ed f p)

variable [GeoExterior] (a : ℝ) (b : V 3) {p : ESU}

lemma wind_bil {m : E → F → G} (hm : IsBilinearMap ℝ m)
    {f g} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    wind (fun q => m (f q) (g q)) p a b =
      m (wind f p a b) (g p) + m (f p) (wind g p a b) := by
  unfold wind
  rw [Ed_bilinear hm hf hg]
  simp only [along, sum4, hm.add_left, hm.smul_left, hm.add_right, hm.smul_right, smul_add]
  abel

lemma wind_map {m : E → F} (hm : IsLinearMap ℝ m)
    {f} (hf : CmAt ESU 1 f p) :
    wind (fun q => m (f q)) p a b = m (wind f p a b) := by
  unfold wind
  rw [Ed_linear hm hf]
  exact (map_along hm.mk' _ _).symm

lemma wind_I [TractorAPI] :
    wind ESU.I₀ p a b = (rotSlot b).act (ESU.I₀ p) := by
  have hm : IsLinearMap ℝ (fun x : TAlg => x.act (ESU.I₀ p)) := by poly_fam
  have h := TractorAPI.stab (a,b,0,0) p
  rw [TractorAPI.compact, hm.map_add, ← along_eq] at h
  have hd i : Ed ESU.I₀ p i = - (ESU.A₀ i).act (ESU.I₀ p) :=
    eq_neg_of_add_eq_zero_left (congrFun (par_I₀ p) i)
  rw [eq_neg_of_add_eq_zero_right h]
  simp only [wind, along, sum4, hm.map_add, hm.map_smul, hd, smul_neg]
  abel

def tipped (b : V 3) (M : Two LorAlg) : Two LorAlg :=
  onForms b M - map₂ (rotSlot b).γ.br M

lemma compact_link [TractorAPI]
    (c : Bool) {H : ESU → Two LorAlg} (hs : CmAt ESU 1 H p)
    (hc : connDiff₂ (fun q => map₂ (link c (ESU.I₀ q)) (H q)) p = 0) :
    compactLie a b (fun q => map₂ (link c (ESU.I₀ q)) (H q)) p =
      map₂ (link c (ESU.I₀ p)) (wind H p a b + tipped b (H p)) := by
  let I := ESU.I₀ p
  let J := (rotSlot b).act I
  have hm := FormCalc.bil02 (link_bil c)
  have hI : CmAt ESU 1 ESU.I₀ p := (cm_I₀ p).of_le (by simp)
  have hr : map₂ (rotSlot b).br (map₂ (link c I) (H p)) =
      map₂ (link c J) (H p) + map₂ (link c I) (map₂ (rotSlot b).γ.br (H p)) :=
    Prod.ext (funext fun _ => link_rot ..) (funext fun _ => link_rot ..)
  have hf : map₂ (link c I) (onForms b (H p)) =
      onForms b (map₂ (link c I) (H p)) :=
    map_forms (FormCalc.rgt (link_bil c) I).mk' ..
  rw [compact_cartan a b _ hc, ← wind, wind_bil a b hm hI hs,
    wind_I, hr, hm.add_right, tipped, (FormCalc.rgt hm _).map_sub, hf]
  · unfold J I
    abel
  · refine (hI.prodMk hs).postcomp (p := fun z => map₂ (link c z.1) z.2) ?_
    cases c <;> simp only [link] <;> poly_fam

end

lemma link_plain {u : Phase} (I : Tcr) (h : u.c = 0) :
    -Generator.pCoord I (u.plane 1) = map₂ (link false I) u.F ∧
    Generator.bCoord I (u.plane 1) = map₂ (link true I) u.F := by
  have hk (e) : kinetic e 0 = 0 := (show IsLinearMap ℝ (kinetic e) by poly_fam).map_zero
  have hf (v : LorAlg) : -couple I (v,0) = link false I v := by vring
  have ht (v : LorAlg) : bCouple I (v,0) = link true I v := by vring
  rw [Phase.plane, h, hk]
  exact ⟨Prod.ext (funext fun _ => hf _) (funext fun _ => hf _),
    Prod.ext (funext fun _ => ht _) (funext fun _ => ht _)⟩

open Filter Topology

lemma closed_link [GeoExterior] {v} (hv : Plain Set.univ v) {H : ESU → Two LorAlg}
    (he : ∀ q ∈ ESU.half, (v q).F = H q) (c : Bool) {p} (hp : 0 < ESU.z p) :
    connDiff₂ (fun q => map₂ (link c (ESU.I₀ q)) (H q)) p = 0 := by
  have hn : ∀ᶠ q in 𝓝 p, q ∈ iSlab Set.univ := by
    have hz : Continuous ESU.z :=
      (show ContDiff ℝ ∞ Tcr.Ω by poly_fam).continuous.comp cm_I₀.continuous
    filter_upwards [hz.continuousAt.eventually (lt_mem_nhds hp)]
      with q hq using ⟨trivial, (show 0 < ESU.z q from hq).le⟩
  have hp' := hn.self_of_nhds
  have cong {u w} (h : u =ᶠ[𝓝 p] w) : connDiff₂ u p = connDiff₂ w p :=
    congrArg₂ (· + ·) (Ed₂_congr h) (congrArg _ h.self_of_nhds)
  cases c
  · have hs : CmAt ESU 2 (fun q => (v q).a) p :=
      ((hv.smooth p hp').of_le (by decide)).postcomp (p := Phase.a) (by poly_fam)
    refine (cong ?_).trans (connDiff₂_connDiff hs)
    filter_upwards [hn] with q hq
    rw [hv.curvature _ hq, ← he q hq.2, (link_plain _ (hv.c_zero _ hq)).1]
  · refine (cong ?_).trans (hv.closed p hp')
    filter_upwards [hn] with q hq
    rw [hv.dual _ hq, ← he q hq.2, (link_plain _ (hv.c_zero _ hq)).2]

open ADS.Wave CEFE.Wave Wave.WStable in
lemma lie_of_wind [GeoExterior] [TractorAPI] [Request] [Design] [Moment] (x y : Tune)
    {v} (hv : Plain Set.univ v) (he : ∀ q ∈ ESU.half, (v q).F = eyeMix x q)
    {p} (hp : 0 < ESU.z p) (hs : CmAt ESU 1 (eyeMix x) p) (a : ℝ) (b : V 3)
    (hw : wind (eyeMix x) p a b + tipped b (eyeMix x p) = eyeMix y p) :
    compactLie a b (eyeP x) p = eyeP y p ∧ compactLie a b (eyeB x) p = eyeB y p := by
  have h c := compact_link a b c hs (closed_link hv he c hp)
  simp only [hw] at h
  unfold eyeP eyeB
  exact ⟨h false, h true⟩

end

set_option linter.unusedSectionVars false

open scoped VacuumCollapse.Extensions.Matrix

open Matrix
open scoped ContDiff ComplexConjugate Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean FastInstances.Elementwise

sb_fix_matrix

section
open SmoothBranching.Extensions

/-! ## The rotation flow -/

def rotor (b : V 3) (u : ℝ) : S3 := S3.exp (u • (2:ℝ)⁻¹ • b)

def drift (a : ℝ) (b : V 3) (p : ESU) (u : ℝ) : ESU :=
  (p.1 + u * a, rotor b u * p.2 * (rotor b u)⁻¹)

variable (a : ℝ) (b : V 3)

lemma rotor0 : rotor b 0 = 1 := by rw [rotor, zero_smul, S3.exp_zero]

lemma drift0 (p) : drift a b p 0 = p := by simp [drift, rotor0]

lemma rotor_deriv :
    HasDerivAt (fun u => (rotor b u).1) (packQ ((2:ℝ)⁻¹ • b) 0) 0 := by
  have h := S3.hasDerivAt_exp_smul 0 ((2:ℝ)⁻¹ • b)
  rw [zero_smul, S3.exp_zero, S3.basisAt, S3.val_one, mulQ_one] at h
  exact h

lemma rotor_mat_deriv :
    HasDerivAt (fun u => S3.rotate (rotor b u)) (cross3Mat b) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have h := S2.hasDerivAt_spin_half 0 b ⟨Pi.single j 1, by rw [single_dotProduct, one_mul, Pi.single_eq_same]⟩
  simp only [div_eq_mul_inv, mul_smul, zero_smul, S3.exp_zero, S2.rotate_one] at h
  simp only [S2.rotate, mulVec_single_one] at h
  exact hasDerivAt_pi.1 h i

lemma tan_basis (q : S3) :
    S3.basisAt q (KV.tan q (cross3 b (S3.xyz q))) = packQ (cross3 b (S3.xyz q)) 0 := by
  have h : reQ (mulQ (packQ (cross3 b (S3.xyz q)) 0) (conjQ q.1)) = 0 := by
    rw [re_mulQ_conj, dot_Q, imQ_packQ, reQ_packQ, zero_mul, add_zero,
      cross3_dot, show imQ q.1 = S3.xyz q from rfl,
      cross3_self, dotProduct_zero]
  rw [S3.basisAt, KV.tan]
  conv_lhs => arg 1; arg 2; rw [← h]
  rw [packQ_imQ_reQ, mulQ_assoc, ← S3.val_inv, S3.mulQ_inv_left, mulQ_one]

lemma drift_space_deriv (p : ESU) :
    HasDerivAt (fun u => (drift a b p u).2.1) (packQ (cross3 b (S3.xyz p.2)) 0) 0 := by
  have e : (fun u => (drift a b p u).2.1) =
      fun u => packQ (S3.rotate (rotor b u) *ᵥ S3.xyz p.2) (reQ p.2.1) := by
    funext u
    rw [← S3.adj_packQ]
    unfold S3.xyz
    rw [packQ_imQ_reQ]; rfl
  let L : Mat 3 3 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap {
    toFun M := M *ᵥ S3.xyz p.2
    map_add' := fun _ _ => add_mulVec ..
    map_smul' := fun _ _ => smul_mulVec ..
  }
  rw [e, ← cross3Mat_mulVec]
  have h := L.hasFDerivAt.comp_hasDerivAt _ (rotor_mat_deriv b)
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_pi.mp h 0
  · exact hasDerivAt_pi.mp h 1
  · exact hasDerivAt_pi.mp h 2
  · exact hasDerivAt_const _ _

lemma drift_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {p} (hf : CmAt ESU 1 f p) :
    HasDerivAt (fun u => f (drift a b p u)) (wind f p a b) 0 := by
  let g := fun t : V 1 => drift a b p (t 0)
  have g0 : g (fun _ => 0) = p := drift0 ..
  have hr : Cd (flat 1) S3 1 (fun t => rotor b (t 0)) := by
    unfold rotor
    refine S3.cd_exp.comp (Cm.cd _ ?_)
    rw [cm_iff_contDiff]
    exact ((contDiff_apply ℝ ℝ 0).smul contDiff_const)
  have hg : Cd (flat 1) ESU 1 g := by
    refine Cd.prodMk (Cm.cd _ ?_) ((hr.mulS3 cd_const).mulS3 (S3.cd_inv.comp hr))
    rw [cm_iff_contDiff]
    exact contDiff_const.add ((contDiff_apply ℝ ℝ 0).mul contDiff_const)
  let j := jac (flat 1) ESU g (fun _ => 0) *ᵥ (fun _ => 1)
  have step {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {w : ESU → F} (hw : CmAt ESU 1 w p) :
      HasDerivAt (fun u => w (drift a b p u)) (mderiv ESU w p j) 0 := by
    have h₀ : CmAt ESU 1 w (g (fun _ => 0)) := by rw [g0]; exact hw
    have hid : HasDerivAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => 1) 0 :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_id' 0
    have h := (hasMDerivAt_flat.mp ((h₀.comp (p := g) (fun _ => 0) (hg _)).hasMDerivAt le_rfl)).comp_hasDerivAt _ hid
    rw [mderiv_comp (M := flat 1) (N := ESU) (p := g) (g := w) (fun _ => 0) h₀ (hg _), g0] at h
    exact h
  have hi : Function.Injective (mderiv ESU ESU.incl p) := by
    intro x y h
    rw [ESU.mderiv_incl, ESU.mderiv_incl] at h
    rw [← vecT_space x, ← vecT_space y]
    exact congrArg₂ _ (congrArg Prod.fst h) (sph.frame_injective _ (congrArg Prod.snd h))
  have e : j = ESU.frame p *ᵥ KV.compactField a b p := by
    refine hi ((step (ESU.cm_incl _)).unique ?_)
    rw [ESU.mderiv_incl_fr, KV.compactField, vecT_zero, space_vecT, tan_basis]
    refine HasDerivAt.prodMk ?_ (drift_space_deriv a b p)
    change HasDerivAt (fun t => p.1 + t * a) _ _
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add p.1
  have h := step hf
  rw [e, mderiv_mulVec_fr] at h
  rw [wind, along_eq]
  exact h

open Wave.WStable

/-! ## Turning infinitesimally -/

lemma mirror_turn f q : TT.mirror f q = Spin.turn q (f (S3.mirror q)) := by
  have e : (Reflection.rot q).map Complex.ofReal = -(Spin.rot3 q)ᵀ := by
    rw [← Spin.rot3_inv]
    ext i j
    exact Complex.ofReal_neg _
  simp only [TT.mirror, TT.mirrorPoint, e, transpose_neg, transpose_transpose,
    Matrix.neg_mul, neg_mul_neg, Spin.turn]

lemma mirror_conj (r q : S3) : S3.mirror (r*q*r⁻¹) = r * S3.mirror q * r⁻¹ := by
  simp only [S3.mirror, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  rw [show r * -q⁻¹ = -(r*q⁻¹) from Subtype.ext (mulQ_neg ..)]
  exact (Subtype.ext (neg_mulQ ..)).symm

def poleEntry (i j : Tone) : ℂ :=
  match i.1, j.1 with
  | .neg, .neg => GMode.rotCoeff b i.2 j.2
  | .pos, .pos => conj (GMode.rotCoeff b i.2 j.2)
  | _, _ => 0

lemma pole_same {i j} (h : poleEntry b i j ≠ 0) :
    i.1 = j.1 ∧ i.2.1 = j.2.1 := by
  rcases i with ⟨s,i⟩; rcases j with ⟨t,j⟩
  cases s <;> cases t <;> simp [poleEntry] at h ⊢ <;>
    exact of_not_not fun e => h (GMode.rotCoeff_of_ne _ _ _ e)

def barMat : CM 3 →L[ℝ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun g := g.map (starRingEnd ℂ)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }

lemma barMat_smul (c : ℂ) (x) : barMat (c • x) = conj c • barMat x :=
  Matrix.ext fun i j => map_mul (starRingEnd ℂ) c (x i j)

variable [Request] [Design] [Moment]

def Turns (f : Cal → S3 → CM 3) : Prop :=
  ∀ j q, HasDerivAt
    (fun u => Spin.turn (rotor b u)⁻¹ (f j (rotor b u * q * (rotor b u)⁻¹)))
    (∑ i : Cal, poleEntry b i.tone j.tone • f i q) 0

lemma turns_blade : Turns b (fun j => blade j.tone) := by
  rintro ⟨⟨s,n,j⟩,hle⟩ q
  let e := fun i : GMode.SpatialIx n => (⟨(s,⟨n,i⟩),hle⟩ : Cal)
  have he : Function.Injective e := by
    intro i j h
    simpa [e] using congrArg Cal.tone h
  rw [← Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)]
  · have h := GMode.spatial_rotate_deriv (rotor0 b) (rotor_deriv b) ⟨n,j⟩ q
    dsimp only [e]
    cases s
    · have k := barMat.hasFDerivAt.comp_hasDerivAt _ h
      simp only [map_sum, barMat_smul] at k
      simp only [blade, Function.comp_apply, reverseFor, Spin.turn_conj]
      exact k
    · exact h
  · rintro ⟨⟨t,k,i⟩,hi⟩ hir
    apply smul_eq_zero_of_left
    by_contra h
    obtain ⟨rfl,rfl⟩ : t = s ∧ k = n := pole_same _ h
    exact hir ⟨i,rfl⟩

lemma turns_mirror {f} (h : Turns b f) : Turns b (fun i => TT.mirror (f i)) := by
  intro j q
  have e (r : S3) X : Spin.turn r⁻¹ (Spin.turn (r*q*r⁻¹) X) =
      Spin.turnL q (Spin.turn r⁻¹ X) := by
    rw [Spin.turnL_apply, ← Spin.turn_mul, ← Spin.turn_mul, ← mul_assoc, inv_mul_cancel_left]
  have g (r : S3) : Spin.turn r⁻¹ (TT.mirror (f j) (r*q*r⁻¹)) =
      Spin.turnL q (Spin.turn r⁻¹ (f j (r * S3.mirror q * r⁻¹))) := by
    rw [mirror_turn, mirror_conj, e]
  simp only [g]
  simp only [mirror_turn]
  have k := ((Spin.turnL q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (h j (S3.mirror q))
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_sum, map_smul] at k
  exact k

lemma turns_flare : Turns b (fun i => flare i.tone) := by
  let f (s : Sense) (i : Cal) := match s with
    | .pos => TT.mirror (blade i.tone)
    | .neg => blade i.tone
  have h s : Turns b (f s) := by
    cases s
    · exact turns_mirror b (turns_blade b)
    · exact turns_blade b
  intro j q
  change HasDerivAt (fun u => Spin.turn _ (f j.tone.1 j _)) (∑ i, _ • f i.tone.1 i q) _
  refine (h j.tone.1 j q).congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  by_cases e : poleEntry b i.tone j.tone = 0
  · rw [e, zero_smul, zero_smul]
  · rw [(pole_same _ e).1]

abbrev Panel := CM 3 × CM 3
def turnPanel (q : S3) : Panel →L[ℂ] Panel := (Spin.turnL q).prodMap (Spin.turnL q)

lemma beat_deriv (i : Tone) (t : ℝ) : HasDerivAt (fun u => beat i (t + u*a))
    ((-Complex.I * i.freq * a) * beat i t) 0 := by
  have h : HasDerivAt (fun u => t + u*a) a 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add t
  have k := (h.ofReal_comp.const_mul (-Complex.I * i.freq)).cexp
  rw [zero_mul, add_zero, mul_comm (Complex.exp _)] at k
  exact k

lemma turn_rayPair (j : Cal) (p : ESU) :
    HasDerivAt (fun u => turnPanel (rotor b u)⁻¹ (rayPair j.tone (drift a b p u)))
      (∑ i : Cal, Tone.lie a b i.tone j.tone • rayPair i.tone p) 0 := by
  let x (i : Cal) (q : S3) := (flare i.tone q, TT.mirror (flare i.tone) q)
  let g u := turnPanel (rotor b u)⁻¹ (x j (drift a b p u).2)
  have g0 : g 0 = x j p.2 := by
    unfold g
    rw [rotor0, drift0, inv_one]
    exact Prod.ext (Spin.turn_one _) (Spin.turn_one _)
  have hg : HasDerivAt g (∑ i, poleEntry b i.tone j.tone • x i p.2) 0 := by
    refine ((turns_flare b j p.2).prodMk
      (turns_mirror b (turns_flare b) j p.2)).congr_deriv ?_
    apply Prod.ext
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  have el (i) : Tone.lie a b i.tone j.tone =
      (if (i : Cal) = j then -Complex.I * j.tone.freq * a else 0) + poleEntry b i.tone j.tone := by
    rw [Tone.lie]
    congr 1
    by_cases e : i = j
    · rw [e, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => e (Cal.ext h)), ite_eq_right e]
  simp only [rayPair, map_smul]
  refine ((beat_deriv a j.tone p.1).smul hg).congr_deriv ?_
  rw [g0, zero_mul, add_zero]
  simp only [el, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul]
  rw [add_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : poleEntry b i.tone j.tone = 0
  · rw [e, zero_smul, zero_smul, smul_zero]
  · have he : i.tone.freq = j.tone.freq := by
      simp only [Tone.freq, Tone.vol, GMode.freq, (pole_same _ e).1, (pole_same _ e).2]
    rw [smul_comm, beat, beat, he]

lemma turn_profiles (x : Tune) (p : ESU) :
    HasDerivAt (fun u => turnPanel (rotor b u)⁻¹ (profiles x (drift a b p u)))
      (profiles (Tune.cardLie a b x) p) 0 := by
  simp only [profiles, map_sum, map_smul]
  refine (HasDerivAt.fun_sum (fun j _ => (turn_rayPair a b j p).const_smul (x j))).congr_deriv ?_
  simp only [Tune.cardLie_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

open CEFE

variable [RM.JointAPI] [RM.BaseAPI] [TT.Theory] [RM.WaveTTAPI]

abbrev Glass := Mat 3 3 × Mat 3 3

def casing : Glass →L[ℝ] Two LorAlg :=
  LinearMap.toContinuousLinearMap {
    toFun v := packEye v.1 v.2
    map_add' _ _ := pack_add ..
    map_smul' _ _ := pack_smul ..
  }

def view : Panel →L[ℝ] Glass :=
  LinearMap.toContinuousLinearMap {
    toFun v := (((2 : ℂ)⁻¹ • (v.1 + v.2)).map Complex.re,
                ((-(Complex.I / 2) • (v.1 - v.2))).map Complex.re)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring
  }

lemma decode_split v : decode v = casing (view v) := rfl

lemma turn_re (r : S3) (A) :
    (Spin.turnL r⁻¹ A).map Complex.re = (S3.rotate r)ᵀ * A.map Complex.re * S3.rotate r := by
  rw [Spin.turnL_apply, Spin.turn, Spin.rot3_inv, transpose_transpose, Spin.rot3]
  ext; simp only [map_apply, mul_apply, Complex.re_sum, Complex.mul_re, transpose_apply,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

lemma view_turn (r : S3) v :
    view (turnPanel r⁻¹ v) =
      ((S3.rotate r)ᵀ * (view v).1 * S3.rotate r, (S3.rotate r)ᵀ * (view v).2 * S3.rotate r) := by
  have v_eq (v : Panel) : view v = (((2 : ℂ)⁻¹ • (v.1 + v.2)).map Complex.re,
      ((-(Complex.I / 2) • (v.1 - v.2))).map Complex.re) := rfl
  have p_eq (r) (v : Panel) : turnPanel r v = (Spin.turnL r v.1, Spin.turnL r v.2) := rfl
  simp only [v_eq, p_eq, ← map_add, ← map_sub, ← map_smul]
  rw [turn_re, turn_re]

def skewTip (E : Mat 3 3) : Mat 3 3 :=
  (cross3Mat b)ᵀ * E + E * cross3Mat b

lemma tip_casing (v) : tipped b (casing v) = casing (skewTip b v.1, skewTip b v.2) := by
  have e (x y : Mat 3 3) : x * y = of (fun i j => sum3 (fun k => x i k * y k j)) := by
    ext; rw [mul_apply, of_apply, sum3_eq]
  change tipped b (packEye v.1 v.2) = packEye (skewTip b v.1) (skewTip b v.2)
  simp only [skewTip, e]
  vring

lemma skew_deriv {f : ℝ → Mat 3 3} {v} (h : HasDerivAt f v 0) :
    HasDerivAt (fun u => (S3.rotate (rotor b u))ᵀ * f u * S3.rotate (rotor b u))
      (v + skewTip b (f 0)) 0 := by
  have k := rotor_mat_deriv b
  refine ((k.matrix_transpose.matrix_mul h).matrix_mul k).congr_deriv ?_
  rw [rotor0, S3.rotate_one, transpose_one, one_mul, one_mul, mul_one, skewTip]
  abel

lemma decode_turn {f : ℝ → Panel} {v} (h : HasDerivAt f v 0) :
    HasDerivAt (fun u => decode (turnPanel (rotor b u)⁻¹ (f u)))
      (decode v + tipped b (decode (f 0))) 0 := by
  have k := view.hasFDerivAt.comp_hasDerivAt _ h
  simp only [decode_split, tip_casing, ← map_add]
  conv => arg 1; ext u; rw [view_turn]
  exact casing.hasFDerivAt.comp_hasDerivAt _ ((skew_deriv b k.fst).prodMk (skew_deriv b k.snd))

lemma turn_eyeMix (x : Tune) (p : ESU) :
    wind (eyeMix x) p a b + tipped b (eyeMix x p) = eyeMix (Tune.cardLie a b x) p := by
  have hs : CmAt ESU ∞ (profiles x) p := by
    unfold profiles
    exact (Cm.sum fun i _ => (cm_const (y := x i)).smul (rayPair_cm _)) p
  have hd := drift_hasDeriv a b (hs.of_le (by simp))
  have hu := drift_hasDeriv a b ((cm_eyeMix x p).of_le (by simp))
  simp only [eye_profiles] at hu
  rw [hu.unique (decode.hasFDerivAt.comp_hasDerivAt _ hd)]
  have e := (decode_turn b hd).unique (decode.hasFDerivAt.comp_hasDerivAt _ (turn_profiles a b x p))
  rw [drift0] at e
  simpa only [eye_profiles] using e

end

/-! ## Low-band prices -/

open RM Micro Wave.WStable TT.Theory Ultra

variable [TimeAPI] [JointAPI] [BaseAPI] [TT.Theory] [WaveTTAPI] [Request] [Design]

def sheet (i : Tone) (q : S3) : Panel :=
  (flare i q, TT.mirror (flare i) q)

def side : Bool → Panel →L[ℂ] Arr WaveIx
  | false => (lightIn .neg).toContinuousLinearMap.comp (.fst ..)
  | true => (lightIn .neg).toContinuousLinearMap.comp (.snd ..)

def board (b : Bool) (i : Tone) := scoeff (side b ∘ sheet i)

lemma board0 (i) : board false i = lightCoeff .neg (flare i) := rfl

lemma board1 (i) : board true i = sreflectWave .wall (board false i) :=
  (sreflectWave_lightCoeff _ (flare_cm _).continuous).symm

lemma board_pure (b : Bool) (i : Tone) :
    ∃ m n, waveFreq m n = i.vol ∧ Pure .neg m n (board b i) := by
  have h : ∃ m n, waveFreq m n = i.vol ∧ Pure .neg m n (board false i) := by
    rw [board0]
    rcases i with ⟨s,k⟩; cases s
    · rw [flare_pos]
      exact ⟨_,_, (waveFreq_comm ..).trans (freq_vol _), (pure_wing ..).reflect _⟩
    · exact ⟨_,_, freq_vol _, pure_wing ..⟩
  cases b
  · exact h
  obtain ⟨m,n,f,v⟩ := h
  exact ⟨n,m, (waveFreq_comm ..).trans f, (board1 i).symm ▸ v.reflect _⟩

lemma board_pair (b : Bool) (i j : Tone) :
    pair (board b i) (board b j) = if i = j then 2 * (elAmp i.vol : ℂ)^2 else 0 := by
  cases b
  · exact flare_pair ..
  · obtain ⟨_,_,_,v⟩ := board_pure false i
    rw [board1, board1, pair_mirror _ v.finite, reflect_twice]
    exact flare_pair ..

lemma board_finite (b : Bool) (i : Tone) : FinSupp (board b i) := by
  obtain ⟨_,_,_,v⟩ := board_pure b i
  exact v.finite

lemma board_pow (b : Bool) (i : Tone) (s : ℝ) :
    sPow s (board b i) = (((i.vol : ℝ)^s : ℝ) : ℂ) • board b i := by
  obtain ⟨_,_,e,v⟩ := board_pure b i
  rw [sPow, sp_eq, v.act, e]

section
variable [Moment]

def boardSum (b : Bool) (c : Cal → ℂ) := ∑ i, c i • board b i.tone

lemma boardSum_fin b c : FinSupp (boardSum b c) :=
  .sum fun _ _ => (board_finite ..).smul _

lemma boardSum_pair b c :
    wnorm 1 (boardSum b c) ^ 2 = ∑ i, ‖c i‖^2 * (2 * elAmp i.vol ^ 2) := by
  apply Complex.ofReal_injective
  rw [← ((boardSum_fin b c).fits 1).pair_self]
  simp only [boardSum, pair_sum_left, pair_sum_right, pair_smul_left,
    pair_smul_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by
    rw [board_pair, ite_eq_right ((tone_inj _ _).not.mpr h), mul_zero]), board_pair, ite_eq_left rfl]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

local notation "S" => Real.sqrt (2 * Action.electricScale ^ 2)

lemma boardSum_bound (b) {c} {L : ℝ} (hL : 1 ≤ L)
    {x : Tune} (hx : Tune.cut L x = x) (xn : ‖x‖ ≤ L)
    (hc : ∀ i, ‖c i‖ ≤ L * ‖x i‖) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3) :
    wnorm (spat s) (boardSum b c) ≤ 3 ^ |s| * (S * L ^ 7) := by
  apply sPow_bound
  have Lp : 0 < L := by linarith
  let z : Cal → ℂ := fun i => c i * (((i.vol : ℝ) ^ s : ℝ) : ℂ)
  have eq : sPow s (boardSum b c) = boardSum b z := by
    simp only [boardSum, map_sum, map_smul, board_pow, z, mul_smul, Cal.vol]
  rw [eq]
  refine ((boardSum_fin _ _).fits 1).self.mono (le_of_sq_le_sq ?_ (by positivity))
  rw [boardSum_pair, mul_pow, Real.sq_sqrt (by positivity)]
  let K := 2 * Action.electricScale ^ 2
  have Kp : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ i : Cal, (K * L ^ 12) * ‖x i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : (i.vol : ℝ) ≤ L
      · have hz : ‖z i‖ ≤ (L * ‖x i‖) * L^3 := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul (hc i) ?_ (by positivity) (by positivity)
          refine (Real.rpow_le_rpow (by positivity) hi hs).trans ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hL (by norm_cast)
        have amp : 2 * elAmp i.vol ^ 2 ≤ K * L ^ 4 :=
          (amp_sq i).2.trans <| mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) hi 3).trans (pow_le_pow_right₀ hL (by decide))) Kp
        refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hz 2) amp
          (by positivity) (by positivity)).trans_eq ?_
        ring
      · have hxi := congrArg (fun y : Tune => y i) hx
        rw [Tune.cut_apply, ite_eq_right hi] at hxi
        have c0 : c i = 0 := by simpa [← hxi] using hc i
        simp [z, c0, ← hxi]
    _ = K * L ^ 12 * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    _ ≤ K * L ^ 12 * L ^ 2 := by gcongr
    _ = _ := by unfold K; ring

def gallery (c : Cal → ℂ) (q : S3) : Panel := ∑ i, c i • sheet i.tone q

lemma gallery_cm (c) : Cm S3 ∞ (gallery c) := Cm.sum fun i _ =>
  (cm_const (y := c i)).smul ((flare_cm _).prodMk (cm_mirror (flare_cm _)))

lemma norm_panel_le {x : Panel} {K : ℝ} (hK : 0 ≤ K) (h : ∀ b, ‖side b x‖ ≤ K) :
    ‖x‖ ≤ K := by
  have k A (ha : ‖lightIn .neg A‖ ≤ K) : ‖A‖ ≤ K :=
    (Matrix.norm_le_iff hK).mpr fun i j => by
      have e := (pi_norm_le_iff_of_nonneg hK).mp ha (.neg,i,j)
      rwa [lightIn_apply, ite_eq_left rfl] at e
  exact max_le (k _ (h false)) (k _ (h true))

lemma gallery_bound {c} {L : ℝ} (hL : 1 ≤ L)
    {x : Tune} (hx : Tune.cut L x = x) (xn : ‖x‖ ≤ L) (hc : ∀ i, ‖c i‖ ≤ L * ‖x i‖)
    (w : List (Fin 3)) (hw : w.length ≤ 1) (q) :
    ‖Qderivs w (gallery c) q‖ ≤ 16 * (27 * (S * L ^ 7)) := by
  have Lp : 0 < L := by linarith
  refine norm_panel_le (by positivity) (fun b => ?_)
  let T := (side b).restrictScalars ℝ
  have eq : stoFn (boardSum b c) = T ∘ gallery c := by
    have e : scoeff (side b ∘ gallery c) = boardSum b c := by
      simp only [boardSum, board, ← map_smul, ← map_sum]
      congr 1
      funext q
      simp only [Function.comp_apply, gallery, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [← e]
    exact stoFn_scoeff ((side b).continuous.comp (gallery_cm c).continuous)
  have k := norm_Qderivs_stoFn_le w ((boardSum_fin b c).fits _) q
  have d : Qderivs w (stoFn (boardSum b c)) q = side b (Qderivs w (gallery c) q) := by
    rw [eq]
    exact S3.isDFrame.frDs_clm w ((gallery_cm c q).of_le
      ((show (w.length : ℕ∞ω) ≤ 1 by exact_mod_cast hw).trans (by simp))) T
  rw [d] at k
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have ws : (w.length : ℝ) + 2 ≤ 3 := by exact_mod_cast Nat.add_le_add_right hw 2
  refine (boardSum_bound b hL hx xn hc (by positivity) ws).trans ?_
  gcongr
  rw [abs_of_nonneg (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ws).trans (by norm_num)

lemma profiles_bound {L : ℝ} (hL : 1 ≤ L)
    {x : Tune} (hx : Tune.cut L x = x) (xn : ‖x‖ ≤ L)
    (w : List (Fin 4)) (hw : w.length ≤ 1) (p) :
    ‖Ederivs w (profiles x) p‖ ≤ 16 * (27 * (S * L ^ 7)) := by
  obtain ⟨t,q⟩ := p
  have hp : CmAt ESU 1 (profiles x) (t,q) := by
    have hp : Cm ESU ∞ (profiles x) := Cm.sum fun i _ =>
      (cm_const (y := x i)).smul (rayPair_cm _)
    exact (hp _).of_le (by simp)
  let c := fun t (i : Cal) => x i * beat i.tone t
  have g t q : profiles x (t,q) = gallery (c t) q := by
    simp only [profiles, gallery, sheet, c, rayPair, mul_smul]
  have k (i) : ‖c t i‖ ≤ L * ‖x i‖ := by
    rw [show c t i = x i * beat i.tone t from rfl, norm_mul, norm_beat, mul_one]
    exact le_mul_of_one_le_left (by positivity) hL
  cases w with
  | nil => rw [Ederivs_nil, g]; exact gallery_bound hL hx xn k [] (by simp) q
  | cons i w =>
    have : w = [] := by simp at hw; exact hw
    subst w
    rw [Ederivs_cons, Ederivs_nil]
    cases i using Fin.cases with
    | succ i =>
      rw [Ederiv_space hp, show (fun q => profiles x (t,q)) = _ from funext (g t)]
      exact gallery_bound hL hx xn k [i] (by simp) q
    | zero =>
      let z (i : Cal) := x i * ((-Complex.I * i.tone.freq) * beat i.tone t)
      have db i : HasDerivAt (beat i) ((-Complex.I * i.freq) * beat i t) t := by
        have h := ((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I * i.freq)).cexp
        rw [Complex.ofReal_one, mul_one, mul_comm (Complex.exp _)] at h
        exact h
      have d : HasDerivAt (fun u => profiles x (u,q)) (gallery z q) t := by
        simp only [g, gallery]
        exact HasDerivAt.fun_sum fun i _ => ((db i.tone).const_mul (x i)).smul_const _
      rw [(hasDerivAt_Ederiv hp).unique d]
      refine gallery_bound hL hx xn (c := z) (fun i => ?_) [] (by simp) q
      simp only [z, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_beat, mul_one]
      by_cases hi : (i.vol : ℝ) ≤ L
      · rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
          show |(i.tone.freq : ℝ)| = (i.vol : ℝ) from i.abs_freq_real, mul_comm]
        gcongr
      · have hxi := congrArg (fun y : Tune => y i) hx
        rw [Tune.cut_apply, ite_eq_right hi] at hxi
        simp only [← hxi, norm_zero, zero_mul, mul_zero, le_refl]

end

lemma eye_price [Scene] : ∃ C : ℝ, Ev (∀ x : Tune, Tune.cut low x = x → ‖x‖ ≤ low →
    ∀ w : List (Fin 4), w.length ≤ 1 → ∀ p, ‖Ederivs w (eyeMix x) p‖ ≤ d ^ (-C)) := by
  let S := Real.sqrt (2 * Action.electricScale ^ 2)
  refine ⟨7 * c 175 + 1, ?_⟩
  have h : Ev (‖decode‖ * (16 * (27 * (S * low ^ 7))) ≤ d ^ (-(7 * (c 175 : ℝ) + 1))) := by
    unfold low
    price []
  apply h.mono
  intro _ H x hx xn w hw p
  have l : 1 ≤ low := Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos Moment.lt_one.le (by
    exact neg_nonpos.mpr (by positivity))
  have hp : Cm ESU ∞ (profiles x) := Cm.sum fun i _ =>
    (cm_const (y := x i)).smul (rayPair_cm _)
  rw [show eyeMix x = decode ∘ profiles x from funext (eye_profiles x)]
  have r : Ederivs w (decode ∘ profiles x) p = decode (Ederivs w (profiles x) p) :=
    ESU.isDFrame.frDs_clm w ((hp p).of_le
      ((show (w.length : ℕ∞ω) ≤ 1 by exact_mod_cast hw).trans (by simp))) decode
  rw [r]
  exact ((decode.le_opNorm _).trans (mul_le_mul_of_nonneg_left (profiles_bound l hx xn w hw p)
    (norm_nonneg _))).trans H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
