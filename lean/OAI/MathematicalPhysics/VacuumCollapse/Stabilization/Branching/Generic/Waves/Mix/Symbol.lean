module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Single
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix

/-!
# Principal interaction of probing waves

Cd3, Cf, Hj2. The quadratic source with sensors frozen is
`Test.H`. Here extend it to complex inputs and compute the principal
interaction. Use scaled jets in the reduced quadratic form, whose
scale-zero Hessian sees only:

* second-derivative interactions with the principal matrix variation,
* the top-quadratic gradient terms.

In particular we connect with `crossC`, getting smooth dependence
also around the zero-wavelength limit.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ EAlg.Reduced Test SmoothBranching.CVec
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ

/-! ## Complex bilinear sources -/
section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)

def sine (u : A) : B := L (-Complex.I • u)

def zipper (b : B →L[ℝ] B →L[ℝ] G) (u v : A) : H :=
  mkV (b (L u) (L v) - b (sine L u) (sine L v))
    (b (L u) (sine L v) + b (sine L u) (L v))

variable (b : B →L[ℝ] B →L[ℝ] G) (u v w : A)

lemma zipper.re : reV (zipper L b u v) =
    b (L u) (L v) - b (sine L u) (sine L v) := rfl

lemma zipper.im : imV (zipper L b u v) =
    b (L u) (sine L v) + b (sine L u) (L v) := rfl

lemma sine_add : sine L (u + v) = sine L u + sine L v := by
  rw [sine, smul_add, map_add]
  rfl

lemma zipper.add_left : zipper L b (u + w) v = zipper L b u v + zipper L b w v := by
  apply CVec.ext <;>
    simp only [re, im, sine_add, reV_add, imV_add, map_add, add_apply] <;>
    abel

lemma zipper.add_right : zipper L b u (v + w) = zipper L b u v + zipper L b u w := by
  apply CVec.ext <;> simp only [re, im, sine_add, reV_add, imV_add, map_add] <;> abel

lemma mul_port (c : ℂ) : L (c • u) = c.re • L u - c.im • sine L u := by
  rw [sine, ← map_smul, ← map_smul, ← map_sub, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, mul_neg, neg_smul, sub_neg_eq_add, ← add_smul, Complex.re_add_im]

lemma mul_sine (c : ℂ) : sine L (c • u) = c.re • sine L u + c.im • L u := by
  rw [sine, smul_comm, mul_port, sine, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
    map_neg, smul_neg, sub_neg_eq_add]
  rfl

lemma zipper.smul_left (c : ℂ) : zipper L b (c • u) v = c • zipper L b u v := by
  apply CVec.ext <;>
    simp only [re, im, mul_sine, mul_port, reV_smul, imV_smul, map_add, map_sub, map_smul,
      add_apply, sub_apply, smul_apply,
      smul_add, smul_sub] <;> abel

lemma zipper.smul_right (c : ℂ) : zipper L b u (c • v) = c • zipper L b u v := by
  apply CVec.ext <;>
    simp only [re, im, mul_sine, mul_port, reV_smul, imV_smul, map_add, map_sub, map_smul,
      smul_add, smul_sub] <;> abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sine_cd {n : ℕ∞ω} {f : E → A} {x : E} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => sine L (f y)) x :=
  L.contDiff.contDiffAt.comp x (hf.const_smul _)

lemma zipper.cd {n : ℕ∞ω} {p : E → B →L[ℝ] B →L[ℝ] G} {f g : E → A} {x : E}
    (hp : ContDiffAt ℝ n p x) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => zipper L (p y) (f y) (g y)) x := by
  have a := L.contDiff.contDiffAt.fun_comp x hf
  have b := L.contDiff.contDiffAt.fun_comp x hg
  have c := sine_cd L hf
  have d := sine_cd L hg
  exact mkV_cd (((hp.clm_apply a).clm_apply b).sub ((hp.clm_apply c).clm_apply d))
    (((hp.clm_apply a).clm_apply d).add ((hp.clm_apply c).clm_apply b))

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def port₁ (L : E →L[ℝ] F) : Jet1 E →L[ℝ] Jet1 F :=
  L.prodMap (fanout L)

def port₂ (L : E →L[ℝ] F) : Jet2 E →L[ℝ] Jet2 F :=
  (port₁ L).prodMap (fanout (fanout L))

end

def port : H →L[ℝ] G := fanout Complex.reCLM

lemma port_eq (u) : port u = reV u := rfl

lemma sine_port (u) : sine port u = imV u := by
  rw [sine, port_eq, reV_smul]; simp

def bill (z : State) : Jet2 H → Jet2 H → H :=
  zipper (port₂ port) (Test.H z)

/-! ## Real Hessians -/
section

variable {E F G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']

def second (f : E → F) (x : E) : E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ f) x

lemma second.val {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) (u v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • u) v) (second f x u v) 0 := by
  have a := ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  exact ((ContinuousLinearMap.apply ℝ _ v).hasFDerivAt.comp x a).hasLineDerivAt u

lemma launch (x u : E) : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
  simpa [id] using (tendsto_const_nhds (x := x)).add
    (tendsto_id (x := 𝓝 (0 : ℝ)) |>.smul (tendsto_const_nhds (x := u)))

lemma second.comp (L : E →L[ℝ] F) {f : F → G'} {x : E} (h : ContDiffAt ℝ 2 f (L x)) (u v : E) :
    second (f ∘ L) x u v = second f (L x) (L u) (L v) := by
  apply (val (h.comp x L.contDiff.contDiffAt) u v).unique
  refine (val h (L u) (L v)).congr_of_eventuallyEq ?_
  filter_upwards [(L.continuous.continuousAt.tendsto.comp (launch x u)).eventually (h.eventually (by decide))]
    with t ht
  rw [Function.comp_apply] at ht
  rw [fderiv_comp _ (ht.differentiableAt (by decide)) L.differentiableAt,
    L.fderiv, map_add, map_smul]
  rfl

lemma second.smul (r : ℝ) {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) (u v : E) :
    second (fun y => r • f y) x u v = r • second f x u v := by
  apply (val (h.const_smul r) u v).unique
  refine ((val h u v).const_smul r).congr_of_eventuallyEq ?_
  filter_upwards [(launch x u).eventually (h.eventually (by decide))] with t ht
  rw [fderiv_fun_const_smul (ht.differentiableAt (by decide))]
  rfl

lemma second.sub {f g : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    second (fun y => f y - g y) x u v = second f x u v - second g x u v := by
  apply (val (hf.sub hg) u v).unique
  refine ((val hf u v).sub (val hg u v)).congr_of_eventuallyEq ?_
  filter_upwards [(launch x u).eventually ((hf.eventually (by decide)).and
    (hg.eventually (by decide)))] with t ht
  rw [fderiv_fun_sub (ht.1.differentiableAt (by decide)) (ht.2.differentiableAt (by decide))]
  rfl

lemma second.clm {a : E → F →L[ℝ] G'} {x : E} (ha : ContDiffAt ℝ 2 a x)
    (L : E →L[ℝ] F) (h : L x = 0) (u v : E) :
    second (fun y => a y (L y)) x u v =
      fderiv ℝ a x u (L v) + fderiv ℝ a x v (L u) := by
  have f := (ha.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt u
  have l := L.hasFDerivAt (x := x) |>.hasLineDerivAt u
  unfold HasLineDerivAt at f l
  have d := (f.clm_apply (hasDerivAt_const 0 (L v))).add ((val ha u v).clm_apply l)
  rw [zero_smul, add_zero, map_zero, add_zero, h, map_zero, zero_add] at d
  apply (val (ha.clm_apply L.contDiff.contDiffAt) u v).unique
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(launch x u).eventually (ha.eventually (by decide))] with t ht
  rw [fderiv_clm_apply (ht.differentiableAt (by decide)) L.differentiableAt, L.fderiv]
  rfl

lemma second.diagonal {a : E → F →L[ℝ] F →L[ℝ] G'} {x : E}
    (ha : ContDiffAt ℝ 2 a x) (L : E →L[ℝ] F) (h : L x = 0) (u v : E) :
    second (fun y => a y (L y) (L y)) x u v = a x (L u) (L v) + a x (L v) (L u) := by
  rw [clm (ha.clm_apply L.contDiff.contDiffAt) L h, fderiv_clm_apply
    (ha.differentiableAt (by decide)) L.differentiableAt,
    L.fderiv, h, map_zero, add_zero]
  rfl

end

section
open ContinuousLinearMap
local notation "D" => Fin 4 → G

def readU : State →L[ℝ] G := (fst ..).comp ((fst ..).comp (snd ..))
def readD : State →L[ℝ] (D) := (snd ..).comp ((fst ..).comp (snd ..))
def readH : State →L[ℝ] Hess G := (snd ..).comp (snd ..)

def principalQ (z : State) : (D) →L[ℝ] (D) →L[ℝ] G := quad (readU z)

def principalA (z : State) : Hess G →L[ℝ] G := boxJetL G (psym (readU z))

lemma q0 (z : State) :
    (qform.form 0).resid z =
      principalQ z (readD z) (readD z) - principalA z (readH z) := by
  rw [Form.resid, qform_rhs, pow_two, zero_mul, zero_smul, zero_smul, zero_add, zero_add, neg_sub]
  rfl

variable {z : State}

lemma principalD (h : Good (readU z)) (j : State) :
    fderiv ℝ principalA z j =
      boxJetL G (fderiv ℝ psym (readU z) (readU j)) := by
  have d := ((psym_cd (n := 1) contDiffAt_id h).differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun
    ((boxJetL G).hasFDerivAt.comp z (d.comp z readU.hasFDerivAt)).fderiv j

lemma hessian (h : Good (readU z)) (hd : readD z = 0) (hh : readH z = 0)
    (j k : State) :
    second (qform.form 0).resid z j k =
      quad (readU z) (readD j) (readD k) +
        quad (readU z) (readD k) (readD j) -
        (boxJet (fderiv ℝ psym (readU z) (readU j)) (readH k) +
         boxJet (fderiv ℝ psym (readU z) (readU k)) (readH j)) := by
  have q : ContDiffAt ℝ 2 principalQ z := (quad_cd h).comp z readU.contDiff.contDiffAt
  have a : ContDiffAt ℝ 2 principalA z := (boxJetL G).contDiff.contDiffAt.comp z
    (psym_cd readU.contDiff.contDiffAt h)
  rw [funext q0, second.sub
    ((q.clm_apply readD.contDiff.contDiffAt).clm_apply readD.contDiff.contDiffAt)
    (a.clm_apply readH.contDiff.contDiffAt),
    second.diagonal q _ hd, second.clm a _ hh, principalD h, principalD h]
  rfl

end

/-! ## Scale dependence -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (t : ℝ) : Jet2 E →L[ℝ] Jet2 E :=
  ((ContinuousLinearMap.id ..).prodMap (t • ContinuousLinearMap.id ..)).prodMap
    (t ^ 2 • ContinuousLinearMap.id ..)

lemma scale_eq (t) (j : Jet2 E) : scale t j = scaleJ t j := rfl

def zoom (t : ℝ) : State →L[ℝ] State := (ContinuousLinearMap.id ..).prodMap (scale t)

def tax (t : ℝ) (z : State) : Jet2 G →L[ℝ] Jet2 G →L[ℝ] G :=
  let i := ContinuousLinearMap.inr ℝ Param (Jet2 G)
  (second (qform.form t).resid (zoom t z)).bilinearComp i i

lemma tax_scale [ReducedAPI] {z : State} (h : Good (readU z)) (t) (j k : Jet2 G) :
    tax t z (scale t j) (scale t k) = t ^ 2 • Test.H z j k := by
  have e : (qform.form t).resid ∘ zoom t = fun y => t ^ 2 • form.resid y := by
    funext y
    convert qform.scale_resid t 1 y.1 y.2 using 1
    · rw [mul_one]
      rfl
    · rw [qform_one]
  have c₁ := ((qform_smooth (z := (z.1, readU z)) h).form t).resid (z := zoom t z)
  have c₂ := ((qform_smooth (z := (z.1, readU z)) h).form 1).resid (z := z)
  rw [qform_one] at c₂
  refine ((second.comp (x := z) (zoom t) (c₁.of_le (by decide)) (0,j) (0,k)).symm.trans ?_)
  rw [e]
  exact second.smul _ (c₂.of_le (by decide)) _ _

private lemma second_cd {F G' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {f : E → F → G'} {x y}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)) :
    ContDiffAt ℝ ∞ (fun p : E × F => second (f p.1) p.2) (x,y) := by
  have d : ContDiffAt ℝ ∞ (Function.uncurry fun z => fderiv ℝ (f z)) (x,y) :=
    ContDiffAt.fderiv (m := ∞) (f := fun p => f p.1) (n := ∞)
      (h.comp ((x,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl
  exact ContDiffAt.fderiv (m := ∞) (f := fun p => fderiv ℝ (f p.1)) (n := ∞)
    (d.comp ((x,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl

open ContinuousLinearMap in
lemma tax_cd {z : State} (h : Good (readU z)) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry tax) (t,z) := by
  have zm : ContDiffAt ℝ ∞ (fun p : ℝ × State => zoom p.1 p.2) (t,z) :=
    contDiffAt_snd.fst.prodMk ((contDiffAt_snd.snd.fst.fst.prodMk
      (contDiffAt_fst.smul contDiffAt_snd.snd.fst.snd)).prodMk
      ((contDiffAt_fst.pow 2).smul contDiffAt_snd.snd.snd))
  have d : ContDiffAt ℝ ∞ (Function.uncurry fun t => (qform.form t).resid) (t, zoom t z) :=
    QForm.Smooth.resid (qform_smooth h) contDiffAt_fst contDiffAt_snd
  let i := ContinuousLinearMap.inr ℝ Param (Jet2 G)
  have big := ((second_cd d).fun_comp (t,z) (contDiffAt_fst.prodMk zm)).clm_comp
    (contDiffAt_const (c := i))
  have big' := ((flipₗᵢ ..).contDiff.contDiffAt.fun_comp _ big).clm_comp
    (contDiffAt_const (c := i))
  exact (flipₗᵢ ..).contDiff.contDiffAt.fun_comp _ big'

end

section
local notation "L" => port₂ port

def charge (t : ℝ) (z : State) : Jet2 H → Jet2 H → H :=
  zipper L (tax t z)

lemma scale_smul (t : ℝ) (j : Jet2 H) (c : ℂ) : scale t (c • j) = c • scale t j :=
  Prod.ext (Prod.ext rfl (smul_comm t c j.1.2)) (smul_comm (t ^ 2) c j.2)

lemma port_scale (t) (j) : L (scale t j) = scale t (L j) := by
  exact Prod.ext (Prod.ext rfl (funext fun i => map_smul port t (j.1.2 i)))
    (funext fun i => funext fun k => map_smul port (t ^ 2) (j.2 i k))

lemma sine_scale (t) (j) : sine L (scale t j) = scale t (sine L j) := by
  rw [sine, ← scale_smul, port_scale]
  rfl

lemma charge_scale [ReducedAPI] {z} (h : Good (readU z)) (t) (j k : Jet2 H) :
    charge t z (scale t j) (scale t k) = t ^ 2 • bill z j k := by
  apply CVec.ext <;>
    simp only [charge, bill, zipper.re, zipper.im, port_scale, sine_scale, tax_scale h,
      reV_real_smul, imV_real_smul, smul_sub, smul_add]

end

/-! ## The interaction symbol -/

def plane (ξ : V 4) (a : H) : Jet2 H :=
  ((a, Complex.I • modGrad ξ a), -topHess ξ a)

def west (ξ : V 4) (a : G) : Jet2 G := ((a, 0), -topHess ξ a)
def east (ξ : V 4) (a : G) : Jet2 G := ((0, modGrad ξ a), 0)

lemma plane_add (ξ) (a b) : plane ξ (a + b) = plane ξ a + plane ξ b := by
  apply Prod.ext
  · refine Prod.ext rfl (funext fun i => ?_)
    simp [plane, modGrad]
  · funext i j; simp [plane, topHess]; exact add_comm ..

lemma plane_smul (ξ) (c : ℂ) (a) : plane ξ (c • a) = c • plane ξ a := by
  apply Prod.ext
  · refine Prod.ext rfl (funext fun i => ?_)
    change Complex.I • ξ i • c • a = c • Complex.I • ξ i • a
    rw [smul_comm (ξ i) c, smul_comm Complex.I c]
  · funext i j
    change -((ξ i * ξ j) • c • a) = c • -((ξ i * ξ j) • a)
    rw [smul_comm (ξ i * ξ j) c, smul_neg]

lemma plane_west (ξ) (a) : port₂ port (plane ξ (ofRealV a)) = west ξ a := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change reV (Complex.I • ξ i • ofRealV a) = 0
    simp [reV_smul]
  · change reV (-((ξ i * ξ j) • ofRealV a)) = -((ξ i * ξ j) • a)
    simp

lemma plane_east (ξ) (a) : sine (port₂ port) (plane ξ (ofRealV a)) = east ξ a := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change sine port (ofRealV a) = 0
    rw [sine_port]; simp
  · change sine port (Complex.I • ξ i • ofRealV a) = ξ i • a
    simp [sine_port, imV_smul]
  · change sine port (-((ξ i * ξ j) • ofRealV a)) = 0
    simp [sine_port]

lemma tax_zero [ReducedAPI] {z} (h : Good (readU z)) (j k) :
    tax 0 z j k =
      (2 : ℝ) • quad (readU z) j.1.2 k.1.2 -
        (boxJet (fderiv ℝ psym (readU z) j.1.1) k.2 +
          boxJet (fderiv ℝ psym (readU z) k.1.1) j.2) := by
  rw [two_smul]
  have d : readD (zoom 0 z) = 0 := zero_smul ℝ z.2.1.2
  have a : readH (zoom 0 z) = 0 := by
    change (0:ℝ)^2 • z.2.2 = _
    rw [pow_two, mul_zero, zero_smul]
  nth_rw 2 [quad_sym]
  exact hessian (z := zoom 0 z) h d a (0,j) (0,k)

lemma symb_bil (m : Mat 4 4) ξ : symb m ξ = bil m ξ ξ := by
  simp only [symb, boxJet, smul_eq_mul, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [mul_left_comm (ξ _) (m _ _)]

variable [ReducedAPI]

lemma charge_real {z} (h : Good (readU z)) (ξ η) (a b : G) :
    charge 0 z (plane ξ (ofRealV a)) (plane η (ofRealV b)) =
      ofRealV (-crossNum (readU z) ξ η a b) := by
  apply CVec.ext <;>
    simp only [charge, zipper.re, zipper.im, plane_west, plane_east, tax_zero h, west, east,
      map_zero, zero_apply, smul_zero, reV_ofRealV, imV_ofRealV, ← boxJetL_apply]

  · simp only [crossNum, map_neg, boxJetL_apply, boxJet_topHess, symb_bil]
    abel
  · abel

private lemma charge_cross_real {z} (h : Good (readU z)) (ξ η) (a b : G) :
    (-(symb (psym (readU z)) (ξ + η))⁻¹) •
        charge 0 z (plane ξ (ofRealV a)) (plane η (ofRealV b)) =
      crossC (readU z) ξ η (ofRealV a) (ofRealV b) := by
  rw [charge_real h, symb_bil, crossC_ofRealV, cross, ofRealV_neg, ofRealV_real_smul,
    neg_smul, smul_neg, neg_neg]

theorem charge_cross {z} (h : Good (readU z)) (ξ η) (a b : H) :
    (-(symb (psym (readU z)) (ξ + η))⁻¹) •
        charge 0 z (plane ξ a) (plane η b) = crossC (readU z) ξ η a b := by
  rw [← reV_add_imV a, ← reV_add_imV b]
  simp only [plane_add, plane_smul, charge, zipper.add_left, zipper.add_right,
    zipper.smul_left, zipper.smul_right, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_add, smul_comm (_ : ℝ) Complex.I]
  simp only [← charge_cross_real h]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix
