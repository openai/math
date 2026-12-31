module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.TaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Ray delay via action

Towards `TaylorTheory`, second-order delay (ADS qquartic, ysetup,
xray). Here we prove exact metric variation identities at C² metric
regularity.

With a varying external parameter, the flow pulls back the tautological
form to itself minus `reading` times the parameter differential. This
is a variational equation along the ray. Taking exterior derivative
thus gives the full variation of the endpoint, the motion generated
by the reading (and transported by the phase derivative of the flow).
This is legitimate even though the flow is only C¹: see `pull_alt`.

We allow two parameters; this yields a mixed variation identity
(reciprocity). In particular at a full empty circuit, if the first
perturbation has zero delay identically, response is symmetric.

We also join the delays across chords, prove the endpoint formula
for delay, identify the second motion on a full return, and give the
probe bound. We use smooth slopes via Duhamel—the second-order
expansion here is still infinitesimal, not quantitative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Delay

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Extensions

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {e : E} {y : F}

lemma thenCd {k : ℕ∞ω} {u : E → F} {v : F → H} (hu : ContDiffAt ℝ k u e)
    (hv : ContDiffAt ℝ k v (u e)) : ContDiffAt ℝ k (v ∘ u) e :=
  hv.comp e hu

lemma left {f : E → F → H}
    (h : DifferentiableAt ℝ (Function.uncurry f) (e,y)) (v : E) :
    HasTan e v (fun x => f x y) (fderiv ℝ (Function.uncurry f) (e,y) (v,0)) :=
  ((HasTan.id e v).prod (.const _ _ y)).comp (.of_diff h)

lemma right {f : E → F → H}
    (h : DifferentiableAt ℝ (Function.uncurry f) (e,y)) (w : F) :
    HasTan y w (f e) (fderiv ℝ (Function.uncurry f) (e,y) (0,w)) :=
  ((HasTan.const y w e).prod (.id _ _)).comp (.of_diff h)

lemma both {f : E → F → H} {g : E → F}
    (h : DifferentiableAt ℝ (Function.uncurry f) (e,g e)) {v : E} {w : F}
    (hg : HasTan e v g w) :
    HasTan e v (fun x => f x (g x)) (fderiv ℝ (fun x => f x (g e)) e v +
      fderiv ℝ (f e) (g e) w) := by
  rw [(left h v).eq, (right h w).eq, ← map_add,
    show (v,0)+(0,w) = (v,w) from Prod.ext (add_zero _) (zero_add _)]
  exact ((HasTan.id e v).prod hg).comp (.of_diff h)

/-! ## First variation in an arbitrary family -/

lemma cross {f g : ℝ → E → F} {t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t,e))
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (t,e))
    (h : ∀ᶠ p in 𝓝 (t,e), HasDerivAt (fun s => f s p.2) (g p.1 p.2) p.1)
    (v : E) :
    HasDerivAt (fun s => fderiv ℝ (f s) e v) (fderiv ℝ (g t) e v) t := by
  let A (p : ℝ × E) := fderiv ℝ (g p.1) p.2
  have hc : ContDiffAt ℝ 0 A (t,e) := by
    exact ContDiffAt.fderiv (f := fun p : ℝ × E => g p.1)
      (hg.comp ((t,e),e) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  have hb : HasDerivAt (fun s => fderiv ℝ (f s) e) (A (t,e)) t := by
    refine mixed_deriv (f := Function.uncurry f) (g := Function.uncurry g) ?_ hc.continuousAt ?_
    · filter_upwards [h,hg.eventually (by decide)] with p hp hd
      exact ⟨hp,(right hd.differentiableAt_one v).diff.hasFDerivAt⟩
    · filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := e))).eventually
        (hf.eventually (by decide))] with u hu
      exact (right hu.differentiableAt_one v).diff.hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t hb

/-- Local regular family. Both the metric and initial point
may depend on the parameter. -/
structure Launch (m : E → Metric) (x : E → Space) (e : E) : Prop where
  good : ∀ᶠ z in 𝓝 e, Good (m z)
  cd (q : ℝ × V 4) (hq : q.2 ≠ 0) : ContDiffAt ℝ 2 (fun p => lift (m p.1) p.2) (e,q)
  valid_pt : x e ∈ valid
  cd_x : ContDiffAt ℝ 1 x e

def weight (g j : Metric) (t : ℝ) (p : Space) : ℝ :=
  readReal (lift g (t,p.1)) .pos p.2 (lift j (t,p.1))

lemma record_weight (g j : Metric) (a : ℝ) (x : Space) (t : ℝ) :
    record g j a (unpack x) t = weight g j t (liftFlow g .pos a t x) := by
  let q := flow g .pos a t (unpack x)
  change _ = readReal (lift g (incl (t,q.1))) .pos q.2 (lift j (incl (t,q.1)))
  rw [lift_incl, lift_incl]
  rfl

namespace Launch

variable {m : E → Metric} {x : E → Space}
  (h : Launch m x e) (a t : ℝ)
include h

lemma at_pt : Good (m e) := h.good.self_of_nhds

local notation "Y" => fun u z => liftFlow (m z) Sense.pos a u (x z)

lemma cdField {p : Space} (hp : p ∈ valid) :
    ContDiffAt ℝ 1 (fun z => field (m z.1) .pos z.2.1 z.2.2) (e,t,p) :=
  (tends_field_param (l := pure ()) (m := fun _ => m) _ (h.at_pt.reg_lift _).base hp.2
    (h.cd _ hp.1).tendsCAt).contDiffAt

lemma charge (j : Metric) (hj : j.Regular 2)
    (v : E) (hd : ∀ r, HasTan e v (fun z => m z r) (j r))
    {p : Space} (hp : p ∈ valid) :
    tautL p (fderiv ℝ (fun z => field (m z) .pos t p) e v) =
      - readReal (lift (m e) (t,p.1)) .pos p.2 (lift j (t,p.1)) := by
  let r : ESU := (t,unit p.1)
  have hs := tan_signed .pos (hd r) (.const _ _ p.2) (h.at_pt.reg r) hp.2 (hj.symm r)
  rw [zero_dotProduct, zero_sub] at hs
  have hf : DifferentiableAt ℝ (fun z => field (m z) .pos t p) e :=
    (h.cdField t hp).differentiableAt_one.comp (f := fun z => (z,t,p)) e
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hu := (HasTan.of_diff (v := v) hf).comp (HasTan.of_diff (tautL p).differentiableAt)
  rw [ContinuousLinearMap.fderiv] at hu
  exact tan_eq hu hs (h.good.mono fun _ hz => hz.taut_field .pos t hp)

variable [CompleteSpace E]

lemma cdY : ContDiffAt ℝ 1 (Function.uncurry (Y)) (t,e) := by
  have hg := (tends_joint_param (m := fun _ => m) (l := pure ()) .pos le_rfl (by simp)
    h.good (tendsto_snd.eventually h.good) (fun y hy => (h.cd y
      (rad_eq_zero.not.mp (ne_of_eq_of_ne hy one_ne_zero))).tendsCAt)
    a t h.valid_pt).contDiffAt
  have hu := hg.comp (t,e) (contDiffAt_snd.prodMk ((contDiffAt_const (c := a)).prodMk
    (contDiffAt_fst.prodMk (h.cd_x.comp (t,e) contDiffAt_snd))))
  exact hu

variable [FlowTheory]

lemma charge_rate (j : Metric) (hj : j.Regular 2)
    (v : E) (hd : ∀ r, HasTan e v (fun z => m z r) (j r)) :
    HasDerivAt (fun u => tautL ((Y) u e) (fderiv ℝ ((Y) u) e v))
      (-record (m e) j a (unpack (x e)) t) t := by
  let p := (Y) t e
  let X u z := field (m z) .pos u
  let V u z := X u z ((Y) u z)
  have hp : p ∈ valid := h.at_pt.liftFlow_valid .pos _ _ h.valid_pt.2
  have hf := h.cdField t hp
  have hy := h.cdY a t
  have hy' : DifferentiableAt ℝ ((Y) t) e := (right hy.differentiableAt_one v).diff
  have hV : ContDiffAt ℝ 1 (Function.uncurry V) (t,e) :=
    hf.comp (f := fun r => (r.2,r.1,(Y) r.1 r.2)) (t,e) (contDiffAt_snd.prodMk (contDiffAt_fst.prodMk hy))
  have hX : DifferentiableAt ℝ (Function.uncurry (X t)) (e,p) :=
    hf.differentiableAt_one.comp (f := fun r => (r.1,t,r.2)) (e,p)
      (differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk differentiableAt_snd))
  have hdY : ∀ᶠ r in 𝓝 (t,e), HasDerivAt (fun u => (Y) u r.2) (V r.1 r.2) r.1 := by
    apply (continuousAt_snd.eventually (h.good.and
      (h.cd_x.continuousAt.eventually (valid_open.mem_nhds h.valid_pt)))).mono
    exact fun _ hz => hz.1.liftFlow_deriv .pos _ _ hz.2.2
  have dτ := (diff_taut hp.1).hasFDerivAt.comp_hasDerivAt t hdY.self_of_nhds
  have hq := dτ.clm_apply (cross hy hV hdY v)
  have hdV := (both hX (HasTan.of_diff (v := v) hy')).eq
  have hg := h.at_pt
  have he := inf_taut hp.1 (hg.diff_field .pos t hp) (hg.diff_symbol .pos t hp)
    ((eventually_mem_set.mpr (valid_open.mem_nhds hp)).mono
      fun _ hz => hg.taut_field .pos t hz)
    (hg.dtaut_field .pos t hp) (fderiv ℝ ((Y) t) e v)
  rw [← tautL_apply] at he
  rw [hdV, map_add, add_left_comm, Function.comp_apply, he, add_zero,
    h.charge t j hj v hd hp] at hq
  rw [record_weight]
  exact hq

lemma flux (j : Metric) (hj : j.Regular 2)
    (v : E) (hd : ∀ r, HasTan e v (fun z => m z r) (j r)) :
    tautL ((Y) t e) (fderiv ℝ ((Y) t) e v) = tautL (x e) (fderiv ℝ x e v) -
      reading (m e) j a t (unpack (x e)) := by
  have hm := h.at_pt.cts_record hj.continuous a (p := unpack (x e)) h.valid_pt.2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => h.charge_rate a u j hj v hd) (hm.neg.intervalIntegrable a t)
  have he : (Y) a =ᶠ[𝓝 e] normalize ∘ x :=
    (h.good.and (h.cd_x.continuousAt.eventually
      (valid_open.mem_nhds h.valid_pt))).mono
      fun _ hz => hz.1.liftFlow_self .pos _ hz.2.2
  have hn := (cd_normalize (k := 1) h.valid_pt.1).differentiableAt_one
  have he' := he.self_of_nhds
  dsimp only at he he' hi
  rw [intervalIntegral.integral_neg, he', he.fderiv_eq,
    fderiv_comp _ hn h.cd_x.differentiableAt_one, Function.comp_apply,
    ContinuousLinearMap.comp_apply, tautL_apply (normalize _),
    taut_normalize h.valid_pt.1, ← tautL_apply] at hi
  rw [reading, sub_eq_add_neg, hi, add_sub_cancel]

omit [FlowTheory] in
lemma cdEnd : ContDiffAt ℝ 1 ((Y) t) e :=
  (h.cdY a t).comp (f := fun z => (t,z)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma cdReading (j : E → Metric)
    (hj : ∀ q : ℝ × V 4, q.2 ≠ 0 → ContDiffAt ℝ 1 (fun p => lift (j p.1) p.2) (e,q)) :
    ContDiffAt ℝ 1 (fun z => reading (m z) (j z) a t (unpack (x z))) e := by
  simp only [reading, record_weight]
  refine cd_integral (g := fun p => weight (m p.1) (j p.1) p.2 ((Y) p.2 p.1))
    (by simp) contDiffAt_const contDiffAt_const (fun u _ => ?_)
  let z := (e,u)
  let Q (p : E × ℝ) := (Y) p.2 p.1
  let B (p : E × ℝ) := (p.2,(Q p).1)
  have hv : Q z ∈ valid := h.at_pt.liftFlow_valid .pos _ _ h.valid_pt.2
  have hq : ContDiffAt ℝ 1 Q z :=
    (h.cdY a u).comp (f := Prod.swap) z (contDiffAt_snd.prodMk contDiffAt_fst)
  have hb : ContDiffAt ℝ 1 (fun p => (p.1,B p)) z :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hq.fst)
  have hc := ((h.cd (B z) hv.1).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp z hb
  have hd := (hj (B z) hv.1).comp z hb
  exact RootOpen.cd_readReal (x := z) (A := fun p => lift (m p.1) (B p))
    (h.at_pt.reg_lift _).base .pos hc hq.snd hv.2 hd

end Launch

/-! ## Exterior derivative of the action form -/

/-- Pencil rate. -/
def speedP (f h : Metric) (ε : ℝ) : Metric := f + (2 * ε) • h

structure Plane where
  f : Metric
  h : Metric
  j : Metric

namespace Plane

abbrev Base := ℝ × ℝ × Space

def g (P : Plane) (z : Base) : Metric := pencil P.f P.h z.1 + z.2.1 • P.j

lemma slice (P : Plane) (ε : ℝ) (x : Space) :
    P.g (ε,0,x) = pencil P.f P.h ε := by
  simp only [g, zero_smul, add_zero]

lemma tangent (P : Plane) (z v : Base) (r : ESU) :
    HasTan z v (fun u => P.g u r)
      ((v.1 • speedP P.f P.h z.1 + v.2.1 • P.j : Metric) r) := by
  have hd := HasTan.id z v
  have ht := hd.fst
  have h := (((HasTan.const z v ESU.eta).add (ht.smul (.const _ _ (P.f r)))).add
    ((ht.mul ht).smul (.const _ _ (P.h r)))).add (hd.snd.fst.smul (.const _ _ (P.j r)))
  simp only [smul_zero, add_zero, zero_add, ← sq,
    show v.1 * z.1 + z.1 * v.1 = v.1 * (2 * z.1) by ring,
    mul_smul v.1, ← smul_add] at h
  exact h

def move (P : Plane) (a b : ℝ) (z : Base) : Space :=
  liftFlow (P.g z) .pos a b z.2.2

def A (P : Plane) (a b : ℝ) (z : Base) : ℝ :=
  reading (P.g z) (speedP P.f P.h z.1) a b (unpack z.2.2)

def B (P : Plane) (a b : ℝ) (z : Base) : ℝ :=
  reading (P.g z) P.j a b (unpack z.2.2)

def dε : Base →L[ℝ] ℝ := ContinuousLinearMap.fst ..
def dτ : Base →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
def dx : Base →L[ℝ] Space := (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

def beta (P : Plane) (a b : ℝ) (z : Base) : Base →L[ℝ] ℝ :=
  (tautL z.2.2).comp dx - (P.A a b z • dε + P.B a b z • dτ)

lemma beta_apply (P : Plane) (a b : ℝ) (z v : Base) :
    P.beta a b z v = tautL z.2.2 v.2.2 - (P.A a b z * v.1 + P.B a b z * v.2.1) := rfl

structure Nice (P : Plane) (z : Base) : Prop where
  hf : P.f.Regular 2
  hh : P.h.Regular 2
  hj : P.j.Regular 2
  good : ∀ᶠ u in 𝓝 z, Good (P.g u)
  phase : z.2.2 ∈ valid

namespace Nice

variable {P : Plane} {z : Base} (h : P.Nice z) (a b : ℝ)
include h

lemma launch : Launch P.g dx z where
  good := h.good
  cd q hq := by
    have hg := (h.hf.cd_pencil h.hh z.1 q hq).comp (z,q)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hj := (h.hj.cd q hq).comp (z,q) contDiffAt_snd
    exact without_expected_type hg.add (contDiffAt_fst.snd.fst.smul hj)
  valid_pt := h.phase
  cd_x := dx.contDiff.contDiffAt

lemma eventually : ∀ᶠ u in 𝓝 z, P.Nice u := by
  filter_upwards [h.good.eventually_nhds,
    (dx.continuous.continuousAt (x := z)).eventually (valid_open.mem_nhds h.phase)] with u hu hv
  exact ⟨h.hf,h.hh,h.hj,hu,hv⟩

lemma cd_move : ContDiffAt ℝ 1 (P.move a b) z :=
  h.launch.cdEnd a b

variable [FlowTheory]

lemma cd_A : ContDiffAt ℝ 1 (P.A a b) z := by
  apply h.launch.cdReading a b (fun z => speedP _ _ z.1)
  intro q hq
  have hf := (h.hf.cd q hq).comp (z,q) contDiffAt_snd
  have hh := (h.hh.cd q hq).comp (z,q) contDiffAt_snd
  have ha := hf.add (((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_fst.fst).smul hh)
  exact ha.of_le (by decide)

lemma cd_B : ContDiffAt ℝ 1 (P.B a b) z :=
  h.launch.cdReading a b (fun _ => P.j) (fun q hq =>
    ((h.hj.cd q hq).comp (z,q) contDiffAt_snd).of_le (by decide))

lemma pull (v : Base) :
    tautL (P.move a b z) (fderiv ℝ (P.move a b) z v) = P.beta a b z v := by
  have ha : Metric.Regular (v.1 • speedP P.f P.h z.1) 2 :=
    (h.hf.add (h.hh.smul _)).smul _
  have hb := h.hj.smul v.2.1
  have hf := h.launch.flux a b _ (ha.add hb) v (P.tangent z v)
  rw [h.launch.at_pt.reading_add ha.continuous hb.continuous a b
    (p := unpack (dx z)) h.phase.2, reading_smul, reading_smul,
    ContinuousLinearMap.fderiv, mul_comm v.1, mul_comm v.2.1] at hf
  exact hf

lemma tan_beta (v : Base) : HasTan z v (P.beta a b)
    ((fderiv ℝ tautL z.2.2 v.2.2).comp dx -
      (fderiv ℝ (P.A a b) z v • dε + fderiv ℝ (P.B a b) z v • dτ)) := by
  have ht := ((HasTan.id z v).snd.snd.comp (.of_diff (diff_taut h.phase.1))).clm_comp
    (.const _ _ dx)
  have ha := (HasTan.of_diff (v := v) (h.cd_A a b).differentiableAt_one).smul
    (.const _ _ dε)
  have hb := (HasTan.of_diff (v := v) (h.cd_B a b).differentiableAt_one).smul
    (.const _ _ dτ)
  rw [smul_zero, add_zero] at ha hb
  rw [ContinuousLinearMap.comp_zero, add_zero] at ht
  exact ht.sub (ha.add hb)

lemma d_beta (v w : Base) :
    fderiv ℝ (P.beta a b) z v w =
      fderiv ℝ tautL z.2.2 v.2.2 w.2.2 - (fderiv ℝ (P.A a b) z v * w.1 +
        fderiv ℝ (P.B a b) z v * w.2.1) := by
  rw [(h.tan_beta a b v).eq]
  rfl

lemma pairing (r : ℝ) (u : Space) :
    dtaut (P.move a b z) (fderiv ℝ (P.move a b) z (1,0,0))
      (fderiv ℝ (P.move a b) z (0,r,u)) =
    fderiv ℝ (P.A a b) z (0,r,u) - fderiv ℝ (P.B a b) z (1,0,0) * r := by
  have hv : P.move a b z ∈ valid := h.launch.at_pt.liftFlow_valid .pos _ _ h.phase.2
  rw [← alt_taut hv.1, pull_alt (h.cd_move a b) (diff_taut hv.1) (h.tan_beta a b 0).diff
    (h.eventually.mono fun _ hu => hu.pull a b),
    alt_apply, h.d_beta, h.d_beta]
  simp only [map_zero, _root_.zero_apply]
  ring

end Nice
end Plane

variable {f h j : Metric}

/-- Local admissibility of a pencil. -/
structure Paint (f h : Metric) (ε : ℝ) : Prop where
  hf : f.Regular 2
  hh : h.Regular 2
  ok : ∀ᶠ δ in 𝓝 ε, Good (pencil f h δ)

lemma paint (hf : Coeff f) (hh : Coeff h) : Paint f h 0 :=
  ⟨hf.toRegular,hh.toRegular,hf.good_pencil hh⟩

def action (f h : Metric) (a b ε : ℝ) (p : Point) : ℝ :=
  reading (pencil f h ε) (speedP f h ε) a b p

def endpoint (f h : Metric) (a b : ℝ) (x : Space) (ε : ℝ) : Space :=
  liftFlow (pencil f h ε) .pos a b x

variable {ε : ℝ} {x : Space} {p : Point}

lemma action_zero (f h : Metric) (a b : ℝ) :
    action f h a b 0 = reading empty f a b := by
  funext p
  rw [action,pencil_zero,speedP,mul_zero,zero_smul,add_zero]

lemma endpoint_zero (f h : Metric) (a b : ℝ) (x : Space) :
    endpoint f h a b x 0 = liftFlow empty .pos a b x := by
  rw [endpoint,pencil_zero]

namespace Plane

lemma move_ε (P : Plane) (a b ε : ℝ) (x : Space) :
    P.move a b (ε,0,x) = endpoint P.f P.h a b x ε := by
  rw [move, slice]; rfl

lemma A_ε (P : Plane) (a b ε : ℝ) (x : Space) :
    P.A a b (ε,0,x) = action P.f P.h a b ε (unpack x) := by
  rw [A, slice]; rfl

section
variable {q : E} {φ : ℝ × ℝ × E → F}

lemma tan_deriv {u : ℝ → F} {v : F} (h : HasTan ε 1 u v) :
    HasDerivAt u v ε :=
  h.diff.hasDerivAt.congr_deriv h.eq

lemma partial1 (h : ContDiffAt ℝ 1 φ (ε,0,q)) :
    HasDerivAt (fun t => φ (t,0,q)) (fderiv ℝ φ (ε,0,q) (1,0,0)) ε :=
  tan_deriv (((HasTan.id ε 1).prod (.const _ _ ((0 : ℝ),q))).comp
    (.of_diff h.differentiableAt_one))

lemma partial2 (h : ContDiffAt ℝ 1 φ (0,0,q)) :
    HasDerivAt (fun t => φ (0,t,q)) (fderiv ℝ φ (0,0,q) (0,1,0)) 0 :=
  tan_deriv (((HasTan.const 0 1 (0 : ℝ)).prod
    ((HasTan.id _ _).prod (.const _ _ q))).comp (.of_diff h.differentiableAt_one))

lemma partial3 (h : ContDiffAt ℝ 1 φ (ε,0,q)) (v : E) :
    fderiv ℝ φ (ε,0,q) (0,0,v) = fderiv ℝ (fun y => φ (ε,0,y)) q v :=
  (((HasTan.const q v ε).prod ((HasTan.const q v (0 : ℝ)).prod (.id q v))).comp
    (.of_diff h.differentiableAt_one)).eq.symm

end

lemma Nice.endpoint_deriv {P : Plane} (h : P.Nice (ε,0,x)) (a b : ℝ) :
    HasDerivAt (endpoint P.f P.h a b x) (fderiv ℝ (P.move a b) (ε,0,x) (1,0,0)) ε := by
  simpa only [move_ε] using partial1 (h.cd_move a b)

end Plane

namespace Paint

variable (hP : Paint f h ε) (a b : ℝ)
include hP

lemma good : Good (pencil f h ε) := hP.ok.self_of_nhds

lemma eventually : ∀ᶠ δ in 𝓝 ε, Paint f h δ :=
  hP.ok.eventually_nhds.mono fun _ hδ => ⟨hP.hf,hP.hh,hδ⟩

lemma rate : Metric.Regular (speedP f h ε) 2 :=
  hP.hf.add (hP.hh.smul _)

lemma nice (hx : x ∈ valid) : Plane.Nice ⟨f,h,0⟩ (ε,0,x) :=
  ⟨hP.hf,hP.hh,.zero, (continuousAt_fst.eventually hP.ok).mono
    (fun _ hg => by simpa only [Plane.g, smul_zero, add_zero]), hx⟩

lemma diff_endpoint (hx : x ∈ valid) : DifferentiableAt ℝ (endpoint f h a b x) ε :=
  ((hP.nice hx).endpoint_deriv a b).differentiableAt

variable [FlowTheory]

lemma cd_action (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (fun z => action f h a b z.1 (unpack z.2)) (ε,x) := by
  have hc := ((hP.nice hx).cd_A a b).comp (ε,x)
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_snd))
  simpa only [Function.comp_def, Plane.A_ε] using hc

lemma diff_action (hx : x ∈ valid) :
    DifferentiableAt ℝ (action f h a b ε ∘ unpack) x :=
  (hP.cd_action a b hx).differentiableAt_one.comp (f := fun x => (ε,x)) x
    ((differentiableAt_const ε).prodMk differentiableAt_id)

/-- Endpoint variation paired with tautological form. -/
lemma flux (hx : x ∈ valid) :
    tautL (endpoint f h a b x ε) (deriv (endpoint f h a b x) ε) =
      -action f h a b ε (unpack x) := by
  have hp := hP.nice hx
  have h := hp.pull a b (1,0,0)
  rw [← (hp.endpoint_deriv a b).deriv, Plane.move_ε, Plane.beta_apply] at h
  simpa only [Plane.A_ε, map_zero, mul_one, mul_zero, add_zero, zero_sub] using h

lemma pairing (hx : x ∈ valid) (v : Space) :
    dtaut (endpoint f h a b x ε) (deriv (endpoint f h a b x) ε)
        (fderiv ℝ (liftFlow (pencil f h ε) .pos a b) x v)
    = fderiv ℝ (action f h a b ε ∘ unpack) x v := by
  have hp := hP.nice hx
  have h := hp.pairing a b 0 v
  rw [← (hp.endpoint_deriv a b).deriv, mul_zero, sub_zero,
    Plane.partial3 (hp.cd_A a b), Plane.partial3 (hp.cd_move a b)] at h
  simp only [Plane.A_ε, Plane.move_ε] at h
  exact h

/-- Endpoint variation by transported Hamiltonian motion. -/
lemma deriv_motion (hp : p.2 ≠ 0) :
    deriv (endpoint f h a b (pack p)) ε =
      fderiv ℝ (liftFlow (pencil f h ε) .pos a b) (pack p)
        (motion (action f h a b ε) p) := by
  have hx := pack_valid hp
  refine hP.good.endpoint_motion .pos a b hp (hP.diff_action a b hx) ?_ (fun v => ?_)
  · rw [← liftFlow_pack]
    exact pack_fderiv_tangent
      (F := fun t => flow (pencil f h t) .pos a b (unpack (pack p)))
      (hP.diff_endpoint a b hx) 1
  · rw [← liftFlow_pack]
    exact hP.pairing a b hx v

end Paint

lemma vanishing (hm : Muted f) (h : Metric) (a : ℝ) (hx : x ∈ valid) :
    action f h a (a+2*π) 0 ∘ unpack =ᶠ[𝓝 x] 0 := by
  rw [action_zero]
  exact (eventually_mem_set.mpr (valid_open.mem_nhds hx)).mono
    fun _ hz => hm a _ hz.2

lemma Paint.mute_deriv [FlowTheory] (hP : Paint f h 0) (hm : Muted f)
    (a : ℝ) (hp : p.2 ≠ 0) :
    deriv (endpoint f h a (a+2*π) (pack p)) 0 = 0 := by
  have hv := vanishing hm h a (pack_valid hp)
  have he := motion_smul (hP.diff_action a (a+2*π) (pack_valid hp)) 0
  rw [zero_smul, zero_smul] at he
  rw [hP.deriv_motion a _ hp, motion_congr (B := 0) hv, he, map_zero]

lemma affine (f : Metric) (t : ℝ) :
    pencil f 0 t = empty + t • f := by
  funext x
  rw [pencil, Pi.zero_apply, smul_zero, add_zero]
  rfl

namespace Plane

lemma linear_g (f j : Metric) (z : Base) :
    g ⟨f,0,j⟩ z = empty + z.1 • f + z.2.1 • j := by rw [g,affine]

lemma linear (hf : Coeff f) (hj : Coeff j) (hx : x ∈ valid) :
    Nice ⟨f,0,j⟩ (0,0,x) := by
  refine ⟨hf.toRegular, .zero, hj.toRegular, ?_, hx⟩
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hj.bounded
  obtain ⟨r,hr,hg⟩ := near_empty_good
  have hc : ContinuousAt (fun z : Base => |z.1| * C + |z.2.1| * D) (0,0,x) :=
    (continuousAt_fst.abs.mul continuousAt_const).add
      (continuousAt_snd.fst.abs.mul continuousAt_const)
  filter_upwards [hc.eventually (gt_mem_nhds (a := r) (by simpa using hr))] with z hz
  rw [linear_g]
  refine hg _ ((empty_good.regular.add (hf.toRegular.smul _)).add
    (hj.toRegular.smul _)) (fun y => ?_)
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, empty, add_assoc,
    add_sub_cancel_left]
  refine (norm_add_le ..).trans_lt (lt_of_le_of_lt ?_ hz)
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hD y) (norm_nonneg _))

end Plane

/-! ## Reciprocity -/

open Plane

lemma reciprocity [FlowTheory] (hf : Coeff f) (hj : Coeff j) (hm : Muted f)
    (a : ℝ) (hp : p.2 ≠ 0) :
    response f j a (a+2*π) p = response j f a (a+2*π) p := by
  have h := linear hf hj (pack_valid hp)
  let b := a+2*π
  have he := h.pairing a b 1 0
  have hv : (move ⟨f,0,j⟩ a b (0,0,pack p)).1 ≠ 0 := pack_fst_ne _
  rw [← (h.endpoint_deriv a b).deriv, (paint hf .zero).mute_deriv hm a hp,
    ← alt_taut hv, map_zero, _root_.zero_apply,
    ← (partial1 (h.cd_B a b)).deriv, ← (partial2 (h.cd_A a b)).deriv] at he
  simp only [A, B, linear_g, zero_smul, add_zero, speedP, smul_zero,
    ← affine, unpack_pack, mul_one] at he
  exact (sub_eq_zero.mp he.symm).symm

lemma diagonal {q : E} {φ : ℝ × ℝ × E → F} (h : ContDiffAt ℝ 1 φ (0,0,q)) :
    HasDerivAt (fun t => φ (t,t,q))
      (deriv (fun t => φ (t,0,q)) 0 + deriv (fun t => φ (0,t,q)) 0) 0 := by
  rw [(partial1 h).deriv, (partial2 h).deriv, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hi := HasTan.id (0 : ℝ) 1
  exact tan_deriv ((hi.prod (hi.prod (.const _ _ q))).comp (.of_diff h.differentiableAt_one))

lemma response_sum [FlowTheory] (hf : Coeff f) (hj : Coeff j) (a b : ℝ) (hp : p.2 ≠ 0) :
    response (f+j) (f+j) a b p = (response f f a b p + response j f a b p)
      + (response f j a b p + response j j a b p) := by
  have h := linear hf hj (pack_valid hp)
  have ha := diagonal (h.cd_A a b)
  have hb := diagonal (h.cd_B a b)
  simp only [A, B, linear_g, zero_smul, add_zero, speedP, smul_zero,
    add_assoc, ← smul_add, unpack_pack] at ha hb
  simp only [← affine] at ha hb
  refine ((ha.add hb).congr_of_eventuallyEq ?_).deriv
  exact ((hf.add hj).good_pencil .zero).mono fun _ hg =>
    hg.reading_add hf.toRegular.continuous hj.toRegular.continuous a b hp

lemma mixed_read [FlowTheory] (hf : Coeff f) (hj : Coeff j) (hm : Muted f)
    (k : Metric) (a : ℝ) (hp : p.2 ≠ 0) :
    mixed f j k a p = delay1 k a p + response f j a (a+2*π) p := by
  simp only [mixed, delay2, second, response_sum hf hj _ _ hp, delay1,
    ← reciprocity hf hj hm _ hp, reading_zero]
  ring

/-! ## Duhamel slopes -/

def dye (f h : Metric) (ε : ℝ) : Dye :=
  ⟨f + ε • h, ε⟩

lemma dye_metric (f h : Metric) (ε : ℝ) :
    (dye f h ε).metric = pencil f h ε :=
  tint_pencil ..

/-- Slope of the endpoint map (including at ε = 0). -/
def Z (f h : Metric) (a b : ℝ) (x : Space) (ε : ℝ) : Space :=
  (dye f h ε).change .pos (a,b,x)

def kernel (f h j : Metric) (p : ℝ × ℝ × Space) : ℝ :=
  weight (pencil f h p.1) j p.2.1 p.2.2

def signal (f h j : Metric) (a : ℝ) (x : Space) (ε t : ℝ) : ℝ :=
  sl (kernel f h j)
    ((0,t,liftFlow empty .pos a t x), (1,0,Z f h a t x ε), ε)

/-- Slope of the reading with fixed test tensor. -/
def W (f h j : Metric) (a b : ℝ) (x : Space) (ε : ℝ) : ℝ :=
  ∫ t in a..b, signal f h j a x ε t

/-- Half the slope of the action. -/
def U (f h : Metric) (a b ε : ℝ) (p : Point) : ℝ :=
  reading (pencil f h ε) h a b p + W f h f a b (pack p) ε / 2

section

variable [FlowTheory] (hg : Good (pencil f h ε)) (a b : ℝ)
include hg

lemma endpoint_eq (hx : x.2 ≠ 0) :
    endpoint f h a b x ε = liftFlow empty .pos a b x + ε • Z f h a b x ε := by
  rw [endpoint, ← tint_pencil]
  rw [← tint_pencil] at hg
  rw [← sub_eq_iff_eq_add']
  exact (smul_changeFlow hg .pos (x := (a,b,x)) hx).symm

lemma signal_eq (hx : x.2 ≠ 0) (j : Metric) (t : ℝ) :
    ε • signal f h j a x ε t =
      record (pencil f h ε) j a (unpack x) t - record empty j a (unpack x) t := by
  rw [signal, smul_sl]
  simp only [Prod.smul_mk, mul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero,
    zero_add, ← endpoint_eq hg _ _ hx, kernel, pencil_zero, record_weight]
  rfl

lemma reading_eq (hx : x.2 ≠ 0) (hj : Continuous j) :
    reading (pencil f h ε) j a b (unpack x)
      = reading empty j a b (unpack x) + ε • W f h j a b x ε := by
  rw [← sub_eq_iff_eq_add', W, ← intervalIntegral.integral_smul, reading, reading,
    ← intervalIntegral.integral_sub
      ((hg.cts_record hj a (p := unpack x) hx).intervalIntegrable a b)
      ((empty_good.cts_record hj a (p := unpack x) hx).intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun t _ => (signal_eq hg a hx j t).symm

end

lemma Paint.action_eq [FlowTheory] (hP : Paint f h ε) (a b : ℝ) (hp : p.2 ≠ 0) :
    action f h a b ε p =
      reading empty f a b p + (2 * ε) • U f h a b ε p := by
  have hw := reading_eq hP.good a b (x := pack p) hp hP.hf.continuous
  rw [unpack_pack] at hw
  rw [action, speedP, hP.good.reading_add hP.hf.continuous
    (hP.hh.smul (2*ε)).continuous a b hp, reading_smul, hw, U]
  simp only [smul_eq_mul]
  ring

/-! ### C¹ through ε = 0 -/

namespace Paint

variable (hP : Paint f h 0) (a b : ℝ)
include hP

lemma tends_dye :
    Dye.Tends 1 (pure ()) (fun _ => dye f h) (dye f h) 0 := by
  have hg : ∀ᶠ ε in 𝓝 0, Good (dye f h ε).metric := by
    simp only [dye_metric]
    exact hP.ok
  refine ⟨le_rfl, by simp, rfl, tendsCAt_id, ?_, tendsto_snd.eventually hg, hg⟩
  intro x hx
  have hn := rad_eq_zero.not.mp (ne_of_eq_of_ne hx one_ne_zero)
  have ha := (hP.hf.cd x hn).comp ((0 : ℝ),x) contDiffAt_snd
  have hb := (hP.hh.cd x hn).comp ((0 : ℝ),x) contDiffAt_snd
  have hc := ha.add (contDiffAt_fst.smul hb)
  exact hc.tendsCAt

end Paint

/-- Operation extracting a reading density from momentum, metric and test. -/
def senseOp (z : V 3 × Mat 4 4 × Mat 4 4) : ℝ :=
  readReal z.2.1 .pos z.1 z.2.2

lemma cd_senseOp {k : ℕ∞ω} {z : V 3 × Mat 4 4 × Mat 4 4} (hz : RootOpen z.2.1) (hn : z.1 ≠ 0) :
    ContDiffAt ℝ k senseOp z :=
  RootOpen.cd_readReal (x := z) (A := fun x => x.2.1) hz .pos contDiffAt_snd.fst
    contDiffAt_fst hn contDiffAt_snd.snd

namespace Paint

variable (hP : Paint f h 0) (a b : ℝ)
include hP

lemma cd_kernel (hj : j.Regular 2) (t : ℝ) (hx : x ∈ valid) :
    ContDiffAt ℝ 2 (kernel f h j) (0,t,x) := by
  have hi := contDiffAt_id (𝕜 := ℝ) (n := 2) (x := ((0 : ℝ),t,x))
  have hu := hi.snd.fst.prodMk hi.snd.snd.fst
  have hm := (hP.hf.cd_pencil hP.hh 0 (t,x.1) hx.1).comp (0,t,x) (hi.fst.prodMk hu)
  have hj' := (hj.cd (t,x.1) hx.1).comp ((0 : ℝ),t,x) hu
  have hd := hi.snd.snd.snd.prodMk (hm.prodMk hj')
  exact without_expected_type thenCd hd (cd_senseOp (hP.good.reg_lift _).base hx.2)

variable [FlowTheory]

lemma cd_Z (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (fun z => Z f h z.2.1 z.2.2.1 z.2.2.2 z.1) (0,a,b,x) :=
  (hP.tends_dye.tends_change .pos (x := (a,b,x)) hx).contDiffAt

lemma cd_signal (hj : j.Regular 2) (hx : x ∈ valid) (t : ℝ) :
    ContDiffAt ℝ 1 (fun z => signal f h j a z.1.2 z.1.1 z.2) ((0,x),t) := by
  have hi := contDiffAt_id (𝕜 := ℝ) (n := 1) (x := (((0 : ℝ),x),t))
  have ht := (contDiffAt_const (c := a)).prodMk (hi.snd.prodMk hi.fst.snd)
  have hz := thenCd (hi.fst.fst.prodMk ht) (hP.cd_Z a t hx)
  have hy := thenCd ht (empty_good.cd_joint .pos a t hx)
  have hv := ((contDiffAt_const (c := (0 : ℝ))).prodMk (hi.snd.prodMk hy)).prodMk
    (((contDiffAt_const (c := (1 : ℝ))).prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hz))
      |>.prodMk hi.fst.fst)
  have ha := hP.cd_kernel hj t (empty_good.liftFlow_valid .pos a t hx.2)
  exact without_expected_type thenCd hv (cd_sl (k := 1) (by simp) ha _)

lemma cd_W (hj : j.Regular 2) (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (fun z => W f h j a b z.2 z.1) (0,x) :=
  without_expected_type cd_integral (by simp)
    (contDiffAt_const (c := a)) (contDiffAt_const (c := b)) (fun t _ => hP.cd_signal a hj hx t)

lemma cd_read (hj : j.Regular 2) (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (fun z => reading (pencil f h z.1) j a b (unpack z.2)) (0,x) := by
  have hu : Launch (fun z : ℝ × Space => pencil f h z.1) Prod.snd (0,x) :=
    ⟨without_expected_type (continuousAt_fst (p := ((0 : ℝ),x))).eventually hP.ok,
     fun q hq =>
      without_expected_type (hP.hf.cd_pencil hP.hh 0 q hq).comp ((0,x),q)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd),
     hx, contDiffAt_snd⟩
  exact hu.cdReading a b (fun _ => j) (fun q hq =>
    ((hj.cd q hq).comp (((0 : ℝ),x),q) contDiffAt_snd).of_le (by decide))

lemma cd_U (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (fun z => U f h a b z.1 (unpack z.2)) (0,x) := by
  have hi := contDiffAt_id (𝕜 := ℝ) (n := 1) (x := ((0 : ℝ),x))
  have hw := thenCd (hi.fst.prodMk (thenCd hi.snd (cd_normalize hx.1)))
    (hP.cd_W a b hP.hf (pack_valid (p := unpack x) hx.2))
  exact without_expected_type (hP.cd_read a b hP.hh hx).add (hw.div_const 2)

end Paint

lemma slope_deriv {g w : ℝ → E} {y : E} (hc : ContinuousAt w 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), g t = y + t • w t) : HasDerivAt g (w 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht hz
  rw [slope_def_module, sub_zero, hz, he.self_of_nhds, zero_smul, add_zero,
    add_sub_cancel_left, inv_smul_smul₀ (show t ≠ 0 from ht)]

lemma slope_second {g w : ℝ → E} {y : E} (hd : ContDiffAt ℝ 1 w 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), g t = y + t • w t) :
    HasDerivAt (deriv g) ((2 : ℝ) • deriv w 0) 0 := by
  have hc : ContinuousAt (deriv w) 0 :=
    (hd.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1 : ℝ)))
  have hu : HasDerivAt (fun t => t • deriv w t) (deriv w 0) 0 :=
    slope_deriv hc (Eventually.of_forall fun _ => (zero_add _).symm)
  rw [two_smul]
  refine (hu.add hd.differentiableAt_one.hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [he.eventually_nhds, hd.eventually (by decide)] with t ht hz
  have hf := ((hasDerivAt_id' t).smul hz.differentiableAt_one.hasDerivAt).const_add y
  rw [one_smul] at hf
  exact (hf.congr_of_eventuallyEq ht).deriv

namespace Paint

variable [FlowTheory] (hP : Paint f h 0) (a b : ℝ)
include hP

lemma cd_Z_slice (hx : x ∈ valid) : ContDiffAt ℝ 1 (Z f h a b x) 0 :=
  thenCd (contDiffAt_id.prodMk (contDiffAt_const (c := (a,b,x)))) (hP.cd_Z a b hx)

lemma deriv_endpoint (hx : x ∈ valid) :
    deriv (endpoint f h a b x) 0 = Z f h a b x 0 :=
  (slope_deriv (hP.cd_Z_slice a b hx).continuousAt (hP.ok.mono fun _ hg =>
    endpoint_eq hg a b hx.2)).deriv

lemma second_endpoint (hx : x ∈ valid) :
    HasDerivAt (deriv (endpoint f h a b x)) ((2 : ℝ) • deriv (Z f h a b x) 0) 0 :=
  slope_second (hP.cd_Z_slice a b hx) (hP.ok.mono fun _ hg => endpoint_eq hg a b hx.2)

lemma deriv_reading (hj : j.Regular 2) (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => reading (pencil f h t) j a b p) (W f h j a b (pack p) 0) 0 := by
  have hw : ContDiffAt ℝ 1 (W f h j a b (pack p)) 0 :=
    thenCd (contDiffAt_id.prodMk (contDiffAt_const (c := pack p)))
      (hP.cd_W a b hj (pack_valid hp))
  refine slope_deriv (y := reading empty j a b p) hw.continuousAt (hP.ok.mono fun _ hg => ?_)
  have he := reading_eq hg a b (x := pack p) hp hj.continuous
  rwa [unpack_pack] at he

lemma deriv_action (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => action f h a b t p) (2 * U f h a b 0 p) 0 := by
  have hd := thenCd (contDiffAt_id.prodMk (contDiffAt_const (c := pack p)))
    (hP.cd_U a b (pack_valid hp))
  simp only [Function.comp_def, id_eq, unpack_pack] at hd
  have hc := (continuousAt_const (y := (2 : ℝ))).mul hd.continuousAt
  refine slope_deriv (y := reading empty f a b p) hc (hP.eventually.mono fun t ht => ?_)
  rw [ht.action_eq a b hp]
  simp only [smul_eq_mul, Pi.mul_apply]
  ring

end Paint

/-! ## Dependence of responses on jets

Write the derivative of reading explicitly. This allows the chord
calculation using any suitable extension and the quadratic probe
estimate. -/

/-- Linearization of reading density. Arguments: current (empty)
momentum, value of the perturbation, first jet of test, flow variation. -/
def reply (q : V 3 × Mat 4 4 × Data × Space) : ℝ :=
  let v := q.2.2.2
  let J := q.2.2.1
  fderiv ℝ senseOp (q.1,ESU.eta,J.1) (v.2,q.2.1,J.2 (0,v.1))

lemma cts_reply {q : V 3 × Mat 4 4 × Data × Space} (hq : q.1 ≠ 0) :
    ContinuousAt reply q := by
  have hi := continuousAt_id (x := q)
  have hd := (cd_senseOp (k := 1) (z := (q.1,ESU.eta,q.2.2.1.1))
    eta_reg.base hq).continuousAt_fderiv one_ne_zero
  have hc := hd.comp (f := fun z => (z.1,ESU.eta,z.2.2.1.1)) (x := q)
    (hi.fst.prodMk (continuousAt_const.prodMk hi.snd.snd.fst.fst))
  have hv := hi.snd.snd.snd
  have ha := hi.snd.snd.fst.snd.clm_apply
    ((continuousAt_const (y := (0 : ℝ))).prodMk hv.fst)
  exact hc.clm_apply (hv.snd.prodMk (hi.snd.fst.prodMk ha))

lemma kernel_reply (hf : f.Regular 2) (hh : h.Regular 2) (hj : j.Regular 2)
    (t : ℝ) (hx : x ∈ valid) (v : Space) :
    fderiv ℝ (kernel f h j) (0,t,x) (1,0,v) =
      reply (x.2,lift f (t,x.1),data j (t,x.1),v) := by
  let z := ((0 : ℝ),t,x)
  let w := ((1 : ℝ),(0 : ℝ),v)
  let g (u : ℝ × ℝ × Space) := lift (pencil f h u.1) (u.2.1,u.2.2.1)
  have ge : g z = ESU.eta := by simp only [g,z,pencil_zero]; rfl
  have hi := HasTan.id z w
  have hb := hi.snd.fst.prod hi.snd.snd.fst
  have tr {k : Metric} (hk : k.Regular 2) := hb.comp
    (.of_diff ((hk.cd (t,x.1) hx.1).differentiableAt (by decide)))
  have tg : HasTan z w g (lift f (t,x.1)) := by
    have tg := ((HasTan.const z w ESU.eta).add (hi.fst.smul (tr hf))).add
      ((hi.fst.mul hi.fst).smul (tr hh))
    simp only [z,w,mul_zero, zero_mul, add_zero, zero_smul, one_smul, zero_add, ← sq,
      zero_pow (OfNat.ofNat_ne_zero _)] at tg
    exact tg
  have ht := hi.snd.snd.snd.prod (tg.prod (tr hj))
  have hd : ContDiffAt ℝ 1 senseOp (x.2,g z,lift j (t,x.1)) := by
    rw [ge]
    exact cd_senseOp eta_reg.base hx.2
  have he := (ht.comp (.of_diff hd.differentiableAt_one)).eq
  rw [ge] at he
  exact he

def seat (a : ℝ) (p : Point) (t : ℝ) : Space :=
  pack (flow empty .pos a t p)

lemma Z_formula (f h : Metric) (a b : ℝ) (p : Point) :
    Z f h a b (pack p) 0 = ∫ t in a..b,
      port empty .pos (t,b,seat a p t)
        (kickOf .pos (seat a p t, data f (incl (foot a p t)), 0)) := by
  simp only [Z, dye, zero_smul, add_zero, Dye.change, changeFlow, source, tint_zero,
    joint, liftFlow_pack]
  rfl

section

variable [FlowTheory]

lemma seat_valid (a : ℝ) (hp : p.2 ≠ 0) (t : ℝ) : seat a p t ∈ valid :=
  pack_valid (empty_good.flow_ne .pos a t hp)

lemma signal_formula (hf : f.Regular 2) (hh : h.Regular 2) (hj : j.Regular 2)
    (a : ℝ) (hp : p.2 ≠ 0) (t : ℝ) :
    signal f h j a (pack p) 0 t =
      reply ((seat a p t).2, f (foot a p t), data j (incl (foot a p t)), Z f h a t (pack p) 0) := by
  rw [signal, liftFlow_pack, sl_self]
  have he := kernel_reply hf hh hj t (seat_valid a hp t)
  rw [← lift_incl f]
  exact he _

def Agree (f g : Metric) (a b : ℝ) (p : Point) : Prop :=
  ∀ t ∈ uIcc a b, data f (incl (foot a p t)) = data g (incl (foot a p t))

variable {f' h' j' : Metric}

omit [FlowTheory] in
lemma Z_congr (h h' : Metric) {a b : ℝ} (he : Agree f f' a b p) :
    Z f h a b (pack p) 0 = Z f' h' a b (pack p) 0 := by
  rw [Z_formula,Z_formula]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [he t ht]

lemma W_congr (hf : f.Regular 2) (hh : h.Regular 2) (hj : j.Regular 2)
    (hf' : f'.Regular 2) (hh' : h'.Regular 2) (hj' : j'.Regular 2)
    {a b : ℝ} (hp : p.2 ≠ 0) (he : Agree f f' a b p) (he' : Agree j j' a b p) :
    W f h j a b (pack p) 0 = W f' h' j' a b (pack p) 0 := by
  rw [W,W]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : Agree f f' a t p := fun u hu => he u (uIcc_subset_uIcc_left ht hu)
  have hf0 : f (foot a p t) = f' (foot a p t) := by
    rw [← lift_incl f, ← lift_incl f']
    exact congrArg Prod.fst (he t ht)
  rw [signal_formula hf hh hj a hp, signal_formula hf' hh' hj' a hp,
    he' t ht, Z_congr h h' ht', hf0]

lemma W_response (hf : Coeff f) (hh : h.Regular 2) (hj : j.Regular 2)
    (a b : ℝ) (hp : p.2 ≠ 0) :
    W f h j a b (pack p) 0 = response f j a b p := by
  have hp0 := paint hf .zero
  rw [response, (hp0.deriv_reading a b hj hp).deriv]
  exact W_congr hf.toRegular hh hj hf.toRegular .zero hj hp
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma U_second (hf : Coeff f) (hh : h.Regular 2) (a b : ℝ) (hp : p.2 ≠ 0) :
    U f h a b 0 p = second f h a b p := by
  rw [U,pencil_zero,W_response hf hh hf.toRegular a b hp]
  rfl

lemma cd_delay (hf : Coeff f) (hh : Coeff h)
    (a : ℝ) (hx : x ∈ valid) : ContDiffAt ℝ 1 (delay2 f h a ∘ unpack) x :=
  (thenCd ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
    ((paint hf hh).cd_U a (a+2*π) hx)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (valid_open.mem_nhds hx)).mono
      (fun y hy => (U_second hf hh.toRegular a (a+2*π) (p := unpack y) hy.2).symm))

lemma deriv_action (hf : Coeff f) (hh : Coeff h) (a b : ℝ) (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => action f h a b t p) (2 * second f h a b p) 0 := by
  rw [← U_second hf hh.toRegular a b hp]
  exact (paint hf hh).deriv_action a b hp

lemma deriv_read (hf : Coeff f) (hh : Coeff h) (hj : Coeff j) {k : Metric} (hk : Coeff k)
    (hm : Muted f) (a : ℝ) (hp : p.2 ≠ 0) :
    HasDerivAt (fun ε => reading (pencil f h ε) (j+ε • k) a (a+2*π) p)
      (mixed f j k a p) 0 := by
  have hP := paint hf hh
  have hc := (hP.deriv_reading a (a+2*π) hj.toRegular hp).add
    ((hasDerivAt_id' 0).mul (hP.deriv_reading a (a+2*π) hk.toRegular hp))
  rw [W_response hf hh.toRegular hj.toRegular _ _ hp, zero_mul, one_mul, add_zero,
    pencil_zero] at hc
  rw [mixed_read hf hj hm k a hp, add_comm (delay1 k a p)]
  refine hc.congr_of_eventuallyEq (hP.ok.mono fun ε hg => ?_)
  simp only [hg.reading_add hj.toRegular.continuous (hk.toRegular.smul ε).continuous _ _ hp,
    reading_smul, Pi.add_apply, Pi.mul_apply]

end

/-! ## The full second-order motion

Assume zero first delay and a full cycle. The derivative of flow with
respect to ε is the transported motion from the action, which is exactly
`2 * ε` times `U`. Since U is jointly C¹ and gives the second delay at
zero, the second derivative of flow at zero is precisely twice the motion
from the second delay; the transport has reduced to identity. -/

lemma motion_continuous {A : E → Point → ℝ}
    (hd : ContDiffAt ℝ 1 (fun z => A z.1 (unpack z.2)) (e,pack p)) :
    ContinuousAt (fun z => motion (A z) p) e := by
  have hu := hd.fderiv (f := fun z => A z ∘ unpack)
    (contDiffAt_const (c := pack p)) (by simp : (0 : ℕ∞ω) + 1 ≤ 1)
  simp only [motion, vector_eq]
  exact (cd_velocityOf contDiffAt_const hu).neg.continuousAt

lemma motion_transport [FlowTheory] {A : Point → ℝ}
    (hd : DifferentiableAt ℝ (A ∘ unpack) (pack p)) (a : ℝ) (hp : p.2 ≠ 0) :
    fderiv ℝ (liftFlow empty .pos a (a+2*π)) (pack p) (motion A p) = motion A p := by
  have hm := empty_good.motion_flow .pos a (a+2*π) hp (A := A) (B := A)
  rw [flow_empty_two_pi .pos a hp] at hm
  exact (hm hd (fun q hq => congrArg _ (flow_empty_two_pi .pos a hq))).symm

lemma muted_motion [FlowTheory] (hf : Coeff f) (hh : Coeff h) (hm : Muted f)
    (a : ℝ) (hp : p.2 ≠ 0) :
    deriv (Z f h a (a+2*π) (pack p)) 0 = motion (delay2 f h a) p := by
  have hP := paint hf hh
  let b := a+2*π
  let S := U f h a b
  let v (ε : ℝ) := fderiv ℝ (liftFlow (pencil f h ε) .pos a b) (pack p)
  have hx := pack_valid hp
  have hs := hP.cd_U a b hx
  have hd : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (S ε ∘ unpack) (pack p) := by
    filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := pack p))).eventually
      (hs.eventually (by decide))] with ε hε
    exact hε.differentiableAt_one.comp (f := fun x => (ε,x)) (pack p)
      ((differentiableAt_const ε).prodMk differentiableAt_id)
  have hv : ContinuousAt v 0 := by
    have hj := FlowTheory.cd_joint_param .pos le_rfl (by simp) hP.ok
      (hf.toRegular.cd_pencil hh.toRegular _) a b hx
    have hx' := contDiffAt_id (𝕜 := ℝ) (n := 1) (x := ((0 : ℝ),pack p))
    have he : ContDiffAt ℝ 1 (Function.uncurry
        (fun ε => liftFlow (pencil f h ε) .pos a b)) (0,pack p) :=
      without_expected_type thenCd (hx'.fst.prodMk ((contDiffAt_const (c := a)).prodMk
        ((contDiffAt_const (c := b)).prodMk hx'.snd))) hj
    exact (he.fderiv contDiffAt_const (by simp : (0 : ℕ∞ω)+1 ≤ 1)).continuousAt
  have hw : ContinuousAt (fun ε => (2 : ℝ) • v ε (motion (S ε) p)) 0 :=
    (continuousAt_const (y := (2 : ℝ))).smul (hv.clm_apply (motion_continuous hs))
  have hy : HasDerivAt (deriv (endpoint f h a b (pack p)))
      ((2 : ℝ) • v 0 (motion (S 0) p)) 0 := by
    refine slope_deriv (y := 0) hw ?_
    filter_upwards [hP.eventually,hd] with ε hg he
    have e : action f h a b ε ∘ unpack =ᶠ[𝓝 (pack p)]
        ((2 * ε) • S ε) ∘ unpack := by
      filter_upwards [valid_open.mem_nhds hx] with x hx
      have hz : reading empty f a b (unpack x) = 0 := hm a (unpack x) hx.2
      rw [Function.comp_apply, hg.action_eq a b (p := unpack x) hx.2, hz, zero_add]
      rfl
    rw [hg.deriv_motion a b hp, motion_congr e, motion_smul he, map_smul, zero_add,
      mul_comm, mul_smul]
  have h2 := (hP.second_endpoint a b hx).unique hy
  dsimp only [v] at h2
  rw [pencil_zero, motion_transport hd.self_of_nhds a hp] at h2
  refine (smul_right_injective Space (by norm_num : (2 : ℝ) ≠ 0) h2).trans ?_
  exact motion_congr ((eventually_mem_set.mpr (valid_open.mem_nhds hx)).mono fun x hx =>
    U_second hf hh.toRegular a b (p := unpack x) hx.2)

/-! ## Joining second delays -/

lemma compose_deriv {f : ℝ → E → F} {y : ℝ → E} {v : E} {w : F}
    (hd : DifferentiableAt ℝ (Function.uncurry f) (0,y 0))
    (hy : HasDerivAt y v 0)
    (hf : HasDerivAt (fun t => f t (y 0)) w 0)
    (he : fderiv ℝ (f 0) (y 0) v = 0) :
    HasDerivAt (fun t => f t (y t)) w 0 := by
  have hb := both hd (v := 1) (show HasTan 0 1 y v from
    ⟨hy.differentiableAt,hy.deriv⟩)
  rw [he, add_zero, show fderiv ℝ (fun t => f t (y 0)) 0 1 = w from hf.deriv] at hb
  exact hb.diff.hasDerivAt.congr_deriv hb.eq

section

variable [FlowTheory]

lemma join (hf : Coeff f) (hh : Coeff h) (a b c : ℝ) {p q : Point}
    (hp : p.2 ≠ 0) (hq : flow empty .pos a b p = q)
    (he : fderiv ℝ (action f h b c 0 ∘ unpack) (pack q)
      (deriv (endpoint f h a b (pack p)) 0) = 0) :
    second f h a c p = second f h a b p + second f h b c q := by
  let y := endpoint f h a b (pack p)
  have hy : y 0 = pack q := by rw [← hq, ← liftFlow_pack]; exact endpoint_zero ..
  have hx : q.2 ≠ 0 := hq ▸ empty_good.flow_ne .pos a b hp
  have hP := paint hf hh
  have hd : HasDerivAt (fun t => action f h b c t (unpack (y t))) (2 * second f h b c q) 0 := by
    apply compose_deriv (f := fun t => action f h b c t ∘ unpack) (y := y) _
      (hP.diff_endpoint a b (pack_valid hp)).hasDerivAt
    · simp only [hy, Function.comp_apply, unpack_pack]
      exact deriv_action hf hh b c hx
    · rwa [hy]
    · rw [hy]
      exact (hP.cd_action b c (pack_valid hx)).differentiableAt_one
  have heq : (fun t => action f h a c t p) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => action f h a b t p) + fun t => action f h b c t (unpack (y t)) := by
    refine hP.eventually.mono fun t ht => ?_
    simp only [Pi.add_apply, y, endpoint, liftFlow_pack, unpack_pack]
    exact (ht.good.reading_join ht.rate.continuous a b c hp).symm
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mul_add]
  exact (deriv_action hf hh a c hp).unique
    (((deriv_action hf hh a b hp).add hd).congr_of_eventuallyEq heq)

omit [FlowTheory] in
lemma pencil_per (hf : Coeff f) (hh : Coeff h) (ε t : ℝ) (q : S3) :
    pencil f h ε (t+2*π,q) = pencil f h ε (t,q) := by
  rw [pencil,pencil,hf.per,hh.per]

lemma flow_per (hf : Coeff f) (hh : Coeff h) (hg : Good (pencil f h ε))
    (a b : ℝ) (hp : p.2 ≠ 0) :
    flow (pencil f h ε) .pos (a+2*π) (b+2*π) p = flow (pencil f h ε) .pos a b p :=
  (hg.flow_shift hg .pos a b (2*π) hp (fun t _ q => (pencil_per hf hh ε t q).symm)).symm

lemma reading_per (hf : Coeff f) (hh : Coeff h) (hg : Good (pencil f h ε))
    (hj : Coeff j) (a b : ℝ) (hp : p.2 ≠ 0) :
    reading (pencil f h ε) j (a+2*π) (b+2*π) p = reading (pencil f h ε) j a b p := by
  rw [reading,reading, ← intervalIntegral.integral_comp_add_right]
  simp only [record, flow_per hf hh hg _ _ hp, pencil_per hf hh, hj.per]

lemma second_per (hf : Coeff f) (hh : Coeff h) (a b : ℝ) (hp : p.2 ≠ 0) :
    second f h (a+2*π) (b+2*π) p = second f h a b p := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  refine (deriv_action hf hh (a+2*π) (b+2*π) hp).unique
    ((deriv_action hf hh a b hp).congr_of_eventuallyEq ?_)
  exact (hf.good_pencil hh).mono fun ε hg =>
    reading_per hf hh hg (hf.add (hh.smul (2*ε))) a b hp

lemma shift (hf : Coeff f) (hh : Coeff h) (hm : Muted f) (a b : ℝ) (hp : p.2 ≠ 0) :
    delay2 f h b (flow empty .pos a b p) = delay2 f h a p := by
  rw [delay2,delay2]
  apply add_left_cancel (a := second f h a b p)
  rw [← join hf hh a b (b+2*π) hp rfl, join hf hh a (a+2*π) (b+2*π) hp
      (flow_empty_two_pi .pos a hp), second_per hf hh a b hp]
  · exact add_comm ..
  · rw [(paint hf hh).mute_deriv hm a hp,map_zero]
  · rw [(vanishing hm h b (pack_valid (empty_good.flow_ne .pos a b hp))).fderiv_eq]
    simp

end

/-! ## Chords

On a π-chord with no first order displacement of the endpoint position,
the second delay is the tautological pairing of the second displacement
(with sign). When joining two such chords, the correction term in the
join rule vanishes by verticality of both first displacements. -/

lemma slope_little {f w : ℝ → E} {x y v : E}
    (hd : HasDerivAt w v 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), f t = x + t • w t)
    (hl : (fun t => f t - (x + t^2 • y)) =o[𝓝 (0 : ℝ)] (fun t => t^2)) :
    w 0 = 0 ∧ v = y := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • w t) (𝓝[≠] 0) (𝓝 y) := by
    have h := (hl.tendsto_inv_smul_nhds_zero.add_const y).mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ _ from nhdsWithin_le_nhds)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t hn hz
    change t ≠ 0 at hn
    rw [hz, add_sub_add_left_eq_sub, smul_sub, inv_smul_smul₀ (pow_ne_zero _ hn),
      sub_add_cancel, sq, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hn]
  have h0 : w 0 = 0 := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul ht
    rw [zero_smul] at h
    exact tendsto_nhds_unique (hd.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto (h.congr'
      (eventually_of_mem self_mem_nhdsWithin fun t hn => smul_inv_smul₀ (show t ≠ 0 from hn) _))
  refine ⟨h0, tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.mp hd)
    (ht.congr (fun t => ?_))⟩
  rw [slope_def_module, sub_zero, h0, sub_zero]

section

variable [FlowTheory]

lemma vertical_delay (hP : Paint f h 0) (a b : ℝ) (hp : p.2 ≠ 0)
    (hv : (Z f h a b (pack p) 0).1 = 0) :
    reading empty f a b p = 0 ∧ U f h a b 0 p =
      -tautL (seat a p b) (deriv (Z f h a b (pack p)) 0) := by
  let F := endpoint f h a b (pack p)
  let z := deriv (Z f h a b (pack p)) 0
  have hx := pack_valid hp
  have hy : F 0 = seat a p b := (endpoint_zero ..).trans (liftFlow_pack ..)
  have hn : (F 0).1 ≠ 0 := hy.symm ▸ (seat_valid a hp b).1
  have hdF : HasDerivAt F (deriv F 0) 0 := (hP.diff_endpoint a b hx).hasDerivAt
  have he : (fun t => tautL (F t) (deriv F t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => -action f h a b t p :=
    hP.eventually.mono fun t ht => (ht.flux a b hx).trans (by rw [unpack_pack])
  have hv' : (deriv F 0).1 = 0 := by rwa [hP.deriv_endpoint a b hx]
  constructor
  · have ha := he.self_of_nhds
    simp only [tautL_apply,taut,hv',coframe_zero,dotProduct_zero,action_zero] at ha
    exact neg_eq_zero.mp ha.symm
  · have hd := ((diff_taut hn).hasFDerivAt.comp_hasDerivAt 0 hdF).clm_apply
      (hP.second_endpoint a b hx)
    have hc : HasDerivAt (fun t => tautL (F t) (deriv F t)) (-(2 * U f h a b 0 p)) 0 :=
      (hP.deriv_action a b hp).neg.congr_of_eventuallyEq he
    have ha := hc.unique hd
    change -(2 * U f h a b 0 p) =
      fderiv ℝ tautL (F 0) (deriv F 0) (deriv F 0) + tautL (F 0) ((2 : ℝ) • z) at ha
    rw [fderiv_taut_vertical hn _ hv', zero_add, hy, map_smul,
      smul_eq_mul, ← mul_neg] at ha
    exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ha)

lemma reading_congr {a b : ℝ} (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b, f (foot a p t) = j (foot a p t)) :
    reading empty f a b p = reading empty j a b p := by
  unfold reading
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [record_empty _ _ hp,record_empty _ _ hp,he t ht]

lemma half_chord (hf : Coeff f) (hh : Coeff h) (hp : p.2 ≠ 0)
    {a : ℝ} {y : V 4} (hy : Chord f h a p y) :
    reading empty f a (a+π) p = 0 ∧
    second f h a (a+π) p = p.2 ⬝ᵥ coframe p.1.1 y ∧
    (deriv (endpoint f h a (a+π) (pack p)) 0).1 = 0 := by
  let b := a+π
  obtain ⟨g,k,hg,hk,hgood,he,hl⟩ := hy
  have hP : Paint g k 0 := ⟨hg.of_le (by decide),hk.of_le (by decide),hgood⟩
  rw [← uIcc_of_le (show a ≤ b from le_add_of_nonneg_right Real.pi_pos.le)] at he
  have hag : Agree g f a b p := by
    intro t ht
    rw [data,data,lift_incl,lift_incl]
    exact Prod.ext (he t ht).1 (he t ht).2.1
  let w := Z g k a b (pack p)
  have hx := pack_valid hp
  have dw : HasDerivAt (fun t => (w t).1) (deriv w 0).1 0 :=
    without_expected_type (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt 0
      (hP.cd_Z_slice a b hx).differentiableAt_one.hasDerivAt
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), (flow (pencil g k t) .pos a b p).1.1 =
      -p.1.1 + t • (w t).1 := by
    filter_upwards [hgood] with t ht
    have hz := endpoint_eq ht a (a+π) hx.2
    rw [endpoint, liftFlow_pack, liftFlow_pack, flow_empty_pi _ _ hp] at hz
    exact congrArg Prod.fst hz
  obtain ⟨h0,h2⟩ := slope_little dw hv hl
  obtain ⟨hd1,hd2⟩ := vertical_delay hP a b hp h0
  refine ⟨(reading_congr hp (fun t ht => (he t ht).1)).symm.trans hd1, ?_, ?_⟩
  · rw [← U_second hf hh.toRegular a b hp]
    have eu : U g k a b 0 p = U f h a b 0 p := by
      rw [U,U,pencil_zero,pencil_zero,reading_congr hp (fun t ht => (he t ht).2.2),
        W_congr hP.hf hP.hh hP.hf hf.toRegular hh.toRegular hf.toRegular hp hag hag]
    rw [← eu,hd2,tautL_apply,taut,seat, flow_empty_pi _ a hp]
    have ec := coframe_scale (show p.1.1 ≠ 0 from hx.1) (neg_ne_zero.mpr one_ne_zero) y
    rw [coframe_smul, neg_one_smul, neg_one_smul] at ec
    change -(p.2 ⬝ᵥ coframe (-p.1.1) (deriv w 0).1) = _
    rw [h2, ← dotProduct_neg, ec]
  · rw [(paint hf hh).deriv_endpoint a b hx, ← Z_congr k h hag]
    exact h0

lemma D_pi (hp : p.2 ≠ 0) (a : ℝ) {v : Space} (hv : v.1 = 0) :
    fderiv ℝ (liftFlow empty .pos a (a+π)) (pack p) v = v := by
  suffices ∀ u : V 3, fderiv ℝ (liftFlow empty .pos a (a+π)) (pack p) (0,u) = (0,u) by
    rw [show v = (0,v.2) by rw [← hv]]
    exact this v.2
  intro u
  let P (ξ : V 3) := pack (p.1,ξ)
  let Q (ξ : V 3) := pack (-p.1,ξ)
  have hP : HasTan p.2 u P (0,u) := (HasTan.const _ _ p.1.1).prod (.id _ _)
  have hQ : HasTan p.2 u Q (0,u) := (HasTan.const _ _ (-p.1).1).prod (.id _ _)
  have hd := empty_good.diff_liftFlow .pos a (a+π) (pack_valid hp)
  refine tan_eq (hP.comp (.of_diff hd)) hQ ?_
  filter_upwards [eventually_ne_nhds hp] with ξ hξ
  change liftFlow empty .pos a (a+π) (pack (p.1,ξ)) = _
  rw [liftFlow_pack, flow_empty_pi .pos a (p := (p.1,ξ)) hξ]

lemma vertical_pair (hP : Paint f h 0) (a : ℝ) (hp : p.2 ≠ 0)
    (hd : (deriv (endpoint f h a (a+π) (pack p)) 0).1 = 0)
    {v : Space} (hv : v.1 = 0) :
    fderiv ℝ (action f h a (a+π) 0 ∘ unpack) (pack p) v = 0 := by
  have hx : (endpoint f h a (a+π) (pack p) 0).1 ≠ 0 := pack_fst_ne _
  rw [← hP.pairing a _ (pack_valid hp), pencil_zero, D_pi hp a hv, ← alt_taut hx,
    alt_apply, fderiv_taut_vertical hx _ hv, fderiv_taut_vertical hx _ hd, sub_self]

lemma chord (hf : Coeff f) (hh : Coeff h) (hp : p.2 ≠ 0) {a : ℝ} {y z : V 4}
    (hy : Chord f h a p y) (hz : Chord f h (a+π) (-p.1,p.2) z) :
    delay1 f a p = 0 ∧
    delay2 f h a p = p.2 ⬝ᵥ coframe p.1.1 y + p.2 ⬝ᵥ coframe (-p.1.1) z := by
  let q : Point := (-p.1,p.2)
  have hq : q.2 ≠ 0 := hp
  obtain ⟨e,d,v⟩ := half_chord hf hh hp hy
  obtain ⟨e',d',v'⟩ := half_chord hf hh hq hz
  have hv := vertical_pair (paint hf hh) _ hq v' v
  rw [delay1, delay2, two_mul, ← add_assoc]
  constructor
  · rw [← empty_good.reading_join hf.toRegular.continuous a (a+π) _ hp,
      flow_empty_pi .pos a hp, e, e', add_zero]
  · exact (join hf hh a (a+π) _ hp (flow_empty_pi .pos a hp) hv).trans (congrArg₂ _ d d')

end

/-! ## Scaling the pencil -/

section
variable (f h j k : Metric) (s a b : ℝ)

lemma pencil_smul (ε : ℝ) :
    pencil (s • f) (s^2 • h) ε = pencil f h (s*ε) := by
  funext x
  rw [pencil,pencil, Pi.smul_apply,Pi.smul_apply, smul_smul,smul_smul, mul_comm s ε, mul_pow]

lemma response_smul (p : Point) :
    response (s • f) (s • j) a b p = s^2 * response f j a b p := by
  have e (ε : ℝ) : pencil (s • f) 0 ε = pencil f 0 (s*ε) := by
    rw [← pencil_smul,smul_zero]
  simp only [response, e, reading_smul]
  rw [deriv_const_mul_field, deriv_comp_mul_left s (fun ε => reading (pencil f 0 ε) j a b p),
    mul_zero, smul_eq_mul, ← mul_assoc,sq]

lemma delay2_smul :
    delay2 (s • f) (s^2 • h) a = s^2 • delay2 f h a := by
  funext p
  rw [Pi.smul_apply, delay2,delay2, second,second, reading_smul,response_smul, smul_eq_mul,
    mul_add,mul_div_assoc]

lemma mixed_smul (p : Point) :
    mixed (s • f) (s • j) (s^2 • k) a p = s^2 * mixed f j k a p := by
  rw [mixed,mixed, ← smul_add, delay2_smul, ← smul_zero (s^2), delay2_smul,
    delay2_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_sub,smul_zero]

end

def annulus (r s : ℝ) : Set Space :=
  {x | rad x.1 = 1 ∧ rad x.2 ∈ Icc r s}

lemma annulus_compact (r s : ℝ) : IsCompact (annulus r s) := by
  simpa only [annulus, Icc_self, mem_singleton_iff] using!
    (compact_shell (n := 4) 1 1).prod (compact_shell (n := 3) r s)

variable {r s : ℝ}

lemma annulus_pack (hp : rad p.2 ∈ Icc r s) : pack p ∈ annulus r s :=
  ⟨pack_rad p,hp⟩

lemma phase_ne (hr : 0 < r) (hp : rad p.2 ∈ Icc r s) : p.2 ≠ 0 :=
  rad_pos_iff.mp (hr.trans_le hp.1)

lemma annulus_valid (hr : 0 < r) (hx : x ∈ annulus r s) : x ∈ valid :=
  ⟨rad_eq_zero.not.mp (ne_of_eq_of_ne hx.1 one_ne_zero), rad_pos_iff.mp (hr.trans_le hx.2.1)⟩

/-! ## Probe estimate -/

namespace Probe

def Test (f : Metric) (a : ℝ) (p : Point) (δ : ℝ) : Prop :=
  ∀ u ∈ Icc a (a+2*π), jnorm 1 (lift f) (incl (foot a p u)) ≤ δ

lemma norm_data (f : Metric) (q : ℝ × V 4) : ‖data f q‖ ≤ jnorm 1 (lift f) q :=
  by rw [data, Prod.norm_def]
     exact max_le (norm_le_jnorm 1 (lift f) q) (fderiv_le_jnorm le_rfl)

variable [FlowTheory]

lemma port_shift (a b : ℝ) (hx : x ∈ valid) :
    port empty .pos (a,b,x) = port empty .pos (0,b-a,x) := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [valid_open.mem_nhds hx] with y hy
  rw [liftFlow_eq,liftFlow_eq,flow_empty .pos a b (p := unpack y) hy.2,
    flow_empty .pos 0 _ (p := unpack y) hy.2, sub_zero]

lemma seat_mem (hr : 0 < r) (hp : rad p.2 ∈ Icc r s) (a t : ℝ) :
    seat a p t ∈ annulus r s := by
  rw [seat,flow_empty .pos a t (phase_ne hr hp)]
  exact annulus_pack hp

lemma source_bound (r s : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ {t}, t ∈ Icc (0 : ℝ) (2*π) →
      ∀ {y}, y ∈ annulus r s → ∀ {d : Data}, ‖d‖ ≤ 1 →
      ‖port empty .pos (0,t,y) (kickOf .pos (y,d,0))‖ ≤ C := by
  let K := Icc 0 (2*π) ×ˢ (annulus r s ×ˢ _root_.Metric.closedBall (0 : Data) 1)
  have hk : IsCompact K :=
    isCompact_Icc.prod ((annulus_compact r s).prod (isCompact_closedBall ..))
  let v (q : ℝ × Space × Data) := port empty .pos (0,q.1,q.2.1)
    (kickOf .pos (q.2.1,q.2.2,0))
  have hc : ContinuousOn v K := by
    intro q hq
    have hy := annulus_valid hr hq.2.1
    have hi := contDiffAt_id (𝕜 := ℝ) (n := 1) (x := q)
    have hp := thenCd ((contDiffAt_const (c := (0 : ℝ))).prodMk
      (hi.fst.prodMk hi.snd.fst)) (cd_port_empty .pos (by simp) hy)
    have hd := thenCd (hi.snd.fst.prodMk (hi.snd.snd.prodMk contDiffAt_const))
      (cd_kickOf .pos (by simp) hy.2 q.2.2)
    exact (hp.clm_apply hd).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨C,fun {t} ht {y} hy {d} hd =>
    hC (t,y,d) ⟨ht,hy,mem_closedBall_zero_iff.mpr hd⟩⟩

lemma Z_bound (r s : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ {f : Metric} {p : Point}, rad p.2 ∈ Icc r s →
      ∀ {a}, Test f a p 1 → ∀ {b}, b ∈ Icc a (a+2*π) →
        ‖Z f 0 a b (pack p) 0‖ ≤ C := by
  obtain ⟨B,hB⟩ := source_bound r s hr
  refine ⟨|B| * (2*π),fun {f p} hp {a} hf {b} hb => ?_⟩
  rw [Z_formula]
  have ht : B * |b-a| ≤ |B| * (2*π) := by
    apply mul_le_mul (le_abs_self _) _ (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1),sub_le_iff_le_add']
    exact hb.2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t h => ?_)).trans ht
  rw [uIoc_of_le hb.1] at h
  have hy := seat_mem hr hp a t
  rw [port_shift t b (annulus_valid hr hy)]
  exact hB ⟨sub_nonneg.mpr h.2, by linarith only [h.1, hb.2]⟩ hy
    ((norm_data f _).trans (hf t ⟨h.1.le,h.2.trans hb.2⟩))

lemma normalized_bound (r s : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ {f : Metric}, Coeff f → ∀ {p : Point}, rad p.2 ∈ Icc r s →
      ∀ {a}, Test f a p 1 → |response f f a (a+2*π) p| ≤ C := by
  obtain ⟨D,hD⟩ := Z_bound r s hr
  let K := {ξ : V 3 | rad ξ ∈ Icc r s} ×ˢ (_root_.Metric.closedBall (0 : Mat 4 4) 1 ×ˢ
    (_root_.Metric.closedBall (0 : Data) 1 ×ˢ _root_.Metric.closedBall (0 : Space) D))
  have hk : IsCompact K := (compact_shell ..).prod
    ((isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))
  have hc : ContinuousOn reply K := fun _ hq =>
    (cts_reply (rad_pos_iff.mp (hr.trans_le hq.1.1))).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨C * |2*π|, fun {f} hf {p} hp {a} ht => ?_⟩
  have hn := phase_ne hr hp
  rw [← W_response hf (h := 0) .zero hf.toRegular _ _ hn, W,
    ← Real.norm_eq_abs]
  apply le_trans _ (le_of_eq (congrArg (fun t => C * |t|) (add_sub_cancel_left a _)))
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t h => ?_)
  rw [uIoc_of_le (le_add_of_nonneg_right Real.two_pi_pos.le)] at h
  have ht' : t ∈ Icc a (a+2*π) := ⟨h.1.le,h.2⟩
  rw [signal_formula hf.toRegular .zero hf.toRegular a hn, ← lift_incl f]
  exact hC _ ⟨(seat_mem hr hp a t).2,
    mem_closedBall_zero_iff.mpr ((norm_le_jnorm 1 (lift f) (incl (foot a p t))).trans (ht t ht')),
    mem_closedBall_zero_iff.mpr ((norm_data f (incl (foot a p t))).trans (ht t ht')),
    mem_closedBall_zero_iff.mpr (hD hp ht ht')⟩

theorem bound (r s : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Metric}, Coeff f →
      ∀ (h : Metric) (a : ℝ) (p : Point), rad p.2 ∈ Icc r s →
      ∀ ε : ℝ, Test f a p ε → |delay2 f h a p - delay1 h a p| ≤ C * ε^2 := by
  obtain ⟨C,hC⟩ := normalized_bound r s hr
  refine ⟨max C 1 / 2, by positivity, fun {f} hf h a p hp ε he => ?_⟩
  rw [delay2, second, delay1, add_sub_cancel_left, abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have ht : Tendsto (fun δ => max C 1 * δ^2) (𝓝[>] ε) (𝓝 (max C 1 * ε^2)) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.pow 2)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : ε < δ)
  have h0 : 0 < δ := lt_of_le_of_lt ((jnorm_nonneg ..).trans
    (he a ⟨le_rfl,le_add_of_nonneg_right Real.two_pi_pos.le⟩)) hδ
  have ht : Test (δ⁻¹ • f) a p 1 := by
    intro u hu
    have hj : JetOK 1 (lift f) (incl (foot a p u)) δ :=
      ⟨(hf.cd _ (incl_ne _)).of_le (by decide), (he u hu).trans hδ.le⟩
    have hk := (hj.smul δ⁻¹).2
    rw [abs_of_pos (inv_pos.mpr h0), inv_mul_cancel₀ h0.ne'] at hk
    exact hk
  have hb := (hC (hf.smul δ⁻¹) hp ht).trans (le_max_left C 1)
  have h2 := sq_pos_of_pos h0
  rwa [response_smul, inv_pow, abs_mul, abs_of_pos (inv_pos.mpr h2),
    inv_mul_le_iff₀ h2,mul_comm (δ^2)] at hb

end Probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Delay
