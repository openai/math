module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Energy families

For the Newton construction. Given a family of good orbits depending on θ,
continue it by period using `branch`, then reparametrize by energy.
This file translates to the tests on Newton families.

* `Book`, `Book.Input`, `Book.family`, `Book.Page`
* `Book.Input.wr` for the change of parameter in the rank test
* End of file: reducing the requirements on `family` to checks on the input data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Glide
open Glide.Test (XY)

/-! ## Energy variation -/

def Request.L (o : Request) := shear o.par o.trace

/-- Formula on the half-circle for the derivative of position with respect to energy. -/
def Request.delta (o : Request) (s : Arc) : ℂ :=
  let x := o.trace s
  (x.v / x.m) • x.n + (s * o.L - lag o.par o.trace s) • (I*x.n)

def launch (x : Track) := pair (x start).z

def charge (v : XY → ℝ) (x : Track) := (x start).m / 2 + v (launch x)

def launchL : Track →L[ℝ] XY := pair.comp (Phase.zL.comp (evAt start))

lemma variation {a : ℝ} {w : World} {l : ℝ → ℝ} {d : ℝ} {X : ℝ → Track}
    {y : Track} {v : XY → ℝ}
    (hg : ∀ᶠ t in 𝓝 a, Good (w,l t) (X t))
    (hl : HasDerivAt l d a) (hx : HasDerivAt X y a) (hv : Faithful w v) :
    ∃ e, HasDerivAt (fun t => charge v (X t)) e a ∧
      d = shear (w,l a) (X a) * e ∧
      (e = 1 → ∀ s, (y s).z = Request.delta ((w,l a),X a) s ∧
        dot (X a s).n (y s).z = (X a s).v) := by
  have ho := hg.self_of_nhds
  have hc := (ho.ok start).clear
  have j := (response_of_solution hg hl hx).jacobi ho.ok
  have hd := j.period ho
  refine ⟨_, ?_, hd, fun he s => ?_⟩
  · have hu := (hx.ntan.map launchL).bind (hv.diff hc).hasFDerivAt
    have hn := (hx.ntan.map (evAt start)).n
    have hm := ((hn.dot hn).deriv.div_const 2)
    refine (hm.add hu.deriv).congr_deriv ?_
    rw [dot_comm]
    change (dot (X a start).n (y start).n + dot (X a start).n (y start).n) / 2
      + fderiv ℝ v (pair (X a start).z) (pair (y start).z) = _
    rw [hv.eval hc, unpair_pair]
    unfold dEnergy Param.g Param.world
    rarith
  · have ha := (j.normal ho he s).1
    have hb := j.longitudinal ho he s
    rw [he,mul_one] at hd
    rw [mul_one] at ha
    rw [mul_one, hd] at hb
    exact ⟨by rw [(X a s).resolve (ho.ok s).m.ne' (y s).z, ha, hb]; rfl, ha⟩

/-! ## Input: an analytic family with potential -/

structure Book where
  base : XY → Request
  V : XY → XY → ℝ

namespace Book

def E (b : Book) (θ : XY) : ℝ := (b.base θ).energy (b.V θ)

-- Only need joint analyticity of the potential at the launch point.

structure Input (b : Book) (θ : XY) : Prop where
  base_cd : ContDiffAt ℝ ω b.base θ
  pot_cd : ContDiffAt ℝ ω (Function.uncurry b.V) (θ,launch (b.base θ).trace)
  data : ∀ᶠ a in 𝓝 θ, (b.base a).Active ∧ Faithful (b.base a).world (b.V a)

def atPeriod (b : Book) (θ : XY) (l : ℝ) : Request :=
  let p := ((b.base θ).world, l)
  (p, branch p (b.base θ).trace)

def height (b : Book) (p : XY × ℝ) : ℝ :=
  (b.atPeriod p.1 p.2).energy (b.V p.1)

def length (b : Book) (θ : XY) (e : ℝ) : ℝ :=
  solve b.height (θ,e) (b.base θ).ell

def atEnergy (b : Book) (θ : XY) (e : ℝ) : Request :=
  b.atPeriod θ (b.length θ e)

def family (b : Book) : Test.Family :=
  ⟨b.E, fun θ e => (b.atEnergy θ e).loop⟩

variable {b : Book} {θ : XY}

namespace Input

variable (h : Input b θ)
include h

lemma active : (b.base θ).Active := h.data.self_of_nhds.1

lemma faithful : Faithful (b.base θ).world (b.V θ) := h.data.self_of_nhds.2

lemma period_self : b.atPeriod θ (b.base θ).ell = b.base θ :=
  Prod.ext rfl h.active.solution.self

lemma eventually : ∀ᶠ a in 𝓝 θ, Input b a := by
  have hc : ContinuousAt (fun a => (a,launch (b.base a).trace)) θ :=
    (contDiffAt_id.prodMk (h.base_cd.snd.nmap launchL)).continuousAt
  filter_upwards [
    h.base_cd.eventually (by simp),
    hc.eventually (h.pot_cd.eventually (by simp)), h.data.eventually_nhds
  ] with _ h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma energy_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → XY} {x : E → Request} {u : E}
    (hp : ContDiffAt ℝ ω p u) (hx : ContDiffAt ℝ ω x u)
    (pe : p u = θ) (xe : x u = b.base θ) :
    ContDiffAt ℝ ω (fun t => (x t).energy (b.V (p t))) u := by
  have hv := h.pot_cd.ncomp (f := fun t => (p t,launch (x t).trace))
    (hp.prodMk (hx.snd.nmap launchL)) (by rw [pe,xe])
  exact (((Traces.mk hx.snd).m.at_time start).div_const _).add hv

lemma E_cd : ContDiffAt ℝ ω b.E θ :=
  h.energy_cd contDiffAt_id h.base_cd rfl rfl

private def req (b : Book) (p : XY × ℝ) : Request :=
  (((b.base p.1).world, p.2), (b.base p.1).trace)

private lemma req_cd : ContDiffAt ℝ ω (req b) (θ,(b.base θ).ell) := by
  have hf : ContDiffAt ℝ ω (fun p : XY × ℝ => b.base p.1) (θ,(b.base θ).ell) :=
    h.base_cd.ncomp (f := Prod.fst) contDiffAt_fst rfl
  exact (hf.fst.fst.prodMk contDiffAt_snd).prodMk hf.snd

lemma period_cd : ContDiffAt ℝ ω (Function.uncurry b.atPeriod) (θ,(b.base θ).ell) :=
  h.req_cd.fst.prodMk (h.active.solution.branch_cd.ncomp h.req_cd rfl)

lemma height_cd : ContDiffAt ℝ ω b.height (θ,(b.base θ).ell) :=
  h.energy_cd contDiffAt_fst h.period_cd rfl h.period_self

lemma period_active : ∀ᶠ p in 𝓝 (θ,(b.base θ).ell), (b.atPeriod p.1 p.2).Active :=
  (h.req_cd.continuousAt.eventually h.active.solution.continuation).mono fun _ hp => ⟨hp⟩

lemma height_pivot : Pivot b.height θ (b.base θ).ell (b.E θ) := by
  refine ⟨congrArg (fun o : Request => o.energy (b.V θ)) h.period_self,
    h.height_cd.of_le le_top, ?_⟩
  let r := (b.base θ).ell
  have hg := ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.period_active)
  have hc := h.period_cd.ncomp (f := fun l => (θ,l))
    (x := r) (contDiffAt_const.prodMk contDiffAt_id) rfl
  obtain ⟨e, hd, he, _⟩ := variation (hg.mono fun _ h' => h'.solution)
    (hasDerivAt_id r) (hc.snd.differentiableAt (by simp)).hasDerivAt h.faithful
  change HasDerivAt (fun l => b.height (θ,l)) e r at hd
  have hn := right_ne_zero_of_mul (he.symm.trans_ne one_ne_zero)
  rw [hd.hasFDerivAt.fderiv]
  exact ⟨fun _ _ => mul_right_cancel₀ hn, fun y => ⟨y/e, div_mul_cancel₀ _ hn⟩⟩

lemma length_self : b.length θ (b.E θ) = (b.base θ).ell :=
  h.height_pivot.solve_self

lemma energy_self : b.atEnergy θ (b.E θ) = b.base θ := by
  rw [atEnergy,h.length_self,h.period_self]

lemma mid : b.family.mid θ = (b.base θ).loop :=
  congrArg Request.loop h.energy_self

private def query (b : Book) (p : XY × ℝ) := (p, (b.base p.1).ell)

private lemma query_cd : ContDiffAt ℝ ω (query b) (θ,b.E θ) :=
  contDiffAt_id.prodMk ((h.base_cd.ncomp (f := Prod.fst) contDiffAt_fst rfl).fst.snd)

lemma length_cd : ContDiffAt ℝ ω (Function.uncurry b.length) (θ,b.E θ) :=
  (h.height_pivot.solve_cd h.height_cd).ncomp h.query_cd rfl

lemma state_cd : ContDiffAt ℝ ω (Function.uncurry b.atEnergy) (θ,b.E θ) :=
  h.period_cd.ncomp (f := fun x : XY × ℝ => (x.1,b.length x.1 x.2))
    (contDiffAt_fst.prodMk h.length_cd) (Prod.ext rfl h.length_self)

lemma state_valid : ∀ᶠ p in 𝓝 (θ,b.E θ),
    (b.atEnergy p.1 p.2).Active ∧ (b.atEnergy p.1 p.2).energy (b.V p.1) = p.2 := by
  have ht := continuousAt_fst.tendsto.prodMk_nhds h.length_cd.continuousAt
  dsimp only [Function.uncurry] at ht
  rw [h.length_self] at ht
  exact (ht.eventually h.period_active).and (h.query_cd.continuousAt.eventually h.height_pivot.right)

end Input

structure Page (b : Book) (θ : XY) (e : ℝ) : Prop where
  faithful : Faithful (b.base θ).world (b.V θ)
  cd : ContDiffAt ℝ ω (Function.uncurry b.atEnergy) (θ,e)
  germ : ∀ᶠ t in 𝓝 e, (b.atEnergy θ t).Active ∧
      (b.atEnergy θ t).energy (b.V θ) = t

lemma Input.pages (h : Input b θ) :
    ∀ᶠ p in 𝓝 (θ,b.E θ), Page b p.1 p.2 := by
  filter_upwards [continuousAt_fst.eventually h.data, h.state_cd.eventually (by simp),
    h.state_valid.eventually_nhds] with p hv hc hg
  exact ⟨hv.2, hc, ((tendsto_const_nhds (x := p.1)).prodMk_nhds tendsto_id).eventually hg⟩

lemma Input.page (h : Input b θ) : Page b θ (b.E θ) :=
  h.pages.self_of_nhds

namespace Page

variable {e : ℝ} (p : Page b θ e)
include p

lemma active : (b.atEnergy θ e).Active :=
  p.germ.self_of_nhds.1

lemma solves : (b.family.path θ e).Solves (b.V θ) e := by
  have hs := p.active.solves p.faithful
  rw [p.germ.self_of_nhds.2] at hs
  exact hs

lemma ell_cd :
    ContDiffAt ℝ ∞ (fun x : XY × ℝ => (b.family.path x.1 x.2).ℓ) (θ,e) :=
  p.cd.fst.snd.of_le le_top

lemma runs_cd (s : ℝ) :
    ContDiffAt ℝ ∞
      (fun y : (XY × ℝ) × ℝ => (b.family.path y.1.1 y.1.2).z y.2) ((θ,e),s) ∧
    ContDiffAt ℝ ∞
      (fun y : (XY × ℝ) × ℝ => (b.family.path y.1.1 y.1.2).w y.2) ((θ,e),s) ∧
    ContDiffAt ℝ ∞
      (fun y : (XY × ℝ) × ℝ => (b.family.path y.1.1 y.1.2).ρ y.2) ((θ,e),s) := by
  have hc : ContDiffAt ℝ ∞
      (fun y : (XY × ℝ) × ℝ => (b.atEnergy y.1.1 y.1.2, y.2)) ((θ,e),s) :=
    ((p.cd.of_le le_top).ncomp (f := Prod.fst) contDiffAt_fst rfl).prodMk contDiffAt_snd
  have hx := (p.active.trajectory_cd s).ncomp hc rfl
  have hz := (hx.nmap Phase.zL).nmap pair
  have hw := ((contDiffAt_const (c := I)).mul (hx.nmap Phase.nL)).nmap pair
  have hr := (p.active.ρ_cd s).ncomp hc rfl
  exact ⟨hz,hw,hr⟩

lemma dz_deriv (s : ℝ) :
    HasDerivAt (fun t => (b.family.path θ t).z s) (b.family.dz θ e s) e :=
  (((p.runs_cd s).1.ncomp (f := fun t => ((θ,t),s)) (x := e)
    ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
    rfl).differentiableAt (by simp)).hasDerivAt

end Page

def stepZ (b : Book) (θ : XY) (e s : ℝ) := unpair (b.family.dz θ e s)

namespace Page

variable {e : ℝ} (p : Page b θ e)
include p

lemma stepZ_deriv (s : ℝ) :
    HasDerivAt (fun t => ((b.atEnergy θ t).X s).z) (b.stepZ θ e s) e :=
  ((p.dz_deriv s).ntan.map unpair).deriv

lemma stepZ_per : Function.Periodic (b.stepZ θ e) (2*π) := by
  intro s
  refine (p.stepZ_deriv _).unique ((p.stepZ_deriv s).congr_of_eventuallyEq ?_)
  exact p.germ.mono fun _ h => congrArg Phase.z (h.1.per s)

lemma stepZ_neg (s : ℝ) : b.stepZ θ e (-s) = conj (b.stepZ θ e s) := by
  refine (p.stepZ_deriv _).unique
    ((p.stepZ_deriv s).ntan.conjg.deriv.congr_of_eventuallyEq ?_)
  exact p.germ.mono fun _ h => congrArg Phase.z (h.1.reflected s)

lemma stepZ_flip (s : ℝ) : b.stepZ θ e (2*π-s) = conj (b.stepZ θ e s) := by
  rw [sub_eq_add_neg, add_comm, p.stepZ_per, p.stepZ_neg]

lemma response :
    HasDerivAt (b.length θ) (b.atEnergy θ e).L e ∧
    ∀ s : Arc, b.stepZ θ e s = (b.atEnergy θ e).delta s ∧
      dot ((b.atEnergy θ e).X s).n (b.stepZ θ e s) = ((b.atEnergy θ e).X s).v := by
  let X (t : ℝ) := (b.atEnergy θ t).trace
  have hc := p.cd.ncomp (f := fun t => (θ,t)) (x := e)
    (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hx : HasDerivAt X (deriv X e) e :=
    (hc.snd.differentiableAt (by simp)).hasDerivAt
  have hl : HasDerivAt (b.length θ) (deriv (b.length θ) e) e :=
    (hc.fst.snd.differentiableAt (by simp)).hasDerivAt
  obtain ⟨d,hd,he,h⟩ := variation
    (p.germ.mono fun _ h => h.1.solution) hl hx p.faithful
  have hd1 : d = 1 :=
    hd.unique ((hasDerivAt_id e).congr_of_eventuallyEq (p.germ.mono fun _ h => h.2))
  rw [hd1,mul_one] at he
  refine ⟨hl.congr_deriv he, fun s => ?_⟩
  have hz : b.stepZ θ e s = (deriv X e s).z :=
    (p.stepZ_deriv _).unique
      (((hx.ntan.map (evAt s)).z.deriv).congr_of_eventuallyEq
        (p.germ.mono fun _ h => congrArg Phase.z (h.1.half_eq s)))
  rw [hz, p.active.half_eq]
  exact h hd1 s

lemma normal (s : ℝ) :
    dot ((b.atEnergy θ e).X s).n (b.stepZ θ e s) = ((b.atEnergy θ e).X s).v := by
  revert s
  apply unfold_half
  · exact fun s => (p.response.2 s).2
  · intro s h
    rw [p.active.reflected, p.stepZ_neg]
    exact (dot_conj ..).trans h
  · intro s h
    rw [p.active.flipped, p.stepZ_flip]
    exact (dot_conj ..).trans h

lemma model :
    b.family.model b.V θ e = (b.atEnergy θ e).model := by
  let o := b.atEnergy θ e
  have hx : (fun s => dotProduct (b.family.dz θ e s) (o.loop.normal s)) = o.ξ := by
    funext s
    rw [← pair_unpair (b.family.dz θ e s), Request.normal_dot]
    exact congrArg (· / o.M s) (p.normal s)
  have ho : o.Active := p.active
  change J.Model.mk o.loop.A (o.loop.B (b.V θ)) (o.loop.C (b.V θ))
    o.ρ (fun s => dotProduct (b.family.dz θ e s) (o.loop.normal s)) = _
  rw [Request.loop_A, ho.loop_B p.faithful, ho.loop_C p.faithful, hx]
  rfl

lemma phi :
    b.family.phi b.V θ e = periodPitch (b.base θ) (b.length θ e) := by
  rw [Test.Family.phi, p.model]
  exact p.active.phi

omit p in
private lemma area_term (x : XY) (l : ℝ) (n : ℂ) :
    x 0 * (l • pair (I*n)) 1 - x 1 * (l • pair (I*n)) 0 = l * dot n (unpair x) := by
  change x 0 * (l * (I*n).im) - x 1 * (l * (I*n).re) =
    l * (n.re * x 0 + n.im * x 1)
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  rarith

lemma area :
    b.family.areaD θ e = periodArea (b.base θ) (b.length θ e) * deriv (b.length θ) e := by
  rw [p.response.1.deriv]
  let o := b.atEnergy θ e
  have ho : o.Active := p.active
  have ht (s : ℝ) :
      b.family.dz θ e s 0 * deriv (b.family.path θ e).z s 1 -
      b.family.dz θ e s 1 * deriv (b.family.path θ e).z s 0 = o.ell * (o.X s).v := by
    rw [(show (b.family.path θ e).z = o.loop.z by rfl), (ho.z_deriv s).deriv]
    exact (area_term _ _ (o.X s).n).trans (congrArg (o.ell * ·) (p.normal s))
  change b.family.areaD θ e = o.ell * vavgL o.trace / o.L * o.L
  rw [Test.Family.areaD, funext ht, intervalIntegral.integral_const_mul, mul_div_assoc, ho.vavg]
  exact (div_mul_cancel₀ _ ho.solution.shear_ne).symm

end Page
end Book

/-! ## Wronskian change of parameter -/

private def columns (f g l : ℝ → ℝ) (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![iteratedDeriv (i.val+1) f e, iteratedDeriv (i.val+1) l e,
                        iteratedDeriv i.val g e]

private lemma columns_det {f g l : ℝ → ℝ} {e a b c d x y z t u v w : ℝ}
    (hf : D3 e f a b c d) (hg : D2 e g x y z) (hl : D3 e l t u v w) :
    (columns f g l e).det * deriv f e =
      (b*v*z - b*y*w - u*c*z + u*y*d + x*c*w - x*v*d) * b := by
  rw [Matrix.det_fin_three]
  have e0 : columns f g l e 0 = ![b,u,x] := by
    change ![iteratedDeriv 1 f e, iteratedDeriv 1 l e, iteratedDeriv 0 g e] = _
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hf.next.value, hl.next.value, hg.value]
  have e1 : columns f g l e 1 = ![c,v,y] := by
    change ![iteratedDeriv 2 f e, iteratedDeriv 2 l e, iteratedDeriv 1 g e] = _
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hf.next.next.value, hl.next.next.value, hg.next.value]
  have e2 : columns f g l e 2 = ![d,w,z] := by
    change ![iteratedDeriv 3 f e, iteratedDeriv 3 l e, iteratedDeriv 2 g e] = _
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hf.next.next.deriv.deriv, hl.next.next.deriv.deriv, hg.next.deriv.deriv]
  rw [e0,e1,e2,hf.next.value]
  rfl

private lemma change_parameter {p q f g l : ℝ → ℝ} {e t u : ℝ}
    (hp : ContDiffAt ℝ ω p t) (hq : ContDiffAt ℝ ω q t) (hl : ContDiffAt ℝ ω l e)
    (h : Tan e l t u)
    (he : ∀ᶠ s in 𝓝 e, f s = p (l s) ∧ g s = q (l s) * deriv l s) :
    (columns f g l e).det * deriv f e = wr p q t * u ^ 7 := by
  have l3 := (d3_cd hl).as_eq h.value h.deriv.deriv rfl rfl
  rw [columns_det (((d3_cd hp).on l3).congr (he.mono fun _ h => h.1.symm))
      ((((d2_cd hq).on l3.lower).mul l3.next).congr (he.mono fun _ h => h.2.symm)) l3,
    wr]
  rarith

def mark (o : Request) : ℝ := test o * o.L ^ 7

lemma Request.Active.mark_cd {o : Request} (h : o.Active) : ContDiffAt ℝ ω mark o :=
  h.solution.test_cd.mul (h.solution.ok.shear_cd.pow 7)

lemma Book.Input.wr {b : Book} {θ : XY} (h : b.Input θ) :
    b.family.wr b.V θ = mark (b.base θ) := by
  let e := b.E θ
  let o := b.base θ
  have hc := h.period_cd.ncomp (f := fun t => (θ,t)) (x := o.ell)
    (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hp : ContDiffAt ℝ ω (periodPitch o) o.ell :=
    h.active.solution.ok.pitch_cd.ncomp hc.snd (congrArg Request.trace h.period_self)
  have hq : ContDiffAt ℝ ω (periodArea o) o.ell :=
    h.active.solution.toReady.area_cd.ncomp hc h.period_self
  have hl := h.length_cd.ncomp (f := fun t => (θ,t)) (x := e)
    (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hd : Tan e (b.length θ) o.ell o.L :=
    ⟨h.length_self,h.page.response.1.congr_deriv (congrArg Request.L h.energy_self)⟩
  exact change_parameter (f := b.family.phi b.V θ) (g := b.family.areaD θ) hp hq hl hd
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.pages).mono
      (fun _ p => ⟨p.phi,p.area⟩))

/-! ## Completing the tests

After the input, the remaining checks separate into:
* shapes of the central orbits
* placement inside boxes
* for private: proximity also in force; rank
* for main: crossing conditions (including transversality); higher rank

The potential no longer enters.
-/

structure Shape (o : Request) : Prop where
  ell : |o.ell - 1| < Test.tol
  z (s) : ‖(o.X s).z - cis s‖ < Test.tol
  n (s) : ‖(o.X s).n - cis s‖ < Test.tol
  delta (s) : ‖o.delta s - cis s‖ < Test.tol
  jcond : o.model.JCond
  half : Test.Torque.Good o.model (π/2)
  other : Test.Torque.Good o.model (3*π/2)

lemma cis_neg (s : ℝ) : cis (-s) = conj (cis s) := by
  apply Complex.ext <;> simp [cis]

lemma cis_periodic : Function.Periodic cis (2*π) := by
  intro s
  simp [cis]

lemma cis_flip (s : ℝ) : cis (2*π-s) = conj (cis s) := by
  rw [sub_eq_add_neg, add_comm, cis_periodic, cis_neg]

lemma tangent_pair (s : ℝ) : Test.tangent s = pair (I*cis s) := by
  funext i
  fin_cases i
  · change -_ = (I*cis s).re; simp [cis]
  · change Real.cos s = (I*cis s).im
    simp [cis]

lemma pair_le (z : ℂ) : ‖pair z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

lemma pair_gap {z w : ℂ} {r : ℝ} (h : ‖z-w‖ < r) :
    ‖pair z - pair w‖ < r := by
  rw [← map_sub]
  exact (pair_le _).trans_lt h

def Request.bends (o : Request) : XY := ![o.B 0, o.B π]

namespace Book.Input

variable {b : Book}

lemma bends {θ : XY} (h : Input b θ) :
    b.family.bends b.V θ = (b.base θ).bends := by
  rw [Test.Family.bends, h.mid, h.active.loop_B h.faithful]
  rfl

variable (h : Input b 0)
include h

lemma runs (hs : Shape (b.base 0)) {box : Set XY}
    (hi : ∀ s, pair ((b.base 0).X s).z ∈ box) : b.family.Runs b.V box := by
  have hm : b.family.model b.V 0 (b.family.E 0) = (b.base 0).model :=
    h.page.model.trans (congrArg Request.model h.energy_self)
  constructor
  · exact h.eventually.mono fun _ h => h.E_cd.of_le le_top
  · exact h.pages.mono fun _ p => ⟨p.solves,p.ell_cd,p.runs_cd⟩
  · rw [h.mid]; exact hi
  · rw [h.mid]; exact hs.ell
  · intro s
    rw [h.mid]
    exact pair_gap (z := ((b.base 0).X s).z) (w := cis s) (hs.z s)
  · intro s
    rw [h.mid, tangent_pair]
    refine pair_gap (z := I * ((b.base 0).X s).n) ?_
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact hs.n s
  · have hdz : ∀ s, ‖b.stepZ 0 (b.E 0) s - cis s‖ < Test.tol := by
      apply unfold_half
      · intro s
        rw [(h.page.response.2 s).1, h.energy_self]
        exact hs.delta s
      · intro s hu
        rwa [h.page.stepZ_neg, cis_neg, ← map_sub, Complex.norm_conj]
      · intro s hu
        rwa [h.page.stepZ_flip, cis_flip, ← map_sub, Complex.norm_conj]
    intro s
    rw [← pair_unpair (b.family.dz _ _ _)]
    exact pair_gap (z := b.stepZ 0 (b.E 0) s) (w := cis s) (hdz s)
  · rw [h.mid]; exact h.active.pivot h.faithful
  · rw [hm]; exact hs.jcond
  · rw [hm]; exact hs.half
  · rw [hm]; exact hs.other

lemma private_test (hc : ∀ s, ‖(b.base 0).g s - cis s‖ < Test.tol)
    (hr : test (b.base 0) ≠ 0) : b.family.Private b.V := by
  constructor
  · intro s
    rw [h.mid, h.active.loop_grad h.faithful]
    exact pair_gap (z := (b.base 0).g s) (w := cis s) (hc s)
  · rw [h.wr]
    exact mul_ne_zero hr (pow_ne_zero _ h.active.solution.shear_ne)

lemma main_test {order : ℕ}
    (hz : (b.base 0).bends = 0)
    (ht : Function.Injective (fderiv ℝ (fun a => (b.base a).bends) 0))
    (hs : ∀ s, 0 < s → s ≤ 0.2 → 0 < ((b.base 0).X s).n.im)
    (hf : iteratedDeriv 4 (fun s => ((b.base 0).X s).z.re) 0 < 0)
    (hr : ∃ u : XY, iteratedDeriv order (fun t : ℝ => mark (b.base (t • u))) 0 ≠ 0) :
    b.family.Main b.V order := by
  constructor
  · exact h.bends.trans hz
  · have he : b.family.bends b.V =ᶠ[𝓝 0] fun a => (b.base a).bends :=
      h.eventually.mono fun _ h => h.bends
    rwa [he.fderiv_eq]
  · intro s hs₁ hs₂
    rw [h.mid]
    change (I*_).re < 0
    simpa using hs s hs₁ hs₂
  · rw [h.mid]; exact hf
  · obtain ⟨u,hu⟩ := hr
    have hc : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      rw [show (0:XY) = (0:ℝ) • u from (zero_smul ..).symm]
      exact tendsto_id.smul tendsto_const_nhds
    have he : (fun t : ℝ => b.family.wr b.V (t • u)) =ᶠ[𝓝 0] fun t => mark (b.base (t • u)) :=
      (hc.eventually h.eventually).mono fun _ h => h.wr
    exact ⟨u,(he.iteratedDeriv_eq _).trans_ne hu⟩

end Book.Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
