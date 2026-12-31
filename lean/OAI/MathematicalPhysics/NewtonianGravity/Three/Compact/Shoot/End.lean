module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Survey
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot.Point
import OAI.MathematicalPhysics.NewtonianGravity.Three.Form
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.NewtonianGravity.Three.Prony.Algebra

/-!
# From the shooting estimates to analytic slots

Here we derive the analytic estimates and uniform pointwise properties
of the slots. We pass from `Tiny` probes to slot tests using the gap
between the working power scale T=L^v of the tracks, and the target L^u.

In particular we need an analytic estimate with cubic gain in the physical
specialization. To get it, fix λ ≠ 0 and turn on U and δ together along
a ray. Compare with a second ray: the unperturbed slot (same U and zero
δ). This difference vanishes through second order:

* At U=0 we have dG=0 as a germ **in the box variables**
  (the derivative in all variables vanishes on each such box slice).
  So the box derivative itself is stationary there as well,
  by symmetry of mixed partials.
* Symplectic insertion expresses the δ derivative of F by applying
  the box derivative of F to the field vector of dG; hence at U=0
  this δ derivative and its first variations in (U,δ) vanish. In
  differentiating along a field ray the source section form is constant.
* Now use the two rays whose directions differ by a δ increment;
  contract the Hessian with the sum and difference directions.

Take ray parameter of order one to give field size T^-4000. The vanishing
then gives the required analytic estimate at U and δ of order 1/L.

We also derive an analytic bound on the extreme harmonic.
Instead of estimating derivatives of the triple moments
directly, extract the harmonic from analytic slots over a fixed auxiliary
environment:

* There is a section of the map from unperturbed slot arguments to
  triple locations, with controlled environment and **nonzero**
  external moments. Take the external sites on a ray.
* Use it as an analytic test at triple locations in the slot's required
  domain; evaluate G with also a small horizontal U. The shooting estimates
  control this joint germ.
* Take Wirtinger derivatives in U, trading powers of the working scale T,
  to extract the harmonic, with plenty of room for the desired bounds.

Finally `conclude` assembles `Perturb`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot

open Triple Two Final Filter Symp
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim}

open ContinuousLinearMap

section Rates

section Cubic

/-! ## Analytic lemma -/

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def ray (x w : E) (r : ℝ) := x + r • w

private theorem origin (x w : E) : ray x w 0 = x := by
  rw [ray, zero_smul, add_zero]

private theorem dx_ray (x w : E) (r : ℝ) : Dx r 1 (ray x w) w :=
  (((Dx.id r 1).smul_const w).const_add x).congr (one_smul ℝ w)

private theorem tendsto_ray (x w : E) : Tendsto (ray x w) (𝓝 0) (𝓝 x) :=
  by simpa only [origin] using (dx_ray x w 0).diff.continuousAt.tendsto

private abbrev Hess (f : E → B) (x : E) := fderiv ℝ (fderiv ℝ f) x

variable {x : E} {f : E → B}

private theorem hess_symm [CompleteSpace B] (hf : AnalyticAt ℝ f x) (u v : E) :
    Hess f x u v = Hess f x v u :=
  hf.contDiffAt.isSymmSndFDerivAt_of_omega u v

private theorem dx_gradient [CompleteSpace B] (hf : AnalyticAt ℝ f x) (w v : E) :
    Dx 0 1 (fun r => fderiv ℝ f (ray x w r) v) (Hess f x w v) := by
  refine (((dx_ray x w 0).via hf.fderiv (origin x w)).clm_apply (Dx.const _ _ v)).congr ?_
  rw [ContinuousLinearMap.map_zero, add_zero]

private theorem cubic_of_mixed [CompleteSpace B] (hf : AnalyticAt ℝ f x)
    {u v δ : E} {h : ℝ} (hu : u - v = h • δ)
    (mix : fderiv ℝ f x δ = 0 ∧ Hess f x (u + v) δ = 0)
    {g : ℝ → B} (he : g =ᶠ[𝓝 0] fun r => f (ray x u r) - f (ray x v r)) :
    ∀ j < 3, iteratedDeriv j g 0 = 0 := by
  have d (w : E) : ∀ᶠ r in 𝓝 0,
      HasDerivAt (fun s => f (ray x w s)) (fderiv ℝ f (ray x w r) w) r :=
    ((tendsto_ray x w).eventually hf.eventually_analyticAt).mono fun r hr =>
      ((dx_ray x w r).via hr rfl).hasDerivAt
  have de : deriv g =ᶠ[𝓝 0] fun r => fderiv ℝ f (ray x u r) u - fderiv ℝ f (ray x v r) v :=
    he.deriv.trans (((d u).and (d v)).mono fun _ hr => (hr.1.sub hr.2).deriv)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · rw [iteratedDeriv_zero, he.self_of_nhds]
    dsimp only
    rw [origin, origin, sub_self]
  · rw [iteratedDeriv_one, de.self_of_nhds]
    dsimp only
    rw [origin, origin,
      ← ContinuousLinearMap.map_sub, hu, ContinuousLinearMap.map_smul, mix.1, smul_zero]
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      (((dx_gradient hf u u).sub (dx_gradient hf v v)).congr_of_eventuallyEq de).hasDerivAt.deriv]
    have e : Hess f x (u + v) (u - v) = 0 := by
      rw [hu, ContinuousLinearMap.map_smul, mix.2, smul_zero]
    rwa [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_add, add_apply, add_apply,
      hess_symm hf v u, add_comm _ (Hess f x u v), add_sub_add_left_eq_sub] at e

-- Send a covector on the argument space to its Hamiltonian vector
-- along the box (using the fixed source form).
private def fieldVec (Ω : Bil B) (i : B →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  i.comp (Ω.inverse.comp ((compL ℝ B E ℝ).flip i))

private theorem insert [FiniteDimensional ℝ B] {Ω σ : Bil B} (hs : IsSymp Ω)
    {i : B →L[ℝ] E} {L : E →L[ℝ] B} {p : E →L[ℝ] ℝ} {δ : E}
    (hp : ∀ u v, σ (L (i u)) (L (i v)) = Ω u v)
    (hv : ∀ v, σ (L δ) (L (i v)) = p (i v)) :
    L δ = L (fieldVec Ω i p) := by
  have hp' : Preserves Ω σ (L.comp i) := hp
  obtain ⟨w, hw⟩ := (hp'.isInvertible hs).bijective.2 (L δ)
  change L (i w) = _ at hw
  have e : Ω.inverse (p.comp i) = w := by
    refine hs.inverse_eq_iff.mpr (ContinuousLinearMap.ext fun v => ?_)
    rw [← hp, hw]
    exact hv v
  change L δ = L (i (Ω.inverse (p.comp i)))
  rw [e, hw]

private theorem fieldVec_zero {i : B →L[ℝ] E} {p : E →L[ℝ] ℝ}
    (Ω : Bil B) (hp : ∀ v, p (i v) = 0) : fieldVec Ω i p = 0 := by
  have h : p.comp i = 0 := ContinuousLinearMap.ext hp
  change i (Ω.inverse (p.comp i)) = 0
  rw [h, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

private theorem mixed [CompleteSpace B] (hf : AnalyticAt ℝ f x)
    {g : E → ℝ} (hg : AnalyticAt ℝ g x)
    {i : B →L[ℝ] E} {Ω : Bil B} {w δ : E}
    (hz : ∀ v, ∀ᶠ r in 𝓝 0, fderiv ℝ g (ray x (i v) r) = 0)
    (hi : ∀ᶠ r in 𝓝 0,
      fderiv ℝ f (ray x w r) δ =
        fderiv ℝ f (ray x w r) (fieldVec Ω i (fderiv ℝ g (ray x w r)))) :
    fderiv ℝ f x δ = 0 ∧ Hess f x w δ = 0 := by
  let K := fieldVec Ω i
  have hz' := (hz 0).self_of_nhds
  rw [origin] at hz'
  constructor
  · have e := hi.self_of_nhds
    rwa [origin, hz', ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero] at e
  · have hzg : K (Hess g x w) = 0 := by
      refine fieldVec_zero _ ?_
      intro v
      have d := ((dx_ray x (i v) 0).via hg.fderiv (origin x (i v))).congr_of_eventuallyEq
        (EventuallyEq.symm (hz v))
      have e : Hess g x (i v) = 0 := d.eq.symm.trans (Dx.const _ _ _).eq
      rw [hess_symm hg, e, zero_apply]
    have dv := dx_ray x w 0
    have du := ((dv.via hg.fderiv (origin x w)).clm_comp K).congr hzg
    have d := ((dv.via hf.fderiv (origin x w)).clm_apply du).congr_of_eventuallyEq hi
    rw [← (dx_gradient hf w δ).eq, d.eq, origin, hz']
    simp only [ContinuousLinearMap.map_zero, add_zero]

/-! ## Nondegeneracy of the section form -/

private theorem rankTwo {Ω : Bil (E × B)} {A : Bil E} {C : Bil B}
    (hA : IsSymp A) (hC : IsSymp C) (α : E → ℝ) (β : B → ℝ)
    (hα : α 0 = 0) (hβ : β 0 = 0)
    (hp : ∀ u v, Ω u v = A u.1 v.1 + C u.2 v.2 -
      (α u.1 * β v.2 - α v.1 * β u.2)) : IsSymp Ω := by
  have hs : IsSkew Ω :=
    isSkew_of_self fun u => by rw [hp, hA.self, hC.self, add_zero, sub_self, sub_self]
  refine hs.isSymp fun u hu => ?_
  have left v : A u.1 v = -(α v * β u.2) := by
    have e := (hp u (v, 0)).symm.trans (hu _)
    dsimp only at e
    rwa [ContinuousLinearMap.map_zero, add_zero, hβ, mul_zero, zero_sub, sub_eq_zero] at e
  have right v : C u.2 v = α u.1 * β v := by
    have e := (hp u (0, v)).symm.trans (hu _)
    dsimp only at e
    rwa [ContinuousLinearMap.map_zero, zero_add, hα, zero_mul, sub_zero, sub_eq_zero] at e
  have ha (h : β u.2 = 0) : u.1 = 0 :=
    hA.eq_zero fun v => by rw [left, h, mul_zero, neg_zero]
  have hb (h : α u.1 = 0) : u.2 = 0 :=
    hC.eq_zero fun v => by rw [right, h, zero_mul]
  have hy : u.2 = 0 := by
    rcases mul_eq_zero.mp ((right u.2).symm.trans (hC.self _)) with h | h
    · exact hb h
    · exact hb ((congrArg α (ha h)).trans hα)
  exact Prod.ext (ha ((congrArg β hy).trans hβ)) hy

open scoped PointCache
variable {I : D.Idx}

private theorem section_symp {s : Prim D.d} {a : D.Args} (hg : a.1.Good I a.2.1)
    (hs : s.Good (a.loc I).1) (hl : a.1.lam ≠ 0) :
    IsSymp (fullForm I s a) := by
  refine rankTwo (D.baseForm_isSymp hl)
    ((pairsForm_isSymp _).smul (fullScale_pos hg hs).ne')
    (fun u => fderiv ℝ (fullScale I s) a (0, u, 0))
    (fun v => Prim.bil s.wt (a.loc I).2 (pairsPC _ v)) ?_ ?_ ?_
  · exact ((fderiv ℝ (fullScale I s) a).map_zero :)
  · rw [map_zero, ContinuousLinearMap.map_zero]
  · intro u v
    rw [fullForm_apply hg hs, d_fullScale hg hs u, d_fullScale hg hs v]
    rfl

/-! ## Pointwise cubic vanishing -/

private abbrev TideMatrix (D : Dim) := V D.d →L[ℝ] V D.d

private def fieldOnly (P : TideMatrix D × ℝ) : D.Args :=
  (((0, P), 0), 0)

private def injectBox (D : Dim) : D.Box →L[ℝ] D.Args := inr ..

-- Vary U,δ at fixed λ in direction P.
private def turn (a : D.Args) (P : TideMatrix D × ℝ) (r : ℝ) :=
  setField a (a.1.lam, r • P)

private theorem ray_turn {a : D.Args} (h0 : a.1.1.2 = 0) (P : TideMatrix D × ℝ) :
    ray a (fieldOnly P) = turn a P := by
  funext r
  change (((a.1.1.1 + r • 0, a.1.1.2 + r • P), a.1.2 + r • 0), a.2 + r • 0) = _
  rw [h0, smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero, add_zero]
  rfl

private theorem turn_form (s : Prim D.d) (a : D.Args) (P) (r) :
    fullForm I s (turn a P r) = fullForm I s a := rfl

private theorem turn_lift (m : Move D.d) (s : Prim D.d) (a : D.Args) (P) (r) :
    fullLift I m.iso s (turn a P r) = fullLift I m.iso s a := rfl

private theorem fieldOnly_add (P Q : TideMatrix D × ℝ) :
    fieldOnly P + fieldOnly Q = fieldOnly (P + Q) :=
  Prod.ext (Prod.ext (Prod.ext (add_zero _) rfl) (add_zero _)) (add_zero _)

private theorem fieldOnly_sub (W : TideMatrix D) (h : ℝ) :
    fieldOnly (W, h) - fieldOnly (W, 0) = h • Slot.delta D := by
  unfold fieldOnly Slot.delta
  simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_zero, sub_self, sub_zero, smul_eq_mul,
    mul_zero, mul_one]

private theorem ray_box_U {a : D.Args} (h0 : a.1.1.2 = 0) (v : D.Box) (r : ℝ) :
    (ray a (injectBox D v) r).1.U = 0 := by
  change a.1.1.2.1 + r • 0 = 0
  rw [smul_zero, add_zero, h0]
  rfl

attribute [local irreducible] fullForm fullLift

section

variable {cost : ℝ} {src dst : Crossing D} {m : Move D.d} {R : Realization D}

private theorem insertion {a : D.Args} (s : Slot.At I cost src dst m R a)
    (hl : a.1.lam ≠ 0) :
    fderiv ℝ R.F a (Slot.delta D) =
      fderiv ℝ R.F a (fieldVec (fullForm I src.prim a) (injectBox D) (fderiv ℝ R.G a)) := by
  have k := s.cmp_valid
  exact insert (section_symp k.good k.reg.source hl) (s.preserves hl) (s.variation hl)

private theorem cubic {a : D.Args} (s : ∀ᶠ x in 𝓝 a, Slot.At I cost src dst m R x)
    (h0 : a.1.1.2 = 0) (hl : a.1.lam ≠ 0) (P : TideMatrix D × ℝ) :
    ∀ j < 3, iteratedDeriv j (fun r =>
      R.F (turn a P r) - fullLift I m.iso dst.prim (turn a P r)) 0 = 0 := by
  rcases P with ⟨W, h⟩
  have sa := s.self_of_nhds
  have st (Q) : ∀ᶠ r in 𝓝 0, Slot.At I cost src dst m R (turn a Q r) := by
    rw [← ray_turn h0 Q]
    exact (tendsto_ray a _).eventually s
  refine cubic_of_mixed sa.analytic_F (fieldOnly_sub W h) ?_ ?_
  · rw [fieldOnly_add]
    refine mixed sa.analytic_F sa.analytic_G (Ω := fullForm I src.prim a)
      (i := injectBox D) ?_ ?_
    · intro v
      exact ((tendsto_ray a _).eventually s).mono fun r sr => sr.d_zero (ray_box_U h0 v r)
    · rw [ray_turn h0]
      refine (st ((W, h) + (W, 0))).mono fun r sr => ?_
      have hi := insertion sr hl
      rw [turn_form] at hi
      exact hi
  · rw [ray_turn h0, ray_turn h0]
    refine (st (W, 0)).mono fun r sr => ?_
    have hd : (turn a (W, 0) r).1.delta = 0 := mul_zero r
    dsimp only
    rw [sr.cmp hd, turn_lift m, turn_lift m]

end

end Cubic

attribute [local irreducible] fullLift F G

/-! ## Consequences of the batch estimates -/

private structure Tools : Prop where
  epoch : EpochAPI
  batch : FamilyAPI

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (H : Tools) {I : D.Idx}

section Testing

variable {s : Family D ι} {a : ι → E → D.Args}
include H

/-- Local success along any Tiny probe. -/
private theorem Tools.slot {q} (h : Tiny I s q a) :
    ∀ᶠ z in s.b.l ×ˢ 𝓝 0, ∀ᶠ x in 𝓝 (a z.1 z.2),
      Slot.At I (s.b.p 101 z.1)
        (anchorCrossing I (s.t z.1).src)
        (anchorCrossing I (s.t z.1).dst)
        ((s.t z.1).move (s.dom z.1)) (realize I (s.t z.1)) x := by
  filter_upwards [(H.batch.test h).valid, tendsto_fst.eventually h.count] with z hz hc
  refine hz.eventually_nhds.mono fun _ hx =>
    Germ.slotAt hx H.epoch _ (s.b.le (by decide) _) ?_
  rw [show (101 : ℤ) = 1 + 100 from rfl, s.b.p_add, s.b.p_one]
  exact mul_le_mul_of_nonneg_right hc (s.b.pos _ _).le

-- Unscaled error in the shooting coordinates.
private def err (I : D.Idx) (t : Track D.d) (x : D.Args) :=
  F I t x - (cmp I t x).2

omit H in
private theorem turn_cubic {C : ℝ} {t : Track D.d} {dom} {x : D.Args}
    (P : TideMatrix D × ℝ) (hl : x.1.lam ≠ 0)
    (hs : ∀ᶠ y in 𝓝 (turn x P 0), Slot.At I C
      (anchorCrossing I t.src) (anchorCrossing I t.dst) (t.move dom) (realize I t) y) :
    ∀ j < 3, iteratedDeriv j (fun r => err I t (turn x P r)) 0 = 0 :=
  (cubic hs (zero_smul ℝ P :) hl P :)

private theorem ray_bound
    {P : ι → TideMatrix D × ℝ} {r : ι → ℝ}
    (ht : Tiny I s 1000 (fun i (z : E × ℝ) => turn (a i z.1) (P i) z.2))
    (hl : ∀ᶠ i in s.b.l, ∀ y, (a i y).1.lam ≠ 0)
    (hr : Tendsto r s.b.l (𝓝 0)) :
    AEst s.b.l (fun _ => 0) (fun _ => 1)
      (fun i y => err I (s.t i) (turn (a i y) (P i) (r i)))
      (fun i => s.b.p 100 i * r i ^ 3) := by
  have d := H.batch.test ht
  have he : s.b.Est 100 (fun i (z : E × ℝ) => err I (s.t i) (turn (a i z.1) (P i) z.2)) :=
    (d.f.sub d.cmp_est.snd :)
  refine AEst.radial (x := fun _ => 0) he.raw ?_ hr
  have hp : Tendsto (fun z : ι × E => (z.1, z.2, (0 : ℝ))) (s.b.l ×ˢ 𝓝 0)
      (s.b.l ×ˢ 𝓝 0) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  rw [near_const]
  filter_upwards [hp.eventually (H.slot ht), tendsto_fst.eventually hl] with z hz hl'
  exact turn_cubic _ (hl' _) hz

omit H in
private theorem turn_phys (b : Batch ι) (i : ι)
    {l : ℝ} {x : D.Args} (h : x.1 = D.phys l x.1.w x.1.e) :
    x = turn x (b.p (-4000) i • (1, 1)) (l * b.p 4000 i) := by
  have e : l * b.p 4000 i * b.p (-4000) i = l := by
    rw [mul_assoc, ← b.p_add, add_neg_cancel, b.p_zero, mul_one]
  unfold turn
  rw [smul_smul, e, Prod.smul_mk, smul_eq_mul, mul_one]
  exact Prod.ext (Prod.ext (Prod.ext rfl (congrArg (fun θ => θ.1.2) h :)) rfl) rfl

private theorem err_bound
    (h : Tiny I s 1000 a) {l : ι → ℝ}
    (hp : ∀ᶠ i in s.b.l, ∀ y, (a i y).1 = D.phys (l i) (a i y).1.w (a i y).1.e)
    (hpos : ∀ i, 0 < l i)
    (hr : Tendsto (fun i => l i * s.b.p 4000 i) s.b.l (𝓝 0)) :
    AEst s.b.l (fun _ => 0) (fun _ => 1)
      (fun i y => err I (s.t i) (a i y))
      (fun i => s.b.p 100 i * (l i * s.b.p 4000 i) ^ 3) := by
  let P (i : ι) : TideMatrix D × ℝ := s.b.p (-4000) i • (1, 1)
  have hp' : s.b.Est (-4000) (fun i (_ : E × ℝ) => P i) := (s.b.e_fixed _).scale _
  have hu : s.b.Est (-4000) (fun i (z : E × ℝ) => z.2 • P i) := s.b.e_id.snd.smul hp'
  have ht : Tiny I s 1000 (fun i (z : E × ℝ) => turn (a i z.1) (P i) z.2) :=
    ((h.pre (fst ℝ E ℝ)).replace le_rfl (h.tiny.fst.first.pair hu) :)
  have hl : ∀ᶠ i in s.b.l, ∀ y, (a i y).1.lam ≠ 0 :=
    hp.mono fun i hi y => by rw [hi y]; exact (hpos i).ne'
  refine (ray_bound H ht hl hr).congr ?_
  rw [near_const]
  exact (tendsto_fst.eventually hp).mono fun z hz =>
    congrArg (err I (s.t z.1)) (turn_phys s.b z.1 (hz z.2))

end Testing

/-! ## Conclusion at separated scales -/

/-- Margin in power units: the slot exponent u is much larger than
the track exponent v. -/
private structure Gap (u v : ℝ) : Prop where
  pos : 0 < v
  small : u < 1
  large : 200000 * v ≤ u

open Asymptotics

variable {u v : ℝ}

private theorem Gap.le (g : Gap u v) {c : ℝ} (hc : c ≤ 200000) :
    c * v ≤ u :=
  (mul_le_mul_of_nonneg_right hc g.pos.le).trans g.large

private theorem Gap.tiny (g : Gap u v) :
    4 * ((1000 : ℤ) : ℝ) * v ≤ u :=
  g.le (by norm_num)

variable (g : Gap u v) {t : ℕ → Track D.d} {dom}
  (ht : Track.Good v t dom)
variable {K} (hK : D.Bounded I K)

include H g ht hK in
private theorem slots_good :
    ∀ᶠ n in atTop, Slot.Good I K (scaleL n ^ (-u)) (scaleL n ^ u)
      (anchorCrossing I (t n).src) (anchorCrossing I (t n).dst)
      ((t n).move (dom n)) (realize I (t n)) := by
  let Ω n := {x : D.Args | Slot.Valid I K (scaleL n ^ (-u)) ((t n).move (dom n)) x}
  have hn : Tendsto Prod.fst (wide atTop Ω) atTop := wide_fst
  let s := family D ht g.pos hn
  have h : Tiny I s 1000 (fun z (_ : ℝ) => z.2) :=
    Tiny.of_valid hK ht g.pos hn le_rfl g.tiny wide_mem
  -- Local slot properties, and validity for equivariance.
  have hslot := (tendsto_id.prodMk tendsto_const_nhds).eventually (H.slot h)
  have hv := (H.batch.test h).center
  filter_upwards [eventually_wide.mp hslot, eventually_wide.mp hv] with n hns hnv
  refine Slot.Good.weaken (c := s.b.p 101 (n, 0)) ?_ le_rfl ?_
  · exact {
      point := fun ha => (hns _ ha).self_of_nhds
      equivariant := fun k {x} ha hb =>
        ((hnv x ha).self_of_nhds.equivariant H.epoch (hnv (k.vargs x) hb).self_of_nhds :)
    }
  · exact family_le (g.le (by norm_num)) _

section

variable {l : Filter ι} {n : ι → ℕ}

private theorem L_big {w : ι → ℝ} {c : ℝ}
    (h : ∀ i, 0 ≤ w i ∧ w i ≤ scaleL (n i) ^ c) :
    w =O[l] (fun i => scaleL (n i) ^ c) :=
  isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (h i).1]
    exact (h i).2.trans (le_abs_self _)

private theorem main_rate (hn : Tendsto n l atTop) :
    (family D ht g.pos hn).b.p 100 =O[l] (fun i => scaleL (n i) ^ u) :=
  L_big fun _ => ⟨(Batch.pos _ _ _).le, family_le (g.le (by norm_num)) _⟩

private theorem shrink_rate (hn : Tendsto n l atTop) :
    Tendsto (fun i => (scaleL (n i))⁻¹ * (family D ht g.pos hn).b.p 4000 i) l (𝓝 0) := by
  have h : (↑(4000 : ℤ) : ℝ) * v < 1 := (g.le (by norm_num)).trans_lt g.small
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (scaleL.tendsto.comp hn)).congr fun i => ?_
  rw [Function.comp_apply, Function.comp_apply, neg_sub, Real.rpow_sub (scaleL.pos _),
    Real.rpow_one, family_p, div_eq_mul_inv, mul_comm]

private theorem cubic_rate (hn : Tendsto n l atTop) :
    (fun i => (family D ht g.pos hn).b.p 100 i *
      ((scaleL (n i))⁻¹ * (family D ht g.pos hn).b.p 4000 i) ^ 3)
      =O[l] (fun i => scaleL (n i) ^ (u - 3)) := by
  refine L_big fun i => ?_
  have h := scaleL.pos (n i)
  rw [family_p, family_p, ← Real.rpow_neg_one, ← Real.rpow_add h,
    ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
  refine ⟨Real.rpow_nonneg h.le _, L_mono ?_⟩
  norm_num
  linarith only [g.le (by norm_num : (12100 : ℝ) ≤ 200000)]

variable {a : ι → E → D.Args} {x : ι → E} {b : ι → ℝ}
  (ha : Slot.Test u I K (fun m => (t m).move (dom m)) l n x b a)
include H g ht hK ha

private theorem rates :
    AEst l x b (fun i z => F I (t (n i)) (a i z)) (fun i => scaleL (n i) ^ u) ∧
    AEst l x b (fun i z => G I (t (n i)) (a i z)) (fun i => scaleL (n i) ^ u) := by
  have d := H.batch.test (Tiny.of_test hK ht g.pos le_rfl g.tiny ha)
  have m := main_rate g ht ha.tendsto
  exact ⟨AEst.of_rescale ha.env.1 (d.f.raw.mono m), AEst.of_rescale ha.env.1 (d.g.raw.mono m)⟩

private theorem physical_rates
    (hp : ∀ᶠ i in l, ∀ z, (a i z).1 = D.physical (n i) (a i z).1.w (a i z).1.e) :
    AEst l x b (fun i z => err I (t (n i)) (a i z))
      (fun i => scaleL (n i) ^ (u - 3)) ∧
    AEst l x b (fun i z => (anchorCrossing I (t (n i)).src).emb (a i z))
      (fun i => scaleL (n i) ^ (u + 1)) := by
  let s := family D ht g.pos ha.tendsto
  let q i z := a i (x i + b i • z)
  let L i := scaleL (n i)
  have h : Tiny I s 1000 q := Tiny.of_test hK ht g.pos le_rfl g.tiny ha
  constructor
  · refine AEst.of_rescale ha.env.1 ?_
    have e := err_bound H h (hp.mono fun _ hi _ => hi _) (fun i => inv_pos.mpr (scaleL.pos _))
      (shrink_rate g ht ha.tendsto)
    exact e.mono (cubic_rate g ht ha.tendsto)
  · have hl : ∀ᶠ i in l, ∀ y, (q i y).1.lam = (L i)⁻¹ :=
      hp.mono fun i hi y => (congrArg Dim.Inputs.lam (hi _) :)
    have hs := (H.batch.test h).scaled (hl.mono fun i hi y =>
      (hi y).symm ▸ inv_ne_zero (scaleL.pos (n i)).ne')
    have e := (AEst.const (.of_forall fun _ => one_pos) (isBigO_refl L l)).smul
      (hs.raw.mono (main_rate g ht ha.tendsto))
    have w : (fun i => L i * scaleL (n i) ^ u) = _ :=
      funext fun i => (by rw [Real.rpow_add (scaleL.pos _), Real.rpow_one, mul_comm] :
        L i * _ = scaleL (n i) ^ (u + 1))
    rw [w] at e
    refine AEst.of_rescale ha.env.1 (e.congr ?_)
    rw [near_const]
    filter_upwards [tendsto_fst.eventually hl] with z hz
    rw [hz _, smul_inv_smul₀ (scaleL.pos _).ne']
    rfl

end

end Rates

open scoped PointCache

/-! ## Auxiliary section -/

open Harmonic

private def model (D : Dim) (p : Param) : D.CF := (p, Prony.Probe.ray D)

private theorem good_model {p : Param} (hp : p.Valid) : (model D p).Good :=
  ⟨Prony.Probe.mem _, hp⟩

variable (I : D.Idx)

private def rig (p : Param) : D.Inputs × D.Base :=
  let m := model D p
  (m.inputs I 0 m.refSpinor, m.base I m.refSpinor)

private def arg (x : Loc D.d) : D.Args :=
  ((rig I x.1).1, (rig I x.1).2, (pairsPC _).symm x.2)

private theorem regular_rig {p : Param} (hp : p.Valid) : rig I p ∈ Dim.region I :=
  let h := good_model (D := D) hp
  h.good_inputs I 0 h.refSpinor_ne_zero

private theorem analytic_rig {p : Param} (hp : p.Valid) : AnalyticAt ℝ (rig I) p :=
  let h := good_model (D := D) hp
  have hm : AnalyticAt ℝ (model D) p := analyticAt_id.prod analyticAt_const
  have hr := h.ncAt_refSpinor.analyticAt.fun_comp hm
  have hfinal := ((h.ncAt_inputs I 0 h.refSpinor_ne_zero).analyticAt.fun_comp_of_eq
    (hm.prod ((analyticAt_const (v := (0 : D.Field))).prod hr)) rfl).prod
    ((h.ncAt_base I h.refSpinor_ne_zero).analyticAt.fun_comp_of_eq (hm.prod hr) rfl)
  hfinal

private theorem cf_arg {x : Loc D.d} (hx : x.1.Valid) :
    (arg I x).1.cf I (arg I x).2.1 = model D x.1 :=
  let h := good_model (D := D) hx
  h.cf_inputs I 0 h.refSpinor_ne_zero

private theorem loc_arg {x : Loc D.d} (hx : x.1.Valid) :
    (arg I x).loc I = x :=
  have e := congrArg Prod.fst (cf_arg I hx)
  Prod.ext e ((pairsPC _).apply_symm_apply x.2)

private theorem sc_arg {x : Loc D.d} (hx : x.1.Valid) :
    (arg I x).1.sc I (arg I x).2.1.1 = (model D x.1).w.M ^ 2 := by
  have h := good_model (D := D) hx
  have hc : (arg I x).1.c I (arg I x).2.1.1 = 1 :=
    (h.c_inputs I 0 h.refSpinor_ne_zero).trans h.c_refSpinor
  rw [Dim.Inputs.sc, hc, div_one]; rfl

private theorem horiz_arg {x : Loc D.d} (hx : x.1.Valid) (z : ℂ) :
    horiz (arg I x).2.1.2 z 0 = axial D.d (z, 0) := by
  have hf : (arg I x).2.1.2.frame = 1 :=
    (good_model (D := D) hx).frame_refSpinor
  rw [horiz, hf, adjoint_one]; rfl

-- Scale and external moment here are independent of the triple parameter p
-- (definitionally the same at every p); thus a constant extraction factor.
private def extract (D : Dim) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * ((↑((model D 0).w.M ^ 2) : ℂ) * (model D 0).scene.moment j)⁻¹

private theorem factor {a b c d g : ℂ} (h : g / d = a * c * b)
    (ha : a ≠ 0) (hb : b ≠ 0) : c = d⁻¹ * (a * b)⁻¹ * g := by
  calc
    c = (a * b)⁻¹ * (a * c * b) := by field_simp
    _ = _ := by rw [← h, div_eq_mul_inv]; ring

private theorem extracted {x : Loc D.d} (hx : x.1.Valid) {j : ℕ} (hj : 2 ≤ j)
    {cost src dst m R}
    (h : Slot.At I cost src dst m R (arg I x)) :
    R.h j x = extract D j * dz^[j]
      (fun z => ↑(R.G (setField (arg I x) (0, axial D.d (z, 0), 0)))) 0 := by
  have e := h.extreme hj rfl
  rw [loc_arg _ hx, cf_arg _ hx, sc_arg _ hx] at e
  have hs : R.sample (arg I x) =
      (fun z => ↑(R.G (setField (arg I x) (0, axial D.d (z, 0), 0)))) := by
    funext z
    rw [Realization.sample, Slot.flat, horiz_arg _ hx]; rfl
  rw [hs] at e
  exact factor e
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (good_model hx).M_pos.ne'))
    (Prony.Probe.moment_ne D j)

/-! ## Differentiation with power losses -/

variable {ι : Type}

section

variable {b : Batch ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k m : ℤ} {f : ι → E → ℂ → ℂ}

private theorem diff_est
    (h : b.Est k (fun i (y : E × ℂ) => f i y.1 (b.p (-m) i • y.2))) :
    b.Est (m + k) (fun i (y : E × ℂ) => dz (f i y.1) (b.p (-m) i • y.2)) := by
  have ht := (Batch.Est.partial_cost (b := b) (k := k) (m := m)
    (g := fun i (y : E × ℂ) z => f i y.1 (b.p (-m) i • y.2 + z)) (by
      simp only [← smul_add]
      let p := fst ℝ (E × ℂ) ℂ
      exact h.pre (((fst ℝ E ℂ).comp p).prod
        (((snd ℝ E ℂ).comp p) + snd ℝ (E × ℂ) ℂ))))
  simp only [fderiv_comp_add_left, add_zero] at ht
  simp only [dz, div_eq_mul_inv]
  exact ((ht.clm (apply ℝ ℂ 1)).sub
    ((ht.clm (apply ℝ ℂ Complex.I)).clm (mul ℝ ℂ Complex.I))).clm
      ((mul ℝ ℂ).flip 2⁻¹)

private theorem iter_est
    (h : b.Est k (fun i (y : E × ℂ) => f i y.1 (b.p (-m) i • y.2))) (j : ℕ) :
    b.Est (m * j + k) (fun i x => dz^[j] (f i x) 0) := by
  suffices he : b.Est (m * j + k)
      (fun i (y : E × ℂ) => dz^[j] (f i y.1) (b.p (-m) i • y.2)) by
    simpa using he.pre (inl ℝ E ℂ)
  induction j with
  | zero => simpa
  | succ j ih =>
    simpa only [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one,
      add_comm _ m, add_assoc] using
        diff_est (f := fun i x => dz^[j] (f i x)) ih

end

/-! ## Analytic harmonic estimate on the working scale -/

section

variable {s : Family D ι} {x : ι → Loc D.d}
  (hx : ∀ᶠ i in s.b.l, x i ∈ Metric.thickening (s.b.p (-16) i) (s.dom i))

private def chart (s : Family D ι) (x : ι → Loc D.d) (i : ι) (y : Loc D.d) : Loc D.d :=
  x i + s.b.p (-16) i • y

include hx

private theorem section_test :
    Tiny I s 1000 (fun i y => arg I (chart s x i y)) ∧
    ∀ᶠ z in s.b.l ×ˢ 𝓝 0, (chart s x z.1 z.2).1.Valid := by
  -- Parameters stay in a compact set: read them at the anchor.
  have hK := s.src.compact.image continuous_fst
  have hmem : ∀ᶠ i in s.b.l, (x i).1 ∈ Prod.fst '' s.src.K := by
    refine (s.ok.and hx).mono fun i ⟨h, hi⟩ => ?_
    have hxi := h.2.2 _ (Metric.thickening_mono (s.b.le (by decide) i) _ hi)
    exact ⟨_, hxi.src.mem, rfl⟩
  have e (i) : chart s x i 0 = x i := by rw [chart, smul_zero, add_zero]
  have hc : Lands (fun i => (chart s x i 0).1) s.b.l {p | Param.Valid p} := by
    simp only [e]
    exact (Lands.of_mem hK hmem).mono (by
      rintro _ ⟨_, ht, rfl⟩
      exact (s.src.valid _ ht).param)
  have hm : s.b.Est (-16) (fun i y => chart s x i y - chart s x i 0) := by
    simp only [chart, smul_zero, add_zero, add_sub_cancel_left]
    exact s.b.e_id.scale (-16)
  have he : s.b.Est 0 (fun i y => (chart s x i y).1) :=
    (s.b.e_const (s.b.big_of_compact hK hmem)).add
      ((s.b.e_id.scale (-16)).fst.raise (by decide))
  -- So rig and loc have desired estimates.
  have hv : ∀ᶠ i in s.b.l, (chart s x i 0).1.Valid :=
    hc.eventually (fun _ => Param.isOpen_valid.mem_nhds)
  have hv' : ∀ᶠ z in s.b.l ×ˢ 𝓝 0, (chart s x z.1 z.2).1.Valid :=
    ((hc.comp tendsto_fst).offset he.small_move).eventually
      (fun _ => Param.isOpen_valid.mem_nhds)
  refine ⟨⟨?_, le_rfl, s.b.e_zero _⟩, hv'⟩
  apply Probe.of_mov
  · exact he.post hc (fun _ => analytic_rig I)
  · exact hc.map (f := rig I) (fun _ hp => (analytic_rig I hp).continuousAt)
      (fun _ hp => regular_rig I hp)
  · exact s.b.e_zero _
  · filter_upwards [hx, hv] with i hi hp
    rwa [loc_arg _ hp, e]
  · apply hm.congr
    filter_upwards [hv', tendsto_fst.eventually hv] with z hz hp
    rw [loc_arg _ hz, loc_arg _ hp]

private theorem estimate (H : Tools) (j : ℕ) (hj : 2 ≤ j) :
    s.b.Est (4000 * j + 100) (fun i y =>
      (realize I (s.t i)).h j (chart s x i y)) := by
  obtain ⟨ha, hv⟩ := section_test I hx
  let field (z : ℂ) : D.Field := (0, axial D.d (z, 0), 0)
  have hh : s.b.Est (-4000) (fun i (y : Loc D.d × ℂ) => field (s.b.p (-4000) i • y.2)) :=
    (s.b.e_zero _).pair (((((s.b.e_id.snd).scale (-4000)).pair
      (s.b.e_zero _)).clm (axial D.d)).pair (s.b.e_zero _))
  let f (i y z) : ℂ :=
    (realize I (s.t i)).G (setField (arg I (chart s x i y)) (field z))
  have hf : s.b.Est 100
      (fun i (y : Loc D.d × ℂ) => f i y.1 (s.b.p (-4000) i • y.2)) :=
    (H.batch.test (ha.toProbe.first.replace le_rfl hh)).g.clm Complex.ofRealCLM
  apply ((iter_est (f := f) hf j).clm (mul ℝ ℂ (extract D j))).congr
  filter_upwards [hv, H.slot ha] with y hy hs
  exact extracted I hy hj hs.self_of_nhds

private theorem bounded (H : Tools) (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ i in s.b.l, ABound (s.b.p (-17) i) ((realize I (s.t i)).h j) (x i)
      (s.b.p (4000 * (j + 1)) i) := by
  have he : AEst s.b.l x (s.b.p (-16)) (fun i => (realize I (s.t i)).h j)
      (s.b.p (4000 * j + 100)) :=
    AEst.of_rescale (.of_forall (s.b.pos _)) (estimate I hx H j hj).raw
  obtain ⟨_, hd, C, _, hb⟩ := he.bound
  filter_upwards [hb, s.b.absorb_small hd (by decide : (-17 : ℤ) < -16),
    s.b.absorb_const C (by omega : (4000 : ℤ) * j + 100 < 4000 * (j + 1))] with i hi h₁ h₂
  rw [abs_of_pos (s.b.pos _ _)] at hi
  exact (hi.shrink h₁.le).mono h₂.le

end

/-! ## Finishing the slot estimates -/

variable {t : ℕ → Track D.d}

private theorem harmonic_bound (H : Tools) {u v : ℝ} (g : Gap u v)
    {dom} (ht : Track.Good v t dom) (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.thickening (scaleL n ^ (-u)) (dom n),
      ABound (scaleL n ^ (-u)) ((realize I (t n)).h j) x (scaleL n ^ (u * (j + 1))) := by
  let Ω n := Metric.thickening (scaleL n ^ (-u)) (dom n)
  have hn : Tendsto Prod.fst (wide atTop Ω) atTop := wide_fst
  let s := family D ht g.pos hn
  have hs i : scaleL i.1 ^ (-u) ≤ s.b.p (-17) i :=
    le_family (by rw [Int.cast_neg, neg_mul]; exact neg_le_neg (g.le (by norm_num))) i
  have hx : ∀ᶠ i in s.b.l, i.2 ∈ Metric.thickening (s.b.p (-16) i) (s.dom i) :=
    (wide_mem (s := Ω)).mono fun i hi =>
      Metric.thickening_mono ((hs i).trans (s.b.le (by decide) i)) _ hi
  refine (eventually_wide.mp (bounded I hx H j hj)).mono fun n h x hmem =>
    ((h x hmem).shrink (hs (n, x))).mono <| family_le ?_ _
  push_cast
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (g.le (by norm_num)) (by positivity)

/-- Given pointwise epoch geometry, batch estimates and prediction,
we have the perturbed slots. -/
public theorem conclude : EpochAPI → FamilyAPI → Prediction → Perturb := by
  intro hw hb hp D a b ha hab
  let H : Tools := ⟨hw, hb⟩
  filter_upwards [Knobs.eventually_strong, hp D a b ha hab] with k hk hk'
  have g : Gap (k.lo a) (k.lo b) := {
    pos := k.lo_pos _
    small := lt_of_le_of_lt (le_mul_of_one_le_left (k.lo_pos a).le (by norm_num))
      (Knobs.Strong.small a)
    large := le_trans (mul_le_mul_of_nonneg_right (by norm_num) (k.lo_pos b).le)
      (Knobs.Strong.gap_lo a b hab).le }
  intro I t s ht
  exact ⟨fun n => realize I (t n), {
    good hK := slots_good H g ht hK
    est hK := fun ha => rates H g ht hK ha
    error hK := fun ha hx => (physical_rates H g ht hK ha hx).1
    emb hK := fun ha hx => (physical_rates H g ht hK ha hx).2
    harmonic := harmonic_bound I H g ht
    predict := hk' I t s ht _ }, fun _ _ _ => rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot
