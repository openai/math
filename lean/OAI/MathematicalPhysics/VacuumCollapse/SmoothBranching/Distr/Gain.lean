module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Contact
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Oscillatory asymptotic at contact

To prove the large gains of V.I4.2, we'll analyze the differentiated kernel
by testing on sender variables with high frequencies conormal to the
axis of contact. This produces an angular symbol that can't be reconciled
with a one-sided bound off that axis (see `Signs`).

No parametrix needed: we'll use our elliptic estimate in a patch along
the incoming ray where these frequencies are non-characteristic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith Ultra.Grow

open Ultra WJ Ell Stab.Port.Control
open scoped FastComplex FastFD

/-! ## Mixed derivatives -/
section

variable {f g : V 2 → ℝ}

theorem mixed_congr (h : f =ᶠ[𝓝 0] g) : mixed f = mixed g := by
  rw [mixed, mixed, (h.iteratedFDeriv ℝ 2).self_of_nhds]

theorem mixed_zero : mixed (0 : V 2 → ℝ) = 0 := by
  rw [mixed, iteratedFDeriv_zero]
  rfl

theorem mixed_add (hf : Sm f 0) (hg : Sm g 0) :
    mixed (fun p => f p + g p) = mixed f + mixed g := by
  change mixed (f + g) = _
  rw [mixed, iteratedFDeriv_add_apply (hf.cd.of_le (by decide)) (hg.cd.of_le (by decide))]
  rfl

theorem mixed_sub (hf : Sm f 0) (hg : Sm g 0) :
    mixed (fun p => f p - g p) = mixed f - mixed g := by
  change mixed (f - g) = _
  rw [mixed, iteratedFDeriv_sub_apply (hf.cd.of_le (by decide)) (hg.cd.of_le (by decide))]
  rfl

theorem mixed_cmul (hf : Sm f 0) (c : ℝ) :
    mixed (fun p => c * f p) = c * mixed f := by
  change mixed (c • f) = _
  rw [mixed, iteratedFDeriv_const_smul_apply (hf.cd.of_le (by decide))]
  rfl

theorem mixed_pd (hf : ContDiffAt ℝ 2 f 0) : mixed f = pd 0 (pd 1 f) 0 :=
  (pds_ofFn (n := 2) hf id).symm

def joint (φ a : V 2 → ℝ) :=
  mixed φ * a 0 + pd 0 φ 0 * pd 1 a 0 + pd 1 φ 0 * pd 0 a 0

def crease (φ : V 2 → ℝ) := pd 0 φ 0 * pd 1 φ 0

theorem mixed_mul (hf : Sm f 0) (hg : Sm g 0) :
    mixed (fun y => f y * g y) = joint f g + f 0 * mixed g := by
  have h : pd 1 (fun y => f y * g y) =ᶠ[𝓝 0]
      fun y => pd 1 f y * g y + f y * pd 1 g y :=
    (hf.eventually.and hg.eventually).mono fun _ p => pd_fun_mul p.1.diff p.2.diff
  rw [mixed_pd ((hf.cd.mul hg.cd).of_le (by decide)), (h.pd 0).self_of_nhds,
    pd_fun_add ((hf.pd 1).diff.fun_mul hg.diff) (hf.diff.fun_mul (hg.pd 1).diff),
    pd_fun_mul (hf.pd 1).diff hg.diff, pd_fun_mul hf.diff (hg.pd 1).diff, joint,
    mixed_pd (hf.cd.of_le (by decide)), mixed_pd (hg.cd.of_le (by decide))]
  rarith

theorem mixed_tone {φ a : V 2 → ℝ} (hp : Sm φ 0) (ha : Sm a 0) (L : Projection) (k : ℝ) :
    mixed (fun y => tone L k (φ y) * a y) =
      tone L k (φ 0) * mixed a +
      k * (tone (turn L) k (φ 0) * joint φ a) -
      k^2 * (tone L k (φ 0) * (crease φ * a 0)) := by
  rw [mixed_mul (hp.tone L k) ha, joint, mixed_pd ((hp.tone L k).cd.of_le (by decide)),
    tone_pd₂ hp, tone_pd hp, tone_pd hp, joint, mixed_pd (hp.cd.of_le (by decide)), crease]
  rarith

end

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {y : F} {z : E × F}

theorem sm_id : Sm (fun z => z) x := .of_forall fun _ => contDiffAt_id
theorem sm_fst : Sm (fun z => z.1) z := .of_forall fun _ => contDiffAt_fst
theorem sm_snd : Sm (fun z => z.2) z := .of_forall fun _ => contDiffAt_snd

theorem Sm.fst {f : E → F × G} (h : Sm f x) : Sm (fun y => (f y).1) x :=
  sm_fst.comp h

theorem Sm.snd {f : E → F × G} (h : Sm f x) : Sm (fun y => (f y).2) x :=
  sm_snd.comp h

theorem Sm.into {f : E → F} {g : F → G} (hf : Sm f x) (hg : Sm g (f x)) :
    Sm (fun y => g (f y)) x :=
  hg.comp hf

theorem Sm.left_var {f : E × F → G} (h : Sm f (x,y)) : Sm (fun z => f (z,y)) x :=
  (sm_id.prodMk (.const y)).into h

theorem Sm.right_var {f : E × F → G} (h : Sm f (x,y)) : Sm (fun z => f (x,z)) y :=
  h.comp ((Sm.const x).prodMk sm_id)

theorem Sm.swap {f : E × F → G} (h : Sm f (x,y)) :
    Sm (fun z => f (z.2,z.1)) (y,x) :=
  (sm_snd.prodMk sm_fst).into h

theorem Sm.mul {f g : E → ℝ} (h : Sm f x) (h' : Sm g x) :
    Sm (fun z => f z * g z) x :=
  h.smul h'

theorem Sm.right_fd {f : E × F → G} (h : Sm f z) :
    Sm (fun z => _root_.fderiv ℝ (fun y => f (z.1,y)) z.2) z := by
  exact h.mono fun (x,y) g => ContDiffAt.fderiv
    (f := fun z : E × F => fun w => f (z.1,w))
    (g.comp ((x,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)

variable {v : V 2} {f g : E × V 2 → ℝ}

theorem Sm.right_pd (h : Sm f (x,v)) (i) :
    Sm (fun z => SmoothBranching.pd i (fun y => f (z.1,y)) z.2) (x,v) :=
  h.right_fd.clm (ContinuousLinearMap.apply ℝ _ _)

theorem Sm.right_mixed (h : Sm f (x,0)) :
    Sm (fun x => mixed (fun y => f (x,y))) x :=
  ((h.right_pd 1).right_pd 0).left_var.congr <|
    (((sm_id.prodMk (.const (0:V 2))).cd.continuousAt.tendsto).eventually h.eventually).mono
      fun _ g => mixed_pd (g.right_var.cd.of_le (by decide))

theorem Sm.joint (hf : Sm f (x,0)) (hg : Sm g (x,0)) :
    Sm (fun x => joint (fun y => f (x,y)) (fun y => g (x,y))) x :=
  ((hf.right_mixed.mul hg.left_var).add
    ((hf.right_pd 0).left_var.mul (hg.right_pd 1).left_var)).add
    ((hf.right_pd 1).left_var.mul (hg.right_pd 0).left_var)

theorem Sm.crease (h : Sm f (x,0)) :
    Sm (fun x => crease (fun y => f (x,y))) x :=
  (h.right_pd 0).left_var.mul (h.right_pd 1).left_var

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem mixed_integral {s : Set E} {a : V 2 → E → ℝ} (hs : IsCompact s)
    (ha : ∀ x ∈ s, Sm (Function.uncurry a) (0,x)) :
    mixed (fun y => ∫ x in s, a y x) = ∫ x in s, mixed (fun y => a y x) := by
  rw [mixed, iteratedFDeriv_setIntegral_compact hs
    (fun x hx => (ha x hx).cd.of_le (by decide))]
  refine ContinuousMultilinearMap.integral_apply ?_ _
  refine ContinuousOn.integrableOn_compact hs fun x hx => ContinuousAt.continuousWithinAt ?_
  exact (cd_iter_param (f := fun x y => a y x) (ha x hx).swap.cd 2).continuousAt.comp
    (f := fun x => (x,0)) (sm_id.prodMk (.const (0:V 2))).cd.continuousAt

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E} {z : E × V 2} {v : V 2} {f g : Hy (E × V 2 → ℝ)}

theorem CB.right_pd (h : CB .base f z 1) (i) :
    CB .base (fun z => SmoothBranching.pd i (fun y => f (z.1,y)) z.2) z 1 := by
  refine (h.fderiv.clm (ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1))).congr fun y hy =>
    (h.jet hy 1).cd.mono fun hh => ?_
  unfold SmoothBranching.pd
  exact DFunLike.congr_fun ((hh.differentiableAt (by decide)).hasFDerivAt.comp
    (g := f) (f := Prod.mk y.1) y.2 (hasFDerivAt_prodMk_right y.1 y.2)).fderiv (Pi.single i 1)

theorem CB.left_v (h : CB .base f (x,v) 1) :
    CB .base (fun x => f (x,v)) x 1 :=
  h.comp (f₀ := fun x => (x,v)) (sm_id.prodMk (.const v)).cnear

theorem CB.right_mixed (h : CB .base f (x,0) 1) :
    CB .base (fun x => mixed (fun y => f (x,y))) x 1 :=
  ((h.right_pd 1).right_pd 0).left_v.congr fun _ hy =>
    (h.jet (hy.prodMk_nhds tendsto_const_nhds) 2).cd.mono fun hh =>
      mixed_pd (hh.comp (0:V 2) (contDiffAt_const.prodMk contDiffAt_id))

theorem CB.mul {a b : Hy (E → ℝ)} (ha : CB .base a x 1) (hb : CB .base b x 1) :
    CB .base (fun y => a y * b y) x 1 := by
  exact (ha.smul hb).mono (by ugrow [])

theorem CB.joint (hf : CB .base f (x,0) 1) (hg : CB .base g (x,0) 1) :
    CB .base (fun x => joint (fun y => f (x,y)) (fun y => g (x,y))) x 1 :=
  ((hf.right_mixed.mul hg.left_v).add
    ((hf.right_pd 0).left_v.mul (hg.right_pd 1).left_v)).add
    ((hf.right_pd 1).left_v.mul (hg.right_pd 0).left_v)

end

theorem global_sm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : E → F}
    (hc : IsCompact K) (h : ∀ x ∈ K, Sm f x) :
    ∃ g, (∀ x, Sm g x) ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,ht,he⟩ := exists_cutoff (s := {x | Sm f x}) hc fun x hx => (h x hx).eventually
  exact ⟨_, fun _ => (ht.smul_right (a := f) fun _ hx => hx).sm, fun x hx =>
    (he x hx).mono fun _ e => by simp only [e, Pi.one_apply, one_smul]⟩

/-! ## Turning and its transpose

Write `r` for `Contact.turn`. Build a local inverse in sender variable,
extended smoothly everywhere for convenience.
-/

structure Turner (r : Desk → V 2 → Desk) where
  U : Set Desk
  W : Desk → V 2 → Desk
  nhd : U ∈ 𝓝 0
  isOpen : IsOpen U
  sm : ∀ z, Sm (Function.uncurry W) z
  zero : ∀ z, W z 0 = z
  sm_r : ∀ z ∈ U, Sm (Function.uncurry r) (z,0)
  inv : ∀ z ∈ U, ∀ᶠ p : Desk × V 2 in 𝓝 (z,0),
    W (r p.1 p.2) p.2 = p.1 ∧ r (W p.1 p.2) p.2 = p.1

namespace Turner

variable {r : Desk → V 2 → Desk}
theorem horiz (hs : Sm (Function.uncurry r) (0,0))
    (he : ∀ᶠ z in 𝓝 0, r z 0 = z) (v) :
    fderiv ℝ (Function.uncurry r) (0,0) (v,0) = v := by
  have h := (hs.diff.hasFDerivAt.comp (f := fun z => (z,0)) 0 (hasFDerivAt_prodMk_left 0 0)).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h v

theorem nonempty (hs : Sm (Function.uncurry r) (0,0))
    (he : ∀ᶠ z in 𝓝 0, r z 0 = z) : Nonempty (Turner r) := by
  let Φ (p : Desk × V 2) := (r p.1 p.2, p.2)
  have sz : Sm Φ (0,0) := hs.prodMk sm_snd
  have ez : Φ (0,0) = (0,0) := Prod.ext he.self_of_nhds rfl
  have hi : (fderiv ℝ Φ (0,0)).IsInvertible := by
    refine (Delta.invert ?_).2
    rintro ⟨u,v⟩ e
    have dg := (hs.diff.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
    change fderiv ℝ Φ (0,0) = _ at dg
    rw [dg] at e
    obtain rfl : v = 0 := congrArg Prod.snd e
    exact Prod.ext ((horiz hs he u).symm.trans (congrArg Prod.fst e)) rfl
  obtain ⟨g,hg,left,right⟩ := Delta.sm_inverse sz hi
  rw [ez] at hg right
  obtain ⟨d,hd,eq⟩ := global_sm (K := {(0,0)}) (f := fun z => (g z).1)
    isCompact_singleton (by rintro _ rfl; exact hg.fst)
  specialize eq _ rfl
  have aux : Tendsto (fun z => (z,(0:V 2))) (𝓝 (0:Desk)) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have a : ∀ᶠ z in 𝓝 0, d (z,0) = z := by
    filter_upwards [aux.eventually eq, he, aux.eventually left] with z e b l
    rw [e, ← (show Φ (z,0) = (z,0) from Prod.ext b rfl), l]
  let W z p := d (z,p) - d (z,0) + z
  have e : ∀ᶠ p in 𝓝 (0,0), W p.1 p.2 = (g p).1 := by
    filter_upwards [eq, continuousAt_fst.tendsto.eventually a] with p b c
    unfold W; rw [c, sub_add_cancel, Prod.mk.eta, b]
  have inv : ∀ᶠ p in 𝓝 ((0,0):Desk × V 2),
      W (r p.1 p.2) p.2 = p.1 ∧ r (W p.1 p.2) p.2 = p.1 := by
    filter_upwards [left, right, e,
      (ez ▸ sz.cd.continuousAt.tendsto).eventually e] with p l r' a b
    refine ⟨b.trans (congrArg Prod.fst l), ?_⟩
    have b := congrArg Prod.snd r'
    change (g p).2 = _ at b
    rw [a, ← b]
    exact congrArg Prod.fst r'
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp (aux.eventually
    (hs.eventually.and (eventually_eventually_nhds.mpr inv)))
  exact ⟨⟨U, W, ho.mem_nhds h0, ho, fun p =>
    ((hd p).sub ((sm_fst.prodMk (.const (0:V 2))).into (hd _))).add sm_fst,
    fun z => by simp [W], fun _ hz => (hu hz).1, fun _ hz => (hu hz).2⟩⟩

variable (d : Turner r) {z : Desk}

theorem r_zero (hz : z ∈ d.U) : r z 0 = z := by
  have h := (d.inv z hz).self_of_nhds.2
  rw [d.zero] at h
  exact h

theorem center_deriv (he : ∀ᶠ p in 𝓝 0, (r 0 p).2 = p) (v) :
    (fderiv ℝ (d.W 0) 0 v).2 = -v := by
  have hm := mem_of_mem_nhds d.nhd
  have hr : DifferentiableAt ℝ (r 0) 0 := (d.sm_r 0 hm).right_var.diff
  let D := fderiv ℝ (Function.uncurry d.W) (0,0)
  let A := fderiv ℝ (r 0) 0
  have ha : (A v).2 = v :=
    DFunLike.congr_fun (hr.hasFDerivAt.snd.unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq he)) v
  have dh := (d.sm (0,0)).diff.hasFDerivAt
  have e : (fun p => d.W (r 0 p) p) =ᶠ[𝓝 0] fun _ => 0 :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (d.inv 0 hm)).mono fun _ h => h.1
  have dr : HasFDerivAt (Function.uncurry d.W) D (r 0 0,0) := by rw [d.r_zero hm]; exact dh
  have eq : D (A v,v) = 0 :=
    DFunLike.congr_fun ((dr.comp (f := fun p => (r 0 p,p)) 0
      (hr.hasFDerivAt.prodMk (hasFDerivAt_id _))).unique
      ((hasFDerivAt_const ..).congr_of_eventuallyEq e)) v
  have e₁ : fderiv ℝ (d.W 0) 0 v = D (0,v) :=
    DFunLike.congr_fun (dh.comp 0 (hasFDerivAt_prodMk_right 0 0)).fderiv v
  have e₂ : D (A v,0) = A v := horiz (d.sm _) (.of_forall d.zero) _
  rw [e₁, show (0,v) = (A v,v) - (A v,0) by simp, map_sub, eq, e₂, zero_sub, Prod.snd_neg, ha]

def j (z : Desk) (p : V 2) := (fderiv ℝ (fun z => d.W z p) z).det

theorem j_zero (z) : d.j z 0 = 1 := by
  rw [j, show (fun z => d.W z 0) = id from funext d.zero, fderiv_id]
  exact LinearMap.det_id

theorem sm_j (a) : Sm (Function.uncurry d.j) a :=
  ((d.sm a).swap.right_fd.swap).mono fun z h => Delta.cd_det.contDiffAt.comp z h

def inflate (a : Desk → ℝ) (z) (p) := a (d.W z p) * d.j z p

/-- Transpose of mixed derivative with turning. -/
def T (a : Desk → ℝ) (z) := mixed (d.inflate a z)

variable {a b : Desk → ℝ} {s : Set Desk}

theorem sm_inf (ha : Test a s) (p) : Sm (Function.uncurry (d.inflate a)) p :=
  ((d.sm p).into ha.sm).mul (d.sm_j p)

theorem no_inf (hz : z ∉ tsupport a) : d.inflate a z =ᶠ[𝓝 0] 0 := by
  have h : Tendsto (d.W z) (𝓝 0) (𝓝 z) := by
    simpa only [Function.uncurry_apply_pair, d.zero] using
      (d.sm (z,0)).right_var.cd.continuousAt.tendsto
  exact (h.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)).mono fun _ e =>
    mul_eq_zero_of_left e _

theorem T_supp : Function.support (d.T a) ⊆ tsupport a :=
  fun _ h => by_contra fun hn => h ((mixed_congr (d.no_inf hn)).trans mixed_zero)

theorem test (ha : Test a s) : Test (d.T a) s :=
  (Test.of_compact ha.compact d.T_supp fun _ _ => (d.sm_inf ha _).right_mixed.cd).mono ha.support

theorem btest {a : Hy (Desk → ℝ)} (ha : BTest a s) : BTest (d.T a) s :=
  ha.of_map (.of_forall fun h => d.T_supp h) fun x _ =>
    (((ha.cb _).comp (d.sm (x,0)).cnear).mul (d.sm_j _).cb).right_mixed

theorem add (ha : Test a s) (hb : Test b s) : d.T (a+b) = d.T a + d.T b :=
  funext fun z => (mixed_congr (.of_forall fun p => add_mul (a (d.W z p)) (b (d.W z p)) _)).trans
    (mixed_add (d.sm_inf ha (z,0)).right_var (d.sm_inf hb (z,0)).right_var)

theorem smul (ha : Test a s) (c : ℝ) : d.T (c • a) = c • d.T a :=
  funext fun z => (mixed_congr (.of_forall fun p => mul_assoc c (a (d.W z p)) _)).trans
    (mixed_cmul (d.sm_inf ha (z,0)).right_var c)

def splice (φ a : Desk → ℝ) (z) := joint (φ ∘ d.W z) (d.inflate a z)
def creased (φ : Desk → ℝ) (z) := crease (φ ∘ d.W z)

variable {φ : Desk → ℝ}

theorem test_splice (hp : ∀ z, Sm φ z) (ha : Test a s) : Test (d.splice φ a) s := by
  refine (Test.of_compact ha.compact ?_ fun z _ =>
    (((d.sm (z,0)).into (hp _)).joint (d.sm_inf ha (z,0))).cd).mono ha.support
  intro z hz
  by_contra hn
  have e := d.no_inf hn
  exact hz (by
    change joint (φ ∘ d.W z) (d.inflate a z) = 0
    rw [joint, e.self_of_nhds, (e.pd 0).self_of_nhds, (e.pd 1).self_of_nhds]
    simp [pd_zero])

theorem sm_creased (hp : ∀ z, Sm φ z) (z) : Sm (d.creased φ) z :=
  ((d.sm (z,0)).into (hp _)).crease

theorem T_sound (hp : ∀ z, Sm φ z) (ha : Test a s) (L : Projection) (k : ℝ) :
    d.T (sound L k φ a) =
      sound L k φ (d.T a) + k • sound (turn L) k φ (d.splice φ a)
        - k^2 • sound L k φ (d.creased φ * a) := by
  funext z
  refine (mixed_congr ?_).trans ((mixed_tone (φ := φ ∘ d.W z) (a := d.inflate a z)
    ((d.sm (z,0)).right_var.into (hp _)) (d.sm_inf ha (z,0)).right_var L k).trans ?_)
  · exact .of_forall fun _ => mul_assoc _ _ _
  · rw [Function.comp_apply, d.zero, show d.inflate a z 0 = a z by rw [inflate,d.zero,d.j_zero,mul_one]]
    rfl

section

variable {K : Set Desk}

/-- Change of variables by turning; both integrals may use the
same compact patch K when testing in its interior. -/
theorem cv (hc : IsCompact K) (hK : K ⊆ d.U) (ha : Test a (interior K)) (f : Desk → ℝ) :
    ∀ᶠ p in 𝓝 0, (∫ z in K, a z * f (r z p)) = ∫ z in K, f z * d.inflate a z p := by
  have hi : ∀ᶠ p in 𝓝 0, ∀ z ∈ K, (d.W (r z p) p = z ∧ r (d.W z p) p = z) ∧ 0 < d.j z p :=
    hc.eventually_forall_of_forall_eventually fun z hz =>
      (((sm_snd (z := ((0:V 2),z))).prodMk sm_fst).cd.continuousAt.tendsto).eventually <|
        (d.inv z (hK hz)).and ((d.sm_j _).cd.continuousAt.eventually <|
          lt_mem_nhds (by change 0 < d.j _ _; rw [d.j_zero]; exact one_pos))
  have cov : ∀ᶠ p in 𝓝 0, ∀ z ∈ tsupport a, r z p ∈ K :=
    IsCompact.eventually_forall_of_forall_eventually ha.compact fun z hz => by
      have h := hK (interior_subset (ha.support hz))
      exact (((sm_snd (z := ((0:V 2),z))).prodMk sm_fst).cd.continuousAt.tendsto).eventually
        ((d.sm_r z h).cd.continuousAt.eventually (by
          change K ∈ 𝓝 (r z 0)
          rw [d.r_zero h]
          exact mem_interior_iff_mem_nhds.mp (ha.support hz)))
  filter_upwards [hi, cov] with p hi cov
  have st := ha.support.trans interior_subset
  have cut {B} (h : tsupport a ⊆ B) :
      (∫ z in B, a z * f (r z p)) = ∫ z, a z * f (r z p) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (@h _) hz)) _
  have sub : tsupport a ⊆ (fun z => d.W z p) '' K := fun z hz =>
    ⟨_, cov z hz, (hi z (st hz)).1.1⟩
  have inj : InjOn (fun z => d.W z p) K :=
    LeftInvOn.injOn (f₁' := fun z => r z p) fun z hz => (hi z hz).1.2
  rw [cut st, ← cut sub, integral_image_eq_integral_abs_det_fderiv_smul
    (f := fun z => d.W z p) _ hc.measurableSet
    (fun z _ => (d.sm (z,p)).left_var.diff.hasFDerivAt.hasFDerivWithinAt) inj]
  refine setIntegral_congr_fun hc.measurableSet fun z hz => ?_
  change |d.j z p| * (a (d.W z p) * f (r (d.W z p) p)) = f z * d.inflate a z p
  rw [abs_of_pos (hi z hz).2, (hi z hz).1.2, inflate]
  rarith

theorem mix_int_aux {a : Desk → ℝ} {b : V 2 → Desk → ℝ} (hc : IsCompact K)
    (ha : ∀ z ∈ K, Sm a z) (hb : ∀ z ∈ K, Sm (Function.uncurry b) (0,z)) :
    mixed (fun p => ∫ z in K, a z * b p z) = ∫ z in K, a z * mixed (fun p => b p z) := by
  refine (mixed_integral hc fun z hz => ?_).trans (setIntegral_congr_fun hc.measurableSet
    fun z hz => mixed_cmul (hb z hz).left_var (a z))
  exact (sm_snd.into (ha z hz)).mul (hb z hz)

theorem transpose (hc : IsCompact K) (hK : K ⊆ d.U) (ha : Test a (interior K))
    {f : Desk → ℝ} (hf : ∀ z ∈ K, Sm f z) :
    (∫ z in K, a z * mixed (fun p => f (r z p))) = ∫ z, d.T a z * f z := by
  rw [← mix_int_aux (b := fun p z => f (r z p)) hc (fun _ _ => ha.sm) (fun z hz =>
    ((d.sm_r z (hK hz)).into (hf _ (by simpa [d.r_zero (hK hz)]))).swap)]
  refine (mixed_congr (d.cv hc hK ha f)).trans ?_
  rw [mix_int_aux (b := fun p z => d.inflate a z p) hc hf (fun _ _ => (d.sm_inf ha _).swap)]
  exact (setIntegral_congr_fun hc.measurableSet fun z _ => mul_comm _ (d.T a z)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz =>
      mul_eq_zero_of_left (by_contra fun hn => hz (interior_subset (ha.support (d.T_supp hn)))) _)

variable {f g : Desk → V 2 → ℝ}

def first (r : Desk → V 2 → Desk) (f : Desk → V 2 → ℝ) (z : Desk) (y) :=
  mixed fun p => f (r z p) y

/-- Reading: mixed derivatives in sender sky (after turning), then receiver sky. -/
def reading (r : Desk → V 2 → Desk) (f : Desk → V 2 → ℝ) (z : Desk) :=
  mixed (first r f z)

theorem sm_first (hz : z ∈ d.U) (hf : Sm (Function.uncurry f) (z,0)) :
    Sm (Function.uncurry (first r f)) (z,0) := by
  have hf' : Sm (Function.uncurry f) (r z 0, 0) := by rwa [d.r_zero hz]
  have h : Sm (fun t => f (r t.1.1 t.2) t.1.2) ((z,(0:V 2)),0) :=
    ((((sm_fst (z := ((z,(0:V 2)),(0:V 2)))).fst.prodMk sm_snd).into (d.sm_r z hz)).prodMk sm_fst.snd).into hf'
  exact h.right_mixed

theorem sm_reading (hz : z ∈ d.U) (hf : Sm (Function.uncurry f) (z,0)) :
    Sm (reading r f) z :=
  (d.sm_first hz hf).right_mixed

theorem reading_sub (hz : z ∈ d.U) (hf : Sm (Function.uncurry f) (z,0))
    (hg : Sm (Function.uncurry g) (z,0)) :
    reading r (f-g) z = reading r f z - reading r g z := by
  refine (mixed_congr ?_).trans (mixed_sub (d.sm_first hz hf).right_var (d.sm_first hz hg).right_var)
  rw [← d.r_zero hz] at hf hg
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hf.eventually.and hg.eventually)] with y h
  exact mixed_sub ((d.sm_r z hz).right_var.into h.1.left_var)
    ((d.sm_r z hz).right_var.into h.2.left_var)

theorem identity (hs : IsOpen s) (hu : s ⊆ d.U) (ha : Test a s)
    (hf : ∀ z ∈ s, Sm (Function.uncurry f) (z,0)) :
    (∫ z, a z * reading r f z) = mixed (fun y => ∫ z, d.T a z * f z y) := by
  obtain ⟨K,hc,hsupp,hK⟩ := exists_compact_between ha.compact hs ha.support
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm.trans ?_
  · exact fun z hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (fun h => hz (interior_subset (hsupp h)))) _
  refine (mix_int_aux (b := fun y z => first r f z y) hc (fun _ _ => ha.sm)
    (fun z hz => (d.sm_first (hu (hK hz)) (hf z (hK hz))).swap)).symm.trans (mixed_congr ?_)
  have h : ∀ᶠ y in 𝓝 0, ∀ z ∈ K, Sm (fun z => f z y) z :=
    hc.eventually_forall_of_forall_eventually fun z hz =>
      (hf z (hK hz)).swap.eventually.mono fun _ h => h.right_var
  have e := h.mono fun y g => d.transpose (f := fun z => f z y)
    hc (hK.trans hu) (ha.tsupp.mono hsupp) g
  exact e

end

end Turner

/-! ## The tested gain distribution -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

namespace Contact

variable {I : Type} [Fintype I] {K : Desk → V 2 → ℝ} {r : Desk → V 2 → Desk}
  (c : Contact I K r) (d : Turner r)

theorem t_mem : c.t₀ ∈ c.J := mem_of_mem_nhds c.mem

theorem x_mem : c.X 0 c.t₀ ∈ tsupport c.C :=
  subset_tsupport _ fun e => c.couples (by rw [e, zero_dotProduct])

def Global := ∀ x, Sm c.Z x

include c in
/-- Reduction: can make Z globally smooth. -/
theorem globalize : ∃ c : Contact I K r, c.Global := by
  obtain ⟨Z,h,e⟩ := global_sm c.test_C.compact c.sm_Z
  refine ⟨{ c with
    Z := Z
    sm_Z := fun x _ => h x
    elliptic := ?_
    center := ((e _ c.x_mem).self_of_nhds.trans c.center)
    cross := ?_
    shape := ?_
    kernel := ?_ }, h⟩
  · intro x hx p hp
    have u : (fun x => p ⬝ᵥ (Z x).2) =ᶠ[𝓝 x] fun x => p ⬝ᵥ (c.Z x).2 :=
      (e x hx).mono fun _ g => by simp only [g]
    have a : grad (fun x => p ⬝ᵥ (Z x).2) x = grad (fun x => p ⬝ᵥ (c.Z x).2) x :=
      funext fun i => (u.pd i).self_of_nhds
    rw [a]
    exact c.elliptic x hx p hp
  · have g : (fun y => (Z (c.X y c.t₀)).2) =ᶠ[𝓝 0] fun y => (c.Z (c.X y c.t₀)).2 :=
      ((c.sm_X _ c.t_mem).left_var.cd.continuousAt.eventually (e _ c.x_mem)).mono
        fun _ => congrArg Prod.snd
    rw [g.fderiv_eq]
    exact c.cross
  · intro t ht hx
    rw [(e _ hx).self_of_nhds]
    exact c.shape t ht hx
  · obtain ⟨S,hS,g⟩ := c.kernel
    refine ⟨S,hS,fun a ha => ?_⟩
    have eq : (fun x => a (Z x) • c.C x) = fun x => a (c.Z x) • c.C x := by
      funext x
      by_cases hx : x ∈ tsupport c.C
      · rw [(e x hx).self_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, smul_zero]
    rw [eq]
    exact g a ha

def F (a) := mixed (fun y => dotPair (c.u y) a)

theorem mixed_le (f : V 2 → ℝ) : ‖mixed f‖ ≤ jnorm 2 f 0 := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (jnorm_le_iff (f := f) (x := 0) |>.mp le_rfl 2 (le_refl _))

theorem continuous_F : ContinuousTest c.F c.Ω := by
  have h : ∀ᶠ y in 𝓝 0, ContinuousTest (dotPair (c.u y)) c.Ω :=
    c.weak.mono fun _ => continuousTest_dot
  refine .of_halo c.isOpen (fun _ _ ha hb => ?_) (fun _ ha z => ?_) (fun x hx a ha => ?_)
  · exact (mixed_congr (h.mono fun _ g => g.add ha hb)).trans
      (mixed_add (c.tested _ ha) (c.tested _ hb))
  · exact (mixed_congr (h.mono fun _ g => g.smul ha z)).trans (mixed_cmul (c.tested _ ha) z)
  · have j := param_jets (L := fun y => dotPair (c.u y)) h
      (fun _ g => (c.tested _ g).cd) (ha.btest (c.isOpen.mem_nhds hx)) 0 tendsto_const_nhds 2
    exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (mixed_le _))).trans
      (Budget.bound_base.mp j.bound)

def P (a : Desk → ℝ) (x) := a (c.Z x) • c.C x
def response (a) := c.F (c.P a)
def gain (a) := c.response (d.T a)

theorem test_P {a : Desk → ℝ} (ha : Test a univ) : Test (c.P a) (tsupport c.C) :=
  c.test_C.tsupp.smul_left fun x hx => (c.sm_Z x hx).into ha.sm

theorem continuous_response : ContinuousTest c.response univ := by
  have h := c.continuous_F.mono c.test_C.support
  refine .of_halo isOpen_univ (fun a b ha hb => ?_) (fun a ha z => ?_) (fun _ _ a ha => ?_)
  · refine (congrArg c.F ?_).trans (h.add (c.test_P ha) (c.test_P hb))
    exact funext fun _ => add_smul _ _ _
  · refine (congrArg c.F ?_).trans (h.smul (c.test_P ha) z)
    exact funext fun _ => mul_smul _ _ _
  · exact (c.test_C.tsupp.btest.smul_left fun x hx =>
      ((ha.btest univ_mem).cb _).comp (c.sm_Z x hx).cnear).bound_continuous h

theorem continuous_gain : ContinuousTest (c.gain d) univ :=
  .of_halo isOpen_univ
    (fun _ _ ha hb => (congrArg c.response (d.add ha hb)).trans
      (c.continuous_response.add (d.test ha) (d.test hb)))
    (fun _ ha z => (congrArg c.response (d.smul ha z)).trans
      (c.continuous_response.smul (d.test ha) z))
    fun _ _ _ ha => (d.btest (ha.btest univ_mem)).bound_continuous c.continuous_response

def Upper (σ : ℝ) (L : (Desk → ℝ) → ℝ) :=
  ∃ V ∈ 𝓝 (0 : Desk), ∃ B : ℝ, 0 ≤ B ∧
    ∀ a, Test a {z ∈ V | z.2 ≠ 0} → (∀ z, 0 ≤ a z) → σ * L a ≤ B * ∫ z, a z

/-- How a one-sided bound on the gains would give an upper bound
for the tested gain distribution off axis. -/
theorem upper_of {σ M : ℝ} (h : ∀ᶠ z : Desk in 𝓝 0,
    z.2 ≠ 0 → σ * Turner.reading r K z ≤ M) :
    Upper σ (c.gain d) := by
  let B := max 0 (M - σ * Turner.reading r c.err 0 + 1)
  have eb : ∀ᶠ z in 𝓝 0, M - σ * Turner.reading r c.err z ≤ B :=
    (continuousAt_const.sub (continuousAt_const.mul
      (d.sm_reading (mem_of_mem_nhds d.nhd) c.sm_err).cd.continuousAt)).eventually
      (ge_mem_nhds ((lt_add_one _).trans_le (le_max_right _ _)))
  have g : ∀ᶠ z : Desk in 𝓝 0, z.2 ≠ 0 →
      Sm (Function.uncurry (K - c.err)) (z,0) ∧ σ * Turner.reading r (K - c.err) z ≤ B := by
    filter_upwards [d.nhd, h, eb, c.sm_K,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually c.sm_err.eventually]
      with z hz h eb g e n
    refine ⟨(g n).sub e, ?_⟩
    rw [d.reading_sub hz (g n) e, mul_sub]
    exact (sub_le_sub (h n) le_rfl).trans eb
  obtain ⟨S,hS,H⟩ := c.kernel
  obtain ⟨V,hV,ho,h0⟩ := mem_nhds_iff.mp (inter_mem hS (inter_mem d.nhd g))
  refine ⟨V, ho.mem_nhds h0, B, le_max_left _ _, fun a ha p => ?_⟩
  let U := {z ∈ V | z.2 ≠ 0}
  have o : IsOpen U := ho.inter (isOpen_ne_fun continuous_snd continuous_const)
  have s : ∀ z ∈ U, Sm (Function.uncurry (K - c.err)) (z,0) :=
    fun _ hz => ((hV hz.1).2.2 hz.2).1
  have u : U ⊆ d.U := fun _ hz => (hV hz.1).2.1
  have eq : (∫ z, a z * Turner.reading r (K - c.err) z) = c.gain d a :=
    (d.identity o u ha s).trans (mixed_congr (H _ ((d.test ha).mono
      fun _ hz => ⟨(hV hz.1).1,hz.2⟩)))
  have i : Integrable (fun z => a z * Turner.reading r (K - c.err) z) :=
    (ha.smul_right fun z hz => d.sm_reading (u hz) (s z hz)).integrable
  rw [← eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (i.const_mul _) (ha.integrable.const_mul _) fun z => ?_
  change σ * (a z * _) ≤ B * a z
  by_cases n : a z = 0
  · rw [n, zero_mul, mul_zero, mul_zero]
  have hz := ha.support (subset_tsupport _ n)
  rw [mul_left_comm, mul_comm B]
  exact mul_le_mul_of_nonneg_left ((hV hz.1).2.2 hz.2).2 (p z)

/-! ## Source asymptotic after mixed derivative

Unify ray and smooth sources for this step.
-/

open Stab.Laser (Scale)

theorem tone_bound (L : Projection) (k z : Hy ℝ) : tone L k z ≲ 1 := by
  have : ‖tone L k z‖ ≲ ‖L‖ :=
    Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro
      simpa only [tone, norm_wave, mul_one] using L.le_opNorm (Distr.wave k z)))
  ugrow [this]

section
open Ultra.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.dot {x : E} {f g : E → I → ℝ} (hf : Sm f x) (hg : Sm g x) :
    Sm (fun y => f y ⬝ᵥ g y) x :=
  (hf.clm dotDual.toContinuousLinearMap).clm_apply hg

omit [NormedSpace ℝ E] in
theorem int_bound {s : Set E} (hs : IsCompact s) {f : Hy (E → ℝ)} {v : Hy ℝ}
    (h : ∀ x ∈ s, ∀ y : Hy E, Ev (y ∈ s) → Near (𝓝 x) y → f y ≲ v) :
    (∫ z in s, f z) ≲ v := by
  have : ‖∫ z in s, f z‖ ≲[Budget.base] v := by
    refine bound_integral_set (μ := volume) (g := f) hs.measurableSet hs.measure_lt_top.ne
      (.of_forall rfl) fun y hy => ?_
    obtain ⟨x,hx,hn⟩ := hs.exists_near hy
    ugrow [h x hx y hy hn]
  ugrow [this]

structure Source (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type) [Fintype I] where
  J : Set E
  X : E × V 2 → V 4
  D : E × V 2 → I → ℝ
  compact : IsCompact J
  sm_X : ∀ t ∈ J, Sm X (t,0)
  sm_D : ∀ t ∈ J, Sm D (t,0)

namespace Source

variable (s : Source E I) {φ : V 4 → ℝ} {a : V 4 → I → ℝ} {t : E} {U : Set (V 4)}

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def data (a : V 4 → I → ℝ) (z) := a (s.X z) ⬝ᵥ s.D z
def creaseX (φ : V 4 → ℝ) (t) := crease (fun y => φ (s.X (t,y)))
def mark (φ : V 4 → ℝ) (a) (t) := s.creaseX φ t * s.data a (t,0)

theorem sm_data (ha : Test a U) (ht : t ∈ s.J) : Sm (s.data a) (t,0) :=
  ((s.sm_X t ht).into ha.sm).dot (s.sm_D t ht)

theorem sm_crease (hp : ∀ x, Sm φ x) (ht : t ∈ s.J) : Sm (s.creaseX φ) t :=
  ((s.sm_X t ht).into (hp _)).crease

theorem sm_mark (hp : ∀ x, Sm φ x) (ha : Test a U) (ht : t ∈ s.J) :
    Sm (s.mark φ a) t :=
  (s.sm_crease hp ht).mul (s.sm_data ha ht).left_var

def Hits (φ : V 4 → ℝ) (U : Set (V 4)) :=
  ∀ t ∈ s.J, s.X (t,0) ∈ U → s.creaseX φ t ≠ 0 → φ (s.X (t,0)) = 0

def recv (a) (t) := mixed (fun y => s.data a (t,y))
def crook (φ : V 4 → ℝ) (a) (t) := joint (fun y => φ (s.X (t,y))) (fun y => s.data a (t,y))
def echo (L : Projection) (k : ℝ) (φ : V 4 → ℝ) (a) (t) :=
  tone L k (φ (s.X (t,0))) * s.recv a t +
    k * (tone (turn L) k (φ (s.X (t,0))) * s.crook φ a t)

theorem decomp (hp : ∀ x, Sm φ x) (h : s.Hits φ U)
    (ha : Test a U) (L : Projection) (k : ℝ) (ht : t ∈ s.J) :
    s.recv (sound L k φ a) t + k^2 * L 1 * s.mark φ a t =
      s.echo L k φ a t := by
  have e : tone L k (φ (s.X (t,0))) * s.mark φ a t = L 1 * s.mark φ a t := by
    by_cases hx : s.X (t,0) ∈ U
    · by_cases hz : s.creaseX φ t = 0
      · rw [mark, hz, zero_mul, mul_zero, mul_zero]
      rw [h t ht hx hz]
      simp [tone, Distr.wave]
    have hz : a (s.X (t,0)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun g => hx (ha.support g)
    simp only [mark, data, hz, zero_dotProduct, mul_zero]
  have eq : s.recv (sound L k φ a) t =
      s.echo L k φ a t - k^2 * (tone L k (φ (s.X (t,0))) * s.mark φ a t) :=
    (mixed_congr (.of_forall fun _ => smul_dotProduct ..)).trans
      (mixed_tone ((s.sm_X t ht).right_var.into (hp _)) (s.sm_data ha ht).right_var L k)
  rw [eq, e, ← mul_assoc, sub_add_cancel]

theorem cb_data [FiniteDimensional ℝ E] {a : Hy (V 4 → I → ℝ)}
    (ha : BTest a U) (ht : t ∈ s.J) : CB .base (s.data a) (t,0) 1 :=
  (CB.bilinear dotDual.toContinuousLinearMap
    ((ha.cb _).comp (s.sm_X t ht).cnear) (s.sm_D t ht).cb).one_mul

end

def readout (a) (y) := ∫ t in s.J, s.data a (t,y)
def lead (φ : V 4 → ℝ) (a) := ∫ t in s.J, s.mark φ a t

theorem sm_readout (ha : Test a U) : Sm (s.readout a) 0 :=
  sm_avg s.compact fun _ ht => (s.sm_data ha ht).swap

theorem split (hp : ∀ x, Sm φ x) (h : s.Hits φ U)
    (ha : Test a U) (L : Projection) (k : ℝ) :
    mixed (s.readout (sound L k φ a)) + k^2 * L 1 * s.lead φ a =
      ∫ t in s.J, s.echo L k φ a t := by
  have hd := ha.sound (fun x _ => hp x) L k
  unfold readout
  rw [mixed_integral (a := fun y t => s.data (sound L k φ a) (t,y)) s.compact
    (fun _ ht => (s.sm_data hd ht).swap),
    lead, ← integral_const_mul, ← integral_add]
  · exact setIntegral_congr_fun s.compact.measurableSet fun _ => s.decomp hp h ha L k
  · exact ContinuousOn.integrableOn_compact s.compact fun _ ht =>
      (s.sm_data hd ht).right_mixed.cd.continuousAt.continuousWithinAt
  · exact (ContinuousOn.integrableOn_compact s.compact fun _ ht =>
      (s.sm_mark hp ha ht).cd.continuousAt.continuousWithinAt).const_mul _

variable [FiniteDimensional ℝ E] {a : Hy (V 4 → I → ℝ)}

theorem bound_lead (hp : ∀ x, Sm φ x) (ha : BTest a U) : s.lead φ a ≲ 1 := by
  refine int_bound s.compact fun t ht _ _ hn => ?_
  have g : CB .base (s.mark φ a) t 1 :=
    (s.sm_crease hp ht).cb.mul (s.cb_data ha ht).left_v
  ugrow [g.val hn]

theorem bound_error (hp : ∀ x, Sm φ x) (h : s.Hits φ U)
    (ha : BTest a U) (L : Projection) (τ : Scale) :
    mixed (s.readout (sound L τ.K φ a)) + τ.K^2 * L 1 * s.lead φ a ≲ τ.K := by
  have e := ha.ev.mono fun g => s.split hp h g L τ.K
  have b : (∫ t in s.J, s.echo L τ.K φ a t) ≲ τ.K := by
    refine int_bound s.compact fun t ht z _ hn => ?_
    have b : CB .base (s.recv a) t 1 := (s.cb_data ha ht).right_mixed
    have g : CB .base (s.crook φ a) t 1 :=
      ((s.sm_X t ht).into (hp _)).cb.joint (s.cb_data ha ht)
    unfold echo
    ugrow [b.val hn, g.val hn, τ.K_sub, tone_bound L τ.K (φ (s.X (z,0))),
      tone_bound (turn L) τ.K (φ (s.X (z,0)))]
  ugrow [e, b]

end Source

end

def ray : Source ℝ I where
  J := c.J
  X z := c.X z.2 z.1
  D z := c.D z.2 z.1
  compact := c.compact
  sm_X _ ht := (c.sm_X _ ht).swap
  sm_D _ ht := (c.sm_D _ ht).swap

def tint : Source (V 4) I where
  J := tsupport c.C
  X z := z.1
  D z := c.b z.2 z.1
  compact := c.test_C.compact
  sm_X _ _ := sm_fst
  sm_D _ ht := (c.sm_b _ (c.test_C.support ht)).swap

theorem emission {a : V 4 → I → ℝ} (ha : Test a (tsupport c.C)) :
    c.F (lapp c.l a) = mixed (c.ray.readout a) + mixed (c.tint.readout a) := by
  refine (mixed_congr ?_).trans (mixed_add (c.ray.sm_readout ha) (c.tint.sm_readout ha))
  filter_upwards [c.wave a (ha.mono c.test_C.support)] with y h
  rw [h]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    (show a x ⬝ᵥ c.b y x = 0 by
      rw [image_eq_zero_of_notMem_tsupport (fun g => hx (ha.support g)), zero_dotProduct])).symm

theorem crease_const (v : ℝ) : crease (fun _ => v) = 0 := by simp [crease, pd]

theorem tint_crease (φ t) : c.tint.creaseX φ t = 0 :=
  crease_const (φ t)

theorem tint_lead (φ a) : c.tint.lead φ a = 0 := by
  simp [Source.lead, Source.mark, c.tint_crease]

def front (p : V 2) (z : Desk) := p ⬝ᵥ z.2
def pulse (p : V 2) (x) := front p (c.Z x)

theorem sm_front (p z) : Sm (front p) z := (Sm.const p).dot sm_snd

variable {c} (h : c.Global) {p : V 2}

theorem ray_hits (p) : c.ray.Hits (c.pulse p) (tsupport c.C) := by
  intro t ht hx _
  change p ⬝ᵥ (c.Z (c.X 0 t)).2 = 0
  rw [(c.shape t ht hx).1, dotProduct_zero]

namespace Global

include h

theorem sm_pulse (p x) : Sm (c.pulse p) x :=
  (h x).into (sm_front p _)

variable {a : Hy (V 4 → I → ℝ)}

theorem error (ha : BTest a (tsupport c.C)) (p : V 2) (L : Projection) (τ : Scale) :
    c.F (lapp c.l (sound L τ.K (c.pulse p) a))
      + τ.K^2 * L 1 * c.ray.lead (c.pulse p) a ≲ τ.K := by
  have sp := h.sm_pulse p
  have e := ha.ev.mono fun g => c.emission (g.sound (fun x _ => sp x) L τ.K)
  have a₁ := c.ray.bound_error sp (ray_hits p) ha L τ
  have a₂ := c.tint.bound_error sp
    (fun t _ _ g => absurd (c.tint_crease _ t) g) ha L τ
  simp only [tint_lead, mul_zero, add_zero] at a₂
  exact (a₁.add a₂).congr (e.mono fun h => by rw [h, add_right_comm]) (.of_forall rfl)

theorem src (τ : Scale) (p : V 2) (ha : Amp univ (tsupport c.C) a) (L : Projection) :
    c.F (lapp c.l (sound L τ.K (c.pulse p) a)) ≲ τ.K * τ.K := by
  have b : BTest a (tsupport c.C) :=
    .of_compact c.test_C.compact
      (ha.on_k.mono fun g => (subset_tsupport _).trans g.support) ha.cb
  ugrow [h.error b p L τ, c.ray.bound_lead (h.sm_pulse p) b, τ.K_sub]

/-! ## Gain asymptotic using the elliptic estimate -/

theorem sm_inv (hp : p ≠ 0) (x) (hx : x ∈ tsupport c.C) :
    Sm (fun y => (psym c.l (c.pulse p) y)⁻¹) x :=
  (psym_sm (c.sm_l x (c.test_C.support hx)) (h.sm_pulse p x)).inv (c.elliptic x hx p hp)

theorem ell_test (hp : p ≠ 0) :
    EllTest (tsupport c.C) c.l (c.pulse p) c.F := by
  have g := c.continuous_F.mono c.test_C.support
  refine ⟨c.test_C.compact, fun x hx => (c.sm_l x (c.test_C.support hx)).cb,
    fun x _ => (h.sm_pulse p x).cb, fun x hx => (h.sm_inv hp x hx).cb,
    .of_forall fun x hx => c.elliptic x hx p hp, .of_forall g, ?_⟩
  obtain ⟨k,C,hb⟩ := g.bound_compact c.test_C.compact
  exact ⟨k,C,by ugrow [],ev_const.mpr hb⟩

omit h in
theorem resolve (τ : Scale) {x y : Hy ℝ} {c z : ℝ}
    (h : x - (τ.K * τ.K)⁻¹ * y ≺ 1)
    (e : y + τ.K^2 * c * z ≲ τ.K) :
    Near (𝓝 (-(c * z))) x := by
  rw [near_nhds_iff]
  simp only [Real.dist_eq, sub_neg_eq_add]
  have eq : Ev (x + c * z = x - (τ.K * τ.K)⁻¹ * y +
      (τ.K * τ.K)⁻¹ * (y + τ.K^2 * c * z)) := by
    filter_upwards [τ.K_pos] with _ h
    rw [mul_add, sq, mul_assoc _ c z, inv_mul_cancel_left₀ (mul_ne_zero h.ne' h.ne')]
    abel
  ugrow [h,e,eq,τ.K_sub]

theorem receiver (hp : p ≠ 0) {a : V 4 → I → ℝ}
    (ha : Test a (tsupport c.C)) (L : Projection) :
    Tendsto (fun k => c.F (sound L k (c.pulse p) a)) atTop
      (𝓝 (-(L 1 * c.ray.lead (c.pulse p) (back c.l (c.pulse p) a)))) := by
  have b : Amp univ (tsupport c.C) a :=
    ⟨ev_const.mpr (ha.mono (subset_inter (subset_univ _) (Subset.refl _))), fun _ _ => ha.sm.cb⟩
  refine tendsto_iff_near.mpr fun k hk => ?_
  let τ : Scale := ⟨k,huge_zero_iff.mpr hk⟩
  exact resolve τ ((h.ell_test hp).leading (fun g => h.src τ p g) b L)
    (h.error (ha.back (h.sm_inv hp)).btest p L τ)

theorem via_sender (hp : p ≠ 0) {a : Desk → ℝ} (ha : Test a univ) (L : Projection) :
    Tendsto (fun k => c.response (sound L k (front p) a)) atTop
      (𝓝 (-(L 1 * c.ray.lead (c.pulse p) (back c.l (c.pulse p) (c.P a))))) :=
  (h.receiver hp (c.test_P ha) L).congr fun _ =>
    congrArg c.F (funext fun _ => (mul_smul _ _ _).symm)

theorem gain_limit (hp : p ≠ 0) {a : Desk → ℝ} (ha : Test a univ) (L : Projection) :
    Tendsto (fun k => k⁻¹^2 * c.gain d (sound L k (front p) a)) atTop
      (𝓝 (L 1 * c.ray.lead (c.pulse p)
        (back c.l (c.pulse p) (c.P (d.creased (front p) * a))))) := by
  have a₀ := d.test ha
  have a₁ := d.test_splice (sm_front p) ha
  have a₂ : Test (d.creased (front p) * a) univ :=
    ha.smul_left (fun _ _ => d.sm_creased (sm_front p) _)
  have i : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have g := (((i.pow 2).mul (h.via_sender hp a₀ L)).add
    (i.mul (h.via_sender hp a₁ (turn L)))).sub (h.via_sender hp a₂ L)
  rw [show (0:ℝ)^2 = 0 by norm_num, zero_mul, zero_mul, add_zero, sub_neg_eq_add, zero_add] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [gain,d.T_sound (sm_front p) ha]
  have sp : ∀ z ∈ univ, Sm (front p) z := fun _ _ => sm_front ..
  have t₀ := a₀.sound sp L k
  have t₁ := a₁.sound sp (turn L) k
  have t₂ := a₂.sound sp L k
  have h := c.continuous_response
  rw [h.sub (t₀.add (t₁.const_smul k)) (t₂.const_smul _),
    h.add t₀ (t₁.const_smul k), h.smul t₁, h.smul t₂, smul_eq_mul, smul_eq_mul]
  rw [mul_sub, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hk.ne'), mul_add, ← inv_pow,
    sq, mul_assoc k⁻¹ k⁻¹ (k * _), inv_mul_cancel_left₀ hk.ne']

end Global

variable (c)

def locus (t) := c.Z (c.X 0 t)

/-- The angular gain symbol along the ray. -/
def H (p : V 2) (t) :=
  c.ray.mark (c.pulse p) (back c.l (c.pulse p) c.C) t * d.creased (front p) (c.locus t)

theorem H_eq (p : V 2) (t) :
    c.H d p t =
      (c.C (c.X 0 t) ⬝ᵥ c.D 0 t) * d.creased (front p) (c.locus t) *
        (c.ray.creaseX (c.pulse p) t * (psym c.l (c.pulse p) (c.X 0 t))⁻¹) := by
  rw [H, Source.mark, Source.data, back, smul_dotProduct, smul_eq_mul]
  rw [show c.ray.X (t,0) = c.X 0 t from rfl, show c.ray.D (t,0) = c.D 0 t from rfl]
  rarith

theorem H_off (p t) (ht : c.X 0 t ∉ tsupport c.C) : c.H d p t = 0 := by
  rw [c.H_eq, image_eq_zero_of_notMem_tsupport ht, zero_dotProduct, zero_mul, zero_mul]

theorem H_zero (t) : c.H d 0 t = 0 := by
  simp [c.H_eq, Source.creaseX, pulse, front, crease_const]

theorem H_mul (p) (a : Desk → ℝ) (t) :
    c.ray.mark (c.pulse p) (back c.l (c.pulse p) (c.P (d.creased (front p) * a))) t =
      a (c.locus t) * c.H d p t := by
  simp only [H, Source.mark, Source.data, back, P, Pi.mul_apply, smul_dotProduct, smul_eq_mul]
  have eq : c.Z (c.ray.X (t,0)) = c.locus t := rfl
  rw [eq]
  rarith

def beep (p : V 2) (k : ℝ) (z) := Real.cos (k * front p z)

theorem beep_zero (k z) : beep 0 k z = 1 := by simp [beep, front]

theorem beep_eq (p k z) : beep p k z = tone Complex.reCLM k (front p z) := by
  unfold tone Distr.wave
  rw [mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I]
  exact (Complex.exp_ofReal_mul_I_re _).symm

theorem sm_beep (p k z) : Sm (beep p k) z := by
  rw [funext (beep_eq p k)]
  exact (sm_front ..).tone ..

variable {c}

namespace Global
include h

theorem sm_locus (t) (ht : t ∈ c.J) : Sm c.locus t :=
  (c.sm_X t ht).right_var.into (h _)

theorem sm_H (p t) (ht : t ∈ c.J) : Sm (c.H d p) t := by
  by_cases hp : p = 0
  · rw [hp,funext (c.H_zero d)]
    exact .const _
  exact (c.ray.sm_mark (h.sm_pulse p) (c.test_C.tsupp.back (h.sm_inv hp)) ht).mul
    ((h.sm_locus t ht).into (d.sm_creased (sm_front p) _))

/-- High-frequency asymptotic of the fully differentiated gain distribution
on sender tests modulated normal to the contact. -/
theorem asymptotic {a : Desk → ℝ} (ha : Test a univ) (p) :
    Tendsto (fun k => k⁻¹^2 * c.gain d (beep p k * a)) atTop
      (𝓝 (∫ t in c.J, a (c.locus t) * c.H d p t)) := by
  by_cases hp : p = 0
  · subst p
    have g := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).mul_const (c.gain d a)
    have bz (k) : beep 0 k = 1 := funext (beep_zero k)
    simpa [H_zero, bz] using g
  have g := h.gain_limit d hp ha Complex.reCLM
  rw [show Complex.reCLM 1 = 1 by simp, one_mul] at g
  simp only [Source.lead,H_mul] at g
  refine g.congr fun k => ?_
  rw [funext (beep_eq p k)]
  rfl

end Global

end Contact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
