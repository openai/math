module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ImplPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WC
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.CompareDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI

/-!
# Regularity and variation of operators

On World the coefficients are symbols. The principal gains one
derivative of smallness via interpolation. Along plotted arcs the
coefficients commute with the arc jets. Reading the dual components:

* prices for the canonical metric wave coefficient variation;
* variation of the characteristic form at a null covector;
* identifying the operator for a varied wave equation.

Also read the Lie action and Ricci in the complex jet ring.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Price VDom

open ER DualNumber
open scoped Accelerate Reckon.DualCache
open Ep (K)

variable [Epoch]
variable {x : ℋ (X 4)} {a d : ℝ} {b δ : ℋ Base} {c : ℋ GFix}

open Ret Scale Wave

/-! ### Operators for Ret

Use `WC` (from `Canon.Impl.Wave`): coefficient formulas are polynomial
given inverse and normalizer. Lift `Base.Regular` to `Good` for all
three waves, which have a common principal part. For `Gentle`,
estimate the variation of this principal part in space-time by change
in the metric and reprice.
-/

namespace Base.Regular

variable [ladder : Ladder]
include ladder

private def symRel (x : ℋ (X 4)) : PolyRel World4 ℝ ℝ where
  rel _ f _ := K.Sym Ep.l 0 (fun y => f (inferInstance, y)) x
  zero _ := Gauge.Sym.zero
  rat _ := Gauge.Sym.kfixed _
  add := Gauge.Sym.add
  mul := Gauge.Sym.kmul₀

variable (h : Base.Regular b) (hx : World x)
include h hx

lemma pd_g (i) : K.Sym Ep.l 0 (pd i b.g) x :=
  reprice (hx.near (by price))
    (fun y hy => ((h.g y hy).kpd i).kcost (by price))
    (fun y hy => (h.grad y hy).coord i)

lemma pd_a (i) : K.Sym Ep.l 0 (pd i b.a) x :=
  reprice (hx.near (by price))
    (fun y hy => ((h.a y hy).kpd i).kcost (by price))
    (fun y hy => (h.grad_a y hy).coord i)

lemma ppd_g (i j) : K.Sym Ep.l 0 (pd i (pd j b.g)) x :=
  reprice (hx.near (by price))
    (fun _ hy => (h.pd_g hy j).kpd i)
    (fun y hy => ((h.hes y hy).coord i).coord j)

lemma input_sym (k) : K.Sym Ep.l 0 (fun y => b.frozen.input b.g y k) x := by
  have e : Ep.z ≤ Ep.l := by price
  rcases k with a | ⟨i, a⟩ | ⟨i, j, a⟩ | (a | ⟨i, a⟩ | - | a)
  · exact ((h.g _ hx).apply a).kcost e
  · exact (h.pd_g hx i).apply a
  · exact (h.ppd_g hx i j).apply a
  · exact ((h.a _ hx).apply a).kcost e
  · exact (h.pd_a hx i).apply a
  · exact (h.lam _ hx).kcost e
  · exact ((h.f _ hx).apply a).kcost e

omit [Epoch] ladder h hx in
private lemma flat_sym {ι : Type} [Fintype ι]
    {p : ℋ (LinearEq ι)} {d a : ℝ}
    (hs : ∀ k, K.Sym d a (fun y => WC.get (p y) k) x) :
    K.Sym d a p x := by
  have t : K.Sym d a (fun y => WC.flatten (p y)) x := Gauge.Sym.pi hs
  simpa using t.clm WC.flatten.symm.toContinuousLinearMap

lemma coeff_sym : K.Sym Ep.l 0 b.p x ∧
    K.Sym Ep.l 0 (b.frozen.xWave b.g) x ∧
    K.Sym Ep.l 0 (b.frozen.cWave b.g) x := by
  let j := fieldAt (b.frozen.input b.g)
  let u := fieldAt (fun y => invTen (b.g y))
  let r := fieldAt (fun y => normalizer (b.g y))
  let P := symRel x
  have hu k : P.rel 0 (fun y => u y k) ((0 : Ten ℝ) k) :=
    ((h.inv_sym hx).apply k).kcost (by price)
  have hr : P.rel 0 r 0 := (h.normalizer_sym hx).kcost (by price)
  refine ⟨flat_sym ?_, flat_sym ?_, flat_sym ?_⟩
  · simp only [p, Frozen.eWave, WC.get_e]
    exact WC.e.polyrel P 0 j 0 (h.input_sym hx) u 0 hu r 0 hr
  · simp only [Frozen.xWave, WC.get_x]
    exact WC.xo.polyrel P 0 j 0 (h.input_sym hx) u 0 hu r 0 hr
  · simp only [Frozen.cWave, WC.get_c]
    exact WC.c.polyrel P 0 j 0 (h.input_sym hx) u 0 hu r 0 hr

lemma gentle : Gentle b.p.prin x := by
  have reg (y : ℋ (X 4)) (hy : World y) : K.Sym Ep.l 0 b.p.prin y :=
    (h.coeff_sym hy).1.fst
  let f : ℋ (X 4 → WP) := fun y => b.p.prin y - b.p.prin x
  have rf (y : ℋ (X 4)) (hy : World y) : K.Sym Ep.l 0 f y :=
    (reg y hy).sub (.const (reg x hx).val)
  have hl : 0.8 * Ep.l ≤ Ep.l := by price
  have s : K.Sym Ep.l (-Ep.l) f x := by
    refine reprice (fun hy => hy) (fun y hy => rf y (hx.near hl hy)) ?_
    intro y hy
    have wy := hx.near hl hy
    apply (h.sound wy).wp_close (h.sound hx)
    refine bd_iff_dom.mpr ((Gauge.dom_segment (s := K.val ^ (0:ℝ)) ?_).trans (by vdom [hy.bd]))
    intro z hz
    have wz : World z := by
      apply hx.near hl (hy.mono_left ?_)
      evt [hz]
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x]
      exact segment_subset_closedBall_left x y hz
    exact ⟨(h.g z wz).uc.diff le_top, fun i => (h.pd_g wz i).val⟩
  have d := s.drift.add (Gauge.Drift.const (b.p.prin x))
  simp only [f, sub_add_cancel] at d
  exact ⟨reg x hx, fun i => (d.kpd i).kmono (by price)⟩

omit hx

lemma good_e : Good b.p :=
  ⟨fun _ hx => (h.coeff_sym hx).1, fun _ => h.gentle, h.hyp, h.lower⟩

lemma good_x : Good (b.frozen.xWave b.g) :=
  ⟨fun _ hx => (h.coeff_sym hx).2.1, fun _ => h.gentle, h.hyp, h.lower⟩

lemma good_c : Good (b.frozen.cWave b.g) :=
  ⟨fun _ hx => (h.coeff_sym hx).2.2, fun _ => h.gentle, h.hyp, h.lower⟩

end Base.Regular

namespace Base

lemma congr_p {c : ℋ Base}
    (hb : Base.Ok b) (hc : Base.Ok c)
    (h : ∀ x : ℋ (X 4), World x → K.Negl (b.pack x - c.pack x))
    (hx : World x) : K.Negl (b.p x - c.p x) := by
  have eq : germ b x = germ c x :=
    rj_unique (hb.state_jet hx) (hx.rj_transfer (fun _ => hb.state) (fun _ => hc.state)
      (fun y hy => negl_map_sub (h y hy) toSheet) (hc.state_jet hx))
  have j : K.RJ x (fun y => WC.flatten (b.p y) - WC.flatten (c.p y)) 0 := by
    intro i
    simp only [Pi.sub_apply, Complex.ofReal_sub, Pi.zero_apply]
    simpa only [eq, sub_self] using! ((hb.lift' hx).eCoeff i).sub ((hc.lift' hx).eCoeff i)
  have ne : K.Negl (WC.flatten (b.p x) - WC.flatten (c.p x)) := j.zero_iff.mp rfl []
  simpa using negl_map_sub ne WC.flatten.symm.toContinuousLinearMap

/-! ### Wave coefficient variation

First read `p`'s coefficients along an arc of base geometries.
Since `velocity` relates the input sheets (`Base.Arc.fields`),
the algebraic formulas commute with it.
-/

namespace Arc

variable {f : ℋ (ℝ → Base)} {gain reset : ℋ ℝ}
variable (A : Arc a b δ f gain reset) (hx : World x)
include A hx

lemma coeffs :
    K.Plot .arc (fun r => (f r).p x) ∧
    K.RJ x (fun y => WC.flatten ((gain • K.pcoeff .arc (fun r => (f r).p) 1) y))
      (sndV (WC.eA dualDiff (paired b δ x))) := by
  let z := WC.eA K.diff4.pi (path f x)
  let q := WC.eA dualDiff (paired b δ x)
  let p : ℋ (ℝ → X 4 → WC.Entry IdS → ℝ) := fun r y => WC.flatten ((f r).p y)
  have j (t) : K.RJ x (p t.val) (evalPi z t) := by
    have e : evalPi z t = WC.eA K.diff4 (germ (f t.val) x) :=
      funext (WC.link_e ((A.good hx).pi_link K.diff4 t))
    rw [e]
    exact ((A.reg _ t.property).lift' hx).eCoeff
  have l : (K.velocity gain reset).vec 0 z q := fun k => by
    simpa only [zero_mul] using! WC.link_e (A.fields hx) k
  obtain ⟨hp, _, hj⟩ := (velocity_rj A.gain_mod A.reset_mod j).mp l
  constructor
  · simpa [p] using (hp []).map WC.flatten.symm.toContinuousLinearMap
  · simp only [zero_mul, zero_smul, sub_zero] at hj
    show K.RJ x _ (sndV q)
    convert hj using 1
    funext inst y
    simp only [p, Pi.smul_apply, pcoeff_apply, pcoeff_map, map_smul]

end Arc

lemma plot_p {b : ℋ (ℝ → Base)}
    (reg : ∀ t : ℋ ℝ, K.Bd 0 t → Base.Ok (b t))
    (close : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 4), World x →
      K.Bd (-0.1) ((b t).g x - (b 0).g x))
    (arc : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => (b t).pack x))
    (hx : World x) :
    K.Plot .arc (fun t => (b t).p x) := by
  have A : Arc 0 (b 0) 0 b 0 0 :=
    ⟨⟨0, .zero⟩, ⟨0, .zero⟩, reg _ .zero, Sized.of_bundle (fun _ _ => Gauge.Sym.zero),
      reg, close, arc, fun _ _ => by simp only [sub_self]; exact .zero,
      fun _ _ => by
        change K.Negl (0 • _ - (0 : Bundle))
        simp only [zero_smul, sub_zero]
        exact .zero⟩
  exact (A.coeffs hx).1

lemma Ok.perturb {c : ℋ Base} (hb : Ok b)
    (h : ∀ y : ℋ (X 4), World y → K.Sym Ep.z (-0.1) (fun z => c.pack z - b.pack z) y) :
    Ok c ∧ ∀ y : ℋ (X 4), World y → K.Bd (-0.1) (c.g y - b.g y) := by
  have close (y : ℋ (X 4)) (hy : World y) : K.Bd (-0.1) (c.g y - b.g y) :=
    (h y hy).kval.fst.fst
  refine ⟨?_, close⟩
  have near (y : ℋ (X 4)) hy := (hb.sound hy).near (by norm_num) (close y hy)
  refine ⟨Sized.of_bundle ?_, fun y hy => (near y hy).det, fun y hy => (near y hy).time, ?_⟩
  · intro y hy
    simpa only [sub_add_cancel] using ((h y hy).kmono (by price)).add (hb.bundle hy)
  · intro y hy
    have hs : K.Bd (-0.1) (c.s y - b.s y) := (h y hy).kval.snd.fst
    vdom [hs, hb.units y hy]

omit [Epoch] in
private lemma spoke {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℋ ℝ} {x v : ℋ F}
    (hk : K.Lo a k) (hx : K.Modt x) (hv : K.Modt v) :
    let f : ℋ (ℝ → F) := fun t => x + (t/k) • v
    K.Plot .arc f ∧ K.Negl (f 0 - x) ∧ K.Negl (k • K.pcoeff .arc f 1 - v) := by
  dsimp only
  simp only [div_eq_mul_inv, ← smul_smul]
  refine ⟨(Plot.const hx).add
    ((K.plot_id _).smul ((Plot.const hk.inv.modt).smul (.const hv))), ?_, ?_⟩
  · simp only [zero_smul, add_zero, sub_self]
    exact .zero
  · apply Negl.congr Negl.zero
    evt [hk.ne_zero] with h
    rw [pcoeff_add, pcoeff_const, pcoeff_arc_smul]
    simp [smul_smul, h]

/-- The arc `b + (t/k) δ` on which `dp` is defined meets the storage
conditions `Arc` with gain `k`, so `dp` lifts to the algebraic variation. -/
lemma dp_jet (hb : Ok b) (hs : Sized δ 0.002) (hx : World x) :
    K.RJ x (fun y => WC.get (b.dp δ y))
      (sndV (WC.eA dualDiff (paired b δ x))) := by
  let k : ℋ ℝ := K.val ^ (10 : ℝ)
  let w : ℋ (ℝ → X 4 → Bundle) := fun t => (t / k) • δ.pack
  let f : ℋ (ℝ → Base) := fun t => ofPack (b.pack + w t)
  suffices Arc 0.002 b δ f k 0 from (this.coeffs hx).2
  have hk : K.Mag 10 k := K.pow_mag _
  have small (t : ℋ ℝ) (ht : K.Bd 0 t) (y : ℋ (X 4)) (hy : World y) :
      K.Sym Ep.z (-0.1) (fun z => (f t).pack z - b.pack z) y := by
    change K.Sym _ _ (fun z => b.pack z + w t z - b.pack z) y
    simp only [add_sub_cancel_left]
    exact ((Gauge.Sym.kconst (ht.div hk.lo)).ksmul (hs.bundle hy)).kmono (by price)
  have near (t : ℋ ℝ) ht := hb.perturb (small t ht)
  have facts (y : ℋ (X 4)) hy :=
    spoke hk.lo (hb.bundle (x := y) hy).kval.modt (hs.bundle hy).kval.modt
  exact ⟨hk.bd.modt, ⟨0, .zero⟩, hb, hs,
    fun t ht => (near t ht).1, fun t ht => (near t ht).2,
    fun y hy => (facts y hy).1, fun y hy => (facts y hy).2.1, fun y hy => (facts y hy).2.2⟩

end Base

namespace Clean
variable [ladder : Ladder]
include ladder

theorem tight' (h : Clean b δ c) (hx : World x) (hd : Ep.z ≤ d)
    (met : K.Sym d a (c.metric b δ) x) :
    K.Sym d (a+d) (c.trim b δ).pack x ∧
    K.Sym d (a+2*d) (b.dp (c.trim b δ)) x := by
  constructor
  · exact ((met.kmono (by price : a ≤ a+d)).prodMk (h.trim_aux hx hd met)).prodMk
      Gauge.Sym.zero
  apply Base.Regular.flat_sym
  have j := Base.dp_jet h.regular.toOk h.trim_size hx
  suffices hj : K.Sym d (a+2*d) (fun y => WC.get (b.dp (c.trim b δ) y)) x from hj.apply
  apply j.sym_iff.mpr
  have f := (Sheet.funded_dual (x := Base.paired b (c.trim b δ) x)).mpr
    ⟨h.regular.funded' hx hd, h.trim_budget' hx hd met⟩
  intro k
  have p := (WC.link_e (f.links ((slope d).dual a)) k).2
  exact JBd.mono p (by
    have : (k.wt : ℝ) ≤ 2 := by exact_mod_cast k.le
    price)

theorem dp' (h : Clean b δ c) (hx : World x) :
    K.Sym Ep.z 0.003 (b.dp (c.trim b δ)) x :=
  (h.tight' hx le_rfl (h.metric_sym hx)).2.kmono (by price)

end Clean

namespace Clean

/-! ### Variation of the characteristic form -/

section
variable {s : Sheet DGerm}

omit [Epoch]

private theorem entry {p : ℋ (LinearEq IdS)}
    (jet : K.RJ x (fun y => WC.get (p y)) (sndV (WC.eA dualDiff s)))
    (good : s.Good) (i j) :
    K.RealJet x (fun y => varied (p.prin y) i j) (unpack s.u i j * s.r).snd := by
  have flip (f : ℋ (X 4 → ℝ)) (a : DGerm)
      (h : K.RealJet x f (-a * s.r).snd) : K.RealJet x (fun y => -f y) (a * s.r).snd := by
    simpa only [neg_mul, TrivSqZeroExt.snd_neg, neg_neg] using h.neg
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [varied, WP.ell, X.cons, WP.d, WP.c, Prod.snd_zero, neg_zero, Pi.zero_apply,
      Prod.fst_zero, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, sub_self, sub_zero,
      good.mul, TrivSqZeroExt.snd_one]
  · exact HasJet.zero
  · exact flip _ _ (jet (.d _))
  · rw [unpack_swap _ _ 0]
    exact flip _ _ (jet (.d _))
  · exact flip _ _ (jet (.c _ _))

/-- Algebraic formula for varied symbol at `k`:
the varied normalizer term (drops out in null directions) minus
the raised variation term. -/
private theorem quad_rep {p : ℋ (LinearEq IdS)}
    (jet : K.RJ x (fun y => WC.get (p y)) (sndV (WC.eA dualDiff s)))
    (good : s.Good) {k : ℋ (X 4)} {v : Four Germ}
    (rep : ∀ i, K.RealJet x (fun _ => k i) (v i)) :
    K.RealJet x (fun y => (varied (p.prin y)).bil k k)
      (Raw.quad s.fst.u v * s.r.snd -
        Raw.quad s.snd.g (Raw.mv s.fst.u v) * s.fst.r) := by
  rw [← Raw.quad_raiseBoth]
  simp only [Raw.quad, Raw.bil, Finset.sum_mul, ← Finset.sum_sub_distrib]
  unfold Mat.bil
  refine RealJet.sum (fun i => RealJet.sum (fun j => ?_))
  have h := ((entry jet good i j).mul (rep i)).mul (rep j)
  rw [TrivSqZeroExt.snd_mul] at h
  have fu : (unpack s.u i j).fst = unpack s.fst.u i j := by rw [good.dual_u]; rfl
  have su : (unpack s.u i j).snd = -unpack (Raw.raiseBoth s.fst.u s.snd.g) i j := by
    rw [good.dual_u]; rfl
  have fr : s.r.fst = s.fst.r := by rw [good.dual_r]; rfl
  rw [fu, su, fr] at h
  convert h using 1
  simp only [smul_eq_mul, op_smul_eq_mul]
  ring

private theorem quad_r {f : ℋ (X 4 → Ten ℝ)} {g : ℋ (X 4 → X 4)}
    {u : Ten Germ} {v : Four Germ} (hf : K.RJ x f u) (hg : K.RJ x g v) :
    K.RealJet x (fun y => Raw.quad (f y) (g y)) (Raw.quad u v) := by
  unfold Raw.quad Raw.bil
  exact RealJet.sum (fun i => RealJet.sum (fun j =>
    RealJet.mul (RealJet.mul (hf _) (hg i)) (hg j)))

end

variable [ladder : Ladder]
include ladder

theorem dp_quad' (h : Clean b δ c) (hx : World x)
    (k : ℋ (X 4)) (modt : K.Modt k)
    (null : K.Negl ((tensor b.g x).inv.bil k k)) :
    let v : ℋ (X 4) := (tensor b.g x).inv.mv k
    K.Negl ((varied ((b.dp (c.trim b δ)).prin x)).bil k k +
      (tensor (c.metric b δ) x).bil v v / ((tensor b.g x).inv 0 0)) := by
  let v := Jr x (fun _ => k)
  let s := Base.paired b (c.trim b δ) x
  let u : ℋ TenF := fun y => invTen (b.g y)
  have jv : K.RJ x (fun _ => k) v := by
    obtain ⟨m, hv⟩ := modt
    exact .of_sym (Gauge.Sym.kconst (d := 0) hv)
  have l := h.regular.lift' hx
  have good : s.Good := Sheet.good_dual.mpr l.good
  have ju : K.RJ x u s.fst.u := l.invTen
  simp only [tensor, ← invTen_unpack, div_eq_mul_inv] at null ⊢
  have hn := (quad_r ju jv).negl_iff.mp null
  have jm : K.RJ x (c.metric b δ) s.snd.g :=
    fun i => h.trim_size.state_jet hx (.g i)
  have jw : K.RJ x (fun y => Raw.mv (u y) k) (Raw.mv s.fst.u v) := by
    intro i
    show K.RealJet _ _ _
    unfold Raw.mv
    exact RealJet.sum (fun j => RealJet.mul (ju _) (jv j))
  have jr : K.RealJet x (fun y => normalizer (b.g y)) s.fst.r := l.r_jet
  have jp := quad_rep (s := s) (Base.dp_jet h.regular.toOk h.trim_size hx) good jv
  apply (jp.add ((quad_r jm jw).mul jr)).negl_iff.mpr
  rw [sub_add_cancel, Jet.coeff_mul_nil, hn, zero_mul]

end Clean

/-! ### Reading a linearized solve over a varying operator -/

section
omit [Epoch]
open ER.WC

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Diff (Fin 4) R)

omit [Algebra ℚ R] in
lemma snd_acc {ι : Type} [Fintype ι] (A : WC.Entry ι → R[ε]) (v : ι → R[ε]) :
    sndV (acc D.onDual A v) = acc D (fstV A) (sndV v) + acc D (sndV A) (fstV v) := by
  funext i
  simp only [sndV, acc, high, low, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
    two_mul, TrivSqZeroExt.fst_add, op_smul_eq_mul, Finset.sum_add_distrib]
  have h (a b c d e f g h : R) :
      (a+b + (c+d)) + (e+f + (g+h)) = (a+c + (e+g)) + (b+d + (f+h)) := by
    rw [add_add_add_comm a, add_add_add_comm e, add_add_add_comm]
  exact h _ _ _ _ _ _ _ _

lemma snd_linF {s : Sheet R[ε]} (good : s.Good) (v : Ten R[ε]) :
    sndV (s.linF D.onDual (Sheet.wave v)) =
      s.fst.linF D (Sheet.wave (sndV v)) - acc D (sndV (eA D.onDual s)) (fstV v) := by
  have fst : fstV (eA D.onDual s) = eA D s.fst :=
    funext (link_e (good.fst_link D))
  rw [← P_e good, ← P_e (Sheet.good_dual.mp good), WC.P, WC.P]
  have e := snd_acc D (eA D.onDual s) v
  rw [fst] at e
  rw [sub_sub, ← e]
  funext i
  rw [sndV, Pi.sub_apply, TrivSqZeroExt.snd_sub]
  rfl

end

/-- Variation of the reduced wave application to a varying wave,
read through `dp` via the coefficient formulas. -/
lemma Base.variation_wave (hb : Ok b) (hs : Sized δ 0.002) (hx : World x)
    {u v : ℋ (WaveField IdS)} {U : Ten DGerm}
    (ju : K.CJ x u (fstV U)) (jv : K.CJ x v (sndV U)) :
    K.CJ x (fun y => ShortWave.P b.p v y - (b.dp δ y).acc u y)
      (sndV ((paired b δ x).linF dualDiff (Sheet.wave U))) := by
  have l := hb.lift' hx
  have j := WC.acc_cj (Base.dp_jet hb hs hx) ju
  rw [snd_linF (s := paired b δ x) (good := Sheet.good_dual.mpr l.good)]
  exact fun i => (l.linFℂ jv i).sub (j i)

/-! ### Lie action in complex fields -/

section
open scoped ER.PolyRel.Tactic
omit [Epoch]

private def act' (b δ : Base) (c : GFix) (u : WaveField IdS) (y : X 4) : Ten ℂ :=
  Raw.J (u y) (grad4 u y)
    (fun i => Complex.ofReal (Raw.z (b.a y) i))
    (fun i => c.v y i)
    (fun i j => grad4 c.v y i j)
    + Complex.ofReal (c.boost b δ y) • u y

-- `actC` goes through real and imaginary parts. Identify with `act'`
-- calculating directly over ℂ, then pass to jets.

private lemma act_proj (b δ : Base) (c : GFix) {u : WaveField IdS} {y : X 4}
    (hu : DifferentiableAt ℝ u y) (P : ℂ →L[ℝ] ℝ) (i) :
    P (act' b δ c u y i) = c.act b δ (fun x => ComplexTest.lift P (u x)) y i := by
  let p := ComplexTest.rel P
  suffices p.rel 1 (fun _ => _) _ by exact this
  unfold act' GFix.act Frozen.J
  simp only [ComplexTest.grad4_map P hu]
  have real x : p.rel 0 (fun _ => Complex.ofReal x) x := rfl
  polyrel <;> rfl

private lemma act_eq (b δ : Base) (c : GFix) {u : WaveField IdS} {y : X 4}
    (hu : DifferentiableAt ℝ u y) :
    act' b δ c u y = c.actC b δ u y :=
  funext fun i => Complex.ext
    (act_proj _ _ _ hu Complex.reCLM i) (act_proj _ _ _ hu Complex.imCLM i)

end

lemma Clean.act_cj (h : Clean b δ c) (hx : World x)
    {u : ℋ (WaveField IdS)} {w : Ten Germ} (ju : K.CJ x u w) :
    K.CJ x (c.actC b δ u) ((Base.germ b x).act K.diff4 (Jr x c.v) (Js x (c.boost b δ)) w) := by
  have jv : K.RJ x c.v (Jr x c.v) := .of_sym (h.chart.v x hx)
  have jb := RealJet.of_sym (h.boost_ok hx).1
  have j := Raw.J.polyrel (K.cjRel x) 0 0 0
    (fieldAt u) _ ju
    (fieldAt (grad4 u)) (d4 K.diff4 w) ju.pd
    (fieldAt (fun y i => Complex.ofReal (Raw.z (b.a y) i))) (Base.germ b x).z
      (fun i => h.regular.rep_z hx i)
    (fieldAt (fun y i => Complex.ofReal (c.v y i))) _ jv
    (fieldAt (fun y i k => Complex.ofReal (grad4 c.v y i k))) (d4 K.diff4 (Jr x c.v)) jv.pd
  intro i
  refine HasJet.congr (f := fun y => act' b δ c u y i)
    (HasJet.add (j i) (HasJet.mul jb (ju i))) ?_
  evt [ju.uc 1 le_top] with g
  exact g.ev_nat.mono fun _ gy => congrFun (act_eq _ _ _ (gy.diff (by simp))).symm i

/-! ## Reading the physical Ricci tensor from the algebraic vacuum -/

namespace Curvature

omit [Epoch]

private abbrev Two := Four (Four Germ)
private def Rep2 (x : ℋ (X 4)) (g : ℋ (X 4 → Mat 4)) (G : Two) :=
  ∀ i j, K.RealJet x (fun y => g y i j) (G i j)
private def Rep3 (x : ℋ (X 4)) (g : ℋ (X 4 → Arr3 4)) (G : Four Two) :=
  ∀ i j k, K.RealJet x (fun y => g y i j k) (G i j k)

private def proj4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 4) :
    Four F →L[ℝ] F := ContinuousLinearMap.proj i

private lemma Rep2.der {g : ℋ (X 4 → Mat 4)} {G : Two}
    (h : Rep2 x g G) (i : Fin 4) :
    Rep2 x (StableAttractors.pd i g) (fun j k => K.diff4 i (G j k)) := by
  have r : UCAt ⊤ g x := .pi fun j => .pi fun k => (h j k).uc
  exact fun j k => hasJet_pd r ((Complex.ofRealCLM.comp (proj4 k)).comp (proj4 j)) (h j k) i

private lemma Rep3.der {g : ℋ (X 4 → Arr3 4)} {G : Four Two}
    (h : Rep3 x g G) (i : Fin 4) :
    Rep3 x (StableAttractors.pd i g) (fun j k l => K.diff4 i (G j k l)) := by
  have r : UCAt ⊤ g x := .pi fun j => .pi fun k => .pi fun l => (h j k l).uc
  exact fun j k l => hasJet_pd r
    (((Complex.ofRealCLM.comp (proj4 l)).comp (proj4 k)).comp (proj4 j)) (h j k l) i

open Scale.RealJet in
/-- Field-level `ric` and `dRic` correspond to the `Diff`
formulas for the represented jets. Direct expansion as for
`Diff.matches_ric` (ordinary jets), here applying `RealJet` rules. -/
private lemma curvature_bridge
    {g h : ℋ (X 4 → Mat 4)} {G H U : Two} (rg : Rep2 x g G)
    (ru : Rep2 x (fun y => (g y).inv) U) (rh : Rep2 x h H) :
    Rep2 x (ric g) (K.diff4.ric G U) ∧ Rep2 x (dRic g h) (K.diff4.dRic G U H) := by
  have rd : Rep2 x (fun y => (g y).dInv (h y)) (Diff.dInv U H) := by
    intro i j
    simp only [Mat.dInv, Mat.mm, Pi.neg_apply, Finset.mul_sum, ← mul_assoc]
    exact neg (sum fun a => sum fun b => ((ru i a).mul (rh a b)).mul (ru b j))
  have Γ : Rep3 x (christ g) (K.diff4.christ G U) :=
    fun k i j => sum fun l => ((ru k l).mul
      (((rg.der i j l).add (rg.der j i l)).sub (rg.der l i j))).half
  have dΓ : Rep3 x (dChrist g h) (K.diff4.dChrist G U H) := by
    intro k i j
    rw [Diff.dChrist, add_comm]
    simp only [Diff.christ, ← Finset.sum_add_distrib]
    exact sum fun l => add
      ((rd k l).mul (((rg.der i j l).add (rg.der j i l)).sub (rg.der l i j))).half
      ((ru k l).mul (((rh.der i j l).add (rh.der j i l)).sub (rh.der l i j))).half
  constructor
  · exact fun i j => sum fun k =>
      ((Γ.der k k j i).sub (Γ.der j k k i)).add (sum fun c =>
        sub ((Γ k k c).mul (Γ c j i)) ((Γ k j c).mul (Γ c k i)))
  · exact fun i j => sum fun k =>
      ((dΓ.der k k j i).sub (dΓ.der j k k i)).add (sum fun c =>
        sub (sub (add ((Γ k k c).mul (dΓ c j i)) ((dΓ k k c).mul (Γ c j i)))
          ((Γ k j c).mul (dΓ c k i))) ((dΓ k j c).mul (Γ c k i)))

end Curvature

omit [Epoch] in
private lemma scaled_ric {R : Type} [CommRing R] [Algebra ℚ R]
    {D : Diff (Fin 4) R} {s : Sheet R} (g : s.Good)
    {m n : R} (hs : s.Scaled D m n) :
    Diff.Pair (unpack (m • s.g)) (unpack (n • s.u)) ∧
    D.ric (unpack (m • s.g)) (unpack (n • s.u)) =
      unpack (Raw.rev s.g s.u (s.ein D)) := by
  refine ⟨(Inp.Exact.physInv (j := s.inp D) g.inv hs.inp).pair, ?_⟩
  exact ((s.exact_inp D).ric_eq g.inv hs.inp).symm.trans
    (congrArg _ (g.inv.rev_rev _).symm)

namespace Clean
open scoped Reckon
open Base

variable [ladder : Ladder]
include ladder

private lemma residual (h : Clean b δ c) (hx : World x) :
    let s := paired b δ x
    (dCost Ep.l).vec (-1.97 * Ep.b) (Raw.rev s.g s.u (s.ein dualDiff)) := by
  intro s
  have g : Sheet.Funded (dCost Ep.l) Ep.l s := h.funded hx (by price)
  have sl : (dCost Ep.l).Slope Ep.l dualDiff := (slope _).dual _
  have e : s.ein dualDiff = s.unacc (s.F dualDiff) + s.f -
      s.B dualDiff (s.C dualDiff) - s.lam • s.g := by rw [g.unacc_F]; abel
  rw [e]
  dsimp only [s] at g ⊢
  obtain ⟨hl, hf, hc, hu⟩ := h.actual' hx
  reckon only [g, sl, hl, hf, hc, hu]

theorem ric' (h : Clean b δ c) (hx : World x) :
    K.Bd (-1000) (ric b.phys x) ∧
    K.Bd (-1000) (dRic b.phys (b.dPhys δ) x) := by
  -- Metric, variation and inverse
  let s := germ b x
  let m := Js x b.s
  let n := Ring.inverse m
  let G := unpack (m • s.g)
  let H := unpack (m • (germ δ x).g + Js x δ.s • s.g)
  let U := unpack (n • s.u)
  have l := h.regular.lift' hx
  have rs := h.regular.rep_s hx
  have ri : K.RealJet x (fun y => (b.s y)⁻¹) n := rs.inv (h.s_unit hx).1
  have jg : Curvature.Rep2 x b.phys G := fun i j =>
    rs.mul (h.regular.state_jet hx (.g s(i, j)))
  have jh : Curvature.Rep2 x (b.dPhys δ) H := fun i j =>
    (rs.mul (h.sized.state_jet hx (.g s(i, j)))).add
      ((h.sized.rep_s hx).mul (h.regular.state_jet hx (.g s(i, j))))
  have ju : Curvature.Rep2 x (fun y => (b.phys y).inv) U := by
    simp only [phys, tensor, Mat.inv_smul, ← invTen_unpack]
    exact fun i j => ri.mul (l.invTen s(i, j))
  have sc : s.Scaled K.diff4 m n := by
    refine ⟨Ring.mul_inverse_cancel _ (h.s_unit hx).1, fun i => ?_⟩
    rw [show K.diff4 i m = _ from h.scale hx i]
    ring
  have p : Diff.Pair G U := (scaled_ric l.good sc).1
  -- Dual Ricci, whose input inverse we identify by uniqueness
  let S := paired b δ x
  have good : S.Good := Sheet.good_dual.mpr l.good
  obtain ⟨pair, eq⟩ := scaled_ric good (h.scaled' hx (Or.inl rfl)).1
  change Diff.Pair (Diff.dual2 G H) _ at pair
  have symm : Diff.Symm H := fun i j =>
    congrArg TrivSqZeroExt.snd (pair.symm i j)
  change K.diff4.onDual.ric (Diff.dual2 G H) _ = _ at eq
  rw [pair.unique (p.dual symm), K.diff4.ric_dual] at eq
  have cost (i j) : (dCost Ep.l).pay (-1.97 * Ep.b)
      (Diff.dual2 (K.diff4.ric G U) (K.diff4.dRic G U H) i j) := by
    rw [eq]; exact h.residual hx _
  obtain ⟨jg', jh'⟩ := Curvature.curvature_bridge jg ju jh
  constructor
  · exact .pi fun i => .pi fun j =>
      (((jg' i j).sym_iff.mpr (cost i j).1).kmono (by price)).kval
  · exact .pi fun i => .pi fun j =>
      (((jh' i j).sym_iff.mpr (cost i j).2).kmono (by price)).kval

end Clean

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
