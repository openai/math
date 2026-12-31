module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Escape outside vertex cores

Mq. Short independent-direction averaging and cancellation in
Hamiltonian derivatives. The averaging interval, of length roughly
r times b^(-5), is long compared with r but short compared with the
outer distance D. Use a linear ramp, and straight segments because
changes of the macroscopic directions are cheap over this interval.

We symmetrize using both orientations to preserve the (unsigned)
homogeneity rule of the log symbol.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.JGrow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set MeasureTheory SmoothBranching.Ultra.Budget
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff Interval

sb_fix_matrix

lemma ramp {q : ℝ → ℝ} (hq : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 q t) :
    HasDerivAt (fun s => ∫ t in Icc (0:ℝ) 1, (1-t)*q (s+t))
      ((∫ t in (0:ℝ)..1, q t) - q 0) 0 := by
  have d t (ht : t ∈ Icc (0:ℝ) 1) := ((hq t ht).differentiableAt one_ne_zero).hasDerivAt
  have cd : ContinuousOn (deriv q) (Icc 0 1) := fun t ht =>
    (((hq t ht).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply (continuousAt_const (y := 1))).continuousWithinAt
  have h := hasDerivAt_setIntegral_compact (f := fun s t => (1-t)*q (s+t))
    (x := 0) (μ := volume) (K := Icc 0 1) isCompact_Icc (by
      intro t ht
      have c : ContDiffAt ℝ 1 q (0+t) := by simpa using hq t ht
      exact (contDiffAt_const.sub contDiffAt_snd).mul (c.comp
        (f := fun p : ℝ × ℝ => p.1+p.2) _ (by fun_prop)))
  convert! h using 1
  symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr (g := fun t => (1-t)*deriv q t) ?_]
  · rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun t => 1-t)
      (u' := fun _ => -1) (v := q) (v' := deriv q)]
    · simp; ring
    · exact fun t _ => (hasDerivAt_id' t).const_sub _
    · rw [uIcc_of_le zero_le_one]; exact d
    · exact intervalIntegrable_const
    · exact cd.intervalIntegrable_of_Icc zero_le_one
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    have e : HasDerivAt q (deriv q t) (0+t) := by simpa using d t ht
    simpa using (((e.comp (h := fun s => s+t) 0 ((hasDerivAt_id' _).add_const _))).const_mul (1-t)).deriv

abbrev Args := V 4 × Space

def sail (b r : ℝ) (h : Fabric) (x y z : V 4) : ℝ :=
  let a := r/b^5
  a/2 * ∫ t in Icc (0:ℝ) 1, (1-t)*push (fderiv ℝ h (ray x y a t)) z y

def window (b r : ℝ) (h : Fabric) (x : V 4) (q : Args) : ℝ :=
  sail b r h (x+r • q.1) q.2.1 q.2.2

lemma window_direction {b r : ℝ} {h : Fabric} {x y z : V 4}
    (hr : r ≠ 0) (hb : b ≠ 0)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (fderiv ℝ h) (ray x y (r/b^5) t))
    (hd : DifferentiableAt ℝ (window b r h x) (0, y, z)) :
    fderiv ℝ (window b r h x) (0, y, z) ((2/r) • y, 0) =
      avg h x y z (r/b^5) - push (fderiv ℝ h x) z y := by
  let a := r/b^5
  let q t := push (fderiv ℝ h (ray x y a t)) z y
  have cq t (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 q t :=
    (((form y y).comp mat).contDiff.comp_contDiffAt t
      (((hc t ht).comp (f := ray x y a) _ (by unfold ray; fun_prop)).clm_apply (contDiffAt_const (c := z))))
  let e : ℝ → Args := fun s => (s • ((a/r) • y), y, z)
  have dt : HasDerivAt e ((a/2) • (((2/r) • y, 0) : Args)) 0 := by
    rw [Prod.smul_mk, smul_smul, show a/2 * (2/r) = a/r by ring, smul_zero]
    apply HasDerivAt.prodMk _ (hasDerivAt_const _ _)
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const ((a/r) • y)
  have dw : HasFDerivAt (window b r h x) (fderiv ℝ (window b r h x) (0, y, z)) (e 0) := by
    simpa only [e, zero_smul] using hd.hasFDerivAt
  have d := dw.comp_hasDerivAt 0 dt
  have eq : window b r h x ∘ e =
      fun s => a/2 * ∫ t in Icc (0:ℝ) 1, (1-t)*q (s+t) := by
    have zz s t : ray (x+r • (s • ((a/r) • y))) y a t = ray x y a (s+t) := by
      rw [ray, ray, add_smul, add_assoc, smul_comm r s, smul_smul r, mul_div_cancel₀ _ hr]
    ext s
    simp only [Function.comp_apply, e, window, sail, show r/b^5 = a by rfl, zz, q]
  rw [eq, map_smul, smul_eq_mul] at d
  have q0 : q 0 = push (fderiv ℝ h x) z y := by simp [q, ray]
  rw [← q0]
  exact mul_left_cancel₀ (show a/2 ≠ 0 from div_ne_zero (div_ne_zero hr (pow_ne_zero _ hb)) (by norm_num))
    (d.unique ((ramp cq).const_mul _))

def wheel (g : Fabric) (f : Symbol) (σ : ℝ) (q : Space) : Space :=
  (v g q.1 (σ • dir q.2), aim f (q.1, σ • dir q.2))

def jib (b r : ℝ) (g h : Fabric) (f : Symbol) (σ : ℝ) : Symbol :=
  fun q => sail b r h q.1 (wheel g f σ q).1 (wheel g f σ q).2

def ocean (b r : ℝ) (g h : Fabric) (f : Symbol) : Symbol :=
  (2:ℝ)⁻¹ • (jib b r g h f 1 + jib b r g h f (-1))

lemma ocean_homo (b r : ℝ) (g h : Fabric) (f : Symbol) : DegreeZero (ocean b r g h f) := by
  intro x k t _ ht
  simp only [ocean, jib, wheel, Pi.smul_apply, Pi.add_apply, one_smul, neg_smul]
  rcases ht.lt_or_gt with ht|ht
  · have e := dir_smul (neg_pos.mpr ht) k
    rw [neg_smul, dir_neg] at e
    rw [neg_eq_iff_eq_neg.mp e, neg_neg, add_comm]
  rw [dir_smul ht]

lemma Homo.aim_smul {f : Symbol} (hf : Homo f) {t : ℝ} {x k : V 4}
    (ht : t ≠ 0) (hx : x ≠ 0) (hk : k ≠ 0)
    (df : DifferentiableAt ℝ f (x, k)) (ds : DifferentiableAt ℝ f (x, t • k)) :
    t • aim f (x, t • k) = aim f (x, k) := by
  have p : HasFDerivAt (fun y => (x, y)) (.inr ℝ _ _) k :=
    (hasFDerivAt_const ..).prodMk (hasFDerivAt_id k)
  have q : HasFDerivAt (fun y => (x, t • y)) (t • (ContinuousLinearMap.inr ℝ _ _)) k := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) x k).prodMk ((hasFDerivAt_id k).const_smul t)
    ext y <;> simp
  have a := ds.hasFDerivAt.comp (f := fun y => (x, t • y)) k q
  have c := (df.hasFDerivAt.comp (f := fun y => (x, y)) k p).const_add (Real.log |t|)
  have e := a.unique (c.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hk] with y hy using hf hx hy ht))
  unfold aim rowK
  simpa [ContinuousLinearMap.comp_smul] using congrArg row e

lemma push_scale (d : Grad) (t : ℝ) (v z z' : V 4) (hz : t • z = z') :
    push d z (t • v) = t * push d z' v := by
  rw [← hz, push, push, map_smul, map_smul, smul_bil, bil_smul_smul]
  ring

lemma lie_jib {b r σ : ℝ} {G g h : Fabric} {f : Symbol} {x k : V 4} (hr : r ≠ 0)
    (hd : DifferentiableAt ℝ (wheel g f σ) (x, k))
    (hw : DifferentiableAt ℝ (window b r h x) (0, wheel g f σ (x, k))) :
    lie G (jib b r g h f σ) (x, k) =
      fderiv ℝ (window b r h x) (0, wheel g f σ (x, k))
        ((2/r) • v G x k, lie G (wheel g f σ) (x, k)) := by
  let steer (q : Space) := (r⁻¹ • (q.1-x), wheel g f σ q)
  have t : steer (x, k) = (0, wheel g f σ (x, k)) := by simp [steer]
  have p : HasFDerivAt steer ((r⁻¹ • ContinuousLinearMap.fst ℝ _ _).prod
      (fderiv ℝ (wheel g f σ) (x, k))) (x, k) :=
    (((hasFDerivAt_fst ..).sub_const x).const_smul r⁻¹).prodMk hd.hasFDerivAt
  have e : jib b r g h f σ = window b r h x ∘ steer := by
    ext q
    simp only [Function.comp_apply, steer, window, jib, smul_inv_smul₀ hr, add_sub_cancel]
  rw [← t] at hw
  rw [lie, e, (hw.hasFDerivAt.comp _ p).fderiv, t]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', H_fst, smul_smul,
    inv_mul_eq_div, lie]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {c : Hy ℝ} {u : Hy E}

lemma push_jet {d : Hy (E → Grad)} {y z : Hy (E → V 4)}
    (hd : AllJetAt β c d u) (hz : AllJetAt β 1 z u) (hy : AllJetAt β 1 y u) :
    AllJetAt β c (fun t => push (d t) (z t) (y t)) u := by
  have m := ((hd.clm_apply hz).map mat).map (mulVecB (m := Fin 4) (n := Fin 4))
  have h := (hy.map dotProductB).clm_apply (m.clm_apply hy)
  simp only [one_mul, mul_one] at h
  exact h

lemma plot_shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : Hy ℝ} {x : Hy (V 4)} {g : Hy (E → V 4)} {f : Hy (V 4 → F)}
    (hg : AllJetAt β 1 g u)
    (hf : Plot β c r f (x+r • g u)) :
    AllJetAt β c (fun t => f (x+r • g t)) u := by
  have k := hg.sub (AllJetAt.const hg.val)
  have j := k.comp_left (hf.congr_point (y := g u - g u) (.of_forall (by intro; simp)))
  simpa only [smul_sub, add_assoc, add_sub_cancel] using j

lemma diff_of_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} (h : AllJetAt β c f u) : Ev (DifferentiableAt ℝ f u) :=
  (h 1).cd.mono fun h => h.differentiableAt (by simp)

end

variable [Zoom] [Depth]

/-- Data where D/r is already large enough that the whole ray
stays at comparable outer distance. -/
structure Bank (x : Hy (V 4)) (h : Hy Fabric) (D : Hy ℝ) : Prop where
  pos : Ev (0 < D)
  shell {q : Hy (V 4)} (hq : Ev (q ∈ Outer.neighborhood x)) :
    Plot subp (√b / D) r (fderiv ℝ h) q

variable [Early] {x k : Hy (V 4)} {g G h : Hy Fabric} {f : Hy Symbol}
  {D w : Hy ℝ} {l : ℕ}

omit [Early] in
lemma duration : (r/b^5) ≐[subp] r/b^5 := by ugrow []

section
variable (bu : Bank x h D) {y z : Hy (V 4)}
include bu

lemma Bank.cd (hy : ‖y‖ ≲[subp] 1) :
    Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (fderiv ℝ h) (ray x y (r/b^5) t)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (bu.shell (ray_bound duration hy ht)).cd_one rp

lemma Bank.size (hy : ‖y‖ ≲[subp] 1) (hz : ‖z‖ ≲[subp] 1) :
    sail b r h x y z ≲[subp] b^(-4.5:ℝ)*r/D := by
  have j := interval_size (β := subp) (A := √b / D)
    (f := fun t => (1-t)*push (fderiv ℝ h (ray x y (r/b^5) t)) z y) (by
      intro t ht
      ugrow [show Ev (0 ≤ t ∧ t ≤ 1) from ht, (bu.shell (ray_bound duration hy ht)).value,
        push_size (fderiv ℝ h (ray x y (r/b^5) t)) z y, hy, hz])
  simp only [sail, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  ugrow [j, b_pos]

lemma Bank.jet (hy : ‖y‖ ≲[subp] 1) (hz : ‖z‖ ≲[subp] 1) :
    AllJetAt poly (r/D) (window b r h x) (0, y, z) := by
  let curve : Hy (Args × ℝ → V 4) :=
    fun p => p.1.1 + p.2 • ((b^5)⁻¹ • p.1.2.1)
  have e : Ev (∀ q : Args, ∀ t, ray (x+r • q.1) q.2.1 (r/b^5) t = x+r • curve (q, t)) := by
    filter_upwards with _ q t
    unfold curve ray; dsimp only
    rw [smul_add, smul_comm r t, smul_smul r, div_eq_mul_inv, add_assoc]
  let s : Hy (Args → ℝ → ℝ) := fun q t =>
    (1-t)*push (fderiv ℝ h (x+r • curve (q, t))) q.2.2 q.2.1
  have j := AllJetAt.setIntegral_compact (f := s) (μ := volume) (b := poly) (A := √b/D)
    (x := (0, y, z)) (K := Icc (0:ℝ) 1) (Eventually.of_forall fun _ => isCompact_Icc) (by
      intro t ht
      have u : ‖(((0:V 4), y, z), t)‖ ≲[poly] 1 := by
        vgrow [hy, hz, subp_poly, show Ev (0 ≤ t ∧ t ≤ 1) from ht]
      have js := bu.shell (q := x+r • curve ((0, y, z), t)) (by
        filter_upwards [e, ray_bound (x := x) duration hy ht] with _ e hm
        simpa [← e])
      have jp := push_jet (plot_shift (g := curve) (u := ((0, y, z), t)) (x := x) (r := r)
        (by unfold curve; jgrow [u, b_tick]) (js.mono_budget subp_poly))
        (y := fun p => p.1.2.1) (z := fun p => p.1.2.2) (by jgrow [u]) (by jgrow [u])
      exact ((show AllJetAt poly 1 (fun p => 1-p.2) (((0:V 4), y, z), t) by jgrow [u]).mul jp).mono
        (by ugrow []))
  simp only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one] at j
  refine ((j.const_smul (c := r/b^5/2) (B := r) (by tempoB [])).mono (by tempoB [])).congr ?_
  filter_upwards [e] with _ e
  exact .of_forall fun q => by simp only [window, sail, e, s, smul_eq_mul]

end

section
variable {σ : Hy ℝ} (hs : σ ≐[spare] 1) (hk : ‖k‖ ≐[spare] 1)
include hs hk

omit [Zoom] [Depth] [Early] in
lemma pole_size : ‖σ • dir k‖ ≐[spare] 1 := by
  simp only [dir, norm_smul]
  ugrow [hs, hk, rad_tick k]

variable (p : Scene l g G h f x w D)
include p

lemma Scene.wheel_jet : AllJetAt subp 1 (wheel g f σ) (x, k) := by
  have ju : AllJetAt subp 1 (fun y : Space => (y.1, σ • dir y.2)) (x, k) := by
    obtain ⟨_, a, e⟩ := Color.shadow hk
    have j := (Tint.of_smooth a (e.mono contDiffAt_dir)).jet.mono_budget (spare_mac.trans mac_subp)
    have n : ‖(x, k)‖ ≲[subp] 1 := by vgrow [hk, p.loc, spare_mac, mac_subp]
    jgrow [j, n, hs, spare_mac, mac_subp]
  have m := (p.vel_jet (pole_size hs hk)).prodMk (p.aim_jet (pole_size hs hk))
  have z := ju.comp_left (g := fun y : Space => (v g y.1 y.2, aim f y)) m
  exact z

variable (bu : Bank x h D)
include bu

lemma Scene.jib_jet [Slow] : SymbolJet poly (r/D) r (jib b r g h f σ) x k := by
  have y := pole_size hs hk
  have j := symbolJet ((p.wheel_jet hs hk).mono_budget subp_poly)
    (by ugrow [p.loc]) (by tempoB [hk]) (δ := r) (by tempoR [])
  refine AllJetAt.comp_left (f := fun t : Space => (t.1, wheel g f σ (x+r • t.1, t.2)))
    (g := window b r h x) ?_ ?_
  · have n : ‖((0:V 4), k)‖ ≲[poly] 1 := by vgrow [hk, spare_mac, mac_subp, subp_poly]
    exact AllJetAt.prodMk (by jgrow [n]) j
  · simp only [smul_zero, add_zero]
    exact bu.jet (p.vel y) (p.aim_jet y).val

lemma Scene.jib_size : jib b r g h f σ (x, k) ≲[subp] b^(-4.5:ℝ)*r/D :=
  bu.size (p.vel (pole_size hs hk)) (p.aim_jet (pole_size hs hk)).val

omit bu in
lemma Scene.wheel_lie : ‖lie G (wheel g f σ) (x, k)‖ ≲[poly] w := by
  unfold lie
  vgrow [p.H_G hk, (p.wheel_jet hs hk).fderiv.val, subp_poly]

lemma Scene.jib_error (hom : Ev (Homo f))
    (o : Outer g h x D) (far : r ≺[poly] D)
    (hn : Ev (Future G x k)) :
    lie G (jib b r g h f σ) (x, k) + push (fderiv ℝ h x) (aim f (x, k)) (v g x k)
      ≲[subp] b^(0.1:ℝ) * w := by
  let n : Hy (V 4) := σ • dir k
  let y : Hy (V 4) := v g x n
  let z : Hy (V 4) := aim f (x, n)
  let t : Hy ℝ := rad k / σ
  have ht : t ≐[spare] 1 := by unfold t; ugrow [hs, hk, rad_tick k]
  have ks : Ev (k = t • n) := by
    have ns : Ev (σ ≠ 0 ∧ rad k ≠ 0) := by ugrow [hs, hk, rad_tick k]
    unfold n t
    filter_upwards [ns] with _ ns
    rw [smul_smul, div_mul_cancel₀ _ ns.1, dir, smul_inv_smul₀ ns.2]
  have hy : ‖y‖ ≲[subp] 1 := p.vel (pole_size hs hk)
  have hz : ‖z‖ ≲[subp] 1 := (p.aim_jet (pole_size hs hk)).val
  have vs : Ev (v g x k = t • y) := by
    filter_upwards [ks] with _ ks
    conv_lhs => rw [ks, v, Matrix.mulVec_smul]
    rfl
  have qy : bil (met g x) y y ≲[subp] b^2 := by
    have e : Ev (P G x k - P g x k = -(t^2*bil (met g x) y y)) := by
      filter_upwards [hn, p.good.1, vs] with _ hn hg vs
      rw [hn.1, ← hg.bil_v, vs, bil_smul_smul, zero_sub]
    tempoB [e, p.quad_diff hk, p.far far, ht]
  have aim_s : Ev (t • aim f (x, k) = z) := by
    have nx := ne_of_norm (β := spare) (x := x) (by ugrow [p.loc])
    have nn := ne_of_norm (pole_size hs hk)
    have nt : Ev (t ≠ 0) := by ugrow [ht]
    have jn := p.sym (k := n) (pole_size hs hk)
    filter_upwards [ks, nt, hom, nx, nn, diff_of_jet jn, diff_of_jet (p.sym hk)] with
      _ ks nt hom nx nn df ds
    rw [ks] at ds ⊢
    exact hom.aim_smul nt nx nn df ds
  let V : Hy (V 4) := (2/r) • (v G x k - v g x k)
  let R : Hy Args := (V, lie G (wheel g f σ) (x, k))
  let L : Hy (Args →L[ℝ] ℝ) := fderiv ℝ (window b r h x) (0, y, z)
  have j := bu.jet hy hz
  have cost : L R ≺[poly] w := by
    have ml : ‖L‖ ≲[poly] r/D := j.fderiv.val
    unfold R V
    vgrow [ml, p.wheel_lie hs hk, p.vel_diff hk, p.far far, subp_poly, r_pos, far, p.scale]
  have eq : Ev (lie G (jib b r g h f σ) (x, k) + push (fderiv ℝ h x) (aim f (x, k)) (v g x k)
      = L R + t * avg h x y z (r/b^5)) := by
    filter_upwards [rp, b_pos, vs, aim_s, bu.cd hy, diff_of_jet j, diff_of_jet (p.wheel_jet hs hk)] with
      _ hr hb vs az cd dw ds
    rw [lie_jib hr ds dw, vs, push_scale _ _ _ _ _ az]
    have vec : ((2/r) • v G x k, lie G (wheel g f σ) (x, k)) =
        R + t • (((2/r) • y, 0):Args) := by
      rw [Prod.smul_mk, smul_zero, smul_comm t, ← vs]
      unfold R V
      rw [Prod.mk_add_mk, smul_sub, sub_add_cancel, add_zero]
    rw [vec, map_add, map_smul, smul_eq_mul]
    change L R + t * L ((2/r) • y, 0) + _ = _
    have d : L ((2/r) • y, 0) = _ := window_direction hr hb.ne' cd dw
    rw [d, mul_sub, ← add_sub_assoc, sub_add_cancel]
  tempoB [eq, cost, p.average o duration hy hz qy, ht]

end

section
variable [Slow] (p : Scene l g G h f x w D)
  (bu : Bank x h D) (hk : ‖k‖ ≐[spare] 1)
include p bu hk

lemma Scene.ocean_jet :
    SymbolJet poly (r*w) r (ocean b r g h f) x k :=
  let a := p.jib_jet (σ := 1) (by ugrow []) hk bu
  let m := p.jib_jet (σ := -1) (by ugrow []) hk bu
  ((a.add m).const_smul (c := (2:ℝ)⁻¹) (B := 1) (by ugrow [])).mono
    (by ugrow [p.scale])

omit [Slow] in
lemma Scene.ocean_size :
    ocean b r g h f (x, k) ≲[subp] b^(-4.5:ℝ)*r/D := by
  simp only [ocean, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ugrow [p.jib_size (σ := 1) (by ugrow []) hk bu,
    p.jib_size (σ := -1) (by ugrow []) hk bu]

lemma Scene.ocean_error (hom : Ev (Homo f))
    (o : Outer g h x D) (far : r ≺[poly] D)
    (hn : Ev (Future G x k)) :
    Ev (|lie G f (x, k) - lie g f (x, k) + lie G (ocean b r g h f) (x, k)|
      ≤ b^(0.05:ℝ) * w) := by
  let P : Hy ℝ := push (fderiv ℝ h x) (aim f (x, k)) (v g x k)
  let plus : Hy Symbol := jib b r g h f 1
  let minus : Hy Symbol := jib b r g h f (-1)
  have p₁ : 1 ≐[spare] 1 := by ugrow []
  have p₂ : -1 ≐[spare] 1 := by ugrow []
  have eq : Ev (lie G f (x, k) - lie g f (x, k) + lie G (ocean b r g h f) (x, k) =
      lie G f (x, k) - lie g f (x, k) - P +
        ((lie G plus (x, k) + P) + (lie G minus (x, k) + P)) / 2) := by
    filter_upwards [(p.jib_jet p₁ hk bu).cd_one rp, (p.jib_jet p₂ hk bu).cd_one rp] with
      _ dp dm
    have hp := dp.differentiableAt one_ne_zero
    have hm := dm.differentiableAt one_ne_zero
    unfold ocean lie plus minus
    rw [fderiv_const_smul (hp.add hm), fderiv_add hp hm, smul_apply, add_apply, smul_eq_mul]
    ring
  tempoB [eq, p.lie_error hk (p.far far), p.jib_error p₁ hk bu hom o far hn,
    p.jib_error p₂ hk bu hom o far hn, p.unit]

end

/-! ## Selecting the overlap

Failures of the numerical bracket estimate must be in the polynomial
cores. Hence a single polynomial radius (in r units) works for all the
local data of a bundle.
-/

structure OpenSea (d : Hy Kit) (G : Hy Fabric) (f : Hy Symbol) (s : Hy Tiles)
    (R : Hy ℝ) (c : Hy Labels) : Prop where
  pos : Ev (0 < R)
  large : 1/b^10 ≲[subp] R
  bound : R ≲[poly] 1
  homo (j : Hy ℤ) : Ev (DegreeZero (c j))
  mark (j : Hy ℤ) {x k : Hy (V 4)}
      (hx : Ev (x ∈ spotBand)) (hk : ‖k‖ ≐ 1)
      (far : r * R ≲[subp] gap d j x) :
    Mark 1 (recenter j d.g) (recenter j G) (F j f) (c j) x k (bill s j x) ∧
    c j (x, k) ≲[subp] b^2

variable [Slow] [Deep] [Bench] {d : Hy Kit} {s : Hy Tiles}
    {K : Hy (ℕ → Fabric)} {Φ : Hy (ℕ → HalfPhase)} {j : Hy ℤ}

omit [Early] [Slow] [Deep] in
lemma Bundle.shell_plot (a : Bundle d G h f s K Φ) (j : Hy ℤ) (hx : ‖x‖ ≐ 1) :
    Plot subp (√b*r/gap d j x) r (recenter j h) x := by
  have n : ‖x‖ ≐[subp] 1 := by ugrow [hx]
  exact plot_of_raw n (a.shell.size _ ((ne_of_norm n).mono (dy_mem _)))

lemma Bundle.bank (a : Bundle d G h f s K Φ)
    (hx : Ev (x ∈ spotBand)) (far : r/b^6 ≺ gap d j x) :
    Bank x (recenter j h) (gap d j x) := by
  refine ⟨by ugrow [gap_ge d j x, r_pos], ?_⟩
  intro y hy
  have hy : Ev (‖x-y‖ < r/b^6) := by
    filter_upwards [hy] with _ hy
    rwa [Outer.neighborhood, Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  have u := norm_spot hx
  have v : ‖y‖ ≐ 1 := ann_norm (ann_near hx (by tempo [hy]))
  have g := gap_near (d := d) (j := j) u v (by ugrow [hy, far])
  exact ((a.shell_plot j v).der rp).mono (by ugrow [r_pos, g])

omit [Bench] [Slow] [Deep] in
lemma overlap_poly {E : Type*} [Nonempty E] (p : Hy (E → Prop)) (D : Hy (E → ℝ))
    (h : ∀ x : Hy E, r ≺[poly] D x → Ev (p x)) :
    ∃ R : Hy ℝ, Ev (0 < R) ∧ 1/b^10 ≲[subp] R ∧ R ≲[poly] 1 ∧
      ∀ x : Hy E, r * R ≲[subp] D x → Ev (p x) := by
  obtain ⟨C, hc, hp, bd⟩ := poly.uniform (fun x => ¬ p x) D (fun _ => r) (by
    intro x hx
    by_contra hn
    exact ev_not.mp hx (h x hn))
  refine ⟨(1+C)/b^10, ?_, ?_, ?_, ?_⟩
  · ugrow [hp, b_pos]
  · ugrow [hp]
  · have hC : C ≲[poly] 1 := ⟨C, hc, hp, by ugrow [hp]⟩
    tempoB [hC]
  intro x hx
  by_contra hn
  tempoB [hx, (ev_not.mpr hn).mp (bd.all x), r_pos, hp]

def CheapError (b : ℝ) (d : Kit) (G : Fabric) (f : Symbol) (s : Tiles)
    (c : Labels) (j : ℤ) (x k : V 4) : Prop :=
  |lie (recenter j G) (F j f) (x, k) - lie (recenter j d.g) (F j f) (x, k) +
    lie (recenter j G) (c j) (x, k)| ≤ b^(0.05:ℝ) * bill s j x

lemma Bundle.sea (a : Bundle d G h f s K Φ) : ∃ R c, OpenSea d G f s R c := by
  let c : Hy Labels := fun j => ocean b r (recenter j d.g) (recenter j h) (F j f)
  let p : Hy (ℤ → V 4 → V 4 → Prop) := fun j x k =>
    x ∈ spotBand → (S:ℝ)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ S → Future (recenter j G) x k →
      CheapError b d G f s c j x k
  have seed (j : Hy ℤ) (x k : Hy (V 4)) (far : r ≺[poly] gap d j x) : Ev (p j x k) := by
    refine ev_imp.mpr fun hx => ev_imp.mpr fun hk => ev_imp.mpr fun hn => ?_
    have bu := a.bank (j := j) hx (by tempo [far])
    exact (a.scene j hx).ocean_error bu (by ugrow [hk, S_tick]) (a.canvas.homo.mono fun h => h.recenter _)
      (a.outer j x (hx.mono fun hx => spot_ann hx) far) far hn
  obtain ⟨R, hp, hl, hb, hr⟩ := overlap_poly
    (fun q : ℤ × Space => p q.1 q.2.1 q.2.2)
    (fun q => d.rel r (dy q.1 q.2.1))
    (fun q => seed q.1 q.2.1 q.2.2)
  refine ⟨R, c, hp, hl, hb, fun j => Eventually.of_forall fun _ => ocean_homo .., ?_⟩
  intro j x k hx hk far
  have bu := a.bank (j := j) hx (by tempo [far, hl])
  have h := a.scene j hx
  have n : ‖k‖ ≐[spare] 1 := by ugrow [hk]
  have v : c j (x, k) ≲[subp] b^2 := (h.ocean_size bu n).trans (by tempo [far, hl])
  refine ⟨⟨h.ocean_jet bu n, by tempoB [v], fun hn => ?_⟩, v⟩
  have e := hn.mp ((show Ev ((S:ℝ)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ S) by ugrow [hk, S_tick]).mp
    (hx.mp (show Ev (p j x k) from hr (j, x, k) far)))
  unfold CheapError at e
  tempoB [e, h.unit]

/-! ## Gluing on the overlap -/

section
omit [Slow] [Deep] [Bench]

variable {c c' : Hy Symbol}

omit [Early] in
lemma Mark.germ (h : Mark l g G f c x k w) (he : Ev (c' =ᶠ[𝓝 (x, k)] c)) :
    Mark l g G f c' x k w := by
  refine ⟨h.jet.germ he, by ugrow [h.small, he.mono fun h => h.self_of_nhds], ?_⟩
  intro hn
  have e : Ev (lie G c' (x, k) = lie G c (x, k)) := by
    filter_upwards [he] with _ he; rw [lie, he.fderiv_eq]; rfl
  have e' : Ev (lie G f (x, k) - lie g f (x, k) + lie G c' (x, k) =
      lie G f (x, k) - lie g f (x, k) + lie G c (x, k)) := e.mono (congrArg (_ + ·))
  ugrow [e', h.error hn]

def splice (t : Scalar) (c c' : Symbol) : Symbol := c + (t ∘ Prod.fst) * (c'-c)

lemma Scene.splice (p : Scene l g G h f x w D) (hk : ‖k‖ ≐ 1)
    {δ : Hy ℝ} (big : r ≲ δ)
    {t : Hy Scalar} (ht : Plot Budget.base 1 δ t x)
    (hc : Mark l g G f c x k w) (hc' : Mark l g G f c' x k w)
    (seam : Ev (Future G x k) → c' (x, k)-c (x, k) ≺[level l] δ*w) :
    Mark l g G f (Exit.splice t c c') x k w := by
  have dn : Ev (δ ≠ 0) := by ugrow [big, r_pos]
  constructor
  · have j : SymbolJet poly 1 r (t ∘ Prod.fst) x k := by
      let sh : Hy (Space → V 4) := fun y => (r/δ) • y.1
      have b : ‖((0:V 4), k)‖ ≲[poly] 1 := by vgrow [hk]
      have u : AllJetAt poly 1 sh (0, k) := by unfold sh; jgrow [b, big, dn]
      have y : Ev ((0:V 4) = sh (0, k)) := by unfold sh; filter_upwards with _; simp
      refine (u.comp_left ((ht.congr_point y).mono_budget (base_le _))).congr ?_
      filter_upwards [dn] with _ dn
      exact .of_forall fun _ => by simp only [Function.comp_apply, sh, smul_smul, mul_div_cancel₀ _ dn]
    exact hc.jet.add ((j.mul (hc'.jet.sub hc.jet)).mono (by ugrow []))
  · simp only [Exit.splice, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    ugrow [hc.small, hc'.small, ht.value]
  intro hn
  let F : Hy ℝ := lie G f (x, k) - lie g f (x, k)
  let v : Hy (V 4) := (H G (x, k)).1
  have hv : ‖v‖ ≲[level l] 1 :=
    let ⟨_, _, _, a⟩ := p.shadowed
    let ⟨_, e, _⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk])
    ((a.hz e).map_const continuous_norm).bound
  have e : Ev (F + lie G (Exit.splice t c c') (x, k) =
      (1-t x)*(F+lie G c (x, k)) + t x*(F+lie G c' (x, k)) +
      fderiv ℝ t x v*(c' (x, k)-c (x, k))) := by
    filter_upwards [hc.jet.cd_one rp, hc'.jet.cd_one rp, ht.cd_one dn] with _ hc hc' ht
    have a := (ht.differentiableAt one_ne_zero).hasFDerivAt.comp (f := Prod.fst) (x, k)
      hasFDerivAt_fst
    have u := (hc.differentiableAt one_ne_zero).hasFDerivAt
    have u' := (hc'.differentiableAt one_ne_zero).hasFDerivAt
    unfold lie v Exit.splice
    rw [(u.add (a.mul (u'.sub u))).fderiv]
    simp
    ring
  unfold F at e
  vgrow [e, hc.error hn, hc'.error hn, ht.value, seam hn, (ht.der dn).value, hv, dn]

end

abbrev Coves := ℤ → Lift → Symbol

structure Harbor (d : Hy Kit) (G : Hy Fabric) (f : Hy Symbol) (s : Hy Tiles)
    (c : Hy Coves) : Prop where
  homo (j : Hy ℤ) (i : Hy Lift) (hi : Ev (d.big i)) : Ev (DegreeZero (c j i))
  mark (j : Hy ℤ) (i : Hy Lift) (hi : Ev (d.big i))
      {x k : Hy (V 4)} (hx : Ev (x ∈ spotBand)) (hk : ‖k‖ ≐ 1)
      (close : ‖x-hub d j i‖ ≲[poly] r) :
    Mark 1 (recenter j d.g) (recenter j G) (F j f) (c j i) x k (bill s j x) ∧
    c j i (x, k) ≲[subp] √b * r/gap d j x

def disk (x : V 4) := Real.smoothTransition (2-x ⬝ᵥ x)

def gate (δ : ℝ) (d : Kit) (j : ℤ) (i : Lift) (x : V 4) :=
  disk (δ⁻¹ • (x-hub d j i))

open Classical in
def pier (d : Kit) (j : ℤ) := (deck d j).filter d.big

def fleet (δ : ℝ) (d : Kit) (c : Labels) (e : Coves) (j : ℤ) : Symbol :=
  fun z => c j z + ∑ i ∈ pier d j, gate δ d j i z.1 * (e j i z - c j z)

variable {δ : Hy ℝ} {i : Hy Lift} {c : Hy Labels} {e : Hy Coves}

section
omit [Bench] [Zoom] [Depth] [Early] [Slow] [Deep]

lemma disk_cd : ContDiff ℝ ∞ disk :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((dotProductB (n := Fin 4)).contDiff).clm_apply contDiff_id))

lemma fixed_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Hy E} (hx : ‖x‖ ≲ 1) {β : Budget} : AllJetAt β 1 f x := by
  obtain ⟨C, _, h⟩ := hx
  refine AllJetAt.of_compact (isCompact_closedBall 0 C) (fun _ _ => hf.contDiffAt) ?_
  simpa [Metric.mem_closedBall] using h

lemma gate_plot (hn : Ev (δ ≠ 0)) (hx : ‖x-hub d j i‖ ≲ δ) :
    Plot Budget.base 1 δ (gate δ d j i) x := by
  have b : ‖δ⁻¹ • (x-hub d j i)‖ ≲ 1 := by vgrow [hx]
  refine (AllJetAt.comp_add_left (x := 0) (δ⁻¹ • (x-hub d j i))
    (fixed_jet disk_cd (by simpa only [add_zero] using b))).congr ?_
  filter_upwards [hn] with _ hn
  refine .of_forall fun y => ?_
  dsimp only
  rw [gate, add_sub_right_comm, smul_add, inv_smul_smul₀ hn]

lemma gate_off (hn : Ev (δ ≠ 0)) (hx : δ ≺ ‖x-hub d j i‖) :
    Ev (gate δ d j i =ᶠ[𝓝 x] 0) := by
  have b : Ev (2 < rad (δ⁻¹ • (x-hub d j i))^2) := by
    simp only [rad_smul]
    ugrow [hn, hx, rad_tick (x-hub d j i)]
  filter_upwards [b] with _ b
  have c : Continuous (fun y => rad (δ⁻¹ • (y-hub d j i))^2) :=
    (continuous_rad.comp (by fun_prop)).pow _
  filter_upwards [c.continuousAt (lt_mem_nhds b)] with y hy
  apply Real.smoothTransition.zero_of_nonpos
  rw [← rad_sq]
  exact sub_nonpos.mpr (le_of_lt hy)

lemma gate_full (hx : ‖x-hub d j i‖ ≺ δ) :
    Ev (gate δ d j i =ᶠ[𝓝 x] fun _ => 1) := by
  have b : Ev (rad (δ⁻¹ • (x-hub d j i))^2 < 1) := by
    simp only [rad_smul]
    ugrow [hx, rad_tick (x-hub d j i)]
  filter_upwards [b] with _ b
  have c : Continuous (fun y => rad (δ⁻¹ • (y-hub d j i))^2) :=
    (continuous_rad.comp (by fun_prop)).pow _
  filter_upwards [c.continuousAt (gt_mem_nhds b)] with y hy
  apply Real.smoothTransition.one_of_one_le
  rw [← rad_sq, le_sub_comm]
  exact (le_of_lt hy).trans (by norm_num)

lemma fleet_open (h : Ev (∀ i ∈ pier d j, gate δ d j i =ᶠ[𝓝 x] 0)) :
    Ev (fleet δ d c e j =ᶠ[𝓝 (x, k)] c j) := by
  filter_upwards [h] with _ h
  filter_upwards [continuous_fst.continuousAt ((pier d j).eventually_all.mpr h)] with z hz
  rw [fleet, Finset.sum_eq_zero, add_zero]
  intro i hi
  have u : gate δ d j i z.1 = 0 := hz i hi
  rw [u, zero_mul]

lemma fleet_local (hi : Ev (i ∈ pier d j))
    (h : Ev (∀ q ∈ pier d j, q ≠ i → gate δ d j q =ᶠ[𝓝 x] 0)) :
    Ev (fleet δ d c e j =ᶠ[𝓝 (x, k)] splice (gate δ d j i) (c j) (e j i)) := by
  filter_upwards [hi, h] with _ hi h
  have u : ∀ᶠ y in 𝓝 x, ∀ q ∈ pier d j, q ≠ i → gate δ d j q y = 0 :=
    (pier d j).eventually_all.mpr fun q hq => by
      by_cases n : q = i
      · exact .of_forall fun _ hn => (hn n).elim
      filter_upwards [h q hq n] with _ e _ using e
  filter_upwards [continuous_fst.continuousAt u] with z hz
  rw [fleet, Finset.sum_eq_single_of_mem _ hi]
  · rfl
  · intro q hq hn
    have v : gate δ d j q z.1 = 0 := hz q hq hn
    rw [v, zero_mul]

end

/- There is only one vertex close to x. -/

omit [Depth] [Slow] [Deep] in
lemma hub_unique (hd : Input.Strong d) (hx : Ev (x ∈ spotBand)) {q : Hy Lift}
    (hi : Ev (d.has i)) (hq : Ev (d.has q))
    (ni : ‖x-hub d j i‖ ≺[poly] 1) (nq : ‖x-hub d j q‖ ≺[poly] 1) :
    Ev (i = q) := by
  by_contra h
  have bd : Ev (Kit.clearance b * rad (hub d j i) ≤ ‖hub d j q - hub d j i‖) := by
    filter_upwards [hd.spaced, hi, hq, ev_not.mpr h] with _ sp hi hq ne
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
    rw [mul_left_comm, ← rad_dy, ← hub_norm,
      show dy j (hub d j i) = (d.vertex i).x by rw [hub, dy_dy_neg],
      show dy j (hub d j q) = (d.vertex q).x by rw [hub, dy_dy_neg] ]
    exact sp i hi q hq ne
  have u : Ev (‖hub d j q - hub d j i‖ ≤ ‖x-hub d j q‖ + ‖x-hub d j i‖) := by
    filter_upwards with _
    rw [norm_sub_rev x]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  have hi' := ann_norm (ann_near hx (y := hub d j i) (by ugrow [ni]))
  have big : 1 ≲[poly] Kit.clearance b := by
    unfold Kit.clearance
    have e : 1 ≲[poly] b := by tempoB []
    simpa only [one_pow] using e.pow (10^6)
  have cp : Ev (0 < Kit.clearance b) := b_pos.mono (fun h => pow_pos h _)
  apply ni
  ugrow [bd, u, big, cp, ni, nq, hi', rad_tick (hub d j i)]

lemma gap_match (hd : Input.Strong d)
    (hx : Ev (x ∈ spotBand)) (hi : Ev (d.big i)) (near : ‖x-hub d j i‖ ≺[poly] 1) :
    gap d j x ≐ r+‖x-hub d j i‖ := by
  have up := gap_hub (j := j) (norm_spot hx) hi
  have small : gap d j x ≺[poly] 1 := by tempo [up, near]
  obtain ⟨q, hq, h⟩ := gap_hit (x := x) (j := j) (d := d) (norm_spot hx) (by ugrow [small])
  have eq := hub_unique hd hx (hi.mono fun h => h.1) (hq.mono fun h => h.1) near (by ugrow [small, h])
  have e : Ev (‖x-hub d j i‖ = ‖x-hub d j q‖) := eq.mono fun eq => by rw [eq]
  ugrow [e, h, up, r_pos, gap_ge d j x]

section
variable (a : Bundle d G h f s K Φ)
  {R : Hy ℝ} (ho : OpenSea d G f s R c)
  (hb : Harbor d G f s e)
  (hx : Ev (x ∈ spotBand)) (hk : ‖k‖ ≐ 1)
include a ho hb hx hk

lemma fleet_near (hi : Ev (d.big i))
    (near : ‖x-hub d j i‖ ≲ r*R) :
    Mark 1 (recenter j d.g) (recenter j G) (F j f)
      (fleet (r*R) d c e j) x k (bill s j x) := by
  have p := a.scene j hx
  have large := ho.large
  have small := ho.bound
  have tiny : ‖x-hub d j i‖ ≺[poly] 1 := by tempo [near, small]
  have hi' := hi.mono fun h => h.1
  have md := mem_near (j := j) a.input.toFoundation hx hi' (by ugrow [tiny])
  have mp : Ev (i ∈ pier d j) :=
    (md.and hi).mono (by intro _ h; simp [pier, h.1, h.2])
  have dn : Ev (r*R ≠ 0) := by ugrow [r_pos, ho.pos]
  have off : Ev (∀ q ∈ pier d j, q ≠ i → gate (r*R) d j q =ᶠ[𝓝 x] 0) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_imp.mpr fun ne => gate_off dn ?_
    intro hn
    simp only [pier, Finset.mem_filter] at hq
    exact ev_not.mp ne (hub_unique (j := j) a.input hx
      (hq.right.mono fun h => h.1) hi' (by tempo [hn, small]) tiny)
  refine Mark.germ ?_ (fleet_local mp off)
  obtain ⟨me, hme⟩ := hb.mark j i hi hx hk (by tempo [near, small])
  by_cases deep : ‖x-hub d j i‖ ≺ r*R
  · apply me.germ
    filter_upwards [gate_full deep] with _ eq
    filter_upwards [continuous_fst.continuousAt eq] with z hz
    change gate _ _ _ _ z.1 = 1 at hz
    simp [splice, hz]
  have hit := gap_match a.input hx hi tiny
  obtain ⟨mc, hmc⟩ := ho.mark j hx hk (by ugrow [hit, deep, r_pos])
  refine p.splice hk (by tempo [large]) (gate_plot dn near) mc me (fun _ => ?_)
  tempoB [p.charge, p.unit, p.low, r_pos, large, hit, near, deep, hmc, hme]

lemma fleet_mark :
    Mark 1 (recenter j d.g) (recenter j G) (F j f)
      (fleet (r*R) d c e j) x k (bill s j x) := by
  by_cases hit : ∃ i : Hy Lift, Ev (d.big i) ∧ ‖x-hub d j i‖ ≲ r*R
  · obtain ⟨_, hi, near⟩ := hit
    exact fleet_near a ho hb hx hk hi near
  have far : r*R ≲ gap d j x := by
    by_contra hn
    obtain ⟨i, hi, h⟩ := gap_hit (j := j) (d := d) (norm_spot hx) (by tempo [ho.bound, hn])
    exact hit ⟨i, hi, by ugrow [h, hn]⟩
  refine (ho.mark j hx hk (by ugrow [far])).1.germ (fleet_open ?_)
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => gate_off (by ugrow [r_pos, ho.pos]) (fun h => ?_)
  simp only [pier, Finset.mem_filter] at hi
  exact hit ⟨i, hi.right, h⟩

end

lemma Bundle.accept (a : Bundle d G h f s K Φ)
    (hb : Harbor d G f s e) : Accepted d G f s := by
  obtain ⟨R, c, ho⟩ := a.sea
  refine ⟨fleet (r*R) d c e, ?_, fun _ _ _ hx hk => fleet_mark a ho hb hx hk⟩
  intro j
  have h : Ev (∀ i ∈ pier d j, DegreeZero (e j i)) := ev_forall.mpr fun i => ev_imp.mpr fun hi => by
    simp only [pier, Finset.mem_filter] at hi
    exact hb.homo j i hi.right
  filter_upwards [ho.homo j, h] with _ out inn x k t hk ht
  rw [fleet, fleet, out hk ht]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by
    rw [inn i hi hk ht])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
