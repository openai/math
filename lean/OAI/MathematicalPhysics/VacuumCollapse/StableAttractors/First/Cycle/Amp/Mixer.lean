module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Ice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Floe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Mixer

set_option autoImplicit false

/-!
# Spatial similarities on stationary perturbations

We transform metric and gas, leaving gauge/stress alone (applications will
regenerate them). Two regularity results for this pullback on Canvas,
with loss:
* joint continuity, for averaging rotations;
* spatial dilation gives a curve differentiable at 0, velocity continuous
  in the perturbation — for a radial tangent that moves horizons.

Use completeness in the latter: for the norm difference between any two
secants approaching a given perturbation, it's enough to show componentwise
convergence to zero (through sufficiently many derivatives). This is
a local calculation with `path_secant`.
-/

open scoped Accelerate FastAdditive FastGear
open Red Similarity Filter Topology

@[expose] public def pull (A : Mat 3) (u : Frame) : Frame :=
  ((pullG A u.g, pullBeta A u.β, u.a, u.S), pullB A u.b)

variable {n : ℕ∞} {A : Mat 3} {c : ℝ}

/-! ## Joint regularity (in matrix and spacetime arguments) -/
public lemma cons_ne {x : X 3} (hx : x ≠ 0) : X.cons 0 x ≠ 0 :=
  fun h => hx (by simpa using congrArg X.tail h)

public lemma mv_ne {d} {B : Mat d} (h : B.det ≠ 0) {x} (hx : x ≠ 0) :
    B.mv x ≠ 0 := by simpa using (Mat.mv_injective h).ne hx

lemma tp_ne (h : Similarity c A) : A.inv.tp.det ≠ 0 := by
  rw [Mat.det_tp, Mat.det_inv]
  exact inv_ne_zero h.det_ne

lemma smoothP : ContDiff ℝ n P := by
  unfold P
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · simpa using contDiff_const
  · simp only [Fin.cons_succ]; fun_prop

open Function

lemma sP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Mat 3 × E) :
    CAt n (fun z => P z.1) x :=
  smoothP.contDiffAt.comp x contDiffAt_fst

lemma smoothRatio {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Mat 3 × E} (h : Similarity c x.1)
    {Y} (y : CAt n Y x) (hy : Y x ≠ 0) :
    CAt n (fun z => ratio z.1 (Y z)) x := by
  have j := mv_ne h.det_p hy
  have d := (contDiffAt_len hy).comp x y
  have e := (contDiffAt_len j).comp x ((sP x).mv y)
  exact d.div e (len_pos.mpr j).ne'

lemma smoothT {d} {x : Mat 3 × X d × X 3} (h : Similarity c x.1) :
    CAt n (fun z => z.1.inv.tp.mv z.2.2) x :=
  (CAt.matInv contDiffAt_fst h.det_ne).tp.mv contDiffAt_snd.snd

local instance : Axes (Mat 3) (Fin (Module.finrank ℝ (Mat 3))) :=
  Axes.ofBasis (Module.finBasis ℝ (Mat 3))

structure Ice (n : ℕ∞) (A : Mat 3) (v : ❄ Frame) : Prop where
  met {x} : x ≠ 0 → Floe n (fun z => (pull z.1 v).g z.2) (A, x)
  dir {x p} : x ≠ 0 → p ≠ 0 → Floe n (fun z => uncurry (pull z.1 v).β z.2) (A, x, p)
  br {x p} : x ≠ 0 → p ≠ 0 → Floe n (fun z => uncurry (pull z.1 v).b z.2) (A, x, p)

lemma ice (h : Similarity c A) {v : ❄ Frame} (r : Gear.Freeze n v (@v noon)) :
    Ice n A v := by
  constructor
  · intro x hx
    have pv := sP (n := n) (A, x)
    have m := (Floe.fixed (pv.mv contDiffAt_snd)).chain (g := v.g)
      (r.metric.frost _ (mv_ne h.det_p hx))
    exact (m.prodMk (.fixed pv)).smooth (g := uncurry Mat.pull)
      (CAt.pull contDiffAt_fst contDiffAt_snd)
  · intro x p hx hp
    have y : CAt n (fun z => X.cons 0 z.2.1) (A, x, p) := by unfold CAt; fun_prop
    refine (Floe.fixed (smoothRatio h y (cons_ne hx))).mul ?_
    have m : CAt n (fun z => z.1.mv z.2.1) (A, x, p) :=
      CAt.mv contDiffAt_fst contDiffAt_snd.fst
    refine ((Floe.fixed m).prodMk (.fixed (smoothT h))).chain
      (g := uncurry v.β) (fun z hz => ?_)
    exact r.beta.dir _ _ (mv_ne h.det_ne hx) (mv_ne (tp_ne h) hp) _ _
      hz.fst_nhds hz.snd_nhds
  · intro x p hx hp
    have y : CAt n (fun z => z.2.1) (A, x, p) := contDiffAt_snd.fst
    refine (Floe.fixed ((smoothRatio h y hx).pow 2)).mul ?_
    refine ((Floe.fixed ((sP _).mv y)).prodMk (.fixed (smoothT h))).chain
      (g := uncurry v.b) (fun z hz => ?_)
    exact r.bright.br _ _ (mv_ne h.det_p hx) (mv_ne (tp_ne h) hp) _ _
      hz.fst_nhds hz.snd_nhds

lemma specialize_ice {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ❄ (Mat 3 × E → F)} {x : E}
    (h : Floe n f (A, x)) {B : ℋ (Mat 3)} (c : Cv B A) :
    Floe n (fun z => f (snow B A, z)) x :=
  ((Floe.const (c := snow B A) c).prodMk (iceId n x)).chain h

lemma pull_reg {v : Frame} (h : Similarity c A) (r : Gear.C n v) :
    Gear.C n (pull A v) := by
  have i := ice (v := v) h r.freeze
  have m : Gear.C n (pullG A v.g) :=
    ⟨by simp [pullG, show v.g 0 = 0 from r.fst.fst.1],
     fun _ hx => (specialize_ice (i.met hx) cv_const).reg⟩
  have l : RepGas 2 v.β := r.fst.snd.fst.1
  have b : RepGas 4 v.b := r.snd.1
  have rl : RepGas 2 (pullBeta A v.β) := by
    constructor
    · simp [pullBeta, l.zeroX]
    · simp [pullBeta, l.zeroP]
    · intro x p t ht
      rw [pullBeta, pullBeta, Mat.mv_smul, l.hom _ _ t ht]; ring
  have rd : RepGas 4 (pullB A v.b) := by
    constructor
    · simp [pullB, b.zeroX]
    · simp [pullB, b.zeroP]
    · intro x p t ht
      rw [pullB, pullB, Mat.mv_smul, b.hom _ _ t ht]; ring
  refine ⟨⟨m, ⟨rl, ?_⟩, r.fst.snd.snd⟩, rd, ?_⟩
  · exact (rl.glaze.mp fun x p hx hp => (specialize_ice (i.dir hx hp) cv_const).reg).2
  · exact (rd.glaze.mp fun x p hx hp => (specialize_ice (i.br hx hp) cv_const).reg).2

lemma ratio_scale {t : ℝ} (ht : 0 < t) (x) :
    ratio A (t • x) = ratio A x := by
  rw [ratio, ratio, len_smul, Mat.mv_smul, len_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ht.ne')]

lemma pull_css {v : Frame} (r : Gear.CSS v) : Gear.CSS (pull A v) := by
  intro t ht
  refine Prod.ext (Prod.ext (funext fun x => ?_)
    (Prod.ext (funext fun x => funext fun p => ?_) (r.fst.snd.snd t ht)))
    (funext fun x => funext fun p => ?_)
  · change pullG A v.g (t•x) = pullG A v.g x
    have e : ∀ y, v.g (t•y) = v.g y := congrFun (r.fst.fst t ht)
    rw [pullG, pullG, Mat.mv_smul, e]
  · change pullBeta A v.β (t•x) p = pullBeta A v.β x p
    have e : ∀ y, v.β (t•y) = v.β y := congrFun (r.fst.snd.fst t ht)
    have : X.cons 0 (t•x) = t • X.cons 0 x := by
      funext i; cases i using Fin.cases <;> simp
    rw [pullBeta, pullBeta, this, ratio_scale ht, Mat.mv_smul, e]
  · change pullB A v.b (t•x) p = pullB A v.b x p
    have e : ∀ y, v.b (t•y) = v.b y := congrFun (r.snd t ht)
    rw [pullB, pullB, ratio_scale ht, Mat.mv_smul, e]

/-! ## Continuous transform -/

variable {p : ℕ}

lemma freeze_hi {a : ℋ (Canvas (p+100))} {x} (c : Cv a x) :
    Gear.Freeze (↑(p+20 : ℕ) + 1) a.frame x.frame := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    Canvas.freeze (q := (p+20)+1) c (by exact_mod_cast (show 4 + ((p+20)+1) < p+100 by omega))

/-- Spatial similarities. -/
public abbrev Sim := {A : Mat 3 // ∃ c, Similarity c A}

lemma pull_reg' (s : Sim) (v : Canvas (p+100)) : Gear.C ↑(p+20 : ℕ) (pull s v.frame) :=
  pull_reg s.property.choose_spec ((freeze_hi (a := v) cv_const).reg₀.lower le_self_add)

public lemma adm (s : Sim) (v : Canvas (p+100)) : Solve.Admissible (p+20) (pull s v.frame) := by
  have css := pull_css (A := s) v.css
  obtain ⟨⟨symm, cmd⟩, -⟩ := v.adm.2.2
  exact ⟨(pull_reg' s v).has css.periodic, css, ⟨fun _ => (symm _).pull _,
    cmd.sym, cmd.supp, nofun⟩, nofun⟩

/-- Transform, leaving gauge/stress unchanged. -/
@[expose] public def transform (s : Sim) (v : Canvas (p+100)) : Canvas (p+20) := ⟨_, adm s v⟩

-- Componentwise convergence criterion, common to continuity and differentiation.

lemma see_cv {v : ℋ (Canvas (p+20))} {x : Canvas (p+20)}
    (r : Ev (Gear.C ↑(p+20 : ℕ) v.frame)) (r₀ : Gear.C ↑(p+20 : ℕ) x.frame)
    (code : Gear.Freeze ↑(p+20 : ℕ) v.frame.1.2.2 x.frame.1.2.2)
    (g : Frost ↑(p+20 : ℕ) v.g x.g)
    (l : Thaws ↑(p+20 : ℕ) v.frame.β x.frame.β)
    (b : Thaws ↑(p+20 : ℕ) v.frame.b x.frame.b) : Cv v x := by
  have h : Gear.Freeze ↑(p+20 : ℕ) v.frame x.frame := .prod
    (.prod (.of_frost g (r.mono fun h => h.freeze.metric.frost)
        (r.mono fun h => h.fst.fst.1) r₀.fst.fst.1)
      (.prod (.of_dir l (r.mono fun h => h.freeze.beta.dir)
        (r.mono fun h => h.fst.snd.fst.1) r₀.fst.snd.fst.1) code))
    (.of_br b (r.mono fun h => h.freeze.bright.br)
      (r.mono fun h => h.snd.1) r₀.snd.1)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (h.norm_cv le_rfl _)

public theorem transform_continuous :
    Continuous (uncurry (transform (p := p))) := by
  refine continuous_iff_continuousAt.mpr fun ⟨s, x⟩ =>
    tendsto_of_follows fun z c => ?_
  have b : Cv z.1.val s.val := continuous_subtype_val.continuousAt.tendsto.comp c.fst_nhds
  have r := (freeze_hi c.snd_nhds).lower le_self_add
  have i := ice (v := (snow z.2 x).frame) s.property.choose_spec r
  exact see_cv (v := transform z.1 z.2)
    (Ev.all (pull_reg' ..)) (pull_reg' ..) r.fst.snd.snd
    (fun _ hx => specialize_ice (i.met hx) b)
    (fun _ _ hx hp _ _ cy cq => specialize_ice (i.dir hx hp) b _ (cy.prodMk_nhds cq))
    (fun _ _ hx hp _ _ cy cq => specialize_ice (i.br hx hp) b _ (cy.prodMk_nhds cq))

/-! ## Vary spatial scale -/

@[expose] public def dil (t : ℝ) : Mat 3 := Real.exp (-t) • Mat.one 3

public lemma dil_sim (t) : Similarity (Real.exp (-t)) (dil t) := by
  constructor
  · positivity
  · simp [dil, Mat.smul_mv, len_smul, Real.exp_pos, abs_of_pos]

lemma dil_smooth : ContDiff ℝ n dil := by
  unfold dil; fun_prop

/-- Spatial dilation. Sign chosen to raise horizons. -/
@[expose] public def dilate (v : Canvas (p+100)) (t : ℝ) : Canvas (p+20) :=
  transform ⟨_, _, dil_sim t⟩ v

def quot (v : Canvas (p+100)) (t : ℝ) := t⁻¹ • (dilate v t - dilate v 0)

lemma quot_reg (v : Canvas (p+100)) (t) : Gear.C ↑(p+20 : ℕ) (quot v t).frame :=
  ((pull_reg' ..).sub (pull_reg' ..)).smul _

lemma quot_code (v : Canvas (p+100)) (t) : (quot v t).frame.1.2.2 = 0 :=
  show t⁻¹ • (v.frame.1.2.2 - v.frame.1.2.2) = 0 by simp

lemma pair_secant {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ❄ (Mat 3 × E → F)} {x : E}
    {s t : ℋ ℝ} (hs : Follows s (𝓝[≠] 0)) (ht : Follows t (𝓝[≠] 0))
    (hf : Floe (n+1) f (dil 0, x)) (hg : Floe (n+1) g (dil 0, x))
    (e : @f noon = @g noon)
    {y : ℋ E} (hy : Cv y x) :
    CvJet n (fun z =>
      s⁻¹ • (f (dil s, z) - f (dil 0, z)) - t⁻¹ • (g (dil t, z) - g (dil 0, z))) y 0 x := by
  obtain ⟨cs, ns⟩ := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨ct, nt⟩ := tendsto_nhdsWithin_iff.mp ht
  have d : Floe (n+1) (fun z => (dil z.1, z.2)) (0, x) :=
    .fixed ((dil_smooth.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have a := path_secant (d.chain hf) cs ns y hy
  rw [e] at a
  have b := path_secant (d.chain hg) ct nt y hy
  simpa using! a.sub b

lemma quot_pair {s t : ℋ ℝ} (hs : Follows s (𝓝[≠] 0)) (ht : Follows t (𝓝[≠] 0))
    {a b : ℋ (Canvas (p+100))} {x} (ha : Cv a x) (hb : Cv b x) :
    Cv (quot a s - quot b t) 0 := by
  have i := ice (v := (snow a x).frame) (dil_sim 0) (freeze_hi ha)
  have j := ice (v := (snow b x).frame) (dil_sim 0) (freeze_hi hb)
  refine see_cv (Ev.all ((quot_reg ..).sub (quot_reg ..))) Gear.c_zero ?_
    (fun _ hx _ hy => pair_secant hs ht (i.met hx) (j.met hx) rfl hy)
    (fun _ _ hx hp _ _ cy cq => pair_secant hs ht (i.dir hx hp) (j.dir hx hp)
      rfl (cy.prodMk_nhds cq))
    (fun _ _ hx hp _ _ cy cq => pair_secant hs ht (i.br hx hp) (j.br hx hp)
      rfl (cy.prodMk_nhds cq))
  refine Gear.c_zero.freeze.congr ?_
  evt []
  change 0 = (quot a s).frame.1.2.2 - (quot b t).frame.1.2.2
  rw [quot_code, quot_code, sub_zero]

/-- Initial velocity in the lower norm. -/
public def velocity (v : Canvas (p+100)) : Canvas (p+20) := limUnder (𝓝 v ×ˢ 𝓝[≠] 0) (uncurry quot)

lemma quot_tendsto (v : Canvas (p+100)) :
    Tendsto (uncurry quot) (𝓝 v ×ˢ 𝓝[≠] 0) (𝓝 (velocity v)) := by
  apply tendsto_nhds_limUnder
  have : CompleteSpace (Canvas (p+20)) := Canvas.complete (by omega)
  apply CompleteSpace.complete
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [dist_eq_norm]
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine tendsto_of_follows fun z h => quot_pair h.fst.snd h.snd.snd h.fst.fst h.snd.fst

public theorem velocity_spec (v : Canvas (p+100)) :
    Tendsto (fun t => t⁻¹ • (dilate v t - dilate v 0)) (𝓝[≠] 0) (𝓝 (velocity v)) :=
  have h := (quot_tendsto v).comp (tendsto_const_nhds.prodMk tendsto_id)
  h

public theorem velocity_continuous : Continuous (velocity (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun v =>
    (closed_nhds_basis _).tendsto_right_iff.mpr fun _ h => ?_
  exact (((quot_tendsto v).eventually h.1).curry).mono fun x hx =>
    h.2.mem_of_tendsto (velocity_spec x) hx

public theorem dilate_zero (v : Canvas (p+100)) : (dilate v 0).frame = v.frame := by
  let u := v.frame
  have dir : RepGas 2 u.β := v.has.rep.fst.snd.fst.1
  have live : RepGas 4 u.b := v.has.rep.snd.1
  change pull (dil 0) u = u
  have : dil 0 = Mat.one 3 := by simp [dil]
  rw [this]
  unfold pull
  have l : pullBeta (Mat.one 3) u.β = u.β := by
    ext x p
    by_cases hx : x = 0
    · simp [pullBeta, hx, dir.zeroX]
    simp [pullBeta, Similarity.one.ratio_one (cons_ne hx)]
  have d : pullB (Mat.one 3) u.b = u.b := by
    ext x p
    by_cases hx : x = 0
    · simp [pullB, hx, live.zeroX]
    simp [pullB, P_one, Similarity.one.ratio_one hx]
  have m : pullG (Mat.one 3) u.g = u.g := by funext; simp [pullG, P_one]
  rw [l, d, m]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Mixer
