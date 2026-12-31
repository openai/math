module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Cylinder

/-!
# Plane waves through the focus

The transform and its basic energy estimate. We keep both signs of
radius in the argument. Instead of Fourier analysis one can use a
simple flux; it can in turn be estimated at very large radius, within
arbitrarily wide incoming tubes, by cap asymptotics of the plane
integral. Only ordinary, standard limits are needed for that step.

The input of `plane` is a field on the radial cylinder. Only its slice
at 0 is used. Smoothness and compact support in time, not uniform,
are enough.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Rays -/

lemma circle.dot {n : N} (h : circle n) : n ⬝ᵥ n = 1 := by rw [← rad_sq,h,one_pow]

private lemma index (i : Idx) : i ≠ nxt i ∧ i ≠ prv i ∧ nxt i ≠ prv i := by revert i; decide

lemma frame3 {n : N} (h : circle n) (i j : Idx) :
    n i * n j + ∑ k, turn k n i * turn k n j = if i = j then 1 else 0 := by
  obtain ⟨a,b,c⟩ := index i
  rw [cycle_sum i]
  have d := h.dot
  rw [dotProduct, cycle_sum i] at d
  have : j = i ∨ j = nxt i ∨ j = prv i := by clear a b c d; revert i j; decide
  rcases this with e|e|e <;> subst j <;>
    simp [turn_eq,nxt2,prv2,nxt_prv,prv_nxt, a,b,c,a.symm,b.symm,c.symm] <;>
    first | ring1 | linear_combination d

lemma turn_twice (n : N) (i : Idx) :
    ∑ k, turn k (turn k n) i = -2 * n i := by
  obtain ⟨a,b,c⟩ := index i
  rw [cycle_sum i]
  simp [turn_eq,nxt2,prv2,nxt_prv,prv_nxt, a,b,c,a.symm,b.symm,c.symm]
  ring

def cat : Y →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun y := tx y.1 y.2
    map_add' _ _ := by ext i; cases i using Fin.cases <;> rfl
    map_smul' _ _ := by ext i; cases i using Fin.cases <;> rfl }

def T : X := tx 1 0
def N0 : Z →L[ℝ] X :=
  cat.comp (.prod 0 ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)))
def U (k : Idx) : Z →L[ℝ] X :=
  cat.comp (.prod 0 ((turn k).comp ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..))))

section
open SmoothBranching.Extensions
variable {z : Z} {v : Z → Z}

lemma U_eq (k : Idx) : U k z = tx 0 (turn k z.2.2) := rfl
lemma N_eq : N0 z = tx 0 z.2.2 := rfl
lemma T_eq : T = Pi.single 0 1 := by ext i; cases i using Fin.cases <;> simp [T]

lemma frame (hz : round z) (i j : Fin 4) :
    eta 4 i j =
      N0 z i * N0 z j - T i * T j + ∑ k, U k z i * U k z j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [eta,Matrix.diagonal_apply,N_eq,T,U_eq,frame3 hz]
  exact (Fin.succ_ne_zero _).symm

lemma sm_ray : sm ray z :=
  cat.contDiff.contDiffAt.comp z (contDiffAt_snd.fst.prodMk (contDiffAt_fst.smul contDiffAt_snd.snd))

lemma dz_ray :
    dz v ray z = tx (v z).2.1 (z.1 • (v z).2.2 + (v z).1 • z.2.2) := by
  have d := cat.hasFDerivAt.comp z
    (hasFDerivAt_snd.fst.prodMk (hasFDerivAt_fst.smul hasFDerivAt_snd.snd))
  change HasFDerivAt ray _ _ at d
  unfold dz
  rw [d.fderiv]
  rfl

lemma dr_ray : Dr ray z = N0 z := by simp [Dr,dz_ray,vr,N_eq]
lemma dt_ray : Dt ray z = T := by simp [Dt,dz_ray,vt,T]
lemma o_ray (i : Idx) : O i ray z = z.1 • U i z := by
  ext j; cases j using Fin.cases <;> simp [O,dz_ray,vo,U_eq]

lemma fdx (f : X → E) (x u : X) :
    fderiv ℝ f x u = ∑ i, u i • pd i f x := by
  conv => lhs; arg 2; rw [show u = ∑ i, u i • Pi.single i (1:ℝ) from by
    ext; simp [Pi.single_apply]]
  simp [pd]

lemma dz_pull {f : X → E} (h : ContDiffAt ℝ ∞ f (ray z)) :
    dz v (f ∘ ray) z = fderiv ℝ f (ray z) (dz v ray z) := by
  unfold dz; rw [fderiv_comp _ (h.differentiableAt (by decide)) sm_ray.df]; rfl

lemma dt_pull {f : X → E} (h : ContDiffAt ℝ ∞ f (ray z)) :
    Dt (f ∘ ray) z = pd 0 f (ray z) := by
  unfold Dt pd; rw [dz_pull h, ← Dt, dt_ray, T_eq]

lemma o_pull {f : X → E} (h : ContDiffAt ℝ ∞ f (ray z)) (i : Idx) :
    O i (f ∘ ray) z = rot (nxt i) (prv i) f (ray z) := by
  unfold O rot pd
  rw [dz_pull h, ← O, ← map_smul, ← map_smul, ← map_sub, o_ray]
  congr 1
  ext j; cases j using Fin.cases <;> simp [U_eq,ray,turn_eq,Pi.single_apply,mul_sub]

variable {f : X → ℝ}

def pairH (u w : X) (H : Hess ℝ) := ∑ i, ∑ j, u i * w j * H i j

lemma dz_eval {g : Z → X} (h : sm g z) (i : Fin 4) :
    dz v (fun z => g z i) z = dz v g z i := by
  unfold dz; rw [fderiv_apply h.df]; rfl

lemma dz_grad {u : Z → X} (h : ContDiffAt ℝ ∞ f (ray z)) (hu : sm u z) :
    dz v (fun z => fderiv ℝ f (ray z) (u z)) z =
      fderiv ℝ f (ray z) (dz v u z) + pairH (dz v ray z) (u z) (hess f (ray z)) := by
  have k (i : Fin 4) : sm (fun z => u z i) z := (contDiffAt_pi.mp hu) i
  have p (i : Fin 4) : ContDiffAt ℝ ∞ (pd i f) (ray z) := h.pd _ le_rfl
  have q (i : Fin 4) : sm (pd i f ∘ ray) z := (p i).comp _ sm_ray
  simp only [fdx,smul_eq_mul]
  refine (dz_sum (fun i => (k i).mul (q i))).trans ?_
  rw [pairH, Finset.sum_comm (f := fun i j => dz v ray z i * u z j * hess f (ray z) i j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_mul (k i) (q i), dz_eval hu, dz_pull (p i), fdx]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold hess; rw [smul_eq_mul]; ring

lemma oo_pull (h : ∀ᶠ x in 𝓝 (ray z), ContDiffAt ℝ ∞ f x) (i j : Idx) :
    O i (O j (f ∘ ray)) z =
      z.1 * fderiv ℝ f (ray z) (U j (vo i z)) +
      z.1^2 * pairH (U i z) (U j z) (hess f (ray z)) := by
  have s := (U j).contDiff (n := ∞) |>.contDiffAt (x := z)
  have t : sm Prod.fst z := contDiffAt_fst
  have e : O j (f ∘ ray) =ᶠ[𝓝 z] (fun z => fderiv ℝ f (ray z) (z.1 • U j z)) := by
    filter_upwards [sm_ray.continuousAt.tendsto.eventually h] with w k
    rw [O,dz_pull k,← O,o_ray]
  refine (dz_congr e).trans ?_
  rw [dz_grad (u := fun z => z.1 • U j z) h.self_of_nhds (t.smul s), dz_smul t s, dz_fst,
    show dz (vo i) (U j) z = U j (vo i z) from by unfold dz; rw [(U j).fderiv],
    show (vo i z).1 = 0 from rfl, zero_smul, zero_add, map_smul, ← O, o_ray, smul_eq_mul]
  congr 1
  unfold pairH
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma frame_box (hz : round z) (H : Hess ℝ) :
    boxJet (eta 4) H = pairH (N0 z) (N0 z) H - pairH T T H +
      ∑ i, pairH (U i z) (U i z) H := by
  simp only [boxJet,pairH,frame hz,smul_eq_mul,add_mul,sub_mul,
    Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  congr 1
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma cylinder_flat (h : ContDiff ℝ ∞ f) (hz : round z) :
    z.1^2 * boxJet (eta 4) (hess f (ray z)) =
      lap (f ∘ ray) z + 2*z.1 * Dr (f ∘ ray) z +
      z.1^2 * (Dr (Dr (f ∘ ray)) z - Dt (Dt (f ∘ ray)) z) := by
  have r : Dr (f ∘ ray) = fun z => fderiv ℝ f (ray z) (N0 z) := by
    funext w; rw [Dr,dz_pull h.contDiffAt,← Dr,dr_ray]
  have t : Dt (f ∘ ray) = fun z => fderiv ℝ f (ray z) T := by
    funext w; rw [Dt,dz_pull h.contDiffAt,← Dt,dt_ray]
  rw [frame_box hz,r,t,Dr,Dt,dz_grad h.contDiffAt N0.contDiff.contDiffAt,
    dz_grad (u := fun _ => T) h.contDiffAt contDiffAt_const, dz_const,
    show dz vr N0 z = 0 from by
      unfold dz; rw [N0.fderiv]; ext i; cases i using Fin.cases <;> rfl,
    ← Dr, ← Dt, dr_ray, dt_ray]
  have s : ∑ i, U i (vo i z) = (-2:ℝ) • N0 z := by
    ext i
    cases i using Fin.cases <;> simp [U_eq,N_eq,vo,turn_twice]
  simp only [map_zero,lap,oo_pull (.of_forall fun _ => h.contDiffAt),
    Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,s,map_smul,smul_eq_mul]
  ring

end

/-! ## The transform -/

def sphere : Measure N := ENNReal.ofReal ((2*π)⁻¹) • roundArea 3
def unit : Set N := {n | circle n}
lemma compact_unit : IsCompact unit := isCompact_rad_eq _

instance : IsFiniteMeasure sphere := by
  exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)⟩

lemma sphere_ae : ∀ᵐ n ∂sphere, circle n := by
  rw [ae_iff,sphere, Measure.smul_apply, ae_iff.mp Round.ae_unit, smul_zero]

lemma sphere_rest : sphere.restrict unit = sphere := Measure.restrict_eq_self_of_ae_mem sphere_ae

omit [NormedSpace ℝ E] in
lemma int_sphere {g : N → E} (h : ∀ n, circle n → ContinuousAt g n) :
    Integrable g sphere := by
  rw [← sphere_rest]
  exact ContinuousOn.integrableOn_compact compact_unit
    (fun n hn => (h n hn).continuousWithinAt)

def q (n : N) : X := tx 1 n
def listen (x : X) (n : N) : Z := (0,x ⬝ᵥ q n,n)
def plane (g : Z → ℝ) (x : X) := ∫ n, g (listen x n) ∂sphere

lemma q_cd : ContDiff ℝ ∞ q :=
  cat.contDiff.comp (contDiff_const.prodMk contDiff_id)

lemma dot_q (x : X) (n : N) : x ⬝ᵥ q n = x 0 + sp x ⬝ᵥ n := by
  rw [dotProduct,Fin.sum_univ_succ,q,tx_zero,mul_one]; rfl

lemma listen_cd : ContDiff ℝ ∞ (Function.uncurry listen) :=
  contDiff_const.prodMk ((ContDiff.sum fun i _ =>
    (contDiff_pi.mp contDiff_fst i).mul
      (contDiff_pi.mp (q_cd.comp contDiff_snd) i)).prodMk contDiff_snd)

variable {g : Z → ℝ}

lemma Field.tab (h : Field g) (x : X) (n : N) (hn : circle n) :
    ContDiffAt ℝ ∞ (fun p : X × N => g (listen p.1 p.2)) (x,n) :=
  (h.sm (z := Function.uncurry listen (x,n)) hn).comp _ listen_cd.contDiffAt

lemma Field.ct (h : Field g) (x : X) (n : N) (hn : circle n) :
    ContinuousAt (fun n => g (listen x n)) n :=
  (h.tab x n hn).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

lemma Field.plane_cd (h : Field g) : ContDiff ℝ ∞ (plane g) := by
  unfold plane
  rw [← sphere_rest]
  exact contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_setIntegral_compact compact_unit (h.tab x) (by decide)

lemma diff_plane (h : Field g) (x v : X) :
    fderiv ℝ (plane g) x v =
      ∫ n, (v ⬝ᵥ q n) * Dt g (listen x n) ∂sphere := by
  let j (t : ℝ) := x + t • v
  have d : HasDerivAt j v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have j0 : j 0 = x := by simp [j]
  have a := (h.plane_cd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ d
  rw [j0] at a
  have b := hasDerivAt_setIntegral_compact (μ := sphere)
    (f := fun t n => g (listen (j t) n)) (x := 0) compact_unit
    (fun n hn => ((h.tab (j 0) n hn).comp (f := fun p => (j p.1,p.2))
      (0,n) (by unfold j; fun_prop)).of_le (by decide))
  rw [sphere_rest] at b
  refine (a.unique b).trans (integral_congr_ae (sphere_ae.mono fun n hn => ?_))
  let l (t : ℝ) := listen (j t) n
  have dl : HasDerivAt l ((v ⬝ᵥ q n) • vt (l 0)) 0 := by
    simp only [l,listen,j,add_dotProduct,smul_dotProduct,smul_eq_mul,vt,
      Prod.smul_mk,smul_zero,mul_zero,mul_one]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk ?_ (hasDerivAt_const ..))
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (v ⬝ᵥ q n)).const_add (x ⬝ᵥ q n)
  refine ((h.sm (z := l 0) hn).df.hasFDerivAt.comp_hasDerivAt _ dl).deriv.trans ?_
  rw [map_smul, show l 0 = listen x n from by simp [l,j0]]
  rfl

def qi (i : Fin 4) (z : Z) := q z.2.2 i

lemma qi_sm (i : Fin 4) : Sm (qi i) := fun _ _ =>
  (contDiffAt_pi.mp (q_cd.comp contDiff_snd.snd).contDiffAt) i

lemma dt_qi (i : Fin 4) (z : Z) : Dt (qi i) z = 0 := by
  let k (n : N) := q n i
  have d : Differentiable ℝ k := (contDiff_pi.mp q_cd i).differentiable (by decide)
  have p := (d _).hasFDerivAt.comp z hasFDerivAt_snd.snd
  change HasFDerivAt (qi i) _ _ at p
  rw [Dt,dz,p.fderiv]
  exact map_zero (fderiv ℝ k z.2.2)

lemma pd_plane (h : Field g) (i : Fin 4) :
    pd i (plane g) = plane (fun z => qi i z * Dt g z) := by
  funext x
  rw [pd,diff_plane h,plane]
  simp [qi,listen]

lemma plane_wave (h : Field g) (x : X) : boxJet (eta 4) (hess (plane g) x) = 0 := by
  let f (j : Fin 4) (z : Z) := qi j z * Dt g z
  let b (i : Fin 4) := if i.val = 0 then (-1 : ℝ) else 1
  have a (j : Fin 4) : Field (f j) := h.dt.smul (qi_sm _)
  simp only [boxJet,hess,eta,Matrix.diagonal_apply,smul_eq_mul,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp only [← ite_mul,pd_plane h]
  change ∑ i, b i * pd i (plane (f i)) x = 0
  simp only [pd_plane (a _),plane,← integral_const_mul]
  let F (i : Fin 4) (z : Z) := b i * (qi i z * Dt (f i) z)
  have c (i : Fin 4) : Field (F i) :=
    ((a i).dt.smul (qi_sm _)).smul (fun _ _ => contDiffAt_const)
  change ∑ i, (∫ n, F i (listen x n) ∂sphere) = 0
  rw [← integral_finsetSum _ (fun i _ => int_sphere ((c i).ct x))]
  refine integral_eq_zero_of_ae (sphere_ae.mono fun n hn => ?_)
  let z := listen x n
  have hz : round z := hn
  have e (i : Fin 4) : F i z = (b i * (q n i * q n i)) * Dt (Dt g) z := by
    have d : Dt (f i) z = _ := dz_mul (qi_sm i hz) (h.dt.sm hz)
    rw [← Dt,dt_qi] at d
    unfold F
    rw [d,qi, show z.2.2 = n from rfl]
    unfold Dt
    ring
  change ∑ i, F i z = 0
  simp only [e,← Finset.sum_mul]
  rw [Fin.sum_univ_succ]
  have d := hn.dot
  rw [dotProduct] at d
  simp [b,q,d]

def swell (g : Z → ℝ) := plane g ∘ ray

lemma dt_swell (h : Field g) : Dt (swell g) = swell (Dt g) := by
  funext z
  rw [swell,dt_pull h.plane_cd.contDiffAt,pd_plane h]
  simp [qi,q,swell]

def weightCL (x : N) : N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun n => x ⬝ᵥ n, dotProduct_add x⟩,fun t n => dotProduct_smul t x n⟩

private lemma skew (i : Idx) (z : Z) (n : N) :
    sp (ray z) ⬝ᵥ turn i n = -((z.1 • U i z) ⬝ᵥ q n) := by
  rw [smul_dotProduct,dot_q,U_eq]
  simp [ray,smul_dotProduct,turn_eq,dotProduct_sub,sub_dotProduct,dotProduct_smul]
  ring

lemma o_swell (h : Field g) (i : Idx) : O i (swell g) = swell (O i g) := by
  funext z
  rw [swell,O,dz_pull h.plane_cd.contDiffAt,diff_plane h,← O,o_ray,swell]
  let x := ray z
  let v := z.1 • U i z
  let b (n : N) := Dt g (listen x n)
  have u (n : N) (hn : circle n) :
      ContDiffAt ℝ 1 (g ∘ listen x) n :=
    ((h.tab x n hn).comp n (f := fun m => (x,m))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  have k := Round.integral_skew (turn i).toLinearMap (turn_dot i) u
  have e : (∫ n, fderiv ℝ (g ∘ listen x) n (turn i n) ∂sphere) = 0 := by
    rw [sphere,integral_smul_measure]
    change (∫ n, fderiv ℝ (g ∘ listen x) n (turn i n) ∂roundArea 3) = 0 at k
    rw [k,smul_zero]
  let a (n : N) := (v ⬝ᵥ q n) * b n
  have j : Integrable a sphere := int_sphere fun n hn => by
    unfold a; simp only [dot_q]
    exact (continuousAt_const.add (weightCL (sp v)).continuous.continuousAt).mul (h.dt.ct x n hn)
  symm
  refine sub_eq_zero.mp ?_
  refine (integral_sub (int_sphere ((h.o i).ct x)) j).symm.trans ?_
  refine (integral_congr_ae (sphere_ae.mono fun n hn => ?_)).trans e
  have d := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) n).prodMk
    (((weightCL (sp x)).hasFDerivAt.const_add (x 0)).prodMk (hasFDerivAt_id n))
  rw [show (fun m => (0,x 0 + weightCL (sp x) m,id m)) = listen x from by
    funext m; rw [listen,dot_q]; rfl] at d
  rw [((h.sm (z := listen x n) hn).df.hasFDerivAt.comp n d).fderiv]
  unfold a b O Dt dz
  rw [← smul_eq_mul, ← map_smul, ← map_sub, ContinuousLinearMap.comp_apply]
  congr 1
  change _ = (0,sp (ray z) ⬝ᵥ turn i n,turn i n)
  simp [vo,vt,listen,skew,v]

lemma Field.swell (h : Field g) : Field (swell g) where
  sm _ _ := h.plane_cd.contDiffAt.comp _ sm_ray
  tail r := by
    obtain ⟨d,k⟩ := h.tail 0
    use d + (|r|+1)
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |r|))]
      with s a y hy e
    have l : d + radius (ray (s,y)) < |ray (s,y) 0| := by
      rw [radius_ray hy]
      exact (add_lt_add_right a _).trans
        (lt_of_not_ge fun p => e ⟨abs_le.mp p,hy⟩)
    have c := sm_ray (z := (s,y)) |>.continuousAt
    filter_upwards [ContinuousAt.eventually_lt
      (continuousAt_const.add (continuous_radius.continuousAt.comp c))
      (((continuous_apply 0).continuousAt.comp c).abs)
      l] with z hz
    refine integral_eq_zero_of_ae (sphere_ae.mono fun n hn =>
      (k.self_of_nhds (_ , n) hn ?_).self_of_nhds)
    change (ray z ⬝ᵥ q n,n) ∉ _
    rw [dot_q]
    intro u
    have w := abs_dotProduct_le (sp (ray z)) n
    rw [hn,mul_one] at w
    exact hz.not_ge ((abs_sub _ _ |>.trans (add_le_add (abs_le.mpr u.1) w)).trans_eq rfl |>.trans' (by simp))

/-- Outward null derivative of the radius times the wave. -/
def peak (g : Z → ℝ) (z : Z) :=
  swell g z + z.1 * (Dr (swell g) z + Dt (swell g) z)

lemma fst_sm : Sm Prod.fst := fun _ _ => contDiffAt_fst

lemma Field.peak (h : Field g) : Field (peak g) :=
  h.swell.add ((h.swell.dr.add h.swell.dt).smul fst_sm)

lemma dz_peak (h : Field g) {z : Z} {v : Z → Z} (hz : round z) :
    dz v (peak g) z =
      dz v (swell g) z + ((v z).1 * (Dr (swell g) z + Dt (swell g) z) +
        z.1 * (dz v (Dr (swell g)) z + dz v (Dt (swell g)) z)) := by
  have a := h.swell.sm hz
  have b : sm (fun z => Dr (swell g) z + Dt (swell g) z) z := a.dr.add a.dt
  refine (dz_add a (contDiffAt_fst.mul b)).trans ?_
  rw [dz_mul (fst_sm hz) b,dz_add a.dr a.dt,dz_fst]

lemma peak_eq (h : Field g) {z : Z} (hz : round z) :
    z.1 * (Dr (peak g) z - Dt (peak g) z) = -lap (swell g) z := by
  have e := cylinder_flat h.plane_cd hz
  rw [plane_wave h,mul_zero,← swell] at e
  rw [Dr,Dt,dz_peak h hz,dz_peak h hz,← Dt,← Dr]
  rw [dz_dt_dr (h.swell.sm hz)]
  dsimp [vt,vr]
  linear_combination -e

lemma peak_view (h : Field g) (z : Z) :
    peak g z = swell g z +
      z.1 * fderiv ℝ (plane g) (ray z) (N0 z + T) := by
  rw [peak,swell,Dr,Dt,dz_pull h.plane_cd.contDiffAt,dz_pull h.plane_cd.contDiffAt,
    ← Dr,← Dt,dr_ray,dt_ray,map_add]

lemma peak_pair (h : Field g) (z : Z) :
    2 * z.1 * swell (Dt g) z = peak g z - peak g (mirror z) := by
  have n : N0 (mirror z) = -N0 z := by
    ext i; cases i using Fin.cases <;> simp [N_eq,mirror]
  rw [peak_view h,peak_view h,n,← dt_swell h]
  unfold swell Function.comp
  -- apply tangent formula
  rw [ray_mirror,map_add,map_add,map_neg]
  have d := dz_pull (v := vt) (z := z) h.plane_cd.contDiffAt
  rw [← Dt,← Dt,dt_ray] at d
  change Dt (fun z => plane g (ray z)) z = _ at d
  rw [d]
  unfold mirror
  ring

/-! ## Cap asymptotics -/

def tau (z : Z) := z.2.1+z.1

def returnWave (g : Z → ℝ) (z : Z) := g (0,tau z,z.2.2)

lemma sphere_height {n : N} (hn : circle n) {f : ℝ → ℝ}
    (h : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1))) :
    (∫ u, f (n ⬝ᵥ u) ∂sphere) = ∫ t in Ioo (-1) 1, f t := by
  rw [sphere,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Round.integral_height hn h, inv_smul_smul₀ (by positivity)]

private def scan (g : Z → ℝ) (z : Z) (h : ℝ) (n : N) :=
  g (0,z.2.1 + z.1*h,n) + z.1 * ((1+h) * Dt g (0,z.2.1 + z.1*h,n))

private lemma scan_ct (hg : Field g) (z : Z) {h : ℝ} {n : N} (hn : circle n) :
    ContinuousAt (Function.uncurry (scan g z)) (h,n) := by
  let t (p : Y) : Z := (0,z.2.1+z.1*p.1,p.2)
  have c : ContinuousAt t (h,n) := by unfold t; fun_prop
  have a := hg.sm (z := t (h,n)) hn
  exact (a.continuousAt.comp c).add (continuousAt_const.mul
    ((continuousAt_const.add continuousAt_fst).mul (a.dt.continuousAt.comp c)))

private lemma scan_ftc (hg : Field g) {z : Z} (hz : round z) :
    (∫ u, scan g z (z.2.2 ⬝ᵥ u) z.2.2 ∂sphere) = 2 * returnWave g z := by
  let t (h : ℝ) : Z := (0,z.2.1+z.1*h,z.2.2)
  have d (h : ℝ) :
      HasDerivAt (fun s => (1+s)*g (t s)) (scan g z h z.2.2) h := by
    have a : HasDerivAt t (z.1 • vt (t h)) h := by
      simpa [t,vt] using (hasDerivAt_const h (0:ℝ)).prodMk
        ((((hasDerivAt_id' h).const_mul z.1).const_add z.2.1).prodMk (hasDerivAt_const h z.2.2))
    have b := (hg.sm (z := t h) hz).df.hasFDerivAt.comp_hasDerivAt _ a
    rw [map_smul,smul_eq_mul,← dz,← Dt] at b
    refine (((hasDerivAt_id' h).const_add 1).mul b).congr_deriv ?_
    simp only [Function.comp_apply,t,scan]; ring
  have c : Continuous (fun h => scan g z h z.2.2) :=
    continuous_iff_continuousAt.mpr fun h =>
      (scan_ct hg z hz).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const)
  refine (sphere_height hz c.aestronglyMeasurable).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ => d h) (c.intervalIntegrable ..)]
  norm_num [returnWave,t,tau]

private lemma scan_peak (hg : Field g) {z : Z} (hz : round z) :
    peak g z - 2 * returnWave g z =
      ∫ n, scan g z (z.2.2 ⬝ᵥ n) n - scan g z (z.2.2 ⬝ᵥ n) z.2.2 ∂sphere := by
  have wc := (weightCL z.2.2).continuous
  have a : Integrable (fun n => ((N0 z + T) ⬝ᵥ q n)*Dt g (listen (ray z) n)) sphere :=
    int_sphere fun n hn => by
      simp only [add_dotProduct,dot_q,T,N_eq,tx_zero,sp_tx,zero_dotProduct]
      exact ((continuousAt_const.add wc.continuousAt).add continuousAt_const).mul
        (hg.dt.ct _ n hn)
  rw [peak_view hg,diff_plane hg,← scan_ftc hg hz,← integral_const_mul]
  let i := int_sphere (hg.ct (ray z))
  refine (congrArg (· - _) (integral_add i (a.const_mul z.1)).symm).trans ?_
  have j : Integrable (fun n => scan g z (z.2.2 ⬝ᵥ n) z.2.2) sphere :=
    int_sphere fun _ _ => (scan_ct hg z hz).tendsto.comp (wc.continuousAt.prodMk_nhds continuousAt_const)
  refine (integral_sub (i.add (a.const_mul _)) j).symm.trans (integral_congr_ae (.of_forall fun n => ?_))
  simp [scan,listen,add_dotProduct,dot_q,T,N_eq,ray,smul_dotProduct,add_comm]

private lemma cap_bound {n : N} (hn : circle n) (f : N → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ m, circle m → f m = 0 ∨ (|f m| ≤ a ∧ 1 - n ⬝ᵥ m ≤ b)) :
    |∫ m, f m ∂sphere| ≤ b*a := by
  let k := (Icc (1-b) 1).indicator (fun _ => a)
  have j : Measurable k := measurable_const.indicator measurableSet_Icc
  have k0 (x) : 0 ≤ k x := indicator_nonneg (fun _ _ => ha) x
  have i : Integrable (fun m => k (n ⬝ᵥ m)) sphere :=
    Integrable.of_bound (j.comp (weightCL n).continuous.measurable).aestronglyMeasurable a
      (.of_forall fun m => by
        rw [Real.norm_of_nonneg (k0 _)]
        unfold k; rw [indicator_apply]; split <;> simp [ha])
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  swap
  · rw [sphere_height hn j.aestronglyMeasurable]
    have l : Integrable k := IntegrableOn.integrable_indicator (integrable_const a) measurableSet_Icc
    refine (setIntegral_le_integral l (.of_forall k0)).trans ?_
    unfold k
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    simp [hb]
  · filter_upwards [sphere_ae] with m hm
    rcases h m hm with e | ⟨e,d⟩
    · simpa [e] using k0 (n ⬝ᵥ m)
    have u : n ⬝ᵥ m ≤ 1 := by simpa [hn,hm] using (abs_le.mp (abs_dotProduct_le n m)).2
    simp [k, indicator_of_mem (show n ⬝ᵥ m ∈ Icc (1-b) 1 from ⟨by linarith,u⟩),e]

lemma radiation (hg : Field g) :
    ∃ d : ℝ, 0 < d ∧ ∀ B : ℝ, d ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ A : ℝ, ∀ σ : ℝ, |σ| = 1 → ∀ z, round z → A ≤ σ*z.1 →
        σ*tau z ≤ B →
        |peak g z - 2 * returnWave g z| ≤ if |tau z| ≤ B then ε else 0 := by
  obtain ⟨d,p⟩ := hg.tail 0
  refine ⟨|d|+1,by positivity,?_⟩
  intro B hB ε hε
  have B0 : 0 < B := (by positivity : 0 < |d|+1).trans_le hB
  let f (y : Y) := (g (0,y),Dt g (0,y))
  have c : ContinuousOn f (block B) := fun y hy =>
    (((hg.sm (z := (0,y)) hy.2).prodMk (hg.dt.sm hy.2)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  let u := ε / (6*B)
  have u0 : 0 < u := by unfold u; positivity
  obtain ⟨δ,δ0,k⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_block _).uniformContinuousOn_of_continuous c) u u0
  use 1 + 4*B/δ^2
  intro σ hσ z hz a b
  have r : 1 ≤ σ*z.1 := (le_add_of_nonneg_right (by positivity)).trans a
  have r0 : 0 < σ*z.1 := zero_lt_one.trans_le r
  have e : |z.1| = σ*z.1 := by
    rw [← abs_of_pos r0]; simp [abs_mul,hσ]
  rw [scan_peak hg hz]
  refine (cap_bound hz _ (a := if |tau z| ≤ B then 3*(σ*z.1)*u else 0)
    (b := 2*B/(σ*z.1)) (by split <;> positivity) (by positivity) ?_).trans ?_
  swap
  · split
    · unfold u
      apply le_of_eq
      generalize σ*z.1 = r' at r0 ⊢
      field_simp
      ring
    · simp
  intro n hn
  let m := z.2.2
  let h := m ⬝ᵥ n
  let t := z.2.1+z.1*h
  have hm : circle m := hz
  change scan g z h n - scan g z h m = _ ∨
    (|scan g z h n - scan g z h m| ≤ _ ∧ 1-h ≤ _)
  by_cases l : |t| ≤ B
  swap
  · left
    have zero (v : N) (hv : circle v) : scan g z h v = 0 := by
      have q := p.self_of_nhds (t,v) hv fun j =>
        l ((abs_le.mpr j.1).trans (by linarith only [hB,le_abs_self d]))
      have s : Dt g (0,t,v) = 0 := (dz_congr q).trans (dz_const _)
      rw [scan,s,q.self_of_nhds]
      simp
    rw [zero n hn,zero m hm,sub_self]
  right
  have hh : -1 ≤ h ∧ h ≤ 1 := abs_le.mp (by simpa [h,hm,hn] using abs_dotProduct_le m n)
  have j : (1-h)*(σ*z.1) = σ*tau z - σ*t := by unfold tau t; ring
  have tl : -B ≤ σ*t := (abs_le.mp (by simpa [abs_mul,hσ] using l : |σ*t| ≤ B)).1
  have cap : 1-h ≤ 2*B/(σ*z.1) := (le_div_iff₀ r0).mpr (by linarith only [j,b,tl])
  have inside : |tau z| ≤ B := by
    have s : |σ*tau z| ≤ B := abs_le.mpr ⟨tl.trans (sub_nonneg.mp
      (j ▸ mul_nonneg (sub_nonneg.mpr hh.2) r0.le)),b⟩
    simpa [abs_mul,hσ] using s
  rw [ite_eq_left inside]
  refine ⟨?_,cap⟩
  have dist : dist n m < δ := by
    rw [dist_eq_norm]
    refine (norm_le_rad (n-m)).trans_lt (lt_of_pow_lt_pow_left₀ 2 δ0.le ?_)
    rw [rad_sq, dotProduct_sub,sub_dotProduct,sub_dotProduct,hn.dot,hm.dot,dotProduct_comm n m]
    change 1-h-(h-1) < _
    have a' := (div_lt_iff₀ (sq_pos_of_pos δ0)).mp
      ((lt_one_add _).trans_le a)
    have : 2*B/(σ*z.1) < δ^2/2 := (div_lt_iff₀ r0).mpr (by linarith only [a'])
    linarith only [this,cap]
  have i := k (t,n) ⟨abs_le.mp l,hn⟩ (t,m) ⟨abs_le.mp l,hm⟩
    (by simpa [Prod.dist_eq,δ0] using dist)
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at i
  rw [scan,scan,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, e]
  refine (add_le_add i.1.le (mul_le_mul_of_nonneg_left
    (mul_le_mul (by rw [abs_le]; constructor <;> linarith only [hh] : |1+h| ≤ 2) i.2.le
      (abs_nonneg _) (by norm_num)) r0.le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right r u0.le]

/-! ## Flux -/

lemma avg_const (c : ℝ) (f : Z → ℝ) (r : ℝ) :
    avg r (fun z => c * f z) = c * avg r f :=
  integral_const_mul ..

lemma avg_le {f g : Z → ℝ} {r : ℝ} (h : Field f) (k : Field g)
    (p : ∀ y, roundY y → f (r,y) ≤ g (r,y)) : avg r f ≤ avg r g :=
  integral_mono_ae (h.integrable _) (k.integrable _) (side_ae.mono p)

lemma Field.cmul {f : Z → ℝ} (h : Field f) (c : ℝ) : Field (fun z => c * f z) :=
  h.smul (fun _ _ => contDiffAt_const)

lemma dz_sq {z : Z} {f : Z → ℝ} (h : sm f z) {v : Z → Z} :
    dz v (fun z => f z ^ 2) z = 2 * f z * dz v f z := by
  simp only [pow_two]
  rw [dz_mul h h]
  ring

def angular (g : Z → ℝ) (z : Z) := ∑ i, (O i (swell g) z)^2

lemma angular_nn (g : Z → ℝ) (z : Z) : 0 ≤ angular g z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Field.angular (h : Field g) : Field (angular g) :=
  Field.sum fun i => (h.swell.o i).sq

lemma angular_axis (h : Field g) (y : Y) : angular g (0,y) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [swell,O,dz_pull h.plane_cd.contDiffAt,← O,o_ray]
  simp

private def stream (g : Z → ℝ) (i : Idx) (z : Z) := peak g z * O i (swell g) z

private lemma stream_eq (h : Field g) {z : Z} (hz : round z) :
    2 * ((∑ i, O i (stream g i) z) - peak g z * lap (swell g) z) =
      2 * angular g z + z.1 * (Dr (angular g) z + Dt (angular g) z) := by
  let p := swell g
  have s : sm p z := h.swell.sm hz
  have d (v : Z → Z) : dz v (angular g) z =
      ∑ i, dz v (fun z => (O i p z)^2) z :=
    dz_sum fun i => (s.o i).pow 2
  rw [Dr, Dt,d,d,angular,lap]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : O i (stream g i) z = O i (peak g) z * O i p z + peak g z * O i (O i p) z :=
    dz_mul (h.peak.sm hz) (s.o i)
  have b : O i (peak g) z = O i p z + z.1 * (Dr (O i p) z + Dt (O i p) z) := by
    rw [dz_dr_o s,dz_dt_o s,O,dz_peak h hz, show (vo i z).1 = 0 from rfl,zero_mul,zero_add]
  rw [a,b,dz_sq (s.o i),dz_sq (s.o i)]
  unfold p Dt Dr
  ring

def flux (g : Z → ℝ) (w : ℝ → ℝ) (z : Z) :=
  w (tau z) * (peak g z ^ 2 - angular g z)

lemma tau_sm {z : Z} : sm tau z := contDiffAt_snd.fst.add contDiffAt_fst

lemma dz_tau {z : Z} {v : Z → Z} : dz v tau z = (v z).2.1 + (v z).1 := by
  refine (dz_add contDiffAt_snd.fst contDiffAt_fst).trans ?_
  rw [dz_t,dz_fst]

private lemma field_flux (h : Field g) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    Field (flux g w) :=
  (h.peak.sq.sub h.angular).smul (fun _ _ => hw.contDiffAt.comp _ tau_sm)

private lemma flux_eq (h : Field g) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (r : ℝ) :
    r * deriv (fun r => avg r (flux g w)) r =
      avg r (fun z => 2 * (w (tau z) - z.1 * deriv w (tau z)) * angular g z) := by
  let W := w ∘ tau
  let g' (z : Z) := W z * (peak g z ^ 2 + angular g z)
  let f (i : Idx) (z : Z) := W z * stream g i z
  have a := field_flux h hw
  have b : Sm W := fun _ _ => hw.contDiffAt.comp _ tau_sm
  have c : Field g' := (h.peak.sq.add h.angular).smul b
  have k (i) : Field (stream g i) := h.peak.mul (h.swell.o i)
  have fi (i) : Field (f i) := (k i).smul b
  have fs (i) := (fi i).o i
  let rhs (z : Z) :=
    r * (Dr (flux g w) z - Dt g' z) + 2 * ∑ i, O i (f i) z
  have e : avg r rhs = r * deriv (fun r => avg r (flux g w)) r := by
    unfold rhs
    rw [avg_add ((a.dr.sub c.dt).cmul _) ((Field.sum fs).cmul _),
      avg_const,avg_sub a.dr c.dt,avg_const,avg_sum fs,(a.deriv r).deriv]
    simp [c.dt_avg,(fi _).o_avg]
  refine e.symm.trans (avg_eq fun y hy => ?_)
  let z := (r,y)
  have hz : round z := hy
  have d (v : Z → Z) : dz v W z = ((v z).2.1 + (v z).1) * deriv w (tau z) := by
    unfold dz W
    rw [fderiv_comp _ (hw.differentiable (by decide) _) tau_sm.df,
      ContinuousLinearMap.comp_apply, ← dz,dz_tau]
    rw [← fderiv_apply_one_eq_deriv,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  have j (i) : O i (f i) z = W z * O i (stream g i) z := by
    refine (dz_mul (b hz) ((k i).sm hz)).trans ?_
    rw [d]
    simp [vo,O]
  have p := h.peak.sq.sm hz
  have q := h.angular.sm hz
  have x : Dr (flux g w) z = _ := dz_mul (a := W) (b hz) (p.sub q)
  have u : Dt g' z = _ := dz_mul (b hz) (p.add q)
  change z.1 * (Dr _ z - Dt _ z) + 2 * ∑ i, O i (f i) z =
    2 * (W z - z.1 * deriv w (tau z)) * angular g z
  simp only [x,u,d,j,dz_add p q,dz_sub p q,dz_sq (h.peak.sm hz),← Finset.mul_sum]
  have s := stream_eq h hz
  have t := peak_eq h hz
  unfold Dr Dt at s t
  simp only [vr,vt] at *
  linear_combination W z * s + 2 * W z * peak g z * t

def money (g : Z → ℝ) (r : ℝ) := avg r (flux g (fun _ => 1))

lemma Field.avg_cd {f : Z → ℝ} (h : Field f) : ContDiff ℝ 1 (fun r => avg r f) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun r => (h.deriv r).differentiableAt, ?_⟩
  rw [show _root_.deriv (fun r => avg r f) = _ from funext fun r => (h.deriv r).deriv]
  exact h.dr.avg_continuous

lemma money_cd (h : Field g) : ContDiff ℝ 1 (money g) :=
  (field_flux h contDiff_const).avg_cd

lemma money_rate (h : Field g) (r : ℝ) :
    r * deriv (money g) r = 2 * avg r (angular g) := by
  unfold money; rw [flux_eq h contDiff_const]
  simp [avg_const]

lemma avg_angle (g : Z → ℝ) (r : ℝ) : 0 ≤ avg r (angular g) :=
  integral_nonneg fun _ => angular_nn ..

private def gate (σ B t : ℝ) := Real.smoothTransition (B - σ*t)

private lemma gate_cd (σ B : ℝ) : ContDiff ℝ ∞ (gate σ B) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma flux_mono (h : Field g) (σ B : ℝ) :
    MonotoneOn (fun s => avg (σ*s) (flux g (gate σ B))) (Ici 0) := by
  let f := flux g (gate σ B)
  let F (r : ℝ) := avg r f
  have a : Differentiable ℝ F :=
    (field_flux h (gate_cd σ B)).avg_cd.differentiable one_ne_zero
  have d (s) : HasDerivAt (fun s => F (σ*s)) (deriv F (σ*s) * σ) s := by
    simpa using! (a _).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul σ)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => (d s).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro s hs
  change 0 < s at hs
  rw [(d s).deriv]
  apply nonneg_of_mul_nonneg_right _ hs
  rw [show s * (deriv F (σ*s) * σ) = σ*s * deriv F (σ*s) from by ring]
  unfold F f
  rw [flux_eq h (gate_cd ..)]
  refine integral_nonneg fun y => mul_nonneg (mul_nonneg (by norm_num) ?_) (angular_nn ..)
  refine sub_nonneg.mpr (le_trans ?_ (Real.smoothTransition.nonneg _))
  let t := tau (σ*s,y)
  have e : deriv (gate σ B) t = deriv Real.smoothTransition (B-σ*t) * (-σ) := by
    simpa using! (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by decide) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul σ).const_sub B)).deriv
  change σ*s * deriv (gate σ B) t ≤ 0
  rw [e]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg σ) hs.le)
    (Real.smoothTransition.monotone.deriv_nonneg (x := B-σ*t))]

private lemma env {j : Y → Y} {r : ℝ} {f : Z → ℝ} {k : Y → ℝ} (h : Field f)
    (e : MeasurePreserving j side side) (i : Integrable k side)
    (p : ∀ y, roundY y → f (r,y) ≤ k (j y)) :
    avg r f ≤ ∫ y, k y ∂side := by
  refine (integral_mono_ae (h.integrable _) (e.integrable_comp_of_integrable i)
    (side_ae.mono p)).trans ?_
  have a := integral_map e.measurable.aemeasurable (e.map_eq.symm ▸ i.1)
  rw [e.map_eq] at a
  exact a.symm.le

private lemma bound_gate {r σ B ε : ℝ} (h : Field g)
    (k : ∀ z, round z → z.1 = r → σ*tau z ≤ B →
      |peak g z - 2 * returnWave g z| ≤ if |tau z| ≤ B then ε else 0) :
    avg r (flux g (gate σ B)) ≤
      8 * energy g 0 + side.real (block B) * (2*ε^2) := by
  let j (y : Y) := (y.1+r, y.2)
  have a := (h.sq.cmul 8).integrable 0
  let b := (block B).indicator fun _ => 2*ε^2
  have ib : Integrable b side :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (compact_block _).measure_lt_top.ne)
      (compact_block _).measurableSet
  have e : MeasurePreserving j side side :=
    (measurePreserving_add_right _ _).prod (.id _)
  refine (env (field_flux h (gate_cd σ B)) e (a.add ib) ?_).trans ?_
  · intro y hy
    let z := (r,y)
    change Real.smoothTransition (B-σ*tau z) * _ ≤ 8 * returnWave g z ^ 2 + b (j y)
    have b0 : 0 ≤ b (j y) := indicator_nonneg (fun _ _ => by positivity) _
    obtain ht | ht := le_total B (σ*tau z)
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),zero_mul]
      positivity
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (angular_nn ..))
      (Real.smoothTransition.nonneg _)).trans ?_
    refine (mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
    have d := sq_le_sq' (abs_le.mp (k z hy rfl ht)).1 (abs_le.mp (k z hy rfl ht)).2
    have w := sq_nonneg (peak g z - 4*returnWave g z)
    change peak g z ^ 2 ≤ _
    split at d
    · rename_i he
      have eb : b (j y) = _ :=
        indicator_of_mem (show j y ∈ block B from ⟨abs_le.mp he,hy⟩) _
      linarith only [d,w,eb]
    · linarith only [d,w,b0]
  · simp only [Pi.add_apply]
    rw [integral_add a ib,integral_const_mul]
    unfold b
    rw [integral_indicator (compact_block _).measurableSet,setIntegral_const]
    exact le_rfl

lemma money_bounds (h : Field g) (r : ℝ) :
    0 ≤ money g r ∧ money g r ≤ 8 * energy g 0 := by
  obtain ⟨d,d0,k⟩ := radiation h
  let f := flux g (fun _ => 1)
  obtain ⟨u,p⟩ := (field_flux h contDiff_const : Field f).tail r
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ*|r| = r := by
    rcases le_total 0 r with a|a
    · exact ⟨1,abs_one, by rw [abs_of_nonneg a,one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos a,neg_one_mul,neg_neg]⟩
  let B := max d (1+u+|r|)
  have e : money g r = avg (σ*|r|) (flux g (gate σ B)) := by
    rw [he]
    apply avg_eq
    intro y hy
    by_cases m : y ∈ block u
    · unfold flux gate
      rw [Real.smoothTransition.one_of_one_le]
      have a : σ*tau (r,y) ≤ u+|r| := by
        apply (le_abs_self _).trans
        rw [abs_mul,hs,one_mul]
        exact (abs_add_le ..).trans (add_le_add_left (abs_le.mpr m.1) _)
      linarith only [a,show 1+u+|r| ≤ B from le_max_right ..]
    · have z := (p.self_of_nhds y hy m).self_of_nhds
      simp [flux] at z
      simp [flux,z]
  have mono := flux_mono h σ B
  have r0 := abs_nonneg r
  rw [e]
  constructor
  · refine le_trans ?_ (mono self_mem_Ici r0 r0)
    simp only [mul_zero]
    exact integral_nonneg fun y => by
      rw [flux,angular_axis h,sub_zero]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
  · let k' (ε : ℝ) := 8 * energy g 0 + side.real (block B) * (2*ε^2)
    have c : Continuous k' := by unfold k'; fun_prop
    rw [show 8 * energy g 0 = k' 0 from by simp [k']]
    refine ge_of_tendsto (f := k') (x := 𝓝[>] 0) c.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨A,q⟩ := k B (le_max_left ..) ε hε
    have m := le_max_left |r| A
    refine (mono r0 (r0.trans m) m).trans (bound_gate h ?_)
    intro z hz e'
    apply q σ hs z hz
    rw [e', ← mul_assoc, ← sq, ← sq_abs,hs,one_pow,one_mul]
    exact le_max_right ..

/-! ## Two-sided estimate -/

def pulse (g : Z → ℝ) (z : Z) := z.1 * swell (Dt g) z

lemma Field.pulse (h : Field g) : Field (pulse g) := h.dt.swell.smul fst_sm

def fund (g : Z → ℝ) (r : ℝ) := money g r + money g (-r)

lemma fund_cd (h : Field g) : ContDiff ℝ 1 (fund g) :=
  (money_cd h).add ((money_cd h).comp contDiff_id.neg)

lemma peak_energy (h : Field g) (r : ℝ) :
    2*energy (peak g) r = 2*money g r + r * deriv (money g) r := by
  rw [money_rate h, money]
  unfold flux
  simp only [one_mul]
  rw [avg_sub h.peak.sq h.angular]
  unfold energy
  ring

lemma pulse_energy (h : Field g) (r : ℝ) :
    energy (pulse g) r ≤ energy (peak g) r + energy (peak g) (-r) := by
  unfold energy
  rw [← sub_le_iff_le_add', ← avg_sub h.pulse.sq h.peak.sq]
  refine env (h.pulse.sq.sub h.peak.sq)
    ((MeasurePreserving.id _).prod
      (Round.orthogonal (-LinearMap.id) (fun n => rad_neg n))) (h.peak.sq.integrable _) ?_
  intro y _
  let z := (r,y)
  change pulse g z ^ 2 - peak g z ^ 2 ≤ peak g (mirror z)^2
  have e : pulse g z = (peak g z - peak g (mirror z))/2 := by
    rw [← peak_pair h, pulse]; ring
  rw [e]
  nlinarith [sq_nonneg (peak g z + peak g (mirror z))]

lemma purse (h : Field g) (r : ℝ) :
    (0 ≤ fund g r ∧ fund g r ≤ 16 * energy g 0) ∧
      0 ≤ r * deriv (fund g) r ∧
      energy (pulse g) r ≤ 16 * energy g 0 + r * deriv (fund g) r := by
  have d (s : ℝ) := ((money_cd h).differentiable one_ne_zero s).hasDerivAt
  have e : deriv (fund g) r = _ := ((d r).add ((d (-r)).comp r (hasDerivAt_id' r).neg)).deriv
  have a := money_bounds h r
  have b := money_bounds h (-r)
  constructor
  · unfold fund; constructor <;> linarith only [a,b]
  have k : 0 ≤ r * deriv (fund g) r := by
    rw [e]
    linarith only [money_rate h r, money_rate h (-r),avg_angle g r,avg_angle g (-r)]
  refine ⟨k,(pulse_energy h r).trans ?_⟩
  rw [e] at k ⊢
  linarith only [a,b,k,peak_energy h r,peak_energy h (-r)]

private lemma spent (h : Field g) (d : ℝ) (d0 : 0 ≤ d) :
    ∫ r in Icc (-d) d, ‖deriv (fund g) r‖ ≤ 32 * energy g 0 := by
  let u := fund g
  have c : Continuous (deriv u) := (contDiff_one_iff_deriv.mp (fund_cd h)).2
  have l := neg_nonpos.mpr d0
  change (∫ r in Icc (-d) d, ‖deriv u r‖) ≤ _
  have ft (a b) : (∫ r in a..b, deriv u r) = u b - u a :=
    intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun _ _ => (fund_cd h).differentiable one_ne_zero _) c.continuousOn
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (l.trans d0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (c.norm.intervalIntegrable _ 0) (c.norm.intervalIntegrable _ _)]
  have p : (∫ r in 0..d, ‖deriv u r‖) = u d - u 0 := by
    rw [← ft, intervalIntegral.integral_of_le d0, intervalIntegral.integral_of_le d0]
    exact setIntegral_congr_fun measurableSet_Ioc (fun r hr =>
      Real.norm_of_nonneg (nonneg_of_mul_nonneg_right (purse h r).2.1 hr.1))
  have q : (∫ r in -d..0, ‖deriv u r‖) = -(u 0 - u (-d)) := by
    rw [← ft, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le l,
      intervalIntegral.integral_of_le l, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
    rw [Real.norm_eq_abs,abs_of_nonpos]
    by_contra! a
    exact (mul_neg_of_neg_of_pos hr.2 a).not_ge (purse h r).2.1
  rw [p,q]
  unfold u
  linarith only [(purse h d).1,(purse h (-d)).1,(purse h 0).1]

open Gauge

abbrev Sound (W : Scale) (g : Hy (Z → ℝ)) (A : Hy ℝ) :=
  Slice (fun y C => g (0,y) ≲[W.sub] A*C)

lemma pulse_disk {W : Scale} {g : Hy (Z → ℝ)} {A : Hy ℝ} (h : Ev (Field g))
    (k : Sound W g A) :
    Disk W fun z M => Ev (|z.1| ≤ far W) →
      pulse g z ≲[W.sub] A*M := by
  let S : Hy ℝ := far W
  have ek := (slice_price h).mpr k
  have i : deriv (fund g) ≲g[W.sub, L1 (volume.restrict (Icc (-S) S))] A^2 := by
    refine GBound.lof_integral (h.mono fun h =>
      (contDiff_one_iff_deriv.mp (fund_cd h)).2.norm.continuousOn.integrableOn_compact isCompact_Icc) ?_
    have l : Ev ((∫ r in Icc (-S) S, ‖deriv (fund g) r‖) ∈ Icc 0 (32 * energy g 0)) :=
      (h.and (far_huge W).1).mono fun p =>
        ⟨integral_nonneg (fun _ => norm_nonneg _), spent p.1 _ p.2.le⟩
    simp only [mem_Icc] at l
    ugrow [ek,l]
  majorize [(Major.restrict_iff (.of_forall measurableSet_Icc)).mp i.major1, radii_far W] with r B p q
  by_cases e : Ev (|r| ≤ far W)
  · have l : energy (pulse g) r ≲[W.sub] (A * (√(R W r)*B))^2 := by
      have b : Ev (0 ≤ energy (pulse g) r ∧
          energy (pulse g) r ≤ 16 * energy g 0 + r * deriv (fund g) r) :=
        h.mono fun h => ⟨enn,(purse h r).2.2⟩
      ugrow [ek,p (e.mono fun l => abs_le.mp l),q e,b,Rprops W r,W.K_pos]
    refine ((slice_price (h.mono fun h => h.pulse)).mp l).mono fun y C a _ => ?_
    ugrow [a]
  · exact Major.of_forall fun _ _ k => (e k).elim

/-! ## Radial Duhamel error -/

lemma Field.swell_cd (h : Field g) : ContDiff ℝ ∞ (Drum.swell g) :=
  h.plane_cd.comp (contDiff_iff_contDiffAt.mpr fun _ => sm_ray)
lemma Field.pulse_cd (h : Field g) : ContDiff ℝ ∞ (Drum.pulse g) :=
  contDiff_fst.mul h.dt.swell_cd

lemma o_pulse (h : Field g) (i : Idx) :
    O i (pulse g) = pulse (O i g) := by
  funext z
  refine (dz_mul contDiffAt_fst h.dt.swell_cd.contDiffAt).trans ?_
  rw [dz_fst, show (vo i z).1 = 0 from rfl, zero_mul,zero_add,
    ← dt_swell h, ← O, ← dz_dt_o h.swell_cd.contDiffAt, o_swell h,
    dt_swell (h.o i)]
  rfl

lemma oos (h : Field g) (i : Idx) (z : Z) :
    pulse (O i (O i g)) z = z.1 * O i (O i (swell (Dt g))) z := by
  have e {f : Z → ℝ} (hf : Field f) :
      O i (swell (Dt f)) = swell (Dt (O i f)) := by
    funext z
    rw [← dt_swell hf,← dz_dt_o hf.swell_cd.contDiffAt,o_swell hf,dt_swell (hf.o _)]
  rw [pulse, e h, e (h.o i)]

def back (z : Z) (r : ℝ) : Z := (r,tau z - r,z.2.2)

lemma back_self (z : Z) : back z z.1 = z := by simp [back,tau]
lemma tau_back (z : Z) (r : ℝ) : tau (back z r) = tau z := by simp [tau,back]

lemma back_cd : ContDiff ℝ ∞ (Function.uncurry back) := by
  unfold Function.uncurry back tau; fun_prop
lemma back_deriv {z : Z} {r : ℝ} (h : sm g (back z r)) :
    HasDerivAt (fun s => g (back z s)) (Dr g (back z r) - Dt g (back z r)) r := by
  have d : HasDerivAt (back z) (vr (back z r) - vt (back z r)) r := by
    unfold vr vt
    simp only [Prod.mk_sub_mk, sub_zero, zero_sub]
    exact (hasDerivAt_id' r).prodMk (((hasDerivAt_id' r).const_sub _).prodMk (hasDerivAt_const ..))
  rw [Dr,Dt,dz,dz,← map_sub]
  exact h.df.hasFDerivAt.comp_hasDerivAt r d

private def primitive (s : ℝ) (g : Z → ℝ) (z : Z) :=
  ∫ r in s..z.1, g (back z r)

private lemma primitive_cd (h : ContDiff ℝ ∞ g) (s : ℝ) :
    ContDiff ℝ ∞ (primitive s g) := by
  let f (z : Z) (t : ℝ) := g (back z ((z.1-s)*t+s))
  have c : ContDiff ℝ ∞ (Function.uncurry f) :=
    h.comp (back_cd.comp (f := fun p : Z × ℝ => (p.1,(p.1.1-s)*p.2+s)) (by fun_prop))
  have e : primitive s g = fun z =>
      (z.1-s)*(∫ t in Icc (0:ℝ) 1, f z t) := by
    funext z
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simpa using! (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun r => g (back z r)) (z.1-s) s).symm
  rw [e]
  exact (contDiff_fst.sub contDiff_const).mul (contDiff_iff_contDiffAt.mpr fun z =>
    contDiffAt_setIntegral_compact isCompact_Icc (fun _ _ => c.contDiffAt) (by decide))

private lemma primitive_rhs (h : ContDiff ℝ ∞ g) (s : ℝ) (z : Z) :
    Dr (primitive s g) z - Dt (primitive s g) z = g z := by
  have e : (fun r => primitive s g (back z r)) =
      (fun r => ∫ t in s..r, g (back z t)) := by
    have a (r t : ℝ) : back (back z r) t = back z t := by rw [back,tau_back]; rfl
    simp only [primitive,a]
    rfl
  have c : Continuous (fun t => g (back z t)) :=
    h.continuous.comp (back_cd.continuous.comp (continuous_const.prodMk continuous_id))
  have d := back_deriv (z := z) (r := z.1) (primitive_cd h s).contDiffAt
  rw [e,back_self] at d
  simpa only [back_self] using d.unique (intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable ..) (c.stronglyMeasurableAtFilter ..) c.continuousAt)

lemma field_tau {d : ℝ} (h : Sm g) (k : ∀ z, d < |tau z| → g z = 0) : Field g where
  sm := h
  tail r := by
    use d + (|r|+1)
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |r|))]
      with s a y hy e
    have l : d < |tau (s,y)| := lt_of_not_ge fun p =>
      e ⟨abs_le.mp (by simpa [tau] using
        (abs_sub (tau (s,y)) s).trans (add_le_add p a.le)),hy⟩
    exact (tau_sm.continuousAt.abs.eventually (lt_mem_nhds l)).mono k

private def band (d t : ℝ) := Real.smoothTransition ((d+1)^2-t^2)
private lemma band_cd (d : ℝ) : ContDiff ℝ ∞ (band d) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

-- Duhamel primitive along outgoing null lines

private structure Spill (b d s : ℝ) (g f : Z → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  field : Field f
  terminal (y : Y) : f (s,y) = 0
  eqn (z) : b < |z.1| →
    z.1^2 * (Dr f z - Dt f z) = band d (tau z) * pulse g z

variable {b d s : ℝ}

private lemma spill (b0 : 0 < b) (h : Field g) (d s : ℝ) :
    ∃ f, Spill b d s g f := by
  let k (r : ℝ) := r^2 + Real.smoothTransition (1 - r^2 / b^2)
  have pos (r : ℝ) : 0 < k r := by
    by_cases e : r = 0
    · simp [k,e,Real.smoothTransition.one_of_one_le]
    · exact add_pos_of_pos_of_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  let a (z : Z) := band d (tau z) * pulse g z / k z.1
  have ck : ContDiff ℝ ∞ k :=
    (contDiff_id.pow 2).add (Real.smoothTransition.contDiff.comp (by fun_prop))
  have ca : ContDiff ℝ ∞ a :=
    (((band_cd d).comp (contDiff_iff_contDiffAt.mpr fun _ => tau_sm)).mul h.pulse_cd).div
      (ck.comp contDiff_fst) (fun _ => (pos _).ne')
  have c := primitive_cd ca s
  refine ⟨_,c,field_tau (d := |d+1|) (fun _ _ => c.contDiffAt) ?_,
    fun y => by simp [primitive],?_⟩
  · intro z hz
    have e : band d (tau z) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (sq_le_sq.mpr hz.le))
    simp [primitive,a,tau_back,e]
  · intro z hz
    have le : b^2 ≤ z.1^2 := sq_le_sq.mpr (by simpa [abs_of_pos b0] using hz.le)
    have k' : k z.1 = z.1^2 :=
      (add_eq_left.mpr (Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos b0)).mpr le))))
    rw [primitive_rhs ca]
    unfold a
    rw [← k', mul_div_cancel₀ _ (pos _).ne']

variable {f : Z → ℝ}

private lemma rotate_spill (h : Field g) (k : Spill b d s g f) (i : Idx) :
    Spill b d s (O i g) (O i f) where
  cd := contDiff_iff_contDiffAt.mpr fun _ => sm.o k.cd.contDiffAt i
  field := k.field.o i
  terminal y := by
    have e : (fun y => f (s,y)) = (fun _ => 0) := funext k.terminal
    have v := (k.cd.differentiable (by decide) _).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    change HasFDerivAt (fun x => f (s,x)) _ y at v
    rw [e] at v
    exact DFunLike.congr_fun (v.unique (hasFDerivAt_const _ _)) (vo i (s,y)).2
  eqn z hz := by
    have e : (fun z => z.1^2 * (Dr f z - Dt f z)) =ᶠ[𝓝 z]
        (fun z => band d (tau z) * pulse g z) :=
      (continuousAt_fst.abs.eventually (lt_mem_nhds hz)).mono k.eqn
    have u : dz (vo i) (fun z => band d (tau z)) z = 0 := by
      let a := band d
      change fderiv ℝ (a ∘ tau) z _ = _
      rw [fderiv_comp _ ((band_cd _).differentiable (by decide) _) tau_sm.df,
        ContinuousLinearMap.comp_apply, ← dz,dz_tau]
      simp [vo]
    have t : sm f z := k.cd.contDiffAt
    have a : sm (fun z => z.1^2) z := contDiffAt_fst.pow _
    have c : sm (fun z => Dr f z - Dt f z) z := t.dr.sub t.dt
    have v : sm (fun z => band d (tau z)) z := (band_cd d).contDiffAt.comp z tau_sm
    have l := dz_congr (v := vo i) e
    rw [dz_mul a c,dz_mul v h.pulse_cd.contDiffAt,dz_sub t.dr t.dt,
      u,dz_sq contDiffAt_fst,dz_fst,show (vo i z).1 = 0 from rfl] at l
    rw [dz_dr_o t,dz_dt_o t,← o_pulse h]
    simpa using! l

def weigh (f : Z → ℝ) (z : Z) := z.1 * f z

lemma Field.weigh (h : Field f) : Field (weigh f) := h.smul fst_sm

private lemma spill_flux (h : Field g) (k : Spill b d s g f) (r : ℝ) (hr : b < |r|) :
    energy (weigh f) r - energy (pulse g) r ≤
      r * deriv (energy (weigh f)) r := by
  have a := k.field.weigh.sq
  unfold energy
  rw [← avg_sub a h.pulse.sq,(a.deriv r).deriv,
    ← sub_zero (avg r (Dr _)), ← a.dt_avg (r := r),
    ← avg_sub a.dr a.dt, ← avg_const]
  refine avg_le (a.sub h.pulse.sq) ((a.dr.sub a.dt).cmul r) ?_
  intro y hy
  let z := (r,y)
  have hz : round z := hy
  rw [Dr,Dt,dz_sq (k.field.weigh.sm hz),dz_sq (k.field.weigh.sm hz)]
  have e : z.1 * (Dr (weigh f) z - Dt (weigh f) z) =
      weigh f z + band d (tau z) * pulse g z := by
    unfold weigh
    rw [Dr,Dt,dz_mul contDiffAt_fst (k.field.sm hz),dz_mul contDiffAt_fst (k.field.sm hz),
      dz_fst,dz_fst,← k.eqn z hr]
    unfold Dr Dt vr vt
    ring
  have t : (band d (tau z) * pulse g z)^2 ≤ (pulse g z)^2 := by
    apply sq_le_sq.mpr
    unfold band
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  change weigh f z ^ 2 - pulse g z ^ 2 ≤
    z.1 * (2 * weigh f z * Dr (weigh f) z - 2 * weigh f z * Dt (weigh f) z)
  rw [← mul_sub,mul_left_comm,e]
  linarith only [t,sq_nonneg (weigh f z + band d (tau z) * pulse g z)]

private def bank (b r s : ℝ) :=
  (b < r ∧ r ≤ s) ∨ (r < -b ∧ s ≤ r)

private lemma bank_mid {r t : ℝ} (h : bank b r s) (e : t ∈ uIcc r s) : b < |t| := by
  rcases h with h|h
  · rw [uIcc_of_le h.2] at e
    exact h.1.trans_le (e.1.trans (le_abs_self _))
  · rw [uIcc_of_ge h.2] at e
    exact (lt_neg.mpr (e.2.trans_lt h.1)).trans_le (neg_le_abs _)

private lemma spill_energy (h : Field g) (k : Spill b d s g f) (b0 : 0 ≤ b)
    (r : ℝ) (e : bank b r s) :
    energy (weigh f) r ≤ 32 * energy g 0 := by
  let u := energy (weigh f)
  let w := fund g
  let a := energy g 0
  let p (t : ℝ) := u t + w t - 32*a
  have ps : p s ≤ 0 := by
    have us : u s = 0 := by simp [u,energy,avg,weigh,k.terminal]
    unfold p w a
    linarith only [us,(purse h s).1]
  have m : MonotoneOn (fun t => p t / t) (uIcc r s) := by
    have d' (t : ℝ) (ht : t ∈ uIcc r s) :
        HasDerivAt (fun t => p t / t) (((deriv u t + deriv w t)*t - p t*1) / t^2) t :=
      ((((k.field.weigh.energy_cd.differentiable one_ne_zero t).hasDerivAt.add
          ((fund_cd h).differentiable one_ne_zero t).hasDerivAt).sub_const _).div
        (hasDerivAt_id' _) (abs_pos.mp (b0.trans_lt (bank_mid e ht))))
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t ht => (d' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(d' t (interior_subset ht)).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    unfold p u w a
    linarith only [spill_flux h k t (bank_mid e (interior_subset ht)),purse h t]
  have pr : p r ≤ 0 := by
    rcases e with ⟨a,b⟩ | ⟨a,b⟩
    · have e := m left_mem_uIcc right_mem_uIcc b
      have l := b0.trans_lt a
      simpa using (div_le_iff₀ l).mp
        (e.trans (div_nonpos_of_nonpos_of_nonneg ps (l.trans_le b).le))
    · have e := m right_mem_uIcc left_mem_uIcc b
      have l := a.trans_le (neg_nonpos.mpr b0)
      simpa using (le_div_iff_of_neg l).mp
        ((div_nonneg_of_nonpos ps (b.trans l.le)).trans e)
  unfold p u w a at pr
  linarith only [pr,(purse h r).1]

private lemma spill_end (h : Field g) (k : Spill b d s g f) (b0 : 0 ≤ b)
    {z : Z} (hz : round z) (e : bank b z.1 s) (a : |tau z| ≤ d) :
    peak (Dt g) z + lap f z = peak (Dt g) (back z s) := by
  have oo (i) := rotate_spill (h.o i) (rotate_spill h k i) i
  have term : lap f (back z s) = 0 := Finset.sum_eq_zero fun i _ => (oo i).terminal _
  have bd : band d (tau z) = 1 := Real.smoothTransition.one_of_one_le (by
    nlinarith only [a,sq_abs (tau z),abs_nonneg (tau z)])
  let F (r) := peak (Dt g) (back z r) + lap f (back z r)
  have der (r) (hr : r ∈ uIcc z.1 s) : HasDerivAt F 0 r := by
    let w := back z r
    have hw : round w := hz
    have lo := bank_mid e hr
    have ne : w.1 ≠ 0 := abs_pos.mp (b0.trans_lt lo)
    refine ((back_deriv (h.dt.peak.sm hw)).add
      (HasDerivAt.fun_sum (fun i _ => back_deriv ((oo i).field.sm hw)))).congr_deriv ?_
    apply mul_left_cancel₀ ne
    rw [mul_add,mul_zero,peak_eq h.dt hw,Finset.mul_sum]
    rw [neg_add_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply mul_left_cancel₀ ne
    rw [← mul_assoc, ← pow_two,(oo i).eqn w lo,oos h]
    rw [show tau w = _ from tau_back z r,bd,one_mul]
  have t := (intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0)
    der intervalIntegrable_const).symm
  simpa [F,back_self,term,sub_eq_zero] using (sub_eq_zero.mp (by simpa using t : F s - F z.1 = 0)).symm

/-! ## Summary of plane asymptotics -/

structure Ripple (b d σ ε : ℝ) (g : Z → ℝ) (f : Idx → Z → ℝ) : Prop where
  field (i : Idx) : Field (f i)
  view (z : Z) : round z → b < σ*z.1 → |z.1| ≤ d → |tau z| ≤ d →
    |peak (Dt g) z - 2 * returnWave (Dt g) z +
      (∑ i, O i (f i) z)/z.1| ≤ ε
  size (i : Idx) (r : ℝ) : b < σ*r → |r| ≤ d →
    energy (f i) r ≤ 32 * energy (O i g) 0 ∧
    energy (O i (f i)) r ≤ 32 * energy (O i (O i g)) 0

/-- Use once per sign. For any observation range, away from zero
radius, the error between peak and radiation profile is a sum of
rotations divided by radius (to arbitrary accuracy). -/
lemma ripple (h : Field g) (b0 : 0 < b) (d : ℝ) {σ ε : ℝ} (hs : |σ| = 1)
    (he : 0 < ε) : ∃ f, Ripple b d σ ε g f := by
  obtain ⟨c,_,p⟩ := radiation h.dt
  obtain ⟨A,k⟩ := p (max d c) (le_max_right ..) ε he
  let s := σ * max d A
  obtain ⟨f,l⟩ := spill b0 h d s
  have v {r} (a : b < σ*r) (p : |r| ≤ d) : bank b r s := by
    have m := abs_le.mp (p.trans (le_max_left d A))
    rcases (abs_eq zero_le_one).mp hs with rfl|rfl
    · left; simpa [s] using And.intro a m.2
    · right
      exact ⟨by linarith only [a], by simpa [s] using m.1⟩
  have o := rotate_spill h l
  have e (i) : O i (weigh (O i f)) = weigh (O i (O i f)) := by
    funext z
    refine (dz_mul contDiffAt_fst (o i).cd.contDiffAt).trans ?_
    rw [dz_fst, show (vo i z).1 = 0 from rfl,zero_mul,zero_add]; rfl
  refine ⟨fun i => weigh (O i f), fun i => (o i).field.weigh, ?_, ?_⟩
  · intro z hz a u t
    have w := spill_end h l b0.le hz (v a u) t
    have ne : z.1 ≠ 0 := right_ne_zero_of_mul (b0.trans a).ne'
    have ta : |tau (back z s)| ≤ max d c := by rw [tau_back]; exact t.trans (le_max_left ..)
    have kp : A ≤ σ*(back z s).1 := by
      change A ≤ σ*(σ*_)
      rw [← mul_assoc, ← sq, ← sq_abs,hs,one_pow,one_mul]
      exact le_max_right ..
    have m := k σ hs (back z s) hz kp ((le_abs_self _).trans (by simpa [abs_mul,hs] using ta))
    rw [ite_eq_left ta, ← w,returnWave,tau_back] at m
    simp only [e]
    unfold weigh
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ ne, sub_add_eq_add_sub]
    exact m
  · intro i r a u
    rw [e]
    exact ⟨spill_energy (h.o i) (o i) b0.le r (v a u),
      spill_energy ((h.o i).o i) (rotate_spill (h.o i) (o i) i) b0.le r (v a u)⟩

lemma ripple_disk {W : Scale} {b d σ ε A B : Hy ℝ} {g : Hy (Z → ℝ)}
    {f : Hy (Idx → Z → ℝ)} (hg : Ev (Field g)) (h : Ev (Ripple b d σ ε g f))
    (i : Idx) (a : Sound W (O i g) A) (c : Sound W (O i (O i g)) B) :
    Disk W fun z M => Ev (b < σ*z.1 ∧ |z.1| ≤ d ∧ |z.1| ≤ far W) →
      (f i z ≲[W.sub] A*M) ∧ O i (f i) z ≲[W.sub] B*M := by
  have j := (slice_price (hg.mono fun h => h.o i)).mpr a
  have k := (slice_price (hg.mono fun h => (h.o i).o i)).mpr c
  unfold Disk
  rings [radii_far W] with r u p
  by_cases e : Ev (b < σ*r ∧ |r| ≤ d ∧ |r| ≤ far W)
  · have m := p (e.mono fun v => v.2.2)
    have v : Ev ((0 ≤ energy (f i) r ∧ 0 ≤ energy (O i (f i)) r) ∧
        energy (f i) r ≤ 32 * energy (O i g) 0 ∧
        energy (O i (f i)) r ≤ 32 * energy (O i (O i g)) 0) :=
      (h.and e).mono fun v => ⟨⟨enn,enn⟩,v.1.size i r v.2.1 v.2.2.1⟩
    have x : energy (f i) r ≲[W.sub] A^2 := by ugrow [j,v]
    have y : energy (O i (f i)) r ≲[W.sub] B^2 := by ugrow [k,v]
    majorize [(slice_price (h.mono fun h => h.field i)).mp x,
      (slice_price (h.mono fun h => (h.field i).o i)).mp y] with y C a b _
    exact ⟨by ugrow [m,a],by ugrow [m,b]⟩
  · exact Major.of_forall fun _ _ k => (e k).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
