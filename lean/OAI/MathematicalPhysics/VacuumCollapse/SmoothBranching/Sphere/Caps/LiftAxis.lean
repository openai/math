module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftLens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Lift near the axis

Radial regularity by parity. The spacetime near the axis is flat by
hypothesis, with a radial compactification; we give a Cartesian chart
regular up to and through the vertex. In particular we extend the
conformal geometry and verify the local cap conditions there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter _root_.Set DeckStat Bichar Cartan
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

variable {x : V 4} {n k : ℕ}

/-! ## Radial functions -/

namespace Symmetry

def τ : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
def polar (x : V 4) := (x 0, radius x)

lemma continuous_polar : Continuous polar := τ.continuous.prodMk continuous_radius

def σ (z : ℝ × ℝ) := (z.1, -z.2)

variable {z : ℝ × ℝ} {f : ℝ × ℝ → ℝ}

def D : V 4 →L[ℝ] (V 4 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun x v => spCLM 3 x ⬝ᵥ spCLM 3 v)
        (by simp [add_dotProduct]) (by simp [smul_dotProduct])
        (by simp [dotProduct_add]) (by simp [dotProduct_smul])))

lemma split (f : ℝ × ℝ → ℝ) (z) (a b : ℝ) :
    fderiv ℝ f z (a,b) = du f z * a + dv f z * b := by
  rw [show (a,b) = a • ((1:ℝ),(0:ℝ)) + b • (0,1) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← du,← dv]
  rarith

lemma polar_O (hx : sp x = 0) : (fun y => polar y - polar x) =O[𝓝 x] fun y => y-x := by
  have r : (fun y => radius y - radius x) =O[𝓝 x] fun y => sp (y-x) :=
    Asymptotics.isBigO_iff.mpr ⟨_, .of_forall fun y => by
      rw [sp_sub,radius,radius,hx,sub_zero, rad_zero, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (rad_nonneg _)]
      exact rad_le (sp y)⟩
  exact (τ.isBigO_comp (fun y => y-x) _).prod_left
    (r.trans ((spCLM 3).isBigO_comp (fun y => y-x) _))

lemma axis (hx : sp x = 0) (d : DifferentiableAt ℝ f (polar x))
    (e : dv f (polar x) = 0) :
    HasFDerivAt (f ∘ polar) (du f (polar x) • τ) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine (((hasFDerivAt_iff_isLittleO.mp d.hasFDerivAt).comp_tendsto
    (continuous_polar.tendsto x)).trans_isBigO (polar_O hx)).congr ?_ (fun _ => rfl)
  intro y
  dsimp only [Function.comp_apply]
  congr 1
  change fderiv ℝ f (polar x) (y 0-x 0, radius y-radius x) = _
  rw [split,e,zero_mul,add_zero]
  rfl

lemma deriv_polar (d : DifferentiableAt ℝ f (polar x))
    {b : ℝ} (e : dv f (polar x) = b * radius x) :
    HasFDerivAt (f ∘ polar) (du f (polar x) • τ + b • D x) x := by
  by_cases hx : sp x = 0
  · have dx : D x = 0 := DFunLike.ext _ _ fun v => by
      change sp x ⬝ᵥ sp v = 0
      rw [hx, zero_dotProduct]
    rw [dx,smul_zero,add_zero]
    exact axis hx d (by rw [e,radius,hx,rad_zero,mul_zero])
  have l := (contDiffAt_rad hx).differentiableAt_one.hasFDerivAt
  have dp : HasFDerivAt polar _ x :=
    τ.hasFDerivAt.prodMk (l.comp _ (spCLM 3).hasFDerivAt)
  refine (d.hasFDerivAt.comp x dp).congr_fderiv (DFunLike.ext _ _ fun v => ?_)
  change fderiv ℝ f (polar x) (v 0, fderiv ℝ rad (sp x) (sp v)) =
    du f (polar x) * v 0 + b * (sp x ⬝ᵥ sp v)
  rw [split,e, fderiv_rad hx]
  have t : radius x * (dir (sp x) ⬝ᵥ sp v) = sp x ⬝ᵥ sp v := by
    rw [← smul_eq_mul,← smul_dotProduct,radius,rad_smul_dir]
  rw [mul_assoc,t]

lemma fixed (hz : z.2 = 0) : σ z = z := Prod.ext rfl (by simp [σ,hz])

lemma tends (hz : z.2 = 0) : Tendsto σ (𝓝 z) (𝓝 z) := by
  have c : Continuous σ := continuous_fst.prodMk continuous_snd.neg
  simpa only [fixed hz] using c.tendsto z

lemma parity (hz : z.2 = 0) (eq : ∀ᶠ y in 𝓝 z, f (σ y) = f y)
    (d : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) :
    ∀ᶠ y in 𝓝 z, du f (σ y) = du f y ∧ dv f (σ y) = -dv f y := by
  filter_upwards [(tends hz).eventually d,eventually_eventually_nhds.mpr eq] with y d e
  change f ∘ σ =ᶠ[𝓝 y] f at e
  have h : HasFDerivAt σ _ y :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).neg
  have r (a b : ℝ) : fderiv ℝ f (σ y) (a,-b) = fderiv ℝ f y (a,b) :=
    DFunLike.congr_fun ((d.hasFDerivAt.comp _ h).fderiv.symm.trans e.fderiv_eq) (a,b)
  have u := r 1 0
  have v := r 0 1
  rw [neg_zero] at u
  rw [split, ← dv] at v
  exact ⟨u,by rarith [v]⟩

/-- Desingularize an odd radial scalar. -/
lemma odd (hz : z.2 = 0) (e : ∀ᶠ y in 𝓝 z, f (σ y) = -f y)
    (c : ContDiffAt ℝ ((n : ℕ∞ω)+1) f z) :
    ∃ q, ContDiffAt ℝ n q z ∧ q z = dv f z ∧ (∀ᶠ y in 𝓝 z, q y * y.2 = f y) ∧
      ∀ᶠ y in 𝓝 z, q (σ y) = q y := by
  have t : ∀ᶠ y in 𝓝 z, y.2 = 0 → f y = 0 := by
    filter_upwards [e] with y p hy
    rw [fixed hy] at p
    rarith [p]
  have one : fderiv ℝ Prod.snd z (0,1) = 1 := by rw [fderiv_snd]; rfl
  obtain ⟨q,d,r,a⟩ := factor_simple contDiffAt_snd c t hz (v := (0,1)) (by rw [one]; simp)
  rw [one,div_one] at a
  refine ⟨q,d,a,r,?_⟩
  filter_upwards [e,r,(tends hz).eventually r] with y p u v
  by_cases hy : y.2 = 0
  · rw [fixed hy]
  rw [p, ← u] at v
  change _ * -y.2 = _ at v
  exact mul_right_cancel₀ hy (by rarith [v])

lemma even (hx : (polar x).2 = 0) (eq : ∀ᶠ z in 𝓝 (polar x), f (σ z) = f z)
    (le : 2*k ≤ n) (c : ContDiffAt ℝ n f (polar x)) :
    ContDiffAt ℝ k (f ∘ polar) x := by
  induction k generalizing f n with
  | zero =>
    have cp : ContDiffAt ℝ 0 polar x :=
      contDiffAt_zero.mpr ⟨_,univ_mem,continuous_polar.continuousOn⟩
    exact (c.of_le (by simp)).comp x cp
  | succ k ih =>
    let m := 2 * k
    have d := c.of_le (show (m : ℕ∞ω)+1+1 ≤ n by
      exact_mod_cast (show m+1+1 ≤ n by omega))
    have t := (d.eventually (by simp)).mono fun _ u => u.differentiableAt (by simp)
    have p := parity hx eq t
    obtain ⟨q,cq,_,r,e⟩ := odd hx (p.mono fun _ => And.right) (cd_dv d le_rfl)
    have v := ih e le_rfl cq
    have u := ih (p.mono fun _ => And.left) le_rfl (cd_du d (by gcongr; exact le_self_add))
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_,⟨_, continuous_polar.continuousAt.eventually (t.and r), ?_⟩,
      (u.smul (contDiffAt_const (c := τ))).add (v.smul D.contDiff.contDiffAt)⟩
    exact fun _ h => deriv_polar h.1 h.2.symm

end Symmetry

/-! ## Changing null labels -/

namespace Radial

open Symmetry
variable {b : ℝ → ℝ}

def mid (b : ℝ → ℝ) (z : ℝ × ℝ) := (b (z.1 - z.2) + b (z.1 + z.2))/2
def width (b : ℝ → ℝ) (z : ℝ × ℝ) := (b (z.1 + z.2) - b (z.1 - z.2))/2

def coord (b : ℝ → ℝ) (x : V 4) :=
  tx (mid b (polar x)) (width b (polar x) • angle x)

def pair (b : ℝ → ℝ) (x : V 4) := b (uv x).1 * b (uv x).2

section

variable (hx : sp x = 0) (cu : ContDiffAt ℝ n b (uv x).1) (cv : ContDiffAt ℝ n b (uv x).2)

lemma polar_zero (hx : sp x = 0) : (polar x).2 = 0 := by simp [polar,radius,hx]

include cu cv

lemma inputs :
    ContDiffAt ℝ n (fun z => b (z.1 - z.2)) (polar x) ∧
    ContDiffAt ℝ n (fun z => b (z.1 + z.2)) (polar x) :=
  ⟨cu.comp (polar x) (contDiffAt_fst.sub contDiffAt_snd), cv.comp (polar x)
    (contDiffAt_fst.add contDiffAt_snd)⟩

lemma cd_pair (le : 2*k ≤ n) : ContDiffAt ℝ k (pair b) x := by
  by_cases e : sp x = 0
  · exact even (polar_zero e) (.of_forall fun z => by
      dsimp [σ]; rw [sub_neg_eq_add, ← sub_eq_add_neg,mul_comm]) le
      ((inputs cu cv).1.mul (inputs cu cv).2)
  have u := (cu.comp (f := fun y => (uv y).1) x (cd_uv e).fst)
  have v := (cv.comp (f := fun y => (uv y).2) x (cd_uv e).snd)
  exact (u.mul v).of_le (by exact_mod_cast (show k ≤ n by omega))

lemma cd_coord (le : 2*k+1 ≤ n) : ContDiffAt ℝ k (coord b) x := by
  obtain ⟨a,r⟩ := inputs cu cv
  have cw : ContDiffAt ℝ n (width b) (polar x) := (r.sub a).div_const _
  have cm : ContDiffAt ℝ n (mid b) (polar x) := (a.add r).div_const _
  by_cases e : sp x = 0
  swap
  · have d : ContDiffAt ℝ n polar x := τ.contDiff.contDiffAt.prodMk (cd_radius e)
    exact ((cm.comp x d).tx ((cw.comp x d).smul (cd_angle e))).of_le
      (by exact_mod_cast (show k ≤ n by omega))
  have z := polar_zero e
  have m := even (k := k) z (.of_forall fun _ => by simp [mid,σ,sub_eq_add_neg,add_comm])
    (by omega) cm
  obtain ⟨q,cq,_,r,o⟩ := odd (n := 2*k) z (.of_forall fun _ => by
    simp [width,σ,sub_eq_add_neg]; rarith) (cw.of_le (by exact_mod_cast le))
  refine (m.tx ((even z o le_rfl cq).smul contDiff_sp.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_polar.continuousAt.eventually r] with y r
  change _ * radius y = _ at r
  rw [coord, ← r, ← smul_smul,amp]; rfl

end

lemma at_radius (b : ℝ → ℝ) (s r : ℝ) {θ : V 3} (h : rad θ = 1) (hr : 0 ≤ r) :
    coord b (tx s (r • θ)) = tx ((b (s-r) + b (s+r))/2)
      (((b (s+r) - b (s-r))/2) • θ) := by
  rw [coord,polar,tx_zero,radius,sp_tx,rad_smul,h,abs_of_nonneg hr,mul_one,mid,width]
  dsimp only
  rcases hr.eq_or_lt with e|p
  · subst r; simp
  · rw [angle,sp_tx,dir_smul p,dir,h,inv_one,one_smul]

lemma signed (b : ℝ → ℝ) (s r : ℝ) {θ : V 3} (h : rad θ = 1) :
    coord b (tx s (r • θ)) = tx ((b (s-r) + b (s+r))/2)
      (((b (s+r) - b (s-r))/2) • θ) := by
  rcases le_total 0 r with p|p
  · exact at_radius b s r h p
  rw [← neg_smul_neg r θ, at_radius _ _ _ (by simpa) (neg_nonneg.mpr p), sub_neg_eq_add,
    ← sub_eq_add_neg,add_comm (b (s+r)), smul_neg, ← neg_smul,← neg_div,neg_sub]

lemma rays (v : V 4) : ∃ (s r : ℝ) (θ : V 3), rad θ = 1 ∧ v = tx s (r • θ) := by
  by_cases h : sp v = 0
  · exact ⟨v 0,0,_, SO.rad_ang 1,by rw [zero_smul,← h,tx_sp]⟩
  · exact ⟨v 0,radius v,_, radius_angle h,by rw [amp,tx_sp]⟩

lemma axis (hx : sp x = 0) (d : DifferentiableAt ℝ (coord b) x)
    {c : ℝ} (db : HasDerivAt b c (x 0)) (v) :
    fderiv ℝ (coord b) x v = c • v := by
  obtain ⟨s,r,θ,h,rfl⟩ := rays v
  let f (z : ℝ) := x 0 + z*s
  let g (z : ℝ) := z*r
  have df : HasDerivAt f s 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const s).const_add (x 0))
  have dg : HasDerivAt g r 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const r
  let X (z : ℝ) := tx (f z) (g z • θ)
  have e : X 0 = x := by simpa [X,f,g,hx] using tx_sp x
  have dX : HasDerivAt X (tx s (r • θ)) 0 := df.tx (dg.smul_const θ)
  have u : HasDerivAt (fun z => b (f z - g z)) (c * (s-r)) 0 :=
    HasDerivAt.comp _ (by simpa [f,g]) (df.sub dg)
  have v : HasDerivAt (fun z => b (f z + g z)) (c * (s+r)) 0 :=
    HasDerivAt.comp _ (by simpa [f,g]) (df.add dg)
  have dx : HasFDerivAt (coord b) (fderiv ℝ (coord b) x) (X 0) := e.symm ▸ d.hasFDerivAt
  refine (dx.comp_hasDerivAt _ dX).unique ?_
  have q := ((u.add v).div_const 2).tx (((v.sub u).div_const 2).smul_const θ)
  rw [show (c*(s-r)+c*(s+r))/2 = c*s by rarith,
    show (c*(s+r)-c*(s-r))/2 = c*r by rarith] at q
  rw [← tx_smul,smul_smul]
  exact q.congr_of_eventuallyEq (.of_forall fun z => signed b _ _ h)

def flat := fun (_ : V 4) => eta 4
def metric (b : ℝ → ℝ) := Coord.pullback (coord b) flat

lemma axis_metric (hx : sp x = 0) (d : DifferentiableAt ℝ (coord b) x)
    {c : ℝ} (db : HasDerivAt b c (x 0)) :
    metric b x = c^2 • eta 4 := by
  refine bil_ext fun v w => ?_
  rw [metric,Coord.pullback,flat,bil_pull,jacmat_mulVec,jacmat_mulVec,axis hx d db,axis hx d db,
    bil_smul_left,bil_smul_right,smul_bil,pow_two,mul_assoc]

def gap (b : ℝ → ℝ) (x) := (b (uv x).2 - b (uv x).1)/2

section
variable (hx : sp x ≠ 0) (d : DifferentiableAt ℝ (coord b) x)
  {a c : ℝ} (du : HasDerivAt b a (uv x).1) (dv : HasDerivAt b c (uv x).2)
include hx d du dv

lemma jac (w) :
    let p := a * (uCov x ⬝ᵥ w)
    let q := c * (vCov x ⬝ᵥ w)
    jacmat (coord b) x *ᵥ w = tx ((p+q)/2)
      (gap b x • fderiv ℝ angle x w + ((q-p)/2) • angle x) := by
  let X (t : ℝ) := x + t • w
  have dt : HasDerivAt X w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have e : X 0 = x := by simp [X]
  dsimp only
  rw [jacmat_mulVec]
  have dU := (cd_uv hx).differentiableAt_one.hasFDerivAt
  have t := dU.comp_hasDerivAt_of_eq _ dt e.symm
  rw [d_uv hx] at t
  have u := du.comp_of_eq _ t.fst (by simp [e])
  have v := dv.comp_of_eq _ t.snd (by simp [e])
  have A := (cd_angle hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ dt e.symm
  have k := ((u.add v).div_const 2).tx (((v.sub u).div_const 2).smul A)
  simp only [Function.comp_apply,Pi.sub_apply,e] at k
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq _ dt e.symm).unique k

lemma block_eq {h : ℝ} (eq : gap b x ^ 2 * h = a*c/2) :
    metric b x = gap b x ^ 2 • block x h := by
  refine bil_ext fun v w => ?_
  rw [smul_bil,block_bil,mul_add,← mul_assoc _ (-h),mul_neg,eq]
  rw [metric,Coord.pullback,flat,bil_pull,jac hx d du dv,jac hx d du dv,bil_eta_tx]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    angle_unit hx,d_angle_ortho hx,
    show fderiv ℝ angle x v ⬝ᵥ angle x = 0 by rw [dotProduct_comm, d_angle_ortho hx]]
  rarith

end

end Radial

/-! ## Axis chart for the flat region -/

namespace CanvasCap

open Caps.Radial

/-- Regularity and flat formulas on the region of validity of an axis
model. (`b`: null label, `a`: smooth scaling to the unphysical
metric; `Ω = a * b(u)*b(v)`.) -/
structure Polar (s : CanvasCap) (k n : ℕ) (a : V 4 → ℝ) (b : ℝ → ℝ) (x : V 4) : Prop where
  order : 2 ≤ k
  le : 2*(k+1)+1 ≤ n
  u : ContDiffAt ℝ n b (uv x).1
  v : ContDiffAt ℝ n b (uv x).2
  neg_u : deriv b (uv x).1 < 0
  neg_v : deriv b (uv x).2 < 0
  sep : sp x ≠ 0 → b (uv x).1 ≠ b (uv x).2
  dn : sp x ≠ 0 → s.F (uv x) = DN.flat b (uv x)
  scale : s.Ω x = a x * pair b x
  pos : 0 < a x
  cd : ContDiffAt ℝ k a x

variable {s : CanvasCap} {a : V 4 → ℝ} {b : ℝ → ℝ}

namespace Polar

/-! ### Getting the model from axis hypothesis -/

lemma factor {T t : ℝ} (ht : t ≤ T) (c : ContDiffAt ℝ ((k : ℕ∞ω)+1) b t)
    (d : deriv b t < 0) (p : t < T → 0 < b t) (z : t = T → b t = 0) :
    ∃ f, ContDiffAt ℝ k f t ∧ 0 < f t ∧ (∀ᶠ y in 𝓝 t, f y * b y = T-y) := by
  let f := fun y => T-y
  have cf : ContDiffAt ℝ ((k : ℕ∞ω)+1) f t := contDiffAt_const.sub contDiffAt_id
  rcases ht.lt_or_eq with lt|e
  · refine ⟨f/b,(cf.div c (p lt).ne').of_le le_self_add,div_pos (sub_pos.mpr lt) (p lt),?_⟩
    exact (c.continuousAt.eventually_ne (p lt).ne').mono fun _ n => div_mul_cancel₀ _ n
  subst t
  obtain ⟨g,_,l,_⟩ := exists_inverse (n := k+1) (by simpa using c) (by omega) d.ne
  have ef : ∀ᶠ y in 𝓝 T, b y = 0 → f y = 0 := by
    have a := l.self_of_nhds
    filter_upwards [l] with y h hy
    rw [hy,← z rfl, a] at h
    exact sub_eq_zero.mpr h
  obtain ⟨q,cq,w,r⟩ := factor_simple c cf ef (z rfl) (v := 1) d.ne
  have df : fderiv ℝ f T 1 = -1 := by
    rw [show f = fun y => T - id y from rfl, fderiv_const_sub,fderiv_id]; rfl
  exact ⟨q,cq,by rw [r,df]; exact div_pos_of_neg_of_neg (by simp) d,w⟩

lemma model (hk : 2 ≤ k) (le : 2*(k+1)+1 ≤ n)
    (c : ContDiffAt ℝ k s.ψ x) (hx : sp x = 0) (ht : x 0 ≤ s.T)
    (h : s.F.Axis n s.T (x 0)) :
    ∃ a b, ∀ᶠ y in 𝓝 x, s.Polar k n a b y := by
  obtain ⟨b,d,neg,p,z,e⟩ := h
  obtain ⟨g,_,l,_⟩ := exists_inverse d (by omega) neg.ne
  obtain ⟨f,cf,pf,w⟩ := factor (k := 2*k) ht
    (d.of_le (by exact_mod_cast (show 2*k+1 ≤ n by omega))) neg p z
  have df := (cd_deriv (m := 1) d (by exact_mod_cast (show 1+1 ≤ n by omega))).continuousAt
  have t := (d.eventually (by simp)).and ((df.eventually (gt_mem_nhds neg)).and
    (l.and ((cf.eventually (by generalize 2*k = m; simp)).and ((cf.continuousAt.eventually (lt_mem_nhds pf)).and w))))
  have r : Tendsto uv (𝓝 x) (𝓝 (x 0,x 0)) := by
    simpa [uv,hx] using continuous_uv.tendsto x
  refine ⟨s.ψ * pair f,b,?_⟩
  filter_upwards [(continuous_fst.continuousAt.tendsto.comp r).eventually t,
    (continuous_snd.continuousAt.tendsto.comp r).eventually t,
    r.eventually e,c.eventually (by simp)]
    with y u v e c
  obtain ⟨du,p,lu,fu,pu,wu⟩ := u
  obtain ⟨dv,q,lv,fv,pv,wv⟩ := v
  refine ⟨hk,le,du,dv,p,q,?_,fun a => e (times_lt a),?_,mul_pos (s.pos y) (mul_pos pu pv),
    c.mul (cd_pair fu fv le_rfl)⟩
  · exact fun a eq => (times_lt a).ne (lu.symm.trans ((congrArg g eq).trans lv))
  · dsimp only [Function.comp_apply] at wu wv
    rw [CapGauge.Ω,quad,← wu,← wv,Pi.mul_apply,pair,pair]
    rarith

/-! ### Metric across Scri and axis -/

/-- The regular formula for the unphysical metric. -/
def regular (a : V 4 → ℝ) (b : ℝ → ℝ) (x : V 4) := a x ^ 2 • metric b x

section

variable (h : s.Polar k n a b x)
include h

lemma cd_regular : ContDiffAt ℝ k (regular a b) x :=
  (h.cd.pow 2).smul
    (contDiffAt_const.pull ((cd_coord h.u h.v h.le).jacmat (by simp)))

lemma order_ne : (n : ℕ∞ω) ≠ 0 := by
  have := h.le; exact_mod_cast (show n ≠ 0 by omega)

lemma u' : HasDerivAt b (deriv b (uv x).1) (uv x).1 :=
  (h.u.differentiableAt h.order_ne).hasDerivAt

lemma v' : HasDerivAt b (deriv b (uv x).2) (uv x).2 :=
  (h.v.differentiableAt h.order_ne).hasDerivAt

lemma diff : DifferentiableAt ℝ (coord b) x :=
  (cd_coord h.u h.v h.le).differentiableAt (by simp)

lemma axis (hx : sp x = 0) :
    ∃ r : ℝ, 0 < r ∧ regular a b x = r • eta 4 := by
  refine ⟨_, mul_pos (pow_pos h.pos 2) (sq_pos_of_ne_zero h.neg_u.ne),?_⟩
  rw [regular, axis_metric hx h.diff
    (show HasDerivAt b (deriv b (uv x).1) (x 0) by simpa [uv,hx] using h.u'), smul_smul]

lemma gap_ne (hx : sp x ≠ 0) : gap b x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (h.sep hx).symm) (by simp)

lemma lapse (hx : sp x ≠ 0) : gap b x ^ 2 * s.F.h (uv x) =
    deriv b (uv x).1 * deriv b (uv x).2 / 2 := by
  have n := sub_ne_zero.mpr (h.sep hx)
  simp only [gap,DN.h,h.dn hx,DN.flat]
  field_simp
  rarith

lemma form (hx : sp x ≠ 0) :
    Form (regular a b x) x (s.F.h (uv x)) (a x ^ 2 * gap b x ^ 2) where
  ne := hx
  pos := by
    refine pos_of_mul_pos_right ?_ (sq_nonneg (gap b x))
    rw [h.lapse hx]
    exact div_pos (mul_pos_of_neg_of_neg h.neg_u h.neg_v) zero_lt_two
  scale := mul_pos (pow_pos h.pos _) (sq_pos_of_ne_zero (h.gap_ne hx))
  eq := by rw [regular,block_eq hx h.diff h.u' h.v' (h.lapse hx),smul_smul]

lemma sliced : Sliced (regular a b x) := by
  by_cases hx : sp x = 0
  · obtain ⟨_,p,e⟩ := h.axis hx
    rw [e]; exact (sliced_eta _).smul p
  exact (h.form hx).sliced

lemma factor_ρ (hx : sp x ≠ 0) :
    s.Ω x = -(a x * gap b x) * s.F.ρ (uv x) := by
  have n := sub_ne_zero.mpr (h.sep hx)
  rw [h.scale]
  simp only [pair,gap,DN.ρ,h.dn hx,DN.flat]
  field_simp
  rarith

lemma target (hx : x ∈ s.region) : s.target x = regular a b x := by
  have n := hx.2
  rw [h.factor_ρ hx.1] at n
  rw [CanvasCap.target,h.factor_ρ hx.1,DN.metric,smul_smul,mul_pow,
    mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul n)),
    (h.form hx.1).eq,neg_sq,mul_pow]

lemma dark : s.root x = 0 := by
  by_cases hx : sp x = 0
  · funext p; simp [root,hx]
  exact s.root_dark (by rw [DN.φ,h.dn hx,DN.flat])

lemma cd_scale : ContDiffAt ℝ k (a * pair b) x := by
  have := h.le
  exact h.cd.mul (cd_pair h.u h.v (by omega))

/-! ### Inversion shows the physical metric flat -/

variable (nx : s.Ω x ≠ 0)
include nx

lemma pair_ne : pair b x ≠ 0 := right_ne_zero_of_mul (by rwa [← h.scale])

lemma nu : b (uv x).1 ≠ 0 := left_ne_zero_of_mul (h.pair_ne nx)
lemma nv : b (uv x).2 ≠ 0 := right_ne_zero_of_mul (h.pair_ne nx)

lemma inversion : ContDiffAt ℝ 3 (coord b⁻¹) x := by
  have := h.le
  have := h.order
  exact cd_coord (k := 3) (h.u.inv (h.nu nx)) (h.v.inv (h.nv nx)) (by omega)

lemma gap_inv : gap b⁻¹ x = -(gap b x / pair b x) := by
  have u := h.nu nx
  have v := h.nv nx
  rw [gap,gap,pair,Pi.inv_apply,Pi.inv_apply]
  field_simp
  rarith

lemma metric_inverted : metric b x = pair b x ^ 2 • metric b⁻¹ x := by
  have d := (h.inversion nx).differentiableAt (by decide)
  have nu := h.nu nx
  have u := h.u'.inv nu
  by_cases hx : sp x = 0
  · have e : (uv x).1 = x 0 := by simp [uv,hx]
    have eq : (uv x).2 = (uv x).1 := by simp [uv,hx]
    have du := h.u'
    rw [axis_metric hx h.diff (by rw [← e]; exact du),
        axis_metric hx d (by rw [← e]; exact u),
        smul_smul,pair,eq]
    congr 1
    field_simp
  have v := h.v'.inv (h.nv nx)
  have j : gap b⁻¹ x ^ 2 * s.F.h (uv x) =
      (-deriv b (uv x).1 / b (uv x).1 ^ 2) * (-deriv b (uv x).2 / b (uv x).2 ^ 2) / 2 := by
    rw [h.gap_inv nx,neg_sq,div_pow,div_mul_eq_mul_div,h.lapse hx,pair,mul_pow]
    simp only [div_eq_mul_inv,mul_inv]
    rarith
  rw [block_eq hx h.diff h.u' h.v' (h.lapse hx), block_eq hx d u v j,
    smul_smul,h.gap_inv nx,neg_sq,div_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ (h.pair_ne nx))]

lemma physical : (s.Ω x)⁻¹ ^ 2 • regular a b x = metric b⁻¹ x := by
  rw [regular,h.metric_inverted nx,smul_smul (a x ^ 2),← mul_pow,← h.scale,
    smul_smul,← mul_pow,inv_mul_cancel₀ nx,one_pow,one_smul]

lemma jac : (jacmat (coord b⁻¹) x).det ≠ 0 := by
  have t := h.sliced.smul (sq_pos_of_ne_zero (inv_ne_zero nx))
  rw [h.physical nx,metric,Coord.pullback] at t
  intro e
  apply t.det_ne
  rw [pull,Matrix.det_mul,e,mul_zero]

end

section

variable (i : ∀ᶠ y in 𝓝 x, s.Polar k n a b y)
include i

lemma cd_Ω : ContDiffAt ℝ k s.Ω x :=
  i.self_of_nhds.cd_scale.congr_of_eventuallyEq (i.mono fun _ j => j.scale)

lemma regular_germ : s.g =ᶠ[𝓝 x] regular a b :=
  realize_germ s.dense_region (i.mono fun _ j => j.cd_regular.continuousAt)
    (i.mono fun _ j => j.target)

variable [CurvatureAPI]

lemma vacuum (nx : s.Ω x ≠ 0) :
    Coord.riemann s.physical x = 0 ∧ Coord.einstein s.physical x = 0 := by
  have eq : s.physical =ᶠ[𝓝 x] Coord.pullback (coord b⁻¹) Radial.flat := by
    filter_upwards [i, (cd_Ω i).continuousAt.eventually_ne nx, regular_germ i] with y j n e
    rw [CanvasCap.physical,e]
    exact j.physical n
  have h := i.self_of_nhds
  have m : Coord.IsMetricAt 2 Radial.flat ((coord b⁻¹) x) :=
    ⟨contDiffAt_const,.of_forall fun _ => (sliced_eta _).isSymm, (sliced_eta _).det_ne⟩
  constructor
  · rw [Coord.riemann_congr eq,m.riemann_pullback (h.inversion nx) (h.jac nx)]
    unfold Radial.flat
    ext
    simp [Coord.riemann_const,pull4,eval4]
  · rw [Coord.einstein, Coord.ricci_congr eq, Coord.scalar_congr eq,
      m.ricci_pullback (h.inversion nx) (h.jac nx),m.scalar_pullback (h.inversion nx) (h.jac nx)]
    unfold Radial.flat
    simp [Coord.ricci_const,Coord.scalar_const,Coord.pullback,pull]

/-! ### The regularity criterion -/

open Render.Gas

omit [CurvatureAPI] in
lemma light (p : V 3) : Function.uncurry s.root =ᶠ[𝓝 (x,p)] 0 :=
  (continuous_fst.continuousAt.eventually i).mono fun y j => congrFun j.dark y.2

lemma isLocal : s.Local k x := by
  have h := i.self_of_nhds
  have e := regular_germ i
  have r := e.eq_of_nhds
  refine {
    cd_g := h.cd_regular.congr_of_eventuallyEq e
    cd_Ω := cd_Ω i
    sliced := r.symm ▸ h.sliced
    cd := fun _ => contDiffAt_const.congr_of_eventuallyEq (light i _)
    homo := by rw [h.dark]; intro c p _ _; simp
    transport := by
      intro p _
      rw [liouville, (light i p).fderiv_eq]; simp
    ein := by
      have w : s.gas x = 0 := funext fun _ => by simp [gas_sq,h.dark]
      intro n
      rw [(vacuum i n).2,w]
      simp [tensor]
    extend := by
      refine ⟨0,contDiffAt_const,?_⟩
      filter_upwards [eventually_eventually_nhds.mpr i] with y j n
      rw [curvature,(vacuum j n).1,smul_zero,Pi.zero_apply]
    polar := fun hx => ⟨_, r.symm ▸ h.form hx⟩
    target := fun hx => r.trans (h.target hx).symm
    axis := by
      intro hx
      obtain ⟨u,p,m⟩ := h.axis hx
      refine ⟨u,p,fun v => ?_⟩
      rw [r,m,smul_bil,bil_eta,clock_time,clock,sp_tx,dotProduct_zero]
      rarith
  }

end

end Polar

lemma axis [CurvatureAPI] (hk : 2 ≤ k) (le : 2*(k+1)+1 ≤ n)
    (c : ContDiffAt ℝ k s.ψ x) (hx : sp x = 0) (ht : x 0 ≤ s.T)
    (h : s.F.Axis n s.T (x 0)) :
    s.Good k x ∧ ∃ r : ℝ, 0 < r ∧ s.g x = r • eta 4 := by
  obtain ⟨_,_,i⟩ := Polar.model hk le c hx ht h
  constructor
  · apply good (by omega)
    filter_upwards [eventually_eventually_nhds.mpr i] with _ j
    exact Polar.isLocal j
  · rw [(Polar.regular_germ i).eq_of_nhds]
    exact i.self_of_nhds.axis hx

end CanvasCap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
