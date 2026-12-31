module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# The pole for placement

See Xh (in particular Xh on the weak version), Mj. We need a single unit
time axis used for the gauge, also the first column of all the frames in the
pulse charts.

* In strong placement this is prescribed by the clock of the basis family.
* In weak placement we can patch in a separate choice at each vertex, agreeing
  there through first order with the normal-frame time axis. This is important
  for extra accuracy of the weak construction.

Finally we organize compact stocks including the pole data, and nonstandard
bounds.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Bichar (Met)
open _root_.Matrix SmoothBranching.Cyl _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology
open scoped SmoothBranching.FastInstances.Normed _root_.ContDiff
open scoped SmoothBranching.Render.ModuleShortcut
sb_fix_matrix

def poleVec (v : Vertex) := v.E *ᵥ Pulse.e₀

def normalized (g : Mat 4 4) (u : V 4) : V 4 :=
  (√(-bil g u u))⁻¹ • u

def UnitTime (g : Mat 4 4) (u : V 4) : Prop :=
  bil g u u = -1 ∧ 0 < u 0

variable {g : Mat 4 4} {u : V 4}

lemma UnitTime.time (h : UnitTime g u) : (Cone.ofSlice g).time u :=
  ⟨h.1.trans_lt (by norm_num), h.2⟩

lemma UnitTime.normalized_eq (h : UnitTime g u) : normalized g u = u := by
  simp [normalized,h.1]

lemma normalized_unit (h : (Cone.ofSlice g).time u) : UnitTime g (normalized g u) := by
  have d : 0 < -bil g u u := neg_pos.mpr h.1
  constructor
  · rw [normalized,bil_smul_smul, inv_pow, Real.sq_sqrt d.le, inv_neg, neg_mul,
      inv_mul_cancel₀ h.1.ne]
  · exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr d)) h.2

lemma normalized_smul {a : ℝ} (ha : 0 < a) :
    normalized g (a • u) = normalized g u := by
  rw [normalized, bil_smul_smul, ← mul_neg, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le, _root_.mul_inv_rev, smul_smul, inv_mul_cancel_right₀ ha.ne']
  rfl

lemma normalized_cd {j : ℕ∞ω} (h : (Cone.ofSlice g).time u) :
    ContDiffAt ℝ j (Function.uncurry normalized) (g,u) := by
  have d := neg_pos.mpr h.1
  exact ((((contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd).neg.sqrt d.ne').inv
    (Real.sqrt_pos.mpr d).ne').smul contDiffAt_snd)

lemma poleVec_unit {m : Met} {v : Vertex} (h : v.Good m) :
    UnitTime (m v.x) (poleVec v) := by
  unfold poleVec
  constructor
  · rw [← bil_pull,h.pull]; simp [Pulse.e₀_single,bil,eta]
  · simpa [Pulse.e₀_single] using h.future

namespace Pole

open Real (smoothTransition)

/-- Smooth clip to the timelike cone, unchanged near unit future vectors. -/
def trim (g : Mat 4 4) (u : V 4) : V 4 :=
  let s := sliceNormal g
  let a := smoothTransition (-2 * bil g u u) * smoothTransition (-2 * bil g s u)
  a • u + (1-a) • s

lemma trim_time (hg : Sliced g) (u : V 4) :
    (Cone.ofSlice g).time (trim g u) := by
  unfold trim
  dsimp only
  rcases lt_or_ge (bil g u u) 0 with l|l
  · rcases lt_or_ge (bil g (sliceNormal g) u) 0 with k|k
    · apply hg.good.convex_time ((hg.good.time_iff hg.sliceNormal_time).mpr ⟨l,k⟩)
        hg.sliceNormal_time (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _)) (sub_nonneg.mpr ?_) (add_sub_cancel ..)
      exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)
    · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) k),
        mul_zero, zero_smul, zero_add, sub_zero, one_smul]
      exact hg.sliceNormal_time
  · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) l),
      zero_mul, zero_smul, zero_add, sub_zero, one_smul]
    exact hg.sliceNormal_time

lemma trim_eventually (hg : Sliced g) (hu : UnitTime g u) :
    ∀ᶠ y in 𝓝 (g,u), trim y.1 y.2 = y.2 := by
  have h : √(-bil g u u) ≤ -bil g (sliceNormal g) u :=
    hg.good.sqrt_le_of_unit hg.sliceNormal_time hg.sliceNormal_unit (hg.good.causal_of_time hu.time)
  rw [hu.1, neg_neg, Real.sqrt_one] at h
  have l : 1 < -2 * bil g u u := by rw [hu.1]; norm_num
  have k : 1 < -2 * bil g (sliceNormal g) u := by linarith
  rw [nhds_prod_eq]
  filter_upwards [((tendsto_fst.bil tendsto_snd tendsto_snd).const_mul (-2)).eventually_const_lt l,
    ((tendsto_fst.bil (tendsto_fst.sliceNormal hg) tendsto_snd).const_mul (-2)).eventually_const_lt k]
      with y hy hy'
  simp only [trim, Real.smoothTransition.one_of_one_le hy.le, Real.smoothTransition.one_of_one_le hy'.le]
  simp

lemma trim_cd {j : ℕ} (hg : Sliced g) :
    ContDiffAt ℝ j (Function.uncurry trim) (g,u) := by
  set x := (g,u)
  have s := (contDiffAt_fst (p:=x) (𝕜:=ℝ) (n:=(j:ℕ∞ω))).sliceNormal hg
  have cut {f} (hf : ContDiffAt ℝ j f x) :
      ContDiffAt ℝ j (fun x => smoothTransition (-2 * bil x.1 (f x) x.2)) x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.mul (contDiffAt_fst.bil hf contDiffAt_snd))
  have k := (cut contDiffAt_snd).mul (cut s)
  exact (k.smul contDiffAt_snd).add ((contDiffAt_const.sub k).smul s)

end Pole

/-! ## Local version near a vertex -/

open SmoothBranching.Coord

def parallel (m : Met) (v : Vertex) (z : V 4) :=
  poleVec v - christApply m v.x (z - v.x) (poleVec v)

lemma parallel_at (m : Met) (v : Vertex) : parallel m v v.x = poleVec v := by
  ext
  simp [parallel,christApply]

lemma parallel_continuous (m : Met) (v : Vertex) : Continuous (parallel m v) :=
  continuous_const.sub (contDiff_applyAlg (k:=0) |>.continuous.comp
    (continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk continuous_const)))

lemma christ_scale (m : Met) (a : ℝ) (x u w : V 4) :
    christApply (fun z => m (a • z)) x u w = christApply m (a • x) (a • u) w := by
  have H (i j k) : christ (fun z => m (a • z)) x i j k = a * christ m (a • x) i j k := by
    unfold christ pd
    rw [fderiv_comp_smul, mul_left_comm a, Finset.mul_sum _ _ a]
    simp only [_root_.smul_apply, Matrix.smul_apply, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)
    rw [← mul_add, ← mul_sub, mul_left_comm]
  funext i
  simp only [christApply, H, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma parallel_scale {m : Met} {a : ℝ} (h : ∀ z, m (a • z) = m z)
    (v : Vertex) (z : V 4) :
    parallel m (v.scale a) (a • z) = parallel m v z := by
  simp only [parallel, poleVec, Vertex.scale, ← smul_sub]
  rw [← christ_scale, funext h]

namespace Pole

open Real (smoothTransition)

/-- The candidate near one vertex, cutoff in a relative ball. -/
def piece (a : ℝ) (m : Met) (v : Vertex) (z : V 4) : V 4 :=
  smoothTransition (2 - 2 * (rad (z-v.x)^2 / (a * rad v.x)^2)) • parallel m v z

variable {a : ℝ}

lemma piece_head (a : ℝ) (v : Vertex) (m : Met) :
    piece a m v =ᶠ[𝓝 v.x] parallel m v := by
  have h : Continuous (fun z => 2 - 2 * (rad (z-v.x)^2 / (a * rad v.x)^2)) :=
    continuous_const.sub (continuous_const.mul
      (((continuous_rad.comp (continuous_id.sub continuous_const)).pow 2).div_const _))
  filter_upwards [(h.continuousAt (x:=v.x)).eventually_const_lt (show (1:ℝ) < _ by norm_num)] with z hz
  rw [piece, Real.smoothTransition.one_of_one_le hz.le, one_smul]

lemma piece_zero (ha : 0 < a) {v : Vertex} {z : V 4} (hx : v.x ∈ X)
    (hz : a * rad v.x ≤ rad (z-v.x)) (m : Met) : piece a m v z = 0 := by
  have p := mul_pos ha (rad_pos_iff.mpr hx)
  have h : 1 ≤ rad (z-v.x)^2 / (a * rad v.x)^2 :=
    (one_le_div (pow_pos p _)).mpr (pow_le_pow_left₀ p.le hz 2)
  rw [piece, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

lemma piece_scale {m : Met} {c : ℝ} (hc : 0 < c) (h : ∀ z, m (c • z) = m z)
    (v : Vertex) (z : V 4) :
    piece a m (v.scale c) (c • z) = piece a m v z := by
  unfold piece
  rw [parallel_scale h]
  simp only [Vertex.scale, ← smul_sub, rad_smul, abs_of_pos hc]
  rw [mul_left_comm a c, mul_pow, mul_pow c, mul_div_mul_left _ _ (pow_pos hc _).ne']

def orbit (a : ℝ) (p : ℕ) (m : Met) (v : Vertex) (z : V 4) : V 4 :=
  ∑' k : ℤ, piece a m (v.scale ((2:ℝ)^(k*p))) z

lemma orbit_echo {m : Met} {p : ℕ} (h : Echo p m) (v : Vertex) :
    Echo p (orbit a p m v) := by
  intro z
  rw [orbit,orbit, ← (Equiv.addRight (1:ℤ)).tsum_eq]
  apply tsum_congr
  intro k
  show piece a m (v.scale (2^((k+1)*(p:ℤ)))) ((2 ^ (p:ℤ):ℝ) • z) = _
  rw [← piece_scale (by positivity : 0 < (2:ℝ)^(p:ℤ)) h (v.scale (2^(k*p))) z,
    add_mul,one_mul,add_comm,zpow_add₀ (by norm_num)]
  simp [Vertex.scale,mul_smul,mul_assoc]

lemma close_ell {x y : V 4} (hx : x ∈ X) (hy : y ∈ X)
    (h : rad (y-x) ≤ 1/2 * rad x) :
    ell y - Real.log 2 ≤ ell x ∧ ell x ≤ ell y + Real.log 2 := by
  have k := abs_le.mp ((abs_rad_sub_rad_le y x).trans h)
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add]
  nth_rw 1 [show ell x ≤ ell y + Real.log 2 ↔ _ from Real.exp_le_exp.symm]
  rw [Real.exp_add, exp_ell hx, exp_ell hy, Real.exp_log (by norm_num)]
  constructor <;> linarith

lemma orbit_local (ha : 0 < a) (ha' : a ≤ 1/2) {v : Vertex} (hx : v.x ∈ X)
    {p : ℕ} (hp : 0 < p) {z : V 4} (hz : z ∈ X) :
    ∃ S : Finset ℤ, ∀ᶠ y in 𝓝 v ×ˢ 𝓝 z, ∀ m,
      orbit a p m y.1 y.2 = ∑ k ∈ S, piece a m (y.1.scale (2^(k*p))) y.2 := by
  let r := ell z - ell v.x
  let R := Real.log 2
  refine ⟨Finset.Icc ⌈(r-1-R) / shift p⌉ ⌊(r+1+R) / shift p⌋, ?_⟩
  have g : Tendsto (fun y => y.1.x) (𝓝 v ×ˢ 𝓝 z) (𝓝 v.x) :=
    Vertex.continuous_x.continuousAt.tendsto.comp tendsto_fst
  have d : Tendsto (fun y => ell y.2 - ell y.1.x) (𝓝 v ×ˢ 𝓝 z) (𝓝 r) := by
    exact ((contDiffAt_ell (m:=0) hz).continuousAt.tendsto.comp tendsto_snd).sub
      ((contDiffAt_ell (m:=0) hx).continuousAt.tendsto.comp g)
  filter_upwards [d.eventually (Icc_mem_nhds (show r-1<r by linarith)
      (show r<r+1 by linarith)), g.eventually (isOpen_X.eventually_mem hx),
      tendsto_snd.eventually (isOpen_X.eventually_mem hz)] with y d hx hz m
  apply tsum_eq_sum
  intro k hk
  have hy : dy (k*p) y.1.x ∈ X := (dy_eq_zero _).not.mpr hx
  apply piece_zero ha hy
  by_contra! h
  have h := close_ell hy hz (h.le.trans (mul_le_mul_of_nonneg_right ha' (rad_nonneg _)))
  rw [ell_dy hx,shift_mul] at h
  have p := shift_pos (Int.natCast_pos.mpr hp)
  apply hk
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> linarith [d.1,d.2]

variable {ι : Type*} {l : Filter ι} {j : ℕ} {v : Vertex} {m : Met}
  {w : ι → Vertex} {n : ι → Met}

lemma piece_tends (hv : Tendsto w l (𝓝 v)) (ha : 0 < a) (hx : v.x ∈ X)
    (h : TendsCAt (j+1) l n m v.x) (det : (m v.x).det ≠ 0) (z : V 4) :
    TendsCAt j l (fun t => piece a (n t) (w t)) (piece a m v) z := by
  have c : Continuous poleVec := by unfold poleVec; fun_prop
  have x := tendsCAt_const (x:=z) (n:=(j:ℕ∞ω)) (Vertex.continuous_x.continuousAt.tendsto.comp hv)
  have u := tendsCAt_const (x:=z) (n:=(j:ℕ∞ω)) (c.continuousAt.tendsto.comp hv)
  have d := tendsCAt_id.sub x
  unfold piece parallel
  apply TendsCAt.smul _ (u.sub ((x.prodMk (d.prodMk u)).andThen (h.christApply le_rfl det _ _)))
  have sq := d.post contDiff_sq_rad.contDiffAt
  have rx := x.post (contDiffAt_rad hx)
  refine TendsCAt.post (tendsCAt_fixed.sub (tendsCAt_fixed.mul
      (sq.div ((tendsCAt_fixed.mul rx).pow 2) ?_))) Real.smoothTransition.contDiff.contDiffAt
  exact pow_ne_zero 2 (mul_ne_zero ha.ne' (rad_pos_iff.mpr hx).ne')

lemma scale_continuous (r : ℝ) : Continuous (fun v : Vertex => v.scale r) :=
  Vertex.continuous_mk.comp (((continuous_const (y:=r)).smul Vertex.continuous_x).prodMk
    (Vertex.continuous_E.prodMk ((continuous_const (y:=r)).mul Vertex.continuous_L)))

lemma orbit_tends (hv : Tendsto w l (𝓝 v)) (ha : 0 < a) (ha' : a ≤ 1/2) (hx : v.x ∈ X)
    {p : ℕ} (hp : 0 < p) (h : TendsCOn (j+1) l n m X) (det : ∀ x ∈ X, (m x).det ≠ 0)
    {z : V 4} (hz : z ∈ X) :
    TendsCAt j l (fun t => orbit a p (n t) (w t)) (orbit a p m v) z := by
  obtain ⟨S,hS⟩ := orbit_local ha ha' hx hp hz
  let scale (k : ℤ) (v : Vertex) := v.scale (2 ^ (k*p))
  have g (k : ℤ) :
      TendsCAt j l (fun t => piece a (n t) (scale k (w t))) (piece a m (scale k v)) z :=
    have hk : (scale k v).x ∈ X := (dy_eq_zero _).not.mpr hx
    piece_tends ((scale_continuous _).continuousAt.tendsto.comp hv) ha hk (h _ hk) (det _ hk) z
  refine (TendsCAt.sum (s:=S) (fun k _ => g k)).congr ?_ ?_
  · exact ((hv.prodMap tendsto_id).eventually hS).mono fun _ g => (g _).symm
  · exact hS.curry.self_of_nhds.mono fun _ g => (g _).symm

/-- Candidate over all echoes in a weak placement. -/
def draft (B : ℝ) (d : Kit) (z : V 4) : V 4 :=
  ∑ i ∈ d.slots, orbit (B⁻¹/2) d.period (met d.f) (d.v i) z

lemma draft_echo {d : Kit} (h : Echo d.period (met d.f)) (B : ℝ) :
    Echo d.period (draft B d) :=
  fun _ => Finset.sum_congr rfl fun _ _ => orbit_echo h _ _

lemma draft_near {d : Kit} {B : ℝ} (hb : 0 < B) (hx : ∀ i, d.has i → (d.vertex i).x ∈ X)
    (space : d.Spaced B⁻¹) {i} (hi : d.has i) :
    draft B d =ᶠ[𝓝 (d.vertex i).x] parallel (met d.f) (d.vertex i) := by
  let a := B⁻¹/2
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [Metric.ball_mem_nhds _ (mul_pos ha (rad_pos_iff.mpr (hx _ hi))),
    piece_head a (d.vertex i) (met d.f)] with z hz eq
  have off (j) (hj : d.has j) (ne : i ≠ j) : piece a (met d.f) (d.vertex j) z = 0 := by
    rw [Metric.mem_ball,dist_eq_norm] at hz
    apply piece_zero ha (hx _ hj)
    refine le_trans ?_ (norm_le_rad _)
    have k := space i hi j hj ne
    rw [norm_sub_rev] at k
    have l := space j hj i hi ne.symm
    have t := norm_sub_le_norm_sub_add_norm_sub (d.vertex i).x z (d.vertex j).x
    rw [norm_sub_rev _ z] at t
    unfold a at *
    linarith
  rw [draft, Finset.sum_eq_single_of_mem i.1 hi]
  · rw [orbit, tsum_eq_single i.2]
    · exact eq
    · exact fun k ne => off (i.1,k) hi (fun e => ne (congrArg Prod.snd e.symm))
  · intro j hj ne
    refine (tsum_congr (fun k => off (j,k) hj (fun e => ne (congrArg Prod.fst e.symm)))).trans tsum_zero

end Pole

/-! ## Pole fields -/

def fromClock (g : Fabric) (Y : V 4 → V 4) (z : V 4) : V 4 :=
  if z = 0 then 0 else normalized (met g z) (Y z)

def fromPatches (B : ℝ) (d : Kit) : V 4 → V 4 :=
  fromClock d.g fun z => Pole.trim (met d.g z) (Pole.draft B d z)

structure PoleField (p : ℕ) (g : Fabric) (U : V 4 → V 4) : Prop where
  zero : U 0 = 0
  echo : Echo p U
  unit (z : V 4) : z ∈ X → UnitTime (met g z) (U z)

namespace Pole

variable {f : Fabric} {p : ℕ} {Y : V 4 → V 4}

lemma clock_zero : fromClock f Y 0 = 0 := by simp [fromClock]

lemma clock_unit {z : V 4} (hz : z ∈ X) (h : (Cone.ofSlice (met f z)).time (Y z)) :
    UnitTime (met f z) (fromClock f Y z) := by
  rw [fromClock, ite_eq_right (mem_X.mp hz)]
  exact normalized_unit h

lemma of_clock {j} (h : Clock j p (met f) Y) (echo : Echo p f) :
    PoleField p f (fromClock f Y) where
  zero := clock_zero
  unit z hz := clock_unit hz (h.time _ hz)
  echo z := by
    by_cases hz : z = 0
    · rw [hz,dy_of_zero]
    have e : Echo p (met f) := echo.post _
    rw [fromClock,ite_eq_right ((dy_eq_zero _).not.mpr hz),fromClock,ite_eq_right hz,
      e,h.echo _ hz,dy,normalized_smul (by positivity)]

lemma clock_axis {z : V 4} (hz : z ∈ X) (h : (Cone.ofSlice (met f z)).time (Y z)) :
    ∃ c : ℝ, 0 < c ∧ Y z = c • fromClock f Y z := by
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr h.1)
  refine ⟨_,hp,?_⟩
  rw [fromClock,ite_eq_right (mem_X.mp hz),normalized,smul_inv_smul₀ hp.ne']

lemma clock_at {v : Vertex} (hv : v.Good (met f)) (e : Y v.x = v.L • poleVec v) :
    fromClock f Y v.x = poleVec v := by
  rw [fromClock,ite_eq_right (mem_X.mp hv.mem), e, normalized_smul hv.pos,
    (poleVec_unit hv).normalized_eq]

variable {d : Kit}

lemma of_patches (B : ℝ) (good : Good d.g) (ef : Echo d.period d.f) (eg : Echo d.period d.g) :
    PoleField d.period d.g (fromPatches B d) where
  zero := clock_zero
  unit z hz := clock_unit hz (trim_time (good _ hz) _)
  echo z := by
    have e : Echo d.period (met d.g) := eg.post _
    simp only [fromPatches,fromClock,e z,draft_echo (d:=d) (ef.post _) B z,dy_eq_zero]

lemma patches_germ {B : ℝ} (hb : 0 < B) (good : Good d.g)
    (hx : ∀ i, d.has i → (d.vertex i).x ∈ X) (space : d.Spaced B⁻¹)
    {i} (hi : d.has i) (hv : (d.vertex i).Good (met d.g))
    (cont : ContinuousAt (met d.g) (d.vertex i).x) :
    fromPatches B d =ᶠ[𝓝 (d.vertex i).x] fun z =>
      normalized (met d.g z) (parallel (met d.f) (d.vertex i) z) := by
  have t := cont.tendsto.prodMk_nhds
    (parallel_continuous (met d.f) (d.vertex i)).continuousAt.tendsto
  rw [parallel_at] at t
  filter_upwards [isOpen_X.eventually_mem hv.mem, draft_near hb hx space hi,
    t.eventually (trim_eventually (good _ hv.mem) (poleVec_unit hv))] with z hz e k
  rw [fromPatches,fromClock,ite_eq_right (mem_X.mp hz),e,k]

end Pole

lemma tracks_metric {j : ℕ} {K : Set Param} {f : Param → Fabric} (h : Tracks j K f) :
    Tracks j K (fun t => met (f t)) :=
  fun t ht z hz => (h t ht z hz).post EAlg.mat.contDiff.contDiffAt

namespace Pole

open Placement

variable {j S : ℕ} {K : Set Param} {f : Param → Fabric} {U : Param → V 4 → V 4}

lemma tracks_clock (g : Tracks j K f) (p : Tracks j K U)
    (time : ∀ t ∈ K, ∀ z ∈ X, (Cone.ofSlice (met (f t) z)).time (U t z)) :
    Tracks j K (fun t => fromClock (f t) (U t)) := by
  intro t ht z hz
  refine (((tracks_metric g _ ht _ hz).prodMk (p _ ht _ hz)).post
    (normalized_cd (time _ ht _ hz))).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (isOpen_X.eventually_mem hz)] with y hy
    exact (ite_eq_right (mem_X.mp hy)).symm
  · filter_upwards [isOpen_X.eventually_mem hz] with _ hy using (ite_eq_right (mem_X.mp hy)).symm

variable {a : Lot} {B : ℝ} {v : Hall}

lemma tracks_draft (hb : 1 ≤ B) (w : WeakRequest (j+1) S B v a) :
    Tracks j a.K (fun t => draft B (a.d t)) := by
  apply Tracks.congr (f := fun t z => ∑ i ∈ a.slots,
    orbit (B⁻¹/2) v.period (met (a.d t).f) ((a.d t).v i) z)
  · intro t ht z hz
    apply TendsCAt.sum
    intro i hi
    have k := w.weak _ ht
    have g := tracks_metric w.steady.f _ ht
    push_cast at g
    have p := zero_lt_one.trans_le hb
    apply orbit_tends (w.steady.v i hi t ht) (by positivity)
      (by gcongr; exact inv_le_one_of_one_le₀ hb)
      ((k.tests.ready i (by rwa [w.steady.slots _ ht])).mem) w.hall.pos g _ hz
    exact fun x hx => (k.fake.base.good _ hx).det_ne
  · intro t ht
    funext z
    simp only [draft, w.steady.slots _ ht, (w.inside _ ht).period]

lemma tracks_patches (hb : 1 ≤ B) (w : WeakRequest (j+1) S B v a) :
    Tracks j a.K (fun t => fromPatches B (a.d t)) := by
  have g := w.steady.g.of_le (Nat.le_succ j)
  apply tracks_clock g
  · exact fun t ht _ hz => ((tracks_metric g _ ht _ hz).prodMk (tracks_draft hb w _ ht _ hz)).post
      (trim_cd ((w.weak t ht).reg.good _ hz))
  · exact fun t ht _ hz => trim_time ((w.weak t ht).reg.good _ hz) _

end Pole

/-! ## Gauge blocks -/

open SmoothBranching.Rig.Pulse SmoothBranching.Render

lemma echo_panel {p : ℕ} {f : Fabric} {Y : V 4 → V 4} (hf : Echo p f) (hy : Echo p Y) :
    Echo p (panel f Y) :=
  have j : Echo p (rj1 f) := fun z => Prod.ext (hf z) (funext fun i => hf.rpd i z)
  ((j.prodMk hy).post (Function.uncurry block)).congr fun _ hz => (panel_eq _ _ hz).symm

lemma PoleField.block {p : ℕ} {f : Fabric} {Y : V 4 → V 4} (h : PoleField p f Y)
    (hf : Echo p f) (good : Good f) :
    Echo p (panel f Y) ∧ panel f Y 0 = 0 ∧ (panel f Y).Pos ∧ (panel f Y).Adapted f :=
  ⟨echo_panel hf h.echo, by simp [panel,puncture],
    panel_pos (fun _ hz => (good _ hz).toLorentz) (fun _ hz => (h.unit _ hz).time.1),
    panel_adapted ..⟩

variable {j : ℕ} {K : Set Param} {f : Param → Fabric} {Y : Param → V 4 → V 4}

lemma tracks_rj1 (h : Tracks (j+1) K f) : Tracks j K (fun t => rj1 (f t)) := by
  intro t ht z hz
  have e := h _ ht _ hz
  push_cast at e
  exact (e.of_le (self_le_add_right _ 1)).prodMk (TendsCAt.pi fun _ =>
    (tendsCAt_id.post (contDiffAt_rad hz)).smul ((e.fderiv_right le_rfl).clm_apply tendsCAt_fixed))

lemma tracks_panel {p : ℕ} (hf : Tracks (j+1) K f) (hy : Tracks j K Y)
    (good : ∀ t ∈ K, Good (f t)) (pole : ∀ t ∈ K, PoleField p (f t) (Y t)) :
    Tracks j K (fun t => panel (f t) (Y t)) := by
  intro t ht z hz
  have e := (tracks_rj1 hf t ht z hz).prodMk (hy t ht z hz)
  refine (e.post (g := Function.uncurry block) (block_cd contDiffAt_fst contDiffAt_snd
    (good t ht z hz).toLorentz ((pole t ht).unit z hz).time.1)).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (isOpen_X.eventually_mem hz)] with _ h
    exact (panel_eq _ _ h).symm
  · filter_upwards [isOpen_X.eventually_mem hz] with _ h using (panel_eq _ _ h).symm

end

/-! ## The macroscopic stocks -/

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse SmoothBranching.Rig.Zoom Bench _root_.Set _root_.Filter Placement
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology
open scoped SmoothBranching.FastInstances.Normed _root_.ContDiff SmoothBranching.Render.ModuleShortcut

/-- Family used only to keep spare-level compactness. The period may still
be that of the basis, before repetition. -/
structure Stock where
  K : Set Param
  p : ℕ
  g : Param → Fabric
  f : Param → Fabric
  U : Param → V 4 → V 4

structure Stock.Good (D : Stock) (S : ℕ) (cap0 : ℝ) (j : ℕ) : Prop where
  pos : 0 < D.p
  compact : IsCompact D.K
  g : Tracks j D.K D.g
  f : Tracks j D.K D.f
  pole : Tracks j D.K D.U
  reg (t) : t ∈ D.K → Render.Reg cap0 D.p (D.g t)
  damped (t) : t ∈ D.K → Damping.Ma (1.0001 / S) (D.g t)
  fake (t) : t ∈ D.K → Fake D.p (D.f t)
  axis (t) : t ∈ D.K → PoleField D.p (D.g t) (D.U t)

def Stock.has (D : Stock) (g f : Fabric) (U : V 4 → V 4) : Prop :=
  ∃ t ∈ D.K, g = D.g t ∧ f = D.f t ∧ U = D.U t

def clocks (u : Basis Param) : Stock :=
  ⟨u.K,u.hall.period,u.g,u.g,fun t => fromClock (u.g t) (u.Y t)⟩

def patches (B : ℝ) (p : ℕ) (a : Lot) : Stock :=
  ⟨a.K,p,fun t => (a.d t).g, fun t => (a.d t).f, fun t => fromPatches B (a.d t)⟩

lemma fake_of_reg {c : ℝ} {p : ℕ} {g : Fabric} (h : Render.Reg c p g) : Fake p g :=
  ⟨h.base,h.echo,h.cd.at_zero⟩

lemma clocks_good {u : Basis Param} {S j} (g : u.Good j S) :
    (clocks u).Good S u.hall.cap0 j where
  pos := g.hall.pos
  compact := g.compact
  g := g.g
  f := g.g
  pole := Pole.tracks_clock g.g g.Y (fun _ ht => (g.clock _ ht).time)
  reg := g.reg
  damped := g.damped
  fake _ ht := fake_of_reg (g.reg _ ht)
  axis _ ht := Pole.of_clock (g.clock _ ht) (g.reg _ ht).echo

lemma patches_good {B : ℝ} {j S} {v} {a : Lot}
    (h : 1 ≤ B) (w : WeakRequest (j+1) S B v a) :
    (patches B v.period a).Good S v.cap0 j where
  pos := w.hall.pos
  compact := w.steady.compact
  g := w.steady.g.of_le (Nat.le_succ _)
  f := w.steady.f.of_le (Nat.le_succ _)
  pole := Pole.tracks_patches h w
  reg _ ht := (w.inside _ ht).period ▸ (w.inside _ ht).cap0 ▸ (w.weak _ ht).reg
  damped _ ht := (w.weak _ ht).damped
  fake _ ht := (w.inside _ ht).period ▸ (w.weak _ ht).fake
  axis _ ht := (w.inside _ ht).period ▸ Pole.of_patches _
    (w.weak _ ht).reg.good (w.weak _ ht).fake.echo (w.weak _ ht).reg.echo

variable {j : ℕ} {K : Set Param}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Param → V 4 → E}

/-- A compact stock of generic fields. -/
structure Shelf (j : ℕ) (K : Set Param) (F : Param → V 4 → E) : Prop where
  compact : IsCompact K
  tracks : Tracks j K F
  echo : ∃ p : ℕ, 0 < p ∧ ∀ t ∈ K, Echo p (F t)
  zero (t) : t ∈ K → F t 0 = 0

/-- As in `Solve.gcont_of_tracks`. -/
lemma Shelf.cd (s : Shelf j K F) (t) (ht : t ∈ K) :
    (cdGauge j).mem (F t) ∧ (cdGauge j).Tendsto F (𝓝[K] t) (F t) :=
  let ⟨_,hp,h⟩ := s.echo
  have j := Tracks_cd s.tracks ht (s.zero _ ht)
  ⟨(h _ ht).cd_mem hp j, (cdGauge_tendsto_iff_echo hp
    (eventually_mem_nhdsWithin.mono fun _ hq => ⟨s.zero _ hq, h _ hq⟩)
    j (h _ ht)).mpr (s.tracks _ ht)⟩

lemma Shelf.uniform (s : Shelf j K F) : ∃ C : ℝ, ∀ t ∈ K, cdGauge j (F t) C :=
  let c := Gauge.compact_image s.compact (fun _ ht => (s.cd _ ht).1) (fun _ ht => (s.cd _ ht).2)
  let ⟨C,hC⟩ := c.bound (cdGauge_valid _)
  ⟨C, fun _ ht => hC _ (mem_image_of_mem _ ht)⟩

lemma Shelf.met {G : Param → Fabric} (s : Shelf j K G) :
    Shelf j K (fun t => Cyl.met (G t)) where
  compact := s.compact
  tracks := tracks_metric s.tracks
  echo :=
    let ⟨_,hp,e⟩ := s.echo
    ⟨_,hp,fun _ ht => (e _ ht).post _⟩
  zero _ ht := by rw [Cyl.met, s.zero _ ht, map_zero]

def Stock.panel (D : Stock) := fun t => Pulse.panel (D.g t) (D.U t)

namespace Stock.Good

variable {S} {c} {D : Stock} (h : D.Good S c j)
include h

lemma shelf_g : Shelf j D.K D.g :=
  ⟨h.compact, h.g, ⟨_,h.pos,fun _ ht => (h.reg _ ht).echo⟩, fun _ ht => (h.reg _ ht).cd.at_zero⟩

lemma shelf_f : Shelf j D.K D.f :=
  ⟨h.compact, h.f, ⟨_,h.pos,fun _ ht => (h.fake _ ht).echo⟩, fun _ ht => (h.fake _ ht).zero⟩

lemma shelf_pole : Shelf j D.K D.U :=
  ⟨h.compact,h.pole,⟨_,h.pos,fun _ ht => (h.axis _ ht).echo⟩,fun _ ht => (h.axis _ ht).zero⟩

omit h

lemma shelf_panel (h : D.Good S c (j+1)) : Shelf j D.K D.panel :=
  ⟨h.compact, tracks_panel h.g (h.pole.of_le (by omega)) (fun _ ht => (h.reg _ ht).good) h.axis,
    ⟨_,h.pos,fun _ ht => echo_panel (h.reg _ ht).echo (h.axis _ ht).echo⟩,
    fun _ _ => by simp [Stock.panel, Pulse.panel, puncture]⟩

lemma compact_pair (h : D.Good S c j) (h' : D.Good S c (j+1)) :
    ((cdGauge j).prod (cdGauge j)).Compact ((fun t => (D.g t,D.panel t)) '' D.K) := by
  apply Gauge.compact_image h.compact
  · intro t ht
    obtain ⟨a,g⟩ := (h.shelf_g.cd t ht).1
    obtain ⟨b,k⟩ := (h'.shelf_panel.cd t ht).1
    exact ⟨max a b,(cdGauge_valid _).mono g (le_max_left ..),
      (cdGauge_valid _).mono k (le_max_right ..)⟩
  · exact fun t ht => Gauge.tendsto_prod.mpr
      ⟨(h.shelf_g.cd t ht).2, (h'.shelf_panel.cd t ht).2⟩

end Stock.Good

/-! ### Range of local shapes -/

abbrev Shape := V 4 × Mat 4 4 × Mat 4 4 × V 4

def shape (g f : Fabric) (U : V 4 → V 4) (z : V 4) : Shape :=
  (dir z, met g z, met f z, U z)

structure Shape.Good (q : Shape) : Prop where
  unit : rad q.1 = 1
  old : Sliced q.2.1
  fake : Sliced q.2.2.1
  time : UnitTime q.2.1 q.2.2.2
  base : ∃ f : Fabric, Base f ∧ ∃ x ∈ X, dir x = q.1 ∧ met f x = q.2.2.1

def Stock.range (D : Stock) : Set Shape :=
  (fun z => shape (D.g z.1) (D.f z.1) (D.U z.1) z.2) '' (D.K ×ˢ X)

namespace Stock.Good

variable {S} {c} {D : Stock} (h : D.Good S c j)
include h

lemma good {q : Shape} (hq : q ∈ D.range) : q.Good := by
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩ := hq
  exact ⟨rad_dir hz,(h.reg _ ht).good _ hz,(h.fake _ ht).base.good _ hz,
    (h.axis _ ht).unit _ hz, D.f t,(h.fake _ ht).base,z,hz,rfl,rfl⟩

lemma compact_range : IsCompact D.range := by
  let b := band (n := 4) 0 (0 + shift D.p)
  let k := fun z : Param × V 4 => shape (D.g z.1) (D.f z.1) (D.U z.1) z.2
  have eq : D.range = k '' (D.K ×ˢ b) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono .rfl (band_subset_X ..)))
    rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    dsimp only at ht hz
    obtain ⟨m,hm⟩ := exists_dy_mem_band hz 0 (Int.natCast_pos.mpr h.pos)
    refine ⟨(t, dy (m*D.p) z),⟨ht,hm⟩,?_⟩
    simp only [k,shape,dir_dy,met,(h.reg _ ht).echo.int_mul, (h.fake _ ht).echo.int_mul,
      (h.axis _ ht).echo.int_mul]
  rw [eq]
  apply (h.compact.prod (isCompact_band ..)).image_of_continuousOn
  rintro ⟨t,z⟩ ⟨ht,hz,_⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq]
  refine Tendsto.mono_left (f:=k) ?_ (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact ((contDiffAt_dir (k:=0) hz).continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
    ((h.shelf_g.met.tracks _ ht _ hz).tendsto.prodMk_nhds
      ((h.shelf_f.met.tracks _ ht _ hz).tendsto.prodMk_nhds (h.pole _ ht _ hz).tendsto))

end Stock.Good

/-! ## Nonstandard stocks, spare bounds -/

def Mild (f : Hy (V 4 → E)) : Prop :=
  ∀ j : ℕ, f ≲g[spare,cdGauge j] 1

lemma mild_of_shelf {K : Hy (Set Param)} {f : Hy (Param → V 4 → E)}
    (sK : Std 1 K) (sf : Std 1 f) (s : ∀ j : ℕ, Ev (Shelf j K f)) {g : Hy (V 4 → E)}
    (h : Ev (g ∈ f '' K)) : Mild g := by
  intro j
  obtain ⟨C,t,b⟩ := (Std.ev_exists (k:=1) (by ustd [sK,sf])).mp ((s j).mono Shelf.uniform)
  refine ⟨C,?_,t.level_bound⟩
  filter_upwards [b,h] with _ b h
  obtain ⟨_,ht,e⟩ := h
  exact e ▸ b _ ht

lemma Mild.jet {f : Hy (V 4 → E)} (h : Mild f) {z : Hy (V 4)} (hz : Ev (z ∈ X)) :
    AllJetAt spare 1 (fun y => f (z + rad z • y)) 0 := by
  have j := (Optic.cd_iff_raw.mp h).2 _ hz
  unfold Optic.RawJet Optic.Raw at j
  simpa only [one_mul] using j

lemma Mild.raw {f : Hy (V 4 → E)} (h : Mild f) {z : Hy (V 4)} (hz : Ev (z ∈ X)) :
    Optic.RawJet mac 1 1 f z :=
  ((Optic.cd_iff_raw.mp h).2 _ hz).mono_budget spare_mac

section Compact

variable {A : Type*} [TopologicalSpace A] {k : ℕ}
  {K : Hy (Set A)} (s : Std k K) (c : Ev (IsCompact K))
include s c

lemma compact_le {f : Hy (A → ℝ)} (sf : Std k f) (g : Ev (ContinuousOn f K))
    {x : Hy A} (hx : Ev (x ∈ K)) :
    f x ≲[Budget.level k] 1 := by
  have u : Ev (∃ D, ∀ x ∈ K, |f x| ≤ D) := by
    filter_upwards [c,g] with _ c g
    obtain ⟨D,h⟩ := (c.image_of_continuousOn g.abs).bddAbove
    exact ⟨D, fun _ hx => h (mem_image_of_mem _ hx)⟩
  obtain ⟨D,t,b⟩ := (Std.ev_exists (k:=k) (by ustd [s,sf])).mp u
  exact (Budget.bound_one _).mpr ⟨D,t,hx.mp (b.all x)⟩

lemma compact_band {f : Hy (A → ℝ)} (sf : Std k f) (g : Ev (ContinuousOn f K))
    (ne : Ev (∀ x ∈ K, f x ≠ 0))
    {x : Hy A} (hx : Ev (x ∈ K)) :
    f x ≐[Budget.level k] 1 := by
  ugrow [compact_le s c sf g hx,
    compact_le s c (sf.map (fun f x => (f x)⁻¹)) ((g.and ne).mono fun h => h.1.inv₀ h.2) hx,
    hx.mp (ne.all x)]

end Compact

/-- A metric with compact range, at spare level. -/
structure MildMetric (g : Hy Fabric) : Prop where
  good : Ev (Good g)
  mild : Mild g
  met : Mild (met g)
  range : ∃ C : Hy (Set (Mat 4 4)), Std 1 C ∧ Ev (IsCompact C ∧
    (∀ g ∈ C, Sliced g) ∧ ∀ z ∈ X, Cyl.met g z ∈ C)

namespace MildMetric

variable {g : Hy Fabric} (h : MildMetric g)
include h

lemma air [Flight.TrailTheory] : Flight.Air spare (Cyl.met g) :=
  let ⟨_,s,c⟩ := h.range
  Flight.air s c (fun _ hz => h.met.jet hz)

lemma fair : Fair g where
  norm j := let ⟨s,k,b⟩ := h.met j; ⟨s,k,by ugrow [b,spare_mac]⟩
  range :=
    let ⟨_,s,c⟩ := h.range
    ⟨_,s.mono (by decide),c⟩

lemma band (f : Mat 4 4 → ℝ) (cont : ∀ g, Sliced g → ContinuousAt f g)
    (ne : ∀ g, Sliced g → f g ≠ 0) {z : Hy (V 4)} (hz : Ev (z ∈ X)) :
    f (Cyl.met g z) ≐[mac] 1 := by
  obtain ⟨C,s,c⟩ := h.range
  exact compact_band (s.mono (by decide)) c.left (.const f)
    (c.mono fun e _ hx => (cont _ (e.2.1 _ hx)).continuousWithinAt)
    (c.mono fun e _ hx => ne _ (e.2.1 _ hx)) ((c.and hz).mono fun e => e.1.2.2 _ e.2)

lemma background {p : Hy ℕ} (e : Ev (Echo p g)) : Optic.Background p g where
  echo := e
  good := h.good
  det _ := h.band Matrix.det (fun _ _ => continuous_id.matrix_det.continuousAt) (fun _ g => g.det_ne)
  lapse _ := h.band (fun g => g⁻¹ 0 0)
    (fun _ g => (continuousAt_id.matrix_inv g.det_ne).matrix_elem ..)
    (fun _ g => g.inv_neg.ne)
  jet _ := h.mild.raw

end MildMetric

lemma metric_of_shelf {f : Hy (Param → Fabric)} {g : Hy Fabric} {K : Hy (Set Param)}
    (sK : Std 1 K) (sf : Std 1 f)
    (s : ∀ j : ℕ, Ev (Shelf j K f)) (h : Ev (g ∈ f '' K))
    (π : Shape → Mat 4 4) (c : Continuous π)
    (good : ∀ q : Shape, q.Good → Sliced (π q))
    {D : Hy (Set Shape)} (sd : Std 1 D)
    (r : Ev (IsCompact D ∧ ∀ q ∈ D, Shape.Good q))
    (m : Ev (∀ z ∈ X, met g z ∈ π '' D)) : MildMetric g where
  good := by
    filter_upwards [r,m] with _ r m z hz
    obtain ⟨q,hq,e⟩ := m _ hz
    exact e ▸ good _ (r.2 _ hq)
  mild := mild_of_shelf sK sf s h
  met := mild_of_shelf sK (sf.map fun f t => Cyl.met (f t)) (fun j => (s j).mono Shelf.met)
    (h.mono fun ⟨_,ht,e⟩ => ⟨_, ht, congrArg _ e⟩)
  range := by
    refine ⟨π '' D, sd.map _,?_⟩
    filter_upwards [r,m] with _ r m
    exact ⟨r.1.image c, by rintro _ ⟨_,hq,rfl⟩; exact good _ (r.2 _ hq), m⟩

variable [Zoom] [Bench]

structure Storage (D : Hy Stock) : Prop where
  std : Std 1 D
  tiled : Ev (D.p ∣ period)
  good (j : ℕ) : Ev (D.Good S cap0 j)

/-- Bounds at a point. -/
structure Bank (d : Hy Kit) : Prop where
  reg : Ev (Render.Reg cap0 period d.g)
  damped : Ev (Damping.Ma (1.0001 / S) d.g)
  fake : Ev (Fake period d.f)
  axis : Ev (PoleField period d.g (pole d))
  old : MildMetric d.g
  model : MildMetric d.f
  pole_mild : Mild (pole d)
  block_mild : Mild (panelField d)
  range : ∃ C : Hy (Set Shape), Std 1 C ∧ Ev (IsCompact C ∧
    (∀ q ∈ C, Shape.Good q) ∧ ∀ z ∈ X, shape d.g d.f (pole d) z ∈ C)

namespace Storage

variable [Render.UpgradeAPI] [Brief] {D : Hy Stock} (h : Storage D)
include h

lemma grove {a : Hy Lot}
    (ha : Ev (∀ t ∈ a.K, D.has (a.d t).g (a.d t).f (pole (a.d t)))) : Grove a := by
  intro j
  refine ⟨(fun t => (D.g t,D.panel t)) '' D.K,
    (h.std.map (fun D => (fun t => (D.g t,D.panel t)) '' D.K)).mono (by decide), ?_⟩
  filter_upwards [ha,h.good j,h.good (j+1),h.tiled,period_pos] with _ ha g g' hp pp
  refine ⟨g.compact_pair g', ?_, ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have r := g.reg _ ht
    have k := (g.axis _ ht).block r.echo r.good
    exact ⟨r.of_dvd pp hp,g.damped _ ht,k.1.of_dvd hp,k.2.2⟩
  · intro t ht
    obtain ⟨u,hu,e,_,p⟩ := ha t ht
    exact ⟨u,hu,by rw [panelField,e,p]; rfl⟩

lemma bank {d : Hy Kit} (hd : Ev (D.has d.g d.f (pole d))) : Bank d := by
  have main : Ev (Render.Reg cap0 period d.g ∧ Damping.Ma (1.0001 / S) d.g ∧ Fake period d.f ∧
      PoleField period d.g (pole d)) := by
    filter_upwards [hd,h.good 0,h.tiled,period_pos] with _ hd g hp pp
    obtain ⟨u,hu,e,f,p⟩ := hd
    rw [e,f,p]
    have a := g.fake _ hu
    have b := g.axis _ hu
    exact ⟨(g.reg _ hu).of_dvd pp hp,g.damped _ hu,
      { a with echo := a.echo.of_dvd hp },{ b with echo := b.echo.of_dvd hp }⟩
  have sK := h.std.map Stock.K
  have sg := h.std.map Stock.g
  have sf := h.std.map Stock.f
  have r : Ev (IsCompact D.range ∧ (∀ q ∈ D.range, Shape.Good q) ∧
      ∀ z ∈ X, shape d.g d.f (pole d) z ∈ D.range) := by
    filter_upwards [hd,h.good 0] with _ hd g
    obtain ⟨u,hu,e,f,p⟩ := hd
    rw [e,f,p]
    exact ⟨g.compact_range,fun _ h => g.good h,fun z hz => ⟨(u,z),⟨hu,hz⟩,rfl⟩⟩
  have s := h.std.map Stock.range
  refine ⟨main.left,main.right.left,main.right.right.left,main.right.right.right,
    ?_,?_,?_,?_,_,s,r⟩
  · exact metric_of_shelf sK sg (fun j => (h.good j).mono Stock.Good.shelf_g)
      (hd.mono fun ⟨_,ht,e,_⟩ => ⟨_,ht,e.symm⟩) _ continuous_snd.fst (fun _ h => h.old)
      s (r.left.and r.right.left)
      (r.mono fun h _ hz => ⟨_,h.2.2 _ hz,rfl⟩)
  · exact metric_of_shelf sK sf (fun j => (h.good j).mono Stock.Good.shelf_f)
      (hd.mono fun ⟨_,ht,_,e,_⟩ => ⟨_,ht,e.symm⟩) _ continuous_snd.snd.fst (fun _ h => h.fake)
      s (r.left.and r.right.left)
      (r.mono fun h _ hz => ⟨_,h.2.2 _ hz,rfl⟩)
  · exact mild_of_shelf sK (h.std.map Stock.U) (fun j => (h.good j).mono Stock.Good.shelf_pole)
      (hd.mono fun ⟨_,ht,_,_,e⟩ => ⟨_,ht,e.symm⟩)
  · apply mild_of_shelf sK (h.std.map Stock.panel)
      (fun j => (h.good (j+1)).mono Stock.Good.shelf_panel)
    exact hd.mono fun ⟨_,ht,e,_,p⟩ => ⟨_,ht,by rw [panelField,e,p]; rfl⟩

end Storage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
