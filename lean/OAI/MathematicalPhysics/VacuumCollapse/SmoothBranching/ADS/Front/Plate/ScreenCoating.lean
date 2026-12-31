module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.ScreenLinger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry

/-!
# Coating the screen

Part of ADS Y (source seen by low frequencies). Turn a scalar
measurement on the screen into a matrix multiplier on the state;
its physical pairing in the doubled problem is exactly the
measurement. Give also the costs, including Lipschitz cost,
for subsequent demodulation.

* Work at one launch pole at a time, using northern conventions
  for the angular test and seat location.
* `foil`: cutoff multiplier formed by taking the Gramian of the
  screen matrix. In the south case the state is first reflected, with the
  signs for perturbations, to the north. `Twin` compares two points through
  smooth operations; on the reading band even the rescaled polar
  projection works. Thus `foil_lip`. Change of variables
  `physical` verifies the pair on actual fields.
* On the characteristic radial sheet, the screen identity (Y launch
  algebra; `KitFlux`) calibrates this multiplier precisely on the
  wave symbol `symU`. For the south case we do not need to verify
  a second flux formula: reflect the identity, using the dual
  symbol too so that `singleTT` moves as a matrix.
  `resolves` extends to an estimate off the sheet. The error is
  controlled by displacement times frequency times Lipschitz fee,
  making it ready to test by a positive packet density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Auction

open Ultra Years RM Action Micro Matrix MeasureTheory _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Years.TimePrice FastInstances Real
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "lim" => Ultra.Near

/-! ## Two evaluations of a smooth function -/

structure Twin {E : Type} [PseudoMetricSpace E] (B : Budget) (d : Hy ℝ)
    (z : E) (x y : Hy E) : Prop where
  l : lim (𝓝 z) x
  r : lim (𝓝 z) y
  gap : dist x y ≲[B] d

namespace Twin

variable {B : Budget} {d : Hy ℝ}
  {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
  {z : E} {x y : Hy E}

theorem prod (h : Twin B d z x y) {w : F} {u v : Hy F}
    (k : Twin B d w u v) : Twin B d (z,w) (x,u) (y,v) where
  l := h.l.prodMk k.l
  r := h.r.prodMk k.r
  gap := by simp only [Prod.dist_eq]; aprice [h.gap, k.gap]

theorem lips (h : Twin B d z x y) {f : E → F} {K : NNReal}
    {s : Set E} (hs : s ∈ 𝓝 z) (hf : LipschitzOnWith K f s) :
    Twin B d (f z) (f x) (f y) where
  l := h.l.map (hf.continuousOn.continuousAt hs)
  r := h.r.map (hf.continuousOn.continuousAt hs)
  gap := by
    have e := (h.l.mem hs).and (h.r.mem hs)
    have a : Ev (dist (f x) (f y) ≤ K * dist x y) :=
      e.mono fun p => hf.dist_le_mul _ p.1 _ p.2
    refine (Budget.Bound.of_le (.of_forall dist_nonneg) a).trans ?_
    aprice [h.gap]

theorem of_left (l : lim (𝓝 z) x) (hd : d ≺[B] 1) (gap : dist x y ≲[B] d) :
    Twin B d z x y :=
  ⟨l, l.trans_dist (near_zero_iff.mpr (by aprice [hd, gap])), gap⟩

theorem congr (h : Twin B d z x y) {x' y' : Hy E} (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Twin B d z x' y' where
  l := h.l.congr hx
  r := h.r.congr hy
  gap := by
    have e : Ev (dist x' y' = dist x y) := (hx.and hy).mono fun p => congrArg₂ dist p.1.symm p.2.symm
    aprice [e, h.gap]

end Twin

theorem Twin.map {B : Budget} {d : Hy ℝ}
    {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy E} {z : E} (h : Twin B d z x y)
    {f : E → F} (hf : ContDiffAt ℝ ∞ f z) : Twin B d (f z) (f x) (f y) := by
  obtain ⟨_, _, s, lip⟩ := (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  exact h.lips s lip

theorem Twin.ball_map {B : Budget} {d : Hy ℝ} {n : ℕ} {z : sph n} {x y : Hy (sph n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Twin B d z x y) {f : sph n → E} (hf : CmAt (sph n) ∞ f z) :
    Twin B d (f z) (f x) (f y) := by
  have hi := h.lips (f := sph.incl) univ_mem
    ((isometry_iff_dist_eq.mpr fun _ _ => rfl).lipschitzWith.lipschitzOnWith (s := univ))
  have hz : CmAt (sph n) ∞ f (sph.toSph (sph.incl z)) := by rwa [sph.toSph_incl]
  simpa only [Function.comp_apply, sph.toSph_incl] using
    hi.map (cmAt_flat_iff.mp (hz.comp _ (sph.cdAt_toSph (sph.incl_ne_zero z))))

theorem touch {B : Budget} {E : Type} [SeminormedAddCommGroup E] {z : E} {x : Hy E}
    (h : lim (𝓝 z) x) : ‖x‖ ≲[B] 1 := by
  obtain ⟨_, _, hx⟩ := h.bounded
  aprice [hx]

theorem coeff_gap {B : Budget} {a : Hy ℝ} [HPeriod]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} (h : Coeff B a f) (ha : a ≲[B] 1) (x y : Hy ESU) :
    dist (f x) (f y) ≲[B] dist x y := by
  obtain ⟨C, c, _, bound⟩ := B.uniform (fun _ : Fin 4 × ESU => True)
    (fun p => ‖Ederiv p.1 f p.2‖) (fun _ => 1) (fun p _ => by
      obtain ⟨i, hi⟩ := exists_near_of_compactSpace p.1
      have hip : Ev (p.1 = i) := hi.mem ((isOpen_discrete {i}).mem_nhds rfl)
      have eq : Ev (‖Ederiv p.1 f p.2‖ = ‖Ederiv i f p.2‖) :=
        hip.mono fun h => by rw [h]
      have bd : ‖Ederiv i f p.2‖ ≲[B] a := h.bound [i] p.2
      aprice [eq, bd, ha])
  have e : Ev (dist (f x) (f y) ≤ 9 * C * dist x y) := by
    filter_upwards [bound, h.cm 1] with _ b d
    rw [Nat.cast_one] at d
    exact ESU.dist_le_of_Ederiv d
      (fun i p => by simpa using b (i,p) trivial) x y
  refine (Budget.Bound.of_le (.of_forall dist_nonneg) e).trans ?_
  aprice [c]

section
variable [Request] [Design] [Scene] [Sparse] [Stage] [StageCost]

theorem seam {d : Hy ℝ} {x y : Hy ESU} (b : Bool)
    (g : dist x y ≲[faint] d) :
    Twin faint d 1 (splitSolder b x) (splitSolder b y) := by
  refine ⟨solder_lim b x, solder_lim b y, ?_⟩
  have h := coeff_gap (StageCost.solder b) (by unfold kitSize; price []) x y
  simp only [dist_sub_right] at h
  aprice [h, g]
end

/-! ## Two poles -/

def side (a : Bool) (x : S3) := if a then S3.mirror x else x

@[simp] theorem side_side (a : Bool) (x : S3) : side a (side a x) = x := by
  cases a
  · rfl
  · exact S3.mirror_mirror x

theorem side_dist (a : Bool) (x y : S3) :
    dist (side a x) (side a y) = dist x y := by
  cases a
  · rfl
  change dist (S3.mirror x).1 (S3.mirror y).1 = dist x.1 y.1
  rw [dist_pi_def, dist_pi_def]
  refine congrArg _ (Finset.sup_congr rfl (fun i _ => NNReal.eq ?_))
  induction i using Fin.lastCases with
  | last =>
    change dist (S3.z (S3.mirror x)) (S3.z (S3.mirror y)) = _
    rw [S3.z_mirror, S3.z_mirror, dist_neg_neg]
    rfl
  | cast i =>
    change dist (S3.xyz (S3.mirror x) i) (S3.xyz (S3.mirror y) i) = _
    rw [S3.xyz_mirror, S3.xyz_mirror]
    rfl

theorem side_mp (a : Bool) : MeasurePreserving (side a) area3 area3 := by
  cases a
  · exact MeasurePreserving.id _
  · exact S3.area_mp_mirror

theorem side_isometry (a : Bool) : Isometry (side a) :=
  isometry_iff_dist_eq.mpr (side_dist a)

abbrev Film := Matrix Ix.State Ix.State ℂ

/-- Transform **to** the northern point, given that point. -/
def flip (a : Bool) (q : S3) : Film := if a then viaStateMat .wall q else 1

theorem flip_cm [ReflectionAPI] (a : Bool) : Cm S3 ∞ (flip a) := by
  cases a
  · exact cm_const
  · exact (ReflectionAPI.swing (ReflectionAPI.viaState_unit .wall)).smooth

abbrev Test := ℝ → S2 → ℂ

section Measurement
variable [Request] [Design]

section
variable [Moment]

def pin (q : S3) := r0⁻¹ • S3.log q

def aim (q : S3) := sph.toSph (pin q)

omit [Request] [Design] [Moment] in
theorem chi_polar {r : ℝ} (hr : r ∈ Icc 0 π) (n : S2) :
    S3.chi (S3.polar r n) = r :=
  Real.arccos_cos hr.1 hr.2

theorem aim_polar {r : ℝ} (hr : r ∈ Ioo 0 π) (n : S2) : aim (S3.polar r n) = n := by
  have h : rad (r • n.1) < π := by
    rw [rad_smul, rad_eq_one.mpr n.2, mul_one, abs_of_pos hr.1]; exact hr.2
  rw [aim, pin, sph.toSph_smul (inv_pos.mpr r0_pos), S3.polar_exp, S3.log_exp h,
    sph.toSph_smul hr.1]
  exact sph.toSph_incl _

theorem rad_pin {q : S3} (h : S3.chi q < π) : rad (pin q) = S3.chi q / r0 := by
  rw [pin, rad_smul, abs_of_pos (inv_pos.mpr r0_pos), S3.rad_log h]
  ring

end

section
variable [Moment] [StagePt]

def glass (a : Bool) (t : ℝ) (q : S3) (n : S2) :=
  Screen.matrix (splitSolder true (t,q)) n.1 * flip a q

def tint (t : ℝ) (q : S3) (n : S2) :=
  iris (S3.chi q) ^ 2 / 2 * (Screen.weight q (splitSolder true (t,q)) n.1)⁻¹

def plate (a : Bool) (t : ℝ) (q : S3) : Film :=
  tint t q (aim q) • ((glass a t q (aim q))ᴴ * glass a t q (aim q))

def coated (a : Bool) (F : Test) (t : ℝ) (q : S3) := F t (aim q) • plate a t q

theorem coated_supp {a : Bool} {F : Test} {t : ℝ} {q : S3} (h : coated a F t q ≠ 0) :
    F t (aim q) ≠ 0 ∧ S3.chi q ∈ band := by
  refine ⟨left_ne_zero_of_smul h, iris_supp fun e => h ?_⟩
  rw [coated, plate, tint, e, sq, zero_mul, zero_div, zero_mul, zero_smul, smul_zero]

end

variable [Scene] [Stage]

def foil [UIdx] (a : Bool) (F : Test) (p : ESU) : Film :=
  coated a F (fold p.1) (side a p.2)

section
variable [UIdx] {a : Bool} {F : Test}

theorem foil_supp (s : Sensor F) {p : ESU} (h : foil a F p ≠ 0) :
    fold p.1 ∈ strip ∧ S3.chi (side a p.2) ∈ band :=
  ⟨s.supp _ _ (coated_supp h).1, (coated_supp h).2⟩

theorem foil_per : Per (foil a F) := by
  rintro ⟨t,q⟩
  exact congrArg (fun x => coated a F x (side a q)) (fold_periodic t)

end

/-! ## Nearby evaluations on the annulus -/

omit [Request] [Design] [Scene] [Stage] in
theorem chi_one : S3.chi 1 = 0 := by rw [S3.chi, S3.z_one, Real.arccos_one]

section
variable [sp : Sparse] {q p : Hy S3} {d : Hy ℝ}
include sp

omit [Stage] in
theorem band_north (b : Ev (S3.chi q ∈ band)) : lim (𝓝 1) q := by
  have h : Ev (dist q 1 ≤ S3.chi q) := .of_forall (by
    intro _
    rw [dist_comm]
    simpa using S3.dist_le_chi_mul_inv 1 q)
  exact near_nhds_iff.mpr ((Ultra.Bound.of_le (.of_forall dist_nonneg) h).trans_strict
    (near_zero_iff.mp (band_lim b)))

omit sp [Stage] [Request] [Design] [Scene] in
theorem near_pi (h : lim (𝓝 1) q) : Ev (S3.chi q < π) :=
  (h.map S3.continuous_chi.continuousAt).ev_lt (Ultra.Near.const π) (chi_one ▸ Real.pi_pos)

omit sp [Stage] in
theorem pin_limit (b : Ev (S3.chi q ∈ band)) (h : lim (𝓝 1) q) :
    ∃ v, v ≠ 0 ∧ lim (𝓝 v) (pin q) := by
  have e : Ev (rad (pin q) ∈ Icc 0.7 1.3) := by
    filter_upwards [near_pi h,b] with _ h r
    rw [rad_pin h]
    exact ⟨(le_div_iff₀ r0_pos).mpr r.1, (div_le_iff₀ r0_pos).mpr r.2⟩
  obtain ⟨v, hv⟩ := exists_near_of_norm_le
    (e.mono (fun h => (norm_le_rad _).trans h.2))
  refine ⟨_, ?_, hv⟩
  have h := (Ultra.Near.const 0.7).le (hv.map continuous_rad.continuousAt) e.left
  rintro rfl
  norm_num [rad_zero] at h

omit [Stage] in
theorem near_pin (b : Ev (S3.chi q ∈ band)) (hd : d ≺[faint] 1)
    (h : Twin faint d 1 q p) :
    ∃ v, v ≠ 0 ∧ Twin faint d v (pin q) (pin p) := by
  obtain ⟨_, hn, hl⟩ := pin_limit b h.l
  refine ⟨_, hn, Twin.of_left hl hd ?_⟩
  have log := h.ball_map (S3.cdAt_log (chi_one ▸ Real.pi_pos)).cmAt
  simp only [pin, dist_smul₀]
  price [log.gap, passage]

end

section
omit [Request] [Design] [Scene] [Stage]
variable {B : Budget} {d : Hy ℝ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {x y : Hy (Matrix I J ℂ)} {z : Matrix I J ℂ}

private def lap : Matrix I J ℂ →L[ℝ] Matrix J K ℂ →L[ℝ] Matrix I K ℂ :=
  let l := LinearMap.mk₂ ℝ (fun (a : Matrix I J ℂ) (b : Matrix J K ℂ) => a * b)
    Matrix.add_mul (fun _ _ _ => Matrix.smul_mul ..)
    Matrix.mul_add (fun _ _ _ => Matrix.mul_smul ..)
  (LinearMap.toContinuousLinearMap.toLinearMap.comp l).toContinuousLinearMap

theorem Twin.mmul {u v : Hy (Matrix J K ℂ)} {w : Matrix J K ℂ}
    (h : Twin B d z x y) (k : Twin B d w u v) :
    Twin B d (z*w) (x*u) (y*v) :=
  (h.prod k).map (f := fun p => lap p.1 p.2)
    (((lap (I:=I) (J:=J) (K:=K)).contDiff.comp contDiff_fst).clm_apply contDiff_snd).contDiffAt

theorem Twin.adj (h : Twin B d z x y) :
    Twin B d zᴴ xᴴ yᴴ :=
  let l : Matrix I J ℂ →ₗ[ℝ] Matrix J I ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := conjTranspose_add
      map_smul' := by simp }
  h.map l.toContinuousLinearMap.contDiff.contDiffAt

end

section
variable [sp : Sparse] {q p : Hy S3} {d : Hy ℝ}
include sp

omit [Stage] in
theorem near_annulus (b : Ev (S3.chi q ∈ band)) (hd : d ≺[faint] 1)
    (h : Twin faint d 1 q p) :
    (∃ n, Twin faint d n (aim q).1 (aim p).1) ∧
    ∃ z, Twin faint d z (iris (S3.chi q)) (iris (S3.chi p)) := by
  obtain ⟨v, nv, vq⟩ := near_pin b hd h
  refine ⟨⟨_, vq.map (cmAt_flat_iff.mp
    (((sph.cd_incl ∞) _).comp v (sph.cdAt_toSph nv)).cmAt)⟩, ?_⟩
  have r := (vq.map (contDiffAt_rad nv)).congr
    ((near_pi h.l).mono fun h => rad_pin h) ((near_pi h.r).mono fun h => rad_pin h)
  exact ⟨_, r.map (f := fun z => Real.smoothTransition (20*z-17) *
    Real.smoothTransition (23-20*z)) (by fun_prop)⟩

variable [StageCost] [Screen.API] [ReflectionAPI]

theorem near_plate (a : Bool) (b : Ev (S3.chi q ∈ band))
    (hd : d ≺[faint] 1) {t u : Hy ℝ} (g : dist (t,q) (u,p) ≲[faint] d) :
    (∃ z, Twin faint d z (plate a t q) (plate a u p)) ∧
      dist (t, aim q) (u, aim p) ≲[faint] d := by
  have h := Twin.of_left (y := p) (band_north b) hd (by
    simp only [Prod.dist_eq] at g
    exact (Budget.Bound.of_le (.of_forall dist_nonneg) (.of_forall (le_max_right ..))).trans g)
  obtain ⟨⟨n, hn⟩, z, hz⟩ := near_annulus b hd h
  refine ⟨?_, ?_⟩
  · have en := (seam true g).prod hn
    have zq := h.ball_map (S3.cm_z _)
    rw [S3.z_one] at zq
    have w := (zq.prod en).map (inverse_smooth n)
    have mat := en.map (Screen.API.matrix_smooth (Screen.API.regular_one n))
    have glass := mat.mmul (h.ball_map (flip_cm a _))
    have tint := (hz.prod w).map (f := fun p => p.1 ^ 2 / 2 * p.2) (by fun_prop)
    exact ⟨_, (tint.prod (glass.adj.mmul glass)).map (contDiffAt_fst.smul contDiffAt_snd)⟩
  · simp only [Prod.dist_eq, Subtype.dist_eq] at g ⊢
    aprice [hn.gap,g]

end

section
variable [sp : Sparse] [st : StageCost] [sc : Screen.API] [re : ReflectionAPI]
include sp st sc re

variable (a : Bool) {F : Hy Test} (s : Ev (Sensor F))
include s

local notation "A₀" => (N ^ eps)
local notation "L₀" => (N ^ (1/(c 5.55:ℝ)))

theorem close_coated {q p : Hy S3} (b : Ev (S3.chi q ∈ band))
    {t u d : Hy ℝ} (hd : d ≺[faint] 1) (g : dist (t,q) (u,p) ≲[faint] d) :
    ‖coated a F t q‖ ≲[faint] A₀ ∧
    dist (coated a F t q) (coated a F u p) ≲[faint] L₀ * d := by
  obtain ⟨⟨_, h⟩, r⟩ := near_plate a b hd g
  have v : ‖F t (aim q)‖ ≲[faint] A₀ := Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (s.mono fun h => h.val ..)
  have w : dist (F t (aim q)) (F u (aim p)) ≲[faint] L₀ * d :=
    (Budget.Bound.of_le (.of_forall dist_nonneg)
      (s.mono fun h => (dist_eq_norm ..).trans_le (h.lip ..))).trans (by aprice [r])
  refine ⟨?_, ?_⟩
  · simp only [coated, norm_smul]
    aprice [v, touch (B:=faint) h.l]
  · unfold coated
    refine (Budget.Bound.of_le (.of_forall dist_nonneg)
      (.of_forall ((dist_triangle ..).trans
        (add_le_add (dist_smul_le ..) (dist_pair_smul ..))))).trans ?_
    simp only [dist_zero_right]
    price [v, h.gap, w, touch (B:=faint) h.r]

omit s sp st sc re [Stage] in
theorem Short.fold_gap [UIdx] (sh : Short) {x y : ESU}
    (hx : fold x.1 ∈ strip) (hd : dist x y ≤ 1) :
    dist (fold x.1, side a x.2) (fold y.1, side a y.2) = dist x y := by
  have h : |x.1-y.1| ≤ 1 := (le_max_left ..).trans hd
  have e := fold_fold_add x.1 (y.1-x.1)
  rw [show x.1 + (y.1-x.1) = y.1 by ring, fold_self (by
    rw [abs_lt]; constructor <;>
      linarith only [sh.pos hx, sh.lt hx, abs_le.mp h, four_le_len])] at e
  simp only [Prod.dist_eq, ← e, Real.dist_eq]
  rw [show fold x.1 - (fold x.1 + (y.1 - x.1)) = x.1 - y.1 by ring]
  exact congrArg (max _) (side_dist ..)

theorem foil_bound (x : Hy ESU) : ‖foil a F x‖ ≲[faint] A₀ := by
  by_cases z : Ev (foil a F x = 0)
  · have e : Ev (‖foil a F x‖ = 0) := z.mono fun h => norm_eq_zero.mpr h
    aprice [e]
  have b := (s.and (ev_not.mpr z)).mono fun p => (foil_supp p.1 p.2).2
  exact (close_coated (u := fold x.1) (p := side a x.2) a s b
    (d := 0) (by aprice []) (by simp only [dist_self]; exact .rfl)).1

theorem foil_lip (x y : Hy ESU) :
    dist (foil a F x) (foil a F y) ≲[faint] L₀ * dist x y := by
  have aux (x y : Hy ESU) (n : Ev (foil a F x ≠ 0)) :
      dist (foil a F x) (foil a F y) ≲[faint] L₀ * dist x y := by
    by_cases hd : dist x y ≺[faint] 1
    · have b := (s.and n).mono fun p => foil_supp p.1 p.2
      refine (close_coated a s b.right hd ?_).2
      have l : Ev (dist x y ≤ 1) := by aprice [hd]
      have e := (short.and (b.left.and l)).mono fun p => p.1.fold_gap a p.2.1 p.2.2
      aprice [e]
    · refine (Budget.Bound.of_le (.of_forall dist_nonneg)
        (.of_forall (dist_le_norm_add_norm ..))).trans ?_
      price [hd, foil_bound a s x, foil_bound a s y]
  by_cases z : Ev (foil a F x = 0)
  · by_cases w : Ev (foil a F y = 0)
    · have e : Ev (dist (foil a F x) (foil a F y) = 0) :=
        (z.and w).mono fun p => dist_eq_zero.mpr (p.1.trans p.2.symm)
      aprice [e]
    · simpa only [dist_comm] using aux y x (ev_not.mpr w)
  exact aux x y (ev_not.mpr z)

theorem foil_cts : Ev (Continuous (foil a F)) := by
  have h : Ev (∀ x y, dist (foil a F x) (foil a F y) ≤ N * dist x y) := by
    rw [ev_forall]; intro x
    rw [ev_forall]; intro y
    price [swallowed, foil_lip a s x y, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg]
  filter_upwards [h] with _ h
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal N)
    (fun _ _ => (h ..).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg))
    ).continuous
end

/-! ## Physical pairing -/

section
omit [Request] [Design] [Scene] [Stage]

theorem dot_int {X I : Type} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    {f g : X → I → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) ⬝ᵥ g x) μ :=
  integrable_finsetSum _ fun i _ =>
    let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    (p.comp_memLp' hf).star.integrable_mul (p.comp_memLp' hg)

theorem polarized (a : Bool) {g : S3 → ℂ} (h : Integrable g area3) :
    ∫ x, g x ∂area3 = ∫ n, (∫ r in Ioo 0 π,
      Real.sin r ^ 2 • g (side a (S3.polar r n))) ∂area2 := by
  have hm := ((side_isometry a).isClosedEmbedding.measurableEmbedding)
  rw [← (side_mp a).integral_comp hm, S3.change_polar.integral,
    ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm]
  have hi := (S3.change_polar.integrable _).mp ((side_mp a).integrable_comp_of_integrable h)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi

theorem flip_back [ReflectionAPI] (a : Bool) (f : ESU → Action.State)
    (t : ℝ) {q : S3} (hq : 0 < S3.z q) :
    flip a q *ᵥ Pack.enc Pack.state (doubleState f (t, side a q)) =
      Pack.enc Pack.state (f (t,q)) := by
  rw [doubleState, Reflection.doubled]
  cases a
  · rw [ite_eq_left (show 0 ≤ ESU.z (t, side false q) from hq.le)]
    exact one_mulVec _
  · have hq' : ¬ 0 ≤ ESU.z (t,side true q) := by
      change ¬ 0 ≤ S3.z (S3.mirror q)
      rwa [S3.z_mirror, Right.nonneg_neg_iff, not_le]
    have T := ReflectionAPI.viaState_unit .wall
    rw [ite_eq_right hq', Reflection.pull]
    change Pack.matrix Pack.state Pack.state (viaState .wall q) *ᵥ
      Pack.enc Pack.state (viaState .wall (Reflection.wall.space q)
        (f (t,S3.mirror (S3.mirror q)))) = _
    rw [Pack.matrix_mulVec_enc _ _ (T.lin _), S3.mirror_mirror, T.inv]

theorem face [Screen.API] (e : Mat 4 4) (n : S2) (v : Action.State) :
    let z := Screen.matrix e n.1 *ᵥ Pack.enc Pack.state v
    star z ⬝ᵥ z = ↑(scrSq (Screen.read e n.1 v)) := by
  rw [show Pack.enc Pack.state v = (fun i => ↑(Pack.state v i)) from funext (Pack.enc_apply _ _),
    Screen.API.apply_matrix]
  simp [dotProduct, Fintype.sum_prod_type, scrSq, sq]

end

variable [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]

section
variable [UIdx]

def seedPaper : ESU → Action.State := paper (Strip.seed control)

def gleam (t : ℝ) (q : S3) (n : S2) : ℝ :=
  tint t q n * scrSq (Screen.read (splitSolder true (t,q)) n.1 (seedPaper (t,q)))

theorem reading (sh : Short) (t : ℝ) (n : S2) :
    m * glint n t = ∫ r in Ioo 0 π, Real.sin r ^ 2 * gleam t (S3.polar r n) n := by
  have h : m * (2 * m)⁻¹ = 1/2 := by field_simp [m_pos.ne']
  rw [glint, rho, ← mul_assoc, h, ← integral_const_mul]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 π) ?_).symm
    (setIntegral_congr_fun measurableSet_Ioo ?_)
  · intro r hr
    have e : iris r = 0 := by
      by_contra x
      exact hr ⟨band_pos (iris_supp x), (sh.band_small (iris_supp x)).trans
        (half_lt_self Real.pi_pos)⟩
    simp [e]
  · intro r hr
    dsimp only
    rw [gleam, tint, chi_polar (Ioo_subset_Icc_self hr), S3.polar_exp]
    simp only [seedPaper, splitSolder, ↓reduceIte]
    ring

def mote (a : Bool) (F : Test) (v : ESU → Arr Ix.State) (p : ESU) : ℂ :=
  star (v p) ⬝ᵥ (foil a F p *ᵥ v p)

section
omit [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]

open RM.Period

omit [Stage] in
theorem Short.in_cell (sh : Short) : strip ⊆ Ioc 0 len :=
  fun _ ht => ⟨sh.pos ht, by linarith only [sh.lt ht, four_le_len]⟩

omit [Stage] in
theorem Short.cell_fold (sh : Short) {t : ℝ} (ht : t ∈ Ioc 0 len)
    (h : fold t ∈ strip) : fold t = t := by
  calc fold t
  _ = toIocMod len_pos 0 (fold t) := by
    symm
    rw [toIocMod_eq_self, zero_add]
    exact sh.in_cell h
  _ = t := by
    obtain ⟨i, e⟩ := exists_fold t
    rwa [e, toIocMod_add_zsmul, toIocMod_eq_self, zero_add]

theorem foil_cell (a : Bool) {F : Test} (s : Sensor F) (sh : Short)
    {t : ℝ} (ht : t ∈ Ioc 0 len) (q : S3) :
    foil a F (t, side a q) = coated a F t q := by
  simp only [foil, side_side]
  by_cases e : fold t = t
  · rw [e]
  refine Eq.trans (b := 0) (not_ne_iff.mp ?_) (not_ne_iff.mp ?_).symm
  · exact fun h => e (sh.cell_fold ht (s.supp _ _ (coated_supp h).1))
  · intro h
    have g := s.supp _ _ (coated_supp h).1
    exact e (fold_self (abs_lt.mpr (by
      constructor <;> linarith only [sh.pos g, sh.lt g, four_le_len])))
end

variable (a : Bool) {F : Test} (s : Sensor F) (sh : Short)
include s sh

section
variable [sc : Screen.API] [re : ReflectionAPI]
variable {v : ESU → Arr Ix.State}
  (hv : ∀ p : ESU, p.1 ∈ strip →
    v p = Pack.enc Pack.state (doubleState seedPaper p))
  {t : ℝ} (ht : t ∈ Ioc 0 Period.len)
include sc re hv ht

theorem mote_polar {r : ℝ} (hr : r ∈ Ioo 0 π) (n : S2) :
    mote a F v (t, side a (S3.polar r n)) = gleam t (S3.polar r n) n • F t n := by
  rw [mote, foil_cell a s sh ht, coated, plate, aim_polar hr, gleam, smul_mulVec,
    smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_smul, mul_smul]
  by_cases hz : F t n = 0
  · rw [hz, zero_smul, smul_zero, smul_zero]
  by_cases htint : tint t (S3.polar r n) n = 0
  · rw [htint, zero_smul, smul_zero, zero_smul]
  have b : r ∈ band := iris_supp fun e => htint (by
    rw [tint, chi_polar (Ioo_subset_Icc_self hr), e, sq, zero_mul, zero_div, zero_mul])
  have zpos : 0 < S3.z (S3.polar r n) :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans hr.1, sh.band_small b⟩
  rw [dotProduct_mulVec, ← star_mulVec, hv _ (s.supp _ _ hz),
    glass, ← mulVec_mulVec, flip_back _ _ _ zpos, face,
    smul_comm (F t n), smul_eq_mul, mul_comm]
  rfl

theorem mote_integral (h : Integrable (fun q => mote a F v (t,q)) area3) :
    ∫ q, mote a F v (t,q) ∂area3 = m • ∫ n, glint n t • F t n ∂area2 := by
  rw [polarized a h, ← integral_smul]
  refine integral_congr_ae (.of_forall fun n => ?_)
  beta_reduce
  rw [← mul_smul, reading sh, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [mote_polar a s sh hv ht hr, mul_smul]

end

theorem turn_dial
    (h : ∀ t ∈ strip, ∀ n, ContinuousAt (fun p : ℝ × S2 => glint p.2 p.1) (t,n)) :
    dial F = ∫ t, (∫ n, glint n t • F t n ∂area2) ∂timeVol := by
  let g (p : ℝ × S2) := glint p.2 p.1 • F p.1 p.2
  have g0 (p : ℝ × S2) (ht : p.1 ∉ strip) : g p = 0 :=
    by unfold g; rw [not_ne_iff.mp (mt (s.supp p.1 p.2) ht), smul_zero]
  have c : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun ⟨t,n⟩ => ?_
    by_cases ht : t ∈ strip
    · exact (h t ht n).smul s.cont.continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [continuous_fst.continuousAt
        ((show IsClosed strip from isClosed_Icc).isOpen_compl.mem_nhds ht)] with p hp
      exact (g0 p hp).symm
  have i : Integrable g (timeVol.prod area2) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((show IsCompact strip from isCompact_Icc).prod isCompact_univ)
      (fun p hp => g0 p (fun h => hp ⟨h,trivial⟩)))
  rw [integral_integral_swap i]
  refine integral_congr_ae (.of_forall fun n =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 Period.len)
      (f := fun t => g (t,n)) (fun t ht => g0 _ (fun h => ht (sh.in_cell h)))).symm)

end

theorem physical [BaseAPI] [Sparse] [StageCost] [ReflectionAPI] [Screen.API]
    (gl : Gloss) (a : Bool) {F : Hy Test} (s : Ev (Sensor F))
    {v : Hy StateField} (hv : Ev (OnStrip v)) :
    Ev (pair v (matrixOp (foil a F) v) = m • dial F) := by
  filter_upwards [s, hv, short, gl.glint_cts, foil_cts a s] with _ s hv sh g c
  obtain ⟨u, cu, hu⟩ := hv
  have mu := cu.mat foil_per (memLp_cylVol c)
  have i : Integrable (mote a F u) (timeVol.prod area3) := dot_int cu.memLp mu.memLp
  rw [cu.pair_eq mu, turn_dial s sh g, ← integral_smul]
  refine (integral_prod _ i).trans (integral_congr_ae ?_)
  have cell : ∀ᵐ t ∂timeVol, t ∈ Ioc 0 Period.len := ae_restrict_mem measurableSet_Ioc
  filter_upwards [cell, i.prod_right_ae] with t ht it
  exact mote_integral a s sh hu ht it

end Measurement

/-! ## On the characteristic sheet -/

open WGeo

/-- Test center, given actual angular direction. -/
def seat (a : Bool) (t : ℝ) (n : S2) : S3 :=
  side a (S3.polar t (tilt a n))

theorem seat_south (t : ℝ) (n : S2) : seat true t n = -S3.polar t n := by
  change S3.mirror (S3.polar t (-n)) = _
  apply S3.ext_xyz_z
  · rw [S3.xyz_mirror]
    change _ = -S3.xyz (S3.polar t n)
    rw [S3.xyz_polar, S3.xyz_polar]
    exact smul_neg _ _
  · rw [S3.z_mirror]
    rfl

theorem seat_cases (a : Bool) (t : ℝ) (n : S2) :
    seat a t n = S3.polar t n ∨ seat a t n = -S3.polar t n := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr (seat_south ..)

/-- Reflection on conormals in frame components. -/
theorem polar_rot {t : ℝ} (h : t ∈ Ioo 0 π) (n : S2) :
    Reflection.rot4 (S3.polar t n) *ᵥ Screen.cov n.1 = Screen.cov (-n.1) := by
  have fix (q : S3) : S3.xyz q = S3.rotate q⁻¹ *ᵥ S3.xyz q := by
    have i : S3.xyz (q⁻¹ * q * (q⁻¹)⁻¹) = _ := S3.adj_im q⁻¹ q.1
    rwa [inv_mul_cancel, inv_inv, one_mul] at i
  have i := fix (S3.polar t n)
  rw [S3.xyz_polar, mulVec_smul] at i
  have e := smul_right_injective _ (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne' i
  rw [Reflection.rot4, Screen.cov, ESU.spatialBlock_mulVec_vecT]
  change vecT _ ((-S3.rotate (S3.polar t n)⁻¹) *ᵥ _) = _
  rw [neg_mulVec, ← e]
  rfl

abbrev hue (n : S2) (k : ℝ) := k • n.1

theorem hue_ne {k : ℝ} (hk : k ≠ 0) (n : S2) : hue n k ≠ 0 :=
  smul_ne_zero hk (sph.incl_ne_zero _)

def tone (e : Mat 4 4) := rootCov (solderMetric e)

theorem space_tone (e : Mat 4 4) (s : Sense) (ξ : V 3) : space (tone e s ξ) = ξ :=
  Ray.space_rootCov ..

theorem tone_ne (e : Mat 4 4) (s : Sense) {ξ : V 3} (h : ξ ≠ 0) :
    tone e s ξ ≠ 0 := by
  intro z; apply h; rw [← space_tone e s ξ, z]; rfl

theorem tone_radial {e : Mat 4 4} (h : Ray.RootReg (solderMetric e)) (n : S2)
    (r : Screen.cov n.1 ⬝ᵥ ((solderMetric e)⁻¹ *ᵥ Screen.cov n.1) = 0)
    {s : Sense} {k : ℝ} (hk : 0 < s.val * k) :
    tone e s (hue n k) = k • Screen.cov n.1 := by
  have v : space (k • Screen.cov n.1) = hue n k := by
    rw [Screen.cov, ← Ray.vecT_smul, space_vecT]
  rw [tone, ← v]
  refine (h.rootCov_of_sign s ?_ ?_).symm
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, r, smul_zero, smul_zero]
  · rw [Pi.smul_apply, Screen.cov, vecT_zero, smul_eq_mul, ← mul_assoc, mul_neg_one]
    exact neg_lt_zero.mpr hk

variable [KitSym]

abbrev rod (u : ASym WaveIx Ix.State) (q : S3) (e : Mat 4 4) (s : Sense) (ξ : V 3) :=
  u q e (tone e s ξ)

def TurnsOver (u : ASym WaveIx Ix.State) (e : Mat 4 4) :=
  ∀ (q : S3) (ζ : V 4), ζ ≠ 0 →
    let R := Reflection.rot4 q
    flip true q * u (side true q) (R * e * Rᵀ) (R *ᵥ ζ) =
      u q e ζ * viaWave q

structure HueGood (e : Mat 4 4) : Prop where
  reg : Ray.RootReg (solderMetric e)
  u : TurnsOver symU e
  v : TurnsOver symV e
  fiber (q ζ) (h : ζ ≠ 0) : SymbolFiber q e ζ
  current (q ζ) (h : ζ ≠ 0) (s : Sense)
    (r : ζ = tone e s (space ζ)) : Flux q e ζ s
  scale (q ζ) (h : ζ ≠ 0) (r : ℝ) (hr : 0 < r) :
    symU q e (r • ζ) = √r • symU q e ζ
  clear (n : S2) : Screen.regular e n.1

theorem HueGood.fusion {e : Mat 4 4} (g : HueGood e) (q : S3) (s : Sense)
    {ξ : V 3} (h : ξ ≠ 0) :
    (rod symV q e s ξ)ᴴ * rod symU q e s ξ = singleTT s ξ := by
  simpa only [space_tone] using
    (g.fiber q _ (tone_ne e s h)).root s (by rw [space_tone]; rfl)

omit [KitSym] in
theorem metric_smooth : ContDiff ℝ ∞ solderMetric :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (contDiffAt_id.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul contDiffAt_id

omit [KitSym] in
theorem metric_one : solderMetric 1 = ESU.eta := by simp [solderMetric]

theorem hue_good [KitSymOK] [KitFlux] [Screen.API] {e : Hy (Mat 4 4)}
    (h : lim (𝓝 1) e) : Ev (HueGood e) := by
  have reg : Ev (∀ n : S2, Screen.regular e n.1) := ev_forall.mpr fun n => by
    obtain ⟨z, hz⟩ := exists_near_of_compactSpace n
    exact (h.prodMk (hz.map continuous_subtype_val.continuousAt)).mem
      (Screen.API.regular_open.mem_nhds (Screen.API.regular_one z.1))
  have g : lim (𝓝 ESU.eta) (solderMetric e) := metric_one ▸
    h.map metric_smooth.continuous.continuousAt
  filter_upwards [g.mem Ray.eta_reg.eventually, h.mem KitSymOK.u_equiv,
    h.mem KitSymOK.v_equiv, h.mem KitSymOK.fiber, h.mem KitFlux.flux,
    h.mem KitSymOK.u, reg] with _ gr u v f p sc r
  refine ⟨gr ?_, fun q ζ n => ((u q ζ n).2 .wall).symm, fun q ζ n => ((v q ζ n).2 .wall).symm,
    f, p, fun q ζ n x hx => ?_, r⟩
  · simp [solderMetric, ESU.eta, Matrix.mul_assoc]
  · rw [(sc q ζ n).2 x hx, Real.sqrt_eq_rpow]
    norm_num

section
omit [KitSym]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem beam_gram [DecidableEq I]
    {U V P Q : Matrix I J ℂ} {G : Matrix K I ℂ}
    {B : Matrix I I ℂ} {W : Matrix J J ℂ} {c : ℝ}
    (unit : Bᴴ * B = 1)
    (u : B * U = P * W)
    (v : B * V = Q * W)
    (h : Pᴴ * Gᴴ * G * P = c • (Qᴴ * P)) :
    Uᴴ * ((G * B)ᴴ * (G * B)) * U = c • (Vᴴ * U) := by
  calc
    _ = (B * U)ᴴ * Gᴴ * G * (B * U) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Wᴴ * (Pᴴ * Gᴴ * G * P) * W := by
      rw [u, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = c • ((B * V)ᴴ * (B * U)) := by
      rw [h, u, v, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, unit,
        Matrix.one_mul]

end

omit [KitSym] in
theorem flip_unit [MirrorOK] (a : Bool) (q : S3) : (flip a q)ᴴ * flip a q = 1 := by
  cases a
  · simp [flip]
  · change (viaStateMat .wall q)ᴴ * _ = _
    rw [MirrorOK.state.fiber_adj]
    change viaStateMat .wall (side true q) * viaStateMat .wall q = _
    nth_rw 2 [← side_side true q]
    exact MirrorOK.state.fiber_inv ..

variable [Request] [Design] [Scene] [Stage]

section
variable [UIdx]

/-- Solder smooth extension chosen on the observation hemisphere. -/
abbrev base (a : Bool) (t : ℝ) (q : S3) := splitSolder (!a) (t,q)

/-- Geometry on the characteristic tests. -/
structure HueBoard : Prop extends Short where
  good (a t q) : HueGood (base a t q)
  sheets : Yard.Sheets (fun p => solderMetric (bothSolder pump p))
  solder (t : ℝ) (q : S3) :
    let R := Reflection.rot4 q
    base true t (side true q) = R * base false t q * Rᵀ

omit [Request] [Design] [Scene] [KitSym] in
theorem base_eq (t : ℝ) (a : Bool) {q : S3} (h : 0 < S3.z q) :
    base a t (side a q) = bothSolder pump (t, side a q) := by
  refine splitSolder_eq ?_
  cases a
  · exact le_of_lt h
  · change S3.z (S3.mirror q) < 0
    rwa [S3.z_mirror, neg_lt_zero]

omit [Stage] [KitSym] in
theorem Short.zpos (sh : Short) {t : ℝ} (ht : t ∈ strip) (n : S2) :
    0 < S3.z (S3.polar t n) :=
  Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans (sh.pos ht),
    (sh.lt ht).trans (by linarith only [Real.two_le_pi])⟩

structure ShotColor (t : ℝ) (s : Sense) (k : ℝ) : Prop extends HueBoard where
  ht : t ∈ strip
  hk : 0 < s.val * k

namespace ShotColor

variable {t : ℝ} {s : Sense} {k : ℝ} (c : ShotColor t s k)
include c

theorem hr : t ∈ Ioo 0 π := ⟨c.pos c.ht,
  (c.lt c.ht).trans (by linarith only [Real.two_le_pi])⟩

theorem kne : k ≠ 0 := right_ne_zero_of_mul c.hk.ne'

variable (n : S2)

/-- Conormal at test center. -/
theorem cone (a : Bool) :
    tone (base a t (side a (S3.polar t n))) s (hue (tilt a n) k) =
      k • Screen.cov (tilt a n).1 := by
  refine tone_radial (c.good ..).reg _ ?_ c.hk
  rw [base_eq _ _ (c.zpos c.ht n)]
  have d := seat_cases a t (tilt a n)
  rw [seat, tilt_tilt] at d
  exact c.sheets t _ _ d

local notation "Q" => (S3.polar t n)
local notation "x" a:max => (side a Q)
local notation "E" a:max => (base a t (x a))
local notation "ξ" a:max => (hue (tilt a n) k)
local notation "post" u:max a:max => (rod u (x a) (E a) s (ξ a))
local notation "U" => (post symU false)
local notation "V₀" => (post symV false)
local notation "G" => (Screen.matrix (E false) (Subtype.val n))
local notation "w" => (Screen.weight Q (E false) (Subtype.val n))

theorem swap (u : ASym WaveIx Ix.State) (h : TurnsOver u (E false)) (a : Bool) :
    flip a Q * post u a = post u false * (if a then viaWave Q else 1) := by
  cases a
  · simp [flip]
  · have r : tone (E true) s (ξ true) =
        Reflection.rot4 Q *ᵥ tone (E false) s (ξ false) := by
      rw [c.cone, c.cone, mulVec_smul]
      exact congrArg (k • ·) (polar_rot c.hr n).symm
    unfold rod
    rw [r, c.solder]
    exact h Q _ (tone_ne _ _ (hue_ne c.kne _))

theorem screen :
    Uᴴ * Gᴴ * G * U = (w * |k|) • (V₀ᴴ * U) := by
  have b := c.good false t (x false)
  have h : ξ false ≠ 0 := hue_ne c.kne _
  have R := b.current (x false) _ (tone_ne (E false) s h) s (by rw [space_tone])
  have g := R.screen n.1 k (c.cone n false)
  rw [space_tone, ← b.fusion (x false) s h] at g
  exact g

theorem through [MirrorOK] (a : Bool) :
    (post symU a)ᴴ * ((glass a t Q n)ᴴ * glass a t Q n) * post symU a =
      (w * |k|) • singleTT s (ξ a) := by
  rw [← (c.good a t (x a)).fusion (x a) s (hue_ne c.kne _)]
  have b := c.good false t (x false)
  exact beam_gram (flip_unit a Q)
    (c.swap n _ b.u a) (c.swap n _ b.v a) (c.screen n)

theorem tint_through [Screen.API] :
    tint t Q n * (w * |k|) = rad (hue n k) / 2 := by
  have wp : 0 < w :=
    Screen.API.weight_pos (c.zpos c.ht n).ne' ((c.good ..).clear n)
  rw [tint, chi_polar (Ioo_subset_Icc_self c.hr),
    iris_one ((c.near c.ht).trans (by linarith only [r0_pos])), hue, rad_smul,
    rad_eq_one.mpr n.2, mul_one]
  change _ * w⁻¹ * _ = _
  rw [mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ wp.ne']
  ring

theorem aligned [Screen.API] [MirrorOK] (a : Bool) (F : Test) :
    (post symU a)ᴴ * foil a F (t,x a) * post symU a =
      (rad (ξ a) / 2) • F t n • singleTT s (ξ a) := by
  have tf : fold t = t := fold_self (abs_lt.mpr (by
    constructor <;> linarith only [c.pos c.ht, c.lt c.ht, four_le_len]))
  have eq : rad (hue n k) = rad (ξ a) := by
    simp only [hue, rad_smul, rad_eq_one.mpr n.2, rad_eq_one.mpr (tilt a n).2]
  simp only [foil, tf, side_side, coated, plate, aim_polar c.hr]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    c.through, ← mul_smul, c.tint_through, eq, smul_comm]

end ShotColor

abbrev shaft (a : Bool) (t : ℝ) (s : Sense) (ξ : V 3) (x : S3) :=
  rod symU x (base a t x) s ξ

abbrev actual (t : ℝ) (s : Sense) (ξ : V 3) (x : S3) :=
  rod symU x (bothSolder pump (t,x)) s ξ

def paint (a : Bool) (F : Test) (t : ℝ) (s : Sense) (ξ : V 3) (x : S3) :=
  (actual t s ξ x)ᴴ * foil a F (t,x) * actual t s ξ x

theorem Short.paint_eq (sh : Short) (a : Bool) {F : Test} (sen : Sensor F)
    (t : ℝ) (s : Sense) (ξ : V 3) (x : S3) :
    paint a F t s ξ x = (shaft a t s ξ x)ᴴ * foil a F (t,x) * shaft a t s ξ x := by
  rw [paint]
  by_cases hz : foil a F (t,x) = 0
  · rw [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  have b := (foil_supp sen hz).2
  have e := base_eq t a (q := side a x) (by
    rw [← S3.cos_chi]
    exact Real.cos_pos_of_mem_Ioo
      ⟨(neg_lt_zero.mpr (by positivity)).trans (band_pos b), sh.band_small b⟩)
  rw [side_side] at e
  rw [shaft, actual, e]

omit [Request] [Design] [Scene] [KitSym] [Stage] [UIdx] in
theorem aim_dir (s : Sense) {ξ : V 3} (h : ξ ≠ 0) :
    hue (Null.direction s ξ) (s.val * rad ξ) = ξ := by
  change _ • sph.incl (sph.toSph _) = _
  rw [sph.incl_toSph (smul_ne_zero (Ray.val_ne _) h), dir, rad_smul,
    Sense.abs_val, one_mul, mul_smul, smul_inv_smul₀ (rad_pos_iff.mpr h).ne',
    smul_smul, ← sq, Ray.val_sq, one_smul]

theorem HueBoard.center [Screen.API] [MirrorOK] (B : HueBoard)
    (a : Bool) {F : Test} (sen : Sensor F) {t : ℝ} (ht : t ∈ strip)
    (s : Sense) {ξ : V 3} (h : ξ ≠ 0) :
    paint a F t s ξ (seat a t (Null.direction s ξ)) =
      (rad ξ / 2) • F t (tilt a (Null.direction s ξ)) • singleTT s ξ := by
  have col : ShotColor t s (s.val * rad ξ) := ⟨B, ht, by
    rw [← mul_assoc, ← sq, Ray.val_sq, one_mul]
    exact rad_pos_iff.mpr h⟩
  rw [B.paint_eq a sen]
  have r := col.aligned (tilt a (Null.direction s ξ)) a F
  rw [tilt_tilt, aim_dir s h] at r
  exact r

omit [Request] [Design] [Scene] [KitSym] [Stage] [UIdx] in
theorem hue_sph {ξ : V 3} (h : ξ ≠ 0) :
    rad ξ • sph.incl (sph.toSph ξ) = ξ := by
  rw [sph.incl_toSph h, dir, smul_inv_smul₀ (rad_pos_iff.mpr h).ne']

theorem HueBoard.widen (B : HueBoard) (a : Bool) (t : ℝ)
    (s : Sense) {ξ : V 3} (h : ξ ≠ 0) (x : S3) :
    shaft a t s ξ x = √(rad ξ) • shaft a t s (sph.toSph ξ).1 x := by
  have p := rad_pos_iff.mpr h
  have r := (B.good a t x).scale x _ (tone_ne (base a t x) s (sph.incl_ne_zero (sph.toSph ξ))) _ p
  rw [tone, ← Ray.rootCov_smul _ _ p.le, hue_sph h] at r
  exact r

abbrev fee := N ^ (1/(c 5.54:ℝ))

def diluted (a : Bool) (F : Test) (t : ℝ) (s : Sense) (n : S2) (x : S3) :=
  (shaft a t s n.1 x)ᴴ * (fee⁻¹ • foil a F (t,x)) * shaft a t s n.1 x

theorem HueBoard.wash (B : HueBoard) (a : Bool) {F : Test} (sen : Sensor F)
    (t : ℝ) (s : Sense) {ξ : V 3} (h : ξ ≠ 0) (x : S3) :
    paint a F t s ξ x = (rad ξ * fee) • diluted a F t s (sph.toSph ξ) x := by
  have p : 0 < fee := Real.rpow_pos_of_pos N_pos _
  rw [B.paint_eq a sen, B.widen a t s h, diluted]
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Real.mul_self_sqrt (rad_nonneg ξ), mul_assoc, mul_inv_cancel₀ p.ne', mul_one]

end

theorem hue_board [KitSymOK] [KitFlux] [Screen.API] [Sparse] [StageCost]
    [Yard] [YardOK] [Soft.Geo.Match] : Ev HueBoard := by
  have g : Ev (∀ b t q, HueGood (base b t q)) := by
    rw [ev_forall]; intro b
    rw [ev_forall]; intro t
    rw [ev_forall]; intro q
    refine hue_good ?_
    -- varying sheet: just two choices
    by_cases p : Ev (b = false)
    · exact (solder_lim true (t,q)).congr
        (p.mono fun h => by rw [h]; rfl)
    · exact (solder_lim false (t,q)).congr
        ((ev_not.mpr p).mono fun h => by rw [Bool.eq_true_of_not_eq_false h]; rfl)
  filter_upwards [short, g, YardOK.setup, Soft.Geo.Match.both, StageCost.solder_map]
    with _ sh g yd me sp
  refine ⟨sh, g, ?_, fun t q => sp .wall true (t,q)⟩
  have e : (fun p => solderMetric (bothSolder pump p)) = Yard.dome := funext me
  rw [e]
  exact yd.circ.sheets_double

section
variable [sp : Sparse] [st : StageCost] [symb : KitSymOK]
include sp st symb

variable (a : Bool) (t : Hy ℝ) (s : Sense) (n : Hy S2)

theorem shaft_twin {z : S3} {x y : Hy S3} {d : Hy ℝ} (h : Twin faint d z x y) :
    ∃ u, Twin faint d u (shaft a t s n.1 x) (shaft a t s n.1 y) := by
  obtain ⟨n₀, hn⟩ := exists_near_of_compactSpace n
  have m := hn.map (sph.cd_incl ∞ n₀).continuousAt
  have val : Twin faint d n₀.1 n.1 n.1 :=
    ⟨m, m, by simp only [dist_self]; aprice []⟩
  have valq : Twin faint d z.1 x.1 y.1 :=
    h.ball_map ((sph.cd_incl ∞ z).cmAt)
  have e : Twin faint d 1 (base a t x) (base a t y) := seam (!a) (by
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact h.gap)
  have tt : ContDiffAt ℝ ∞ (fun p : Mat 4 4 × V 3 => tone p.1 s p.2) (1,n₀.1) :=
    Ray.RootOpen.cd_rootCov (A := fun p => solderMetric p.1) (u := Prod.snd)
      (x := (1,n₀.1)) (by rw [metric_one]; exact Ray.eta_reg.base)
      s (metric_smooth.comp contDiff_fst).contDiffAt contDiffAt_snd (sph.incl_ne_zero n₀)
  have dff := ((mem_of_mem_nhds KitSymOK.u) z (tone 1 s n₀.1)
    (tone_ne _ _ (sph.incl_ne_zero n₀))).1
  have id (x : S3) : sph.toSph x.1 = x := sph.toSph_incl x
  have h := (valq.prod (e.prod ((e.prod val).map tt))).map dff
  simp only [id] at h
  exact ⟨_, h⟩

variable [sc : Screen.API] [re : ReflectionAPI] {F : Hy Test} (sen : Ev (Sensor F))
include sc re sen

theorem diluted_twin {z : S3} {x y : Hy S3} {d : Hy ℝ} (h : Twin faint d z x y) :
    ∃ u, Twin faint d u (diluted a F t s n x) (diluted a F t s n y) := by
  obtain ⟨_, w⟩ := shaft_twin a t s n h
  have l (z : Hy S3) : lim (𝓝 0) (fee⁻¹ • foil a F (t,z)) := by
    apply near_nhds_iff.mpr
    simp only [dist_zero_right, norm_smul, fee]
    price [swallowed, foil_bound a sen (t,z)]
  have lip := foil_lip a sen (t,x) (t,y)
  simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at lip
  have r : Twin faint d 0 (fee⁻¹ • foil a F (t,x)) (fee⁻¹ • foil a F (t,y)) :=
    ⟨l _, l _, by simp only [dist_smul₀, fee]; price [lip, h.gap]⟩
  exact ⟨_, (w.adj.mmul r).mmul w⟩

theorem diluted_gap (x y : Hy S3) :
    dist (diluted a F t s n x) (diluted a F t s n y) ≲[faint] dist x y := by
  by_cases h : dist x y ≺[faint] 1
  · obtain ⟨_, l⟩ := exists_near_of_compactSpace x
    obtain ⟨_, h⟩ := diluted_twin a t s n sen (.of_left l h (y := y) .rfl)
    exact h.gap
  have b (z : Hy S3) : ‖diluted a F t s n z‖ ≲[faint] dist x y := by
    obtain ⟨_, l⟩ := exists_near_of_compactSpace z
    obtain ⟨_, w⟩ := diluted_twin a t s n sen (d := dist z z) ⟨l,l,.rfl⟩
    exact (touch w.l).trans (by aprice [h])
  refine (Budget.Bound.of_le (.of_forall dist_nonneg)
    (.of_forall (dist_le_norm_add_norm ..))).trans ?_
  aprice [b x, b y]

local notation "boost" => (N ^ (1/(c 5.53:ℝ)))

theorem paint_gap (B : Ev HueBoard) {ξ : Hy (V 3)} (h : Ev (ξ ≠ 0)) (x y : Hy S3) :
    Ev (dist (paint a F t s ξ x) (paint a F t s ξ y)
      ≤ boost * (rad ξ / 2) * dist x y) := by
  have e : Ev (dist (paint a F t s ξ x) (paint a F t s ξ y) =
      ‖rad ξ * fee‖ * dist (diluted a F t s (sph.toSph ξ) x) (diluted a F t s (sph.toSph ξ) y)) := by
    filter_upwards [B,h,sen] with _ b h sen
    rw [b.wash a sen _ _ h, b.wash a sen _ _ h, dist_smul₀]
  simp only [fee] at e
  price [swallowed, e, diluted_gap a t s (sph.toSph ξ) sen x y,
    show Ev (0 ≤ dist x y) from .of_forall dist_nonneg,
    show Ev (0 ≤ rad ξ) from .of_forall (rad_nonneg _)]

end

/-- Verification of the symbol against angular TT, on the strip. -/
def Resolves [UIdx] (a : Bool) (F : Test) (s : Sense) :=
  ∀ t ∈ strip, ∀ (x : S3) (ξ : V 3), ξ ≠ 0 →
    ‖paint a F t s ξ x -
      (rad ξ / 2) • F t (tilt a (Null.direction s ξ)) • singleTT s ξ‖ ≤
      N ^ (1/(c 5.53:ℝ)) * (rad ξ / 2) * dist x (seat a t (Null.direction s ξ))

theorem resolves [Sparse] [StageCost] [KitSymOK] [Screen.API] [MirrorOK] [ReflectionAPI]
    (B : Ev HueBoard) (a : Bool) {F : Hy Test} (sen : Ev (Sensor F)) :
    Ev (∀ s, Resolves a F s) := by
  have r (s : Sense) : Ev (Resolves a F s) := by
    unfold Resolves
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun x =>
      ev_forall.mpr fun ξ => ev_imp.mpr fun h => ?_
    filter_upwards [paint_gap a t s sen B h x (seat a t (Null.direction s ξ)),
      B, sen, ht, h] with _ g b sen ht h
    rwa [← b.center a sen ht s h, ← dist_eq_norm]
  filter_upwards [r .pos, r .neg] with _ p n s
  cases s
  · exact p
  · exact n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
