module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Vertex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# The wall strip

`WallAPI`: estimate for changing a sign factor near the wall
(ADS Xray). Two gains, here proved via the crossing estimate
`tip_cross`: on a ray, the velocity normal to the wall
(more precisely dz/dt where z is the wall defining function)
is small in L² on the wall layer, costing √ε at width ε.

* `Peak.thin`. We can estimate not just `F`, a normalized
  high-frequency slot, but its derivative along the wall normal
  (dual to dz). On the wall layer that derivative gains √ε:
  on the moving frame it amounts to multiplying by the frequency
  times the normal velocity. By a positive multiplier identity
  this yields smallness of `F` in a thin layer still much wider
  than the wavelength, useful to pay for smoothing a sign factor.

* `Peak.afterimage`. A post-commutator estimate. Let `M` be the
  coefficient matrix of the trilinear form with a low, parity slot
  inserted. We estimate the adjoint forecast applied to the conjugate
  of `M F`. (The forecast acts at a possibly higher frequency.)
  This gains √ε on the wall layer. In fact, on the moving frame
  for `F` it is estimated via null cancellation: the low slot is
  tested by the ray current, so by wall parity we gain again
  via the normal velocity.

* `two_peak`. Combine for a trilinear estimate with two highs
  `F`, `G` (frequencies p ≥ q). By thin, approximate the sign
  change by a Lipschitz factor supported on the wall strip;
  pay via `F` the cost of this approximation on a much thinner strip.
  Replace `F` by its forecast, move this PDO across the pairing
  and through that Lipschitz factor (thin strip still much wider
  than its kernel scale ~ 1/p). Apply afterimage to `G`.

* `close`, `wall`. Other cases; conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow

section

open Filter Topology Ultra RM Action Front MeasureTheory
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

sb_fix_matrix

section
open SmoothBranching.Extensions
open WGeo WGeo.Ray

/-! ## Normal covector and its dual -/

def foot (y : ESU) : V 4 := vecT 0 (-S3.xyz y.2)

def upright [StagePt] (y : ESU) :=
  (solderMetric (cloth y))⁻¹ *ᵥ foot y

namespace View
def dz (v : View) := foot (0,v.q)
def up (v : View) := v.g⁻¹ *ᵥ v.dz
def pace (v : View) := v.dz ⬝ᵥ v.n
end View

lemma glass_dz : Glass View.dz :=
  fun _ p => cd_vecT contDiffAt_const (glass_lift S3.cm_xyz p).neg

lemma glass_pace : Glass View.pace :=
  fun _ p => (glass_dz p).dotProduct (glass_n p)

lemma glass_up : Glass View.up :=
  fun _ p => ((glass_g p).matrix_inv p.reg.det_ne).matrix_mulVec (glass_dz p)

def View.shiftRate (v : View) (s : Sense) := rootVec v.g s (v.brow s) 0

lemma View.pace_eq {v : View} (h : RootReg v.g) (ne : v.h ≠ 0) (s : Sense) :
    v.up ⬝ᵥ v.key s = v.shiftRate s * v.pace := by
  rw [View.up,dotProduct_comm,swap_pair h.inv_symm]
  rw [View.pace,← v.ray s,rootRay_eq,dotProduct_smul]
  unfold View.shiftRate
  rw [smul_eq_mul, mul_inv_cancel_left₀ (h.base.time_ne s (View.brow_ne ne s))]
  rfl

lemma glass_rate (s) : Glass (·.shiftRate s) := by
  intro v p
  have h : RootOpen (wrap v.lens).g := by simpa using p.reg
  exact contDiffAt_pi.mp (RootOpen.cd_rootVec (A := fun x => (wrap x).g)
    (u := fun x => (wrap x).brow s) h s (glass_g p) (glass_brow s p)
    (by simpa using! View.brow_ne p.ne s)) 0

def View.error (v : View) := v.dz ⬝ᵥ v.up + S3.z v.q ^ 2

lemma Plain.one {v : View} (p : Plain v) : v.error = 1 := by
  unfold View.error View.up View.g View.dz foot
  rw [p.id,metric_one,eta_inv,eta_vecT,dot_vecT,space_vecT,zero_mul,zero_add,
    neg_dotProduct,dotProduct_neg,neg_neg,← rad_sq]
  exact S3.sq_xyz_add_sq_z v.q

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Glass.shadow {f : View → E} (h : Glass f) {v : View} (p : Plain v)
    {w : Hy View} (y : Ultra.Near (𝓝 v.lens) w.lens) :
    Ultra.Near (𝓝 (f v)) (f w) := by
  simpa using y.map_nhds (h p).continuousAt

variable [Request] [Design] [Scene] [Stage]

lemma upright_per [StageOK] : Ev (Per upright) :=
  cloth_per.mono fun h y => congrArg (fun e => (solderMetric e)⁻¹ *ᵥ foot y) (h y)

variable [StageDuo] {B : Budget}

lemma upright_ink (y : Hy ESU) : Ink B 1 2 1 upright y :=
  glass_up.ink (.of_forall zero_lt_one) .rfl (Ink.const (.const _)) (.of_forall orientation_unit)

lemma upright_height {y : Hy ESU} (k : Ev (|ESU.z y| ≤ 1/2)) :
    Ev (1/2 ≤ foot y ⬝ᵥ upright y) := by
  obtain ⟨_,p,h⟩ := (lucid y (.of_forall orientation_unit)).shadow
  have e : Glass View.error := fun _ p =>
    ((glass_dz p).dotProduct (glass_up p)).add ((glass_lift S3.cm_z p).pow 2)
  have a := e.shadow p h
  rw [p.one] at a
  filter_upwards [k,(Ultra.Near.const (3/4)).ev_lt a (by norm_num)] with _ k b
  change 3/4 < foot y ⬝ᵥ upright y + ESU.z y ^2 at b
  linarith only [b, sq_le_sq' (abs_le.mp k).1 (abs_le.mp k).2]

end

open Years Gauge

/-! ## Crossing estimate -/

section
def slopelet (w : ℝ) (f : ℝ → ℝ) (t : ℝ) := (f (t+w) - f t) / w

lemma slopelet_has {w : ℝ} (p : 0 < w) {f g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
    ∃ s, |t-s| ≤ w ∧ slopelet w f t = g s := by
  obtain ⟨s,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right t p)
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  exact ⟨s,abs_le.mpr ⟨by linarith,by linarith⟩, by simpa [slopelet] using e.symm⟩

variable [Request] [Design] [Scene] {w : Hy ℝ}

/-- Crossing-speed vine from Lipschitz velocity. Difference quotient
to avoid differentiating the velocity. -/
lemma crossing (p : Ev (0 < w)) {f g : Hy (ℝ → ℝ)}
    (h : Ev (∀ t, HasDerivAt f (g t) t))
    (low : ∀ t : Hy ℝ, g t ≲[faint] 1)
    (lip : ∀ t s : Hy ℝ, Ev (|t-s| ≤ w) → g t - g s ≲[faint] w)
    (u : Hy ℝ) :
    Major (postvol 1 u) fun t z =>
      1 ≲[faint] z ∧ (f t ≲[faint] w → g t ≲[faint] √w * z) := by
  suffices ∀ t : Hy ℝ, Spike 1 w (stroke (1*w) (slopelet w f) f) t
      (f t ≲[faint] w) (g t) by
    simpa using spike_vine (.of_forall zero_lt_one) p u (θ := g) (on := fun t => f t ≲[faint] w) this
  intro t
  obtain ⟨s,k⟩ := ev_exists.mp (filter_all _ => slopelet_has ¡p ¡h t)
  have e := k.mono (·.2)
  refine spike (.of_forall zero_lt_one) p .rfl
    (E := (g t - g s)*g t) (dm := slopelet w g t) ?_ (h.mono (· t))
    (by ugrow [e,low s]) ?_ (.of_forall zero_le_one) ?_ ?_ (fun b => ⟨.rfl,by simpa⟩)
  · exact filter_all _ => (((¡h) _).comp_add_const t w |>.sub ((¡h) t)).div_const w
  · unfold slopelet
    ugrow [lip (t+w) t (filter_all _ => by simp [abs_of_pos ¡p])]
  · ugrow [lip t s (k.mono (·.1)), low t,p]
  · exact filter_all _ => by rw [¡e]; exact le_of_eq (by ring)
end

lemma two_dirs (s : Sense) {x y : V 3} (ne : y ≠ 0) :
    rad x * ‖s.val • dir x - s.val • dir y‖ ≤ rad (x-y) + rad (x-y) := by
  have e : rad x • (dir x - dir y) = (x-y) - (rad x - rad y) • dir y := by
    rw [smul_sub,sub_smul,rad_smul_dir,rad_smul_dir]
    abel
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,Sense.abs_val,one_mul,
    ← norm_smul_of_nonneg (rad_nonneg _),e]
  refine (norm_sub_le ..).trans (add_le_add (norm_le_rad _) ((norm_le_rad _).trans ?_))
  rw [rad_smul,rad_dir ne,mul_one]
  exact abs_rad_sub_rad_le ..

section
variable [Request] [Design] [Scene] [Stage] [StageDuo] {B : Budget}

lemma cloth_lip (y z : Hy ESU) :
    ‖cloth y - cloth z‖ ≲[B] dist y z := by
  simpa using ink_lip (b := B) (fun x => (cloth_ink x).lesser one_two) y z

lemma scope_lip {y z : Hy ESU} {n m : Hy (V 3)} {a : Hy ℝ} (h : dist y z ≲[B] a)
    (i : ‖n-m‖ ≲[B] a) :
    ‖(scope y n).lens - (scope z m).lens‖ ≲[B] a := by
  change max (dist y.2 z.2) (max ‖cloth y - cloth z‖ ‖n-m‖) ≲[B] _
  have q : Ev (0 ≤ dist y.2 z.2 ∧ dist y.2 z.2 ≤ dist y z) :=
    .of_forall ⟨dist_nonneg,le_max_right ..⟩
  exact .max (by ugrow [h,q]) (.max ((cloth_lip y z).trans h) i)

variable [RakeData] [LabelAPI] {p u : Hy ℝ}

lemma tip_lucid (sc : RakeScale p 1) (s : Sense) (j : HLetter p 1 u) (t : Hy ℝ) :
    Lucid (hereView s j t) := (tip_along sc s j t).lucid

lemma tip_lip (sc : RakeScale p 1) (s : Sense) (j : HLetter p 1 u)
    {t r : Hy ℝ} (k : Ev (|t-r| ≤ 1)) :
    ‖(hereView s j t).lens - (hereView s j r).lens‖ ≲[B] t-r := by
  have ok := LabelAPI.labels sc u
  apply scope_lip
  · have l : Ev (0 ≤ dist (trail s j t) (trail s j r) ∧
        dist (trail s j t) (trail s j r) ≤ 2 * |t-r|) :=
      filter_all _ => ⟨dist_nonneg, max_le (show |t-r| ≤ _ by linarith [abs_nonneg (t-r)])
        ((¡ok).pos_lip ..)⟩
    ugrow [l]
  · have l : Ev (0 < rad (stalk s j t) ∧
        rad (stalk s j t) * ‖face s j t - face s j r‖ ≤ 0.02 * rad (stalk s j t) * |t-r|) := by
      filter_upwards [ok,k] with _ ok k
      exact ⟨rad_pos_iff.mpr (ok.freq_ne _ s j), (two_dirs s (ok.freq_ne _ s j)).trans
        ((add_le_add (ok.freq_lip k s j) (ok.freq_lip k s j)).trans (by apply le_of_eq; ring))⟩
    ugrow [l]

lemma tip_cross [Trails] {ε : Hy ℝ} (pos : Ev (0 < ε)) (small : Ev (ε ≤ 1))
    (sc : RakeScale p 1) (s : Sense) (j : HLetter p 1 u) :
    Major (postvol 1 u) fun t z =>
      1 ≲[faint] z ∧ (ESU.z (trail s j t) ≲[faint] ε →
        (hereView s j t).pace ≲[faint] √ε * z) := by
  apply crossing pos (f := ESU.z ∘ trail s j) (g := fun t => (hereView s j t).pace)
  · filter_upwards [(Trails.ok sc u s j).course,LabelAPI.labels sc u] with _ c ok
    intro t
    rw [View.pace,tip_ray s j t (ok.freq_ne _ s j),dotProduct_comm]
    simpa only [Ederiv_z] using! c.deriv t ESU.cm_z.cmAt
  · intro t
    ugrow [glass_pace.price (b := faint) (tip_lucid sc s j t)]
  · intro t r h
    have k := tip_lip (B := faint) sc s j (t := t) (r := r) (filter_all _ => ¡h |>.trans ¡small)
    ugrow [(glass_pace.lip (tip_lucid sc s j t) (tip_lucid sc s j r)).trans k,h]

lemma tip_spur [RakeBasic] (sc : RakeScale p 1) (s : Sense) (j : HLetter p 1 u)
    {t : Hy ℝ} (ht : Ev (t ∈ dTime 1 u)) :
    ‖spin upright t s j‖ ≲[faint] p * (hereView s j t).pace := by
  have v := tip_lucid sc s j t
  have e : Ev (‖spin upright t s j‖ =
      |rad (stalk s j t) * ((hereView s j t).shiftRate s * (hereView s j t).pace)|) := by
    filter_upwards [v.near.eventually metric_reg,v.ne] with _ k n
    rw [spin,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    change |(hereView s j t).up ⬝ᵥ tipCov s j t| = _
    rw [tip_eq,dotProduct_smul,View.pace_eq k n,smul_eq_mul]
  have l : rad (stalk s j t) ≲[faint] p := (freq_rad sc ht s j).1
  ugrow [e,l,(glass_rate s).price v (b := faint)]
end

/-! ## Parity -/

section
open Matrix

lemma to_wall {y : ESU} (k : |ESU.z y| ≤ 1/2) :
    ∃ w : ESU, ESU.z w = 0 ∧ dist y w ≤ |ESU.z y| ∧
      ∃ r : ℝ, 1/2 ≤ r ∧ r • foot w = foot y := by
  let x := S3.xyz y.2
  let r := rad x
  have a : r^2 + |ESU.z y|^2 = 1 := by rw [sq_abs]; exact S3.sq_xyz_add_sq_z _
  have p : 0 ≤ r := rad_nonneg x
  have g : 1 ≤ r + |ESU.z y| := le_of_sq_le_sq (by
    linarith only [a,mul_nonneg p (abs_nonneg (ESU.z y))]) (by positivity)
  have h : 1/2 ≤ r := by linarith only [g,k]
  have d := rad_dir (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h))
  let w : ESU := (y.1,S3.equator ⟨dir x,rad_eq_one.mp d⟩)
  have z : ESU.z w = 0 := S3.z_equator _
  have t : S3.xyz w.2 = dir x := S3.xyz_equator _
  refine ⟨w,z,max_le (by change dist y.1 y.1 ≤ _; simp) ?_,r,h,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (x := y.2.1 - w.2.1) (abs_nonneg _)).mpr
    intro i; cases i using Fin.lastCases with
    | last => change |ESU.z y - ESU.z w| ≤ _; rw [z,sub_zero]
    | cast i =>
      change ‖(x - S3.xyz w.2) i‖ ≤ _
      refine (norm_le_pi_norm ..).trans ((norm_le_rad _).trans ?_)
      rw [t, show x - dir x = (r-1) • dir x by rw [sub_smul,one_smul,rad_smul_dir],
        rad_smul,d,mul_one]
      have hi : r ≤ 1 := le_of_sq_le_sq (by
        rw [one_pow, ← a]; exact le_add_of_nonneg_right (sq_nonneg _)) zero_le_one
      rw [abs_of_nonpos (sub_nonpos.mpr hi)]
      linarith only [g]
  · rw [foot,t, ← WGeo.Ray.vecT_smul_zero,smul_neg,rad_smul_dir]
    rfl

lemma foot_one {w : ESU} (z : ESU.z w = 0) : rad (foot w) = 1 := by
  rw [rad_eq_one,foot,WGeo.Ray.dot_vecT,space_vecT,zero_mul,zero_add,
    neg_dotProduct,dotProduct_neg,neg_neg,← rad_sq]
  simpa [show S3.z w.2 = 0 from z] using S3.sq_xyz_add_sq_z w.2

def tangentize (w : ESU) (n : V 4) := n - (foot w ⬝ᵥ n) • foot w

lemma tangentize_static [EdgeAPI] {w : ESU} (z : ESU.z w = 0) (n : V 4) :
    turnLeg w.2 (tangentize w n) = tangentize w n := by
  have e : tangentize w n = tangent w *ᵥ n := by
    rw [EdgeAPI.tangent_eq z,sub_mulVec,one_mulVec,vecMulVec_mulVec,op_smul_eq_smul]
    rfl
  have h := congrArg transpose (EdgeAPI.tangent_rot z)
  rw [transpose_mul,EdgeAPI.tangent_symm z] at h
  rw [e,turnLeg,mulVec_mulVec,h]

lemma tangentize_near {y : ESU} (k : |ESU.z y| ≤ 1/2) (n : V 4) :
    ∃ w : ESU, ESU.z w = 0 ∧ dist y w ≤ |ESU.z y| ∧
      ‖n - tangentize w n‖ ≤ 2 * |foot y ⬝ᵥ n| := by
  obtain ⟨w,z,d,r,h,e⟩ := to_wall k
  refine ⟨w,z,d,(norm_le_rad _).trans ?_⟩
  rw [tangentize,sub_sub_cancel,rad_smul,foot_one z,← e,smul_dotProduct,smul_eq_mul,abs_mul]
  rw [mul_one,← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [h.trans (le_abs_self r)])

def Parity [TieSym] [StagePt] (L : ESU → Rind) : Prop :=
  ∀ y : ESU, ESU.z y = 0 → ∀ n, jLow (cloth y) (tangentize y n) ⬝ᵥ L y = 0

lemma parity_current [Period] [StagePt] [RawKit] [TieSym] [RayCurrentAPI]
    [ReflectionAPI] [CovarianceAPI] [EdgeAPI] (b : Background pump)
    {v : RawField} (f : Micro.FinSupp v) (m : reflectState .wall v = v) :
    Parity (toFn (projectConn v)) := by
  intro y z n
  have c : turnSolder y.2 (cloth y) = cloth y := by
    have e : (pump y).solder = otherSolder pump y := b.solder_eq [] (by decide) y z
    rw [CovarianceAPI.otherSolder_eq,ReflectionAPI.fixed z] at e
    rw [cloth,bothSolder,ite_eq_left z.ge]
    exact e.symm
  have k := RayCurrentAPI.wall_test y (cloth y) (tangentize y n) f
  simp only [c,tangentize_static z,ReflectionAPI.fixed z,m] at k
  linear_combination k / 2

variable [Request] [Design] [Scene] [Stage] [TieSym]

structure OddFilm (A : Hy ℝ) (L : Hy (ESU → Rind)) : Prop extends Film 1 A L where
  parity : Ev (Parity L)

variable [KitSym] [TieSymOK] [Pencil.API] [StageDuo]

lemma OddFilm.glint {A : Hy ℝ} {L : Hy (ESU → Rind)}
    (k : OddFilm A L) {y : Hy ESU} (small : Ev (|ESU.z y| ≤ 1/2)) {w : Hy (V 3)}
    (g : Lucid (scope y w)) :
    ‖(scope y w).glint (L y)‖ ≲[faint] (|ESU.z y| + |(scope y w).pace|) * A := by
  let v : Hy View := scope y w
  change ‖v.eye ⬝ᵥ L y‖ ≲[faint] (|ESU.z y| + |v.pace|) * A
  have base : ‖v.eye‖ ≲[faint] 1 := glass_eye.price g
  by_cases big : 1 ≲ v.pace
  · exact (toll_dot base (k.price y)).trans (by ugrow [faint.of_bound big])
  obtain ⟨z,t⟩ := ev_exists.mp (small.mono fun h => tangentize_near h v.n)
  have r : Ev (‖v.n - tangentize z v.n‖ ≤ 2 * |v.pace|) := t.mono (·.2.2)
  have near : Ultra.Near (𝓝 0) (v.n - tangentize z v.n) := by
    rw [near_nhds_iff]
    simp only [dist_zero_right]
    ugrow [r,big]
  obtain ⟨u,p,sh⟩ := g.shadow
  have nn : Ultra.Near (𝓝 u.n) v.n := glass_n.shadow p sh

  let i : Hy Rind := jLow (cloth z) (tangentize z v.n)
  have d : dist y z ≲[faint] ESU.z y := by
    ugrow [t.mono (·.2.1), show Ev (0 ≤ dist y z) from .of_forall dist_nonneg]
  have b : ‖v.eye - i‖ ≲[faint] |ESU.z y| + |v.pace| := by
    have a : Ultra.Near (𝓝 u.n) (tangentize z v.n) := by simpa using nn.sub near
    have cd := eye_cd (e := 1) (n := u.n) (by simpa [View.g,p.id] using p.transverse)
    refine (near_lip ((cloth_near y).prodMk nn) ((cloth_near z).prodMk a) cd cd).trans ?_
    exact Budget.Bound.max ((cloth_lip y z).trans (by ugrow [d])) (by ugrow [r])
  have e : Ev (‖v.eye ⬝ᵥ L y‖ = ‖(v.eye ⬝ᵥ (L y - L z)) + ((v.eye-i) ⬝ᵥ L z)‖) := by
    filter_upwards [k.parity,t] with _ h t
    have : i ⬝ᵥ L z = 0 := h _ t.1 _
    rw [dotProduct_sub,sub_dotProduct,this,sub_zero,sub_add_cancel]
  exact (Budget.Bound.of_ev_eq e).trans (.norm_add
    ((toll_dot base (k.lip y z)).trans (by ugrow [d])) (toll_dot b (k.price z)))

end

/-! ## Flux estimate on the cylinder -/

section

def mantle (h : ℝ) := arcPot h ∘ ESU.z

lemma mantle_cd (h : ℝ) : Cm ESU 1 (mantle h) :=
  ESU.cm_z.postcomp (contDiff_const.mul (contDiff_id.div_const h).arctan)

lemma mantle_step {h : ℝ} (p : 0 < h) (i y) :
    Ederiv i (mantle h) y = foot y i * bell h (ESU.z y) := by
  have a := (arcPot_deriv p.ne' (ESU.z y)).hasFDerivAt
  rw [Ederiv,mantle,Function.comp_def,frD_postcomp _ ESU.cm_z.cmAt a.differentiableAt,
    a.fderiv,← Ederiv,Ederiv_z]
  simp [foot]

def swell (f : ESU → ℂ) (y : ESU) := ‖f y‖ ^ 2
lemma swell_cd {f : ESU → ℂ} (k : Cm ESU 1 f) : Cm ESU 1 (swell f) :=
  k.postcomp (contDiff_id.norm_sq ℝ)

lemma swell_step {f : ESU → ℂ} (k : Cm ESU 1 f) (i y) :
    Ederiv i (swell f) y = 2 * inner ℝ (f y) (Ederiv i f y) := by
  have d := (hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt
  unfold swell
  rw [Ederiv,frD_postcomp _ k.cmAt d.differentiableAt,d.fderiv]
  simp [Ederiv, mul_add]

abbrev Field := Fin 4 → ESU → ℝ

def rush (a : Field) (y : ESU) := ∑ i, Ederiv i (a i) y

def wind (a : Field) (f : ESU → ℂ) (y : ESU) := ∑ i, a i y • Ederiv i f y

def current (h : ℝ) (a : Field) (f : ESU → ℂ) : Field :=
  fun i y => mantle h y * a i y * swell f y

def rise (a : Field) (y : ESU) := ∑ i, foot y i * a i y

def dividend (h : ℝ) (a : Field) (f : ESU → ℂ) (y : ESU) :=
  rise a y * bell h (ESU.z y) * ‖f y‖ ^ 2

lemma dividend_eq {h : ℝ} (p : 0 < h) {a : Field} (s : ∀ i, Cm ESU 1 (a i))
    {f : ESU → ℂ} (k : Cm ESU 1 f) (y : ESU) :
    rush (current h a f) y = dividend h a f y +
      mantle h y * (rush a y * ‖f y‖^2 + 2 * inner ℝ (f y) (wind a f y)) := by
  unfold rush dividend rise wind current
  simp only [Finset.sum_mul, inner_sum, real_inner_smul_right,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have v := mantle_cd h
  rw [Ederiv,frD_mul _ (v.mul (s i)).cmAt (swell_cd k).cmAt,
    frD_mul _ v.cmAt (s i).cmAt]
  simp only [← Ederiv.eq_def, swell_step k,mantle_step p]
  rw [swell]
  ring

lemma dividend_cont (h : ℝ) {a : Field} (s : ∀ i, Cm ESU 1 (a i))
    {f : ESU → ℂ} (k : Cm ESU 1 f) : Continuous (dividend h a f) := by
  have d (i : Fin 4) : Continuous (fun y => foot y i) :=
    continuous_iff_continuousAt.mpr fun y => by
      rw [show (fun y => foot y i) = Ederiv i ESU.z from funext fun y => (Ederiv_z ..).symm]
      exact (ESU.cm_z y).continuousAt_frD ESU.isDFrame i
  unfold dividend rise
  refine ((continuous_finsetSum _ (fun i _ => (d i).mul (s i).continuous)).mul ?_).mul
    (k.continuous.norm.pow _)
  exact continuous_const.div
    (continuous_const.add ((z_cont.div_const _).pow 2)) (fun _ => by positivity)

variable [Period]

lemma rush_int {a : Field} (p : Per (a 0)) (s : ∀ i, Cm ESU 1 (a i)) :
    Integrable (rush a) cylVol ∧ ∫ y, rush a y ∂cylVol = 0 := by
  have e : cylVol = slabVol (Set.Icc 0 Period.len) := by
    rw [cylVol,timeVol, Measure.restrict_congr_set Ioc_ae_eq_Icc,SlabLaw.slabVol_eq_prod]
  rw [e]
  unfold rush
  constructor
  · exact integrable_finsetSum _ fun i _ =>
      integrableOn_Ederiv (SlabLaw.compact_slab isCompact_Icc) (fun y _ => s i y) i
  · rw [integral_Ediv_slab Period.len_pos.le (fun i y _ => s i y)]
    exact sub_eq_zero.mpr (integral_congr_ae (.of_forall fun q => by
      simpa [ESU.shift] using p (0,q)))

end

section
variable [Request] [Design] [Scene]

/-- Nonnegative tested against a divergence. -/
lemma payout {a : Hy Field} (s : Ev (∀ i, Cm ESU 1 (a i))) (p : Ev (Per (a 0)))
    {g : Hy (ESU → ℝ)} (n : Ev (∀ y, 0 ≤ g y)) (j : Ev (Integrable g cylVol)) {d : Hy ℝ}
    (h : Major cylVol fun y z => g y - rush a y ≲[faint] d * z^2) :
    Major cylVol fun y z => g y ≲[faint] d * z^2 := by
  have t : ∫ y, (g y - rush a y) ∂cylVol ≲[faint] d := by
    apply GBound.lintegral_real
    apply gbound_major_one.mpr
    majorize [h] with y z k
    ugrow [k]
  have u : g ≲g[faint,L1 cylVol] d := by
    apply GBound.lof_integral (j.mono (·.norm))
    refine (Budget.Bound.of_ev_eq ?_).trans t
    filter_upwards [n,s,p,j] with _ n s p j
    obtain ⟨v,w⟩ := rush_int p s
    simp only [Real.norm_of_nonneg (n _),integral_sub j v,w,sub_zero]
  majorize [gbound_major_one.mp u] with y z k
  ugrow [k]

lemma pay_dividend [BaseAPI] {a : Hy Field} (s : Ev (∀ i, Cm ESU 1 (a i))) (p : Ev (Per (a 0)))
    (r : Ev (∀ y, 0 ≤ rise a y)) {D : Hy ℝ} (t : ∀ y : Hy ESU, rush a y ≲[faint] D)
    {f : Signal} (c : Ev (Cm ESU 1 f)) (per : Ev (Per f))
    (k : Echo faint f 1) (m : Echo faint (wind a f) D) {h : Hy ℝ} (pos : Ev (0 < h)) :
    Major cylVol fun y z => dividend h a f y ≲[faint] h*D*z^2 := by
  apply payout (a := current h a f)
  · exact filter_all _ => fun i => ((mantle_cd _).mul ((¡s) i)).mul (swell_cd ¡c)
  · filter_upwards [p,per] with _ p q y
    unfold current swell
    rw [p,q]
    rfl
  · exact r.mono fun n y => mul_nonneg (mul_nonneg (n _) (bell_pos ..).le) (sq_nonneg _)
  · exact filter_all _ => memLp_one_iff_integrable.mp
      (memLp_cylVol (dividend_cont _ ¡s ¡c))
  · majorize [gbound_major_two.mp k,gbound_major_two.mp m] with y z v w
    have x := (show Ev (rush (current h a f) y = _) from
      filter_all _ => dividend_eq ¡pos ¡s ¡c y)
    have u : Ev (|inner ℝ (f y) (wind a f y)| ≤ ‖f y‖ * ‖wind a f y‖) :=
      .of_forall (abs_real_inner_le_norm ..)
    have j : mantle h y ≲[faint] h := pot_price ..
    have e : Ev (dividend h a f y - rush (current h a f) y =
        -(mantle h y * (rush a y * ‖f y‖^2 + 2 * inner ℝ (f y) (wind a f y)))) :=
      filter_all _ => by rw [¡x, sub_add_eq_sub_sub,sub_self,zero_sub]
    ugrow [t y,e,v,w,u,j]

end

/-! ## The wall stencil -/

section
variable [Period]

def shallow : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def paint (c : ESU) (ε : ℝ) (y : ESU) :=
  awning.wash c 1 y * shallow (ε⁻¹ • ESU.z y)

def sticker (c : ESU) (ε : ℝ) (y : ESU) : ℂ := paint c ε y

variable {c y : ESU} {ε : ℝ}

lemma paint_per (c ε) : Per (paint c ε) := by
  intro y; unfold paint Ring.wash
  rw [aim_per]
  rfl

lemma paint_nonneg (c ε y) : 0 ≤ paint c ε y :=
  mul_nonneg (awning.nonneg ..) shallow.nonneg

lemma paint_one (p : 0 < ε) (z : |ESU.z y| ≤ ε) (h : cdist y c ≤ 0.0002) :
    paint c ε y = 1 := by
  rw [paint, awning.wash_one zero_lt_one (by simpa using h.trans awning.inner), one_mul]
  refine shallow.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos p, inv_mul_le_iff₀ p]
  simpa [shallow] using z

lemma paint_arc (h : paint c ε y ≠ 0) : arc y.1 c.1 ≤ 0.001 * 1 :=
  (le_max_left ..).trans (awning.wash_site zero_lt_one (left_ne_zero_of_mul h)).le

lemma paint_z (p : 0 < ε) (h : paint c ε y ≠ 0) : |ESU.z y| ≤ 2 * ε := by
  by_contra! t
  apply right_ne_zero_of_mul h
  apply shallow.zero_of_le_dist
  simpa [norm_smul,abs_of_pos p, shallow,le_inv_mul_iff₀ p,mul_comm ε] using t.le

def stencil [StagePt] (c : ESU) (ε : ℝ) : Field := fun i y => paint c ε y * upright y i

lemma stencil_rise [StagePt] (c ε y) :
    rise (stencil c ε) y = paint c ε y * (foot y ⬝ᵥ upright y) := by
  simp [rise,stencil,dotProduct,Finset.mul_sum,mul_left_comm (paint c ε y)]

lemma stencil_wind [StagePt] (c ε) (f : ESU → ℂ) :
    wind (stencil c ε) f = spur (sticker c ε) upright f := by
  funext y
  simp [wind,stencil,spur,sticker,Finset.mul_sum,Complex.real_smul,mul_assoc]

end

section
variable [Request] [Design] [Scene] {ε : Hy ℝ}

structure Layer (ε : Hy ℝ) : Prop where
  pos : Ev (0 < ε)
  small : ε ≺[faint] 1

namespace Layer

lemma bound (l : Layer ε) : ε ≲[faint] 1 := by ugrow [l.small]

lemma top (l : Layer ε) : Ev (ε ≤ 1) := by ugrow [l.small]

lemma wall (l : Layer ε) {y : Hy ESU} (z : ESU.z y ≲[faint] ε) :
    Ev (|ESU.z y| ≤ 1/2) := by ugrow [z,l.small]

lemma on (l : Layer ε) {c y : Hy ESU} (k : Ev (paint c ε y ≠ 0)) :
    ESU.z y ≲[faint] ε := by
  have h : Ev (|ESU.z y| ≤ 2 * ε) := filter_all _ => paint_z ¡l.pos ¡k
  ugrow [h]

lemma sticker_on (l : Layer ε) {c y : Hy ESU} (k : Ev (sticker c ε y ≠ 0)) :
    ESU.z y ≲[faint] ε :=
  l.on (c := c) (by simpa [sticker] using k)

lemma ink (l : Layer ε) (c y : Hy ESU) : Ink faint ε 1 1 (paint c ε) y := by
  have h := awning.ink (.of_forall zero_lt_one) (.of_forall le_rfl) c y
  have d : Ink faint 1 ∞ 1 ESU.z y := ink_spatial S3.cm_z _
  have w := ink_glyph shallow.contDiff
    (B := shallow.rOut) (fun _ e => shallow.zero_of_le_dist (by simpa using e))
    (.of_forall ESU.cm_z.cmAt)
    (fun i => by simpa using (d.deriv i (m := 0) (by simp)).val) l.pos
  exact (((h.lesser (by simp)).scale l.pos l.bound).smul w).trans (by ugrow [])

lemma film_one (l : Layer ε) {m : Hy (ESU → ℝ)} (p : Ev (Per m))
    (h : ∀ y, Ink faint ε 1 1 m y) :
    Film 1 (1/ε) (fun y => (m y : ℂ)) := by
  have v := film (filter_all _ => fun y => congrArg Complex.ofReal ((¡p) y))
    (fun y => (h y).clm Complex.ofRealCLM)
  exact ⟨v.per,v.cont,fun y => (v.price y).trans (by ugrow [l.pos,l.bound]),
    fun y z => (v.lip y z).trans (by ugrow [])⟩

lemma sticker_film (l : Layer ε) (c : Hy ESU) : Film 1 (1/ε) (sticker c ε) :=
  l.film_one (.of_forall (paint_per _ _)) (l.ink c)

lemma sticker_price (l : Layer ε) (c y : Hy ESU) : ‖sticker c ε y‖ ≲[faint] 1 := by
  simpa [sticker] using (l.ink c y).val

variable [Stage] [StageDuo]

lemma stencil_ink (l : Layer ε) (c : Hy ESU) (i : Fin 4) (y : Hy ESU) :
    Ink faint ε 1 1 (stencil c ε i) y :=
  ((l.ink c y).smul
    ((((upright_ink y).lesser one_two).scale l.pos l.bound).clm
      (ContinuousLinearMap.proj i))).trans (by ugrow [])

lemma rise_nonneg (l : Layer ε) (c : Hy ESU) : Ev (∀ y, 0 ≤ rise (stencil c ε) y) := by
  apply ev_forall.mpr
  intro y
  simp only [stencil_rise]
  by_cases k : Ev (paint c ε y ≠ 0)
  · exact (upright_height (l.wall (l.on k))).mono fun h =>
      mul_nonneg (paint_nonneg ..) (by linarith)
  · exact filter_all _ => by rw [not_ne_iff.mp ¡(ev_not.mpr k),zero_mul]

lemma rise_lo (l : Layer ε) {c y : Hy ESU} (k : Ev (paint c ε y = 1)) :
    1 ≲[faint] rise (stencil c ε) y := by
  simp only [stencil_rise]
  ugrow [k,upright_height (l.wall (l.on (k.mono (fun h => h ▸ one_ne_zero))))]

omit [StageDuo] in
lemma stencil_per [StageOK] (c : Hy ESU) (i : Fin 4) :
    Ev (Per (stencil c ε i)) :=
  upright_per.mono fun p y => by rw [stencil,stencil,paint_per,p y]

lemma stencil_film [StageOK] (l : Layer ε) (c : Hy ESU) (i : Fin 4) :
    Film 1 (1/ε) (fun y => sticker c ε y * upright y i) := by
  simpa [stencil,sticker] using l.film_one (stencil_per c i) (l.stencil_ink c i)

lemma rush_low (l : Layer ε) (c y : Hy ESU) :
    rush (stencil c ε) y ≲[faint] 1/ε :=
  softer fun i => by
    ugrow [((l.stencil_ink c i y).deriv i (m := 0) (by simp)).val]

end Layer

lemma sticker_window (c : Hy ESU) (f : Signal) :
    Windowed 1 c.1 (sticker c ε * f) :=
  .of_forall fun y h => paint_arc (ε := ε) (by simpa [sticker] using left_ne_zero_of_mul h)

end
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## The thin layer estimate -/

variable [Request] [Design] [Scene]

def shave (p ε : ℝ) := 1 / (√(√ε) * p)

def saving (ε : ℝ) := √(√(√ε))

structure Sharp (ε p : Hy ℝ) : Prop extends Layer ε where
  posP : Ev (0 < p)
  high : 1/ε^20 ≲[faint] p

variable {ε p : Hy ℝ}

lemma Sharp.shallow (s : Sharp ε p) : Ev (0 < shave p ε ∧ shave p ε ≤ ε) := by
  unfold shave
  ugrow [s.pos,s.small,s.posP,s.high]

section
variable [Stage] [StageDuo] [StageOK] [BaseAPI] {c : Hy ESU} {f : Signal}

lemma Sharp.thin (s : Sharp ε p) (h : Ev (Cm ESU 1 f)) (per : Ev (Per f)) (k : Echo faint f 1)
    (w : Echo faint (Edge.spur (sticker c ε) upright f) (p * √ε)) :
    Major cylVol fun y z =>
      Ev (paint c ε y = 1) → ESU.z y ≲[faint] shave p ε →
      ‖f y‖ ≲[faint] saving ε * z := by
  have l := s.toLayer
  have g : Ev (∀ i, Cm ESU 1 (stencil c ε i)) :=
    eventually_all.mpr fun i => ev_forall.mpr fun y => (l.stencil_ink c i y).cm
  have m : Echo faint (wind (stencil c ε) f) (p * √ε) := by simpa [stencil_wind]
  have t : 1/ε ≲[faint] p * √ε := by ugrow [s.high,s.pos,l.bound]
  have d := pay_dividend g (Layer.stencil_per c _) (l.rise_nonneg c)
    (fun y => (l.rush_low c y).trans t) h per k m (s.shallow.mono (·.1))
  majorize [d] with y z v
  intro on strip
  have e : shave p ε * (p * √ε) ≲[faint] saving ε ^2 := by
    unfold shave saving
    ugrow [s.pos]
  unfold dividend at v
  ugrow [e,v,l.rise_lo on,bell_lower _ _ strip]
end

section
variable [Stage] [StageDuo] [StageOK] [RakeData] [LabelAPI] [Trails] [RakeBasic]
  [BaseAPI] [TimeAPI] [DemodAPI] [RakePositive] [Kit] [AlphaAPI]

lemma Track.on_wall {c : Hy ESU} {a : Post p 1 c.1} {f : Signal} {x : Hy RunField}
    (k : Track p 1 c.1 f a) (w : Sharp ε p) (hx : Modest x)
    (low : ∀ s (j : HLetter p 1 c.1) (t : Hy ℝ), Ev (t ∈ dTime 1 c.1) →
      ‖a t s j‖ ≲[faint] ‖payload p 1 c.1 x t s j‖) :
    Echo faint (Edge.spur (sticker c ε) upright f) (p * √ε) := by
  have l := w.toLayer
  have gap : (1/ε * p)^2 * √(1/p) ≲[faint] (p * √ε)^2 := by
    ugrow [w.high,w.pos,w.posP,l.bound]
  refine ((k.spur (l.stencil_film c)).echo_iff
    (sticker_window c (fun y => ∑ i, upright y i • Ederiv i f y)) gap).mpr ?_
  have sc := k.voice.scale
  apply air_raw hx sc
  intro s j
  majorize [tip_cross w.pos l.top sc s j,dTime_major 1 c.1] with t z b ht
  simp only [Pi.mul_apply,norm_mul]
  change ‖sticker c ε (trail s j t)‖ * _ * _ ≲[faint] _
  by_cases u : Ev (sticker c ε (trail s j t) ≠ 0)
  · ugrow [b.2 (l.sticker_on u),tip_spur sc s j ht,low s j t ht,
      l.sticker_price c (trail s j t)]
  · have e := (ev_not.mpr u).mono fun k => norm_eq_zero.mpr (not_ne_iff.mp k)
    ugrow [e]

end
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

section
variable [Request] [Design] [Moment] [KitPt] [RawKit]

def crest (p : ℝ) (x : RunField) : CField Ix.Phase :=
  (√p)⁻¹ • projectPhase (band p x)

def spray (p : ℝ) (x : RunField) : ESU → Petal :=
  (√p)⁻¹ • coat p x

lemma crest_spray (p : ℝ) (x : RunField) :
    toFn (crest p x) = spray p x :=
  LinearMap.map_smul_of_tower _ _ _

end

variable [Request] [Design] [Scene] [Kit] [KitSym] [RawKit] [Stage] [RakeData]

/-- Upper frequency input to the wall argument. -/
structure Peak (ε p Q : Hy ℝ) (x : Hy RunField) : Prop
    extends Manifest p Q x, Sharp ε p where
  capped : Ev (p ≤ Q)

namespace Peak

variable {ε p Q : Hy ℝ} {x : Hy RunField}

lemma scale (k : Peak ε p Q x) : RakeScale p 1 :=
  ⟨k.posP,.of_forall zero_lt_one,.of_forall le_rfl,
    by ugrow [k.pos,k.small,k.high],k.poly⟩

lemma echo (k : Peak ε p Q x) : spray p x ≲g[faint,L2 cylVol] 1 := by
  apply gbound_major_two.mpr
  majorize [gbound_major_two.mp k.phase.price] with y z h
  simp only [spray,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  ugrow [h]

lemma meas (k : Peak ε p Q x) : Scribed (spray p x) :=
  k.phase.meas.mono fun h => h.const_smul _

lemma fly [ExposeAPI] [DemodAPI] (k : Peak ε p Q x) (u : Hy ℝ) :
    Demod p 1 u 1 (crest p x) (flyer p 1 u (phaseSym p) x) :=
  (k.phase_chosen k.capped).fly k.toPermit k.scale u

variable [StageDuo] [StageOK] [LabelAPI] [Trails] [RakeBasic] [KitSymOK]
  [TieSym] [Pencil.API] [Light] [DemodAPI] [BaseAPI] [TimeAPI] [RakePositive] [AlphaAPI]

lemma thin (k : Peak ε p Q x) (c : Hy ESU) :
    Major cylVol fun y z =>
      Ev (paint c ε y = 1) → ESU.z y ≲[faint] shave p ε →
      ‖spray p x y‖ ≲[faint] saving ε * z := by
  have row (i : Ix.Phase) : Major cylVol fun y z =>
      Ev (paint c ε y = 1) → ESU.z y ≲[faint] shave p ε →
      ‖spray p x y i‖ ≲[faint] saving ε * z := by
    have s := k.phase.stay i
    have w := k.phase.track k.capped k.scale i c.1
    refine k.toSharp.thin ((s.tone k.capped).cm.mono fun h => h.of_le (by simp))
      s.per_thin (k.echo.lle (.of_forall fun y => norm_le_pi_norm (spray p x y) i))
      (w.on_wall k.toSharp k.toModest ?_)
    intro a j t ht
    exact peek ((tip_along k.scale a j t).foam_price k.posP (freq_rad k.scale ht a j).1 _) i
  majorize [Major.all row] with y z h
  exact fun a b => price_pi (fun i => h i a b)
end Peak
end

section

open Filter Topology Ultra Gauge RM Years Action Front Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## Demodulating the post-commutator term

Let `M` be the matrix of the trilinear form, with the low
(parity) slot inserted. Let `T` be the adjoint forecast
at the largest frequency p. Let `F` be a phase at high
frequency q ≤ p. Then `T (bar (M F))` is small in L² on the
wall stencil. This uses both null cancellation and wall parity
on the moving frame at q.
-/

lemma plaque_sub (c d : Tablet) (x y : Rind) :
    plaque c x - plaque d y = plaque c (x-y) + plaque (c-d) y := by
  ext
  simp only [plaque, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Pi.sub_apply,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def mold [StagePt] (L : ESU → Rind) (y : ESU) :=
  plaque (fieldCell y) (L y)

attribute [local irreducible] fieldCell

lemma plaque_cont : Continuous fun z : Tablet × Rind => plaque z.1 z.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [plaque,Matrix.of_apply]
  fun_prop

section
variable [Request] [Design] [Scene] [Stage] [TieSym] [StageDuo] [StageOK] [Pencil.API]
  {A : Hy ℝ} {L : Hy (ESU → Rind)}

lemma OddFilm.mold_ok (w : OddFilm A L) : Film 1 A (mold L) where
  per := filter_all _ => fun y =>
    congrArg₂ plaque ((¡fieldCell_per) y) ((¡w.per) y)
  cont := filter_all _ => plaque_cont.comp ((¡porcelain).prodMk ¡w.cont)
  price y := (plaque_price (fieldCell_price y) (w.price y)).trans (by ugrow [])
  lip y z := by
    simp only [mold,plaque_sub]
    have d := ink_lip (b := faint) (fun y => (fieldCell_ink y).lesser one_two) y z
    exact .norm_add ((plaque_price (fieldCell_price y) (w.lip y z)).trans (by ugrow []))
      ((plaque_price d (w.price z)).trans (by ugrow []))

end

attribute [local irreducible] punch

section
variable [StagePt] [KitSym]

/-- Principal symbol of the adjoint forecast. -/
def returnSym (p : ℝ) : FSym Ix.Phase WaveIx :=
  fun y ζ => (route p (phaseSym p) y ζ)ᴴ

def reverb (L : ESU → Rind) (p q : ℝ) (y : ESU) (ζ : V 4) (m : Seed) : Seed :=
  returnSym p y (-ζ) *ᵥ star (mold L y *ᵥ foam q y ζ m)

open Matrix in
lemma reverb_eq (L p q y ζ m) (i : WaveIx) :
    reverb L p q y ζ m i = star (punch (fieldCell y) (L y)
      (foam p y (-ζ) (Pi.single i 1)) (foam q y ζ m)) := by
  rw [reverb,mold,returnSym,punch]
  simp only [foam,mulVec_single_one]
  exact (show ∀ (a : Matrix Ix.Phase WaveIx ℂ) (b : Petal),
    (aᴴ *ᵥ star b) i = star (a.col i ⬝ᵥ b) by simp [mulVec,dotProduct]) _ _
end
section
variable [Request] [Design] [Scene] [Stage] [KitSym] [KitSymOK] [TieSym] [TieSymOK]
  [Light] [Pencil.API]
  {p q ρ : Hy ℝ} {y : Hy ESU} {w : Hy (V 3)} {ζ : Hy (V 4)}

omit [Request] [Design] [Scene] [TieSymOK] [Pencil.API] in
lemma Along.projected (h : Along ρ y w ζ) (p : Hy ℝ) (m : Hy Seed) (s) :
    Ev (foam p y ζ m = Edge.projected (scope y w) s (sea p y ζ m)) :=
  (h.shines p m).mono fun k => sub_eq_zero.mp (k.flaw s)

lemma Along.reverb_low (h : Along ρ y w ζ)
    (pp : Ev (0 < p)) (pq : Ev (0 < q))
    (sp : ρ ≲[faint] p) (sq : ρ ≲[faint] q) (L : Hy (ESU → Rind)) (m : Hy Seed) (i : WaveIx) :
    ‖reverb L p q y ζ m i‖ ≲[faint] ‖(scope y w).glint (L y)‖ * ‖m‖ := by
  let e : Seed := Pi.single i 1
  have r := h.lucid.null ((h.neg.sea_price pp sp e).trans (.const _)) (h.sea_price pq sq m) (L y)
  simp only [mul_one,scope_cell] at r
  refine (Budget.Bound.of_ev_eq ?_).trans r
  filter_upwards [h.projected q m .pos,h.neg.projected p e .neg] with _ v u
  rw [reverb_eq,norm_star,v,u]
end

section
variable [Request] [Design] [Moment] [StagePt] [RawKit] [KitPt]

/-- Second input, preparing to read a bilinear product as a
sesquilinear pairing with its conjugate. -/
def mirrorFog (L : ESU → Rind) (q : ℝ) (x : RunField) : CField Ix.Phase :=
  barOp (matrixOp (mold L) (crest q x))

end

section
variable [StagePt] [Period] [RakePt] [KitSym]
def mist (L : ESU → Rind) (q u : ℝ) (x : RunField) : Mail q 1 u Ix.Phase :=
  fun t s j => star
    (mold L (trail (-s) j t) *ᵥ flyer q 1 u (phaseSym q) x t (-s) j)

def echoMail (L : ESU → Rind) (p q u : ℝ) (x : RunField) : Mail q 1 u WaveIx :=
  carry (returnSym p) (mist L q u x)

omit [Period] [KitSym] in
lemma twin_trail (q u) (k : GoodLabels q 1 u (rake q 1 u)) (t s) (j : Letter q 1 u) :
    (rake q 1 u).site t (-s) j = trail s j t :=
  Prod.ext rfl (k.pos_neg ..)

lemma echoMail_neg (L p q u x) (k : GoodLabels q 1 u (rake q 1 u)) (t s j) :
    echoMail L p q u x t (-s) j =
      reverb L p q (trail s j t) (tipCov s j t) (payload q 1 u x t s j) := by
  rw [echoMail,carry,twin_trail _ _ k,k.cov_neg,mist,show - - s = s by cases s <;> rfl]
  rfl
end

section
variable [Request] [Design] [Scene] [RakeData]
  {p q R u ε Q A : Hy ℝ} {c : Hy ESU}

lemma reverse_air {a : Post q R u} (h : Air (fun t s j => a t (-s) j) A) :
    Air a A := by
  intro s; cases s
  · exact h .neg
  · exact h .pos

variable [Stage] [KitSym] [Kit] [RawKit] [TieSym] [StageDuo] [Pencil.API]
  {x : Hy RunField} {L : Hy (ESU → Rind)}
attribute [local irreducible] reverb echoMail
lemma airborne [KitSymOK] [TieSymOK] [Light] [LabelAPI] [RakeBasic] [Trails] [AlphaAPI]
    (w : OddFilm A L) (k : Peak ε q Q x)
    (p₁ : Ev (1 ≤ p)) (ln : q ≲[faint] p) (i : WaveIx) :
    Air (pickup (sticker c ε) * (fun t s j => echoMail L p q c.1 x t s j i))
      (A * √ε) := by
  refine reverse_air (air_raw k.toModest k.scale ?_)
  intro s j
  have l := k.toLayer
  majorize [dTime_major 1 c.1, tip_cross k.pos l.top k.scale s j] with t z ht b
  simp only [Pi.mul_apply,norm_mul]
  let m : Hy Seed := payload q 1 c.1 x t s j
  have d := tip_along k.scale s j t
  have r := (freq_rad k.scale ht s j (b := faint)).1
  have value := d.reverb_low (p₁.mono (lt_of_lt_of_le zero_lt_one)) k.posP
    (r.trans ln) r L m i
  refine (Budget.Bound.of_ev_eq (y := ‖sticker c ε (trail s j t)‖ *
    ‖reverb L p q (trail s j t) (tipCov s j t) m i‖) ?_).trans ?_
  · filter_upwards [LabelAPI.labels k.scale c.1] with _ ok
    rw [echoMail_neg _ _ _ _ _ ok,pickup,twin_trail _ _ ok]
  · by_cases a : Ev (sticker c ε (trail s j t) ≠ 0)
    · have g := l.sticker_on a
      have cost := w.glint (l.wall g) d.lucid
      have turn : (scope (trail s j t) (face s j t)).pace ≲[faint] √ε * z := b.2 g
      change _ ≲[faint] A * √ε * z * ‖m‖
      ugrow [k.pos,l.bound,value,g,b.1,turn,cost,l.sticker_price c (trail s j t)]
    · ugrow [(ev_not.mpr a).mono fun k => norm_eq_zero.mpr (not_ne_iff.mp k)]

end

variable [Request] [Design] [Scene] [Stage] [KitSym]

abbrev Recoil (p : Hy ℝ) (T : Hy (COp Ix.Phase WaveIx)) :=
  Snap .cyl faint 1 p 1 128 1 T (expand p (returnSym p))

/-- The second factor is cheap after applying **any** return
operator (at sufficient frequency), localized at the stencil.
As a result the sharp-side argument can commute a sharper cutoff
through this operator. -/
structure Afterimage (ε q A : Hy ℝ) (L : Hy (ESU → Rind))
    (F : Hy (ESU → Petal)) (B : Hy (CField Ix.Phase)) : Prop where
  see : Ev (∀ y, toFn B y = star (mold L y *ᵥ F y))
  lit : Ev (Lit B)
  price : toFn B ≲g[faint,L2 cylVol] A
  dew {p : Hy ℝ} {T : Hy (COp Ix.Phase WaveIx)}
      (r : Recoil p T) (lo : Ev (1 ≤ p)) (ln : q ≲[faint] p) (c : Hy ESU) :
    Ev (Lit (T B)) ∧
    (fun y => sticker c ε y • toFn (T B) y) ≲g[faint,L2 cylVol] (A * √ε)

variable [RakeData] [Kit] [RawKit] [TieSym] [StageDuo] [StageOK] [Pencil.API]
  [DemodAPI] [ExposeAPI] {q ε Q A : Hy ℝ} {x : Hy RunField} {L : Hy (ESU → Rind)}

lemma Peak.fog (k : Peak ε q Q x) (w : OddFilm A L) (u : Hy ℝ) :
    Demod q 1 u A (mirrorFog L q x) (mist L q u x) :=
  (((k.fly u).multiplier w.mold_ok.patch).mono (by ugrow [])).bar

lemma Peak.reflect (k : Peak ε q Q x) (w : OddFilm A L) (u : Hy ℝ)
    {p : Hy ℝ} {T : Hy (COp Ix.Phase WaveIx)} (r : Recoil p T) (lo : Ev (1 ≤ p))
    (ln : q ≲[faint] p) :
    Demod q 1 u A (T (mirrorFog L q x)) (echoMail L p q u x) := by
  have d := (k.fog w u).snap r (.of_forall zero_le_one) lo (.of_forall le_rfl) (by ugrow [lo]) ln
  refine (d.mono (by ugrow [])).congr (.of_forall rfl) ?_
  filter_upwards [lo] with _ i
  have h : p ≠ 0 := (zero_lt_one.trans_le i).ne'
  simp only [expand, smul_inv_smul₀ h]
  exact fun _ _ => rfl

variable [BaseAPI]

lemma Peak.see_fog (k : Peak ε q Q x) (w : OddFilm A L) :
    Ev (∀ y, toFn (mirrorFog L q x) y = star (mold L y *ᵥ spray q x y)) := by
  have f := k.fly 0
  filter_upwards [f.lit,(f.multiplier w.mold_ok.patch).lit,w.mold_ok.per,w.mold_ok.cont]
    with _ l v p c y
  rw [mirrorFog,toFn_barOp v.fits,seeMul l p c,crest_spray]

attribute [local irreducible] mirrorFog echoMail

lemma Peak.afterimage [KitSymOK] [TieSymOK] [Light] [LabelAPI] [RakeBasic] [Trails]
    [AlphaAPI] [TimeAPI] [RakePositive]
    (k : Peak ε q Q x) (w : OddFilm A L) :
    Afterimage ε q A L (spray q x) (mirrorFog L q x) where
  see := k.see_fog w
  lit := (k.fog w 0).lit
  price := by
    apply gbound_major_two.mpr
    majorize [gbound_major_two.mp k.echo] with y t j
    refine Budget.Bound.trans (.of_ev_eq ((k.see_fog w).mono fun e =>
      (congrArg (‖·‖) (e y)).trans (norm_star _))) ?_
    exact (toll (w.mold_ok.price y) j).trans (by ugrow [])
  dew r lo ln c := by
    have d := k.reflect w c.1 r lo ln
    refine ⟨d.lit,echo_row (fun i => ?_)⟩
    have gap : (1/ε * A)^2 * √(1/q) ≲[faint] (A * √ε)^2 := by
      ugrow [k.pos,k.toLayer.bound,k.posP,k.high]
    exact (((speak_coord d i).mul (k.toLayer.sticker_film c)).echo_iff
      (sticker_window _ _) gap).mpr (airborne w k lo ln i)

end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

sb_fix_matrix

/-! ## Forecasting the first slot -/

variable [Request] [Design] [Scene]

open scoped Years.TimePrice

lemma duration [Sparse] : timeVol.real Set.univ ≲[faint] 1 := by
  simp only [timeVol,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  have k [UIdx] := ENNReal.toReal_ofReal Yperiod_pos.le
  simp only [len_eq,k]
  have k : M⁻¹ ≲[faint] 1 := by
    have huge : Huge 0 m⁻¹ := by
      intro x hx
      obtain ⟨c,hc⟩ := std_zero_iff.mp hx
      price [hc]
    refine huge.bound_subpow_iff.mpr fun r hr hp => ?_
    obtain ⟨c,hc⟩ := std_zero_iff.mp hr
    price [hc,hp]
  price [Yperiod_bounds,k]

lemma volume_cost [Sparse] : cylVol.real Set.univ ≲[faint] 1 := by
  have k [UIdx] : cylVol.real Set.univ = timeVol.real Set.univ * area3.real Set.univ := by
    simp only [cylVol,measureReal_def]
    rw [← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  simp only [k]
  ugrow [duration]

lemma hear [Sparse] {E : Type} [NormedAddCommGroup E] {a : Hy ℝ} {f : Hy (ESU → E)}
    (h : ∀ y : Hy ESU, ‖f y‖ ≲[faint] a) : f ≲g[faint,L2 cylVol] a := by
  refine (GBound.lbound (.of_forall inferInstance) h).trans ?_
  change (_ * √_) ≲[faint] _
  ugrow [volume_cost]

lemma listen [Sparse] [TimeAPI] {I : Type} [Fintype I] {x : Hy (CField I)}
    (k : Ev (Fits 1 x)) (h : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[faint] 1) :
    OBall faint 1 x 1 := by
  have a : (fun t => wnorm 1 (atTime x t)^2) ≲g[faint,L1 timeVol] 1 := by
    refine (GBound.lbound (r := 1) (.of_forall inferInstance) fun t => ?_).trans ?_
    · simp only [Real.norm_eq_abs]; ugrow [h t]
    · change (_ * timeVol.real _) ≲[faint] _
      ugrow [duration]
  have b := a.lintegral
  simp only [Real.norm_eq_abs] at b
  exact RBall.iff.mpr ⟨k, by ugrow [b, k.mono wnorm_sq_eq_atTime_one]⟩

lemma kiss {I : Type} {x y : Hy (Arr I)} {a b : Hy ℝ} (hx : OBall faint 1 x a)
    (hy : OBall faint 1 y b) : ‖Micro.pair x y‖ ≲[faint] a*b := by
  obtain ⟨r,h,i⟩ := hx
  obtain ⟨s,k,j⟩ := hy
  have t : Ev (‖Micro.pair x y‖ ≤ r*s) := by
    filter_upwards [h,k] with _ h k
    apply Ball.pair_le _ k
    rwa [inv_one]
  ugrow [t,i,j]

lemma haul {I : Type} [Fintype I] {x : Hy (CField I)} {p a : Hy ℝ}
    (h : EllPrice p a x) : OBall faint 1 x a :=
  RBall.iff.mpr ⟨h.lit.mono Lit.fits,h.l2⟩

variable [Stage] [KitSym]

structure Throw (p : Hy ℝ) (F : Hy (CField Ix.Phase)) (T : Hy (COp WaveIx Ix.Phase))
    (x : Hy (CField WaveIx)) : Prop where
  cost : OBall faint 1 x 1
  miss : OBall faint 1 (F - T x) (√p)⁻¹
  sends : Ev (MMaps 1 1 T)
  returns : Recoil p T†

variable [Kit] [Front.RakeData] [RawKit] {ε p Q : Hy ℝ} {x : Hy RunField}
  [KernelAPI] [SnapAPI] [TimeAPI] [Sparse] [SlotAPI]

lemma Peak.cast (k : Peak ε p Q x) :
    ∃ T ψ, Throw p (crest p x) T ψ := by
  obtain ⟨O,s,e⟩ := (k.phase_chosen k.capped).selected
  obtain ⟨g,f⟩ := k.forecast k.lower k.poly
  obtain ⟨A,B,b⟩ := f.predict s .plain
  have pr : ‖Complex.ofReal (√p)⁻¹‖ ≲[faint] (√p)⁻¹ := by simp; ugrow []
  have l := (((b.wave (128+32)).mono_budget faint.base_le).smul pr).mono
    (B := 1) (by ugrow [k.posP])
  simp only [Complex.coe_smul] at l
  refine ⟨_, rakeSquare p (wavePart x),
    listen ((k.square_lit p).mono Lit.fits) (k.square_slice p), ?_,
    (l.swift.omb k.posP (by decide)).maps,
    l.dag ⟨k.lower,.of_forall le_rfl,by ugrow [k.lower]⟩⟩
  have ell : OBall faint 1 (B g) 1 :=
    (((((b.ell 5).mono_budget faint.base_le).swift.omb k.posP le_rfl).ap
      (haul f.price))).trans (by ugrow [])
  have bad := ((haul b.error).trans (by ugrow [k.lower])).add ell
  refine ((bad.rsmul (a := (√p)⁻¹) (.refl _)).trans (by ugrow [])).congr ?_
  filter_upwards [b.square,e] with _ h e
  rw [crest,MatOp.smul_ap,h,← e,← smul_sub,sub_add,add_sub_cancel_right]
  rfl
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## Commuting the sign -/

def tint (m : ESU → ℝ) (y : ESU) : ℂ := m y

def veil [Period] {I : Type} (m : ESU → ℝ) : COp I I := scalarOp (tint m)

variable [Request] [Design] [Scene]

structure Leaflet (ε p : Hy ℝ) (c : Hy ESU) (m : Hy (ESU → ℝ)) : Prop where
  per : Ev (Per m)
  cont : Ev (Continuous m)
  price (y : Hy ESU) : m y ≲[faint] 1
  lip (y z : Hy ESU) : m y - m z ≲[faint] (shave p ε)⁻¹ * cdist y z
  patch : Ev (∀ y, m y ≠ 0 → paint c ε y = 1)

variable {ε p : Hy ℝ} {c : Hy ESU} {m : Hy (ESU → ℝ)}
  {I J : Type} [Fintype I] [Fintype J]

namespace Leaflet

lemma color (h : Leaflet ε p c m) (y : Hy ESU) : ‖tint m y‖ ≲[faint] 1 := by
  simp only [tint, Complex.norm_real, Real.norm_eq_abs]
  ugrow [h.price y]

lemma fine (h : Leaflet ε p c m) (y z : Hy ESU) :
    ‖tint m y - tint m z‖ ≲[faint] (shave p ε)⁻¹ * cdist y z := by
  simp only [tint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ugrow [h.lip y z]

variable [BaseAPI] {x : Hy (CField I)} {A : Hy ℝ}

lemma drawable (h : Leaflet ε p c m) : Ev (MemLp (tint m) ⊤ cylVol) :=
  h.cont.mono fun k => memLp_cylVol (Complex.continuous_ofReal.comp k)

lemma draw (h : Leaflet ε p c m) (k : Ev (Lit x)) :
    Ev (CRep (veil m x) (fun y => tint m y • toFn x y)) := by
  filter_upwards [k,h.per,h.drawable] with _ l p d
  exact l.rep.scalar (fun y => congrArg Complex.ofReal (p y)) d

lemma maps (h : Leaflet ε p c m) : Ev (MMaps 1 1 (veil (I := I) m)) :=
  h.drawable.mono mmaps_scalarOp

lemma cover (h : Leaflet ε p c m) (k : Ev (Lit x))
    (g : toFn x ≲g[faint,L2 cylVol] A) : OBall faint 1 (veil m x) A := by
  apply (gbound_iff_rep (h.draw k)).mp
  refine (g.lscale (s := 1) fun y => ?_).trans (by ugrow [])
  simp only [norm_smul]
  ugrow [h.color y]

lemma spot (h : Leaflet ε p c m) (k : Ev (Lit x))
    (g : (fun y => sticker c ε y • toFn x y) ≲g[faint,L2 cylVol] A) :
    OBall faint 1 (veil m x) A := by
  apply (gbound_iff_rep (h.draw k)).mp
  refine (g.lscale (s := 1) fun y => ?_).trans (by ugrow [])
  simp only [norm_smul,tint,sticker,Complex.norm_real,Real.norm_eq_abs]
  by_cases l : Ev (m y = 0)
  · ugrow [l]
  have e : Ev (paint c ε y = 1) := filter_all _ => (¡(h.patch)) y ¡(ev_not.mpr l)
  ugrow [e,h.price y]

lemma comm [KernelAPI] (h : Leaflet ε p c m) {T : Hy (COp I J)}
    (t : Swift .cyl faint 1 p 128 T) (s : Sharp ε p)
    (g : OBall faint 1 x A) :
    OBall faint 1 (veil m (T x) - T (veil m x)) (A * saving ε) := by
  have b := t.comm_scalar (n := 127) s.posP h.fine
  have o : OMB faint 1 1 (veil m ⊚ T - T ⊚ veil m) (1 * ((shave p ε)⁻¹ / p)) :=
    b.omb s.posP (by decide)
  have l : (1 * ((shave p ε)⁻¹ / p)) * A ≲[faint] A * saving ε := by
    unfold shave saving
    ugrow [s.pos,s.small,s.posP]
  refine ((o.ap g).trans l).congr ?_
  filter_upwards [g.fits,h.maps (I:=I),h.maps (I:=J),(t.omb s.posP (by decide)).maps]
    with _ k i j w
  rw [MatOp.sub_ap,j.mul_ap w k,w.mul_ap i k]
end Leaflet

variable [BaseAPI] [Stage] [KitSym] {q A : Hy ℝ}
    {L : Hy (ESU → Rind)} {G : Hy (ESU → Petal)} {B : Hy (CField Ix.Phase)}

lemma Afterimage.low [KernelAPI] (k : Afterimage ε q A L G B) (h : Leaflet ε p c m)
    {T : Hy (COp Ix.Phase WaveIx)} (r : Recoil p T)
    (s : Sharp ε p) (ln : q ≲[faint] p) :
    OBall faint 1 (T (veil m B)) (A * saving ε) := by
  obtain ⟨l,w⟩ := k.dew r (by ugrow [s.posP,s.pos,s.small,s.high]) ln c
  have a : A * √ε ≲[faint] A * saving ε := by unfold saving; ugrow [s.pos,s.small]
  have b := (gbound_iff_rep (k.lit.mono Lit.rep)).mp k.price
  exact (((h.spot l w).trans a).sub (h.comm r.swift s b)).congr
    (.of_forall (sub_sub_cancel _ _))

lemma Afterimage.kiss [KernelAPI] (k : Afterimage ε q A L G B) (h : Leaflet ε p c m)
    {T : Hy (COp WaveIx Ix.Phase)} {ψ : Hy (CField WaveIx)} {F : Hy (CField Ix.Phase)}
    (t : Throw p F T ψ) (s : Sharp ε p) (ln : q ≲[faint] p) :
    ‖Micro.pair (veil m B) F‖ ≲[faint] A * saving ε := by
  have b := h.cover k.lit k.price
  have i := (Edge.kiss (k.low h t.returns s ln) t.cost).trans (by ugrow [])
    (z := A * saving ε)
  have j : A * (√p)⁻¹ ≲[faint] A * saving ε := by
    unfold saving
    ugrow [s.posP,s.pos,s.small,s.high]
  have err := (Edge.kiss b t.miss).trans j
  refine Budget.Bound.trans (.of_ev_eq ?_) (err.norm_add i)
  filter_upwards [b.fits,t.cost.fits,t.sends] with _ x y f
  rw [pair_sub_right,f.law' y (by rwa [inv_one]),sub_add_cancel]

lemma Afterimage.turn (k : Afterimage ε q A L G B) (h : Leaflet ε p c m)
    {F : Hy (CField Ix.Phase)} (l : Ev (Lit F)) :
    Ev (account m L (toFn F) G = Micro.pair (veil m B) F) := by
  filter_upwards [l,k.lit,k.see,h.draw k.lit,h.cont] with _ f b e d c
  rw [account,d.pair_eq f.rep,← hintegral_eq]
  · congr 1
    funext y
    simp only [e,tint,star_smul,star_star,smul_dotProduct,punch,mold]
    rw [dotProduct_comm]
    simp
  · have a : Continuous (tint m) := Complex.continuous_ofReal.comp c
    have i := (a.smul b.cont).star.dotProduct f.cont
    exact (memLp_cylVol (p := 1) i).integrable le_rfl

end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## The two-peak estimate -/

variable [Request] [Design] [Scene]

/-- Sign change with its commutable approximation, differing only
on the thin strip. -/
structure Shroud (ε p : Hy ℝ) (c : Hy ESU) (m n : Hy (ESU → ℝ)) : Prop where
  smooth : Leaflet ε p c n
  scribed : Scribed m
  price (y : Hy ESU) : m y ≲[faint] 1
  error : Ev (∀ y, m y ≠ n y → paint c ε y = 1 ∧ |ESU.z y| ≤ shave p ε)

variable [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]
variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]
variable [KernelAPI] [SnapAPI] [Sparse] [SlotAPI] [ExposeAPI]
variable [Front.RakeBasic] [BaseAPI] [TimeAPI] [DemodAPI] [Front.RakePositive]

variable {ε p q Q A : Hy ℝ} {x y : Hy RunField} {c : Hy ESU}
    {L : Hy (ESU → Rind)} {m n : Hy (ESU → ℝ)}

lemma smooth_price (j : Peak ε p Q x) (k : Peak ε q Q y)
    (w : OddFilm A L) (h : Leaflet ε p c m) (ln : q ≲[faint] p) :
    ‖account m L (spray p x) (spray q y)‖ ≲[faint] A * saving ε := by
  obtain ⟨_,_,t⟩ := j.cast
  have a := k.afterimage w
  have e := a.turn h (j.fly 0).lit
  refine (.trans (.of_ev_eq ?_) (a.kiss h t j.toSharp ln))
  filter_upwards [e] with _ e
  rw [← e,crest_spray]

attribute [local irreducible] punch

lemma two_peak (j : Peak ε p Q x) (k : Peak ε q Q y)
    (w : OddFilm A L) (h : Shroud ε p c m n) (ln : q ≲[faint] p) :
    ‖account m L (spray p x) (spray q y)‖ ≲[faint] A * saving ε := by
  suffices ‖account (m-n) L (spray p x) (spray q y)‖ ≲[faint] A * saving ε by
    refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
      (this.norm_add (smooth_price j k w h.smooth ln))
    intro _
    rw [account_sub,sub_add_cancel]
  have s : Scribed (m-n) :=
    filter_all _ => (¡(h.scribed)).sub (¡(h.smooth.cont)).aestronglyMeasurable
  apply account_price s (w.cont.mono (·.aestronglyMeasurable)) j.meas k.meas
  majorize [j.thin c,gbound_major_two.mp k.echo] with v t i g
  simp only [Pi.sub_apply]
  by_cases e : Ev (m v = n v)
  · ugrow [e]
  have z : Ev (paint c ε v = 1 ∧ |ESU.z v| ≤ shave p ε) :=
    filter_all _ => (¡(h.error)) v ¡(ev_not.mpr e)
  have b := punch_price (fieldCell_price v) (w.price v)
    (i (z.mono (·.1)) (by ugrow [z])) g
  ugrow [b,h.price v,h.smooth.price v]
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## Scales and sign -/

variable [Request] [Design] [Scene]

/-- Loss available even after paying polynomially for the low slot. -/
structure Sheet (e : Hy Event) (Q : Hy ℝ) : Prop extends Layer (hWall e.k) where
  roll : ∃ C : ℝ, Ev (Site C e)
  one : Ev (1 ≤ Q)
  high : 1 / (hWall e.k)^10 ≲[faint] √Q * saving (hWall e.k)
  cheap : e.k^8 * saving (hWall e.k) ≲[faint] N ^ (-10 * nullGain)
  narrow : e.k * hWall e.k ≲[faint] 1

section
open scoped Ultra.Auction
open scoped Years.TimePrice
attribute [local price_def] Cedge Dwall nullGain thicken saving hWall
variable [Pace] [Timing] [Span] [GoodSpan] [Mosaic] [SiteAPI]

lemma sheet {i : HPane} {e : Hy Event} (h : Playing i e)
    (k : e.k ≲[faint] N ^ (2*Cedge)) : Sheet e (P (mark i)) := by
  obtain ⟨C,_,s⟩ := h.site
  have u := s.mono (·.one)
  have b := Timing.P_lower (mark i)
  refine ⟨⟨s.mono (·.sign.wall.1),?_⟩,⟨C,s⟩,?_,?_,?_,?_⟩
  · price [u,dear]
  · price [b]
  · price [u,b,k]
  · price [u]
  · price [u]

end
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

lemma z_mod [Period] (y z : ESU) : |ESU.z y - ESU.z z| ≤ cdist y z :=
  (norm_le_pi_norm (y.2.1 - z.2.1) 3).trans (le_max_right ..)

def swipe (d : ℝ) (y : ESU) := max (-1) (min 1 (ESU.z y / d))

lemma swipe_exact {d} {y : ESU} (h : 0 < d) (z : d ≤ |ESU.z y|) :
    swipe d y = sideSign y := by
  unfold swipe sideSign
  split
  · rename_i k
    rw [abs_of_nonneg k] at z
    rw [min_eq_left ((le_div_iff₀ h).mpr (by simpa)), max_eq_right (by norm_num)]
  · rename_i k
    rw [abs_of_neg (not_le.mp k)] at z
    rw [max_eq_left (min_le_iff.mpr (.inr ((div_le_iff₀ h).mpr (by linarith))))]

lemma swipe_one (d y) : |swipe d y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

lemma swipe_cont (d) : Continuous (swipe d) :=
  continuous_const.max (continuous_const.min (z_cont.div_const _))

lemma swipe_mod (d y z) :
    |swipe d y - swipe d z| ≤ |(ESU.z y - ESU.z z) / d| :=
  (abs_max_sub_max_le_max ..).trans (max_le (by simp) ((abs_min_sub_min_le_max ..).trans
    (max_le (by simp) (by rw [sub_div]))))

section
variable [Request] [Design] [Moment] [Horizon]

def shard (e : Event) := ribbon e false - ribbon e true
def scalpel (e : Event) (d : ℝ) (y : ESU) := e.weight y * (swipe d y - smoothSign e.k y)

variable {C d : ℝ} {e : Event} {y : ESU}

lemma paste (s : Site C e) (k : e.weight y ≠ 0) (z : |ESU.z y| ≤ hWall e.k) :
    paint e.center (hWall e.k) y = 1 :=
  paint_one s.sign.wall.1 z ((s.support k).trans (by linarith only [s.hi]))

lemma patch (s : Site C e) (h : 0 < d ∧ d ≤ hWall e.k) (k : scalpel e d y ≠ 0) :
    paint e.center (hWall e.k) y = 1 := by
  refine paste s (left_ne_zero_of_mul k) ?_
  by_contra! z
  exact right_ne_zero_of_mul k (sub_eq_zero.mpr
    ((swipe_exact h.1 (h.2.trans z.le)).trans (s.sign.outer z.le).symm))

lemma edge_shard (s : Site C e) (h : 0 < d ∧ d ≤ hWall e.k)
    (k : shard e y ≠ scalpel e d y) :
    paint e.center (hWall e.k) y = 1 ∧ |ESU.z y| ≤ d := by
  simp only [shard,ribbon,Pi.sub_apply,scalpel] at k
  simp [mul_sub] at k
  have z : |ESU.z y| ≤ d :=
    le_of_not_gt (fun i => k.1 (swipe_exact h.1 i.le).symm)
  exact ⟨paste s k.2 (z.trans h.2),z⟩

end

variable [Request] [Design] [Scene] {e : Hy Event} {Q p : Hy ℝ}

namespace Sheet

lemma lo (k : Sheet e Q) : Ev (1 ≤ e.k) :=
  let ⟨_,s⟩ := k.roll; s.mono (·.one)

variable [Span]

lemma scribed (k : Sheet e Q) : Scribed (shard e) :=
  let ⟨_,s⟩ := k.roll
  s.mono fun h => ((ribbon_meas h false).sub (ribbon_meas h true)).aestronglyMeasurable

lemma price (k : Sheet e Q) (y : Hy ESU) : shard e y ≲[faint] 1 := by
  obtain ⟨_,s⟩ := k.roll
  simp only [shard,Pi.sub_apply]
  ugrow [s.mono fun h => ribbon_one h false y,s.mono fun h => ribbon_one h true y]

lemma modulus (k : Sheet e Q) {d : Hy ℝ} (i : Ev (0 < d ∧ d ≤ hWall e.k))
    (y z : Hy ESU) :
    scalpel e d y - scalpel e d z ≲[faint] d⁻¹ * cdist y z := by
  obtain ⟨C,s⟩ := k.roll
  have a : swipe d y - swipe d z ≲[faint] d⁻¹ * cdist y z := by
    ugrow [Ev.of_forall (swipe_mod d y z), Ev.of_forall (z_mod y z)]
  have b : smoothSign e.k y - smoothSign e.k z ≲[faint] d⁻¹ * cdist y z := by
    ugrow [s.mono (·.sign.lip y z), i, Ev.of_forall (z_mod y z)]
  have w : e.weight y - e.weight z ≲[faint] d⁻¹ * cdist y z := by
    ugrow [s.mono (·.lip y z),i,k.narrow,s.mono (·.freq),s.mono (·.pos)]
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (show _ =
    (e.weight y - e.weight z) * (swipe d y - smoothSign e.k y) +
    e.weight z * ((swipe d y - swipe d z) - (smoothSign e.k y - smoothSign e.k z))
    from by unfold scalpel; ring))) ?_
  ugrow [a,b,w,Ev.of_forall (swipe_one d y),s.mono (·.sign.le y),s.mono (·.range z)]

lemma shroud (k : Sheet e Q) (l : Sharp (hWall e.k) p) :
    ∃ n, Shroud (hWall e.k) p e.center (shard e) n := by
  obtain ⟨_,s⟩ := k.roll
  let d : Hy ℝ := shave p (hWall e.k)
  refine ⟨scalpel e d,⟨?_,?_,?_,k.modulus l.shallow,?_⟩,k.scribed,k.price,?_⟩
  · filter_upwards [s] with _ h y
    rw [scalpel,scalpel,h.per,h.sign.per]
    rfl
  · exact s.mono fun h => h.smooth.continuous.mul ((swipe_cont _).sub h.sign.smooth.continuous)
  · intro y
    unfold scalpel
    ugrow [s.mono (·.range y),s.mono (·.sign.le y),Ev.of_forall (swipe_one d y)]
  · filter_upwards [s,l.shallow] with _ h i y
    exact patch h i
  · filter_upwards [s,l.shallow] with _ h i y
    exact edge_shard h i

end Sheet
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## Low slot -/

lemma cut_bound [Period] [CutAPI] {k : ℝ} (h : 1 ≤ k)
    {x : RawField} (l : ∃ y, cut k y = x) :
    FinSupp x ∧ ∀ i, x i ≠ 0 → lam i.1 ≤ 16*k := by
  obtain ⟨y,rfl⟩ := l
  have f := cut_laws h
  refine ⟨f.finite.ap _,fun i u => ?_⟩
  obtain ⟨j,v,_⟩ := exists_of_ap_ne u
  exact f.upper (f.symm v)

variable [Request] [Design] [Scene] [RawKit]

structure Costumed (k : Hy ℝ) (v : Hy RawField) : Prop extends TokenBound v (k := k) where
  one : Ev (1 ≤ k)
  mirror : Ev (reflectState .wall v = v)
  block : Ev (FinSupp v ∧ ∀ i, v i ≠ 0 → lam i.1 ≤ 16*k)

namespace Costumed

variable {k : Hy ℝ} {v : Hy RawField}

lemma cost (h : Costumed k v) (z : Hy ESU) :
    ‖toFn v z‖ ≲[faint] k^2 ∧ ‖realizePhase v z‖ ≲[faint] k^8 ∧
    ‖toFn (projectConn v) z‖ ≲[faint] k^8 := by
  have a := h.point z
  unfold fieldMag at a
  ugrow [a,h.one]

variable [BaseAPI] [RawStation] [StationAPI]

lemma phase_meas (h : Costumed k v) : Scribed (realizePhase v) :=
  h.block.mono fun e =>
    (continuous_toFn ((RawStation.phase.maps 3).ap (e.1.fits _))).aestronglyMeasurable

variable [Sparse]

omit [RawStation] [StationAPI] in
lemma cubed (h : Costumed k v) : OBall faint (full 3) v (k^8) := by
  have j : Ev (CRep v (toFn v)) :=
    h.block.mono fun e => CRep.to_fn (e.1.fits _)
  have t := (gbound_iff_rep j).mp (hear (fun z => (h.cost z).1))
  refine (t.dom_mul (c := k^3) fun i => ?_).trans (by ugrow [h.one])
  simp only [full_apply, Wt.one_apply]
  by_cases n : Ev (v i ≠ 0)
  · have b : Ev (lam i.1 ≤ 16*k) := filter_all _ => (¡(h.block)).2 i ¡n
    ugrow [b,Ev.of_forall (lam_pos i.1)]
  · ugrow [(ev_not.mpr n).mono fun e => norm_eq_zero.mpr (not_ne_iff.mp e)]

lemma sewn (h : Costumed k v) : OBall faint (full 4) (projectConn v) (k^8) := by
  obtain ⟨C,g⟩ := RawStation.conn.mbd 4
  norm_num at g
  exact ((RMB.of_mbd (.of_forall g)).ap h.cubed).trans (by ugrow [])

lemma texture (h : Costumed k v) :
    Film 1 (k^8) (toFn (projectConn v)) := by
  refine film (.of_forall (toFn_per _)) fun z =>
    .first ?_ (h.cost z).2.2 (fun i => ?_)
  · filter_upwards [h.block] with _ b
    exact ((cm_toFn_infty (fun s => (RawStation.conn.maps s).ap (b.1.fits _))).of_le
      (by simp)).cmAt
  · have j : Ev (‖Ederiv i (toFn (projectConn v)) z‖ ≤
        16 * wnorm (full 4) (projectConn v)) := by
      filter_upwards [h.sewn.fits] with _ t
      have f := norm_Ederivs_toFn_le (u := projectConn v) [i]
      norm_num at f
      exact f t z
    ugrow [j,h.sewn.norm]

variable [TieSym] [Stage] [StageOK] [RayCurrentAPI]
    [ReflectionAPI] [CovarianceAPI] [EdgeAPI]

lemma odd (h : Costumed k v) : OddFilm (k^8) (toFn (projectConn v)) :=
  ⟨h.texture, filter_all _ => parity_current ¡StageOK.background (¡(h.block)).1 ¡(h.mirror)⟩

end Costumed
end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

/-! ## Trilinear estimate -/

lemma spin_tri [StagePt] [RawKit] [RawBasic] (p x y z) : triAt p x y z = triAt p x z y := by
  unfold triAt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RawBasic.tri_comm]
  ring

lemma account_scale [StagePt] [Period] (a b : ℝ) (m x y z) :
    account m x (a • y) (b • z) = (a*b) • account m x y z := by
  unfold account
  rw [← LinearMap.map_smul_of_tower]
  congr 1
  funext u
  simp only [Pi.smul_apply,punch,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_smul]
  rw [mul_comm (m u),mul_comm b a]

variable [Request] [Design]

section
variable [Moment] [Horizon] [StagePt] [RawKit]

def seam (e : Event) (x y z : RawField) := e.tri false x y z - e.tri true x y z

lemma seam_sum (e : Event) (x y z : RawField) :
    e.cube false x y z - e.cube true x y z = triShuffle (seam e) x y z / 2 := by
  unfold Event.cube triShuffle seam
  ring

variable [RawBasic]

lemma seam_bill (e : Event) (x y z) :
    seam e x y z =
      account (shard e) (toFn (projectConn x)) (realizePhase y) (realizePhase z) := by
  rw [seam,account_ribbon,account_ribbon,shard,account_sub]

lemma seam_swap (e : Event) (x y z) :
    seam e x y z = seam e x z y := by
  have h (b) : e.tri b x y z = e.tri b x z y := by
    unfold Event.tri
    congr 1
    funext u
    rw [spin_tri]
  rw [seam,h,h,seam]

lemma seam_scale [KitPt] (e : Event) (x : RawField) (p q y z) :
    ‖account (shard e) (toFn (projectConn x)) (spray p y) (spray q z)‖ =
      |(√p)⁻¹ * (√q)⁻¹| * ‖seam e x (band p y) (band q z)‖ := by
  rw [spray,spray,account_scale,norm_smul,seam_bill]
  rfl

end

variable [Scene]

def allowance (e : Hy Event) (Q : Hy ℝ) : Hy ℝ :=
  e.k^8 * saving (hWall e.k) * Q

variable {e : Hy Event} {p q Q : Hy ℝ}

lemma Sheet.save (h : Sheet e Q) : 1 ≲[faint] √Q * saving (hWall e.k) := by
  ugrow [h.high,h.pos,h.small]

variable [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]

variable {x y : Hy RunField} {v : Hy RawField}

lemma Sheet.pick (h : Sheet e Q) (j : Manifest p Q x) :
    Peak (hWall e.k) p Q x ∨ coat p x ≲g[faint,L2 cylVol] (√Q * saving (hWall e.k)) := by
  by_cases z : Ev (Q < p)
  · exact .inr ((j.phase.breach z).trans h.save)
  by_cases a : Ev (1 / hWall e.k ^ 20 ≤ p)
  · refine .inl ⟨j,⟨h.toLayer,j.pos,?_⟩,(ev_not.mpr z).mono le_of_not_gt⟩
    ugrow [h.pos,a]
  exact .inr (j.phase.price.trans (by ugrow [h.high,h.pos,j.pos,ev_not.mpr a]))

variable [Span] [RawBasic] [Pencil.API] [StageDuo] [BaseAPI] [StationAPI] [RawStation]

attribute [local irreducible] punch

lemma second (h : Sheet e Q) (w : Costumed e.k v) (j : Manifest p Q x) (k : Manifest q Q y) :
    ‖seam e (band p x) (band q y) v‖ ≲[faint] allowance e Q := by
  simp only [seam_bill]
  apply account_price h.scribed j.cord_meas k.phase.meas w.phase_meas
  majorize [gbound_major_two.mp j.cord_price,
    gbound_major_two.mp (k.phase.echo h.one)] with z t a b
  have r := punch_price (fieldCell_price z) a b (w.cost z).2.1
  unfold allowance
  ugrow [r,h.price z,h.save]

variable [Sparse]

lemma third (h : Sheet e Q) (w : Costumed e.k v) (j : Manifest p Q x) (k : Manifest q Q y)
    (u : coat p x ≲g[faint,L2 cylVol] (√Q * saving (hWall e.k))) :
    ‖seam e v (band p x) (band q y)‖ ≲[faint] allowance e Q := by
  simp only [seam_bill]
  apply account_price h.scribed (w.texture.cont.mono (·.aestronglyMeasurable))
    j.phase.meas k.phase.meas
  majorize [gbound_major_two.mp u,
    gbound_major_two.mp (k.phase.echo h.one)] with z t a b
  have r := punch_price (fieldCell_price z) (w.texture.price z) a b
  unfold allowance
  ugrow [r,h.price z]

variable [TieSym] [KitSymOK] [Light] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]
variable [KernelAPI] [SnapAPI] [SlotAPI] [ExposeAPI]
variable [Front.RakeBasic] [TimeAPI] [DemodAPI] [Front.RakePositive]
variable [RayCurrentAPI] [ReflectionAPI] [CovarianceAPI] [EdgeAPI]

lemma sorted (h : Sheet e Q) (w : Costumed e.k v) (j : Peak (hWall e.k) p Q x)
    (k : Peak (hWall e.k) q Q y) (ln : Ev (q ≤ p)) :
    ‖seam e v (band p x) (band q y)‖ ≲[faint] allowance e Q := by
  obtain ⟨_,s⟩ := h.shroud j.toSharp
  have b := two_peak j k w.odd s (by ugrow [ln,k.posP])
  have r := Ev.of_forall (seam_scale e v p q x y)
  unfold allowance
  ugrow [r,b,j.capped,k.capped,j.posP,k.posP]

lemma leading (h : Sheet e Q) (w : Costumed e.k v) (j : Manifest p Q x) (k : Manifest q Q y) :
    ‖seam e v (band p x) (band q y)‖ ≲[faint] allowance e Q := by
  rcases h.pick j with a|a
  case inr => exact third h w j k a
  have r : Ev (‖seam e v (band p x) (band q y)‖ = ‖seam e v (band q y) (band p x)‖) :=
    .of_forall (congrArg (‖·‖) (seam_swap ..))
  rcases h.pick k with b|b
  case inr => exact .trans (.of_ev_eq r) (third h w k j b)
  by_cases z : Ev (q ≤ p)
  · exact sorted h w a b z
  exact .trans (.of_ev_eq r) (sorted h w b a ((ev_not.mpr z).mono (le_of_not_ge)))

lemma close (h : Sheet e Q) (w : Costumed e.k v) (j : Manifest p Q x) (k : Manifest q Q y) :
    ‖e.cube false v (band p x) (band q y) - e.cube true v (band p x) (band q y)‖ ≲[faint]
      Q * N ^ (-10*nullGain) := by
  have r : Ev (‖seam e (band q y) v (band p x)‖ = ‖seam e (band q y) (band p x) v‖) :=
    .of_forall (congrArg (‖·‖) (seam_swap ..))
  simp only [seam_sum,triShuffle]
  refine (triple (leading h w j k) (second h w j k)
    (.trans (.of_ev_eq r) (second h w k j))).trans ?_
  unfold allowance
  ugrow [h.cheap]

end

section

open Filter Topology Ultra Gauge RM Years Action Front MeasureTheory Micro
open scoped Matrix.Norms.Elementwise Matrix ContDiff Real

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]
variable [Pace] [Timing] [BreachAPI] [CutAPI] [RunAPI] [Leak.BandAPI]
variable [SpectralAPI] [StationAPI] [ExtractionBandsAPI] [SlotAPI] [ExposeAPI] [BandsAPI] [RawStation]
variable [Front.RakeBasic] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]
variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]
variable [RayCurrentAPI] [ReflectionAPI] [CovarianceAPI] [EdgeAPI]
variable [RawBasic] [Mosaic] [SiteAPI] [Sparse] [KernelAPI] [SnapAPI]

lemma wall : WallAPI where
  trim := by
    intro _ _ i e he hedge v hv hvv p q hpq x y hx hy
    have h := sheet he hedge
    have w : Costumed e.k v := by
      refine ⟨hv,h.lo,hvv.mono (·.1),?_⟩
      filter_upwards [h.lo,hvv] with _ u r
      exact cut_bound u r.2
    exact close h w (stamp hx (hpq.mono (·.1))) (stamp hy (hpq.mono (·.2.1)))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Edge.wall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
