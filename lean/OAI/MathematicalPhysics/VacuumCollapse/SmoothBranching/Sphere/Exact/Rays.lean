module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Central cones in chamber I

Construct the exact signed angle maps along rays from a fixed tube in
the spherical model. Prove spreading, rank and nonconjugacy in the
I chamber (Xc). The formula and its differential criterion also apply
to continued rays when working in physical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open Set Filter Bichar Geometry Cyl
open Real (exp)
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Choose a fixed tube -/

def profile (S : Stage) (y : ℝ) :=
  if y ≤ S.c then S.qI y else S.qE (S.Y - y)

variable {S : Stage} {n : ℕ}

lemma profile_e {y} (hy : S.c < y) : profile S y = S.qE (S.Y - y) :=
  ite_eq_right hy.not_ge

lemma profile_i (H : S.Dry) {y} (hy : y < S.Y - S.h) : profile S y = S.qI y := by
  unfold profile
  split
  · rfl
  · exact H.qE_match (lt_of_not_ge ‹_›) hy

def top (S : Stage) := S.height 0.2

lemma span (H : S.SetUp n) : Span (profile S) (top S) := by
  intro y hy
  rcases le_or_gt y S.c with yl | yg
  · have hi := yl.trans_lt H.double.c_lt
    rw [profile_i H.toDry hi]
    refine ⟨((H.qI_cd hi).of_le (Stage.one_le _)).congr_of_eventuallyEq
      ((gt_mem_nhds hi).mono fun _ => profile_i H.toDry), ?_⟩
    rcases le_total (-4) y with h|h
    · exact (H.double.qI_bound _ h hi).trans (by norm_num)
    · rw [Stage.qI, (H.double.core _ h).q, abs_le]
      have := mul_nonneg (sub_nonneg.mpr hy.1) (neg_nonneg.mpr (h.trans (by norm_num)))
      constructor <;> rarith [this, hy.1, h, sq_nonneg y]
  · have he := sub_lt_sub_left yg S.Y
    have lo : -1.5*S.b < S.Y - y := H.true_zone (by
      rw [Stage.e_radius, sub_sub_cancel]
      exact ((H.radius_le (by norm_num : (0:ℝ)<0.2)).mpr hy.2).trans (by norm_num))
    rw [profile_e yg]
    refine ⟨(((H.qE_cd he).of_le (Stage.one_le _)).comp y
      (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq
      ((lt_mem_nhds yg).mono fun _ => profile_e), ?_⟩
    rw [H.qE_eq lo he, abs_le]
    have h := H.double.qE_bound _ (by darith [lo, H.b_pos]) he
    exact ⟨le_trans (by norm_num) h.1.le, h.2.le.trans (by norm_num)⟩

lemma top_bound (H : S.Dry) : S.Y ≤ top S := by
  simpa [top, H.height_Y] using H.height_mono.monotoneOn
    (show (0:ℝ)<0.17 by norm_num) (show (0:ℝ)<0.2 by norm_num) (by norm_num)

abbrev ok := score Sector.axis

structure Light (rho gap : ℝ) (S : Stage) (n : ℕ) : Prop extends S.Valid n where
  double_eq : S.m = 0
  small : rho < 0.001
  positive : 0 < gap
  ap : Aperture Sector.axis S.δ rho gap
  fine : Fine rho gap (profile S) S.Y S.c
  offset : ∀ σ : ℝ, |σ| = 1 → ∀ B,
    ∃ x, rad x ∈ Ioo 0 rho ∧ ∀ v, rad v = 1 → ∀ t : ℝ, 0 ≤ σ * t →
      B - S.Y⁻¹ • x = t • (v + S.Y⁻¹ • x) → 0 < ok gap x v ∧ t ≠ 0

lemma light {δ : ℝ} (hδ : 0 < δ) :
    ∃ rho gap, 0 < gap ∧ Sector.Base rho (ok gap) ∅ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {S : Stage} {n : ℕ}, S.Valid n → S.m = 0 → S.δ = δ → S.ε = ε →
        Light rho gap S n := by
  obtain ⟨rho, hap, hf, hrho⟩ := ((aperture Sector.axis hδ).and
    ((fine.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<0.001))))).exists
  obtain ⟨gap, hap', hgap⟩ := ((hap.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
  refine ⟨rho, gap, hgap, ⟨hrho.1, hrho.2, continuous_score _ _,
    fun x hx n hn h₁ h₂ => hap'.safe x hx n hn (le_min h₁ h₂), isCompact_empty,
    fun _ => False.elim⟩, ?_⟩
  obtain ⟨c, hc⟩ := eventually_atTop.mp ((hf gap hgap).and
    (tendsto_inv_atTop_nhdsGT_zero.eventually hap'.near))
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop c)] with ε hε
  rintro S n H hm rfl rfl
  have hlarge := hε.trans H.double.c_large.le
  have hy : S.c ≤ S.Y := by rarith [H.length_large]
  exact ⟨H, hm, hrho.2, hgap, hap', (hc _ hlarge).1 _ hy _
    ((span H.toSetUp).sub (top_bound H.toDry)), (hc _ (hlarge.trans hy)).2⟩

/-! ## Flat head -/

lemma change_dot [ChangeAPI] {C : Change} {g h : Met} {z : V 4}
    (ha : C.At g h z) (p : V 3) (v : V 4) :
    wav (g z) p ⬝ᵥ v = C.σ * (wav (h (C.f z)) (C.push g z p) ⬝ᵥ (C.jac z *ᵥ v)) := by
  conv_lhs => rw [← ha.back_push p, ha.wav_back]
  rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

variable {s t : ℝ} {x p : V 3} {e : Phase}

private lemma velocity (hp : p ≠ 0) : Bichar.vel (eta 4) p = -dir p := by
  have eq : ham (eta 4) = fun p => -rad p := by
    funext p
    apply neg_eq_iff_eq_neg.mp
    exact congrFun (WaveFrame.wav_eta p) 0
  refine dot_inj fun v => ?_
  rw [← fderiv_ham (sliced_eta _) hp, eq, fderiv_fun_neg,
    neg_apply, fderiv_rad hp, dotProduct_neg, dotProduct_comm]

private abbrev flat : Met := fun _ => eta 4

private lemma straight (ht : Lives flat s e t) :
    (ray flat s e t).1 - e.1 = (t-s) • (-dir e.2) := by
  have mom (u : ℝ) (hu : Lives flat s e u) : (ray flat s e u).2 = e.2 := by
    rw [const_uIcc (f := fun u => (ray flat s e u).2) (s := s) ?_, ray_self]
    intro v hv
    have d : HasDerivAt _ (field flat (v, ray flat s e v)).2 v := (hu.sub hv).deriv.snd
    refine d.congr_deriv (show force flat _ _ = 0 from ?_)
    ext
    simp [force, flat, sp, grad, pd]
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  rw [const_uIcc (f := fun u => (ray flat s e u).1 - (u-s) • (-dir e.2)) (s := s) ?_,
    ray_self, sub_self, zero_smul, sub_zero]
  intro u hu
  have h := ht.sub hu
  have d : HasDerivAt _ (field flat (u, ray flat s e u)).1 u := h.deriv.fst
  refine (d.sub (((hasDerivAt_id' u).sub_const s).smul_const
    (-dir e.2))).congr_deriv ?_
  rw [one_smul, sub_eq_zero]
  exact (velocity h.finish.2).trans (by rw [mom u h])

def y (S : Stage) (x : V 3) := S.height (rad x)
def ball (S : Stage) (x : V 3) := (- y S x - 1)⁻¹ • dir x
def spot (S : Stage) (x : V 3) := S.Y⁻¹ • x

lemma mink (S : Stage) (t : ℝ) (x : V 3) :
    S.mink (tx t x) = exp (-t) • tx (-1) (ball S x) := rfl

abbrev Small (x : V 3) := rad x < 0.003

lemma unit (hp : p ≠ 0) : rad (-dir p) = 1 := by rw [rad_neg, rad_dir hp]

abbrev Head (S : Stage) (x : V 3) := rad x < S.radius (-6)
abbrev Outer (S : Stage) (x : V 3) := S.radius (-7) ≤ rad x
abbrev arcAt (S : Stage) (σ : ℝ) (y : ℝ) (x : V 3) :=
  arc (profile S) σ y (spot S x)
abbrev charge (S : Stage) (x p : V 3) := impact (spot S x) (-dir p)

variable {rho gap σ : ℝ}

namespace Light
open SmoothBranching.Extensions

variable (H : Light rho gap S n)
include H

lemma tiny (hx : rad x ≤ rho) : Small x := hx.trans_lt (H.small.trans (by norm_num))

lemma Y_large : 100 ≤ S.Y := by rarith [H.length_large, H.c_pos]
lemma c_lower : -7 < S.c := by rarith [H.c_pos]
lemma c_hi : S.c < S.Y := by rarith [H.length_large]
lemma c_mem : S.c ∈ Icc (-7) S.Y := ⟨H.c_lower.le, H.c_hi.le⟩

lemma range : Span (profile S) (top S) := span H.toSetUp
lemma toY : Span (profile S) S.Y := H.range.sub (top_bound H.toDry)

lemma lip : S.radius (-7) < S.radius (-6) := H.radius_mono (by norm_num)

lemma base_lt : S.radius (-7) < 0.1 :=
  (H.radius_mono H.c_lower).trans_eq H.radius_c

lemma inner (hx : Small x) : rad x < S.radius (-7) := by
  refine hx.trans ((H.lt_radius (by norm_num)).mpr ?_)
  rw [H.height_core (by constructor <;> norm_num)]
  darith [H.Y_large]

lemma head (hx : Small x) : Head S x := (H.inner hx).trans H.lip

lemma closer (hx : Head S x) : rad x < 0.1 :=
  lt_trans hx ((H.radius_mono (show -6 < S.c by rarith [H.c_pos])).trans_eq H.radius_c)

lemma nz (hx : Outer S x) : x ≠ 0 := rad_pos_iff.mp ((H.radius_pos _).trans_le hx)

lemma y_mem (hx : Outer S x) (hr : rad x ≤ 0.17) : y S x ∈ Icc (-7) S.Y :=
  let h := rad_pos_iff.mpr (H.nz hx)
  ⟨(H.radius_le h).mp hx, (H.le_radius h).mp (H.radius_Y.symm ▸ hr)⟩

lemma ball_spot (hx : Small x) : ball S x = spot S x := by
  rcases eq_or_ne x 0 with rfl|hne
  · simp [ball, spot, dir]
  rw [ball, y, spot, H.height_core ⟨rad_pos_iff.mpr hne, hx.le.trans (by norm_num)⟩,
    show ∀ a : ℝ, -(-1-a)-1=a from fun a => by ring,
    div_eq_mul_inv, mul_inv, inv_inv, ← smul_smul, rad_smul_dir]

lemma minuscule (hx : Small x) : rad (spot S x) < 1/100 := by
  rw [spot, rad_smul, abs_of_pos (inv_pos.mpr H.Y_pos), inv_mul_lt_iff₀ H.Y_pos]
  darith [show rad x < 0.003 from hx, H.Y_large]

lemma diff_y (hx : x ≠ 0) : DifferentiableAt ℝ (y S) x :=
  ((H.height_cd (rad_pos_iff.mpr hx)).differentiableAt (two_more n)).comp
    x (differentiableAt_rad hx)

lemma diff_ball (hx : Head S x) : DifferentiableAt ℝ (ball S) x := by
  have he : ball S = fun x => sp (S.mink (tx 0 x)) := by
    funext x
    simp [mink]
  rw [he]
  exact (((H.mink_cd (u := tx 0 x) hx).differentiableAt (by decide)).comp x
    ((differentiableAt_const _).tx differentiableAt_id)).sp

omit H in
private def pane (S : Stage) : Change := ⟨S.mink, fun z => S.CI * exp (z 0), 1⟩

private lemma jac_T (t : ℝ) (hx : Head S x) :
    (pane S).jac (tx t x) *ᵥ T = exp (-t) • tx 1 (-ball S x) := by
  rw [Change.jac, jacmat_mulVec]
  apply ((((H.mink_cd (u := tx t x) hx).differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt
    t ((hasDerivAt_id' t).tx (hasDerivAt_const t x))).unique
  unfold Function.comp
  simp_rw [mink]
  refine (((hasDerivAt_id' t).neg.exp).smul_const _).congr_deriv ?_
  rw [← tx_smul, ← tx_smul]
  simp

private lemma dil (t : ℝ) (hx : Small x) :
    (pane S).Dilation (tx t x) (exp (-t) * S.Y⁻¹) := by
  refine ⟨mul_pos (Real.exp_pos _) (inv_pos.mpr H.Y_pos), rfl, fun v => ?_⟩
  rw [Change.jac, jacmat_mulVec]
  have w : HasDerivAt (fun u : ℝ => x + u • v) v 0 :=
    (((hasDerivAt_id' _).smul_const _).const_add _).congr_deriv (one_smul _ _)
  apply ((((H.mink_cd (u := tx t x) (H.head hx)).differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 ((hasDerivAt_const _ t).tx w) (by simp)).unique
  rw [mul_smul]
  conv => arg 2; rw [show (0:ℝ)= exp (-t)*0 from (mul_zero _).symm, tx_smul]
  refine (((hasDerivAt_const 0 (-1:ℝ)).tx (w.const_smul _)).const_smul _).congr_of_eventuallyEq ?_
  have hr := continuous_rad.continuousAt.comp w.continuousAt
  filter_upwards [hr.eventually (gt_mem_nhds (show rad (x+ (0:ℝ) • v) < 0.003 by simpa using hx))]
    with u hu
  rw [Function.comp_apply, mink, H.ball_spot hu]
  rfl

private lemma pane_time (hx : Head S x) {v : V 3} {w : V 3}
    (he : (pane S).jac (tx t x) *ᵥ tx 1 v = exp (-t) • tx 1 w) (hw : rad w < 1) :
    (Cone.ofSlice (gi S.g (tx t x))).time (tx 1 v) := by
  refine ⟨?_, zero_lt_one⟩
  rw [H.mink_eq (u := tx t x) hx, smul_bil, bil_pull, show jacmat S.mink _ *ᵥ _ = _ from he,
    bil_smul_smul, bil_eta_tx, ← rad_sq]
  have := H.CI_pos
  refine mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) ?_)
  rarith [pow_lt_pow_left₀ hw (rad_nonneg _) (by decide : 2 ≠ 0)]

private lemma ball_lt (hx : Head S x) : rad (ball S x) < 1 := by
  rcases eq_or_ne x 0 with rfl|hn
  · simp [ball, dir]
  rw [ball, rad_smul, rad_dir hn, mul_one, abs_inv]
  have hy : y S x < -6 := (H.lt_radius (rad_pos_iff.mpr hn)).mp hx
  exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by rarith [hy]) (le_abs_self _))

private lemma pane_at (z : V 4) (hz : Head S (sp z)) : (pane S).At (gi S.g) flat z where
  source := (chamber_i H.toValid).regular ((H.closer hz).trans (by norm_num))
  target := ⟨contDiffAt_const, .of_forall fun _ => sliced_eta _⟩
  cd := (H.mink_cd hz).of_le (by decide)
  cd_w := contDiffAt_const.mul (contDiffAt_apply _ _ _ _).exp
  pos := mul_pos H.CI_pos (Real.exp_pos _)
  sign := one_pow _
  eqn := by
    filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hz))] with x hx
    rw [Change.metric, Change.frame, pull_smul]
    exact H.mink_eq hx
  positive := by
    rw [← tx_sp z]
    refine ⟨T, H.pane_time hz (H.jac_T _ hz) (by rw [rad_neg]; exact H.ball_lt hz), ?_⟩
    rw [H.jac_T _ hz, ← tx_smul, tx_zero, mul_one]
    exact mul_pos zero_lt_one (Real.exp_pos _)

lemma wide : Sector.Wide rho (gi S.g) := by
  suffices ∀ s x, rad x ≤ rho → ∀ v, rad v ≤ 0.01 →
      (Cone.ofSlice (gi S.g (tx s x))).time (tx 1 v) from
    fun z hz => (tx_sp z) ▸ this _ _ hz
  intro t x hx v hv
  have h := H.tiny hx
  refine H.pane_time (w := -spot S x + spot S v) (H.head h) ?_ ?_
  · rw [show tx 1 v = T + tx 0 v by rw [T, ← tx_add, zero_add, add_zero],
      Matrix.mulVec_add, H.jac_T _ (H.head h), H.ball_spot h, (H.dil _ h).jac, mul_smul]
    rw [← tx_smul, ← tx_add, ← tx_smul, spot, spot, smul_add, add_zero]
  · have r : rad (spot S v) ≤ 1/2 := by
      rw [spot, rad_smul, abs_of_pos (inv_pos.mpr H.Y_pos), inv_mul_le_iff₀ H.Y_pos]
      darith [hv, H.Y_large]
    apply lt_of_le_of_lt (rad_add_le _ _)
    rw [rad_neg]
    rarith [r, H.minuscule h]

variable [ChangeAPI]

lemma launch_energy (t : ℝ) (hx : Small x) (p : V 3) :
    energy (gi S.g) t (x, p) = S.Y * rad p * (1 + spot S x ⬝ᵥ -dir p) := by
  have ha := H.pane_at (tx t x) (H.head hx)
  have hd := H.dil t hx
  have he := change_dot ha p T
  rw [H.jac_T _ (H.head hx), ha.push_dilation hd,
    show flat _ = eta 4 from rfl, WaveFrame.wav_eta, H.ball_spot hx,
    rad_smul, abs_of_pos (inv_pos.mpr hd.pos)] at he
  rw [T, Bichar.dot_tx, dotProduct_zero, add_zero, mul_one, dotProduct_smul,
    tx_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, Bichar.dot_tx, sp_tx, tx_zero, mul_one,
    dotProduct_neg, hd.sign, one_mul, mul_inv, inv_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at he
  rw [energy, cov]
  dsimp only
  rw [he, dotProduct_comm p _, mul_assoc _ (rad p), mul_add (rad p), mul_one,
    ← smul_eq_mul (rad p), ← dotProduct_smul, smul_neg, rad_smul_dir, dotProduct_neg]

lemma positive_energy (t : ℝ) (hx : Small x) (hp : p ≠ 0) :
    0 < energy (gi S.g) t (x, p) := by
  rw [H.launch_energy t hx]
  exact mul_pos (mul_pos H.Y_pos (rad_pos_iff.mpr hp)) (impact_pos (H.minuscule hx) (unit hp).le)

lemma launch (t : ℝ) (hx : Small x) (hp : p ≠ 0) :
    Flux (gi S.g) t (x, p) (charge S x p) := by
  refine ⟨(H.positive_energy t hx hp).ne', ?_, impact_safe (H.minuscule hx) (unit hp).le⟩
  rw [abs_of_pos (H.positive_energy t hx hp), H.launch_energy t hx,
    charge, impact, smul_smul, mul_inv_cancel_right₀ (impact_pos (H.minuscule hx) (unit hp).le).ne',
    spot, smul_cross, smul_smul, mul_comm _ (rad p), mul_inv_cancel_right₀ H.Y_pos.ne',
    ← map_smul, smul_neg, rad_smul_dir, map_neg]
  rfl

end Light

/-! ## Rays and endpoints -/

def lapse (s t : ℝ) := exp (-s) / exp (-t) - 1

lemma lapse_ne (ht : t ≠ s) : lapse s t ≠ 0 := by
  rwa [lapse, Ne, sub_eq_zero, div_eq_one_iff_eq (Real.exp_pos _).ne',
    Real.exp_strictMono.injective.eq_iff, neg_inj, eq_comm]

abbrev Way (σ s t : ℝ) := |σ| = 1 ∧ 0 ≤ σ * (t - s)

lemma ahead (h : s ≤ t) : Way 1 s t := ⟨abs_one, by simpa⟩
lemma behind (h : t ≤ s) : Way (-1) s t := ⟨by simp, by simpa⟩

lemma Way.cases (h : Way σ s t) : (σ = 1 ∧ s ≤ t) ∨ (σ = -1 ∧ t ≤ s) := by
  rcases (abs_eq zero_le_one).mp h.1 with rfl|rfl
  · exact .inl ⟨rfl, by simpa using h.2⟩
  · exact .inr ⟨rfl, by simpa using h.2⟩

lemma Way.sub (h : Way σ s t) {u} (hu : u ∈ uIcc s t) : Way σ s u := by
  rcases h.cases with ⟨rfl, hs⟩|⟨rfl, hs⟩
  · rw [uIcc_of_le hs] at hu; exact ahead hu.1
  · rw [uIcc_of_ge hs] at hu; exact behind hu.2

lemma Way.sign (h : Way σ s t) : 0 ≤ σ * lapse s t := by
  rcases h.cases with ⟨rfl, hs⟩|⟨rfl, hs⟩
  · rwa [one_mul, lapse, sub_nonneg, one_le_div (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
  · rwa [neg_one_mul, neg_nonneg, lapse, sub_nonpos, div_le_one (Real.exp_pos _),
      Real.exp_le_exp, neg_le_neg_iff]

/-- Description of an endpoint `z` of a ray from the central tube.
`k`: relative lapse in the flat case. `v`: negative starting unit momentum.
`σ`: time direction. -/
structure Report (S : Stage) (σ k : ℝ) (x v z : V 3) : Prop where
  bound : rad z ≤ 0.17
  head : Head S z → ball S z - spot S x = k • (v + spot S x)
  angle : Outer S z → σ • dir z = arcAt S σ (y S z) x v

abbrev inside := belt (Iio 0.14)

abbrev Run (S : Stage) := Through (gi S.g) inside
abbrev fly (S : Stage) := ray (gi S.g)
abbrev endpt (S : Stage) (s : ℝ) (e : Phase) (t : ℝ) := (fly S s e t).1

lemma Run.rad_lt (ht : Run S s e t) : rad (endpt S s e t) < 0.14 := belt_tx.mp ht.finish
lemma Run.bound (ht : Run S s e t) : rad (endpt S s e t) ≤ 0.17 :=
  ht.rad_lt.le.trans (by norm_num)

abbrev mark (S : Stage) (σ : ℝ) (j : V 3) (z : V 3) :=
  ink (profile S) σ j (y S z) (dir z)

namespace Light

variable (H : Light rho gap S n)
include H

lemma lit (ht : Run S s e t) (ho : Outer S (endpt S s e t)) :
    (east S).Lit (gi S.g) t (fly S s e t) :=
  ⟨(chamber_i H.toValid).fits ht.rad_lt (H.nz ho), ht.lives.finish⟩

lemma zone_i (hx : Outer S x) (hr : rad x < 0.14) : y S x < S.Y - S.h :=
  H.i_zone ((H.radius_height (rad_pos_iff.mpr (H.nz hx))).trans_le
    (hr.le.trans (by norm_num)))

abbrev rateI (S : Stage) (s : ℝ) (e : Phase) (t : ℝ) :=
  (east S).speed (gi S.g) t (fly S s e t)

lemma mark_i (ht : Run S s e t) (ho : Outer S (endpt S s e t))
    {j} (hf : Flux (gi S.g) s e j) (hs : σ * rateI S s e t = |rateI S s e t|) :
    HasDerivAt (fun u => mark S σ j (endpt S s e u)) 0 t :=
  let hl := H.lit ht ho
  hl.ink_deriv ht.lives (hf.through (chamber_i H.toValid) ht)
    H.toY (H.y_mem ho ht.bound) (profile_i H.toDry (H.zone_i ho ht.rad_lt))
    (hl.speed_deriv ht.lives) hs

variable [ChangeAPI]

lemma crosses (hx : Small e.1) (ht : Run S s e t) :
    Crosses s t (S.radius (-7)) (fun u => rad (endpt S s e u)) where
  below := by rw [endpt, fly, ray_self]; exact H.inner hx
  cont := fun _ hu => (continuous_rad.continuousAt.comp
    (ht.lives.sub hu).deriv.continuousAt.fst).continuousWithinAt
  slope {u} hu ho := by
    have h : Run S s e u := ht.sub hu
    refine ⟨_, ?_, rad_deriv h.lives (H.nz ho)⟩
    exact right_ne_zero_of_mul ((H.lit h ho).speed_ne
      ((H.launch s hx h.lives.start.2).through (chamber_i H.toValid) h) H.toY
      (H.y_mem ho h.bound) (profile_i H.toDry (H.zone_i ho h.rad_lt)))

lemma direction (hx : Small e.1) (ht : Run S s e t) (ho : Outer S (endpt S s e t)) :
    (s < t ∧ 0 < rateI S s e t) ∨ (t < s ∧ rateI S s e t < 0) := by
  have hd := dh_i H.toValid (rad_pos_iff.mpr (H.nz ho)) (H.zone_i ho ht.rad_lt)
  rcases (H.crosses hx ht).direction ho (rad_deriv ht.lives (H.nz ho)) with h|h
  · exact .inl ⟨h.1, mul_pos hd h.2⟩
  · exact .inr ⟨h.1, mul_neg_of_pos_of_neg hd h.2⟩

lemma head_eq (hx : Small e.1) (ht : Run S s e t) (hh : Head S (endpt S s e t)) :
    ball S (endpt S s e t) - spot S e.1 = lapse s t • (-dir e.2 + spot S e.1) := by
  have hs : Through (gi S.g) {z | Head S (sp z)} s e t :=
    ⟨ht.lives, fun u hu => (H.crosses hx ht).below_of_end H.lip.le hh hu⟩
  have h := straight (hs.map H.pane_at).lives
  rw [hs.ray_map H.pane_at] at h
  simp only [Change.phase, Change.time] at h
  rw [(H.pane_at _ hs.start).push_dilation (H.dil _ hx),
    dir_smul (inv_pos.mpr (H.dil _ hx).pos)] at h
  simp only [pane, mink, ← tx_smul, sp_tx, tx_zero, H.ball_spot hx,
    mul_neg_one, neg_sub_neg] at h
  apply smul_right_injective _ (Real.exp_pos (-t)).ne'
  dsimp only
  rw [smul_smul, lapse, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_pos _).ne', smul_sub]
  change exp (-t) • ball S (ray _ _ _ _).1 - _ = _
  rw [sub_eq_iff_eq_add.mp h]
  module

lemma report (hx : Small e.1) (ht : Run S s e t) (w : Way σ s t) :
    Report S σ (lapse s t) e.1 (-dir e.2) (endpt S s e t) := by
  refine ⟨ht.bound, H.head_eq hx ht, fun ho => ?_⟩
  obtain ⟨u, hu, hr⟩ := (H.crosses hx ht).hit ho
  let f v := endpt S s e v
  change rad (f u) = _ at hr
  let j := charge S e.1 e.2
  have hy : y S (f u) = -7 := by rw [y, hr, H.height_radius]
  have hp := ht.lives.start.2
  have key : mark S σ j (f t) = mark S σ j (f u) := by
    refine const_uIcc (f := fun v => mark S σ j (f v)) ?_
    intro v hv
    have hv' := uIcc_subset_uIcc_right hu hv
    have hvo : Outer S (f v) := hr.ge.trans ((H.crosses hx ht).tail hu hr.ge hv)
    refine H.mark_i (ht.sub hv') hvo (H.launch s hx hp) ?_
    have hd := H.direction hx (ht.sub hv') hvo
    rcases (w.sub hv').cases with ⟨rfl, h⟩|⟨rfl, h⟩
    · rw [one_mul, abs_of_pos (hd.resolve_right fun h' => h.not_gt h'.1).2]
    · rw [neg_one_mul, abs_of_neg (hd.resolve_left fun h' => h.not_gt h'.1).2]
  rw [mark, mark, hy, ink_base, ink_eq] at key
  change σ • dir (f t) = _
  rw [key, ← spin_smul]
  apply congrArg (spin _)
  have hb : (1/6:ℝ) • dir (f u) = spot S e.1 + lapse s u • (-dir e.2 + spot S e.1) := by
    have h : ball S (f u) - spot S e.1 = _ := H.head_eq hx (ht.sub hu) (hr.trans_lt H.lip)
    rw [ball, hy] at h
    norm_num at h ⊢
    rw [sub_eq_iff_eq_add.mp h, add_comm]
  rw [initial_eq (H.minuscule hx) (unit hp) w.1 (w.sub hu).sign,
    ← hb, smul_smul, mul_assoc]
  · norm_num
  · rw [← hb, rad_smul, rad_dir (H.nz hr.ge)]
    norm_num

end Light

/-! ## Differential criteria -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma still {z : ℝ → E} {f : E → F}
    (hf : DifferentiableAt ℝ f (z t)) (hz : HasDerivAt z 0 t) :
    HasDerivAt (fun t => f (z t)) 0 t :=
  (hf.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv (map_zero _)

/-- Swap in a path agreeing to first order. -/
lemma freeze {z z' : ℝ → E} {f : E → F} {d : E} {v : F}
    (hf : DifferentiableAt ℝ f (z t)) (hz : HasDerivAt z d t)
    (hz' : HasDerivAt z' d t) (he : z t = z' t)
    (hd : HasDerivAt (fun t => f (z t)) v t) :
    HasDerivAt (fun t => f (z' t)) v t :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq t hz' he).congr_deriv
    ((hf.hasFDerivAt.comp_hasDerivAt t hz).unique hd)

end

lemma Clear.stable {f : V 3 → V 3} (h : Clear f) {N : ℝ → V 3} {w}
    (hn : HasDerivAt N w t) (hu : rad (N t) = 1) (hf : DifferentiableAt ℝ f (N t))
    (hd : HasDerivAt (fun t => f (N t)) 0 t) : w = 0 :=
  h.slope hu (by rw [(hf.hasFDerivAt.comp_hasDerivAt t hn).unique hd, map_zero])

def lift (p v : V 3) (t : ℝ) := p + t • v

@[simp]
lemma lift_zero (p v : V 3) : lift p v 0 = p := by simp [lift]

lemma dlift (p v : V 3) : HasDerivAt (lift p v) v 0 :=
  (((hasDerivAt_id' 0).smul_const _).const_add _).congr_deriv (one_smul _ _)

lemma dvert (e : Phase) (v) :
    HasDerivAt (fun t => (e.1, lift e.2 v t)) (0, v) 0 :=
  (hasDerivAt_const 0 _).prodMk (dlift _ _)

lemma dneg (hp : p ≠ 0) (v) :
    HasDerivAt (fun t => -dir (lift p v t)) (-fderiv ℝ dir p v) 0 :=
  ((differentiableAt_dir hp).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dlift _ _) (by simp)).neg

lemma test_zero (hp : p ≠ 0) {v} (hv : p ⬝ᵥ v = 0) (hw : -fderiv ℝ dir p v = 0) : v = 0 := by
  rwa [fderiv_dir hp, dir, smul_dotProduct, hv, smul_zero, zero_smul, sub_zero, neg_eq_zero,
    smul_eq_zero, or_iff_right (inv_ne_zero (rad_pos_iff.mpr hp).ne')] at hw

lemma dpos {g : Met} (ht : Lives g s e t) {v}
    (hz : (phaseD (ray g) s e t (0, v)).1 = 0) :
    HasDerivAt (fun u => (ray g s (e.1, lift e.2 v u) t).1) 0 0 := by
  rw [← hz]
  exact ((phaseD_deriv ht.cd1).comp_hasDerivAt_of_eq 0 (dvert _ _) (by simp)).fst

namespace Light

variable {k : ℝ} (H : Light rho gap S n)
include H

lemma dArc {u} (hu : u ∈ Icc (-7) S.Y) (hx : Small x) (hp : rad p = 1) (σ : ℝ) :
    DifferentiableAt ℝ (arcAt S σ u x) p :=
  ((H.toY.cd_arc hu (H.minuscule hx) hp.le σ).differentiableAt_one).comp
    (f := fun v => (u, spot S x, v)) p ((differentiableAt_const u).prodMk
      ((differentiableAt_const (spot S x)).prodMk differentiableAt_id))

lemma inj (hx : rad x ≤ rho) (hs : |σ| = 1) (hk : k ≠ 0)
    {z p p'} (h : Report S σ k x p z) (h' : Report S σ k x p' z)
    (hp : rad p = 1) (hp' : rad p' = 1) : p = p' := by
  by_cases ho : Outer S z
  · exact (H.fine.clear hx (H.y_mem ho h.bound) hs).inj hp hp'
      ((h.angle ho).symm.trans (h'.angle ho))
  · have hh : Head S z := (lt_of_not_ge ho).trans H.lip
    exact add_right_cancel (smul_right_injective _ hk ((h.head hh).symm.trans (h'.head hh)))

lemma stable (hx : rad x ≤ rho) (hs : |σ| = 1) (hk : k ≠ 0)
    {N z : ℝ → V 3} {w} (hn : HasDerivAt N w t) (hu : rad (N t) = 1)
    (hz : HasDerivAt z 0 t) (h : ∀ᶠ u in 𝓝 t, Report S σ k x (N u) (z u)) : w = 0 := by
  have ht := h.self_of_nhds
  have hc := continuous_rad.continuousAt.comp hz.continuousAt
  by_cases hh : Head S (z t)
  · refine (smul_eq_zero.mp (((hn.add_const (spot S x)).const_smul k).unique
      (((still (H.diff_ball hh) hz).sub_const (spot S x)).congr_of_eventuallyEq ?_))).resolve_left hk
    filter_upwards [h, hc.eventually (gt_mem_nhds hh)] with u hr hb
    exact (hr.head hb).symm
  have hr := H.lip.trans_le (le_of_not_gt hh)
  have hy := H.y_mem hr.le ht.bound
  have ne := H.nz hr.le
  refine (H.fine.clear hx hy hs).stable hn hu (H.dArc hy (H.tiny hx) hu _) ?_
  refine (freeze (z := fun u => (y S (z u), spot S x, N u))
    (z' := fun u => (y S (z t), spot S x, N u)) ((H.toY.cd_arc hy (H.minuscule (H.tiny hx)) hu.le σ).differentiableAt_one)
    ((still (H.diff_y ne) hz).prodMk ((hasDerivAt_const _ _).prodMk hn))
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hn)) rfl ?_ :)
  refine (((still (differentiableAt_dir ne) hz).const_smul σ).congr_deriv
    (smul_zero _)).congr_of_eventuallyEq ?_
  filter_upwards [h, hc.eventually (lt_mem_nhds hr)] with u hr' hzu
  exact (hr'.angle (le_of_lt hzu)).symm

lemma lens {g : Met} {z : V 3 → V 3} (hx : rad x ≤ rho)
    (hs : |σ| = 1) (hk : k ≠ 0) (ht : Lives g s e t)
    (hz : DifferentiableAt ℝ z (ray g s e t).1)
    (h : ∀ᶠ p in 𝓝 e.2, Report S σ k x (-dir p) (z (ray g s (e.1, p) t).1)) :
    Lens g s e t := by
  intro v hv he
  have htend : Tendsto (lift e.2 v) (𝓝 0) (𝓝 e.2) := by
    simpa using (dlift e.2 v).continuousAt.tendsto
  exact test_zero ht.start.2 hv (H.stable hx hs hk (dneg ht.start.2 v)
    (by rw [lift_zero]; exact unit ht.start.2)
    (still (f := z) (by rw [lift_zero]; exact hz) (dpos ht he)) (htend.eventually h))

lemma i_lens [ChangeAPI] (hx : rad e.1 ≤ rho) (ht : Run S s e t)
    (ne : t ≠ s) : Lens (gi S.g) s e t := by
  obtain ⟨σ, w⟩ : ∃ σ, Way σ s t :=
    (le_total s t).elim (fun h => ⟨_, ahead h⟩) fun h => ⟨_, behind h⟩
  refine H.lens hx w.1 (lapse_ne ne) ht.lives differentiableAt_id ?_
  filter_upwards [(continuousAt_const.prodMk
    ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)).eventually
    (ht.eventually (open_belt isOpen_Iio))] with p hp
  exact H.report (e := (e.1, p)) (H.tiny hx) hp w

end Light

/-! ## Labels, crossing rank -/

abbrev Legacy (S : Stage) := hI.label (gi S.g)

lemma shell_run (ht : Through (gi S.g) (shell 0 Sector.R) s e t) : Run S s e t :=
  ht.mono (fun _ hz => hz.2.trans_lt (by norm_num [Sector.R]))

lemma base_gap (hx : Small x) (t) : hI.gap (tx t x) < 0 :=
  sub_neg.mpr (hx.trans (show (0.003:ℝ)<0.1 by norm_num))

lemma base_rad (hx : Small x) : rad x ≤ Sector.R :=
  hx.le.trans (by norm_num [Sector.R])

namespace Light

variable (H : Light rho gap S n)
include H

open Geometry.Sheet

variable [RayAPI] [BasinAPI] [CSSAPI]

lemma home : hI.Arena (gi S.g) 1 Sector.R S.shot.κ := arena H.toValid zero_lt_one

omit H [RayAPI] [BasinAPI] [CSSAPI] in
lemma limit_rad (ha : hI.Approaches (gi S.g) s e) :
    Tendsto (fun t => rad (endpt S s e t)) atBot (𝓝 0.1) := by
  have h : Tendsto (fun t => rad (endpt S s e t) - 0.1) atBot (𝓝 0) := ha.defect.fst_nhds
  simpa using h.add_const 0.1

variable [LabelAPI]

lemma limit (ha : hI.Approaches (gi S.g) s e) :
    Tendsto (fun t => (y S (endpt S s e t), dir (endpt S s e t))) atBot
      (𝓝 (S.c, Legacy S s e)) := by
  refine Tendsto.prodMk_nhds ?_ ((H.home.labeling.project_tends ha).congr' ?_)
  · rw [← H.height_c]
    exact (H.height_cd (by norm_num)).continuousAt.tendsto.comp (limit_rad ha)
  · filter_upwards [(limit_rad ha).eventually (lt_mem_nhds
      (by norm_num : (0:ℝ)<0.1))] with t ht
    exact ((ring_i H.toValid).step t (angle _) s (rad_angle _)).trans
      (angle_eq_dir (rad_pos_iff.mp ht))

lemma label_at (ha : hI.Approaches (gi S.g) s e) (t) :
    hI.labelAt (gi S.g) s e t = Legacy S s e :=
  (ring_i H.toValid).step _ _ _ (H.home.labeling.label_unit ha)

lemma label_diff (ha : hI.Approaches (gi S.g) s e) : DifferentiableAt ℝ (Legacy S s) e :=
  (H.home.labeling.label_cd ha).differentiableAt_one.comp (f := fun v => (s, v))
    e ((differentiableAt_const _).prodMk differentiableAt_id)

variable [ChangeAPI]

lemma legacy (s) (hx : Small e.1) (hp : e.2 ≠ 0) :
    -Legacy S s e = arcAt S (-1) S.c e.1 (-dir e.2) := by
  have ha := H.home.approaches s (base_rad hx) hp
  have hl := H.limit ha
  have lim : Tendsto (fun t => arcAt S (-1) (y S (endpt S s e t)) e.1 (-dir e.2)) atBot
      (𝓝 (arcAt S (-1) S.c e.1 (-dir e.2))) :=
    ((H.toY.cd_arc H.c_mem (H.minuscule hx) (unit hp).le (-1)).continuousAt.tendsto.comp
      (hl.fst_nhds.prodMk_nhds tendsto_const_nhds) :)
  refine tendsto_nhds_unique hl.snd_nhds.neg (lim.congr' ?_)
  filter_upwards [(limit_rad ha).eventually (lt_mem_nhds H.base_lt),
    eventually_le_atBot s] with t ho ht
  exact ((H.report hx (shell_run (H.home.through_past (base_rad hx) hp t ht))
    (behind ht)).angle (le_of_lt ho)).symm.trans (neg_one_smul _ _)

lemma rank (hx : rad e.1 ≤ rho) (hp : e.2 ≠ 0) : hI.SkyRank (gi S.g) s e := by
  intro v hv hz
  have hr := H.tiny hx
  have ha := H.home.approaches s (base_rad hr) hp
  refine test_zero hp hv ((H.fine.clear hx H.c_mem
    (show |(-1:ℝ)| = 1 by simp)).stable (dneg hp v)
      (by rw [lift_zero]; exact unit hp)
      (by rw [lift_zero]; exact H.dArc H.c_mem hr (unit hp) _) ?_)
  refine (((((H.label_diff ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dvert e v)
    (by simp)).congr_deriv hz).neg).congr_deriv neg_zero).congr_of_eventuallyEq ?_
  filter_upwards [(dlift e.2 v).continuousAt.eventually_ne (by simpa using hp)]
    with t ht
  exact (H.legacy (e := (e.1, lift e.2 v t)) s hr ht).symm

private lemma pair (hr : rad e.1 = 0.1) (hle : s ≤ t)
    (h : Run S t e s) (hx : Small (endpt S t e s)) :
    let z := fly S t e s
    dir e.1 = arcAt S 1 S.c z.1 (-dir z.2) ∧
    -Legacy S t e = arcAt S (-1) S.c z.1 (-dir z.2) := by
  have ha := H.home.approaches t (show rad e.1 ≤ Sector.R from
    hr.trans_le (by norm_num [Sector.R])) h.lives.start.2
  have eq : Legacy S s (fly S t e s) = Legacy S t e :=
    (H.home.labeling.label_ray ha h.lives).trans (H.label_at ha s)
  refine ⟨?_, eq ▸ H.legacy (e := fly S t e s) s hx h.lives.finish.2⟩
  have he := H.report (e := fly S t e s) hx h.rev (ahead hle)
  rw [show endpt _ _ _ _ = e.1 from congrArg Prod.fst h.lives.back] at he
  have he' := he.angle (H.base_lt.le.trans hr.ge)
  rw [one_smul, y, hr, H.height_c] at he'
  exact he'

/-- Vertical rank not only at the vertex but at the outgoing-sheet crossing.
A vertical variation there doesn't move the meeting angle; a degeneracy
of label rank would thus annihilate both the meeting angle and past
label. Transport back to the central tube and use joint rank. -/
private lemma rank_extra (hr : rad e.1 = 0.1) (hle : s ≤ t)
    (h : Run S t e s) (hx : rad (endpt S t e s) ≤ rho) :
    hI.SkyRank (gi S.g) t e := by
  intro v hv hz
  let start u := (e.1, lift e.2 v u)
  have r0 : e = start 0 := by simp [start]
  have de : HasDerivAt start (0, v) 0 := dvert e v
  have ct : Tendsto start (𝓝 0) (𝓝 e) := r0.symm ▸ de.continuousAt.tendsto
  let f u := fly S t (start u) s
  let z := fly S t e s
  let w := phaseD (fly S) t e s (0, v)
  have f0 : f 0 = z := congrArg (fun e => fly S t e s) r0.symm
  have df : HasDerivAt f w 0 :=
    (phaseD_deriv h.lives.cd1).comp_hasDerivAt_of_eq 0 de r0
  have dn : HasDerivAt (fun u => -dir (f u).2) (-fderiv ℝ dir z.2 w.2) 0 :=
    ((differentiableAt_dir h.lives.finish.2).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (show HasDerivAt (fun u => (f u).2) w.2 0 from df.snd)
      (congrArg Prod.snd f0.symm)).neg
  have taut : z.2 ⬝ᵥ w.1 = 0 := (h.lives.taut_ray (0, v)).trans (dotProduct_zero _)
  have pair : ∀ᶠ u in 𝓝 0,
      dir e.1 = arcAt S 1 S.c (f u).1 (-dir (f u).2) ∧
      -Legacy S t (start u) = arcAt S (-1) S.c (f u).1 (-dir (f u).2) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds (ct.prodMk_nhds tendsto_const_nhds)).eventually
      (h.eventually (open_belt isOpen_Iio)),
      (continuous_rad.continuousAt.comp df.continuousAt.fst).eventually
        (gt_mem_nhds (show rad (f 0).1 < 0.003 from f0.symm ▸ (show Small z.1 from H.tiny hx)))] with u hu hsmall
    exact H.pair (e := start u) hr hle hu hsmall
  have ha := H.home.approaches t (hr.trans_le (by norm_num [Sector.R])) h.lives.start.2
  have dh := (((H.label_diff ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 de r0).congr_deriv hz).neg
  have dup := (H.fine.duplex hx) (X := fun u => (f u).1) (N := fun u => -dir (f u).2)
    (v := w.1) (congrArg Prod.fst f0) (by rw [f0]; exact unit h.lives.finish.2)
    df.fst dn (by rw [f0, neg_dotProduct, dir, smul_dotProduct, taut, smul_zero, neg_zero])
    ((hasDerivAt_const 0 (dir e.1)).congr_of_eventuallyEq (pair.mono fun _ h => h.1.symm))
    ((dh.congr_deriv neg_zero).congr_of_eventuallyEq (pair.mono fun _ h => h.2.symm))
  have d0 : fderiv ℝ normed z w = 0 := by
    rw [fderiv_normed h.lives.finish.2]
    exact Prod.ext dup.1 (neg_eq_zero.mp dup.2)
  obtain ⟨c, hc⟩ := (fderiv_normed_eq_zero h.lives.finish.2 _).mp d0
  exact congrArg Prod.snd (eq_zero_of_tangent_radial (Y := (0, v)) hv
    ((h.lives.phaseD_eq_radial _ _).mp hc))

private lemma crossing (hx : rad e.1 ≤ rho)
    (ht : Through (gi S.g) (shell 0 Sector.R) s e t)
    (hz : hI.gap (tx t (endpt S s e t)) = 0) :
    hI.SkyRank (gi S.g) t (pRay (gi S.g) s e t) := by
  have hr : rad (endpt S s e t) = 0.1 := sub_eq_zero.mp hz
  have hit := H.home.hit_spec (e := e) (base_gap (H.tiny hx) s) ht.lives.start.2
  have hle : s ≤ t := le_of_not_gt fun h =>
    (hit.2.2.2.2 t ht).1 (h.trans hit.1) |>.ne hz
  have hy : rad (endpt S s e t) ≤ Sector.R := hr.trans_le (by norm_num [Sector.R])
  have ha := H.home.approaches t hy ht.lives.finish.2
  refine (H.home.labeling.rank_rescale ha (inv_pos.mpr (rad_pos_iff.mpr ht.lives.finish.2))).mpr
    (H.rank_extra hr hle (shell_run ht.rev) ?_)
  rwa [endpt, fly, ht.lives.back]

omit [RayAPI] [BasinAPI] [CSSAPI] [LabelAPI] in
private lemma no_self (hx : Small e.1) (ht : Run S s e t) (hne : t ≠ s) :
    endpt S s e t ≠ e.1 := by
  intro he
  have h := H.head_eq hx ht (by rw [he]; exact H.head hx)
  rw [he, H.ball_spot hx, sub_self] at h
  have eq := neg_add_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left (lapse_ne hne))
  have hu := rad_dir ht.lives.start.2
  rw [eq] at hu
  exact (H.minuscule hx).not_ge (le_trans (by norm_num) hu.ge)

omit H [RayAPI] [BasinAPI] [CSSAPI] [LabelAPI] [ChangeAPI] in
private lemma nz_unit (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

lemma rail (hx : rad x ≤ rho) : hI.Rail (gi S.g) Sector.R x := fun s =>
  { gap := base_gap (H.tiny hx) s
    time := H.wide (tx s x) hx 0 (by rw [rad_zero]; norm_num)
    rank := fun _ hp => H.rank hx (nz_unit hp)
    lens := fun _ _ _ hn h => H.i_lens hx (shell_run h) hn
    no_self := fun _ _ _ hn h => H.no_self (H.tiny hx) (shell_run h) hn
    crossing := fun _ _ _ => H.crossing hx }

end Light

/-! ## Sector clearance -/

namespace Light

variable {u z : V 4} (H : Light rho gap S n)
include H

lemma offset_far (hs : |σ| = 1) {b} (hb : b ∈ Icc (-7) S.c) (hz : rad x = 1) :
    ∃ x', rad x' ∈ Ioo 0 rho ∧ ∀ v, rad v = 1 →
      x = arcAt S σ b x' v → 0 < ok gap x' v := by
  let a := σ * (S.Y⁻¹ * b)
  have ha : a ∈ Icc (-1) (1 - min S.δ (1/2)) := by
    have hb' : |b| ≤ S.c := abs_le.mpr ⟨le_trans (by rarith [H.c_large]) hb.1, hb.2⟩
    have hratio : S.Y⁻¹ * |b| ≤ 1 - S.δ := by
      rw [inv_mul_le_iff₀ H.Y_pos]
      exact hb'.trans (by rarith [H.double.length_ratio])
    have bound : |a| ≤ 1 - S.δ := by
      unfold a
      rwa [abs_mul, hs, one_mul, abs_mul, abs_of_pos (inv_pos.mpr H.Y_pos)]
    exact ⟨le_trans (by rarith [H.δ_pos]) (abs_le.mp bound).1,
      (abs_le.mp bound).2.trans (sub_le_sub_left (min_le_left _ _) _)⟩
  obtain ⟨x', hx, h⟩ := H.ap.far a ha x hz
  exact ⟨x', hx, fun v hv he => h v hv (by
    rw [he]
    exact H.fine.predict hx.2.le ⟨hb.1, hb.2.trans H.c_hi.le⟩ hs hv)⟩

variable [ChangeAPI]

lemma incidence (hs : |σ| = 1) (hx : rad (sp u) ≤ rho)
    (hi : Incidence (gi S.g) Sector.R σ u p z) :
    Report S σ (lapse (u 0) (z 0)) (sp u) (-p) (sp z) := by
  rw [← hi.pos]
  simpa only [dir_eq hi.unit] using H.report (e := (sp u, p)) (H.tiny hx)
    (shell_run hi.through) ⟨hs, hi.sign⟩

lemma finite (hs : |σ| = 1) (hg : hI.gap z ≤ 0) :
    ∃ x, rad x ∈ Ioo 0 rho ∧ ∀ s p, Incidence (gi S.g) Sector.R σ (tx s x) p z →
      0 < ok gap x (-p) ∧ 0 < |z 0 - s| := by
  by_cases ho : Outer S (sp z)
  · have hy : y S (sp z) ∈ Icc (-7) S.c :=
      ⟨(H.radius_le (rad_pos_iff.mpr (H.nz ho))).mp ho,
      (H.le_radius (rad_pos_iff.mpr (H.nz ho))).mp (by rw [H.radius_c]; exact sub_nonpos.mp hg)⟩
    obtain ⟨x, hx, h⟩ := H.offset_far hs hy (x := σ • dir (sp z))
      (by rw [rad_smul, hs, rad_dir (H.nz ho), one_mul])
    refine ⟨x, hx, fun s p hi =>
      ⟨h _ ((rad_neg p).trans hi.unit) ((H.incidence hs (u := tx s x) hx.2.le hi).angle ho),
        abs_pos.mpr (sub_ne_zero.mpr fun he => ?_)⟩⟩
    have hp := hi.pos
    rw [he, tx_zero, ray_self, sp_tx] at hp
    have he' : x = sp z := hp
    rw [← he'] at ho
    exact (H.inner (H.tiny hx.2.le)).not_ge ho
  · obtain ⟨x, hx, h⟩ := H.offset σ hs (ball S (sp z))
    refine ⟨x, hx, fun s p hi => ?_⟩
    have w : Way σ s (z 0) := ⟨hs, hi.sign⟩
    obtain ⟨yes, ne⟩ := h (-p) ((rad_neg p).trans hi.unit) _ w.sign
      ((H.incidence hs (u := tx s x) hx.2.le hi).head ((lt_of_not_ge ho).trans H.lip))
    exact ⟨yes, abs_pos.mpr (sub_ne_zero.mpr fun he => ne (by
      rw [he, lapse, div_self (Real.exp_pos _).ne', sub_self]))⟩

variable [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI] [Sheet.LabelAPI]

lemma sector : Sector.I rho (ok gap) hI (gi S.g) where
  rail _ hx := H.rail hx
  outgoing z hx p z' hi hg := by
    have r : rad (sp z') = 0.1 := sub_eq_zero.mp hg
    have ho := H.base_lt.le.trans r.ge
    have he := (H.incidence abs_one hx hi).angle ho
    rw [one_smul, y, r, H.height_c] at he
    rw [angle_eq_dir (H.nz ho), he, ← sub_neg_eq_add]
    exact (H.fine.clear hx H.c_mem abs_one).close ((rad_neg p).trans hi.unit)
  incoming s x hx p hp := by
    have e := H.legacy (e := (x, p)) s (H.tiny hx) (nz_unit hp)
    dsimp only at e
    rw [dir_eq hp] at e
    change rad (Legacy S s (x, p) - p) < _
    rw [← rad_neg, neg_sub', e]
    exact (H.fine.clear hx H.c_mem (by simp)).close ((rad_neg p).trans hp)
  spread := {
    finite := by
      intro σ hs z _ hg
      obtain ⟨x, hx, h⟩ := H.finite hs hg
      refine ⟨x, fun x' he => ?_⟩
      rw [sub_zero, sub_eq_zero.mp (rad_eq_zero.mp (le_antisymm he (rad_nonneg _)))]
      exact ⟨hx, h⟩
    infinite := by
      intro t θ hθ
      obtain ⟨x, hx, h⟩ := H.offset_far (by simp : |(-1:ℝ)|=1)
        (right_mem_Icc.mpr H.c_mem.1) ((rad_neg θ).trans hθ)
      refine ⟨x, fun x' he => ?_⟩
      rw [sub_zero, sub_eq_zero.mp (rad_eq_zero.mp (le_antisymm he (rad_nonneg _)))]
      refine ⟨hx, fun s _ p hp he => h _ ((rad_neg p).trans hp) ?_⟩
      rw [← he, H.label_at (H.home.approaches (e := (x, p)) s
        (base_rad (H.tiny hx.2.le)) (nz_unit hp)),
        H.legacy (e := (x, p)) s (H.tiny hx.2.le) (nz_unit hp)]
      dsimp only
      rw [dir_eq hp] }

end Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact
