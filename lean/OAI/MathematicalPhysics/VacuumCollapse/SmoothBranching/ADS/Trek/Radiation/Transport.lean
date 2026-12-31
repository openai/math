module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.ToolChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radiation along the leg

We integrate the transport equation for the screened radiation of
the metric difference from the exterior. For the wave operator
decomposition we square the good derivatives
`∂ᵢ + angleᵢ ∂₀`. Along rays through a substantial portion of the
leg (shifted retarded times from 1 to a fraction of the bottom time),
we get agreement with the exit signal to better than any power of h,
through conormal derivatives, even after the long propagation time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions
open scoped Ultra.Auction Ultra.JPrice

/-! ### The wave identity -/

def good {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : V 4 → E) (p : V 4) :=
  pd i.succ f p + ang p i • pd 0 f p

section
variable {p : V 4}

lemma d_ang (hr : 0 < r p) : DifferentiableAt ℝ ang p :=
  (differentiableAt_dir (rad_pos_iff.mp hr)).comp p (differentiable_sp p)

lemma pd_ang (hr : 0 < r p) (i : Fin 3) (j : Fin 4) :
    pd j (fun q => ang q i) p =
    fderiv ℝ dir (sp p) (sp (Pi.single j 1)) i := by
  rw [pd_apply (d_ang hr)]
  exact congrFun ((pd_comp (differentiableAt_dir (rad_pos_iff.mp hr)) (differentiable_sp p)).trans
    (by rw [pd_sp])) i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma good_sq (hr : 0 < r p) (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    good i (good i f) p =
      pd i.succ (pd i.succ f) p +
      (2:ℝ) • ang p i • pd i.succ (pd 0 f) p +
      (ang p i * ang p i) • pd 0 (pd 0 f) p +
      ((r p)⁻¹ * (1 - ang p i * ang p i)) • pd 0 f p := by
  have dp (j) := (hf.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have da := differentiableAt_pi.mp (d_ang hr) i
  have e (j) : pd j (good i f) p = _ :=
    (pd_add (dp _) (da.smul (dp _))).trans
      (congrArg _ (pd_smul da (dp 0)))
  rw [good, e, e, pd_comm hf 0 i.succ, pd_ang hr, pd_ang hr]
  rw [sp_single_zero, map_zero, sp_single_succ, fderiv_dir (rad_pos_iff.mp hr),
    dotProduct_single, mul_one, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply, zero_smul]
  unfold ang r
  rw [zero_add, smul_add, smul_smul, two_smul]
  abel

lemma flat_wave (f : V 4 → E) :
    wavePrincipal (eta 4) f p =
      -(pd 0 (pd 0 f) p) + ∑ i : Fin 3, pd i.succ (pd i.succ f) p := by
  simp only [wavePrincipal, eta, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp

lemma waveL (hr : 0 < r p) (hf : ContDiffAt ℝ 2 f p) :
    (∑ i, good i (good i f) p) - wavePrincipal (eta 4) f p =
      (2:ℝ) • fderiv ℝ (pd 0 f) p (tx 1 (ang p)) + (2 / r p) • pd 0 f p := by
  have e : ∑ i, ang p i * ang p i = 1 :=
    show ang p ⬝ᵥ ang p = _ by
      rw [← rad_sq, ang, rad_dir (rad_pos_iff.mp hr), one_pow]
  simp only [good_sq hr hf, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, e,
    flat_wave, fderiv_apply_eq_sum_pd, @Fin.sum_univ_succ _ _ 3]
  norm_num only [tx_succ, tx_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [div_eq_mul_inv]
  rw [one_smul, smul_add, mul_comm (r p)⁻¹, two_smul _ (pd 0 (pd 0 f) p)]
  abel

end

/-! ### Screen -/

open Matrix

def screen (θ : V 3) : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := scrTF θ
      map_add' := by
        intro A B
        dsimp only [scrTF]
        have e : (A+B).submatrix Fin.succ Fin.succ =
            A.submatrix Fin.succ Fin.succ + B.submatrix Fin.succ Fin.succ := rfl
        rw [e, Matrix.mul_add, Matrix.add_mul, trace_add, add_div, add_smul]
        abel
      map_smul' := by
        intro c A
        dsimp only [scrTF, RingHom.id_apply]
        have e : (c • A).submatrix Fin.succ Fin.succ =
            c • A.submatrix Fin.succ Fin.succ := rfl
        rw [e, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc,
          smul_sub, smul_smul] }

section
variable {p : V 4}

def frame (p : V 4) : Mat 4 3 := of fun i j => LR.tangent j p i

def base : Mat 4 3 := (1 : Mat 4 4).submatrix id Fin.succ

lemma n_eq (p : V 4) : LR.n p = ((t p)⁻¹ * r p) • ang p := by
  rw [← smul_smul, ang, r, rad_smul_dir, LR.n]

lemma frame_proj (hr : 0 < r p) :
    frame p * scrProj (ang p) = base * scrProj (ang p) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [mul_apply, mul_apply]
    simp only [frame, of_apply, LR.tangent, tx_zero, base, submatrix_apply, id_eq,
      one_apply, ite_eq_right (Fin.succ_ne_zero _).symm, zero_mul, Finset.sum_const_zero]
    change (LR.n p ᵥ* scrProj (ang p)) j = 0
    rw [n_eq, smul_vecMul, scrProj, vecMul_sub, vecMul_one, vecMul_vecMulVec,
      ← rad_sq, ang, rad_dir (rad_pos_iff.mp hr), one_pow, one_smul, sub_self,
      smul_zero, Pi.zero_apply]
  · simp [mul_apply, frame, LR.tangent, base, one_apply, Pi.single_apply]

def slice (θ : V 3) (A : Mat 3 3) : Mat 3 3 :=
  let B := scrProj θ * A * scrProj θ
  B - (B.trace / 2) • scrProj θ

lemma submatrix_base (A : Mat 4 4) :
    A.submatrix Fin.succ Fin.succ = baseᵀ * (A * base) := by
  ext
  simp [base, mul_apply, one_apply]

lemma screen_slice (g : Rep) (hr : 0 < r p) :
    scrTF (ang p) (wavePrincipal (eta 4) g p) =
      slice (ang p) (of fun i j => projected i j g p) := by
  let A := wavePrincipal (eta 4) g p
  let P := scrProj (ang p)
  have e (T : Mat 4 3) : P * (Tᵀ * (A * T)) * P = (T * P)ᵀ * (A * (T * P)) := by
    have h : Pᵀ = P := by rw [show P = 1 - vecMulVec (ang p) (ang p) from rfl,
      transpose_sub, transpose_one, transpose_vecMulVec]
    simp only [transpose_mul, h, Matrix.mul_assoc]
  change scrTF (ang p) A = slice (ang p) ((frame p)ᵀ * (A * frame p))
  dsimp only [scrTF, slice]
  rw [submatrix_base, e, e, frame_proj hr]

end

/-! ### Transport equation along curves -/

def forcing (g : Rep) (p : V 4) :=
  (t p * r p / 2) • (scrTF (ang p) (∑ i, good i (good i g) p) -
    scrTF (ang p) (wavePrincipal (eta 4) g p))

def readout (g : Rep) (p : V 4) :=
  r p • scrTF (ang p) (pd 0 g p)

def sweep (S : ℝ) (p : V 4) (x : ℝ) :=
  outPt (spanTime S (t p) x) (ret p) (ang p)

def anchor (S : ℝ) (p : V 4) :=
  outPt S (ret p) (ang p)

def route (g : Rep) (S : ℝ) (p : V 4) (x : ℝ) :=
  (Real.log (t p) - Real.log S) • forcing g (sweep S p x)

lemma forcing_L {g : Rep} {q : V 4} (hr : 0 < r q) (hg : ContDiffAt ℝ 2 g q) :
    forcing g q = t q • (screen (ang q) (pd 0 g q) +
      r q • screen (ang q) (fderiv ℝ (pd 0 g) q (tx 1 (ang q)))) := by
  change (t q * r q / 2) • (screen _ _ - screen _ _) = _
  rw [← map_sub, waveL hr hg, map_add, map_smul, map_smul, smul_add,
    smul_smul, smul_smul,
    show t q * r q / 2 * (2 / r q) = t q by field_simp]
  rw [div_mul_cancel₀ _ two_ne_zero, smul_add, smul_smul, add_comm]

lemma sweep_deriv {g : Rep} {S : ℝ} {p : V 4} {x : ℝ} (hr : 0 < r p)
    (hlt : ret p < spanTime S (t p) x) (hg : ContDiffAt ℝ 2 g (sweep S p x)) :
    HasDerivAt (fun y => readout g (sweep S p y)) (route g S p x) x := by
  have θ := rad_dir (rad_pos_iff.mp hr)
  let s := spanTime S (t p) x * (Real.log (t p) - Real.log S)
  have ht := spanTime_deriv S (t p) x
  have h : HasDerivAt (sweep S p) (s • tx 1 (ang p)) x := by
    rw [← tx_smul, mul_one]
    exact ht.tx ((ht.sub_const _).smul_const _)
  have hr' : 0 < r (sweep S p x) := by
    rw [sweep, r_outPt hlt.le θ]
    exact sub_pos.mpr hlt
  have dg := ((hg.pd 0 (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have deriv := (ht.sub_const (ret p)).smul
    ((screen (ang p)).hasFDerivAt.comp_hasDerivAt x (dg.comp_hasDerivAt x h))
  rw [map_smul, map_smul] at deriv
  apply HasDerivAt.congr_of_eventuallyEq
  · convert deriv using 1
    rw [route, forcing_L hr' hg, sweep, t_outPt, r_outPt hlt.le θ, ang_outPt hlt θ]
    dsimp only [s, sweep, Function.comp_apply]
    rw [smul_smul, mul_comm, smul_add, smul_comm, add_comm]
  · filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    rw [readout, sweep, r_outPt (le_of_lt hy) θ, ang_outPt hy θ]
    rfl

open MeasureTheory
open Past.LR (chart)

/-- Regularity conditions for the integral along the rays. -/
def Can (g : Rep) (S : ℝ) (p : V 4) (x : ℝ) : Prop :=
  0 < r p ∧ 0 < t p ∧ ret p < spanTime S (t p) x ∧
    ContDiffAt ℝ 2 g (sweep S p x) ∧ ContinuousAt (route g S p) x

lemma ftc {g : Rep} {S : ℝ} {p : V 4} (hs : 0 < S)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ z : V 4 × ℝ in 𝓝 (0, x), Can g S (chart p z.1) z.2) :
    ∀ᶠ q in 𝓝 0,
      readout g (chart p q) - readout g (anchor S (chart p q)) =
        ∫ x in Icc (0:ℝ) 1, route g S (chart p q) x := by
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q x => Can g S (chart p q) x) h] with q hq
  have ht := (hq 0 ⟨le_rfl, zero_le_one⟩).2.1
  have hc : ContinuousOn (route g S (chart p q)) (Icc 0 1) :=
    fun x hx => (hq x hx).2.2.2.2.continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => readout g (sweep S (chart p q) x))]
  · rw [sweep, sweep, spanTime_zero hs, spanTime_one ht, outPt_self]
    rfl
  · rw [uIcc_of_le zero_le_one]
    intro x hx
    obtain ⟨hr, -, hlt, hg, -⟩ := hq x hx
    exact sweep_deriv hr hlt hg
  · exact hc.intervalIntegrable_of_Icc zero_le_one

/-! ### Price for forcing -/

lemma good_X {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : V 4 → E) (q : V 4) (ht : 0 < t q) :
    good i f q = LR.X i f q + ((ret q / t q) * ang q i) • pd 0 f q := by
  rw [good, LR.X, add_assoc, ← add_smul, n_eq, Pi.smul_apply, smul_eq_mul, ← add_mul]
  rw [show (t q)⁻¹ * r q + ret q / t q = 1 by rw [ret_eq]; field_simp; ring, one_mul]

lemma good_cj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {p : Hy (V 4)} {k : ℕ} {a : Hy ℝ} {B : Budget}
    (hp : LR.Good p) (hr : t p ≲ r p) (hf : CJ B (k + 1) a f p) (i : Fin 3) :
    CJ B k ((t p)⁻¹ * a) (good i f) p := by
  have h : CJ B k ((t p)⁻¹ * a)
      (fun q => LR.X i f q + ((ret q / t q) * ang q i) • pd 0 f q) p := by
    ajprice [hf.X hp i, hf.pd hp 0, costs hp, center hp,
      j_ret k hp hr, j_ang k hp hr, LR.j_t (k := k) p]
  apply h.congr hp
  exact hp.ev.mono fun he => he.eventually.mono fun _ hq => good_X i f _ hq.t_pos

lemma base_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} {k : ℕ} {B : Budget} {a b : Hy ℝ}
    (hf : JetAt B k a f x) (ha : a ≺[B] b) :
    JetAt .base k b f x :=
  ⟨hf.cd, by aprice [hf.bound, ha]⟩

variable [Request] [Design] [Scene] [Sparse]

/-- Tiny to every polynomial order ⇒ tiny in the loss-budget sense. -/
lemma tiny {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {p : Hy (V 4)} {k : ℕ}
    (hf : ∀ n : ℕ, LR.J k (h^n) f p) :
    ∃ a : Hy ℝ, CJ bh k a f p ∧ a ≺[bh] 1 := by
  refine ⟨_, CJ.of_J (show LR.J k _ f p from ⟨(hf 0).jet.cd, .refl _⟩), sharp_poly hHuge ?_⟩
  intro n
  aprice [(hf (n+1)).jet.bound, loss]

omit [Request] [Design] [Scene] [Sparse] in
lemma j_screen {f : Hy Rep} {p : Hy (V 4)} {k : ℕ} {a : Hy ℝ}
    (hp : LR.Good p) (hr : t p ≲ r p)
    (hw : ∀ i j, LR.J k a (projected i j f) p) :
    LR.J k a (fun q => scrTF (ang q) (wavePrincipal (eta 4) f q)) p := by
  have h : LR.J k a (fun q => slice (ang q) (of fun i j => projected i j f q)) p := by
    unfold slice scrProj
    have hm : LR.J k a (fun q => of fun i j => projected i j f q) p :=
      JetAt.pi (fun i => .pi (fun j => hw i j))
    ajprice [hm, j_ang k hp hr]
  have hp' : Ev (0 < r p) := by aprice [hr, costs hp]
  apply h.congr hp
  have hc : Continuous r := continuous_rad.comp continuous_sp
  exact hp'.mono fun he => (hc.continuousAt.eventually (lt_mem_nhds he)).mono
    fun _ hq => screen_slice _ hq

lemma j_forcing {f : Hy Rep} {p : Hy (V 4)} {k : ℕ}
    (hp : LR.Good p) (hr : t p ≲ r p) (hl : 1 ≺[bh] t p)
    (hf : CJ bh (k+2) (t p)⁻¹ f p)
    (hw : ∀ i j n, LR.J k (h^n / t p ^ 2) (projected i j f) p) (n : ℕ) :
    LR.J k (h^n) (forcing f) p := by
  have hgg (i) := good_cj hp hr (good_cj hp hr hf i) i
  have hg : CJ bh k ((t p)⁻¹ ^ 3)
      (fun q => scrTF (ang q) (∑ i, good i (good i f) q)) p := by
    unfold scrTF scrProj
    have hs : CJ bh k (_ * (_ * _)) (fun q => ∑ i, good i (good i f) q) p :=
      JetAt.sum (f := fun i y => good i (good i f) (chart p y)) (fun i _ => hgg i)
    ajprice [hs, j_ang k hp hr]
  unfold forcing
  ajprice [base_jet (b := h^n / t p^2) hg.jet (by aprice [loss, hl]),
    j_screen hp hr (fun i j => hw i j n), LR.j_t (k := k) p, j_r k hp hr]

/-! ### Interior of the ray strip -/

variable [Arenas]

abbrev diff [UIdx] (u : Use) (b : Band) (z : Rep) : Rep :=
  inCore b z - inCore b (arena.ext u)

/-- A point through which we want to transport back to the exit. -/
structure Zone (K : ℕ∞ω) (u : Use) (b : Band) (c : Hy Cabin) (y z : Hy Rep)
    (p : Hy (V 4)) : Prop where
  trip : Trip K u b c y z
  mem : Ev (Here b c.R p ∧ 1 ≤ ret p)
  front : Ev (ret p ≤ start b c.R / 10)

namespace Zone

variable {K : ℕ∞ω} {u : Use} {b : Band} {c : Hy Cabin} {y z : Hy Rep}
  {p : Hy (V 4)} {k : ℕ} (hp : Zone K u b c y z p)

local notation "S₀" => start b c.R

include hp

section
omit [Sparse]

lemma radius : GoodR c.R := hp.trip.ready.radius

lemma one : Ev (1 ≤ ret p) := hp.mem.mono fun h => h.2

lemma lo : Ev (S₀ ≤ t p) := hp.mem.mono fun h => h.1.lo

lemma good : LR.Good p := good_of_one hp.one

lemma medium : Medium (t p) := medium_here hp.radius (hp.mem.mono fun h => h.1)

lemma early : Ev (ret p < S₀) := by aprice [hp.one, hp.front]

lemma shell : Ev (0.8 * t p ≤ r p) := by
  aprice [hp.front, hp.lo, costs hp.good]

lemma rad : t p ≲ r p := by aprice [hp.shell, hp.medium]

lemma pos : Ev (0 < r p) := by aprice [hp.shell, hp.medium]

lemma unit : Ev (SmoothBranching.rad (ang p) = 1) :=
  hp.pos.mono fun h => rad_dir (rad_pos_iff.mp h)

variable {s : Hy ℝ}

lemma back (hs : Ev (s ∈ Icc S₀ (t p))) :
    Zone K u b c y z (outPt s (ret p) (ang p)) := by
  refine ⟨hp.trip, ?_, ?_⟩
  · filter_upwards [hp.mem, hp.early, hp.unit, hs] with i hi ha hu hs
    have hlt := ha.trans_le hs.1
    rw [ret_outPt hlt.le hu]
    refine ⟨⟨?_, ?_, ?_⟩, hi.2⟩
    · rw [t_outPt]; exact hs.1
    · rw [t_outPt]; exact hs.2.trans hi.1.hi
    · rw [ret_outPt hlt.le hu, ang_outPt hlt hu]
      exact hi.1.zone
  · filter_upwards [hp.front, hp.early, hp.unit, hs] with i hi ha hu hs
    rw [ret_outPt (ha.le.trans hs.1) hu]
    exact hi

lemma anchorPt : Zone K u b c y z (anchor S₀ p) :=
  hp.back (hp.lo.mono fun h => ⟨le_rfl, h⟩)

lemma drift (hk : k ≤ K) : Drift u b z k p := hp.trip.estimates hp.mem hk

lemma cd : Ev (ContDiffAt ℝ 2 (diff u b z) p) :=
  ((hp.drift (k := 2) ((by decide : ((2:ℕ):ℕ∞ω) ≤ 100).trans hp.trip.ready.low)).front
    hp.shell).reg hp.good

lemma center : Ev (chart p 0 = p) :=
  hp.good.ev.mono fun h => h.chart_zero

lemma chart_near : Ev (∀ᶠ q in 𝓝 0, SmoothBranching.rad (ang (chart p q)) = 1) := by
  have hc : Continuous r := continuous_rad.comp continuous_sp
  filter_upwards [hp.good.ev, hp.pos] with i hi hr
  exact hi.tendsto_chart.eventually (show ∀ᶠ y in 𝓝 p, SmoothBranching.rad (ang y) = 1 from
    (hc.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ h =>
    rad_dir (rad_pos_iff.mp h))

end

lemma startMed : Medium S₀ := medium_start b hp.radius

lemma small_forcing (hk : (k:ℕ∞ω) + 2 ≤ K) :
    ∃ a : Hy ℝ, CJ bh k a (forcing (diff u b z)) p ∧ a ≺[bh] 1 := by
  apply tiny
  apply j_forcing hp.good hp.rad hp.medium.1
  · exact (hp.drift (by exact_mod_cast hk)).front hp.shell
  · exact (hp.drift (le_self_add.trans hk)).wave hp.shell

/-! ### Jet transport -/

variable {x : Hy ℝ}

lemma via_time (hx : Ev (x ∈ Icc 0 1)) :
    Ev (spanTime S₀ (t p) x ∈ Icc S₀ (t p)) := by
  filter_upwards [hx, hp.lo, hp.startMed.2] with i hi hl hs using spanTime_mem hs.1 hl hi

lemma via (hx : Ev (x ∈ Icc 0 1)) :
    Zone K u b c y z (sweep S₀ p x) :=
  hp.back (hp.via_time hx)

lemma via_lt (hx : Ev (x ∈ Icc 0 1)) :
    Ev (ret p < spanTime S₀ (t p) x) :=
  (hp.early.and (hp.via_time hx)).mono fun h => h.1.trans_le h.2.1

local notation "X" => V 4 × ℝ

lemma routeJet (hk : (k:ℕ∞ω) + 2 ≤ K) (hx : Ev (x ∈ Icc 0 1)) (n : ℕ) :
    JetAt .base k (h^n)
      (fun z' : X => route (diff u b z) S₀ (chart p z'.1) z'.2) (0, x) := by
  have hj : JetAt bh k 1 (fun z' : X => z') (0, x) := by
    have f : x ≲ 1 := by
      have e : Ev (0 ≤ x ∧ x ≤ 1) := hx
      aprice [e]
    have e : Ev (‖((0, x) : X)‖ = |x|) := .of_forall (by simp [Prod.norm_def])
    ajprice [f, e]
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V 4 → E)} {a : Hy ℝ} (hf : LR.J k a f p) :
      JetAt bh k a (fun z' : X => f (chart p z'.1)) (0, x) :=
    hj.fst.comp_left ((CJ.of_J hf).jet) (.const k)
  have jl : JetAt bh k 1 (fun z' : X => Real.log (t (chart p z'.1))) (0, x) :=
    hp.medium.jet_log (hs := lift (LR.j_t p)) (by exact hp.center.mono fun h => congrArg t h)
  have js : JetAt bh k (t (sweep S₀ p x))
      (fun z' : X => spanTime S₀ (t (chart p z'.1)) z'.2) (0, x) := by
    have e : Ev (spanTime S₀ (t (chart p 0)) x = t (sweep S₀ p x)) :=
      hp.center.mono fun he => by rw [he, sweep, t_outPt]
    unfold spanTime at *
    ajprice [hp.startMed.log.2, hj.snd, jl, e]
  have er : Ev (ret (sweep S₀ p x) = ret p) :=
    ((hp.via_lt hx).and hp.unit).mono fun h => ret_outPt h.1.le h.2
  obtain ⟨a, hf, ha⟩ := (hp.via hx).small_forcing hk
  have hg : JetAt bh k a
      (fun z' : X => forcing (diff u b z) (sweep S₀ (chart p z'.1) z'.2)) (0, x) := by
    refine hf.outgoing (hp.via hx).good ?_ js ((lift (j_ret k hp.good hp.rad)).mono
      (by aprice [er])) (lift (j_ang k hp.good hp.rad)) ?_ ?_
    · exact hp.center.mono fun he => by dsimp only; rw [he]; rfl
    · exact (hp.center.and (hp.via_lt hx)).mono fun h => by dsimp only; rw [h.1]; exact h.2
    · exact hp.chart_near.mono fun h => (continuous_fst.tendsto ((0, x) : X)).eventually h
  unfold route
  apply base_jet (B := bh) (a := a) _ (by aprice [ha, loss])
  ajprice [hg, jl, hp.startMed.log.2]

lemma can (hk : (k:ℕ∞ω) + 2 ≤ K) (hx : Ev (x ∈ Icc 0 1)) :
    Ev (∀ᶠ z' : X in 𝓝 (0, x), Can (diff u b z) S₀ (chart p z'.1) z'.2) := by
  filter_upwards [hp.good.ev, hp.pos, hp.via_lt hx, (hp.via hx).cd,
    (hp.routeJet hk hx 0).cd] with i hi hr hlt hd hc
  let l := 𝓝 ((0, x) : X)
  have hp' : Tendsto (fun z' : X => chart p z'.1) l (𝓝 p) :=
    hi.tendsto_chart.comp (continuous_fst.tendsto ((0,x):X))
  have ct : Continuous t := continuous_apply 0
  have ht := (ct.tendsto p).comp hp'
  have hs : Tendsto (fun z' : X => spanTime S₀ (t (chart p z'.1)) z'.2)
      l (𝓝 (spanTime S₀ (t p) x)) :=
    ((tendsto_const_nhds (x := Real.log S₀)).add ((continuous_snd.tendsto ((0,x):X)).mul
      ((ht.log hi.t_pos.ne').sub (tendsto_const_nhds (x := Real.log S₀))))).rexp
  have hu := (continuous_ret.tendsto p).comp hp'
  have hv : Tendsto (fun z' : X => sweep S₀ (chart p z'.1) z'.2)
      l (𝓝 (sweep S₀ p x)) :=
    ((continuous_fst.tx continuous_snd).tendsto _).comp
      (hs.prodMk_nhds ((hs.sub hu).smul ((d_ang hr).continuousAt.tendsto.comp hp')))
  have cr : Continuous r := continuous_rad.comp continuous_sp
  filter_upwards [((cr.tendsto p).comp hp').eventually (lt_mem_nhds hr),
    ht.eventually (lt_mem_nhds hi.t_pos), hu.eventually_lt hs hlt,
    hv.eventually (hd.eventually (by decide)), hc.eventually (by simp)] with v a d f g j
  have cv : ContinuousAt (fun x => (v.1, x)) v.2 :=
    continuousAt_const.prodMk continuousAt_id
  have cj := j.continuousAt.tendsto.comp cv.tendsto
  exact ⟨a, d, f, g, cj⟩

lemma transport (hk : (k:ℕ∞ω) + 2 ≤ K) (n : ℕ) :
    LR.J k (h^n) (fun q => readout (diff u b z) q - readout (diff u b z) (anchor S₀ q)) p := by
  have hc : Ev (∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ v : X in 𝓝 (0, x),
      Can (diff u b z) S₀ (chart p v.1) v.2) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => hp.can hk hx
  have hi := JetAt.setIntegral_compact (μ := volume)
    (f := fun q => route (diff u b z) S₀ (chart p q)) (K := Icc (0:ℝ) 1)
    (ev_const.mpr isCompact_Icc)
    (fun _ hx => hp.routeJet hk hx n)
  simp only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] at hi
  apply hi.congr
  filter_upwards [hp.startMed.2, hc] with i hs hi
  exact ftc hs.1 hi

/-! ### Relation to the exit -/

section
omit [Sparse]

omit [Request] [Design] [Scene] [Arenas] hp in
lemma anchorTime (b : Band) (c : Hy Cabin) (p : Hy (V 4)) :
    Ev (t (anchor (start b c.R) p) = start b c.R) := .of_forall (t_outPt ..)

lemma anchorRet : Ev (ret (anchor S₀ p) = ret p) :=
  (hp.early.and hp.unit).mono fun h => ret_outPt h.1.le h.2

/-- Jet propagation from the anchor point at bottom to here has no
budget loss (important e.g. for the news). -/
lemma run {f : Hy (V 4 → Mat 3 3)} {a : Hy ℝ} (hf : LR.J k a f (anchor S₀ p)) :
    LR.J k a (f ∘ anchor S₀) p := by
  refine (CJ.of_J hf).outgoing hp.anchorPt.good ?_
    (s := fun _ => S₀) ?_ (u := ret ∘ chart p) ?_ (j_ang k hp.good hp.rad).jet ?_ hp.chart_near
  · exact hp.center.mono fun he => by dsimp only [Function.comp_apply]; rw [he]; rfl
  · ajprice [anchorTime b c p]
  · exact ((j_ret k hp.good hp.rad).mono (by aprice [hp.anchorRet])).jet
  · exact (hp.center.and hp.early).mono fun h => by
      rw [Function.comp_apply, h.1]
      exact h.2

end
end Zone

/-- Signal in shifted coordinates. -/
def received [Moment] (b : Band) (c : Cabin) (p : V 4) :=
  c.signal (b.unshifted p)

omit [Scene] [Sparse] [Arenas] in
lemma received_eq [Moment] (b : Band) (c : Cabin) (p : V 4) :
    received b c p = readout (c.lrG b) p := by
  have e : pd 0 (c.lrG b) p = pd 0 c.physical (b.unshifted p) := by
    rw [pd, Cabin.lrG]
    unfold Canvas.shift
    rw [fderiv_comp_add_right]
    rfl
  rw [received, Cabin.signal, screenSignal, readout, e, b.sp_unshifted]

omit [Request] [Design] [Scene] [Sparse] [Arenas] in
lemma read_add {f g G : Rep} {p : V 4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : G =ᶠ[𝓝 p] f + g) :
    readout G p = readout f p + readout g p := by
  change r p • screen (ang p) (pd 0 G p) = _
  rw [he.pd_eq, pd_add hf hg, map_add, smul_add]
  rfl

namespace Zone

variable [Compass] {K : ℕ∞ω} {u : Use} {b : Band} {c : Hy Cabin} {y z : Hy Rep}
  {p : Hy (V 4)} {k : ℕ} (hp : Zone K u b c y z p)

include hp

local notation "S₀" => start b c.R
local notation "extCore" => inCore b (arena.ext u)

section
omit [Sparse]

lemma cd_ext : Ev (ContDiffAt ℝ 2 extCore p) := by
  have hr : Ev (0 < t p ∧ t p ≤ 5 * r0 / m ∧
      r p ∈ Icc (0.8 * t p) (2 * t p)) := by
    filter_upwards [hp.good.ev, hp.mem, hp.shell] with i hi hm hs
    exact ⟨hi.t_pos, hm.1.hi, hs, hi.le.trans (by aprice [hi.t_pos])⟩
  exact (Compass.quiet b u p hr hp.medium.1).1.mono fun h => h.1.of_le (by decide)

lemma received_germ (ht : Ev (t p = S₀)) :
    Ev (received b c =ᶠ[𝓝 p] readout (diff u b z) + readout extCore) := by
  filter_upwards [hp.trip.bottom, hp.mem, ht, hp.cd, hp.cd_ext] with i hi hm htime hd he
  have e := hi p hm.1 hm.2 htime
  filter_upwards [e.eventuallyEq_nhds, hd.eventually (by decide),
    he.eventually (by decide)] with q hq h1 h2
  rw [Pi.add_apply, received_eq]
  refine read_add (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide)) ?_
  rw [diff, sub_add_cancel]
  exact hq.symm

lemma exteriorJet (k : ℕ) :
    CJ bh k (m * t p + (t p)⁻¹) (readout extCore) p := by
  have hd := Compass.slow b u p
    ((hp.mem.and hp.shell).mono fun h => ⟨h.1.2, h.1.1.hi, h.2⟩) hp.medium.1 k
  have mp : Ev (0 < m) := .of_forall m_pos
  unfold readout scrTF scrProj
  ajprice [hd, j_r k hp.good hp.rad, j_ang k hp.good hp.rad, hp.medium, mp]

omit [Compass] in
lemma diffJet (hk : (k:ℕ∞ω) + 1 ≤ K) :
    CJ bh k (ret p)⁻¹ (readout (diff u b z)) p := by
  have hd := ((hp.drift (k := k+1) (by exact_mod_cast hk)).front hp.shell).pd hp.good 0
  unfold readout scrTF scrProj diff
  ajprice [hd, j_r k hp.good hp.rad, j_ang k hp.good hp.rad, costs hp.good]

end

lemma receivedJet (hk : (k:ℕ∞ω) + 1 ≤ K) (ht : Ev (t p = S₀)) :
    CJ bh k (ret p)⁻¹ (received b c) p := by
  have hm : m * t p ≲ (t p)⁻¹ := by
    aprice [ht, fresh_R hp.radius, start_size b hp.radius, scales]
  have h : CJ bh k (ret p)⁻¹ (readout (diff u b z) + readout extCore) p := by
    ajprice [hp.exteriorJet k, hp.diffJet hk, costs hp.good, hm]
  exact h.congr hp.good (hp.received_germ ht)

lemma bottom_error (k : ℕ) (ht : Ev (t p = S₀)) (n : ℕ) :
    LR.J k (h^n) (received b c - readout (diff u b z)) p := by
  have h : LR.J k (h^n) (readout extCore) p :=
    base_jet (hp.exteriorJet k).jet (by aprice [hp.medium.brief, loss])
  apply h.congr hp.good
  filter_upwards [hp.received_germ ht] with i hi
  exact hi.mono fun q hq => by rw [Pi.sub_apply, hq, Pi.add_apply, add_sub_cancel_left]

/-- Radiation throughout the leg (through this portion of the retarded
times) agrees with the exit readout, to better than polynomial precision
through conormal derivatives. -/
theorem reception (hk : (k:ℕ∞ω) + 2 ≤ K) (n : ℕ) :
    LR.J k (h^n) (readout (diff u b z) - received b c ∘ anchor S₀) p := by
  have he := hp.run (hp.anchorPt.bottom_error k (anchorTime b c p) n)
  have h : LR.J k (h^n)
      ((fun q => readout (diff u b z) q - readout (diff u b z) (anchor S₀ q)) -
        (received b c - readout (diff u b z)) ∘ anchor S₀) p := by
    ajprice [he.jet, hp.transport hk n]
  apply h.congr hp.good
  exact .of_forall (Eventually.of_forall fun q => by
    dsimp only [Pi.sub_apply, Function.comp_apply]
    abel)

end Zone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation
