module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIDispersionFlake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Cups
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Reading the transported symbols

First step towards ADS: energy off the phase
space front is small. We work on analyzed fields at an individual
time. The main issue is the accuracy needed for position at
crossing scale `R`. Near the poles and the corresponding caustic times
the transported position observables are themselves cheaper. To
catch this in reading the symbol through a packet analyzer, we
also use a spatial tag.

Exports `FlakeAPI` and internal versions (also medium frequency).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Fragment

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped RealArith Tropic Ultra.Auction

open Ultra RM Micro Years Lamp
open scoped Real

/-! ## Algebra -/

section

lemma weight_focus (a : Cups.Mark) (g : S3 → ℝ) (p : ℝ) :
    Cups.focus Cups.plate (fun x ξ => g x * a x ξ) p =
      (fun x => g x • Cups.focus Cups.plate a p x) := by
  funext x ξ
  ext j i : 2
  rw [Pi.smul_apply, Cups.focus, Cups.focus, smul_comm (g x)]
  simp only [Matrix.smul_apply, Cups.zoom, Matrix.diagonal_apply, Complex.ofReal_mul]
  split
  · simp only [Complex.real_smul]
  · simp only [smul_zero]

lemma focus_side (a : Cups.Mark) (p : ℝ) (x : S3) (ξ : V 3) (j i : WaveIx)
    (h : Cups.focus Cups.plate a p x ξ j i ≠ 0) : j.1 = i.1 := by
  by_cases hij : j = i
  · rw [hij]
  · exact (h (by rw [Cups.focus, Matrix.smul_apply, Cups.zoom,
      Matrix.diagonal_apply_ne _ hij, smul_zero])).elim

variable {p R tc t' : ℝ} {r : Rake}

lemma display_focus (hp : 0 < p) (h : r.Structured p R tc)
    (ht : |t' - tc| ≤ 0.003 * R) (a : Cups.Mark) :
    r.display t' Prod.fst p (Cups.focus Cups.plate a p) = r.shadow t' a := by
  refine MatOp.ext ?_
  rintro ⟨m, j⟩ ⟨n, i⟩
  simp only [Rake.display_get, Cups.focus, Matrix.smul_apply, Cups.zoom,
    Matrix.diagonal_apply, Rake.shadow, MatOp.diag_get, unit_apply, Prod.mk.injEq]
  split
  · subst n
    split
    · subst i
      have hb := h.freq_band t' ht j.1 m
      have hb' : rad (p⁻¹ • r.freq t' j.1 m) ∈ Set.Icc (1/2^200) (2^200) := by
        rw [rad_smul, abs_of_pos (inv_pos.mpr hp)]
        constructor
        · tropic [hp, hb.1, norm_le_rad (r.freq t' j.1 m)]
        · have : √(↑(3:ℕ)) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
          tropic [hp, hb.2, this, rad_le (r.freq t' j.1 m)]
      rw [Cups.plate_one hb', one_smul, smul_comm p, smul_inv_smul₀ hp.ne',
        ite_eq_left ⟨rfl, rfl⟩, mul_one]
    · rename_i he
      rw [ite_eq_right (fun e => he e.2), smul_zero, mul_zero]
  · rename_i he; rw [ite_eq_right (fun e => he e.1), mul_zero]

variable [Request] [Design] [Moment] [Tempo] {hot : Bool}
  {X : ℝ → SOp WaveIx WaveIx} {t : ℝ}

lemma anchor (hp : 0 < p) (h : r.Tight p) (t' : ℝ)
    (hx : Cups.Rim hot X) (ht : t ∈ hours) :
    r.matrix t' ⊚ Cups.anchor (X t) p = r.matrix t' ⊚ X t :=
  hx.mul_anchor ht hp _ <| fun j i he => by
    have hb := h.matrix_support t' j i he
    exact ⟨(by tropic [hp] : p/2^100 ≤ p/2^22).trans hb.1,
      hb.2.trans (by tropic [hp])⟩

omit [Request] [Design] [Moment] [Tempo] in
lemma row {I J : Type} {X : MatOp I J} {u : Arr I} {j} (h : X u j ≠ 0) :
    ∃ i, X.get j i ≠ 0 := by
  rw [← X.dag_dag] at h
  obtain ⟨i, hi⟩ := Rake.exists_ne_of_ap_dag h
  exact ⟨i, fun e => hi (by rw [MatOp.dag_get, e, map_zero])⟩

lemma cup_finite [BaseAPI] (hx : Cups.Rim hot X) (ht : t ∈ hours) (u : SField WaveIx) :
    FinSupp (X t u) :=
  (finite_spat_le _).subset fun _ hj =>
    let ⟨_, hi⟩ := row hj
    (hx.support t ht _ _ hi).1.2

end

/-! ## Recovering a weighted packet bound via the tag -/

open Cups (tag weight)

lemma tag_lip (S : ℝ) (x y : S3) : |tag S x - tag S y| ≤ dist x y := by
  have h : ‖imQ x.val - imQ y.val‖ ≤ ‖x.val - y.val‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm (x.val - y.val) i.castSucc
  apply (abs_max_sub_max_le_max ..).trans
  refine max_le (by rw [sub_self, abs_zero]; exact dist_nonneg) ?_
  apply (abs_norm_sub_norm_le ..).trans (h.trans ?_)
  exact le_of_eq (dist_eq_norm_sub x.val y.val).symm

def weightOp (S : ℝ) : SOp WaveIx WaveIx :=
  sscalarOp fun x => weight S x

def unweightOp (S : ℝ) : SOp WaveIx WaveIx :=
  sscalarOp fun x => (tag S x / S : ℝ)

lemma tag_pos {S : ℝ} (hs : 0 < S) (x : S3) : 0 < tag S x := hs.trans_le (le_max_left ..)

lemma unweight [BaseAPI] {S : ℝ} (hs : 0 < S) : unweightOp S ⊚ weightOp S = 1 := by
  have ht : Continuous (tag S) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by
      intro x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact tag_lip ..)).continuous
  unfold unweightOp weightOp weight
  rw [sscalarOp_mul_sscalarOp, ← sscalarOp_one]
  · refine congrArg _ (funext fun x => ?_)
    rw [← Complex.ofReal_mul, div_mul_div_cancel₀ hs.ne', div_self (tag_pos hs x).ne',
      Complex.ofReal_one]
    rfl
  · exact (Complex.continuous_ofReal.comp (ht.div_const S)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (Complex.continuous_ofReal.comp ((continuous_const (y := S)).div ht
      (fun x => (tag_pos hs x).ne'))).memLp_of_hasCompactSupport (.of_compactSpace _)

section

variable {I J : Type} [Finite J] {u : Arr I} {U B E : ℝ}

/-- Read a label symbol bound from energy and mismatch. -/
lemma read_bound {M : MatOp I J} (hm : M.RowFin)
    {X : MatOp I I} {Y : MatOp J J} (he : MBd 1 1 (M ⊚ X - Y ⊚ M) E)
    {w : Arr J} (hb : Ball 1 (M (X u) - w) B) (hu : Ball 1 u U) :
    Ball 1 (Y (M u) - w) (B + E * U) := by
  have h := hb.sub (he.ap hu)
  rwa [MatOp.sub_ap, hm.mul_ap, (Rake.finite_rowFin Y).mul_ap,
    sub_sub_sub_cancel_left] at h

lemma read_size {M : MatOp I J} (hm : M.RowFin)
    {X : MatOp I I} {Y : MatOp J J} (he : MBd 1 1 (M ⊚ X - Y ⊚ M) E)
    (hb : Ball 1 (M (X u)) B) (hu : Ball 1 u U) :
    Ball 1 (Y (M u)) (B + E * U) := by
  rw [← sub_zero (Y (M u))]
  exact read_bound hm he (by rwa [sub_zero]) hu

end

def skew (r : Rake) (t' S : ℝ) :=
  r.matrix t' ⊚ unweightOp S - r.shadow t' (fun x _ => tag S x / S) ⊚ r.matrix t'

lemma tag_pull [Request] [Design] [Moment] [Tempo] [BaseAPI] {S : ℝ} (hs : 0 < S)
    {p t' B U E : ℝ} {hot : Bool} {X : ℝ → SOp WaveIx WaveIx} {t : ℝ}
    (hp : 0 < p) (hx : Cups.Rim hot X) (ht : t ∈ hours)
    {r : Rake} (hr : r.Tight p) (he : MBd 1 1 (skew r t' S) E)
    {u : SField WaveIx} (hu : FinSupp u) (hb : wnorm 1 (X t u) ≤ B)
    (hw : Ball 1 ((weightOp S ⊚ Cups.anchor (X t) p) u) U) :
    Ball 1 (r.matrix t' ((weightOp S ⊚ Cups.anchor (X t) p) u)) (B + E * U) := by
  have hf : FinSupp (Cups.anchor (X t) p u) := by
    rw [Cups.anchor, MatOp.mul_ap_finSupp hu]
    exact cup_finite hx ht _
  have h := read_size (hr.matrix_rowFin t') he (B := B) ?_ hw
  · refine h.of_le fun j => ?_
    rw [Rake.shadow, MatOp.diag_ap, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (((one_le_div hs).mpr (le_max_left ..)).trans (le_abs_self _))
  · rw [MatOp.mul_ap_finSupp hu, ← MatOp.mul_ap_finSupp hf, unweight hs, MatOp.one_ap,
      ← MatOp.mul_ap_finSupp hu, anchor hp hr _ hx ht, MatOp.mul_ap_finSupp hu]
    rw [← one_mul B]
    exact (hr.matrix_mbd t').ap (((cup_finite hx ht _).fits _).self.mono hb)

/-! ## Sizes -/

variable [Request] [Design]

/-- Resolution milestone. -/
def shard [Moment] : Bool → ℝ
  | true => N ^ (0.01 : ℝ)
  | false => N ^ (zed / 2000000)

variable [Scene] [Sparse]

theorem huge : Huge 0 m⁻¹ := by
  intro x h
  obtain ⟨_, ha⟩ := std_zero_iff.mp h
  price [ha]

theorem token : 1 ≺[faint] m⁻¹ := huge.one_strict

attribute [local price_def] alpha N zed Optic.tau Optic.nu Optic.A

theorem tall (hot : Bool) : Ev (2 ≤ shard hot) ∧ 1 ≺[faint] shard hot := by
  cases hot <;> simp only [shard] <;> price [token]

variable {hot : Bool}

theorem shave {x y : Hy ℝ} (h : x ≲[faint] y) (hy : Ev (0 ≤ y)) (hot : Bool) :
    Ev (x ≤ shard hot * y) := by
  price [tall hot, h, hy]

theorem take_mbd {I J : Hy Type} {X : [UIdx] → MatOp I J} {y : Hy ℝ}
    (h : OMB faint 1 1 X y) (hy : Ev (0 ≤ y)) (hot : Bool) :
    Ev (MBd 1 1 X (shard hot * y)) := by
  obtain ⟨_, hm, hb⟩ := h
  filter_upwards [hm, shave hb hy hot] with i a b using Bd.mono a b

variable [Pace]

/-- Choice of two times: snapshot and packet time, which need not be
related in the fixed-time analysis. -/
structure Flash (hot : Bool) (p R tc t t' : Hy ℝ) : Prop where
  scale : RakeScale p R
  strong : Ev (shard hot ^ 60 ≤ p * R)
  hour : Ev (t ∈ hours)
  line : Ev (|t' - tc| ≤ 0.003 * R)

namespace Flash

variable {p R tc t t' : Hy ℝ} (h : Flash hot p R tc t t')
include h

lemma size : Ev (2 ≤ shard hot ∧ 0 < p ∧ 0 < R ∧ R ≤ 1 ∧ shard hot ^ 60 ≤ p * R) := by
  filter_upwards [(tall hot).1, h.scale.p_pos, h.scale.R_pos, h.scale.R_le, h.strong]
    with i a b c d e using ⟨a, b, c, d, e⟩

lemma one : Ev (1 ≤ p) := by
  filter_upwards [h.size] with i s; tropic [s]

variable [RakeData] [RakeBasic] [FreezeAPI] [SnapAPI]

/-- Either the bare anchor or its weighted version is readable by packets.
`B` accounts for the natural symbol size: unit, or p times local radius.
`L` the spatial variation scale (between packet R and 1).
-/
lemma freeze {X : Hy (SOp WaveIx WaveIx)} {a : Hy Cups.Mark}
    {C B L : Hy ℝ} (hc : Ev (0 ≤ C ∧ 0 ≤ B ∧ C ≤ shard hot * B))
    (hl : Ev (R ≤ L ∧ L ≤ 1))
    (hx : Snap .space .base C p L⁻¹ 2048 1 X (Cups.focus Cups.plate a p)) :
    Ev (let r := rake p R tc
        MBd 1 1 (r.matrix t' ⊚ X - r.shadow t' a ⊚ r.matrix t') (B / shard hot ^ 27)) := by
  have l : Ev (1 ≤ L⁻¹) := by
    filter_upwards [hl, h.size] with i a s; tropic [a, s]
  have lp : L⁻¹ ≲[faint] p := by
    price [hl, h.size]
  have hc' : Ev (0 ≤ C) := by filter_upwards [hc] with i a using a.1
  have g := take_mbd (FreezeAPI.snap h.scale h.line hc' h.one l lp
    ((hx.lower h.one (by decide)).mono_budget (Budget.base_le faint))
    Prod.fst Prod.fst (by filter_upwards with i using focus_side _ _)).1 (by
      filter_upwards [hc', l, h.size] with i c l s
      unfold rakeWidth
      tropic [c, l, s]) hot
  filter_upwards [g, h.size, RakeBasic.structured h.scale tc, h.line, hc, hl] with i g s r l c b
  rw [display_focus s.2.1 r l] at g
  exact g.mono (by unfold rakeWidth; tropic [s, c, b])

lemma bare {X : Hy (ℝ → SOp WaveIx WaveIx)} {a : Hy (ℝ → Cups.Mark)}
    {q : ℝ} (hq : Ev (N ^ (10 ^ 9 * q) ≤ shard hot))
    (hx : Cups.Anchored hot false q X a) :
    Ev (let r := rake p R tc
        MBd 1 1 (r.matrix t' ⊚ X t - r.shadow t' (a t) ⊚ r.matrix t')
          (1 / shard hot ^ 27)) := by
  have hf := h.freeze (B := 1) (L := 1) (a := a t)
    (C := Cups.cost false q p) (X := Cups.anchor (X t) p) (by
      filter_upwards [hq] with i g
      simpa [Cups.cost, Real.rpow_nonneg N_pos.le] using g)
    (by filter_upwards [h.scale.R_le] with i hi using ⟨hi, le_rfl⟩)
    (by simpa only [inv_one] using hx.snap t p h.hour h.one)
  filter_upwards [hf, h.scale.p_pos, RakeBasic.structured h.scale tc, hx.rim, h.hour]
    with i hi hp hr hm ht
  dsimp only
  rw [← anchor hp hr.toTight _ hm ht]; exact hi

end Flash

section
variable [RakeData] [WGeo.Yard] [Action.Kit] [RakeDynamics]
  {p R tc t t' S : Hy ℝ}

lemma Flash.skew_cost (h : Flash hot p R tc t t') (hs : Ev (R ≤ S)) :
    Ev (MBd 1 1 (skew (rake p R tc) t' S) (1 / shard hot ^ 29)) := by
  have sl : Ev (0 ≤ S⁻¹) := by
    filter_upwards [h.size, hs] with i f g; tropic [f, g]
  have g := take_mbd ((RakeDynamics.profile h.scale h.line (I := WaveIx) Prod.fst).scalar
    (fun x => (tag S x / S : ℝ)) sl (by
      filter_upwards [h.scale.R_pos, hs] with i a b
      intro x y
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
        abs_of_pos (a.trans_le b), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (tag_lip ..) (by tropic [a, b])))
    (by
      filter_upwards [sl] with i a; unfold rakeWidth
      exact mul_nonneg a (Real.sqrt_nonneg _)) hot
  filter_upwards [g, h.size, hs] with i g s b
  have e := g.dag_one
  rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_diag, MatOp.dag_dag,
    dag_sscalarOp] at e
  simp only [Complex.conj_ofReal, Pi.star_def, Complex.star_def] at e
  exact e.mono (by unfold rakeWidth; tropic [s, b])

end

section
variable [Lamp] [Cups] [WGeo.Yard] {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}

omit [Sparse] in
lemma finite [BaseAPI] (g : Flicker hot v φ) (t : Hy ℝ) :
    Ev (FinSupp (raw hot v φ t)) := by
  filter_upwards [g.finite] with i hi
  exact (finite_spat_le (m⁻¹ ^ 2)).subset fun _ hj => le_of_not_gt fun he => hj (hi t _ he)

lemma budget [BaseAPI] (g : Flicker hot v φ) (t : Hy ℝ) :
    Ev (Ball 1 (raw hot v φ t) (shard hot)) := by
  filter_upwards [shave (g.energy t) (by filter_upwards with _ using zero_le_one) hot, finite g t]
    with i hi hf
  exact (hf.fits _).self.mono (hi.trans (mul_one _).le)
end

section
variable [Lamp] [Cups] [WGeo.Yard] [CupsAPI] [Action.Kit] [RakeData] [RakeBasic]
  [RakeDynamics] [FreezeAPI] [SnapAPI] [KernelAPI] [BaseAPI]
  {p R tc t t' : Hy ℝ} {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}

/-- Weighted position tests on analyzed fields. -/
lemma Flash.z (h : Flash hot p R tc t t') (g : Flicker hot v φ)
    {S : Hy ℝ} (hs : Ev (R ≤ S ∧ S ≤ 1 ∧ Optic.A ≤ S ∧ |Real.sin t| ≤ S))
    (a : Bool) (i : Fin 4) :
    Ev (let r := rake p R tc
        Ball 1 (r.shadow t' (fun x ξ => weight S x * Optic.Z hot a i t x ξ)
          (r.matrix t' (raw hot v φ t))) (p * S / shard hot ^ 24)) := by
  have cz := CupsAPI.z hot a i
  have sw : Snap .space .base (Cups.cost true Optic.tau p * S) p S⁻¹ 2048 1
      (weightOp S ⊚ Cups.anchor (Cups.Z hot a i t) p)
      (Cups.focus Cups.plate (fun x ξ => weight S x * Optic.Z hot a i t x ξ) p) := by
    simp_rw [weight_focus]
    exact cz.weighted rfl t p S h.hour h.one (by
      filter_upwards [hs, h.size] with i e s using ⟨by tropic [s, e.1], e.2⟩)
  have hc : Ev (0 ≤ Cups.cost true Optic.tau p * S ∧ 0 ≤ p*S ∧
      Cups.cost true Optic.tau p * S ≤ shard hot * (p*S)) := by
    have aux : Ev (N ^ (10 ^ 9 * Optic.tau) ≤ shard hot) := by
      cases hot <;> simp only [shard] <;> price []
    filter_upwards [hs, h.size, aux] with i e s c
    simp only [Cups.cost, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> tropic [s, e.1, c, Real.rpow_pos_of_pos N_pos (10 ^ 9 * Optic.tau)]
  have bd := take_mbd ((sw.mono_budget (Budget.base_le faint)).swift.omb h.scale.p_pos
    (by decide)) (by filter_upwards [hc] with i c using c.1) hot
  have fr := h.freeze hc (by filter_upwards [hs] with i e using ⟨e.1, e.2.1⟩) sw
  have aux : Ev (N ^ (if hot then 0.18 else 10 ^ 13 * Optic.tau) ≤ shard hot ^ 19) := by
    cases hot <;> simp only [shard, Bool.false_eq_true, ↓reduceIte] <;> price []

  filter_upwards [bd, fr, h.skew_cost (S := S) (by filter_upwards [hs] with i e using e.1),
    hs, h.size, hc, g.z a i, aux, cz.rim, h.hour, budget g t, finite g t,
    RakeBasic.structured h.scale tc]
    with n bd fr sk e s c z zcost rim ht u uf rake
  have hb := tag_pull (by tropic [s, e.1]) s.2.1 rim ht rake.toTight sk uf
    ((z t ht).trans zcost) (bd.ap u)
  exact (read_size (rake.toTight.matrix_rowFin _) fr hb u).mono (by tropic [s, e.1, c])

end

attribute [local price_def] binRate angleRate

omit [Pace] in
lemma spice : Optic.Spice angleRate 1 where
  smooth := by filter_upwards with i _ using contDiff_const
  jet k := by
    have h : Ev (1 ≤ N ^ angleRate) := by price []
    filter_upwards [h] with i hi a x
    change ‖iteratedFDeriv ℝ k (fun _ => (1 : ℝ)) x‖ ≤ _
    by_cases hk : k = 0
    · subst k
      simpa only [norm_iteratedFDeriv_zero, norm_one, Nat.cast_zero, zero_add, mul_one] using hi
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
      exact Real.rpow_nonneg N_pos.le _

omit [Pace] [Sparse] in
lemma cushion (hot : Bool) :
    Ev (error hot ≤ 2 / shard hot ^ 20) := by
  cases hot <;> simp only [error, Bool.false_eq_true, ↓reduceIte, shard] <;> price []

variable {p R tc t t' : Hy ℝ}

omit [Pace] in
lemma wise (hot : Bool) : Ev (N ^ (10 ^ 9 * angleRate) ≤ shard hot) := by
  cases hot <;> simp only [shard] <;> price []

omit [Pace] in
lemma cushion' (hot : Bool) :
    Ev (error hot + 1 / shard hot ^ 27 * shard hot ≤ 1 / shard hot ^ 19) := by
  have a : Ev (4 ≤ shard hot) := by price [tall hot]
  have b : Ev (0 ≤ error hot) := by
    filter_upwards with i using Real.rpow_nonneg N_pos.le _
  filter_upwards [cushion hot, a, b] with i c a b; tropic [a, b, c]

section
variable [Lamp] [Cups] [WGeo.Yard] [CupsAPI] [RakeData] [RakeBasic]
  [FreezeAPI] [SnapAPI] [BaseAPI] {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}

lemma Flash.caught (h : Flash hot p R tc t t') (g : Flicker hot v φ) :
    Ev (let r := rake p R tc
        let u := r.matrix t' (raw hot v φ t)
        Ball 1 (r.shadow t' (Optic.J hot 1 t) u - u) (1 / shard hot ^ 19)) := by
  have j := CupsAPI.j hot 1 spice
  filter_upwards [h.bare (wise hot) j, j.rim, h.hour, g.caught, budget g t,
    RakeBasic.structured h.scale tc, cushion' hot] with i fr rim ht caught u r c
  refine (read_bound (r.toTight.matrix_rowFin _) fr ?_ u).mono c
  rw [← map_sub, ← one_mul (error hot)]
  exact (r.toTight.matrix_mbd t').ap ((((cup_finite rim ht _).fits _).sub u.fits).self.mono
    (caught t ht))

lemma Flash.angle (h : Flash hot p R tc t t') (g : Flicker hot v φ)
    {f : Hy (Bool → V 3 → ℝ)} (hf : Optic.Spice angleRate f) (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    Ev (let r := rake p R tc
        Ball 1 (r.shadow t' (Optic.J hot f t) (r.matrix t' (raw hot v φ t)))
          (N ^ (10 ^ 13 * Optic.tau) * √(area f) + 1 / shard hot ^ 19)) := by
  have j := CupsAPI.j hot f hf
  filter_upwards [h.bare (wise hot) j, j.rim, h.hour, g.angle f hf hb, budget g t,
    RakeBasic.structured h.scale tc, cushion' hot] with i fr rim ht angle u r c
  exact (read_size (r.toTight.matrix_rowFin _) fr
    ((r.toTight.matrix_mbd t').ap (((cup_finite rim ht _).fits _).self.mono (angle t ht))) u).mono
      (by rw [one_mul, add_assoc]; exact add_le_add le_rfl c)

end

/-! ## From tests to concentration -/

omit [Sparse] in
lemma day [UIdx] (hs : 0 < sigma) {t : ℝ} (ht : t ∈ hours) : Optic.Day t := by
  have h : sigma * t ≤ 2 * (chi * Real.log N) := by
    rw [mul_comm sigma, ← le_div_iff₀ hs, mul_div_assoc]
    exact ht.2
  exact ⟨by rarith [ht.1], by rarith [h, hs.le * ht.1]⟩

omit [Sparse] in
lemma midday [PaceOK] : Ev (0 < sigma) := by
  obtain ⟨_, hq⟩ := PaceOK.speed
  price [hq]

open Optic

section

omit [Sparse]
variable [WGeo.Yard] [UIdx] (g : Outlook)
include g
variable {x : S3} {ξ : V 3} {t : ℝ}

lemma j_eq {a : Bool} (ha : inTube a t x ξ) (f : Bool → V 3 → ℝ) :
    J hot f t x ξ = base hot a t x ξ * f a (aim t x ξ) :=
  Finset.sum_eq_single a (fun b _ hb =>
    mul_eq_zero_of_left (by_contra fun h => hb (g.unique (base_tube h) ha)) _) (by simp)

lemma find (h : J hot 1 t x ξ ≠ 0) :
    ∃ a, inTube a t x ξ ∧ J hot 1 t x ξ = base hot a t x ξ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ta := base_tube (left_ne_zero_of_mul ha)
  exact ⟨_, ta, (j_eq g ta _).trans (mul_one _)⟩

lemma tag_bound {a : Bool} (ha : inTube a t x ξ) (ht : Day t) (S : ℝ) :
    tag S x ≤ nu * rad (z a t x ξ) + max S (nu * A + 4 * |Real.sin t|) := by
  let y := (off a (aim t x ξ) t).1
  have hx := (abs_le.mp (tag_lip S x y)).2
  have hd : dist x y ≤ nu * rad (z a t x ξ) :=
    le_trans (dist_eq_norm_sub x.val y.val).le
      ((norm_le_rad _).trans (g.tube_pos ht ha))
  exact (sub_le_iff_le_add.mp (hx.trans hd)).trans (add_le_add le_rfl
    (max_le_max le_rfl ((norm_le_rad _).trans (g.off_xyz a (g.aim_unit _ _ ha.1) ht))))

variable {B S R p : ℝ}

/-- Small tests imply membership to tolerance `B^{-2}`. Here
`B` stands for `shard hot`. -/
lemma detect (hab : 2 ≤ nu ∧ nu ^ 100 ≤ B) (hp : 0 < p)
    (hS : 0 < S ∧ A ≤ S ∧ |Real.sin t| ≤ S ∧ 0 < R ∧ S ≤ B * R)
    (hs : 0 < sigma) (ht : t ∈ hours)
    (hξ : p / 2 ^ 44 ≤ rad ξ)
    (hj : |J hot 1 t x ξ - 1| ≤ 1 / B^6)
    (hz : ∀ a i, |weight S x * Z hot a i t x ξ| ≤ p * S / B^6) :
    ∃ a, |base hot a t x ξ - 1| ≤ 1 / B^2 ∧ rad (z a t x ξ) ≤ R * (1 / B^2) := by
  have jm : 1/2 ≤ J hot 1 t x ξ := by
    have h := (abs_le.mp (hj.trans (show 1 / B^6 ≤ 1/2 by tropic [hab]))).1
    rarith [h]
  obtain ⟨a, ta, ja⟩ := find g ((by norm_num : (0:ℝ)<1/2).trans_le jm).ne'
  rw [ja] at hj jm
  have day' := day hs ht
  have energy' : p / 2^46 ≤ Optic.energy t x ξ := by
    have e : Real.exp (-(sigma * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le ht.1))
    tropic [hp, hξ, e, (g.tube_energy day' ta).2, Real.exp_pos (-(sigma*t)), energy_nonneg t x ξ]
  have tag' := tag_pos hS.1 x
  have zn : ‖z a t x ξ‖ ≤ tag S x / B^5 := by
    refine (pi_norm_le_iff_of_nonneg (by tropic [tag', hab])).mpr fun i => ?_
    have bpos : 0 < base hot a t x ξ := by tropic [jm]
    have e := hz a i
    rw [Z, abs_mul, abs_mul, abs_mul, abs_of_pos bpos, abs_of_nonneg (energy_nonneg ..),
      weight, abs_of_pos (div_pos hS.1 tag')] at e
    rw [Real.norm_eq_abs]
    tropic [tag', hp, energy', jm, e, hS.1, hab]
  refine ⟨a, hj.trans (by tropic [hab]), ?_⟩
  have two : √(↑(4:ℕ)) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  tropic [zn, tag', two, rad_le (z a t x ξ), rad_nonneg (z a t x ξ),
    tag_bound g ta day' S, hS, hab, A_pos]

end

section
omit [Request] [Design] [Scene] [Sparse] [Pace]
variable {I : Type} {u v w : Arr I} {r s : ℝ}

/-- Union domination for combining tests, charging the sum of ball radii. -/
lemma union (hu : Ball 1 u r) (hv : Ball 1 v s)
    (hw : ∀ i, ‖w i‖ ≤ ‖u i‖ ∨ ‖w i‖ ≤ ‖v i‖) :
    Ball 1 w (r+s) := by
  let P := {i | ‖w i‖ ≤ ‖u i‖}
  rw [← Set.indicator_self_add_compl P w]

  refine (hu.of_le ?_).add (hv.of_le ?_) <;> intro i <;> rw [Set.indicator] <;> split
  · assumption
  · rw [norm_zero]; exact norm_nonneg _
  · exact (hw i).resolve_left (by assumption)
  · rw [norm_zero]; exact norm_nonneg _

lemma test {F : Type} [Fintype F] {z : F → Arr I}
    (hu : Ball 1 u r) (hz : ∀ a, Ball 1 (z a) s)
    (hw : ∀ i, ‖w i‖ ≤ ‖u i‖ ∨ ∃ a, ‖w i‖ ≤ ‖z a i‖) :
    Ball 1 w (r + Fintype.card F * s) := by
  let y (a : F) (i : I) : ℂ := ‖z a i‖
  have hy (a) : Ball 1 (y a) s := (hz a).of_le fun _ => le_of_eq (by simp [y])
  have h := Ball.sum fun a (_ : a ∈ Finset.univ) => hy a
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine union hu h fun i => (hw i).imp_right ?_
  rintro ⟨a, ha⟩
  simp only [Finset.sum_apply, y, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact ha.trans ((Finset.single_le_sum (f := fun a => ‖z a i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ a)).trans (le_abs_self _))

end

omit [Sparse] in
lemma packet_label [WGeo.Yard] [UIdx] (g : Outlook)
    {p R S t' tc t B : ℝ} {r : Rake}
    (hb : 2 ≤ nu ∧ nu ^ 100 ≤ B) (hp : 0 < p)
    (hS : 0 < S ∧ A ≤ S ∧ |Real.sin t| ≤ S ∧ 0 < R ∧ S ≤ B * R)
    (hs : 0 < sigma) (ht : t ∈ hours)
    (hr : r.Structured p R tc) (hl : |t' - tc| ≤ 0.003 * R)
    (u : Arr r.Label)
    (hj : Ball 1 (r.shadow t' (J hot 1 t) u - u) (1 / B^19))
    (hz : ∀ a i, Ball 1 (r.shadow t' (fun x ξ => weight S x * Z hot a i t x ξ) u)
      (p*S / B^24)) :
    Ball 1 ((r.onFront hot R (1 / B^2) t t')ᶜ.indicator u) (1 / B^11) := by
  refine (test (hj.rsmul (B^6)) (fun ai : Bool × Fin 4 =>
    (hz ai.1 ai.2).rsmul (B^6/(p*S))) ?_).mono ?_
  swap
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    rw [abs_of_pos (by tropic [hb]), abs_of_pos (by tropic [hb, hp, hS.1])]
    tropic [hb, hp, hS.1]
  intro j
  rw [Set.indicator]
  split
  · rename_i hx
    by_contra! h
    apply hx
    refine detect g hb hp hS hs ht ?_ ?_ ?_
    · rw [Rake.pulse, rad_smul, Sense.abs_val, one_mul]
      exact (hr.freq_band t' hl _ _).1.trans (norm_le_rad _)
    · have he := h.1
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by tropic [hb]),
        Pi.sub_apply, Rake.shadow, MatOp.diag_ap, ← sub_one_mul, norm_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
      tropic [he, hb]
    · intro a i
      have he := h.2 (a, i)
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by tropic [hb, hp, hS.1]),
        Rake.shadow, MatOp.diag_ap, norm_mul, Complex.norm_real, Real.norm_eq_abs] at he
      tropic [he, hb, hp, hS.1]
  · rw [norm_zero]; exact Or.inl (norm_nonneg _)

omit [Sparse] in
lemma hard (hs : RakeScale p R) (hp : Ev (N ^ (0.6 : ℝ) ≤ p * R))
    (ht : Ev (t ∈ hours)) (hl : Ev (|t' - tc| ≤ 0.003 * R)) :
    Flash true p R tc t t' where
  scale := hs
  strong := by
    filter_upwards [hp] with i hi
    simpa only [shard, ← Real.rpow_mul_natCast N_pos.le (0.01:ℝ),
      show (0.01:ℝ) * ↑(60:ℕ) = 0.6 by norm_num] using hi
  hour := ht
  line := hl

omit [Pace] in
lemma fine (hot : Bool) : Ev (2 ≤ nu ∧ nu ^ 100 ≤ shard hot) := by
  cases hot <;> simp only [shard] <;> price []

variable [PaceOK] [Lamp] [Cups] [WGeo.Yard] [CupsAPI] [Action.Kit] [RakeData] [RakeBasic]
  [RakeDynamics] [FreezeAPI] [SnapAPI] [KernelAPI] [BaseAPI] [Geometry]

/-- Most packet energy is on the offset front. -/
lemma Flash.flake {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}
    (h : Flash hot p R tc t t') (g : Flicker hot v φ)
    (hs : Ev (A ≤ shard hot * R ∧ |Real.sin t| ≤ shard hot * R)) :
    Ev (let r := rake p R tc
        Ball 1 ((r.onFront hot R (1 / shard hot ^ 2) t t')ᶜ.indicator
          (r.matrix t' (raw hot v φ t))) (1 / shard hot ^ 11)) := by
  let S : Hy ℝ := min 1 (shard hot * R)
  have a : Ev (A ≤ 1) := by price []
  have e : Ev (R ≤ S ∧ S ≤ 1 ∧ A ≤ S ∧ |Real.sin t| ≤ S) := by
    filter_upwards [hs, h.size, a] with i s b a
    exact ⟨le_min b.2.2.2.1 (by tropic [b]), min_le_left .., le_min a s.1,
      le_min (Real.abs_sin_le_one _) s.2⟩
  have z := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (h.z g e a)
  filter_upwards [e, z, h.caught g, Geometry.bounds, fine hot, h.scale.p_pos, h.scale.R_pos,
    midday, h.hour, RakeBasic.structured h.scale tc, h.line] with i e z j o b hp hr m ht f l
  exact packet_label o b hp (S := S)
    ⟨hr.trans_le e.1, e.2.2.1, e.2.2.2, hr, min_le_right ..⟩ m ht f l _ j z

theorem api [Press] [FlameAPI] : FlakeAPI where
  freezeY hs hp ht ht' _ hf := by
    have h := hard hs hp ht ht'
    have fr := h.bare (by simp only [shard]; price []) (CupsAPI.y _ hf)
    have c : Ev (1 / shard true ^ 27 ≤ N ^ (-0.2 : ℝ)) := by
      simp only [shard]
      price []
    filter_upwards [fr, c] with i g b
    dsimp only at g
    exact g.mono b
  bad := by
    intro _ p R tc t t' hs hp ht ht' hR _ _ _ hg
    have h := hard hs hp ht ht'
    have d : Ev (A ≤ shard true * R ∧ |Real.sin t| ≤ shard true * R) := by
      simp only [shard]
      price [hR, hs.R_pos]
    have c : Ev (1 / shard true ^ 11 ≤ N ^ (-0.1 : ℝ)) := by
      simp only [shard]
      price []
    filter_upwards [h.flake (FlameAPI.flicker hg) d, c] with i g b
    dsimp only at g ⊢
    rw [show N ^ (-0.02 : ℝ) = 1 / shard true ^ 2 by
      rw [shard, one_div, ← Real.rpow_mul_natCast N_pos.le, ← Real.rpow_neg N_pos.le]
      norm_num]
    exact g.wnorm_le.trans b

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Fragment.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Fragment
