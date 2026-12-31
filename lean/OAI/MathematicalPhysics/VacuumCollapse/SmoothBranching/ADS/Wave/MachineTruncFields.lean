module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Linear calculus in station mechanics

Moment fields (`Single.Fields`):

* Solidity of `Trio.Good p`, useful for differentiating even arcs
  defined without any joint regularity in the sphere and arc variables.
* Pairing, including nondegeneracy at fixed width (`Trio.Good.detect`).
* SO(3) action and angular infinitesimals. We identify components of
  the latter by sphere calculus; pass to the full derivative by solidity,
  shrinking the arc parameter to ensure the rotation is small.

Single-site linear motions and detuning:

* A pointwise operator criterion for retaining latent ('fits') and actual
  ('tight') width.
* `Single.Movement`. For time-shift and dilation the displacement is small
  enough that we need not move the carrier rows; this also gives width for
  the infinitesimal dilation by closure.
* `Single.Tunes`: detuning by angular momentum and word frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove

section
open ZoomCalc
open scoped Matrix

/-! ## Tangents via extending secant slopes -/

namespace TruncAux

variable [Zoom] [ArcTheory]

theorem hasDif_of_slope {f g : K → K} (hg : Arc g)
    (h : ∀ t ∈ delta, t * g t = f t - f 0) : HasDifZ f 0 1 (g 0) := by
  have d : HasDifZ g 0 1 (difZ g 0 1) := hasDifZ_of_arc (by simpa)
  have dt : HasDifZ (fun t => t) (0 : K) 1 1 := HasDifZ.id
  have e := (dt.mul d).add (.const (f 0))
  rw [zero_mul, one_mul, add_zero, add_zero] at e
  refine e.congr ?_
  refine (eventually_high_nhdsZ 0).mono (fun t ht => ?_)
  exact sub_eq_iff_eq_add.mp (h t (mem_delta.mpr (by simpa using ht))).symm |>.symm

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]

theorem secant {P : E → Prop} (h : Solid P) {f : K → E} (af : Arc f) (hf : ∀ t ∈ delta, P (f t)) :
    Arc (shiftZ f) ∧ ∀ t ∈ delta, P (shiftZ f t) := by
  constructor
  · refine Gauze.arc (fun e => ?_)
    have he := ArcTheory.shift (e.arc af)
    convert he using 1
    funext t
    unfold shiftZ
    by_cases ht : t = 0
    · rw [ht, slopeZ_zero, slopeZ_zero, h.eye_dif af hf zero_mem_delta]
    · rw [slopeZ_of_ne _ _ _ ht, slopeZ_of_ne _ _ _ ht, e.smul, e.sub]
  · intro t ht
    unfold shiftZ
    by_cases h0 : t = 0
    · rw [h0, slopeZ_zero]
      exact h.dif af hf zero_mem_delta
    · rw [slopeZ_of_ne _ _ _ h0]
      exact h.smul (h.sub (hf _ (by simpa)) (hf _ zero_mem_delta)) _

end TruncAux

-- These internal impl results use a uniform bundle of prerequisites.

set_option linter.unusedSectionVars false

namespace Trio
open scoped ZoomCalc.ZMove.Side

variable [Zoom] [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]

variable {p q : ℝ} {Y Z : Trio}

/-! ## Solidity -/

theorem good_of_reg (hr : RegularZ p Y Set.univ)
    (hf : ∀ n, Y.first (-n) = Y.first n)
    (hs : ∀ n, Y.second (-n) = Y.second n)
    (ht : ∀ n, Y.third (-n) = -Y.third n) :
    Y.Good p := ⟨⟨hf, hr.fst⟩, ⟨hs, hr.snd.fst⟩, ht, hr.snd.snd⟩

theorem Good.add (hy : Y.Good p) (hz : Z.Good p) : (Y + Z).Good p := by
  refine good_of_reg (hy.reg.add hz.reg) (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · rw [add_first, Pi.add_apply, hy.first.even, hz.first.even]; rfl
  · rw [add_second, Pi.add_apply, hy.second.even, hz.second.even]; rfl
  · rw [add_third, Pi.add_apply, Pi.add_apply, hy.odd, hz.odd, neg_add]

theorem Good.smul (hy : Y.Good p) (a : K) : (a • Y).Good p := by
  refine good_of_reg ((.const a : RegularZ p (fun _ : KS2 => a) Set.univ).smul hy.reg)
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · rw [smul_first, Pi.smul_apply, hy.first.even]; rfl
  · rw [smul_second, Pi.smul_apply, hy.second.even]; rfl
  · rw [smul_third, Pi.smul_apply, hy.odd, smul_neg]; rfl

theorem priced (hy : Lifts Y) : ∃ a, Price a Y :=
  have ⟨p, h⟩ := (compactZ_ksph _).exists_price_image hy
  ⟨p, fun n => h n trivial⟩

theorem solid (p : ℝ) : Solid (Trio.Good p) where
  zero := .zero
  add := Good.add
  smul := Good.smul
  priced hy := priced hy.lifts
  closed := by
    intro Y lim
    apply good_of_reg
    · refine .limit fun q => ?_
      have ⟨Z, hz, e⟩ := lim q
      exact ⟨Z, hz.reg, fun n _ => e.sub_symm n⟩
    all_goals
      intro n
      refine sub_eq_zero.mp (zero_of_price fun q => ?_)
      obtain ⟨Z, hz, e⟩ := lim q
      rcases price_iff.mp e with ⟨a, b, c⟩
      rw [sub_first] at a
      rw [sub_second] at b
      rw [sub_third] at c
    · refine Price.sub_trans (a (-n)) ?_
      rw [hz.first.even]
      exact Price.sub_symm (a n)
    · refine Price.sub_trans (b (-n)) ?_
      rw [hz.second.even]
      exact Price.sub_symm (b n)
    · refine Price.sub_trans (c (-n)) ?_
      rw [hz.odd, neg_sub_neg]
      exact c n

theorem Good.sub (hy : Y.Good p) (hz : Z.Good p) : (Y - Z).Good p :=
  (solid p).sub hy hz

variable {P R : Type} [Reps P R] {μ : MeasureZ P} [μ.Finite] {U : Set P}

theorem reg_integral {Y : P → Trio} (ly : Joint Y μ.set)
    (hy : ∀ t ∈ μ.set, RegularZ p (Y t) Set.univ) :
    RegularZ p (integral μ Y) Set.univ := by
  unfold integral
  apply regularZ_integralZ_finite
  · zmove [ly]; zside
  · exact fun a ha t ht => (hy t ht).hol a ha

theorem good_integral {Y : P → Trio} (ly : Joint Y μ.set)
    (hy : ∀ t ∈ μ.set, (Y t).Good p) : (integral μ Y).Good p := by
  refine good_of_reg (reg_integral ly fun t ht => (hy t ht).reg)
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · rw [integral_first, integral_first]
    exact integralZ_congr' fun t ht => (hy t ht).first.even _
  · rw [integral_second, integral_second]
    exact integralZ_congr' fun t ht => (hy t ht).second.even _
  · rw [integral_third, integral_third, ← integralZ_neg]
    exact integralZ_congr' fun t ht => (hy t ht).odd _

/-! ## Pairing -/

abbrev Fiber := K × K × (Fin 3 → K)
def ip (a b : Fiber) : K := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 ⬝ᵥ b.2.2

theorem pair_eq (Y Z : Trio) : Y.pair Z = ∫ᶻ n, ip (Y n) (Z n) ∂kProb2 := rfl

theorem ip_price {a b : Fiber} (ha : Price p a) (hb : Price q b) : Price (p + q) (ip a b) :=
  ((ha.fst.mul hb.fst).add (ha.snd.fst.mul hb.snd.fst)).add (ha.snd.snd.kdot hb.snd.snd)

@[local zmove] theorem ip_arc {a b : K → Fiber} (ha : Arc a) (hb : Arc b) :
    Arc (fun t => ip (a t) (b t)) := by
  unfold ip dotProduct
  zmove [ha, hb]

@[local zmove] theorem ip_lifts : Lifts (fun x : Fiber × Fiber => ip x.1 x.2) := by
  unfold ip dotProduct
  zmove

theorem ip_integral (a : Fiber) (b : P → Fiber) :
    ip a (integralZ μ b) = ∫ᶻ t, ip a (b t) ∂μ := by
  simp only [ip, fst_integralZ, snd_integralZ, dotProduct, integralZ_apply, integralZ_add,
    integralZ_sum, integralZ_const_mul]

theorem lifts_ip (hy : Lifts Y) (hz : Lifts Z) : Lifts (fun n => ip (Y n) (Z n)) := by
  zmove [hy, hz]
  zside

theorem pair_price (hy : Lifts Y) (hz : Lifts Z) (py : Price p Y) (pz : Price q Z) :
    Price (p + q) (Y.pair Z) := by
  rw [pair_eq, ← zero_add (p + q)]
  refine price_integralZ_finite ?_ (lifts_ip hy hz) fun n _ => ip_price (py n) (pz n)
  rw [kProb_mass]
  exact Price.one

theorem pair_arc {Y Z : K → Trio} (hy : ∀ t ∈ delta, Lifts (Y t)) (hz : ∀ t ∈ delta, Lifts (Z t))
    (ay : Arc Y) (az : Arc Z) : Arc (fun t => (Y t).pair (Z t)) := by
  simp only [pair_eq]
  refine arc_integralZ_finite (fun _ _ => ip_arc (ay _) (az _)) ?_
  exact fun t ht => lifts_ip (hy t ht) (hz t ht)

theorem pair_joint {Y Z : P → Trio} (hy : Joint Y U) (hz : Joint Z U) :
    LiftsOn (fun t => (Y t).pair (Z t)) U := by
  simp only [pair_eq]
  apply LiftsOn.integralZ_finite
  zmove [hy, hz] <;> zside

theorem pair_integral (hy : Lifts Y) {Z : P → Trio} (hz : Joint Z μ.set) :
    Y.pair (integral μ Z) = ∫ᶻ t, Y.pair (Z t) ∂μ := by
  simp only [pair_eq, integral, ip_integral]
  apply integralZ_swap_finite
  zmove [hy, hz] <;> zside

theorem pair_dif {Y Z : K → Trio} (hy : ∀ t ∈ delta, (Y t).Good p)
    (hz : ∀ t ∈ delta, (Z t).Good p) (ay : Arc Y) (az : Arc Z) :
    HasDifZ (fun t => (Y t).pair (Z t)) 0 1
      ((difZ Y 0 1).pair (Z 0) + (Y 0).pair (difZ Z 0 1)) := by
  obtain ⟨ay', hy'⟩ := TruncAux.secant (solid p) ay hy
  obtain ⟨az', hz'⟩ := TruncAux.secant (solid p) az hz
  have h₁ := pair_arc (fun t ht => (hy' t ht).lifts) (fun t ht => (hz t ht).lifts) ay' az
  have h₂ := pair_arc (fun _ _ => (hy 0 zero_mem_delta).lifts) (fun t ht => (hz' t ht).lifts)
    (Arc.const _) az'
  refine (TruncAux.hasDif_of_slope (h₁.add h₂) (fun t _ => ?_)).congr_value ?_
  · rw [mul_add, ← smul_pair, ← pair_smul, smul_shiftZ, smul_shiftZ, sub_pair, pair_sub]
    exact sub_add_sub_cancel ..
  · simp only [shiftZ, slopeZ_zero]

theorem pair_detect (hy : Lifts Y) (h : Y.pair Y = 0) : Y = 0 := by
  rw [pair_eq, kProb_integral (lifts_ip hy hy), smul_eq_mul] at h
  have ip_ineq (x : Fiber) : 0 ≤ ip x x ∧ (ip x x = 0 → x = 0) := by
    have h₁ := mul_self_nonneg x.1
    have h₂ := mul_self_nonneg x.2.1
    have h₃ : 0 ≤ x.2.2 ⬝ᵥ x.2.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ⟨add_nonneg (add_nonneg h₁ h₂) h₃, fun eq => ?_⟩
    have ⟨h₄,h₅⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃).mp eq
    have ⟨h₆,h₇⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp h₄
    exact Prod.ext (mul_self_eq_zero.mp h₆)
      (Prod.ext (mul_self_eq_zero.mp h₇) (dotProduct_self_eq_zero.mp h₅))
  funext n
  rcases (ip_ineq (Y n)).1.eq_or_lt with e|e
  · exact (ip_ineq _).2 e.symm
  have := kArea_pos (lifts_ip hy hy) (fun _ => (ip_ineq _).1) e
  exact ((mul_pos (inv_pos.mpr (mass_kArea_pos _)) this).ne' h).elim

theorem Good.detect (hy : Y.Good p) (hz : Z.Good p)
    (h : ∀ X : Trio, X.Good p → X.pair Y = X.pair Z) : Y = Z := by
  apply sub_eq_zero.mp
  apply pair_detect (hy.sub hz).lifts
  rw [pair_sub, h _ (hy.sub hz), sub_self]

/-! ## Active rotations -/

def turn (r : KS3) : Fiber →ₗ[K] Fiber where
  toFun x := (x.1, x.2.1, KS3.rotate r *ᵥ x.2.2)
  map_add' x y := Prod.ext rfl (Prod.ext rfl (Matrix.mulVec_add r.rotate x.2.2 y.2.2))
  map_smul' a x := Prod.ext rfl (Prod.ext rfl (Matrix.mulVec_smul r.rotate a x.2.2))

theorem act_apply (r : KS3) (Y : Trio) (n : KS2) :
    Y.act r n = turn r (Y (KS2.rotate r⁻¹ n)) := rfl

theorem rot_one (x : Fin 3 → K) : KS3.rotate 1 *ᵥ x = x :=
  (Reads.one.rotate_mulVec (.rep x)).eq (.rep x)
    (.of_forall (by intro; rw [S3.rotate_one, Matrix.one_mulVec]))

theorem rot_mul (r s : KS3) (x : Fin 3 → K) :
    KS3.rotate (r * s) *ᵥ x = KS3.rotate r *ᵥ (KS3.rotate s *ᵥ x) :=
  have hr := Reads.rep r
  have hs := Reads.rep s
  ((hr.mul hs).rotate_mulVec (.rep x)).eq (hr.rotate_mulVec (hs.rotate_mulVec (.rep x)))
    (.of_forall (by intro; rw [S3.rotate_mul, Matrix.mulVec_mulVec]))

theorem rotate_one (n : KS2) : KS2.rotate 1 n = n :=
  Subtype.ext (rot_one _)

theorem rotate_mul (r s : KS3) (n : KS2) :
    KS2.rotate (r * s) n = KS2.rotate r (KS2.rotate s n) :=
  Subtype.ext (rot_mul ..)

theorem turn_apply (r : KS3) (x : Fiber) :
    turn r x = (x.1, x.2.1, KS3.rotate r *ᵥ x.2.2) := rfl

theorem act_one (Y : Trio) : Y.act 1 = Y := by
  funext n
  rw [act_apply, inv_one, rotate_one]
  rw [turn_apply, rot_one]

theorem act_mul (r s : KS3) (Y : Trio) : Y.act (r * s) = (Y.act s).act r := by
  funext n
  rw [act_apply, act_apply, act_apply, mul_inv_rev, rotate_mul]
  simp only [turn_apply, rot_mul]

theorem act_add (r : KS3) (Y Z : Trio) : (Y + Z).act r = Y.act r + Z.act r := by
  funext n; simp only [act_apply, Pi.add_apply, map_add]

theorem act_smul (r : KS3) (a : K) (Y : Trio) : (a • Y).act r = a • Y.act r := by
  funext n; simp only [act_apply, Pi.smul_apply, map_smul]

theorem act_integral (r : KS3) (Y : P → Trio) :
    (integral μ Y).act r = integral μ (fun t => (Y t).act r) := by
  funext n; simp only [act_apply, integral, map_integralZ]

theorem act_price (r : KS3) (py : Price p Y) : Price p (Y.act r) := by
  intro n
  have h := py (KS2.rotate r⁻¹ n)
  refine ⟨h.1, h.2.1, price_krad_iff.mp ?_⟩
  change Price p (krad (KS3.rotate r *ᵥ _))
  have e (v : Fin 3 → K) : krad (r.rotate *ᵥ v) = krad v := by
    apply (sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _)).mp
    rw [krad_sq, krad_sq, KS3.rotate_dot]
  rw [e]
  exact price_krad_iff.mpr h.2.2

theorem reg_act (hp : 0 ≤ p) (r : KS3) (hy : RegularZ p Y Set.univ) :
    RegularZ p (Y.act r) Set.univ := by
  have h : TightZ (KS2.rotate r⁻¹) :=
    tightZ_ks2_rotate.comp_univ (f := fun n : KS2 => (r⁻¹, n)) ((TightZ.const r⁻¹).pair .id)
  rw [show Y.act r = _ from funext (act_apply r Y)]
  exact (hy.pre h hp (fun _ _ => trivial)).linear (turn r)

theorem Good.act (hy : Y.Good p) (hp : 0 ≤ p) (r : KS3) : (Y.act r).Good p := by
  apply good_of_reg (reg_act hp r hy.reg)
  · intro n
    change Y.first (KS2.rotate _ _) = _
    rw [KS2.rotate_neg, hy.first.even]
    rfl
  · intro n
    change Y.second (KS2.rotate _ _) = _
    rw [KS2.rotate_neg, hy.second.even]
    rfl
  · intro n
    change KS3.rotate r *ᵥ Y.third (KS2.rotate _ _) = _
    rw [KS2.rotate_neg, hy.odd, Matrix.mulVec_neg]
    rfl

theorem act_joint {r : P → KS3} {Y : P → Trio} (hr : LiftsOn r U) (hy : Joint Y U) :
    Joint (fun t => (Y t).act (r t)) U := by
  unfold Joint act mk first second third
  zmove [tightZ_ks3_rotate.lifts_univ, tightZ_ks2_rotate.lifts_univ, tightZ_ks3_inv.lifts_univ,
    hr, hy, LiftsOn.mulVec] <;> zside

theorem prob_rotate (r : KS3) {f : KS2 → K} (hf : Lifts f) :
    (∫ᶻ n, f (KS2.rotate r n) ∂kProb2) = integralZ kProb2 f := by
  have hr : Lifts (fun n => f (KS2.rotate r n)) := by
    zmove [hf, tightZ_ks2_rotate.lifts_univ] <;> zside
  rw [kProb_integral hr, kProb_integral hf, kArea2_rotate r hf]

theorem act_pair (r : KS3) (hy : Lifts Y) (hz : Lifts Z) :
    (Y.act r).pair (Z.act r) = Y.pair Z := by
  rw [pair_eq, pair_eq, ← prob_rotate r⁻¹ (lifts_ip hy hz)]
  refine integralZ_congr' fun n _ => ?_
  simp only [ip, act, mk, Function.comp_apply, KS3.rotate_dot]
  rfl

theorem arc_turn {r : K → KS3} {x : K → Fiber} (ar : Arc r) (ax : Arc x) :
    Arc (fun t => turn (r t) (x t)) := by
  refine ⟨ax.1, ax.2.1, fun i => ?_⟩
  have am := tightZ_ks3_rotate.arc ar
  change Arc (fun t => (r t).rotate i ⬝ᵥ (x t).2.2)
  exact Arc.kdot (fun j => am.entry i j) ax.2.2

theorem act_arc {r : K → KS3} {Y : K → Trio} (hp : 0 < p)
    (hy : ∀ t ∈ delta, (Y t).Good p)
    (hr : ∀ t ∈ delta, High p ((r t).1 - (r 0).1)) (ar : Arc r) (ay : Arc Y) :
    Arc (fun t => (Y t).act (r t)) := by
  intro n
  simp only [act_apply]
  apply arc_turn ar
  let g := fun s : KS3 => KS2.rotate s⁻¹ n
  have hg : TightZ g :=
    tightZ_ks2_rotate.comp_univ (f := fun s : KS3 => (s⁻¹, n))
      (tightZ_ks3_inv.pair (.const n))
  refine ArcTheory.arc_diag (fun t u => Y t (g (r u))) (fun t ht => ?_) (fun _ _ => ay _)
  exact (hy t ht).reg.hol (g (r 0)) trivial (hg.arc ar)
    fun u hu => hg.mapsTo hp.le (r 0) trivial (hr u hu)

/-! ## Infinitesimal rotations -/

local notation "V3" => Fin 3 → K
local notation "V4" => Fin 4 → K

def pureQ : (V3) →ₗ[K] (V4) where
  toFun x := packQ x 0
  map_add' x y := by simpa using kpackQ_add x y 0 0
  map_smul' c x := by simpa using kpackQ_smul x c 0

def vecQ : (V4) →ₗ[K] (V3) := ⟨⟨imQ, kimQ_add⟩, fun _ _ => kimQ_smul ..⟩

def productQ : (V4) →ₗ[K] (V4) →ₗ[K] (V4) := by
  refine LinearMap.mk₂ K kmulQ ?_ ?_ ?_ ?_
  all_goals
    intro x y z
    have a := Reads.rep x
    have b := Reads.rep y
    have c := Reads.rep z
  · exact ((a.add b).mulQ c).eq ((a.mulQ c).add (b.mulQ c)) (.of_forall (add_mulQ ..))
  · exact ((a.smul b).mulQ c).eq (a.smul (b.mulQ c)) (.of_forall (smul_mulQ ..))
  · exact (a.mulQ (b.add c)).eq ((a.mulQ b).add (a.mulQ c)) (.of_forall (mulQ_add ..))
  · exact (b.mulQ (a.smul c)).eq (a.smul (b.mulQ c)) (.of_forall (mulQ_smul ..))

theorem rotate_formula (r : KS3) (x : V3) :
    KS3.rotate r *ᵥ x = imQ (KS3.adj r (packQ x 0)) :=
  have a := Reads.rep r
  have b := Reads.rep x
  (a.rotate_mulVec b).eq (a.adj (b.packQ .zero)).imQ (.of_forall (S3.rotate_mulVec ..))

def spin (a : V3) (t : K) : KS3 := KS3.exp ((t / 2) • a)

theorem spin_zero (a : V3) : spin a 0 = 1 := by simp [spin, KS3.exp_zero]

theorem spin_neg (a : V3) (t : K) : spin (-a) t = (spin a t)⁻¹ := by
  rw [spin, spin, smul_neg, KS3.exp_neg]

theorem spin_dif (a : V3) :
    HasDifZ (fun t => (spin a t).1) 0 1 (packQ (((1 : K) / 2) • a) 0) := by
  apply (KPolarAPI.hasDifZ_exp_zero _).congr_line
  refine Filter.Eventually.of_forall fun t => ?_
  rw [zero_add, smul_smul, ← mul_div_assoc, mul_one, zero_add, smul_eq_mul, mul_one]
  rfl

theorem pure_mul (x y : V3) : imQ (kmulQ (packQ x 0) (packQ y 0)) = cross3 x y := by
  simp only [kmulQ, imQ_packQ, reQ_packQ, zero_smul, zero_add]

theorem rotated_dif (a : V3) {f : K → (V3)} {d : V3} (hf : HasDifZ f 0 1 d) :
    HasDifZ (fun t => KS3.rotate (spin a t) *ᵥ f t) 0 1 (cross3 a (f 0) + d) := by
  have h := (((spin_dif a).bilinear (hf.linear pureQ) productQ).bilinear
    (spin_dif (-a)) productQ).linear vecQ
  simp only [rotate_formula, KS3.adj, ← spin_neg]
  simp only [productQ, LinearMap.mk₂_apply, show ∀ x, pureQ x = packQ x 0 from fun _ => rfl,
    show ∀ x, vecQ x = imQ x from fun _ => rfl] at h
  apply h.congr_value
  simp only [spin_zero, KS3.val_one, kone_mulQ, kmulQ_one, kimQ_add, imQ_packQ, pure_mul]
  rw [smul_neg, kcross3_neg, kcross3_swap (f 0), neg_neg, add_right_comm, smul_kcross3,
    ← add_smul, add_halves, one_smul]

section Pullback

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem spherical_dif {f : KS2 → B} {n : KS2} (hf : Hol f (kBall p n)) (a : V3) :
    HasDifZ (fun t => f (KS2.rotate (spin a t) n)) 0 1
      (∑ i, a i • kRderiv i f n) := by
  let L : (V3) →ₗ[K] B := {
    toFun := fun x => ∑ i, cross3 n.1 (cross3 x n.1) i • kRderiv i f n
    map_add' := fun _ _ => by
      simp only [add_kcross3, kcross3_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by
      simp only [smul_kcross3, kcross3_smul, Pi.smul_apply, smul_assoc, Finset.smul_sum,
        RingHom.id_apply] }
  have hL (i : Fin 3) : L (Pi.single i 1) = kRderiv i f n :=
    (KSphCalc.hasDifZ_pull_ks2 hf (kRframe i n)).uniq (hf.has_kRderiv i)
  have ha : L a = ∑ i, a i • kRderiv i f n := by
    conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hL, ← map_smul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  have h : HasDifZ (fun t => (KS2.rotate (spin a t) n).1) 0 1 (cross3 a n.1) :=
    (rotated_dif a (.const n.1)).congr_value (add_zero _)
  refine (Hol.hasDifZ_comp_ks2 (r := p) (f := f) ?_ h).congr_value ?_
  · simpa [spin_zero, rotate_one]
  · rw [spin_zero, rotate_one]
    exact ha

theorem pulled_dif {f : KS2 → B} {n : KS2} (hf : Hol f (kBall p n)) (a : V3) :
    HasDifZ (fun t => f (KS2.rotate (spin a t)⁻¹ n)) 0 1
      (-∑ i, a i • kRderiv i f n) := by
  simpa only [spin_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] using spherical_dif hf (-a)

end Pullback

theorem rD_third (hy : Y.Good p) (i : Fin 3) (n : KS2) :
    (fun j => kRderiv i (fun x => Y.third x j) n) = kRderiv i Y.third n :=
  funext fun j => (((hy.third.apply j).hol n trivial).has_kRderiv i).uniq
    (((hy.third.hol n trivial).has_kRderiv i).apply j)

theorem act_dif_at (hy : Y.Good p) (a : V3) (n : KS2) :
    HasDifZ (fun t => Y.act (spin a t) n) 0 1 (Y.rTurn a n) := by
  have h₁ := pulled_dif (hy.first.reg.hol n trivial) a
  have h₂ := pulled_dif (hy.second.reg.hol n trivial) a
  have h₃ := rotated_dif a (pulled_dif (hy.third.hol n trivial) a)
  refine (h₁.pair (h₂.pair h₃)).congr_value ?_
  simp only [spin_zero, inv_one, rotate_one]
  simp only [rTurn, mk, rD_third hy, smul_eq_mul, sub_eq_add_neg]

/-- A usable arc by taking a sufficiently small step. -/
theorem spin_arc (a : V3) (hp : 0 ≤ p) :
    ∃ r, ∀ c : K, Price r c →
      Arc (fun t => spin a (t * c)) ∧
      ∀ t ∈ delta, High p ((spin a (t * c)).1 - (spin a (0 * c)).1) := by
  obtain ⟨q, hq⟩ := PriceFinite.exists_price (((1 : K) / 2) • a)
  refine ⟨p - q, fun c hc => ?_⟩
  let v := c • (((1 : K) / 2) • a)
  have hv : Price p v := by simpa [v] using hc.smul hq
  have htv (t : K) (ht : t ∈ delta) : High p (t • v - (0 : K) • v) := by
    simpa using (mem_delta.mp ht).smul_price hv
  have e (t : K) : spin a (t * c) = KS3.exp (t • v) := by
    unfold spin v
    rw [← mul_smul, ← mul_smul, ← mul_div_assoc, mul_one]
  simp only [e]
  constructor
  · exact KPolarAPI.ks3_exp (Arc.id.smul (.const v)) fun t ht => (htv t ht).price.mono hp
  · intro t ht
    exact (KPolarAPI.tightZ_exp 0).mapsTo hp ((0 : K) • v)
      (by simp only [Set.mem_ofPred_eq, zero_smul, sub_self]; exact Price.zero)
      (htv t ht)

section

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [PriceGroup E] [PriceSMul K E]

theorem dif_scale {f : K → E} {d : E} (h : HasDifZ f 0 1 d) (c : K) :
    HasDifZ (fun t => f (t * c)) 0 1 (c • d) :=
  (h.dir_smul c).congr_line (Filter.Eventually.of_forall fun t => by
    simp only [zero_add, smul_eq_mul, mul_one])

theorem dif_unscale {f : K → E} {d : E} {c : K} (hc : c ≠ 0)
    (h : HasDifZ (fun t => f (t * c)) 0 1 (c • d)) : HasDifZ f 0 1 d := by
  simpa only [mul_assoc, inv_mul_cancel₀ hc, mul_one, inv_smul_smul₀ hc] using dif_scale h c⁻¹

end

theorem act_small (hp : 0 < p) (a : V3) :
    ∃ c : K, c ≠ 0 ∧ ∀ Y : Trio, Y.Good p →
      let f := fun t => Y.act (spin a (t * c))
      Arc f ∧ (∀ t ∈ delta, (f t).Good p) ∧ difZ f 0 1 = c • Y.rTurn a := by
  obtain ⟨r, hr⟩ := spin_arc a hp.le
  let c := mon r
  obtain ⟨ar, high⟩ := hr c (.mon _)
  refine ⟨c, (mon_pos _).ne', fun Y hy => ?_⟩
  intro f
  have af : Arc f :=
    act_arc hp (fun _ _ => hy) high ar (by intro n; exact Arc.const _)
  have hf (t : K) (_ : t ∈ delta) : (f t).Good p := hy.act hp.le _
  exact ⟨af, hf, funext fun n =>
    (((solid p).hasDifZ af hf zero_mem_delta).apply n).uniq (dif_scale (act_dif_at hy a n) c)⟩

theorem act_dif (hp : 0 < p) (a : V3) (hy : Y.Good p) :
    HasDifZ (fun t => Y.act (spin a t)) 0 1 (Y.rTurn a) := by
  obtain ⟨_, hc, h⟩ := act_small hp a
  obtain ⟨af, hf, df⟩ := h Y hy
  exact dif_unscale hc (((solid p).hasDifZ af hf zero_mem_delta).congr_value df)

theorem Good.rTurn (hy : Y.Good p) (hp : 0 < p) (a : V3) : (Y.rTurn a).Good p := by
  obtain ⟨c, hc, h⟩ := act_small hp a
  obtain ⟨af, hf, df⟩ := h Y hy
  have := ((solid p).dif af hf zero_mem_delta).smul c⁻¹
  rwa [df, inv_smul_smul₀ hc] at this

theorem rTurn_pair (hp : 0 < p) (a : V3) (hy : Y.Good p) (hz : Z.Good p) :
    (Y.rTurn a).pair Z = -Y.pair (Z.rTurn a) := by
  obtain ⟨c, hc, h⟩ := act_small hp a
  obtain ⟨af, hf, df⟩ := h Y hy
  obtain ⟨ag, hg, dg⟩ := h Z hz
  have d := pair_dif hf hg af ag
  simp only [df, dg, zero_mul, spin_zero, act_one, smul_pair, pair_smul,
    act_pair _ hy.lifts hz.lifts, ← mul_add] at d
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp (d.uniq (.const _))).resolve_left hc)

theorem rTurn_eq (hy : Y.Good p) (a : V3) (n : KS2) :
    Y.rTurn a n = ((0, 0, cross3 a (Y n).2.2) : Fiber) - ∑ i, a i • kRderiv i Y n := by
  apply (act_dif_at hy a n).uniq
  have h := pulled_dif (hy.reg.hol n trivial) a
  refine (h.fst.pair (h.snd.fst.pair (rotated_dif a h.snd.snd))).congr_value ?_
  rw [spin_zero, inv_one, rotate_one]
  rw [sub_eq_add_neg]
  exact Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl)

theorem rTurn_price (hp : 0 < p) {a : V3} (hy : Y.Good p) {r : ℝ}
    (ha : Price q a) (py : Price r Y) :
    Price (q + r - p) (Y.rTurn a) := by
  intro n
  rw [rTurn_eq hy]
  refine Price.sub ⟨Price.zero, Price.zero, ?_⟩ (Price.sum fun i _ => ?_)
  · exact (ha.kcross3 (py n).2.2).mono (sub_le_self _ hp.le)
  · rw [add_sub_assoc]
    apply (ha i).smul
    simpa using WidthOp.price (D := kRderiv i) hp.le (hy.reg.hol n trivial)
      (fun y _ => py y) n mem_kBall

@[local zmove] theorem arc_cross {a b : K → (V3)} (ha : Arc a) (hb : Arc b) :
    Arc (fun t => cross3 (a t) (b t)) :=
  ha.bilinear hb (LinearMap.mk₂ K cross3 add_kcross3 (fun _ _ _ => smul_kcross3 ..)
    kcross3_add (fun _ _ _ => kcross3_smul ..))

theorem rTurn_arc {a : K → (V3)} {Y : K → Trio} (hp : 0 < p)
    (hy : ∀ t ∈ delta, (Y t).Good p) (aa : Arc a) (ay : Arc Y) :
    Arc (fun t => (Y t).rTurn (a t)) := by
  intro n
  refine Arc.congr ?_ (fun t ht => (rTurn_eq (hy t ht) _ n).symm)
  have ad (i : Fin 3) : Arc (fun t => kRderiv i (Y t) n) :=
    WidthOp.arc hp.le (fun t ht => (hy t ht).reg.hol n trivial)
      (fun y _ => ay y) n mem_kBall
  zmove [ad, aa, ay]

@[local zmove] theorem lifts_cross :
    Lifts (fun x : (V3) × (V3) => cross3 x.1 x.2) :=
  ⟨fun x => cross3 x.1 x.2, fun _ _ _ h => h.fst.cross3 h.snd⟩

theorem rTurn_joint {a : P → (V3)} {Y : P → Trio} (hp : 0 < p)
    (hy : ∀ t ∈ U, (Y t).Good p) (la : LiftsOn a U) (ly : Joint Y U) :
    Joint (fun t => (Y t).rTurn (a t)) U := by
  refine LiftsOn.congr ?_ (fun x hx => (rTurn_eq (hy x.1 hx) (a x.1) x.2).symm)
  have ld (i : Fin 3) : Joint (fun t => kRderiv i (Y t)) U :=
    LiftOp.liftsOn hp.le (fun _ _ h _ _ => h) (fun t n h => (hy t h).reg.hol n trivial) ly
  zmove [ld, la, ly] <;> zside

end Trio

theorem Trio.fields [Request] [Design] [Block]
    [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    [KmanTheory] [KBridgeTheory] [KPolarAPI] :
    Single.Fields where
  pair_price := Trio.pair_price
  pair_arc := Trio.pair_arc
  pair_joint := Trio.pair_joint
  pair_dif _ := Trio.pair_dif
  solid _ := Trio.solid _
  pair_integral hy := Trio.pair_integral hy
  integral_good _ hy ly := Trio.good_integral ly hy
  act_one := Trio.act_one
  act_mul := Trio.act_mul
  act_add := Trio.act_add
  act_smul := Trio.act_smul
  act_price r := Trio.act_price r
  act_good hp r _ hy := hy.act hp.le r
  act_joint := Trio.act_joint
  act_arc := Trio.act_arc
  act_dif hp a := Trio.act_dif hp a
  act_pair r := Trio.act_pair r
  rTurn_good hp a _ hy := hy.rTurn hp a
  rTurn_price hp _ _ hy := Trio.rTurn_price hp hy
  rTurn_pair hp a := Trio.rTurn_pair hp a
  rTurn_joint := Trio.rTurn_joint
  rTurn_arc := Trio.rTurn_arc

end

open ZoomCalc
open scoped Matrix

namespace TruncAux
open Pack Pack.MomentTheory Pack.TubeTheory

-- This module uses the same lower-level API (price, calculus, moment and
-- tube theory, fits theory) throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [MomentTheory] [TubeTheory] [FitTheory]
variable {p q : ℝ} {C : Canopy} {e : Bool} {X Y : Sheaf} {t a : K}

/-! ## Pointwise width criterion -/

def onWords (F : Word → Rad → Rad) (X : Sheaf) : Sheaf :=
  fun w => F w (X w)

/-- Packetwise criterion for width retention down to tier `p`. -/
structure Keeps (p : ℝ) (F : Word → Rad → Rad) : Prop where
  lifts {X : Sheaf} (hx : X.Plain) : (onWords F X).Lifts
  linear (w : Word) : CLinOn RadNice (F w)
  tube (w : Word) {q : ℝ} (hq : Tier q) (hp : p ≤ q) {s : RayRow} (hs : RowGood q s)
      {x : Rad} (hx : Tube q s x) : Tube q s (F w x)
  flip (w : Word) {x : Rad} (hx : RadNice x) (h : rflip x = x) :
    rflip (F w x) = F w x

namespace Keeps

variable {F : Word → Rad → Rad} (h : Keeps p F)
include h

theorem support {w : Word} (hne : onWords F X w ≠ 0) : X w ≠ 0 := by
  contrapose! hne
  rw [onWords, hne, (h.linear w).zero]

theorem inflate (b : K) (hx : X.Plain) :
    onWords F (X.inflate b) = (onWords F X).inflate b :=
  funext fun w => (h.linear w).smulK (hx.band w).nice _

theorem tight (hc : C.Firm e q) (hp : p ≤ q) (hx : X.Tight C e q) :
    (onWords F X).Tight C e q := by
  have pl := hx.plain hc.ready
  refine { lifts := h.lifts pl
           odd := fun hne => hx.odd (h.support hne)
           shot := fun hne => hx.shot (h.support hne)
           flip := fun w => h.flip w (pl.band w).nice (hx.flip w)
           tube := ?_ }
  intro w
  by_cases hz : onWords F X w = 0
  · rw [hz]
    exact .zero
  have hr := hc.ready.rowPair (hx.shot (h.support hz))
  obtain ⟨x, y, hx, hy, heq⟩ := hx.tube w
  refine ⟨_, _, h.tube w hc.tier hp hr.fst hx, h.tube w hc.tier hp hr.snd hy, ?_⟩
  rw [onWords, heq, (h.linear w).add (hx.rad hr.fst).nice (hy.rad hr.snd).nice]

theorem fits (hc : C.Housed e q) (hp : p ≤ q) (hx : X.Fits C e q) :
    (onWords F X).Fits C e q := by
  rw [Sheaf.fits_iff hc.buffered]
  refine ⟨?_, fun r hqr hr hf =>
    h.tight (hc.wide hr hf) (hp.trans hqr) ((hx.mono hqr).tight hf)⟩
  have eq : (onWords F X).unsat = onWords F X.unsat := by
    rw [Sheaf.unsat_eq, Sheaf.unsat_eq]
    exact (h.inflate 0 (hx.plain hc.buffered)).symm
  rw [eq]
  exact h.tight hc.firmDrop hp hx.unsat

theorem maneuver (hp : p ≤ 0)
    (band : ∀ w, ∀ {x}, RadBand 10 x → RadBand 10 (F w x)) :
    Single.Maneuver (onWords F) where
  tight hc _ hx := h.tight hc (hp.trans (by have := hc.tier.1; linarith)) hx
  fits hc _ hx := h.fits hc (hp.trans (by have := hc.tier.1; linarith)) hx
  plain hx := {
    lifts := h.lifts hx
    short := fun hne => hx.short (h.support hne)
    band := fun w => band w (hx.band w) }
  add hx hy := funext fun w => (h.linear w).add (hx.band w).nice (hy.band w).nice
  smul a _ hx := funext fun w => (h.linear w).smulK (hx.band w).nice _
  inflate b _ hx := h.inflate b hx

end Keeps

/-! ## Small dilation and translation don't move tubes -/

theorem exact_dil (ha : Price 100 (a - 1)) : ExactPrice 0 a := by
  simpa using ExactPrice.one.add (ha.high (by norm_num : (0:ℝ) < 100))

theorem pos_dil (ha : Price 100 (a - 1)) : 0 < a := by
  have h := (ha.high (by norm_num : (0:ℝ) < 100)).abs_lt ExactPrice.one.low
  rw [abs_one] at h
  linarith [(abs_lt.mp h).1]

variable [ArcTheory] [ElemTheory]

theorem short_price {u : K} (hu : u ∈ delta) : Price 100 (u * mon 100) := by
  simpa using (mem_delta.mp hu).price.mul (.mon 100)

/-- Identify a full derivative respecting a solid constraint, from
packetwise derivative formulas and a rescaled arc. -/
theorem packet_dif {P : Sheaf → Prop} (hp : Solid P) {F : K → Sheaf} {r : K}
    (h : Arc (fun t => F (r + t * mon 100)))
    (mem : ∀ t, Price 100 (t - r) → P (F t)) {d : Sheaf}
    (pt : ∀ w z, HasDifZ (fun t => F t w z) r 1 (d w z)) :
    HasDifZ F r 1 d ∧ P d := by
  let g t := F (r + t * mon 100)
  have mg : ∀ t ∈ delta, P (g t) := fun t ht => mem _ (by simpa using short_price ht)
  have dg := hp.hasDifZ h mg zero_mem_delta
  let D := (mon 100)⁻¹ • difZ g 0 1
  have df : HasDifZ F r 1 D := (dg.dir_smul (mon 100)⁻¹).congr_line
    (Filter.Eventually.of_forall fun t => by
      simp [(mon_pos 100).ne'])
  have eq : D = d := funext fun w => funext fun z => ((df.apply w).apply z).uniq (pt w z)
  rw [← eq]
  exact ⟨df, hp.smul (hp.dif h mg zero_mem_delta) _⟩

theorem clin {f : Rad → Rad} (h : IsLinearMap KC f) :
    CLinOn RadNice f :=
  ⟨h.map_zero, fun _ _ c d => by rw [h.map_add, h.map_smul, h.map_smul]⟩

variable {P R : Type} [Reps P R] {U : Set P}

theorem joint {X : P → Sheaf}
    (h : LiftPacket (fun p : P × Word => X p.1 p.2) {p | p.1 ∈ U ∧ IntWord p.2}) :
    Sheaf.Joint X U :=
  h.comp (f := fun p : P × Word × Sp => ((p.1, p.2.1), p.2.2)) (by zmove) (fun _ h => h)

theorem lifts (h : Sheaf.Joint (fun _ : K => X) Set.univ) : X.Lifts :=
  h.liftsVal (Set.mem_univ (0 : K))

theorem first_arg {A B : Type} [Reps A B] {f : P → A} (h : LiftsOn f U) :
    LiftsOn (fun p : P × Word => f p.1) {p | p.1 ∈ U ∧ IntWord p.2} :=
  h.comp (f := Prod.fst) (by zmove) (fun _ h => h.1)

/-! ## Shift -/

theorem shift_joint {X : P → Sheaf} {a : P → K}
    (la : LiftsOn a U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).shift (a t)) U :=
  joint (lifts_rshift (first_arg la) lx.uncurryJ)

theorem shift_motion (ht : Price 100 t) : TightMotion (rshift t) :=
  tight_rshift (ht.mono (by norm_num))

theorem shift (ht : Price 100 t) : Single.Maneuver (Sheaf.shift t) := by
  have h : Keeps 0 (fun _ => rshift t) := {
    lifts := fun hx => lifts (shift_joint (.const t) hx.lifts.joint)
    linear := fun _ => clin (rshift_linear t)
    tube := fun _ _ hp _ _ hs _ hx => hx.rshift_same hs (ht.mono (by linarith [hp.2]))
    flip := fun _ _ _ h => by rw [rflip_rshift, h] }
  exact h.maneuver le_rfl fun _ _ hx => (shift_motion ht).rad (by norm_num) hx

theorem shift_arc {a : K → K} {X : K → Sheaf} (ha : ∀ t ∈ delta, Price 100 (a t))
    (hx : ∀ t ∈ delta, (X t).Plain) (aa : Arc a) (ax : Arc X) :
    Arc (fun t => (X t).shift (a t)) :=
  fun w => arc_rshift (fun t ht => ((hx t ht).band w).band)
    (fun t ht => ((ha t ht).sub (ha _ zero_mem_delta)).high (by norm_num)) aa (ax w)

theorem const_arc (X : Sheaf) : Arc (fun _ : K => X) := by zmove

theorem shift_dif (hx : X.Plain) : HasDifZ (fun t => X.shift t) 0 1 (X.rTime 0) := by
  refine (packet_dif Sheaf.solid_plain ?_ ?_ ?_).1
  · exact shift_arc (fun t ht => by simpa using short_price ht) (fun _ _ => hx) (by zmove)
      (const_arc X)
  · exact fun t ht => (shift (by simpa using ht)).plain hx
  · intro w z
    have eq : X.rTime 0 w = KC.I • mADens 1 (X w) := by
      funext z
      simp [Sheaf.rTime, rEnergy, mADens]
    rw [eq]
    exact (hasDifZ_rshift (hx.band w).ess.softZ).apply z

theorem shift_pair (t lam : K) (hx : X.Plain) (hy : Y.Plain) :
    budPair lam (X.shift t) (Y.shift t) = budPair lam X Y := by
  unfold budPair Sheaf.shift
  refine congrArg (integralZ gridZ) (funext fun w => ?_)
  rw [(rshift_laws t).kip (hx.band w).ess.softZ (hy.band w).ess.softZ]

/-! ## Dilation -/

def amplify (a : K) (x : Rad) : Rad := a.sqrt • rdil a x

theorem map_smulK {f : Rad → Rad} (h : IsLinearMap KC f) (c : K) (x : Rad) :
    f (c • x) = c • f x :=
  (IsLinearMap.mk' f h).map_smul_of_tower c x

theorem amplify_linear (a : K) : IsLinearMap KC (amplify a) where
  map_add x y := by simp only [amplify, (rdil_linear a).map_add, smul_add]
  map_smul c x := by rw [amplify, (rdil_linear a).map_smul, smul_comm, amplify]

theorem dil_joint {X : P → Sheaf} {a : P → K}
    (la : LiftsOn a U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).dil (a t)) U :=
  (joint (X := fun t w => rdil (a t) (X t w))
    (lifts_rdil (first_arg la) lx.uncurryJ)).smulJ la.sqrt

theorem dil_motion (ha : Price 100 (a - 1)) : TightMotion (rdil a) :=
  tight_rdil (pos_dil ha) (exact_dil ha)

theorem dil (ha : Price 100 (a - 1)) : Single.Maneuver (Sheaf.dil a) := by
  have h : Keeps 0 (fun _ => amplify a) := {
    lifts := fun hx => lifts (dil_joint (.const a) hx.lifts.joint)
    linear := fun _ => clin (amplify_linear a)
    tube := fun _ _ hp _ _ hs _ hx =>
      (hx.rdil_same hs (ha.mono (by linarith [hp.2]))).smulK _
    flip := fun _ _ _ h => by rw [amplify, map_smulK rflip_linear, rflip_rdil, h] }
  exact h.maneuver le_rfl fun _ _ hx => ((dil_motion ha).rad (by norm_num) hx).smulK _

theorem dil_price (ha : Price 100 (a - 1)) (px : Price p X) : Price p (X.dil a) := by
  intro w
  have pa : Price 0 a.sqrt := by simpa using (exact_dil ha).price.sqrt
  exact (pa.smul ((dil_motion ha).price (px w))).mono (by simp)

theorem dil_arc {a : K → K} {X : K → Sheaf} (ha : ∀ t ∈ delta, Price 100 (a t - 1))
    (hx : ∀ t ∈ delta, (X t).Plain) (aa : Arc a) (ax : Arc X) :
    Arc (fun t => (X t).dil (a t)) := by
  have h0 := ha 0 zero_mem_delta
  have pos := pos_dil h0
  have low := (exact_dil h0).low
  have diff (t) (ht : t ∈ delta) := (ha t ht).sub_trans h0.sub_symm
  have sq := aa.sqrt low fun t ht => (diff t ht).mono (by norm_num)
  intro w
  have rd : Arc (fun t => rdil (a t) (X t w)) := by
    refine arc_rdil (by norm_num) (fun t ht => ((hx t ht).band w).band) pos ?_ aa (ax w)
    intro t ht
    rw [div_sub_one pos.ne']
    exact ((diff t ht).div low).high (by norm_num)
  exact fun z => sq.smul (rd z)

theorem dil_one (X : Sheaf) : X.dil 1 = X := by
  funext w
  rw [Sheaf.dil, rdil_one, K.sqrt_one, one_smul]

theorem dil_mul (ha : 0 < a) (b : K) (X : Sheaf) :
    X.dil (a * b) = (X.dil b).dil a := by
  funext w
  simp only [Sheaf.dil]
  rw [rdil_mul ha.le, K.sqrt_mul ha.le, map_smulK (rdil_linear a), mul_smul]

theorem smul_complex {A : Type} [AddCommGroup A] [Module K A] [Module KC A]
    [IsScalarTower K KC A] (a : K) (x : A) : a • x = (a : KC) • x :=
  (algebraMap_smul KC a x).symm

theorem kip_smul_left (a : K) (x y : Rad) : kip2 (a • x) y = a • kip2 x y := by
  rw [smul_complex, kip2_smul_left, KC.conj_ofK, KC.smul_def]

theorem kip_smul_right (a : K) (x y : Rad) : kip2 x (a • y) = a • kip2 x y := by
  rw [smul_complex, kip2_smul_right, KC.smul_def]

theorem dil_pair (ha : 0 < a) (lam : K) (hx : X.Plain) (hy : Y.Plain) :
    budPair lam (X.dil a) (Y.dil a) = a * budPair lam X Y := by
  unfold budPair Sheaf.dil
  rw [← integralZ_const_mul]
  refine congrArg (integralZ gridZ) (funext fun w => ?_)
  rw [kip_smul_left, kip_smul_right, ← mul_smul, ← sq, K.sq_sqrt ha.le,
    (rdil_laws ha).kip (hx.band w).ess.softZ (hy.band w).ess.softZ, KC.smul_re]
  ring

theorem dil_inf {S : Sheaf → Prop} (hs : Solid S) (hx : X.Plain) (sx : S X)
    (h : ∀ a, Price 100 (a - 1) → S (X.dil a)) :
    HasDifZ (fun a => X.dil a) 1 1 (X.rDil + (1 / 2 : K) • X) ∧ S X.rDil := by
  let D := X.rDil + (1 / 2 : K) • X
  suffices HasDifZ (fun a => X.dil a) 1 1 D ∧ S D by
    exact ⟨this.1, by simpa [D] using hs.sub this.2 (hs.smul sx (1/2))⟩
  refine packet_dif hs ?_ h ?_
  · exact dil_arc (fun t ht => by simpa using short_price ht) (fun _ _ => hx)
      (by zmove) (const_arc X)
  · intro w z
    have d := (hasDifZ_sqrt zero_lt_one 1).smul
      ((hasDifZ_rdil (hx.band w).ess.softZ).apply z)
    rw [K.sqrt_one, mul_one, rdil_one, one_smul, add_comm] at d
    exact d

/-! ## Infinitesimal dilation -/

theorem cdlin : CLinOn RadNice (mATime 1) :=
  time_laws.act_lin (.const _)

theorem cdreg : RegularZ 10 (1 : KS2 → KC) Set.univ := .const _

theorem rd_plain (hx : X.Plain) :
    HasDifZ (fun a => X.dil a) 1 1 (X.rDil + (1 / 2 : K) • X) ∧ X.rDil.Plain :=
  dil_inf Sheaf.solid_plain hx hx fun _ ha => (dil ha).plain hx

theorem rd_scale (a : K) {x : Rad} (hx : RadNice x) :
    KC.I • mATime 1 (a • x) = a • KC.I • mATime 1 x := by
  rw [cdlin.smulK hx, smul_comm]

theorem rd : Single.Maneuver Sheaf.rDil where
  tight hc _ hx :=
    (dil_inf (Sheaf.solid_tight hc.ready) (hx.plain hc.ready) hx
      (fun _ ha => (dil ha).tight hc hx)).2
  fits hc _ hx :=
    (dil_inf (Sheaf.solid_fits hc.buffered) (hx.plain hc.buffered) hx
      (fun _ ha => (dil ha).fits hc hx)).2
  plain hx := (rd_plain hx).2
  smul a _ hx := funext fun w => rd_scale a (hx.band w).nice
  inflate _ _ hx := funext fun w => rd_scale _ (hx.band w).nice
  add hx hy := by
    funext w
    simp only [Sheaf.rDil, Pi.add_apply, cdlin.add (hx.band w).nice (hy.band w).nice, smul_add]

theorem movement : Single.Movement where
  shift := shift
  shift_price ht _ _ _ px w := (shift_motion ht).price (px w)
  shift_joint _ _ := shift_joint
  shift_arc := shift_arc
  shift_zero X := funext fun w => rshift_zero (X w)
  shift_add s t X := funext fun w => rshift_add s t (X w)
  shift_dif := shift_dif
  shift_pair _ lam _ _ hx hy := shift_pair _ lam hx hy
  dil := dil
  dil_price ha _ _ _ px := dil_price ha px
  dil_joint _ _ := dil_joint
  dil_arc := dil_arc
  dil_one := dil_one
  dil_mul ha _ := dil_mul ha _
  dil_dif hx := (rd_plain hx).1
  dil_pair ha lam _ _ hx hy := dil_pair (pos_dil ha) lam hx hy
  rDil := rd
  rDil_price hx _ px w :=
    (Price.I.smul (time_laws.act_price (by norm_num) cdreg (hx.band w)
      (show Price 0 (1 : KS2 → KC) from fun _ => .one) (px w))).mono (by
        unfold Single.fee; linarith)
  rDil_arc hx ax w z :=
    (Arc.const KC.I).smul' ((time_laws.act_arc (fun _ _ => cdreg)
      (fun t ht => (hx t ht).band w) (fun _ => .const _) (ax w)) z)
  rDil_joint {P R} _ {U X} hx lx := by
    apply joint
    let x (p : P × Word) := X p.1 p.2
    let s := {p : P × Word | p.1 ∈ U ∧ IntWord p.2}
    have h := time_laws.act_lifts (s := s) (x := x) (w := fun _ => 1) (fun _ _ => cdreg)
      (fun p h => (hx p.1 h.1).band p.2) (LiftsOn.const 1) lx.uncurryJ
    exact (LiftsOn.const KC.I).smul h

/-! ## Detuning -/

theorem tune_joint {Ω : P → Fin 3 → K} {ν : P → Word} {X : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (lΩ : LiftsOn Ω U) (lν : LiftsOn ν U)
    (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).detune (Ω t) (ν t)) U := by
  have ang : Sheaf.Joint (fun t w => rang (Ω t) (X t w)) U := joint
    (ang_laws.lifts (fun p h => ((hx p.1 h.1).band p.2).band) (first_arg lΩ) lx.uncurryJ)
  have dot : LiftsOn (fun p : P × Word × Sp => p.2.1 ⬝ᵥ ν p.1)
      {p | p.1 ∈ U ∧ IntWord p.2.1} := by
    unfold dotProduct
    zmove [lν]
    exact fun _ _ _ h => h.1
  exact ang.add (dot.smul lx)

variable (Ω : Fin 3 → K) (ν : Word)

theorem tune_lin (c : K) : CLinOn RadNice (fun x => rang Ω x + c • x) where
  zero := by rw [(ang_laws.lin Ω).zero, smul_zero, add_zero]
  combo hx hy a b := by
    rw [(ang_laws.lin Ω).combo hx.ess.softZ hy.ess.softZ]
    simp only [smul_add, smul_comm c]
    exact add_add_add_comm _ _ _ _

theorem tune : Single.Maneuver (Sheaf.detune Ω ν) := by
  have h : Keeps 0 (fun w x => rang Ω x + (w ⬝ᵥ ν) • x) := {
    lifts := fun hx => lifts (tune_joint (fun _ _ => hx) (.const Ω) (.const ν) hx.lifts.joint)
    linear := fun _ => tune_lin Ω _
    tube := fun _ _ _ _ _ hs _ hx => (ang_laws.tube hs hx Ω).add (hx.smulK _)
    flip := fun _ _ hx h => by rw [rflip_linear.map_add, map_smulK rflip_linear,
      ← ang_laws.rflip hx.ess.softZ, h] }
  exact h.maneuver le_rfl fun _ _ hx => (ang_laws.rad hx Ω).add (hx.smulK _)

theorem tune_price (hx : X.Plain) (hΩ : Price p Ω) (hν : Price p ν) (px : Price q X) :
    Price (p + q - Single.fee) (X.detune Ω ν) := by
  intro w
  have pw : Price (p+q) ((w ⬝ᵥ ν) • X w) := by
    by_cases hw : X w = 0
    · rw [hw, smul_zero]
      exact .zero
    simpa using ((hx.short hw).price.kdot hν).smul (px w)
  have pa := ang_laws.price (hx.band w).band hΩ (px w)
  unfold Single.fee
  exact (pa.mono (by linarith)).add (pw.mono (by linarith))

theorem tune_act (hx : X.Plain) (r : KS3) (α : Word) :
    (X.act r α).detune (KS3.rotate r *ᵥ Ω) ν = (X.detune Ω ν).act r α := by
  funext w
  have x := (hx.band w).ess.softZ
  have y := (rspin_laws r).soft x
  simp only [Sheaf.detune, Sheaf.act]
  rw [(ang_laws.lin _).smul y, ang_laws.rspin x, (rspin_linear r).map_add,
    map_smulK (rspin_linear r), smul_add, smul_comm (w ⬝ᵥ ν)]

theorem tune_shift (hx : X.Plain) (t : K) :
    (X.shift t).detune Ω ν = (X.detune Ω ν).shift t := by
  funext w
  simp only [Sheaf.detune, Sheaf.shift]
  rw [ang_laws.rshift (hx.band w).ess.softZ, (rshift_linear t).map_add,
    map_smulK (rshift_linear t)]

theorem tune_dil (hx : X.Plain) (ha : 0 < a) :
    (X.dil a).detune Ω ν = (X.detune Ω ν).dil a := by
  funext w
  have x := (hx.band w).ess.softZ
  have y := (rdil_laws ha).soft x
  simp only [Sheaf.detune, Sheaf.dil]
  rw [(ang_laws.lin _).smulK y, ang_laws.rdil x Ω ha, (rdil_linear _).map_add,
    map_smulK (rdil_linear _), smul_add, smul_comm (w ⬝ᵥ ν)]

theorem tunes : Single.Tunes where
  maneuver := tune
  price hx _ _ := tune_price _ _ hx
  joint := tune_joint
  arc hx ao an ax w z :=
    (ang_laws.arc (fun t ht => ((hx t ht).band w).band) ao (ax w) z).add
      (((show Arc (fun _ => w) from fun _ => .const _).kdot an).smul (ax w z))
  add Ω W ν n _ hx := by
    funext w
    have e := ang_laws.param (hx.band w).ess.softZ Ω W 1 1
    simp only [one_smul] at e
    simp only [Sheaf.detune, Pi.add_apply, e, dotProduct_add, add_smul]
    exact add_add_add_comm _ _ _ _
  smul a Ω ν _ hx := by
    funext w
    have e := ang_laws.param (hx.band w).ess.softZ Ω Ω a 0
    simp only [zero_smul, add_zero] at e
    rw [Pi.smul_apply, Sheaf.detune, Sheaf.detune, e, dotProduct_smul,
      smul_add, smul_eq_mul, mul_smul]
  pair lam Ω ν _ _ hx hy := by
    unfold budPair Sheaf.detune
    refine congrArg (integralZ gridZ) (funext fun w => ?_)
    rw [kip2_add_left, kip2_add_right, kip_smul_left, kip_smul_right,
      ang_laws.adj (hy.band w).ess.softZ (hx.band w).ess.softZ]
  act r α _ _ _ hx := tune_act _ _ hx r α
  shift _ _ _ _ hx := tune_shift _ _ hx _
  dil ha _ _ _ hx := tune_dil _ _ hx (pos_dil ha)

end TruncAux

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
