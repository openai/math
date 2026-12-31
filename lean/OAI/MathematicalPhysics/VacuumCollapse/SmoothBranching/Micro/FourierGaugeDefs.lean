module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge

/-!
# Basic weighted estimates and gauges

Closed balls, vector-space operations, comparisons, operator bounds.
This also lets us use general gauge tools, e.g. to access a bundled
normed space when needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

variable {I J K : Type} {n : ℕ}

/-! ## Algebra of weights -/

namespace Wt

variable (w v : Wt I)

theorem nonneg (i) : 0 ≤ w i := (w.pos i).le

theorem ne_zero (i) : w i ≠ 0 := (w.pos i).ne'

@[simp] theorem one_apply (i : I) : (1 : Wt I) i = 1 := rfl
@[simp] theorem mul_apply (i) : (w * v) i = w i * v i := rfl
@[simp] theorem inv_apply (i) : w⁻¹ i = (w i)⁻¹ := rfl
@[simp] theorem div_apply (i) : (w / v) i = w i / v i := rfl

theorem ext' {w v : Wt I} (h : ∀ i, w i = v i) : w = v := Wt.ext (funext h)

instance : CommGroup (Wt I) where
  mul_assoc _ _ _ := ext' fun _ => mul_assoc ..
  one_mul _ := ext' fun _ => one_mul _
  mul_one _ := ext' fun _ => mul_one _
  inv_mul_cancel w := ext' fun _ => inv_mul_cancel₀ (w.ne_zero _)
  div_eq_mul_inv _ _ := ext' fun _ => div_eq_mul_inv ..
  mul_comm _ _ := ext' fun _ => mul_comm ..

instance : PartialOrder (Wt I) :=
  PartialOrder.lift Wt.val (fun _ _ => Wt.ext)

instance : IsOrderedMonoid (Wt I) where
  mul_le_mul_left _ _ h w i := mul_le_mul_of_nonneg_right (h i) (w.nonneg i)

theorem le_iff : w ≤ v ↔ ∀ i, w i ≤ v i := .rfl

@[simp] theorem pull_apply (f : J → I) (j) : w.pull f j = w (f j) := rfl

@[simp] theorem fiber_apply (p : I × J) : w.fiber p = w p.1 := rfl

@[simp] theorem fiber_one : (1 : Wt I).fiber = (1 : Wt (I × J)) := rfl

theorem fiber_mul : (w * v).fiber = (w.fiber * v.fiber : Wt (I × J)) := rfl

theorem fiber_inv : (w⁻¹).fiber = ((w.fiber)⁻¹ : Wt (I × J)) := rfl

def rpow (s : ℝ) : Wt I :=
  ⟨fun i => w i ^ s, fun _ => Real.rpow_pos_of_pos (w.pos _) s⟩

@[simp] theorem rpow_apply (s : ℝ) (i) : w.rpow s i = w i ^ s := rfl

end Wt

/-! ## Ball and Fits -/

/-- Gauge on weighted arrays. Its ball predicate is `Ball w`, its membership
predicate is `Fits w`. -/
def wg (w : Wt I) : Gauge (Arr I) := ⟨Ball w⟩

def wnorm (w : Wt I) : Arr I → ℝ := (wg w).norm

theorem wg_valid (w : Wt I) : (wg w).Valid := by
  -- Sup of finite square sums of scaled coordinate gauges.
  let p (i : I) : Gauge (Arr I) :=
    Gauge.ofNorm.pull (fun x => w i • x i)
  have hp (i) : (p i).Valid :=
    Gauge.ofNorm_valid.pull (fun _ _ => smul_add ..) (fun a x => smul_comm (w i) a (x i))
  have hm (i x) : (p i).mem x := ⟨_, le_rfl⟩
  have hn (i x) : (p i).norm x = w i * ‖x i‖ := by
    calc
      _ = ‖w i • x i‖ := le_antisymm ((hp i).norm_le le_rfl) ((hp i).self (hm i x))
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (w.nonneg i)]
  have heq : wg w = Gauge.all (Gauge.sumSq p) := by
    apply Gauge.ext
    intro x r
    change Ball w x r ↔ 0 ≤ r ∧ ∀ s : Finset I, 0 ≤ r ∧ (∀ i ∈ s, (p i).mem x) ∧
      ∑ i ∈ s, ((p i).norm x) ^ 2 ≤ r ^ 2
    simp only [hn]
    exact ⟨fun h => ⟨h.nonneg, fun s => ⟨h.nonneg, fun i _ => hm i x, h.bound s⟩⟩,
      fun h => ⟨h.1, fun s => (h.2 s).2.2⟩⟩
  rw [heq]
  exact Gauge.all_valid (fun _ => Gauge.sumSq_valid (fun i _ => hp i))

section
variable {w w' : Wt I} {x y : Arr I} {r s c : ℝ}

theorem Ball.mono (hx : Ball w x r) (h : r ≤ s) : Ball w x s :=
  (wg_valid w).mono hx h

theorem Ball.zero : Ball w (0 : Arr I) 0 :=
  (wg_valid w).zero

theorem Ball.zero_of_nonneg (hr : 0 ≤ r) : Ball w (0 : Arr I) r :=
  (wg_valid w).zero_of_nonneg hr

theorem Ball.add (hx : Ball w x r) (hy : Ball w y s) :
    Ball w (x + y) (r + s) :=
  (wg_valid w).add hx hy

theorem Ball.neg (hx : Ball w x r) : Ball w (-x) r :=
  (wg_valid w).neg hx

theorem Ball.sub (hx : Ball w x r) (hy : Ball w y s) :
    Ball w (x - y) (r + s) :=
  (wg_valid w).sub hx hy

theorem Ball.rsmul (hx : Ball w x r) (a : ℝ) :
    Ball w (a • x) (|a| * r) :=
  (wg_valid w).smul a hx

theorem Ball.sum {ι : Type*} {t : Finset ι} {f : ι → Arr I} {a : ι → ℝ}
    (h : ∀ i ∈ t, Ball w (f i) (a i)) :
    Ball w (∑ i ∈ t, f i) (∑ i ∈ t, a i) :=
  (wg_valid w).sum h

theorem Ball.dom_mul (hx : Ball w x r) (hc : 0 ≤ c)
    (h : ∀ i, w' i * ‖y i‖ ≤ c * (w i * ‖x i‖)) :
    Ball w' y (c * r) := by
  refine ⟨mul_nonneg hc hx.nonneg, fun s => ?_⟩
  refine (Finset.sum_le_sum (fun i (_ : i ∈ s) => pow_le_pow_left₀
    (mul_nonneg (w'.nonneg i) (norm_nonneg _)) (h i) 2)).trans ?_
  simp only [mul_pow c, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hx.bound s) (sq_nonneg c)

theorem Ball.dom (hx : Ball w x r)
    (h : ∀ i, w' i * ‖y i‖ ≤ w i * ‖x i‖) :
    Ball w' y r :=
  ⟨hx.nonneg, fun s => le_trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀
    (mul_nonneg (w'.nonneg i) (norm_nonneg _)) (h i) 2) (hx.bound s)⟩

theorem Ball.of_le (hx : Ball w x r) (h : ∀ i, ‖y i‖ ≤ ‖x i‖) :
    Ball w y r :=
  hx.dom fun i => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem Ball.wmono (hx : Ball w x r) (h : w' ≤ w) :
    Ball w' x r :=
  hx.dom fun i => mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem Ball.wmono_mul (hx : Ball w x r) (hc : 0 ≤ c) (h : ∀ i, w' i ≤ c * w i) :
    Ball w' x (c * r) :=
  hx.dom_mul hc fun i => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem Ball.smul (hx : Ball w x r) (a : ℂ) :
    Ball w (a • x) (‖a‖ * r) :=
  hx.dom_mul (norm_nonneg a) fun i => by
    rw [Pi.smul_apply, norm_smul, mul_left_comm]

theorem Ball.coord (hx : Ball w x r) (i) : w i * ‖x i‖ ≤ r :=
  le_of_sq_le_sq (by simpa using hx.bound {i}) hx.nonneg

theorem Ball.coord_le (hx : Ball w x r) (i) : ‖x i‖ ≤ r / w i :=
  (le_div_iff₀' (w.pos i)).mpr (hx.coord i)

theorem Ball.eq_zero (hx : Ball w x 0) : x = 0 :=
  funext fun i => norm_le_zero_iff.mp (by simpa using hx.coord_le i)

theorem wg_separated (w : Wt I) : (wg w).Separated :=
  fun _ => Ball.eq_zero

theorem wnorm_nonneg (w : Wt I) (x : Arr I) : 0 ≤ wnorm w x :=
  (wg_valid w).norm_nonneg _

@[simp] theorem wnorm_zero (w : Wt I) : wnorm w 0 = 0 :=
  (wg_valid w).norm_zero

theorem Ball.wnorm_le (hx : Ball w x r) : wnorm w x ≤ r :=
  (wg_valid w).norm_le hx

theorem Ball.fits (hx : Ball w x r) : Fits w x := ⟨_, hx⟩

theorem Fits.self (hx : Fits w x) : Ball w x (wnorm w x) :=
  (wg_valid w).self hx

theorem Fits.zero : Fits w (0 : Arr I) :=
  Ball.zero.fits

theorem Fits.add (hx : Fits w x) (hy : Fits w y) : Fits w (x + y) :=
  (wg_valid w).add_mem hx hy

theorem Fits.neg (hx : Fits w x) : Fits w (-x) :=
  (wg_valid w).neg_mem hx

theorem Fits.sub (hx : Fits w x) (hy : Fits w y) : Fits w (x - y) :=
  (wg_valid w).sub_mem hx hy

theorem Fits.rsmul (hx : Fits w x) (a : ℝ) : Fits w (a • x) :=
  (wg_valid w).smul_mem a hx

theorem Fits.smul (hx : Fits w x) (a : ℂ) : Fits w (a • x) :=
  (hx.self.smul a).fits

theorem Fits.sum {ι : Type*} {t : Finset ι} {f : ι → Arr I}
    (h : ∀ i ∈ t, Fits w (f i)) :
    Fits w (∑ i ∈ t, f i) :=
  (Ball.sum (fun i hi => (h i hi).self)).fits

theorem ball_iff : Ball w x r ↔ Fits w x ∧ wnorm w x ≤ r :=
  (wg_valid w).ball_iff

theorem Fits.ball_iff (hx : Fits w x) : Ball w x r ↔ wnorm w x ≤ r :=
  ⟨Ball.wnorm_le, hx.self.mono⟩

theorem Fits.wmono (hx : Fits w x) (h : w' ≤ w) : Fits w' x :=
  (hx.self.wmono h).fits

end

/-! ## Operator bounds -/

/-- Operator gauge; its ball predicate is `Bd w z`, its membership predicate
is `Maps w z`. Not necessarily separated; we don't constrain the action
outside the weighted space. -/
def opGauge (w : Wt I) (z : Wt J) : Gauge (Op I J) := ⟨Bd w z⟩

def bdNorm (w : Wt I) (z : Wt J) : Op I J → ℝ := (opGauge w z).norm

theorem bd_iff_op {w : Wt I} {z : Wt J} {T : Op I J} {c : ℝ} :
    Bd w z T c ↔ (wg w).op (wg z) T c :=
  ⟨fun h => ⟨h.nonneg, fun _ _ => h.ap⟩,
    fun h => ⟨h.1, fun hx => h.2 hx⟩⟩

theorem opGauge_valid (w : Wt I) (z : Wt J) : (opGauge w z).Valid := by
  have h : opGauge w z = ((wg w).op (wg z)).pull (fun T : Op I J => T) :=
    Gauge.ext fun _ _ => bd_iff_op
  rw [h]
  exact ((wg_valid w).op (wg_valid z)).pull (fun _ _ => rfl) (fun _ _ => rfl)

section
variable {w : Wt I} {z : Wt J} {v : Wt K}
  {T S : Op I J} {U : Op J K} {c d : ℝ}

theorem Bd.mono (hT : Bd w z T c) (h : c ≤ d) : Bd w z T d :=
  (opGauge_valid w z).mono hT h

theorem Bd.zero : Bd w z (0 : Op I J) 0 :=
  (opGauge_valid w z).zero

theorem Bd.zero_of_nonneg (hc : 0 ≤ c) : Bd w z (0 : Op I J) c :=
  (opGauge_valid w z).zero_of_nonneg hc

theorem Bd.add (hT : Bd w z T c) (hS : Bd w z S d) :
    Bd w z (T + S) (c + d) :=
  (opGauge_valid w z).add hT hS

theorem Bd.neg (hT : Bd w z T c) : Bd w z (-T) c :=
  (opGauge_valid w z).neg hT

theorem Bd.sub (hT : Bd w z T c) (hS : Bd w z S d) :
    Bd w z (T - S) (c + d) :=
  (opGauge_valid w z).sub hT hS

theorem Bd.rsmul (hT : Bd w z T c) (a : ℝ) :
    Bd w z (a • T) (|a| * c) :=
  (opGauge_valid w z).smul a hT

theorem Bd.sum {ι : Type*} {t : Finset ι} {f : ι → Op I J} {a : ι → ℝ}
    (h : ∀ i ∈ t, Bd w z (f i) (a i)) :
    Bd w z (∑ i ∈ t, f i) (∑ i ∈ t, a i) :=
  (opGauge_valid w z).sum h

theorem Bd.smul (hT : Bd w z T c) (a : ℂ) :
    Bd w z (a • T) (‖a‖ * c) :=
  ⟨mul_nonneg (norm_nonneg _) hT.nonneg,
    fun hx => by rw [mul_assoc]; exact (hT.ap hx).smul a⟩

theorem Bd.maps (hT : Bd w z T c) : Maps w z T := ⟨_, hT⟩

theorem Maps.self (hT : Maps w z T) : Bd w z T (bdNorm w z T) :=
  (opGauge_valid w z).self hT

theorem Maps.zero : Maps w z (0 : Op I J) :=
  Bd.zero.maps

theorem Maps.add (hT : Maps w z T) (hS : Maps w z S) : Maps w z (T + S) :=
  (opGauge_valid w z).add_mem hT hS

theorem Maps.neg (hT : Maps w z T) : Maps w z (-T) :=
  (opGauge_valid w z).neg_mem hT

theorem Maps.sub (hT : Maps w z T) (hS : Maps w z S) : Maps w z (T - S) :=
  (opGauge_valid w z).sub_mem hT hS

theorem Maps.rsmul (hT : Maps w z T) (a : ℝ) : Maps w z (a • T) :=
  (opGauge_valid w z).smul_mem a hT

theorem Maps.smul (hT : Maps w z T) (a : ℂ) : Maps w z (a • T) :=
  (hT.self.smul a).maps

theorem Maps.sum {ι : Type*} {t : Finset ι} {f : ι → Op I J}
    (h : ∀ i ∈ t, Maps w z (f i)) :
    Maps w z (∑ i ∈ t, f i) :=
  (Bd.sum (fun i hi => (h i hi).self)).maps

theorem bd_iff : Bd w z T c ↔ Maps w z T ∧ bdNorm w z T ≤ c :=
  (opGauge_valid w z).ball_iff

theorem Bd.bdNorm_le (hT : Bd w z T c) : bdNorm w z T ≤ c :=
  (opGauge_valid w z).norm_le hT

theorem Bd.comp (hU : Bd z v U d) (hT : Bd w z T c) :
    Bd w v (U ∘ₗ T) (d * c) :=
  bd_iff_op.mpr (Gauge.op_comp (f := T) (g := U) (bd_iff_op.mp hU) (bd_iff_op.mp hT))

theorem Bd.id : Bd w w LinearMap.id 1 :=
  ⟨zero_le_one, fun hx => by rw [one_mul]; exact hx⟩

theorem Bd.wmono (hT : Bd w z T c) {w' z'} (hw : w ≤ w') (hz : z' ≤ z) :
    Bd w' z' T c :=
  ⟨hT.nonneg, fun hx => (hT.ap (hx.wmono hw)).wmono hz⟩

theorem Maps.comp (hU : Maps z v U) (hT : Maps w z T) :
    Maps w v (U ∘ₗ T) :=
  (hU.self.comp hT.self).maps

theorem Maps.id : Maps w w LinearMap.id :=
  Bd.id.maps

theorem Maps.wmono (hT : Maps w z T) {w' z'} (hw : w ≤ w') (hz : z' ≤ z) :
    Maps w' z' T :=
  (hT.self.wmono hw hz).maps

theorem Maps.ap (hT : Maps w z T) {x : Arr I} (hx : Fits w x) : Fits z (T x) :=
  (hT.self.ap hx.self).fits

theorem Bd.ap_one (hT : Bd w z T c) {x : Arr I} (hx : Ball w x 1) :
    Ball z (T x) c := by
  simpa only [mul_one] using hT.ap hx

theorem Bd.of_unit_ball (h : ∀ x, Ball w x 1 → Ball z (T x) c) : Bd w z T c :=
  bd_iff_op.mpr <| Gauge.op_of_unit (wg_valid w) (wg_valid z)
    (fun a x _ => T.map_smul_of_tower a x) (fun x => h x)

theorem Bd.congr (hT : Bd w z T c) (h : ∀ x, Fits w x → T x = S x) :
    Bd w z S c :=
  ⟨hT.nonneg, fun hx => by rw [← h _ hx.fits]; exact hT.ap hx⟩

theorem Maps.congr (hT : Maps w z T) (h : ∀ x, Fits w x → T x = S x) :
    Maps w z S :=
  (hT.self.congr h).maps

end

/-! ## Gauge for continuous periodic functions -/

section
variable {E F G : Type*} {f g : V n → E}

theorem TPer.map (hf : TPer f) (p : E → F) : TPer (fun x => p (f x)) :=
  fun x k => congrArg p (hf x k)

theorem TPer.map₂ (hf : TPer f) {g : V n → F} (hg : TPer g) (p : E → F → G) :
    TPer (fun x => p (f x) (g x)) :=
  fun x k => congrArg₂ p (hf x k) (hg x k)

theorem TPer.const (a : E) : TPer (fun _ : V n => a) := fun _ _ => rfl

theorem TPer.zero [Zero E] : TPer (0 : V n → E) := .const _

theorem TPer.add [Add E] (hf : TPer f) (hg : TPer g) : TPer (f + g) :=
  hf.map₂ hg (· + ·)

theorem TPer.neg [Neg E] (hf : TPer f) : TPer (-f) :=
  hf.map (-·)

theorem TPer.sub [Sub E] (hf : TPer f) (hg : TPer g) : TPer (f - g) :=
  hf.map₂ hg (· - ·)

theorem TPer.const_smul [SMul F E] (hf : TPer f) (c : F) : TPer (c • f) :=
  hf.map (c • ·)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def torGauge (w : Wt (Λ n)) : Gauge (V n → E) := ⟨TorBall w⟩

/-- Fourier coefficients of a scalar projection. -/
def rayAnalyze (L : E →L[ℝ] ℝ) : (V n → E) →ₗ[ℝ] Arr (Λ n) :=
  analyze.restrictScalars ℝ ∘ₗ
    (Complex.ofRealCLM.comp L).toLinearMap.compLeft _

theorem TorBall.ray {w : Wt (Λ n)} {r} (hf : TorBall w f r) (L : E →L[ℝ] ℝ) :
    Ball w (rayAnalyze L f) (‖L‖ * r) :=
  hf.bound L

theorem torGauge_valid (w : Wt (Λ n)) : (torGauge (E := E) w).Valid := by
  let p := (Gauge.ofNorm (E := E →L[ℝ] ℝ)).op (wg w)
  let s (f : V n → E) := TPer f ∧ Continuous f
  have heq : torGauge w = p.pullOn s (fun f L => rayAnalyze L f) := by
    apply Gauge.ext
    intro f r
    constructor
    · intro (hf : TorBall w f r)
      refine ⟨⟨hf.per, hf.continuous⟩, hf.nonneg, fun L t hL => ?_⟩
      rw [mul_comm]
      exact (hf.ray L).mono (mul_le_mul_of_nonneg_right hL hf.nonneg)
    · rintro ⟨⟨hp, hc⟩, hr, h⟩
      refine ⟨hp, hc, hr, fun L => ?_⟩
      rw [mul_comm]
      exact @h L _ le_rfl
  rw [heq]
  exact (Gauge.ofNorm_valid.op (wg_valid w)).pullOn
    ⟨TPer.zero, continuous_zero⟩
    (fun _ _ h g => ⟨h.1.add g.1, h.2.add g.2⟩)
    (fun a _ h => ⟨h.1.const_smul a, h.2.const_smul a⟩)
    (fun _ _ _ _ => funext fun L => map_add (rayAnalyze L) _ _)
    (fun _ _ _ => funext fun L => map_smul (rayAnalyze L) _ _)

variable {w w' : Wt (Λ n)} {r s c : ℝ}

theorem TorBall.mono (hf : TorBall w f r) (h : r ≤ s) : TorBall w f s :=
  (torGauge_valid w).mono hf h

theorem TorBall.zero : TorBall w (0 : V n → E) 0 :=
  (torGauge_valid w).zero

theorem TorBall.zero_of_nonneg (hr : 0 ≤ r) : TorBall w (0 : V n → E) r :=
  (torGauge_valid w).zero_of_nonneg hr

theorem TorBall.add (hf : TorBall w f r) (hg : TorBall w g s) :
    TorBall w (f + g) (r + s) :=
  (torGauge_valid w).add hf hg

theorem TorBall.neg (hf : TorBall w f r) : TorBall w (-f) r :=
  (torGauge_valid w).neg hf

theorem TorBall.sub (hf : TorBall w f r) (hg : TorBall w g s) :
    TorBall w (f - g) (r + s) :=
  (torGauge_valid w).sub hf hg

theorem TorBall.smul (hf : TorBall w f r) (a : ℝ) :
    TorBall w (a • f) (|a| * r) :=
  (torGauge_valid w).smul a hf

theorem TorBall.sum {ι : Type*} {t : Finset ι} {f : ι → V n → E} {a : ι → ℝ}
    (h : ∀ i ∈ t, TorBall w (f i) (a i)) :
    TorBall w (∑ i ∈ t, f i) (∑ i ∈ t, a i) :=
  (torGauge_valid w).sum h

theorem TorBall.wmono (hf : TorBall w f r) (h : w' ≤ w) :
    TorBall w' f r :=
  ⟨hf.per, hf.continuous, hf.nonneg, fun L => (hf.bound L).wmono h⟩

theorem TorBall.wmono_mul (hf : TorBall w f r) (hc : 0 ≤ c)
    (h : ∀ k, w' k ≤ c * w k) : TorBall w' f (c * r) :=
  ⟨hf.per, hf.continuous, mul_nonneg hc hf.nonneg, fun L => by
    rw [mul_left_comm]
    exact (hf.bound L).wmono_mul hc h⟩

theorem TorBall.clm [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : TorBall w f r)
    (A : E →L[ℝ] F) : TorBall w (fun x => A (f x)) (‖A‖ * r) :=
  ⟨hf.per.map A, A.continuous.comp hf.continuous, mul_nonneg (norm_nonneg _) hf.nonneg,
    fun L => by
      rw [← mul_assoc]
      exact (hf.bound (L.comp A)).mono (mul_le_mul_of_nonneg_right
        (L.opNorm_comp_le A) hf.nonneg)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
