module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord.Camera

/-!
# Singular endpoint calculation and chord theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open WGeo Set Filter
open scoped Real
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Regularizing at a chosen endpoint

Through the proof we can work one endpoint at a time; the cap constructions
extend smoothly there (and on the open interval). -/

lemma silk_sin {s} : Silk Real.sin s := Silk.all Real.contDiff_sin
lemma silk_cos {s} : Silk Real.cos s := Silk.all Real.contDiff_cos

section

variable {b s ε : ℝ}

lemma cos_nz (h : Real.sin s = 0) : Real.cos s ≠ 0 := by
  intro hz
  simpa [h, hz] using Real.sin_sq_add_cos_sq s

lemma punct : ∀ᶠ r in 𝓝[≠] s, Real.sin r ≠ 0 := by
  rcases eq_or_ne (Real.sin s) 0 with h | h
  · exact (Real.hasDerivAt_sin s).eventually_ne (cos_nz h)
  · exact (silk_sin.ct.eventually_ne h).filter_mono nhdsWithin_le_nhds

def Good (b s : ℝ) : Prop := Real.sin s = 0 → s = b

lemma Good.ev (h : Good b s) : ∀ᶠ r in 𝓝 s, Good b r := by
  filter_upwards [eventually_nhdsWithin_iff.mp (punct (s := s))] with r hr he
  have : r = s := by_contra fun a => (hr a he)
  subst r
  exact h he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hat (b : ℝ) (f : ℝ × ℝ → E) : ℝ × ℝ → E :=
  Division.quot (fun x => Real.sin x.2) (fun x => f x - f (x.1, b))

variable {f : ℝ × ℝ → E}

omit [NormedSpace ℝ E] in
lemma Good.vanish (h : Good b s) (hz : Real.sin s = 0) :
    f (ε, s) - f (ε, b) = 0 := by rw [h hz, sub_self]

lemma Good.hat (h : Good b s) :
    Real.sin s • hat b f (ε, s) = f (ε, s) - f (ε, b) :=
  Division.smul_quot (f := fun x => Real.sin x.2) (x := (ε, s))
    (g := fun x => f x - f (x.1, b)) h.vanish

lemma hat_silk [CompleteSpace E] (d : ∀ r, Silk f (0, r)) (h : Good b s) :
    Silk (hat b f) (0, s) := by
  have n : Silk (fun x => f x - f (x.1, b)) (0, s) :=
    (d s).sub ((d b).after (Silk.id.fst.prod Silk.const))
  have t : Silk (fun x => Real.sin x.2) ((0 : ℝ), s) :=
    silk_sin.comp Silk.id.snd
  rcases eq_or_ne (Real.sin s) 0 with he | he
  · refine t.quot n ?_ ((continuousAt_snd.eventually h.ev).mono fun _ hu => hu.vanish)
    have df := (Real.hasDerivAt_sin s).hasFDerivAt.comp (f := Prod.snd) ((0 : ℝ), s) hasFDerivAt_snd
    unfold Function.comp at df
    rw [df.fderiv]
    intro hz
    apply cos_nz he
    simpa using DFunLike.congr_fun hz (0, 1)
  · refine ((t.inv he).smul n).congr ?_
    filter_upwards [t.ct.eventually_ne he, continuousAt_snd.eventually h.ev] with ⟨ε, r⟩ hr hg
    dsimp only
    rw [← hg.hat, inv_smul_smul₀ hr]

lemma hat0 [CompleteSpace E] (d : ∀ r, Silk f (0, r)) (hb : Real.sin b = 0)
    (h : Good b s) {g : ℝ → E} (hg : Silk g s)
    (e : ∀ r, f (0, r) = Real.sin r • g r) :
    hat b f (0, s) = g s := by
  apply tendsto_nhds_unique ((hat_silk d h).right.ct.continuousWithinAt (s := {s}ᶜ))
  refine (hg.ct.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [punct, h.ev.filter_mono nhdsWithin_le_nhds] with r hr hv
  apply smul_right_injective _ hr
  dsimp only
  rw [hv.hat, e, e, hb, zero_smul, sub_zero]

end

def horizontal : V 3 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  ⟨⟨vecT 0, fun u v => by simpa using Ray.vecT_add 0 0 u v⟩,
    fun a u => Ray.vecT_smul_zero ..⟩

lemma Silk.dotP {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → V 3} {A : X → Mat 4 4} {x}
    (hf : Silk f x) (ha : Silk A x) (hg : Silk g x) :
    Silk (fun y => horizontal (f y) ⬝ᵥ A y *ᵥ horizontal (g y)) x :=
  ((hf.lin horizontal).lin (biCL (dotProductBilin ℝ ℝ))).app
    ((ha.lin (biCL (Matrix.mulVecBilin ℝ ℝ))).app (hg.lin horizontal))

lemma Head.dotP {f g : ℝ → V 3} {A : ℝ → Mat 4 4} {a b} {n m}
    (hf : Head n f a) (ha : Head 0 A ESU.eta) (hg : Head m g b) :
    Head (n + m) (fun y => horizontal (f y) ⬝ᵥ A y *ᵥ horizontal (g y)) (a ⬝ᵥ b) := by
  have h := ha.bi (hg.lin horizontal) (biCL (Matrix.mulVecBilin ℝ ℝ))
  rw [zero_add] at h
  refine ((hf.lin horizontal).dot h).eq ?_
  change vecT 0 a ⬝ᵥ ESU.eta *ᵥ vecT 0 b = _
  rw [Ray.eta_vecT, Ray.dot_vecT, zero_mul, zero_add, space_vecT]

namespace Bench.Lens

variable [Bench] [Lens] {ε s : ℝ}

lemma z_fine (s : ℝ) : Silk (fun p => z p.1 p.2) (0, s) :=
  (silk_Q ok ne).left.lin reL

lemma bars_fine (i) (s : ℝ) : Silk (fun p => bars p.1 p.2 i) (0, s) :=
  (silk_Y ok ne _).left

lemma base_fine (i) : Silk (fun r => base r i) s :=
  Silk.const.smul (silk_axes hw _)

lemma Open.zne (hs : Open s) : z 0 s ≠ 0 := z0.symm ▸ mul_ne_zero pos.ne' hs.sin_pos.ne'

lemma Open.image_head (hs : Open s) (i) :
    Head 0 (fun ε => image ε s i) (base s i) := by
  rw [← image0 hs.sin_pos.ne']
  exact (((z_fine s).left.inv hs.zne).smul (bars_fine i s).left).h0

omit [Bench] [Lens] in
lemma Open.good (hs : Open s) {b} : Good b s :=
  fun h => False.elim (hs.sin_pos.ne' h)

/-- Data at one endpoint. The filter for approaching it can be
either one-sided filter. -/
class Cap [Bench] [Lens] where
  b : ℝ
  sin0 : Real.sin b = 0
  n : ℕ
  cases : n = 1 ∨ n = 2
  dz : ℝ
  dy : Fin 2 → V 3
  end_z : Head n (fun ε => z ε b) dz
  end_bars (i) : Head n (fun ε => bars ε b i) (dy i)

namespace Cap

variable [Cap]

/-! Regularized screen. Subtract endpoint values before taking the ratio. -/

def Z (ε s : ℝ) := hat b (fun p => z p.1 p.2) (ε, s)
def Y' (ε s : ℝ) (i) := hat b (fun p => bars p.1 p.2 i) (ε, s)
def I' (ε s : ℝ) (i) := (Z ε s)⁻¹ • Y' ε s i

def H' (ε s : ℝ) : Mat 2 2 := Matrix.of fun i j =>
  horizontal (I' ε s i) ⬝ᵥ P ε s w *ᵥ horizontal (I' ε s j)

def L' (ε s : ℝ) : Mat 2 2 :=
  (H' ε s)⁻¹ * ((2 : ℝ)⁻¹ • deriv (H' ε) s)

section

variable (h : Good b s)
include h

lemma Z0 : Z 0 s = μ :=
  hat0 z_fine sin0 h Silk.const (fun _ => z0.trans (mul_comm _ _))

lemma I'0 (i) : I' 0 s i = base s i := by
  rw [I', Y', Z0 h, hat0 (bars_fine i) sin0 h (silk_axes hw (e i)) (fun _ => bars0 i)]
  rfl

lemma H'0 : H' 0 s = (μ ^ 2)⁻¹ • (1 : Mat 2 2) := by
  ext i j
  change vecT 0 (I' 0 s i) ⬝ᵥ P 0 s w *ᵥ vecT 0 (I' 0 s j) = _
  rw [I'0 h, I'0 h, P_zero, Ray.eta_vecT, Ray.dot_vecT, zero_mul, zero_add, space_vecT, base_dot]

lemma Zne : Z 0 s ≠ 0 := (Z0 h).symm ▸ pos.ne'

lemma det0 : (H' 0 s).det ≠ 0 := by
  rw [H'0 h, Matrix.det_smul, Matrix.det_one, mul_one]
  have := pos
  positivity

lemma silkZ : Silk (fun p => Z p.1 p.2) (0, s) := hat_silk z_fine h

lemma silkI (i) : Silk (fun p => I' p.1 p.2 i) (0, s) :=
  ((silkZ h).inv (Zne h)).smul (hat_silk (bars_fine i) h)

lemma headI (i) : Head 0 (fun ε => I' ε s i) (base s i) := by
  rw [← I'0 h]
  exact (silkI h i).left.h0

lemma silkH : Silk (fun p => H' p.1 p.2) (0, s) :=
  Silk.mat.mpr fun i j => (silkI h i).dotP (silk_P ok ne).left (silkI h j)

lemma silkL : Silk (fun p => L' p.1 p.2) (0, s) :=
  ((silkH h).mi (det0 h)).mm (Silk.const.smul (silkH h).derR)

lemma L'0 : L' 0 s = 0 := by
  have e : H' 0 =ᶠ[𝓝 s] fun _ => (μ ^ 2)⁻¹ • (1 : Mat 2 2) :=
    h.ev.mono fun _ u => H'0 u
  simp [L', e.deriv_eq]

lemma headL : Head 0 (fun ε => L' ε s) 0 := by
  exact (silkL h).left.h0.eq (L'0 h)

lemma I'_rel (i) (hz : Z ε s ≠ 0) :
    (z ε s - z ε b) • I' ε s i = bars ε s i - bars ε b i := by
  have Zhat : Real.sin s * Z ε s = z ε s - z ε b := h.hat
  rw [← Zhat, mul_smul, I', smul_inv_smul₀ hz]
  exact h.hat

end

/-! ### Singular difference

The difference between ordinary and regularized quantities is of
order `n` in ε. Its leading coefficient has a simple pole in s for
`H - H'`, thus via strain (`HL = ∂ₛH/2`) a double pole for `L - L'`. -/

def D (s : ℝ) (i : Fin 2) := μ⁻¹ • (dy i - dz • base s i)
def C (s : ℝ) : Mat 2 2 := Matrix.of fun i j =>
  D s i ⬝ᵥ base s j + base s i ⬝ᵥ D s j
def singular (s : ℝ) := (Real.sin s)⁻¹ • C s

section

variable (hs : Open s)
include hs

lemma deltaI (i) :
    Head n (fun ε => image ε s i - I' ε s i) ((Real.sin s)⁻¹ • D s i) := by
  have h := (end_bars i).sub (end_z.smul (headI hs.good i))
  have d := ((z_fine s).left.inv hs.zne).h0.smul h
  rw [zero_add, z0, mul_inv, mul_comm μ⁻¹, mul_smul] at d
  refine d.congr ?_
  filter_upwards [(z_fine s).left.ct.eventually_ne hs.zne,
    (silkZ hs.good).left.ct.eventually_ne (Zne hs.good)] with ε hz hZ
  have e := I'_rel hs.good i hZ
  have : bars ε b i - z ε b • I' ε s i = bars ε s i - z ε s • I' ε s i := by
    rw [sub_smul] at e
    exact sub_eq_sub_iff_sub_eq_sub.mpr (by linear_combination (norm := abel) e)
  rw [this, smul_sub, inv_smul_smul₀ hz, image]

lemma deltaH : Head n (fun ε => H ε s - H' ε s) (singular s) := by
  have p : Head 0 (fun ε => P ε s w) ESU.eta :=
    ((silk_P ok ne).left.left.h0).eq P_zero
  apply Head.mat.mpr
  intro i j
  have a := (deltaI hs i).dotP p (hs.image_head j)
  have c := (headI hs.good i).dotP p (deltaI hs j)
  rw [zero_add] at c
  refine ((a.add c).congr ?_).eq ?_
  · filter_upwards [hs.sharp_near] with ε hε
    rw [Matrix.sub_apply, H_eq hε.vis, H', Matrix.of_apply, map_sub, map_sub, sub_dotProduct,
      Matrix.mulVec_sub, dotProduct_sub]
    exact sub_add_sub_cancel _ _ _
  · rw [smul_dotProduct, dotProduct_smul, ← smul_add]
    rfl

lemma deltaH_der : Head n (fun ε => deriv (H ε) s - deriv (H' ε) s) (deriv singular s) := by
  have l : Lead n (fun p => H p.1 p.2 - H' p.1 p.2) singular s :=
    ⟨hs.sharp.silk_H.sub (silkH hs.good), hs.ev.mono fun _ hr => deltaH hr⟩
  refine l.der.congr ?_
  have t : Tendsto (fun ε => (ε, s)) (𝓝 0) (𝓝 ((0 : ℝ), s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hs.sharp_near, t.eventually (silkH hs.good).ev] with ε hε h'
  exact deriv_fun_sub hε.silk_H.right.diff h'.right.diff

def pole (s : ℝ) := (μ ^ 2 / 2) • deriv singular s

lemma deltaL : Head n (fun ε => L ε s - L' ε s) (pole s) := by
  have half := (Silk.const (a := (2 : ℝ)⁻¹)).h0.smul (deltaH_der hs)
  rw [zero_add] at half
  have corr := (deltaH hs).mm (headL hs.good)
  have g := hs.invH.mm (half.sub corr)
  rw [zero_add, mul_zero, sub_zero, smul_mul_assoc, one_mul, ← mul_smul, ← div_eq_mul_inv] at g
  refine g.congr ?_
  filter_upwards [hs.sharp_near, (silkH hs.good).left.nonsing (det0 hs.good)] with ε hε hdet
  have e : H' ε s * L' ε s = (2 : ℝ)⁻¹ • deriv (H' ε) s := by
    rw [L', ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  rw [smul_sub, ← hε.strain, ← e, sub_mul, sub_sub_sub_cancel_right, ← mul_sub,
    ← mul_assoc, Matrix.nonsing_inv_mul _ hε.unitH, one_mul]

end

lemma silkC : Silk C s := by
  have d (i) : Silk (fun r => D r i) s :=
    Silk.const.smul (Silk.const.sub (Silk.const.smul (base_fine i)))
  exact Silk.mat.mpr fun i j =>
    (((d i).lin (biCL (dotProductBilin ℝ ℝ))).app (base_fine j)).add
      (((base_fine i).lin (biCL (dotProductBilin ℝ ℝ))).app (d j))

def cleared (s : ℝ) :=
  (μ ^ 3 / 2) • (Real.sin s • deriv C s - Real.cos s • C s)

lemma cleared_eq (hs : Open s) :
    (μ * Real.sin s ^ 2) • pole s = cleared s := by
  have d := (((Real.hasDerivAt_sin s).inv hs.sin_pos.ne').smul silkC.diff.hasDerivAt)
  unfold pole singular cleared
  rw [show (fun s => (Real.sin s)⁻¹ • C s) = Real.sin⁻¹ • C from rfl, d.deriv, Pi.inv_apply]
  have := hs.sin_pos.ne'
  match_scalars <;> field_simp

def payload := (-Real.cos b * μ ^ 3 / 2) • C b

lemma cleared_limit : Tendsto cleared (𝓝 b) (𝓝 payload) := by
  have : Silk cleared b :=
    Silk.const.smul ((silk_sin.smul silkC.der).sub (silk_cos.smul silkC))
  have e : cleared b = payload := by
    rw [cleared, sin0, payload]
    module
  exact e ▸ this.ct.tendsto

/-- Limit of a projected leading coefficient of `L`, after weighting. -/
lemma limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Mat 2 2 →L[ℝ] E) (d : ℝ → E)
    (hd : ∀ s, Open s → Head n (fun ε => A (L ε s)) (d s))
    {l} (hl : l ≤ 𝓝 b) (ho : ∀ᶠ s in l, Open s) :
    Tendsto (fun s => (μ * Real.sin s ^ 2) • d s) l (𝓝 (A payload)) := by
  let r (s : ℝ) := pick n fun ε => A (L' ε s)
  have f (s) (hs : Open s) : r s = d s - A (pole s) := by
    have h : Head n (fun ε => A (L' ε s)) _ :=
      ((hd s hs).sub ((deltaL hs).lin A)).congr
        (.of_forall fun _ => by dsimp only; rw [map_sub, sub_sub_cancel])
    exact h.coeff ((silkL hs.good).left.lin A) Cap.cases
  have g : Good b b := fun _ => rfl
  have dr : Silk r b := ((silkL g).lin A).pickL n
  have t : Tendsto (fun s => (μ * Real.sin s ^ 2) • r s) (𝓝 b) (𝓝 (0 : E)) := by
    simpa [sin0] using
      (((Silk.const (a := μ)).mul silk_sin.sq).smul dr).ct.tendsto
  have p := t.add ((A.continuous.tendsto _).comp cleared_limit)
  rw [zero_add] at p
  refine (p.mono_left hl).congr' ?_
  filter_upwards [ho] with s hs
  rw [Function.comp_apply, ← cleared_eq hs, f s hs, map_smul, smul_sub, sub_add_cancel]

lemma pay0 (hz : dz = 0) (hy : ∀ i, dy i = 0) : payload = 0 := by
  have : C b = 0 := by ext; simp [C, D, hz, hy]
  rw [payload, this, smul_zero]

lemma pay_pi_diag (hb : b = π) (i) :
    payload i i = -dz - μ * (e i ⬝ᵥ dy i) := by
  have base_pi : base π i = μ⁻¹ • (-e i) := by rw [base, axes_end hw]
  rw [payload, hb, C, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    dotProduct_comm (D π i), D, base_pi]
  simp [smul_dotProduct, dotProduct_smul, pair.dot]
  have := pos.ne'
  field_simp
  ring

lemma pay_pi (hb : b = π) (hz : dz = mu q (u n w))
    (hy : ∀ i, dy i = -fderiv ℝ (u n) w (e i)) :
    payload.trace = -traceOp q (u n) w e := by
  simp [Matrix.trace, pay_pi_diag hb, hy, hz, Fin.sum_univ_two, traceOp, μ]
  ring

end Cap

def weight (s : ℝ) := μ * Real.sin s ^ 2

lemma init_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (hn : n=1 ∨ n=2)
    (A : Mat 2 2 →L[ℝ] E) (d : ℝ → E)
    (hd : ∀ s, Open s → Head n (fun ε => A (L ε s)) (d s)) :
    Tendsto (fun s => weight s • d s) (𝓝[>] 0) (𝓝 0) := by
  let : Cap :=
    ⟨0, Real.sin_zero, n, hn, 0, fun _ => 0,
     Head.zero.congr (ok.ev.mono fun ε h => by
       change 0 = reQ (Q ε 0 w)
       rw [Q_init h ne]; exact wall.symm),
     fun _ => Head.zero.congr (ok.ev.mono fun _ h => (Y_init h ne _).symm)⟩
  have t := Cap.limit A d hd nhdsWithin_le_nhds (Ioo_mem_nhdsGT Real.pi_pos)
  rw [Cap.pay0 rfl (fun _ => rfl), map_zero] at t
  exact t

def tr : Mat 2 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ..)

lemma end_limit {n : ℕ} (hn : Leading n)
    (d : ℝ → ℝ)
    (hd : ∀ s, Open s → Head n (fun ε => tr (L ε s)) (d s)) :
    Tendsto (fun s => weight s * d s) (𝓝[<] π) (𝓝 (-traceOp q (u n) w e)) := by
  let : Cap :=
    ⟨π, Real.sin_pi, n, hn.cases, _, _, head_end_z hn ne inward.le,
      fun i => head_end_Y hn ne inward (e i)⟩
  rw [show n = Cap.n from rfl, ← Cap.pay_pi rfl rfl (fun _ => rfl)]
  exact Cap.limit tr d hd nhdsWithin_le_nhds (Ioo_mem_nhdsLT Real.pi_pos)

/-! ## Interior Taylor calculation -/

lemma Open.weight_pos (hs : Open s) : 0 < weight s :=
  mul_pos pos (pow_pos hs.sin_pos _)

lemma Open.weight_d (hs : Open s) :
    HasDerivAt weight (-(weight s * rate 0 s)) s := by
  convert! (((Real.hasDerivAt_sin s).pow 2).const_mul μ) using 1
  rw [weight, hs.rate0]
  have := hs.sin_pos
  norm_num
  field_simp

/-- Project the Riccati equation and take leading terms. The weight
removes the background inaffinity term. -/
lemma Open.transfer (hs : Open s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Mat 2 2 →L[ℝ] E) {n : ℕ} (d : ℝ → E)
    (hd : ∀ s, Open s → Head n (fun ε => A (L ε s)) (d s))
    {Q R : E}
    (hq : Head n (fun ε => A (L ε s * L ε s)) Q)
    (hr : Head n (fun ε => A (tidalR ε s)) R) :
    HasDerivAt (fun r => weight r • d r) (-(weight s • (Q + R))) s := by
  have l : Lead n (fun p => A (L p.1 p.2)) d s :=
    ⟨hs.sharp.silk_L.lin A, hs.ev.mono hd⟩
  have v := hs.sharp.silk_rate.left.h0.smul (hd s hs)
  rw [zero_add] at v
  have e : deriv d s = rate 0 s • d s - Q - R := by
    refine l.der.unique (((v.sub hq).sub hr).congr ?_)
    filter_upwards [hs.sharp_near] with ε h
    have f := A.hasFDerivAt.comp_hasDerivAt s
      (show DifferentiableAt ℝ (L ε) s from h.silk_L.right.diff).hasDerivAt
    rw [h.riccati, map_sub, map_sub, map_smul] at f
    exact f.deriv.symm
  convert! hs.weight_d.smul l.coeff.diff.hasDerivAt using 1
  rw [e]
  module

def l1 (s : ℝ) := pick 1 (fun ε => L ε s)
def B (s : ℝ) := weight s • l1 s

lemma first (s) (hs : Open s) :
    Head 1 (fun ε => L ε s) (l1 s) :=
  hs.sharp.silk_L.left.h1 hs.L0

lemma square (hs : Open s) :
    Head 2 (fun ε => L ε s * L ε s) (l1 s * l1 s) :=
  (first s hs).mm (first s hs)

lemma B_init : Tendsto B (𝓝[>] 0) (𝓝 0) :=
  init_limit (.inl rfl) (.id ℝ _) l1 first

lemma B_der (hs : Open s) :
    HasDerivAt B ((-mu q w * Real.sin s ^ 2) • tidal a t q w e s) s := by
  have h := hs.transfer (.id ℝ _) l1 first ((square hs).lower (by decide)) hs.R
  rw [zero_add] at h
  rw [neg_mul, neg_smul]
  exact h

lemma tr_first (s) (hs : Open s) :
    Head 1 (fun ε => tr (L ε s)) (tr (l1 s)) :=
  (first s hs).lin tr

def expansion (s : ℝ) := weight s * tr (l1 s)

lemma expansion_der (s) (hs : Open s) : HasDerivAt expansion 0 s := by
  have h := hs.transfer tr (fun r => tr (l1 r)) tr_first
    (((square hs).lin tr).lower (by decide)) (hs.trR.lower (by decide))
  rw [add_zero, smul_zero, neg_zero] at h
  exact h

lemma expansion_zero (hs : Open s) : expansion s = 0 := by
  have i : Tendsto expansion (𝓝[>] 0) (𝓝 0) :=
    init_limit (.inl rfl) tr (fun r => tr (l1 r)) tr_first
  refine (tendsto_nhds_unique i (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with r hr
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (expansion_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (expansion_der r hr).deriv) hs hr

/-- First order: homogeneous directional equation. -/
lemma homogeneous : traceOp q (u 1) w e = 0 := by
  have i : Tendsto expansion (𝓝[<] π) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with r hr
    exact (expansion_zero hr).symm
  exact neg_eq_zero.mp (tendsto_nhds_unique (end_limit (.inl rfl)
    (fun r => tr (l1 r)) tr_first) i)

def l2 (s : ℝ) := pick 2 (fun ε => tr (L ε s))
def D (s : ℝ) := weight s * l2 s

lemma second (s) (hs : Open s) :
    Head 2 (fun ε => tr (L ε s)) (l2 s) := by
  have h : Silk (fun ε => tr (L ε s)) 0 := hs.sharp.silk_L.left.lin tr
  refine h.h2 ((tr_first s hs).vanish (by decide)) ?_
  exact ((tr_first s hs).coeff h (.inl rfl)).trans
    ((mul_eq_zero.mp (expansion_zero hs)).resolve_left hs.weight_pos.ne')

lemma D_der (hs : Open s) :
    HasDerivAt D (-(B s * B s).trace / weight s) s := by
  convert! hs.transfer tr l2 second ((square hs).lin tr) hs.trR using 1
  rw [B, smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, neg_div, mul_div_cancel_left₀ _ hs.weight_pos.ne', add_zero]
  rfl

/-- Second order: identify the trace source via `B`, `D`. -/
lemma source (hz : FirstZero) : Source a t q w e (traceOp q (u 2) w e) :=
  ⟨B, D, B_init, init_limit (.inr rfl) tr l2 second,
    end_limit (.inr ⟨rfl, hz⟩) l2 second, fun _ => B_der, fun _ => D_der⟩

end Bench.Lens

open Ext

variable [WAction.Theory] [Hyp.API] [Hyp.RealAPI] [EE.Theory]

namespace Bench

theorem profiles [Bench] :
    ∃ u, First q u ∧
      ((∀ w : V 3, w ⬝ᵥ w = 1 → 0 ≤ mu q w → u w = 0) →
        ∃ v, Second a g₁ g₂ t q v) := by
  let L (w) (hw : w ⬝ᵥ w = 1) (hm : 0 < mu q w) (e) (p : Pair w e) : Lens :=
    ⟨w, e, hw, hm, p, inferInstance, inferInstance, inferInstance, inferInstance⟩
  refine ⟨u 1, ⟨profile (.inl rfl), ?_⟩, fun h =>
    ⟨u 2, profile (.inr ⟨rfl, h⟩), ?_, fun _ => delivers h⟩⟩
  · intro w hw hm e p
    let := L w hw hm e p
    exact Lens.homogeneous
  · intro w hw hm e p
    let := L w hw hm e p
    exact Lens.source h

end Bench

theorem theory [DoubleTheory] [Ray.FlowTheory] [Ray.GaugeTheory] : Theory where
  coeff := coeff
  profiles := by
    intro a g h hi t q hq
    let : Bench := ⟨a, g, h, hi, q, hq, t, inferInstance, inferInstance, inferInstance⟩
    exact Bench.profiles

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Delay.Chord.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord
