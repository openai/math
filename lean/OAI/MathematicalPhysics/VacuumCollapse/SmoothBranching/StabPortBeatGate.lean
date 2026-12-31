module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatListen

/-!
# The beat identity

First prepare the complex bracket and WKB inversion of single
modes (`Soloist.play`), with modulation identities. Then, in a
prepared Movement:

* Compute grid-coefficient transport equations. All quantities here
  (including distributions) may be large on the propagation arc.
* Conjugate by non-resonant singles, using the bracket calculus
  and WKB players (`Tandem`, `Symphony`). This produces a primitive whose demodulated
  derivative has a simple leading term at resonance; the effective
  Hamiltonian agrees with beta.
* Verify the Performance Criterion and conclude HitAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Stab.Port.Beat
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open scoped FastMeasure Probes

open WJ Wind
open scoped Wind.Speed FastSky Distr.FastComplex
local notation "X" => V 4
local notation "μ" => ContinuousLinearMap.mul ℝ ℂ

open Bichar hiding Weak
open Complex (I)

section
open scoped Ultra.Grow

/-! ## Poisson tensor -/

abbrev Cov := Sky →L[ℝ] ℂ

def horizontal (v : V 3) : Sky := (tx 0 v, 0)
def vertical (v : V 3) : Sky := (0, v)
def ex (i : Fin 3) := horizontal (Pi.single i 1)
def ep (i : Fin 3) := vertical (Pi.single i 1)
def et : Sky := (tx 1 0, 0)

def tensor (a b : Cov) :=
  ∑ i, (a (ep i) * b (ex i) - a (ex i) * b (ep i))

lemma tensor_skew (a b) : tensor a b = -tensor b a := by
  rw [tensor,tensor,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tensor_add (a b c) : tensor a (b+c) = tensor a b + tensor a c := by
  unfold tensor
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  rw [add_apply,add_apply]
  ring

lemma tensor_smul (a : Cov) (z : ℂ) (b : Cov) : tensor a (z • b) = z * tensor a b := by
  rw [tensor,tensor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  simp only [smul_apply,smul_eq_mul]
  ring

def bracketL : Cov →ₗ[ℂ] Cov →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ tensor
    (fun a b c => by rw [tensor_skew,tensor_add,tensor_skew c a,tensor_skew c b]; abel)
    (fun z a b => by rw [tensor_skew,tensor_smul,tensor_skew b a,mul_neg,neg_neg]; rfl)
    tensor_add (fun _ _ _ => tensor_smul ..)

def bracketB : Cov →L[ℝ] Cov →L[ℝ] ℂ := contBL (bracketL.restrictScalars₁₂ ℝ ℝ)

lemma interchange (H : Sky →L[ℝ] Cov) (hs : ∀ v w, H v w = H w v) (a b) :
    bracketL a (bracketB b ∘L H) = bracketL b (bracketB a ∘L H) := by
  have e : bracketB b ∘L H =
      ∑ i, (b (ep i) • H (ex i) - b (ex i) • H (ep i)) := by
    refine DFunLike.ext _ _ fun v => ?_
    change tensor b (H v) = _
    rw [sum_apply,tensor]
    exact Finset.sum_congr rfl fun i _ => by rw [hs v (ex i), hs v (ep i)]; rfl
  rw [e,map_sum]
  change _ = tensor b (bracketB a ∘L H)
  rw [tensor]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_sub,map_smul,map_smul]; rfl

def bracket (f g : Sky → ℂ) (x : Sky) : ℂ :=
  bracketL (fderiv ℝ f x) (fderiv ℝ g x)

section
variable {u v w : Sky → ℂ} {x : Sky}

lemma bracket_def (u v x) :
    bracket u v x = bracketL (fderiv ℝ u x) (fderiv ℝ v x) := rfl

lemma bracket_skew : bracket u v x = -bracket v u x := tensor_skew ..

lemma bracket_B :
    bracket u v = fun t => bracketB (fderiv ℝ u t) (fderiv ℝ v t) := rfl

lemma sm_bracket (a : Sm u x) (b : Sm v x) : Sm (bracket u v) x := by
  rw [bracket_B]
  have r := (a.fderiv.clm bracketB).clm_apply b.fderiv
  exact r

lemma bracket_add (a : Sm v x) (b : Sm w x) :
    bracket u (v+w) x = bracket u v x + bracket u w x := by
  rw [bracket,fderiv_add a.diff b.diff,map_add]
  rfl

lemma bracket_sub (a : Sm v x) (b : Sm w x) :
    bracket u (v-w) x = bracket u v x - bracket u w x := by
  rw [bracket,fderiv_sub a.diff b.diff,map_sub]
  rfl

lemma add_bracket (a : Sm u x) (b : Sm v x) :
    bracket (u+v) w x = bracket u w x + bracket v w x := by
  rw [bracket,fderiv_add a.diff b.diff,map_add]
  rfl

lemma bracket_congr {v' : Sky → ℂ} (e : v =ᶠ[𝓝 x] v') :
    bracket u v x = bracket u v' x := by rw [bracket,bracket,e.fderiv_eq]

lemma mul_bracket (a : Sm u x) (b : Sm v x) :
    bracket (u*v) w x = u x * bracket v w x + v x * bracket u w x := by
  rw [bracket, fderiv_mul a.diff b.diff, map_add, map_smul, map_smul]
  rfl

lemma const_bracket (z : ℂ) :
    bracket (z • u) v x = z * bracket u v x := by
  rw [bracket,fderiv_const_smul_field,Pi.smul_apply,map_smul]
  rfl

private def turn (u v : Sky → ℂ) (x : Sky) : Cov :=
  bracketB (fderiv ℝ u x) ∘L fderiv ℝ (fderiv ℝ v) x

private lemma dbracket (a : Sm u x) (b : Sm v x) :
    fderiv ℝ (bracket u v) x = turn u v x - turn v u x := by
  rw [bracket_B]
  refine (((bracketB.hasFDerivAt.comp x a.fderiv.diff.hasFDerivAt).clm_apply
    b.fderiv.diff.hasFDerivAt).fderiv).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (turn u v x + ·) (DFunLike.ext _ _ fun _ => tensor_skew _ _)

private lemma swell (c : Sm w x) :
    bracketL (fderiv ℝ u x) (turn v w x) =
      bracketL (fderiv ℝ v x) (turn u w x) :=
  interchange _ (c.cd.isSymmSndFDerivAt (by simp)) _ _

lemma jacobi (a : Sm u x) (b : Sm v x) (c : Sm w x) :
    bracket u (bracket v w) x =
      bracket (bracket u v) w x + bracket v (bracket u w) x := by
  rw [bracket_skew (v:=w), bracket, bracket_def (u:=w), bracket_def (u:=v) (v:=bracket u w),
    dbracket a b, dbracket b c, dbracket a c, map_sub,map_sub,map_sub,
    swell c,swell b,swell a]
  abel

def tempo (u : Sky → ℂ) x := fderiv ℝ u x et

lemma sm_tempo (a : Sm u x) : Sm (tempo u) x :=
  a.fderiv.clm_apply (Sm.const _)

lemma dtempo (a : Sm u x) :
    fderiv ℝ (tempo u) x = fderiv ℝ (fderiv ℝ u) x et :=
  ((ContinuousLinearMap.apply ℝ ℂ et).hasFDerivAt.comp x
    a.fderiv.diff.hasFDerivAt).fderiv.trans
      (DFunLike.ext _ _ fun _ => a.cd.isSymmSndFDerivAt (by simp) _ _)

lemma tempo_bracket (a : Sm u x) (b : Sm v x) :
    tempo (bracket u v) x =
      bracket u (tempo v) x + bracket (tempo u) v x := by
  rw [tempo,dbracket a b, sub_apply, bracket_skew (v:=v), bracket,
    bracket_def (u:=v), dtempo b,dtempo a, ← sub_eq_add_neg]
  rfl

end

lemma horizontal_sum (v : V 3) : ∑ i, v i • ex i = horizontal v := by
  apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ex,horizontal]
    · simp [ex,horizontal, Pi.single_apply]
  · simp [ex,horizontal]

lemma vertical_sum (v : V 3) : ∑ i, v i • ep i = vertical v := by
  apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · simp [ep,vertical]
  · ext; simp [ep,vertical, Pi.single_apply]

lemma tensor_vec {a : Cov} {v w : V 3}
    (h : ∀ i, a (ep i) = v i) (k : ∀ i, a (ex i) = -↑(w i)) (b : Cov) :
    bracketL a b = b (horizontal v) + b (vertical w) := by
  rw [← horizontal_sum, ← vertical_sum]
  change tensor a b = _
  simp only [tensor,h,k,neg_mul,sub_neg_eq_add, Finset.sum_add_distrib,
    map_sum,map_smul, Complex.real_smul]

/-! ## Hamiltonian derivation -/

def heart (g : Met) (x : Sky) : ℂ := ham (g x.1) x.2

namespace Shade.Good
variable {a : Shade} {x : Sky} (h : a.Good x)
include h

lemma sm_heart_real : Sm (fun t : Sky => ham (a.g t.1) t.2) x :=
  ((sm_fst.beat_post h.vacuum.sm).prodMk sm_snd).beat_post
    (sm_of_omega (cd_ham h.slice h.ne))

lemma sm_heart : Sm (heart a.g) x := h.sm_heart_real.clm Complex.ofRealCLM

lemma dheart (v) :
    fderiv ℝ (heart a.g) x v =
      fderiv ℝ (fun t : Sky => ham (a.g t.1) t.2) x v :=
  DFunLike.congr_fun
    (Complex.ofRealCLM.hasFDerivAt.comp x h.sm_heart_real.diff.hasFDerivAt).fderiv v

lemma heart_ep (i) : fderiv ℝ (heart a.g) x (ep i) = Bichar.vel (a.g x.1) x.2 i := by
  have e := DFunLike.congr_fun (h.sm_heart_real.diff.hasFDerivAt.comp (f:=Prod.mk x.1) x.2
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv (Pi.single i 1)
  rw [h.dheart]
  exact congrArg _ (e.symm.trans ((fderiv_ham h.slice h.ne _).trans (by simp)))

lemma heart_ex (i) : fderiv ℝ (heart a.g) x (ex i) = -↑(force a.g x.1 x.2 i) := by
  have e := DFunLike.congr_fun (h.sm_heart_real.diff.hasFDerivAt.comp (f:=fun y => (y,x.2)) x.1
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))).fderiv (tx 0 (Pi.single i 1))
  have r := force_dot a.g x.1 x.2 (Pi.single i 1)
  rw [dotProduct_single,mul_one] at r
  rw [h.dheart,r,Complex.ofReal_neg,neg_neg]
  exact congrArg _ e.symm

lemma along_eq (u) :
    along a.g u x = tempo u x + bracket (heart a.g) u x := by
  rw [along,tempo,bracket,tensor_vec h.heart_ep h.heart_ex,← map_add,← map_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp [Sky.fst_rayGen,tang,et,horizontal,vertical, ← tx_add]
  · simp [Sky.snd_rayGen,et,horizontal,vertical]

lemma along_bracket {u v : Sky → ℂ} (p : Sm u x) (q : Sm v x) :
    along a.g (bracket u v) x = bracket (along a.g u) v x + bracket u (along a.g v) x := by
  have s (w) : along a.g w =ᶠ[𝓝 x] tempo w + bracket (heart a.g) w :=
    h.eventually.mono fun _ g => g.along_eq _
  rw [h.along_eq,tempo_bracket p q, jacobi h.sm_heart p q,
    bracket_skew (u:=along a.g u), bracket_congr (s u), bracket_skew (v:=_ + _),
    neg_neg, bracket_congr (s v), add_bracket (sm_tempo p) (sm_bracket h.sm_heart p),
    bracket_add (sm_tempo q) (sm_bracket h.sm_heart q)]
  abel

end Shade.Good

/-! ## Phase factors -/

def tune (φ : X → ℝ) (x : Sky) : ℂ := φ x.1

variable {φ ψ : V 4 → ℝ} {u v : Sky → ℂ} {x : Sky}

lemma tune_bracket (h : Sm φ x.1) :
    bracket (tune φ) u x = -vdiff φ u x := by
  have d := (Complex.ofRealCLM.hasFDerivAt.comp x
    (h.diff.hasFDerivAt.comp x hasFDerivAt_fst)).fderiv
  have p (i) : fderiv ℝ (tune φ) x (ep i) = (0 : V 3) i :=
    (DFunLike.congr_fun d (ep i)).trans (congrArg (↑· : ℝ → ℂ) (map_zero (fderiv ℝ φ x.1)))
  have q (i) : fderiv ℝ (tune φ) x (ex i) = -↑((-sp (grad φ x.1)) i) := by
    refine (DFunLike.congr_fun d (ex i)).trans ?_
    change (fderiv ℝ φ _ (tx 0 _) : ℂ) = _
    simp [← grad_dot,dot_tx_zero]
  rw [bracket,tensor_vec p q,vdiff,← map_neg,← map_add]
  congr 1
  apply Prod.ext <;> simp [horizontal,vertical,verticalOf]

def bearer (φ : X → ℝ) [UIdx] (x : Sky) := wave K (φ x.1)

def peel (φ : X → ℝ) [UIdx] (x : Sky) := osc (K * φ x.1)

lemma peel_eq [UIdx] : peel φ = bearer (-φ) :=
  funext fun _ => osc_wave ..

lemma peel_cancel [UIdx] : peel φ x * bearer φ x = 1 := by
  rw [peel,bearer,wave_osc, ← osc_plus,neg_mul,add_neg_cancel]
  simp [osc]

lemma peel_add [UIdx] :
    peel (φ+ψ) x = peel φ x * peel ψ x := by
  rw [peel,Pi.add_apply,mul_add,osc_plus]
  rfl

lemma sm_bearer [UIdx] (h : Sm φ x.1) : Sm (bearer φ) x :=
  wave_sm K (sm_fst.beat_post h)

lemma sm_peel [UIdx] (h : Sm φ x.1) : Sm (peel φ) x :=
  peel_eq.symm ▸ sm_bearer h.neg

lemma cb_bearer (h : Sm φ x.1) : CB poly (bearer φ) x 1 :=
  wave_cb K_poly ((sm_fst.beat_post h).cb.mono_budget (Budget.base_le _))

lemma cb_peel (h : Sm φ x.1) : CB poly (peel φ) x 1 :=
  (cb_bearer h.neg).grid_eq fun _ => congrFun peel_eq _

lemma d_bearer [UIdx] (h : Sm φ x.1) (v : Sky) :
    fderiv ℝ (bearer φ) x v =
      bearer φ x * (I * K * (fderiv ℝ φ x.1 v.1 : ℂ)) := by
  refine (fderiv_wave K (h.diff.comp x differentiableAt_fst) v).trans ?_
  rw [fderiv_comp x h.diff differentiableAt_fst,fderiv_fst]
  rfl

lemma bearer_bracket [UIdx] (h : Sm φ x.1) :
    bracket (bearer φ) u x = -(I * K * bearer φ x * vdiff φ u x) := by
  have d : fderiv ℝ (tune φ) x = _ := (Complex.ofRealCLM.hasFDerivAt.comp x
    (h.diff.hasFDerivAt.comp x hasFDerivAt_fst)).fderiv
  have e : fderiv ℝ (bearer φ) x = (I * K * bearer φ x) • fderiv ℝ (tune φ) x := by
    refine DFunLike.ext _ _ fun v => ?_
    rw [d_bearer h,d, smul_apply,smul_eq_mul, mul_comm (I * (K : ℂ)) (bearer φ x),
      ← mul_assoc]
    rfl
  rw [bracket,e,map_smul]
  change _ * bracket (tune φ) u x = _
  rw [tune_bracket h,mul_neg]

lemma vdiff_wave [UIdx] (h : Sm φ x.1) (a : Sm u x) :
    vdiff ψ (bearer φ * u) x = bearer φ x * vdiff ψ u x := by
  rw [vdiff,fderiv_mul (sm_bearer h).diff a.diff, add_apply, smul_apply, smul_apply,
    d_bearer h,verticalOf]
  simp [vdiff,verticalOf]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℂ} {x : E} (a : Sm u x) (b : Sm v x) : Sm (u*v) x :=
  (a.clm μ).clm_apply b

lemma bear_peel [UIdx] : bearer φ * (peel φ * u) = u :=
  funext fun _ => by
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, mul_comm (bearer ..), peel_cancel, one_mul]

lemma peel_bracket [UIdx] (h : Sm φ x.1) (a : Sm u x) :
    peel φ x * bracket u v x =
      bracket (peel φ * u) v x -
      I * K * ((peel φ * u) x * vdiff φ v x) := by
  let t := peel φ * u
  calc
    _ = peel φ x * bracket (bearer φ * t) v x := by unfold t; rw [bear_peel]
    _ = _ := by
      rw [mul_bracket (sm_bearer h) ((sm_peel h).beat_mul a), bearer_bracket h]
      generalize peel φ * u = y
      linear_combination (bracket y v x - I * (K:ℂ) * y x * vdiff φ v x) *
        (peel_cancel (φ:=φ) (x:=x))

/-- The generator with amplitude `u`: order −1. -/
def drop [UIdx] : ℂ := -I * (K⁻¹ : ℝ)

def maker (φ : X → ℝ) (u : Sky → ℂ) [UIdx] := drop • (bearer φ * u)

lemma drop_mul [UIdx] : drop * (I * K) = 1 := by
  rw [drop,mul_mul_mul_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ K_ne, Complex.ofReal_one]

def strike (φ : X → ℝ) (u w : Sky → ℂ) [UIdx] (x) :=
  drop * bracket u w x - u x * vdiff φ w x

def ringOut (φ ψ : X → ℝ) (u w : Sky → ℂ) [UIdx] (x) :=
  strike φ u w x + vdiff ψ u x * w x

lemma strike_eq [UIdx] (h : Sm φ x.1) (a : Sm u x) :
    peel φ x * bracket (maker φ u) v x = strike φ u v x := by
  rw [maker,const_bracket,mul_bracket (sm_bearer h) a,bearer_bracket h,strike]
  linear_combination
    (drop * bracket u v x - u x * vdiff φ v x) * (peel_cancel (φ:=φ) (x:=x)) -
    (u x * vdiff φ v x * peel φ x * bearer φ x) * drop_mul

lemma vdiff_peel [UIdx] (h : Sm φ x.1) (a : Sm u x) :
    vdiff ψ (peel φ * u) x = peel φ x * vdiff ψ u x := by
  rw [peel_eq, vdiff_wave h.neg a]

lemma ringOut_eq [UIdx] (h : Sm φ x.1) (k : Sm ψ x.1) (a : Sm u x) (b : Sm v x) :
    peel (φ+ψ) x * bracket (maker φ u) v x = ringOut φ ψ u (peel ψ * v) x := by
  rw [peel_add,mul_comm (peel φ x),mul_assoc,strike_eq h a,ringOut,strike,strike,
    bracket_skew,vdiff_peel k b,bracket_skew (v:=peel ψ * v)]
  linear_combination
    -drop * (peel_bracket (v:=u) k b) +
    (vdiff ψ u x * (peel ψ * v) x) * drop_mul

/-! ## Inverting transport

For nonzero phase speed s we want
`D maker(φ,u) = bearer φ * H` modulo negligible errors,
for a smoothly bounded profile H. So
`s u + drop * D u ≈ H`. We solve this near compact sets by
saturating the iteration `u ← s⁻¹(H - drop * D u)`.
Everything here is smooth; later we'll be bracketing against
distributions with strong control of the errors.
-/

variable {g : Met} {S : Set Sky}

/-- Negligible smooth family. -/
def Thin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (Sky → E)) (x : Sky) : Prop :=
  ∃ r : Hy ℝ, r ≺[poly] 1 ∧ CB poly f x r

def depth [UIdx] (n : ℕ) := (rate n)⁻¹

lemma depth_zero [UIdx] : depth 0 = 1 := inv_one

lemma depth_next [UIdx] {n} : depth (n+1) = K⁻¹ * depth n := mul_inv ..

lemma depth_pos [UIdx] (n) : 0 < depth n := by
  unfold depth; rw [rate_eq]
  exact inv_pos.mpr (pow_pos (zero_lt_one.trans_le K_one) _)

lemma depth_lt (n) : depth (n+1) ≺[.base] depth n := by
  simp only [depth_next]
  have h : Ev (0 < depth n) := .of_forall (depth_pos n)
  ugrow [h, near_zero_iff.mp K_inv_near]

lemma depth_poly (n) : 1 ≲[poly] depth n := by
  unfold depth; simp only [rate_eq]
  let k : Stab.Laser.Scale := ⟨K,huge_zero_iff.mpr K_top⟩
  have h : K ^ n ≐[poly] 1 := k.Kpow_poly n
  ugrow [h]

lemma depth_tiny {r : Hy ℝ} (h : ∀ n, r ≲[.base] depth n) : r ≺[poly] 1 := by
  let k : Stab.Laser.Scale := ⟨K,huge_zero_iff.mpr K_top⟩
  apply k.negl_iff.mpr
  intro n
  have b : r ≺[.base] depth n := fun e => depth_lt n (e.trans (h (n+1)))
  filter_upwards [b.strict.lt] with _ i
  rw [abs_of_pos (depth_pos n), depth, rate_eq, inv_eq_one_div] at i
  simpa only [abs_one] using (lt_div_iff₀' (pow_pos (zero_lt_one.trans_le K_one) _)).mp i

namespace Thin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : Hy (Sky → E)}

lemma eventually (h : Thin f x) : ∀ᶠ y in 𝓝 x, Thin f y :=
  let ⟨_,r,p⟩ := h
  p.eventually.mono fun _ e => ⟨_,r,e⟩

lemma congr (h : Thin f x)
    (e : ∀ y : Hy Sky, Near (𝓝 x) y → Ev (f' y = f y)) : Thin f' x :=
  let ⟨_,r,p⟩ := h
  ⟨_,r,p.congr e⟩

lemma base (h : Thin f x) : CB .base f x 1 :=
  let ⟨_,r,p⟩ := h
  p.beat_base r

lemma deep (h : Thin f x) (n) : CB .base f x (depth n) :=
  let ⟨_,r,p⟩ := h
  p.beat_base (fun e => r ((depth_poly n).trans e))

lemma of_deep (h : ∀ᶠ y in 𝓝 x, ∀ n, CB .base f y (depth n)) :
    Thin f x := by
  obtain ⟨_,d,k⟩ := cb_tiny (b:=poly) .poly (h.self_of_nhds 0).hsm
    (h.mono fun _ p _ hy j => depth_tiny (fun n => ((p n).jet hy j).bound))
  exact ⟨_,d,k.mono_budget (Budget.base_le _)⟩

lemma fderiv (h : Thin f x) : Thin (fderiv ℝ f) x :=
  let ⟨_,d,k⟩ := h
  ⟨_,d,k.fderiv⟩

lemma mul {f r : Hy (Sky → ℂ)} (h : Thin f x) (a : CB poly r x 1) :
    Thin (r*f) x :=
  let ⟨_,d,k⟩ := h
  ⟨_,d,(a.bilinear μ k).one_mul⟩

end Thin

lemma cnear_drop :
    CNear (fun _ => drop) (fun _ => 0) x := by
  simpa only [map_zero] using! ((CNear.const (x:=x) K_inv_near).clm Complex.ofRealCLM).clm (μ (-I))

lemma cb_drop : CB .base (fun _ => drop) x K⁻¹ :=
  ((CB.grid_const (.rfl (x:=K⁻¹))).clm Complex.ofRealCLM).clm (μ (-I))

lemma sm_speed (h : Sm φ x.1) (p : Sm (Sky.rayGen g) x) :
    Sm (speed g φ) x :=
  (sm_fst.beat_post h.fderiv).clm_apply (p.beat_post sm_fst)

abbrev Voice := Hy (Sky → ℂ)

/-- A modulated smooth datum on a ray. -/
structure Soloist where
  g : Met
  φ : X → ℝ
  H : Voice

namespace Soloist
variable (m : Soloist)

def stretch (x : Sky) : ℂ := (speed m.g m.φ x : ℂ)⁻¹

def seed : Voice := m.stretch * m.H

def drift [UIdx] (v : Sky → ℂ) : Sky → ℂ :=
  m.stretch * (drop • along m.g v)

def error [UIdx] (v : Sky → ℂ) : Sky → ℂ :=
  v - m.seed + m.drift v

structure Clear (x : Sky) : Prop where
  gen : Sm (Sky.rayGen m.g) x
  phase : Sm m.φ x.1
  ne : speed m.g m.φ x ≠ 0
  data : CB .base m.H x 1

structure Plays (b : Voice) (x : Sky) : Prop extends m.Clear x where
  cb : CB .base b x 1
  error : Thin (m.error b) x

variable {m} {b : Voice}

namespace Clear

variable (h : m.Clear x)
include h

lemma sm_speed : Sm (speed m.g m.φ) x := Beat.sm_speed h.phase h.gen

lemma nz : (speed m.g m.φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne

lemma stretch : Sm m.stretch x :=
  (h.sm_speed.clm Complex.ofRealCLM).beat_cinv h.nz

lemma eventually : ∀ᶠ y in 𝓝 x, m.Clear y := by
  filter_upwards [h.gen.eventually, continuousAt_fst.eventually h.phase.eventually,
    h.sm_speed.beat_cont.eventually_ne h.ne, h.data.eventually] with _ a c d e
  exact ⟨a,c,d,e⟩

lemma seed : CB .base m.seed x 1 :=
  (h.stretch.cb.bilinear μ h.data).one_mul

lemma drift {r : Hy ℝ} (c : CB .base b x r) :
    CB .base (m.drift b) x (K⁻¹*r) :=
  (h.stretch.cb.bilinear μ (cb_drop.bilinear μ
    (c.fderiv.clm_apply h.gen.cb).mul_one)).one_mul

lemma drift_one (c : CB .base b x 1) : CB .base (m.drift b) x K⁻¹ :=
  (h.drift c).mul_one

lemma drift_deeper {n} (c : CB .base b x (depth n)) :
    CB .base (m.drift b) x (depth (n+1)) := by
  simp only [depth_next]; exact h.drift c

lemma error_one (c : CB .base b x 1) : CB .base (m.error b) x 1 :=
  (c.sub h.seed).add ((h.drift_one c).mono
    (Budget.bound_base.mpr (bound_near K_inv_near)))

end Clear

def approx (m : Soloist) [UIdx] : ℕ → Sky → ℂ
  | 0 => m.seed
  | n+1 => m.seed - m.drift (m.approx n)

namespace Clear
variable (h : m.Clear x)
include h

lemma approx_one (n) : CB .base (m.approx n) x 1 := by
  induction n with
  | zero => exact h.seed
  | succ n ih => exact h.seed.sub ((h.drift_one ih).mono
      (Budget.bound_base.mpr (bound_near K_inv_near)))

lemma approx_close (n) : CB .base (m.approx n - m.seed) x K⁻¹ := by
  cases n with
  | zero => simp only [approx, sub_self]; exact .zero
  | succ n => simp only [approx, sub_sub_cancel_left]; exact (h.drift_one (h.approx_one n)).neg

omit h in
lemma drift_sub [UIdx] (a : Sm u x) (c : Sm v x) :
    m.drift (u-v) x = m.drift u x - m.drift v x := by
  simp only [Soloist.drift, Pi.mul_apply, Pi.smul_apply, along,
    fderiv_sub a.diff c.diff, sub_apply, smul_sub,mul_sub]

lemma approx_error (n) : CB .base (m.error (m.approx n)) x (depth (n+1)) := by
  induction n with
  | zero =>
    simp only [approx, error, sub_self, zero_add, depth_next, depth_zero,mul_one]
    exact h.drift_one h.seed
  | succ n ih =>
    apply (h.drift_deeper ih).neg.congr
    intro y hy
    filter_upwards [(h.approx_one n).hsm.ev hy,
      (h.approx_one (n+1)).hsm.ev hy] with _ a c
    have e : m.error (m.approx n) = m.approx n - m.approx (n+1) := by
      rw [error,approx]; abel
    rw [e, Pi.neg_apply, drift_sub a c, error]
    simp only [Pi.add_apply, Pi.sub_apply, approx]
    abel

end Clear

lemma depth_anti [UIdx] : Antitone depth :=
  antitone_nat_of_succ_le fun n => by
    rw [depth_next]
    exact mul_le_of_le_one_left (depth_pos n).le (inv_le_one_of_one_le₀ K_one)

def Check (m : Soloist) [UIdx] (n : ℕ) (u : Sky → ℂ) (x : Sky) : Prop :=
  Sm (u - m.seed) x ∧ jnorm n (u - m.seed) x ≤ 1 ∧
    jnorm n (m.error u) x ≤ depth n

lemma Check.mono [UIdx] {n i} (h : m.Check n u x) (l : i ≤ n) : m.Check i u x :=
  ⟨h.1, (jnorm_mono l).trans h.2.1, (jnorm_mono l).trans (h.2.2.trans (depth_anti l))⟩

lemma Clear.check (h : m.Clear x) {y : Hy Sky} (hy : Near (𝓝 x) y) (n) :
    Ev (m.Check n (m.approx n) y) := by
  have a := h.approx_close n
  refine (a.hsm.ev hy).and (Ev.and ?_ ?_)
  · have r := (Budget.bound_base.mp (a.jet hy n).bound).trans_strict
      (near_zero_iff.mp K_inv_near)
    exact r.lt.mono (fun t => (le_abs_self _).trans (t.le.trans (by simp)))
  · have r := (Budget.bound_base.mp ((h.approx_error n).jet hy n).bound).trans_strict
      (depth_lt n).strict
    exact r.lt.mono (fun t => (le_abs_self _).trans
      (t.le.trans_eq (abs_of_pos (depth_pos _))))

lemma Clear.of_check (h : m.Clear x) (hs : S ∈ 𝓝 x)
    (p : ∀ n, Ev (∀ y ∈ S, m.Check n b y)) :
    m.Plays b x := by
  have a : CB .base (b-m.seed) x 1 := by
    refine ⟨⟨_,hs,(p 0).mono fun k y hy => (k y hy).1⟩,_,hs, ?_⟩
    intro y hy n
    exact .of_le (.of_forall (jnorm_nonneg ..))
      (((p n).and hy).mono fun ⟨k,e⟩ => (k _ e).2.1)
  have c : CB .base b x 1 := by simpa only [sub_add_cancel] using a.add h.seed
  refine ⟨h,c,?_⟩
  obtain ⟨_,d,k⟩ := cb_tiny (b:=poly) .poly (h.error_one c).hsm
    (show ∀ᶠ _ in 𝓝 x, _ from
      (eventually_mem_nhds_iff.mpr hs).mono fun _ hz y hy j =>
        depth_tiny fun n => .of_le (.of_forall (jnorm_nonneg ..))
          (((p (max n j)).and (hy.mem hz)).mono fun ⟨t,e⟩ =>
            (jnorm_mono (le_max_right ..)).trans
              ((t _ e).2.2.trans (depth_anti (le_max_left ..)))))
  exact ⟨_,d,k.mono_budget (Budget.base_le _)⟩

lemma play (hs : IsCompact S) (h : ∀ x ∈ S, m.Clear x) :
    ∃ b : Voice, ∀ x ∈ S, m.Plays b x := by
  obtain ⟨T,c,p,g⟩ := exists_compact_between (U:={x | m.Clear x})
    hs (isOpen_iff_mem_nhds.mpr fun _ hx => Clear.eventually hx) (fun x hx => h x hx)
  have fin n : Ev (∀ x ∈ T, m.Check n (m.approx n) x) :=
    ev_of_compact c _ fun _ hx _ hy => Clear.check (g hx) hy _
  obtain ⟨b,u⟩ := sat (fun n b => ∀ x ∈ T, m.Check n b x) fun n =>
    (fin n).mono fun k => ⟨_,fun _ hi x hx => (k x hx).mono hi⟩
  exact ⟨b, fun x hx => (h x hx).of_check (mem_interior_iff_mem_nhds.mp (p hx)) u⟩

lemma along_maker [UIdx] (h : Sm φ x.1) (a : Sm u x) :
    along g (maker φ u) x =
      bearer φ x * (speed g φ x * u x + drop * along g u x) := by
  rw [maker,along,fderiv_const_smul_field, Pi.smul_apply,
    fderiv_mul (sm_bearer h).diff a.diff, smul_apply, add_apply, smul_apply, smul_apply,
    d_bearer h, ← speed,along]
  simp only [smul_eq_mul]
  linear_combination bearer φ x * u x * speed g φ x * drop_mul

lemma recover [UIdx] : m.seed + m.error u - m.drift u = u := by
  rw [error]; abel

namespace Plays
variable (p : m.Plays b x)
include p

lemma eventually : ∀ᶠ y in 𝓝 x, m.Plays b y := by
  filter_upwards [p.toClear.eventually,p.cb.eventually,p.error.eventually]
    with _ a d e using ⟨a,d,e⟩

lemma maker_cb : CB poly (maker m.φ b) x 1 :=
  ((cnear_drop.cb.mono_budget (Budget.base_le _)).bilinear μ
    ((cb_bearer p.phase).bilinear μ (p.cb.mono_budget (Budget.base_le _))).one_mul).one_mul

lemma cnear (h : CNear m.H u x) :
    CNear b (fun y => u y / speed m.g m.φ y) x := by
  have d := p.error.deep 1
  simp only [depth_next,depth_zero,mul_one] at d
  have k : CB .base (b-m.seed) x K⁻¹ := by
    simpa only [Soloist.error, add_sub_cancel_right] using d.sub (p.drift_one p.cb)
  simp only [div_eq_inv_mul]
  exact (p.stretch.cnear.beat_bin h μ).beat_adjust k
    (Budget.strict_base.mpr (near_zero_iff.mp K_inv_near))

lemma deep (h : Thin m.seed x) (n) : CB .base b x (depth n) := by
  induction n with
  | zero => simpa only [depth_zero] using p.cb
  | succ n ih =>
    simpa only [recover] using ((h.deep _).add (p.error.deep _)).sub (p.drift_deeper ih)

lemma thin (h : Thin m.H x) : Thin b x := by
  have t := h.mul (p.stretch.cb.mono_budget (Budget.base_le _))
  exact .of_deep ((p.eventually.and t.eventually).mono fun _ a => a.1.deep a.2)

lemma thin_maker (h : Thin m.H x) : Thin (maker m.φ b) x :=
  ((p.thin h).mul (cb_bearer p.phase)).mul
    (cnear_drop.cb.mono_budget (Budget.base_le _))

lemma solves : Thin (along m.g (maker m.φ b) - bearer m.φ * m.H) x := by
  apply ((p.error.mul ((p.sm_speed.clm Complex.ofRealCLM).cb.mono_budget
    (Budget.base_le _))).mul (cb_bearer p.phase)).congr
  intro y hy
  filter_upwards [hy.ev p.toClear.eventually,p.cb.hsm.ev hy] with _ q h
  rw [Pi.sub_apply,along_maker q.phase h,Pi.mul_apply,← mul_sub,Pi.mul_apply]
  congr 1
  change _ = (speed m.g m.φ y : ℂ) * _
  simp only [Soloist.error, seed, Soloist.drift, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul, Soloist.stretch]
  rw [mul_add,mul_sub,mul_inv_cancel_left₀ q.nz,mul_inv_cancel_left₀ q.nz]
  abel

end Plays
end Soloist

/-! ## Microlocal and asymptotic calculus -/

open Arc

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_mul {f g : Voice} (a : CNear f u x) (b : CNear g v x) :
    CNear (f*g) (u*v) x := a.beat_bin b μ

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_mul {f g : Voice} {b : Budget} (a : CB b f x 1)
    (h : CB b g x 1) : CB b (f*g) x 1 :=
  (a.bilinear μ h).one_mul

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_bracket {f g : Voice} (a : CNear f u x) (b : CNear g v x) :
    CNear (bracket f g) (bracket u v) x := by
  simp only [bracket_B]
  exact a.fderiv.beat_bin b.fderiv bracketB

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_bracket {f g : Voice} {b : Budget} (a : CB b f x 1)
    (h : CB b g x 1) : CB b (bracket f g) x 1 := by
  simp only [bracket_B]
  exact (a.fderiv.bilinear bracketB h.fderiv).one_mul

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_vdiff {f : Voice} (a : CNear f u x) (h : Sm φ x.1) :
    CNear (vdiff φ f) (vdiff φ u) x :=
  a.fderiv.beat_apply (sm_vertical h).cnear

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_vdiff {f : Voice} (a : CB .base f x 1) (h : Sm φ x.1) :
    CB .base (vdiff φ f) x 1 :=
  (a.fderiv.clm_apply (sm_vertical h).cb).one_mul

lemma cb_ringOut {f g : Voice}
    (h : Sm φ x.1) (k : Sm ψ x.1) (a : CB .base f x 1) (b : CB .base g x 1) :
    CB .base (ringOut φ ψ f g) x 1 :=
  ((cnear_drop.cb.beat_mul (a.beat_bracket b)).sub (a.beat_mul (b.beat_vdiff h))).add
    ((a.beat_vdiff k).beat_mul b)

lemma cnear_ringOut {f g : Voice}
    (h : Sm φ x.1) (k : Sm ψ x.1) (a : CNear f u x) (b : CNear g v x) :
    CNear (ringOut φ ψ f g) (vdiff ψ u * v - u * vdiff φ v) x := by
  rw [show vdiff ψ u * v - u * vdiff φ v =
    ((fun _ => 0) * bracket u v - u * vdiff φ v) + vdiff ψ u * v
    by funext; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, zero_mul]; abel]
  exact ((cnear_drop.beat_mul (a.beat_bracket b)).sub (a.beat_mul (b.beat_vdiff h))).add
    ((a.beat_vdiff k).beat_mul b)

namespace Safe
variable {f : Voice} {w : Tape} {b : Budget} {ξ : Sky →L[ℝ] ℝ} (s : Safe b w x ξ)
include s

lemma beat_bracket (a : CB .base f x 1) : Safe b (bracket f w) x ξ := by
  simp only [bracket_B]; exact s.fderiv.bilinear a.fderiv bracketB

lemma beat_vdiff (h : Sm φ x.1) : Safe b (vdiff φ w) x ξ :=
  s.fderiv.bilinear (sm_vertical h).cb (ContinuousLinearMap.apply ℝ ℂ)

lemma beat_strike (h : Sm φ x.1) (a : CB .base f x 1) : Safe b (strike φ f w) x ξ :=
  ((s.beat_bracket a).mul cnear_drop.cb).sub ((s.beat_vdiff h).mul a)

lemma beat_ring (h : Sm φ x.1) (k : Sm ψ x.1) (a : CB .base f x 1) :
    Safe b (ringOut φ ψ f w) x ξ :=
  (s.beat_strike h a).add (s.mul (a.beat_vdiff k))

end Safe

variable {f l : Voice} {w t : Tape}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_bracket (h : DB poly w x 1) (a : CB poly f x 1) :
    DB poly (bracket f w) x 1 := by
  simp only [bracket_B]
  exact (h.fderiv.bilinear a.fderiv bracketB).one_mul

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DNear.beat_bracket
    (e : w ≈ᵈ[poly,x] t) (h : HReps t x) (a : CB poly f x 1) :
    bracket f w ≈ᵈ[poly,x] bracket f t := by
  simp only [bracket_B]
  exact (e.fderiv h).bilinear a.fderiv bracketB

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DNear.beat_zero
    (e : w ≈ᵈ[poly,x] 0) (a : CB poly f x 1) :
    bracket f w ≈ᵈ[poly,x] 0 := by
  apply (e.beat_bracket HWeak.zero.reps a).trans
  refine .of_forall (.of_forall ?_)
  intro _ _ _
  simp [bracket]

lemma Thin.bracket_tiny (a : Thin f x) (h : DB poly w x 1) :
    bracket f w ≈ᵈ[poly,x] 0 := by
  simp only [bracket_B]
  obtain ⟨_,d,c⟩ := a.fderiv
  exact (h.fderiv.bilinear c bracketB).mul_one.dnear d

lemma Thin.bracket_near (a : Thin (f-l) x) (c : CB poly l x 1) (h : DB poly w x 1) :
    bracket f w ≈ᵈ[poly,x] bracket l w := by
  apply (a.bracket_tiny h).congr_sub
  intro y hy
  filter_upwards [a.base.hsm.ev hy,c.hsm.ev hy] with _ d k _
  have e := add_bracket (w:=w) d k
  rw [sub_add_cancel] at e
  simp [e]

end

open Arc Grid

/-! ## Grid coefficient calculus -/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {u : Hy (Grid (Sky → E))} {v : Hy (Grid (Sq (Sky → F)))}
  {x : Sky} {ξ : Sky →L[ℝ] ℝ} {b : Budget}
  {a : Sky → Bool → ℝ} {u₀ : Sky → E}

lemma safe_slot {j} (ha : Sm (carrier a j) x)
    (h : Colored a none u u₀ x)
    (m : Mild v x) (z : Safe b (fun t => base v t) x ξ)
    (s : ∀ j τ, Safe b (fun t => modeD a j v t τ) x ξ)
    (B : E →L[ℝ] F →L[ℝ] ℝ) :
    Safe b (fun t => slot (a t) j (fun i k => (B (u i k t) (v i k t) : ℂ))) x ξ := by
  have p (τ) : Safe b (fun t => mode (a t) j (fun i k => B (u i k t) (v i k t)) τ) x ξ := by
    have c (k) := h.probe (k:=k) (by simp [Through])
    have cross k l : Safe b (fun t =>
        liftTwo (linBL B) (modeC a k u t) (modeD a l v t) τ) x ξ :=
      ((s l _).bilinear (c k _) B).add ((s l _).bilinear (c k _) B)
    refine Safe.near ?_ (mode_convolution ha h.soft m B τ)
    have y := ((s j τ).bilinear h.limit.cb B).add (z.bilinear (c j τ) B)
    split
    · exact y.add ((cross _ _).add (cross _ _))
    · simpa only [add_zero] using! y
  let L := (((μ).flip I).comp Complex.ofRealCLM)
  refine (((p 1).clm Complex.ofRealCLM).add ((p (-I)).clm L)).near (.of_forall (.of_forall ?_))
  intro _ _ t
  refine (mode_scalar ..).symm.trans (Complex.re_add_im _).symm

end

lemma slot_empty [UIdx] {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    (j) (u : Grid E) : slot 0 j u = coeff j u := by
  cases j <;> simp [slot,demod,angle,osc]

def extract [UIdx] (j) (u : Grid (Sky → ℂ)) (x : Sky) :=
  coeff j (fun i k => u i k x)

def touch (j : Option Bool) (h y : Bool → Sky → ℂ) : Sky → ℂ :=
  if j = none then bracket (h false) (y true) + bracket (h true) (y false) else 0

variable {x : Sky}

lemma d_extract [UIdx] (j) {u : Grid (Sky → ℂ)} (hu : ∀ i k, Sm (u i k) x) :
    fderiv ℝ (extract j u) x = coeff j (fun i k => fderiv ℝ (u i k) x) := by
  refine DFunLike.ext _ _ fun v => ((d_lin (fun i k => (hu i k).diff)
    ((coeffL j).restrictScalars ℝ)).2 v).trans ?_
  exact coeff_map j (show Cov →ₗ[ℂ] ℂ from ⟨⟨fun l => l v, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun i k => fderiv ℝ (u i k) x)

lemma bracket_grid (j) {h : Hy (Grid (Sky → ℂ))} {y : Hy (Grid (Sq (Sky → ℂ)))}
    (p : Soft h x) (q : Mild y x) :
    extract j (fun i k => bracket (h i k) (y i k)) ≈ᵈ[poly,x]
      bracket (base h) (extract j (fun i k => y i k)) +
      bracket (extract j h) (base (fun i k => y i k)) +
      touch j (fun b => extract (some b) h)
        (fun b => extract (some b) (fun i k => y i k)) := by
  have a : Sm (carrier (fun _ => 0) j) x := Sm.const _
  cases j
  · apply (convolution_none a p.fderiv q.fderiv bracketL).congr_sub
    intro t n
    filter_upwards [p.ev_sm n,q.ev_weak n] with _ g w _
    simp only [Pi.add_apply, slotC,slotD,slot_empty,touch,ite_eq_left,
      bracket_def, d_extract _ g,d_extract _ (fun i k => (w i k).reps.sm)]
    rfl
  · apply (convolution_some a p.fderiv q.fderiv bracketL).congr_sub
    intro t n
    filter_upwards [p.ev_sm n,q.ev_weak n] with _ g w _
    simp only [Pi.add_apply, slotC,slotD,slot_empty,touch,
      reduceCtorEq,ite_false,Pi.zero_apply,add_zero,bracket_def,d_extract _ g,
      d_extract _ (fun i k => (w i k).reps.sm)]
    rfl

/-! ## One step of conjugation -/

abbrev Driven (a : Shade) (x : Sky) (y r : Tape) :=
  along a.g y ≈ᵈ[poly,x] r

/-- An approximate primitive P of H. -/
structure Key (a : Shade) (x : Sky) (P H : Voice) : Prop where
  p : CB poly P x 1
  h : CB poly H x 1
  err : Thin (along a.g P - H) x

def dress (P y z : Sky → ℂ) :=
  z + bracket P y

namespace Key
variable {a : Shade} {P H : Voice} (k : Key a x P H) {y z r t : Tape}
include k

lemma dress_db (dy : DB poly y x 1) (dz : DB poly z x 1) :
    DB poly (dress P y z) x 1 :=
  dz.add (dy.beat_bracket k.p)

/-- Eliminate a coupling −{H,y} from the transport equation for z. -/
lemma dress_eq (g : a.Good x)
    (dy : DB poly y x 1) (dz : DB poly z x 1) (dr : DB poly r x 1)
    (e : Driven a x y r) (f : Driven a x z (t - bracket H y)) :
    Driven a x (dress P y z) (dress P r t) := by
  have h := f.add ((k.err.bracket_near k.h dy).add (e.beat_bracket dr.hweak.reps k.p))
  apply h.congr_sub
  intro w n
  filter_upwards [n.ev g.eventually, dy.hweak.ev n, dz.hweak.ev n, k.p.hsm.ev n]
    with _ a' b c p' _
  rw [along,dress,fderiv_add c.reps.sm.diff (sm_bracket p' b.reps.sm).diff,add_apply,
    ← along,← along,a'.along_bracket p' b.reps.sm,
    ← add_assoc (t - _),sub_add_cancel]
  rfl

end Key

/-- The degree pattern: base, singles, mixed. -/
structure Staff where
  base : Tape
  part : Option Bool → Tape

namespace Staff
variable (s : Staff)

abbrev first : Tape := s.part (some false)
abbrev second : Tape := s.part (some true)
abbrev both : Tape := s.part none

def mix (P Q : Voice) : Tape :=
  dress Q (dress P s.base s.first) (dress P s.second s.both)

structure Bounded (x : Sky) : Prop where
  base : DB poly s.base x 1
  part (j : Option Bool) : DB poly (s.part j) x 1

lemma Bounded.mix {s : Staff} (h : s.Bounded x) {P Q : Voice}
    (p : CB poly P x 1) (q : CB poly Q x 1) :
    DB poly (s.mix P Q) x 1 :=
  ((h.part _).add ((h.part _).beat_bracket p)).add
    (((h.part _).add (h.base.beat_bracket p)).beat_bracket q)

end Staff

structure Tandem (a : Shade) (x : Sky) (h j l : Voice) (y r : Staff) : Prop where
  good : a.Good x
  mixed : CB poly l x 1
  data : y.Bounded x
  source : r.Bounded x
  base : Driven a x y.base r.base
  first : Driven a x y.first (r.first - bracket h y.base)
  second : Driven a x y.second (r.second - bracket j y.base)
  both : Driven a x y.both
    (r.both - bracket l y.base - bracket j y.first - bracket h y.second)

namespace Tandem
variable {a : Shade} {h j l P Q : Voice} {y r : Staff}
  (t : Tandem a x h j l y r)
  (p : Key a x P h)
include t p

lemma one :
    Driven a x (dress P y.base y.first) (dress P r.base r.first) :=
  p.dress_eq t.good t.data.base (t.data.part _) t.source.base t.base t.first

lemma two (dj : CB poly j x 1) :
    Driven a x (dress P y.second y.both)
      (dress P r.second r.both - bracket (dress P j l) y.base -
        bracket j (dress P y.base y.first)) := by
  apply (p.dress_eq t.good (t.data.part _) (t.data.part _)
    ((t.source.part _).sub (t.data.base.beat_bracket dj)) t.second t.both).trans
  apply DNear.of_eq
  intro w n
  filter_upwards [dj.hsm.ev n,t.mixed.hsm.ev n,p.p.hsm.ev n,t.data.base.hweak.ev n,
    (t.data.part (some false)).hweak.ev n,(t.source.part (some true)).hweak.ev n]
    with _ b c d m e f _
  have u : Sm y.base w := m.reps.sm
  have v : Sm y.first w := e.reps.sm
  have z : Sm r.second w := f.reps.sm
  simp only [dress, Pi.add_apply, Pi.sub_apply]
  rw [bracket_sub z (sm_bracket b u), jacobi d b u, add_bracket c (sm_bracket d b),
    bracket_add v (sm_bracket d u)]
  abel

lemma couple (q : Key a x Q j) :
    Driven a x (y.mix P Q)
      (r.mix P Q - bracket (dress P j l) y.base) := by
  apply (q.dress_eq t.good (p.dress_db t.data.base (t.data.part _))
    (p.dress_db (t.data.part _) (t.data.part _))
    (p.dress_db t.source.base (t.source.part _)) (t.one p) (t.two p q.h)).trans
  refine .of_forall (.of_forall ?_)
  intro _ _ _
  rw [dress, sub_add_eq_add_sub]
  rfl

end Tandem

namespace Staff

variable {s : Staff} {p q : Voice} {φ ψ : V 4 → ℝ}

/-- Estimate the dressed coefficient inductively. -/
lemma safe_mix
    {b : Budget} {ξ : Sky →L[ℝ] ℝ}
    (h : Sm φ x.1) (k : Sm ψ x.1) (a : CB .base p x 1) (d : CB .base q x 1)
    (hs : s.Bounded x)
    (o : Safe b s.base x ξ)
    (u : Safe b (peel φ * s.first) x ξ)
    (v : Safe b (peel ψ * s.second) x ξ)
    (w : Safe b (peel (φ+ψ) * s.both) x ξ) :
    Safe b (peel (φ+ψ) * s.mix (maker φ p) (maker ψ q)) x ξ := by
  have t : Safe b (peel φ * dress (maker φ p) s.base s.first) x ξ := by
    refine (u.add (o.beat_strike h a)).near (.of_eq ?_)
    intro y n
    filter_upwards [(n.map_nhds continuousAt_fst).ev h.eventually,a.hsm.ev n] with _ m c _
    rw [Pi.mul_apply,dress,Pi.add_apply,mul_add,strike_eq m c]
    rfl
  refine (((w.add (v.beat_ring h k a)).add (t.beat_ring k h d))).near (.of_eq ?_)
  intro y n
  filter_upwards [(n.map_nhds continuousAt_fst).ev h.eventually,(n.map_nhds continuousAt_fst).ev k.eventually,
    a.hsm.ev n, d.hsm.ev n, hs.base.hweak.ev n,
    (hs.part (some false)).hweak.ev n,(hs.part (some true)).hweak.ev n]
    with _ f g c e b r l _
  have mp : Sm (maker φ p) y := ((sm_bearer f).beat_mul c).clm (μ drop)
  have j : Sm (dress (maker φ p) s.base s.first) y :=
    r.reps.sm.add (sm_bracket mp b.reps.sm)
  simp only [Pi.add_apply, Pi.mul_apply, mix]
  rw [← ringOut_eq g f e j, ← ringOut_eq f g c (show Sm s.second y from l.reps.sm),
    add_comm ψ φ, dress, Pi.add_apply, mul_add,
    show dress (maker φ p) s.second s.both y = s.both y + _ from rfl,
    mul_add]

lemma tiny_mix (a : Thin p x) (d : Thin q x) (hs : s.Bounded x) :
    s.mix p q ≈ᵈ[poly,x] s.both := by
  have e := a.bracket_tiny (hs.part (some true))
  have f := d.bracket_tiny ((hs.part (some false)).add (hs.base.beat_bracket
    (a.base.mono_budget (Budget.base_le _))))
  have r : s.both ≈ᵈ[poly,x] s.both := .rfl
  simpa only [add_zero] using! (r.add e).add f

lemma quiet_mix (a : CB poly p x 1) (d : CB poly q x 1)
    (z : s.base ≈ᵈ[poly,x] 0) (e : ∀ j, s.part j ≈ᵈ[poly,x] 0) :
    s.mix p q ≈ᵈ[poly,x] 0 := by
  have t : dress p s.base s.first ≈ᵈ[poly,x] 0 := by
    simpa only [add_zero] using! (e (some false)).add (z.beat_zero a)
  simpa only [add_zero] using! ((e none).add ((e (some true)).beat_zero a)).add
    (t.beat_zero d)

end Staff

/-! ## Coefficients in a Movement -/

lemma sm_src_joint {g : Met} (hg : Sliced (g x.1)) (hn : x.2 ≠ 0) :
    Sm (fun p => Sky.src (fun _ => p.1) (0,p.2)) (g x.1,x.2) := by
  apply sm_of_omega
  have v := contDiffAt_pi.mp
    (((contDiffAt_fst.matrix_inv hg.det_ne).matrix_mulVec
      (cd_wav (n:=⊤) hg hn)).neg)
  exact ((contDiffAt_const.mul (v 0)).inv
    (mul_ne_zero two_ne_zero (Sky.nullVec_pos hg hn).ne')).smul
      (dualTen.contDiff.comp_contDiffAt _
        (contDiffAt_matrix.mpr fun i j => (v i).mul (v j)))

namespace Shade

def yd (a : Shade) : Sq (Sky → ℂ) := fun t => a.y t

def feed (a : Shade) : Sq (Sky → ℂ) := fun t => (-(t.src a.g ⬝ᵥ a.w t.1) : ℝ)

lemma Good.yd {a : Shade} (h : a.Good x) : along a.g a.yd =ᵈ[x] a.feed := by
  apply (h.transport.clm Complex.ofRealCLM).congr_sub
  filter_upwards [h.weak_y.eventually] with _ w _
  have d : fderiv ℝ a.yd _ = _ :=
    (Complex.ofRealCLM.hasFDerivAt.comp _ w.reps.sm.diff.hasFDerivAt).fderiv
  rw [along,d]
  rfl

lemma Good.yd_eq {a : Shade} (h : a.Good x) :
    tempo a.yd + bracket (heart a.g) a.yd =ᵈ[x] a.feed :=
  h.yd.congr_sub (h.eventually.mono fun _ p => by intro; rw [p.along_eq]; rfl)

end Shade

namespace Movement
variable (m : Movement)

def film (f : Shade → Sq (Sky → ℂ)) : Staff where
  base := f m.a
  part j := extract j (fun i k => f (m.γ i k))

abbrev Y := m.film Shade.yd
abbrev R := m.film Shade.feed

def H (j : Option Bool) : Voice := extract j (fun i k => heart (m.γ i k).g)
abbrev profile (j : Option Bool) : Voice := profileH m.φ j (metrics m.γ)

lemma bearer_profile (j) [UIdx] : bearer (frequency m.φ j) * m.profile j = m.H j :=
  bear_peel

def melody (i : Bool) : Soloist :=
  ⟨m.a.g, m.φ i, m.profile (some i)⟩

variable {m} {s : ℝ}

namespace Ready
variable (h : m.Ready) (t : s ∈ m.arc.interval)
include h t

lemma good : m.a.Good (m.arc.track s) :=
  (h.fine t).base h.base

lemma phase (i) : Sm (m.φ i) (m.arc.track s).1 := (h.profiles.phases _ t i).1

lemma profile (j) : CB .base (m.profile j) (m.arc.track s) 1 :=
  h.profiles.boundedH _ t j

lemma clear_notes (i) : (m.melody i).Clear (m.arc.track s) :=
  ⟨(h.good t).sm_gen,h.phase t i,(h.profiles.phases _ t i).2,h.profile t _⟩

lemma y_grid : Mild (fun i k => (m.γ i k).yd) (m.arc.track s) :=
  (h.fine t).mild_y.clm Complex.ofRealCLM

lemma colored_pair :
    Colored (tones m.φ ∘ Prod.fst) none
      (fun i k y => ((m.γ i k).g y.1, y.2))
      (fun y => (m.a.g y.1, y.2)) (m.arc.track s) := by
  have c := (h.fine t).colored (j:=none) h.base (fun j _ => h.profiles.boundedG _ t j)
  exact (c.pull sm_fst).prodMk (.const sm_snd.cnear)

lemma carrier_sm (j) : Sm (carrier (tones m.φ ∘ Prod.fst) j) (m.arc.track s) :=
  sm_fst.beat_post (tint_tones (h.phase t) none j (by simp [Through]))

lemma colored_src :
    Colored (tones m.φ ∘ Prod.fst) none (fun i k => Sky.src (m.γ i k).g)
      (Sky.src m.a.g) (m.arc.track s) :=
  (h.colored_pair t).map (fun j _ => h.carrier_sm t j)
    (sm_src_joint (h.good t).slice (h.good t).ne)

lemma heart_grid : Soft (fun i k => heart (m.γ i k).g) (m.arc.track s) :=
  ((h.colored_pair t).map (fun j _ => h.carrier_sm t j)
    ((sm_of_omega (cd_ham (h.good t).slice (h.good t).ne)).clm Complex.ofRealCLM)).soft

lemma cb_H (j) : CB poly (m.H j) (m.arc.track s) 1 :=
  (h.heart_grid t).coeff j

lemma w_grid [Calculus] :
    Mild (fun i k => ((m.γ i k).w ∘ Prod.fst)) (m.arc.track s) :=
  (h.fine t).mild_w.pull sm_fst.cnear (surj_fst _)

lemma bounds_y : m.Y.Bounded (m.arc.track s) :=
  ⟨((h.good t).weak_y.clm Complex.ofRealCLM).db.mono_budget (Budget.base_le _),
    (h.y_grid t).coeff⟩

lemma bounds_r [Calculus] : m.R.Bounded (m.arc.track s) :=
  ⟨((h.good t).high_source.weak.clm Complex.ofRealCLM).db.mono_budget (Budget.base_le _),
    (((h.w_grid t).bilinear (h.colored_src t).soft (-dotDual.toContinuousLinearMap)).clm
      Complex.ofRealCLM).coeff⟩

lemma low_modes (j) :
    DB (allowance s)
      (modeD (tones m.φ) j (fun i k => (m.γ i k).w)) (m.arc.track s).1 1 := by
  rw [allowance]
  split
  · subst s; rw [track_zero]; exact h.low j
  · exact (h.fine t).mild_w.mode (tint_tones (h.phase t) none j (by simp [Through]))

lemma low_w : DB (allowance s) (Grid.base m.γ).w (m.arc.track s).1 1 :=
  (((h.good t).vacuum.weak_w.db).mono_budget (Budget.base_le _)).congr fun _ _ =>
    h.base.mono fun e => by rw [e]; intro; rfl

lemma safe_r [Calculus] {ξ} (n : ¬ Horiz ξ) (j) :
    Safe (allowance s) (peel (frequency m.φ j) * m.R.part j) (m.arc.track s) ξ := by
  have p := safe_slot (h.carrier_sm t j) (h.colored_src t) (h.w_grid t)
    (.of_space (h.low_w t) n)
    (fun k τ => .of_space ((db_cx.mp (h.low_modes t k)) τ) n)
    (-dotDual.toContinuousLinearMap)
  cases j <;> exact p

lemma extracted (j) :
    tempo (m.Y.part j) +
      extract j (fun i k => bracket (heart (m.γ i k).g) (m.γ i k).yd)
      ≈ᵈ[poly, m.arc.track s] m.R.part j := by
  have e (i k) : HSame (m.arc.track s)
      (tempo (m.γ i k).yd + bracket (heart (m.γ i k).g) (m.γ i k).yd)
      (m.γ i k).feed :=
    .of_ev fun _ n => ((h.fine t).good.ev n).mono fun g => (g i k).yd_eq
  apply DNear.trans _ (hsame_grid e ((coeffL j).restrictScalars ℝ)).dnear
  apply DNear.of_eq
  intro w n
  filter_upwards [(h.y_grid t).ev_weak n] with _ g _
  have k := (d_lin (fun i k => (g i k).reps.sm.diff)
    ((coeffL j).restrictScalars ℝ)).2 et
  rw [Pi.add_apply]
  exact (congrArg (· + _) k).trans (coeff_add j _ _).symm

abbrev Touch (m : Movement) (j : Option Bool) : Tape :=
  touch j (fun i => m.H (some i)) (fun i => m.Y.part (some i))

lemma conv (j) :
    extract j (fun i k => bracket (heart (m.γ i k).g) (m.γ i k).yd) ≈ᵈ[poly,m.arc.track s]
      bracket (heart m.a.g) (m.Y.part j) + bracket (m.H j) m.Y.base + Touch m j := by
  apply (bracket_grid j (h.heart_grid t) (h.y_grid t)).trans
  refine .of_forall ?_
  filter_upwards [h.base] with _ e _ _
  have b : _ = m.Y.base := congrArg (fun a : Shade => a.yd) e
  rw [← e,← b]; rfl

lemma driven (j) :
    Driven m.a (m.arc.track s) (m.Y.part j)
      (m.R.part j - bracket (m.H j) m.Y.base - Touch m j) := by
  apply ((h.extracted t j).add (h.conv t j).symm).congr_sub
  intro w n
  filter_upwards [n.ev (h.good t).eventually] with _ g _
  rw [g.along_eq]
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

lemma tandem [Calculus] :
    Tandem m.a (m.arc.track s) (m.H (some false)) (m.H (some true)) (m.H none) m.Y m.R where
  good := h.good t
  mixed := h.cb_H t none
  data := h.bounds_y t
  source := h.bounds_r t
  base := (h.good t).yd.hsame.dnear
  first := by simpa [Touch,touch] using! h.driven t (some false)
  second := by simpa [Touch,touch] using! h.driven t (some true)
  both := by
    apply (h.driven t none).trans
    refine .of_forall (.of_forall ?_)
    intro _ _ _
    rw [sub_sub (m.R.both - _),add_comm]
    rfl

end Ready

/-! ## The symphony -/

variable (m) (w : Bool → Voice)

def key (i : Bool) : Voice := maker (m.φ i) (w i)

def tuned (s : Staff) : Tape := s.mix (m.key w false) (m.key w true)

def mixed : Voice :=
  dress (m.key w false) (m.H (some true)) (m.H none)

def overtone : Voice := peel m.Φ * m.mixed w

def rest : Tape := peel m.Φ * m.tuned w m.R - bracket (m.overtone w) m.Y.base

structure Symphony : Prop extends m.Ready where
  play {s : ℝ} : s ∈ m.arc.interval → ∀ i, (m.melody i).Plays (w i) (m.arc.track s)

variable {m w}

lemma Ready.symphony (h : m.Ready) : ∃ w : Bool → Voice, m.Symphony w := by
  choose w p using fun i => Soloist.play h.arc.compact (m:=m.melody i)
    (by rintro _ ⟨_,t,rfl⟩; exact h.clear_notes t i)
  exact ⟨w,h,fun t i => p i _ ⟨_,t,rfl⟩⟩

namespace Symphony
variable (h : m.Symphony w)
include h

section
variable (t : s ∈ m.arc.interval)
include t

lemma key (i) : Key m.a (m.arc.track s) (m.key w i) (m.H (some i)) where
  p := (h.play t i).maker_cb
  h := h.cb_H t _
  err := (h.play t i).solves.congr (fun _ _ => .of_forall (by
    intro; rw [← m.bearer_profile]; rfl))

lemma mixed_cb : CB poly (m.mixed w) (m.arc.track s) 1 :=
  (h.cb_H t _).add ((h.key t _).p.beat_bracket (h.cb_H t _))

lemma primitive : HWeak (m.tuned w m.Y) (m.arc.track s) :=
  ((h.bounds_y t).mix (h.key t false).p (h.key t true).p).hweak

lemma safe_r_tuned [Calculus] {ξ} (n : ¬ Horiz ξ) :
    Safe (allowance s) (peel m.Φ * m.tuned w m.R) (m.arc.track s) ξ :=
  Staff.safe_mix (h.phase t false) (h.phase t true) (h.play t false).cb (h.play t true).cb
    (h.bounds_r t) (Safe.of_rf (((h.good t).high_source.rf n).clm Complex.ofRealCLM))
    (h.safe_r t n (some false)) (h.safe_r t n (some true)) (h.safe_r t n none)

lemma overtone_eq (z : Hy Sky) (n : Near (𝓝 (m.arc.track s)) z) :
    Ev (m.overtone w z = (m.profile none +
      ringOut (m.φ false) (m.φ true) (w false) (m.profile (some true))) z) := by
  have u := n.map_nhds continuousAt_fst
  filter_upwards [u.ev (h.phase t false).eventually, u.ev (h.phase t true).eventually,
    (h.play t false).cb.hsm.ev n,(h.cb_H t (some true)).hsm.ev n] with _ f g a b
  rw [overtone,mixed,dress,Pi.mul_apply,Pi.add_apply,mul_add]
  exact congrArg (_+·) (ringOut_eq f g a b)

lemma overtone_cb : CB .base (m.overtone w) (m.arc.track s) 1 :=
  ((h.profile t none).add (cb_ringOut (h.phase t false) (h.phase t true)
    (h.play t false).cb (h.profile t (some true)))).congr (h.overtone_eq t)

lemma rest_safe [Calculus] {ξ} (n : ¬ Horiz ξ) :
    Safe (allowance s) (m.rest w) (m.arc.track s) ξ :=
  (h.safe_r_tuned t n).sub
    ((Safe.of_rf (((h.high t).rf n).clm Complex.ofRealCLM)).beat_bracket (h.overtone_cb t))

lemma tuned_eq [Calculus] :
    Driven m.a (m.arc.track s) (m.tuned w m.Y)
      (m.tuned w m.R - bracket (m.mixed w) m.Y.base) :=
  (h.tandem t).couple (h.key t false) (h.key t true)

lemma line [Calculus] :
    m.Line (m.tuned w m.Y) (m.rest w) (m.overtone w) s where
  weak := h.primitive t
  safe := h.rest_safe t
  coeff := h.overtone_cb t
  symbol := by
    apply (((h.tuned_eq t).bilinear (cb_peel (h.arc.phase t)) μ).smul
      (cb_inv_K.mono_budget (Budget.base_le _))).trans
    apply DNear.of_eq
    intro z n
    filter_upwards [(n.map_nhds continuousAt_fst).ev (h.arc.phase t).eventually,
      (h.mixed_cb t).hsm.ev n] with _ g f _
    change K⁻¹ • (peel m.Φ z * (_ - bracket _ _ z)) = _
    rw [mul_sub,peel_bracket g f]
    rw [← sub_add,smul_add,add_comm, Pi.add_apply,
      mul_comm I (K:ℂ),mul_assoc, ← Complex.real_smul, inv_smul_smul₀ K_ne,
      ← mul_assoc I]
    rfl

lemma silent (q : Quiet m.γ (m.arc.track s)) [Calculus] :
    m.arc.Silent (m.tuned w m.Y) s := by
  have k i j : HSame (m.arc.track s) (m.γ i j).yd 0 :=
    .of_ev fun _ n => (q.ev n).mono fun a => (a i j).beat_zero (Sm.const Complex.ofRealCLM)
  apply silent_zero.near h.arc t (h.primitive t)
  apply m.Y.quiet_mix (h.key t false).p (h.key t true).p
  · refine DNear.trans (.of_forall ?_) (k none none).dnear
    filter_upwards [h.base] with _ e _ _
    change m.a.yd _ = _
    rw [← e]; rfl
  · intro j
    refine (hsame_grid k ((coeffL j).restrictScalars ℝ)).dnear.trans
      (.of_forall (.of_forall ?_))
    intro _ _ _
    exact map_zero (coeffL j)

end

lemma silent_echo [Calculus] (e : m.Echo) : m.arc.Silent (m.tuned w m.Y) m.r := by
  have t : m.r ∈ m.arc.interval := right_mem_uIcc
  have k (i) : Thin (m.key w i) (m.arc.track m.r) := by
    apply (h.play t i).thin_maker
    have a : Thin (profileH 0 (some i) (metrics m.γ)) (m.arc.track m.r) := e.tiny i
    have b : Thin (m.H (some i)) (m.arc.track m.r) :=
      a.congr fun _ _ => .of_forall (by
        intro
        simp [profileH,frequency,osc]
        rfl)
    exact b.mul (cb_peel (h.phase t i))
  have p : m.arc.Silent m.Y.both m.r := e.fades
  exact p.near h.arc t (h.primitive t) (Staff.tiny_mix (k _) (k _) (h.bounds_y t))

lemma limit : ∃ b, CNear (m.overtone w) b m.z ∧ b m.z ≠ 0 := by
  obtain ⟨p,r,n⟩ := h.profiles.limit
  refine ⟨_,?_,n⟩
  have z : m.z = m.arc.track 0 := m.arc.track_zero.symm
  rw [z] at r ⊢
  have t := h.arc.zero
  have c := (r none).add (cnear_ringOut (h.phase t false) (h.phase t true)
    ((h.play t false).cnear (r (some false))) (r (some true)))
  exact c.beat_congr (h.overtone_eq t) (.of_forall fun _ => rfl)

lemma performance [Calculus] :
    m.Performance (m.tuned w m.Y) (m.rest w) (m.overtone w) where
  toReady := h.toReady
  line qs := h.line qs
  left := h.silent left_mem_uIcc h.quiet
  right := h.endpt.elim (fun q => h.silent right_mem_uIcc q) h.silent_echo
  limit := h.limit

end Symphony

lemma Ready.silence [Calculus] [Operations] (h : m.Ready) : m.Silence :=
  let ⟨_,p⟩ := h.symphony
  p.performance.done

end Movement

theorem makeHitAPI [Calculus] [GaugeAPI] [Transport] [Operations] : HitAPI where
  onPath := Hit.tune (fun _ r => r.silence)

end Stab.Port.Beat
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Beat.makeHitAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
