module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllMellin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Swivel

/-!
# Turning the elliptic form at a tame prime

For an elliptic curve E at level N=M or qM, q prime not dividing M,
turn the q shuttle by the Fricke element at M. The rule at multiplicative
reduction, modulo a constant vector, can be read directly from Fricke at
N and Hecke U, by marking one point in a whole projective line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Bearings.Window
open Modular Modular.Auto Common
open scoped UpperHalfPlane ModularForm

local notation "wt" => (2 : ℤ)

/-- Fricke matrix. -/
def w (M : ℕ) [NeZero M] : GQ :=
  GQ.of 0 (-1) M 0 (by simpa using NeZero.pos M)

/-- One slip of the U operator. -/
def u {q : Nat.Primes} (a : ZMod q) := Hecke.uMat q a.val

/-- Positive scalar. -/
def s (q : Nat.Primes) : ℚˣ := Units.mk0 q (by exact_mod_cast q.2.ne_zero)

variable (E : EC ℚ) (q : Nat.Primes) (M : ℕ) [NeZero M]

def Turn (σ : ℂ) :=
  ∃ h : ℍ → ℂ, ∀ a b : ZMod q, M * a * b = -1 →
    E.form ∣[wt] (u a * w M) = h + (-E.rootNumber * σ) • E.form ∣[wt] (u b)

lemma scalar (f : ℍ → ℂ) : f ∣[wt] (GQ.scalar (s q)) = f := by simp [GQ.slash_scalar]

lemma scalar_mat : (GQ.scalar (s q)).mat = !![(q.val : ℚ), 0; 0, q.val] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s]

lemma fricke (he : E.conductor = M) :
    E.form ∣[wt] (w M) = (-(E.rootNumber : ℂ)) • E.form := by
  funext z
  rw [GQ.slash_apply, E.fricke z _ (by simp [GQ.moeb,w,he])]
  simp [GQ.det_eq,w,he]
  have nz : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp [z.ne_zero]

private lemma compare {x y : GQ} (a b c d : ℤ) (h : a*d-b*c=1)
    (hc : (E.conductor:ℤ) ∣ c)
    (he : x.mat = !![(a:ℚ),b;c,d] * y.mat) :
    E.form ∣[wt] x = E.form ∣[wt] y := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![a,b;c,d], by rwa [Matrix.det_fin_two_of]⟩
  have hg : g ∈ CongruenceSubgroup.Gamma0 E.conductor :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc)
  have eq : x = GQ.int g * y := by
    apply GQ.mat_injective
    rw [he,GQ.mat_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq,SlashAction.slash_mul,GQ.slash_int,E.cusp_form.invariant g hg]

lemma good (he : E.conductor = M) : Turn E q M 1 := by
  refine ⟨0, fun a b h => ?_⟩
  rw [zero_add,mul_one,←GQ.smul_slash, ← fricke E M he, ← SlashAction.slash_mul]
  obtain ⟨k,hk⟩ : (q.val:ℤ) ∣ (M:ℤ) * a.val * b.val + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [h]
  apply compare E k a.val (M*b.val) q.val
  · linear_combination -hk
  · simp [he]
  · have r := congrArg (Int.cast (R:=ℚ)) hk
    push_cast at r
    simp [u,w,GQ.mat_mul]
    simp only [ZMod.cast_eq_val]
    exact ⟨by linear_combination -r, by ring⟩

/-- Slot for a point in the projective line over q. -/
def spot (i b : ZMod q) :=
  E.form ∣[wt] (u i * w M * GQ.upper b.val)

lemma same (he : E.conductor = q.val*M) (i b j c : ZMod q)
    (h : i-j + i*j*M*(b-c)=0) :
    spot E q M i b = spot E q M j c := by
  obtain ⟨k,hk⟩ : (q.val:ℤ) ∣
      (i.val:ℤ)-j.val + i.val*j.val*M*((b.val:ℤ)-c.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa
  apply compare E (1 + i.val*M*((c.val:ℤ)-b.val)) k
    (q.val*M*((c.val:ℤ)-b.val)) (1 + j.val*M*((b.val:ℤ)-c.val))
  · linear_combination M * ((c.val:ℤ)-b.val) * hk
  · rw [he,Nat.cast_mul]
    exact dvd_mul_right _ _
  · have r := congrArg (Int.cast (R:=ℚ)) hk
    push_cast at r
    simp [u,w,GQ.mat_mul]
    simp only [ZMod.cast_eq_val]
    refine ⟨⟨?_,?_⟩,by ring,by ring⟩
    · linear_combination M * r
    · linear_combination (M:ℚ) * c.val * r

lemma all (he : E.conductor = q.val*M) (hm : (M : ZMod q) ≠ 0) :
    ∃ h, ∀ a b : ZMod q, M * a * b = -1 →
      spot E q M a 0 + ∑ i, spot E q M i b = h := by
  let slot (z) := spot E q M 1 (z + (M: ZMod q)⁻¹)
  refine ⟨spot E q M 0 0 + ∑ z, slot z, fun a b hab => ?_⟩
  let σ := ((Equiv.mulRight₀ _ hm).trans (Equiv.inv _)).trans (Equiv.subLeft b)
  have e (i : ZMod q) :
      (if i=0 then spot E q M a 0 else 0) + spot E q M i b =
      (if i=0 then spot E q M 0 0 else 0) + slot (σ i) := by
    change _ = _ + slot (b - (i*M)⁻¹)
    split
    · subst i
      rw [add_comm]
      congr 1
      · exact same E q M he _ _ _ _ (by ring)
      · apply same E q M he
        rw [zero_mul,inv_zero,sub_zero]
        linear_combination -hab - a * mul_inv_cancel₀ hm
    · rw [zero_add,zero_add]
      apply same E q M he
      field_simp
      ring
  simpa [Finset.sum_add_distrib,Equiv.sum_comp σ slot] using
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => e i)

lemma heckeU (hd : q.val ∣ E.conductor) :
    ∑ i : ZMod q, E.form ∣[wt] (u i) = (E.ap q : ℂ) • E.form := by
  unfold u
  rw [← Hecke.U_apply]
  apply (E.qSeries_form.heckeU _).ext
  convert E.qSeries_form.smul (E.ap q) using 1
  funext n
  simp [E.an_mul,E.detCoeff_eq,hd]

lemma sum_spot (he : E.conductor = q.val*M) (b : ZMod q) :
    ∑ i, spot E q M i b =
      ((E.ap q : ℂ) * (-(E.rootNumber : ℂ))) • E.form ∣[wt] (u b) := by
  have h := congrArg (GQ.slashLinear wt (w (q.val*M) * u b)) (heckeU E q (he ▸ dvd_mul_right _ _))
  rw [map_sum,map_smul,GQ.slashLinear_apply,SlashAction.slash_mul,fricke E _ he,
    GQ.smul_slash,smul_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : u i * (w (q.val*M) * u b) =
      GQ.scalar (s q) * (u i * w M * GQ.upper b.val) := by
    apply GQ.mat_injective
    simp [GQ.mat_mul,w,u,scalar_mat]
    constructor
    · ring
    · ring
  rw [GQ.slashLinear_apply,←SlashAction.slash_mul,e,SlashAction.slash_mul,scalar]
  rfl

lemma bad (he : E.conductor = q.val*M) (hm : (M : ZMod q) ≠ 0) :
    Turn E q M (-(E.ap q : ℂ)) := by
  obtain ⟨h,eh⟩ := all E q M he hm
  refine ⟨h,fun a b hab => ?_⟩
  rw [mul_neg,neg_smul, mul_comm (-(E.rootNumber:ℂ)), ← sum_spot E q M he,
    ← eh a b hab, add_neg_cancel_right]
  simp [spot]

lemma slide (b : ZMod q) :
    (E.form ∣[wt] (u b)) ∣[wt] (Hecke.vMat q) = E.tint (b.val/q.val) := by
  have e : u b * Hecke.vMat q = GQ.scalar (s q) * GQ.upper (b.val/q.val) := by
    apply GQ.mat_injective
    have nz : (q.val:ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp [u,GQ.mat_mul,scalar_mat,mul_div_cancel₀ _ nz]
  rw [←SlashAction.slash_mul,e,SlashAction.slash_mul,scalar]
  rfl

lemma turn_tint {σ : ℂ} (ht : Turn E q M σ) :
    ∃ g, ∀ a b : ZMod q, M * a * b = -1 →
      (E.tint (a.val/q.val)) ∣[wt] (w (M*q.val^2)) =
        g + (-E.rootNumber * σ) • E.tint (b.val/q.val) := by
  obtain ⟨h,eh⟩ := ht
  refine ⟨h ∣[wt] (Hecke.vMat q), fun a b hab => ?_⟩
  have e : GQ.upper (a.val/q.val) * w (M*q.val^2) = u a * w M * Hecke.vMat q := by
    apply GQ.mat_injective
    have nz : (q.val:ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp [u,w,GQ.mat_mul]
    constructor
    · field_simp
    · ring
  rw [EC.tint,←SlashAction.slash_mul,e,SlashAction.slash_mul,eh a b hab,
    SlashAction.add_slash,GQ.smul_slash,slide]

open Common.EC (swipe)
variable {q} {χ : DirichletCharacter ℂ q}

omit [NeZero M] in
lemma swipe_shift (hp : χ.IsPrimitive) (hm : (M:ZMod q) ≠ 0) (a : ZMod q) :
    swipe χ a = χ M * U χ * swipe χ⁻¹ (-(M*a)⁻¹) := by
  have e : χ⁻¹ (-a) = χ M * χ (-(M*a)⁻¹) := by
    rw [← map_mul,MulChar.inv_apply,Ring.inverse_eq_inv',inv_neg,mul_neg,mul_inv,
      mul_inv_cancel_left₀ hm]
  rw [swipe,hp.fourierTransform_eq_inv_mul_gaussSum,e,← EC.gauss_swipe hp (-(M*a)⁻¹),U,G]
  ring

lemma swipe_sum : ∑ a, swipe χ a = 0 := by
  simpa [ZMod.invDFT_apply,swipe,←Finset.mul_sum,div_eq_inv_mul,MulChar.map_zero]
    using congrFun (ZMod.dft.symm_apply_apply χ) 0

lemma turn_wash {σ : ℂ} (ht : Turn E q M σ) (hp : χ.IsPrimitive)
    (hm : (M:ZMod q) ≠ 0) :
    E.wash χ ∣[wt] (w (M*q.val^2)) =
      (-E.rootNumber * σ * (χ M * U χ)) • E.wash χ⁻¹ := by
  obtain ⟨g,eg⟩ := turn_tint E q M ht
  let e := ((Equiv.mulLeft₀ _ hm).trans (Equiv.inv _)).trans (Equiv.neg _)
  rw [← GQ.slashLinear_apply,EC.wash,EC.wash,map_sum,Finset.smul_sum]
  have z : ∑ a, swipe χ a • g = 0 := by rw [← Finset.sum_smul, swipe_sum,zero_smul]
  nth_rw 1 [← sub_zero (∑ _, _), ← z]
  rw [← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [map_smul,GQ.slashLinear_apply,← smul_sub,smul_smul,mul_assoc,
    ← show swipe χ a = χ M * U χ * swipe χ⁻¹ (e a) from swipe_shift M hp hm a]
  rcases eq_or_ne a 0 with rfl|ha
  · rw [swipe,hp.fourierTransform_eq_inv_mul_gaussSum]
    simp [MulChar.map_zero]
  · rw [eg a (e a) ((mul_neg ..).trans (congrArg Neg.neg (mul_inv_cancel₀ (mul_ne_zero hm ha)))),
      add_sub_cancel_left,smul_smul,mul_comm (swipe χ a)]

end BSD.P8.Bearings.Window


namespace BSD.P8.Bearings
open Modular Common Filter Topology
open scoped ComplexConjugate

namespace Window

open Complex MeasureTheory UpperHalfPlane Modular.Auto
open scoped ModularForm

def pref (s : ℂ) := (2 * Real.pi : ℂ)^s / Gamma s

lemma pref_diff : Differentiable ℂ pref := by
  unfold pref
  simp only [div_eq_mul_inv]
  refine Differentiable.mul ?_ differentiable_one_div_Gamma
  exact differentiable_id.const_cpow (.inl (by simp [Real.pi_ne_zero]))

def read (f : ℍ → ℂ) (z : ℂ) := pref (1+z) * mellin (plumb f) (1+z)

lemma conj_power {x : ℝ} (hx : 0 < x) (s : ℂ) :
    conj ((x:ℂ)^s) = (x:ℂ)^(conj s) := by
  rw [Complex.cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
    Complex.conj_ofReal]

variable {f g : ℍ → ℂ}

lemma mirror {a b} (hf : QSeries 1 f a) (hg : QSeries 1 g b)
    (h : ∀ n, conj (a n) = b n) (z : ℂ) :
    conj (read f z) = read g (conj z) := by
  unfold read
  rw [map_mul]
  congr 1
  · simp only [pref,map_div₀]
    rw [show (2*Real.pi:ℂ) = ↑(2*Real.pi) by push_cast; rfl,conj_power (by positivity),
      ← Gamma_conj,map_add,map_one]
  · unfold mellin
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    simp only [smul_eq_mul,map_mul,conj_power hx',map_sub,map_add,map_one]
    congr 1
    rw [plumb,plumb]
    apply ((hf _).map conj Complex.continuous_conj).unique
    refine (hg _).congr_fun fun n => ?_
    simp [Function.Periodic.qParam,ofComplex_apply_of_im_pos (show 0 < (Complex.I*x).im by simpa),
      ←Complex.exp_conj,h,map_ofNat]

variable {d : ℕ} [NeZero d] {ω : ℂ}

lemma spin (tr : f ∣[(2:ℤ)] (w d) = (-ω) • g)
    {y : ℝ} (hy : 0 < y) :
    plumb f (d*y)⁻¹ = ω*d*(y:ℂ)^2 * plumb g y := by
  let z : ℍ := ⟨Complex.I*y,by simpa⟩
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have pd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have yc : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [plumb,plumb,ofComplex_apply_of_im_pos (by simp; positivity),ofComplex_apply_of_im_pos (by simpa)]
  have h := congrFun tr z
  rw [GQ.slash_apply] at h
  have e : (w d).real • z = ⟨Complex.I*↑((d*y)⁻¹ : ℝ),by simp; positivity⟩ := by
    apply UpperHalfPlane.ext
    simp [GQ.moeb,z,w]
    field_simp
    simp
  rw [←e]
  generalize (w d).real • z = y' at h ⊢
  simp [w,GQ.det_eq,z] at h
  field_simp at h
  rw [I_sq] at h
  linear_combination h

lemma flip (tr : f ∣[(2:ℤ)] (w d) = (-ω) • g) (z : ℂ) :
    (d:ℂ)^(1+z) * mellin (plumb f) (1+z) = ω*d*mellin (plumb g) (1 + -z) := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have he : mellin (fun t => plumb f (d*t)⁻¹) (-(1+z)) =
      mellin (fun t => (ω*d) • ((t:ℂ)^(2:ℂ) • plumb g t)) (-(1+z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp only
    rw [spin tr ht]
    simp [mul_assoc]
  rw [mellin_comp_mul_left (fun y => plumb f y⁻¹) _ pd,mellin_comp_inv,neg_neg,
    ofReal_natCast,mellin_const_smul,mellin_cpow_smul,
    show -(1+z)+2=1 + -z by ring] at he
  exact he

lemma reflects {L} (c : Continues (read f) L)
    (sym : ∀ z, conj (read f z) = read g (conj z))
    (tr : f ∣[(2:ℤ)] (w d) = (-ω) • g) :
    Reflects L ω := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  let den (z : ℂ) := pref (1+ -z) * (d:ℂ)^(1+z)
  have dn : den 0 ≠ 0 := by simp [den,pref,Real.pi_ne_zero,hd]
  have an : AnalyticAt ℂ den 0 :=
    ((pref_diff.analyticAt _).comp (analyticAt_const.add analyticAt_id.neg)).mul
      ((((differentiable_const _).add differentiable_id).const_cpow (.inl hd)).analyticAt _)
  refine ⟨_,c,(fun z => pref (1+z) * (ω*d) / den z),
    (((pref_diff.analyticAt _).comp (analyticAt_const.add analyticAt_id)).mul
      analyticAt_const).div an dn, ?_, ?_⟩
  · rw [div_eq_iff dn]; simp only [den,add_zero,cpow_one,neg_zero]; ring
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (an.continuousAt.eventually_ne dn)] with z hz
    rw [sym,map_neg,starRingEnd_self_apply,div_mul_eq_mul_div,eq_div_iff hz,read,read]
    unfold den
    linear_combination pref (1+z) * pref (1+ -z) * flip tr z

end Window

open Window

variable (E : EC ℚ) (q : Nat.Primes)

lemma elliptic_root : Reflects E.euler.L E.rootNumber := by
  let : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  apply reflects _ (mirror E.qSeries_form E.qSeries_form (by simp)) (fricke E _ rfl)
  constructor
  · exact fun z _ => (((pref_diff.mul E.differentiable_xi).analyticAt _).comp
      (analyticAt_const.add analyticAt_id)).meromorphicAt
  · intro z hz
    have h := E.L_eq_xi (s:=1+z) (by simp; linarith)
    rw [AV.L,show 1+z-1=z by ring] at h
    exact h.symm

open Polynomial

lemma fricke_prime (pos : 0 < E.degree q) :
    Turn E q (M E.toAV q) (sign E.toAV q) := by
  have eq := (manifest q E).eq
  rw [← freight] at eq
  have nz : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rcases (E.degree_le q).eq_or_lt with h|h
  · have e : sign E.toAV q = 1 := by
      rw [sign,E.euler_of_two h,coeff_zero_eq_eval_zero]
      simp [phase,nz]
    rw [e]
    apply Window.good
    rwa [Nat.factorization_eq_zero_of_not_dvd ((E.degree_two q).mp h),pow_zero,one_mul,
      eq_comm] at eq
  · have one : E.degree q = 1 := by omega
    have e : sign E.toAV q = -(E.ap q : ℂ) := by
      rw [sign,E.euler_of_one one,coeff_zero_eq_eval_zero]
      rcases E.ap_of_one one with a|a <;> simp [a,phase,neg_div,nz]
    rw [e]
    rw [(E.degree_one q).mp one,pow_one] at eq
    exact bad E q _ eq.symm (M_unit _ _)

variable {q} {χ : DirichletCharacter ℂ q}

/-- Shifted continuation by Mellin transform at a ramified prime. -/
lemma hue (hp : Plain E.toAV q) (hr : χ ≠ 1) :
    Continues (Window.read (E.wash χ)) (twisted E.toAV χ).L := by
  constructor
  · exact fun z _ => (((E.differentiable_hue χ).analyticAt _).comp
      (analyticAt_const.add analyticAt_id)).meromorphicAt
  intro z hz
  have h : 3/2 < (1+z).re := by simp; linarith
  have hp' (p : Nat.Primes) (dp : p.val ∣ q.val) : Plain E.toAV p :=
    (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp dp) : p=q) ▸ hp
  have c := (E.hasSum_hue χ h).unique (hasSum_twist χ E (primitive hr) hp' _ h)
  rw [show 1+z-1=z by ring] at c
  exact c

open scoped ModularForm in
lemma elliptic_twist (t : MapSet E.toAV) (hp : Plain E.toAV q) (hr : χ ≠ 1) :
    Reflects (twisted E.toAV χ).L (E.rootNumber * ratio t χ) := by
  have pos : 0 < E.toAV.dim := by rw [E.dim_eq_one]; decide
  have turn := fricke_prime E q (hp.degree_pos pos)
  have mirror_coeff (n : ℕ) :
      conj (χ n * E.an n) = χ⁻¹ n * E.an n := by
    rw [map_mul,map_intCast,MulChar.inv_apply_eq_inv,Ring.inverse_eq_inv']
    by_cases h : (n:ZMod q) = 0
    · simp [h,MulChar.map_zero]
    rw [Complex.inv_eq_conj (norm_chi χ h)]
  rw [computation _ _ hp hr,E.dim_eq_one,pow_one]
  apply reflects (d:=M E.toAV q * q.val^2) (hue E hp hr)
    (mirror (E.qSeries_wash χ) (E.qSeries_wash χ⁻¹) mirror_coeff)
  rw [turn_wash E _ turn (primitive hr) (M_unit _ _)]
  congr 1
  ring

/-- The input for the phase calculation holds for all elliptic curves. -/
theorem elliptic {m} (D : Dial q m) : RelativeFE E.toAV D := by
  intro hp t
  refine ⟨_, ?_, elliptic_root E, fun _ hr _ => elliptic_twist E t hp hr⟩
  rcases E.rootNumber_eq with h|h <;> simp [h]

end BSD.P8.Bearings

end OAI.NumberTheory.BirchSwinnertonDyer
