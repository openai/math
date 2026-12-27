module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Color
import Mathlib.Analysis.Calculus.Deriv.Star
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Tilt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
Weight-one Eisenstein family, continuation and covariance.
Lowering the weight-one series.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Series

/-! ## Well-behaved families -/

structure Calm (f : ℂ → ℍ → ℂ) : Prop where
  soft : Soft (fun s : sound => f s)
  analytic : ∀ z, AnalyticOnNhd ℂ (fun s => f s z) sound

namespace Calm

variable {f g : ℂ → ℍ → ℂ}

lemma plain {h : ℍ → ℂ} (hc : Continuous h) (hp : Poly radius (fun z => ‖h z‖)) :
    Calm (fun _ => h) := ⟨⟨fun _ => hc,hp.comp Prod.snd⟩,fun _ _ _ => analyticAt_const⟩

lemma control {h : ℍ → ℂ} (hc : Controlled h) : Calm (fun _ => h) :=
  plain hc.holo.continuous hc.growth

lemma const (a : ℂ) : Calm (fun _ _ => a) := control (Controlled.const a)

lemma add (hf : Calm f) (hg : Calm g) : Calm (fun s z => f s z + g s z) := by
  refine ⟨⟨fun s => (hf.soft.continuous s).add (hg.soft.continuous s),
    (hf.soft.growth.add hg.soft.growth).of_le' (fun p => ?_)⟩,fun z => (hf.analytic z).add (hg.analytic z)⟩
  rw [abs_norm]
  exact norm_add_le ..

lemma mul (hf : Calm f) (hg : Calm g) : Calm (fun s z => f s z * g s z) := by
  refine ⟨⟨fun s => (hf.soft.continuous s).mul (hg.soft.continuous s),?_⟩,
    fun z => (hf.analytic z).mul (hg.analytic z)⟩
  simp only [norm_mul]
  exact hf.soft.growth.mul hg.soft.growth

lemma sum {ι : Type*} {F : ι → ℂ → ℍ → ℂ} (h : ∀ i, Calm (F i)) (t : Finset ι) :
    Calm (fun s z => ∑ i ∈ t, F i s z) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (const 0)
  | insert a t ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma im : Calm (fun _ z => (z.im : ℂ)) := by
  refine plain (Complex.continuous_ofReal.comp continuous_im) (U_poly.of_le' fun z => ?_)
  rw [abs_norm, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  exact im_le_U z

lemma whirl (hf : Calm f) (g : GL (Fin 2) ℝ) :
    Calm (fun s z => f s (g • z)) :=
  ⟨⟨fun s => (hf.soft.continuous s).comp (continuous_id.const_smul g),
    ((Controlled.poly_radius_smul g).comp Prod.snd).trans
      (hf.soft.growth.comp (fun p : sound × ℍ => (p.1,g • p.2)))⟩,
    fun _ => hf.analytic _⟩

lemma mirror (hf : Calm f) : Calm (fun s z => conj (f (conj s) z)) := by
  have h := hf.soft.comp (fun s : sound => ⟨conj s.val,sound_conj s.property⟩)
  refine ⟨⟨fun s => Complex.continuous_conj.comp (h.continuous s), ?_⟩, fun z => ?_⟩
  · simp only [Complex.norm_conj]
    exact h.growth
  · refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_) sound_open
    simpa only [starRingEnd_self_apply] using! (hf.analytic z _ (sound_conj hs)).differentiableAt.conj_conj

end Calm

/-! ## Weight-one series -/

def eisen (r : Color) (s : ℂ) (z : ℍ) : ℂ :=
  (central pigment s (prism r • z) * (factor (prism r) z)⁻¹) * 2⁻¹

lemma eisen_calm (r : Color) : Calm (eisen r) := by
  have hc : Calm (central pigment) := ⟨central_soft _,central_analytic _⟩
  have hp : Calm (fun _ z => (factor (prism r) z)⁻¹) := by
    refine Calm.plain ((factor_controlled _).holo.continuous.inv₀ (factor_ne _)) ?_
    simp only [norm_inv]
    exact Controlled.poly_inv_denom ((prism r).mapGL ℝ)
  exact ((hc.whirl ((prism r).mapGL ℝ)).mul hp).mul (Calm.const _)

variable {s : ℂ}

lemma eisen_sum (r : Color) (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u => shade u r * K u s z) (2 * eisen r s z) := by
  let g := prism r
  rw [eisen,mul_comm 2,mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),mul_one]
  apply (move g).hasSum_iff.mp
  refine ((central_high hs (g • z)).mul_right _).congr_fun (fun u => ?_)
  rw [Function.comp_apply, K_move u, shade_prism u, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (factor_ne _ _), mul_one]

lemma eisen_seven (r : Color) (hs : s ∈ sound) (z : ℍ) :
    eisen r s ((7:ℝ) +ᵥ z) = eisen r s z := by
  let g := pass 7
  rw [show (7:ℝ) +ᵥ z = g • z by rw [act_pass]; norm_num]
  refine roll _ _ ((eisen_calm r).analytic _) ((eisen_calm r).analytic _) (fun t ht => ?_) hs
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  refine (eisen_sum _ ht _).unique (((move g).hasSum_iff.mpr (eisen_sum _ ht _)).congr_fun (fun u => ?_))
  rw [Function.comp_apply, K_move u, factor_pass,mul_one,shade_seven]

lemma blend_sum {ι : Type*} {w : ι → RowZ} {k : ι → ℂ} {v : Color → ℂ}
    (h : ∀ r, HasSum (fun i => shade (w i) r * k i) (2 * v r))
    (m : Color → ℂ) :
    HasSum (fun i => (∑ r, m r * shade (w i) r) * k i) (2 * ∑ r, m r * v r) := by
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul,mul_assoc]
  refine hasSum_sum (fun r _ => ?_)
  rw [mul_left_comm 2]
  exact (h r).mul_left _

def wash (u : RowZ) (s : ℂ) (z : ℍ) := ∑ r, shade u r * eisen r s z

lemma wash_calm (u : RowZ) : Calm (wash u) :=
  Calm.sum (fun r => (Calm.const _).mul (eisen_calm r)) _

lemma wash_sum (u : RowZ) (hs : s ∈ high) (z : ℍ) :
    HasSum (fun v => dot u v * K v s z) (2 * wash u s z) :=
  blend_sum (w := id) (fun r => eisen_sum r hs z) _

lemma wash_move (g : GroupZ) (u : RowZ) (hs : s ∈ sound) (z : ℍ) :
    wash u s (g • z) = wash (move g u) s z * factor g z := by
  refine roll _ _ ((wash_calm _).analytic _) (((wash_calm _).mul
    (Calm.const (factor g z))).analytic _) (fun t ht => ?_) hs
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← mul_assoc]
  refine (wash_sum _ ht _).unique ((((move g).hasSum_iff.mpr (wash_sum _ ht _)).mul_right _).congr_fun
    (fun v => ?_))
  rw [Function.comp_apply,K_move,dot_move,mul_assoc]

/-! ## Level 32 -/

abbrev Low := {u : RowZ // 32 ∣ u 0}

def rake : RowZ ≃ Low where
  toFun u := ⟨![32 * u 0,u 1],u 0,rfl⟩
  invFun v := ![v.val 0 / 32,v.val 1]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv v := Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨Int.mul_ediv_cancel' v.property,rfl⟩))

abbrev stretch := nbr (p := 32) none

lemma coe_stretch (z : ℍ) : (stretch z : ℂ) = 32 * z := by rw [nbr_none]; norm_num

def north (r : Color) (s : ℂ) (z : ℍ) : ℂ :=
  (32:ℂ)^(-s) * eisen (tint r) s (stretch z)

lemma north_calm (r : Color) : Calm (north r) := by
  have h : Calm (fun s _ => (32:ℂ)^(-s)) := by
    refine ⟨⟨fun _ => continuous_const, (Poly.const _ (32:ℝ)).of_le' (fun q => ?_)⟩, ?_⟩
    · rw [abs_norm, ← Complex.ofReal_ofNat,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
      apply Real.rpow_le_self_of_one_le (by norm_num)
      linarith [q.1.property.1]
    · intro z s _
      simp only [Complex.cpow_def_of_ne_zero (by norm_num : (32:ℂ) ≠ 0)]
      exact (analyticAt_const.mul analyticAt_id.neg).cexp
  exact h.mul ((eisen_calm _).whirl _)

lemma north_period (r : Color) (hs : s ∈ sound) : Period (7/32) (north r s) := by
  intro z
  have e : stretch ((7/32 : ℝ) +ᵥ z) = (7:ℝ) +ᵥ stretch z := by
    apply UpperHalfPlane.ext
    simp only [coe_stretch, coe_vadd]
    push_cast
    ring
  rw [north,north,e,eisen_seven _ hs]

lemma north_sum (r : Color) (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Low => shade u.val r * K u.val s z) (2 * north r s z) := by
  rw [north,mul_left_comm]
  apply rake.hasSum_iff.mp
  refine ((eisen_sum _ hs _).mul_left _).congr_fun (fun u => ?_)
  rw [Function.comp_apply, shade_level u _ (by rfl) (by rfl),
    K_level u _ (by rfl) (by rfl) s z _ (coe_stretch z), mul_left_comm]

end Series

section TiltK

private lemma gap (u : RowZ) (z : ℍ) :
    conj (den u z) = den u z - (u 0 * (2 * Complex.I)) * z.im := by
  simp only [den,map_add,map_mul,map_intCast]
  have h := Complex.sub_conj z
  rw [coe_im,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  linear_combination -(u 0:ℂ) * h

private lemma den_writes (u : RowZ) (z : ℍ) : Writes (den u) z (u 0 * (2 * Complex.I)) 0 :=
  (((Writes.coe z).const_mul (u 0)).add (Writes.const _ z)).adjust (add_zero _) (by simp)

private lemma pitch_eq (u : RowZ) :
    (fun z => (pitch u z : ℂ)) =
      fun z => Complex.log z.im - Complex.log (den u z * conj (den u z)) := by
  funext z
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq, ← Complex.ofReal_log z.im_pos.le,
    ← Complex.ofReal_log (sq_nonneg _), Real.log_pow, pitch]
  rw [Complex.ofReal_sub,Nat.cast_ofNat]

private lemma pitch_writes {u : RowZ} (hu : u ≠ 0) (z : ℍ) :
    Writes (fun x => (pitch u x : ℂ)) z
      (conj (den u z) / den u z / z.im) (den u z / conj (den u z) / z.im) := by
  have hd := den_ne z hu
  have ht : (z.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hl : den u z * conj (den u z) ∈ Complex.slitPlane := by
    rw [Complex.mul_conj]
    exact Complex.ofReal_mem_slitPlane.mpr (Complex.normSq_pos.mpr hd)
  have hi := (Writes.im z).post (Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr z.im_pos))
  have hw := ((den_writes u z).mul (den_writes u z).cnj).post (Complex.hasDerivAt_log hl)
  simp only [mul_one,map_zero,map_mul,map_intCast,map_ofNat,Complex.conj_I,mul_zero,zero_mul,
    zero_add,add_zero] at hi hw
  have hc : conj (den u z) ≠ 0 := by simpa using hd
  rw [pitch_eq]
  refine (hi.sub hw).adjust ?_ ?_ <;> field_simp <;> rw [gap] <;> ring

def wings (u : RowZ) (s : ℂ) (z : ℍ) : ℂ :=
  ((s+1) * (conj (den u z) / den u z) - 1) * K u s z / z.im

def shadowK (u : RowZ) (s : ℂ) (z : ℍ) : ℂ :=
  s * conj (K u (conj s) z) / z.im

lemma cast_t (z : ℍ) : (z.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'

lemma K_drawn (u : RowZ) (s : ℂ) : Drawn (K u s) (wings u s) (shadowK u s) := by
  by_cases hu : u = 0
  · unfold wings shadowK
    simpa only [hu,funext (fun z => K_zero (s := s) z),K_zero,
      map_zero, mul_zero,zero_div] using Drawn.const 0
  have hi := Complex.continuous_ofReal.comp continuous_im
  constructor
  · intro z
    have hd := den_ne z hu
    have hc : conj (den u z) ≠ 0 := by simpa using hd
    have ht := cast_t z
    apply ((((pitch_writes hu z).const_mul s).exp).div (den_writes u z) hd).adjust
    · dsimp only [wings,K]
      field_simp
      rw [gap]
      ring
    · dsimp only [shadowK,K]
      simp only [map_div₀,← Complex.exp_conj,map_mul,starRingEnd_self_apply, Complex.conj_ofReal]
      field_simp
      ring
  · exact (((continuous_const.mul ((Complex.continuous_conj.comp (den_cont u)).div
      (den_cont u) (fun z => den_ne z hu))).sub continuous_const).mul (K_cont u)).div hi cast_t
  · exact (continuous_const.mul (Complex.continuous_conj.comp (K_cont u))).div hi cast_t

private lemma K_window (u : RowZ) {s : ℂ} (hs : s ∈ high) (z : ℍ)
    {R : ℝ} (hR : U z ≤ R) :
    let b := 11 * R^48 * tax u
    ‖K u s z‖ ≤ b ∧ ‖wings u s z‖ ≤ b ∧ ‖shadowK u s z‖ ≤ b := by
  have hs9 := hs.2.le
  have hu := U_pos z
  have hr := (one_le_U z).trans hR
  have hm := tax_pos u
  have ht : ‖(z.im:ℂ)‖⁻¹ ≤ R := by
    rw [Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
    exact (inv_le_U z).trans hR
  dsimp only
  rw [show 11 * R^48 * tax u = 11 * (R^47 * tax u) * R by ring]
  have hK {t} (ht : t ∈ high) : ‖K u t z‖ ≤ R^47 * tax u :=
    (K_high u z ht).trans (by gcongr)
  refine ⟨(hK hs).trans ?_, ?_, ?_⟩
  · apply le_trans _ (le_mul_of_one_le_right (by positivity) hr)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [wings, norm_div, norm_mul, div_eq_mul_inv]
    gcongr
    · apply (norm_sub_le ..).trans
      rw [norm_mul,norm_div,Complex.norm_conj,norm_one]
      apply le_trans (add_le_add_left
        (mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)) 1)
      linarith [norm_add_le s 1,norm_one (α := ℂ)]
    · exact hK hs
  · rw [shadowK, norm_div,norm_mul,Complex.norm_conj, div_eq_mul_inv]
    gcongr
    · exact hs9.trans (by norm_num)
    · exact hK (high_conj hs)

def fieldSum {ι : Type*} (w : ι → RowZ) (r : Color) (s : ℂ) (z : ℍ) : ℂ :=
  ∑' i, shade (w i) r * K (w i) s z

lemma field_draws {ι : Type*} {w : ι → RowZ} (hw : Function.Injective w)
    (r : Color) {s : ℂ} (hs : s ∈ high) :
    Draws (fieldSum w r s)
      (fun z => ∑' i, shade (w i) r * shadowK (w i) s z) := by
  refine (Drawn.tsum (fun i => (K_drawn (w i) s).const_mul (shade (w i) r)) ?_).draws
  intro z
  obtain ⟨R,hR⟩ := exists_gt (U z)
  refine ⟨_, U_cont.continuousAt.preimage_mem_nhds (gt_mem_nhds hR), _,
    (sum_tax.comp_injective hw).mul_left (11 * R^48), fun i x hx => ?_⟩
  obtain ⟨a,b,c⟩ := K_window (w i) hs x (le_of_lt hx)
  have h (y : ℂ) : ‖shade (w i) r * y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (shade_bound ..)
  exact ⟨(h _).trans a,(h _).trans b,(h _).trans c⟩

lemma north_sum_conj (r : Color) {s : ℂ} (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Low => shade u.val r * conj (K u.val (conj s) z)) (2 * conj (north r (conj s) z)) := by
  have h := (north_sum r (high_conj hs) z).map (conj) Complex.continuous_conj
  simpa [Function.comp_def,shade_real,map_ofNat] using h

lemma north_draws (r : Color) {s : ℂ} (hs : s ∈ high) :
    Draws (north r s) (fun z => s * conj (north r (conj s) z) / z.im) := by
  let w : Low → RowZ := Subtype.val
  have e : north r s = fun z => 2⁻¹ * fieldSum w r s z := by
    funext z
    rw [fieldSum,(north_sum r hs z).tsum_eq, inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [e]
  refine ((field_draws Subtype.val_injective r hs).const_mul _).adjust (fun z => ?_)
  have t : HasSum (fun u : Low => shade u.val r * shadowK u.val s z)
      (s / z.im * (2 * conj (north r (conj s) z))) := by
    refine ((north_sum_conj r hs z).mul_left _).congr_fun (fun u => ?_)
    rw [shadowK]
    ring
  rw [t.tsum_eq]
  ring

end TiltK

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
