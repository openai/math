module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Construction of temporal filters

Existence by Fourier inversion of a cutoff. A saturation argument
lets us choose the scale where support is not just bounded in
price but contained in a literal interval. For the testing
criterion on a circle we unfold, so tests can also be used on the
line.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.LowPass

set_option autoImplicit false

public section
noncomputable section
section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

/-! ## A unit cutoff -/

def tent (x : K) : K :=
  K.smoothTransition (1-x) * K.smoothTransition (1+x)

lemma tent_even (x : K) : tent (-x) = tent x := by
  rw [tent,tent,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]

lemma tent_lifts : Lifts tent :=
  ((LiftsOn.const 1).sub .id).smoothTransition.mul
    ((LiftsOn.const 1).add .id).smoothTransition

lemma tent_one {x : K} (h : High 0 x) : tent x = 1 := by
  unfold tent
  rw [K.smoothTransition.one_of_small,K.smoothTransition.one_of_small,mul_one]
  · simpa using h.neg
  · simpa using h

lemma tent_support (x : K) (h : tent x ≠ 0) : |x| ≤ 1 := by
  refine abs_le.mpr ⟨not_lt.mp (fun ho => h ?_), not_lt.mp (fun ho => h ?_)⟩
  · rw [tent,K.smoothTransition.zero_of_nonpos (show 1+x ≤ 0 by linarith),mul_zero]
  · rw [tent,K.smoothTransition.zero_of_nonpos (show 1-x ≤ 0 by linarith),zero_mul]

lemma tent_nonneg (x : K) : 0 ≤ tent x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

lemma tent_price (x : K) : Price 0 (tent x) := by
  unfold tent; zprice [Price.smoothTransition (1-x),Price.smoothTransition (1+x)]

lemma tent_hol [ElemTheory] : TimeHol 0 tent := by
  intro x
  refine ((hol_smoothTransition (1-x)).comp ((Hol.const 1).sub .id) ?_).mul
    ((hol_smoothTransition (1+x)).comp ((Hol.const 1).add .id) ?_)
  · intro y h
    change High _ (_ - _); rw [sub_sub_sub_cancel_left,← neg_sub]
    exact (show High _ _ from h).neg
  · intro y h
    change High _ (_ - _); rw [add_sub_add_left_eq_sub]; exact h

/-! ## Bounding detectable sets -/

private lemma radius [IntegrationTheory] {S : K → Prop} (h : DetectOn Set.univ S)
    (p : ∀ x, S x → Price 0 x) :
    ∃ r, 1 ≤ r ∧ Price 0 r ∧ ∀ x, S x → |x| ≤ r := by
  classical
  have c := (boxZ 1 (mon (-1))).compact_set
  rw [boxZ_set_k,Set.uIcc_of_le (show 1 ≤ mon (-1) by
    rw [← mon_zero]; exact mon_strictAnti.antitone (by norm_num))] at c
  let I := {q : ℚ // (q : ℝ) < 0}
  let m (q : I) := (q.val : ℝ)
  let e : I := ⟨-1, by norm_num⟩
  refine (fun ⟨r,hr,b⟩ => ?_) (c.countable_inter
    (P := fun q r => Price (m q) r ∧ ¬ ∃ x, S x ∧ r < |x|) ?_ ?_)
  · intro i
    simp only [not_and_or,not_not]
    refine (DetectOn.not_priceK .id _).or
      (DetectOn.exists_cart (P := fun z => S z.2 ∧ z.1 < |z.2|) ?_)
    exact (h.comp (.snd .id) (fun _ _ => trivial)).and
      (DetectOn.lt (.fst .id) (.abs (.snd .id)))
  · intro F
    obtain ⟨a,_,ge⟩ := (insert e F).exists_max_image m (Finset.insert_nonempty ..)
    have lo : -1 ≤ m a := (show m e = -1 by norm_num [m,e]) ▸ ge e (by simp)
    have neg : m a < 0 := a.2
    refine ⟨mon (m a),⟨?_,mon_strictAnti.antitone lo⟩,?_⟩
    · rw [← mon_zero]
      exact mon_strictAnti.antitone neg.le
    · intro i hi
      refine ⟨(Price.mon _).mono (ge i (by simp [hi])), ?_⟩
      rintro ⟨x,hx,lt⟩
      zprice +sign [lt,mon_pos (m a),p x hx,neg]
  · refine ⟨r,hr.1,Price.close (fun q hq => ?_), fun x hx =>
      not_lt.mp (fun bad => (b e).2 ⟨x,hx,bad⟩)⟩
    obtain ⟨a,l,u⟩ := exists_rat_btwn hq
    exact (b ⟨a,u⟩).1.mono l.le

section
variable [IntegrationTheory] {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

omit [IntegrationTheory] in
lemma dim : Nat.card (Cart.Index K) = 1 := by
  change Nat.card Unit = 1; simp

lemma scale (c a b : K) {f : K → A} (hf : Lifts f) :
    c • (∫ᶻ x in a..b, f (c*x)) = integralZ (boxZ (c*a) (c*b)) f := by
  simpa only [dim,pow_one,smul_eq_mul] using
    boxZ_scale (a := a) (b := b) (c := c) (hf.restrict _)

lemma vol_eq {f : K → A} (hf : Lifts f) {r} (hr : 0 ≤ r)
    (h : ∀ x, f x ≠ 0 → |x| ≤ r) :
    integralZ volumeZ f = integralZ (boxZ (-r) r) f := by
  have e : -r ≤ r := by linarith
  refine volumeZ_eq_boxZ hf (fun _ => e) ?_
  rw [boxZ_set_k,Set.uIcc_of_le e]; exact fun x hx => abs_le.mp (h x hx)

end

/-! ## Kernel and moments -/

section

def hat (x : K) : KC := tent x

def beam : K → KC := fourierZ hat

def beamR (x : K) : K := fourierScale K * (beam x).re

variable [ElemTheory]

lemma hat_band : PhaseBand 0 0 hat where
  lifts := tent_lifts.ofK
  support x hx := by
    have h := tent_support x (by intro w; exact hx (by rw [hat,w]; simp))
    zprice +sign [h]
  hol x _ hf hm := (tent_hol x hf hm).ofK

variable [FourierTheory]

lemma beam_band : PhaseBand 0 0 beam := hat_band.fourierZ

lemma beam_fourier (x) (hx : High 0 x) : fourierZ beam x = 1 := by
  rw [beam,(show SoftZ hat from ⟨_,hat_band⟩).fourierZ_fourierZ,hat,tent_one hx.neg]
  simp

lemma beam_even (x) : beam (-x) = beam x := by
  rw [beam,← fourierZ_reflect hat_band.lifts hat_band.boundSupportZ]
  simp only [hat,tent_even]; rfl

lemma beam_price (x) : Price 0 (beam x) := by
  simpa only [beam,neg_zero,mul_zero,zero_add] using price_fourierZ hat_band.lifts hat_band.support
    (fun y => (tent_price y).ofK) x

lemma beam_weight (n : ℕ) :
    ∀ x, High 0 x → fourierZ (fun y => y^n • beam y) x = if n = 0 then 1 else 0 := by
  induction n with
  | zero => simpa using beam_fourier
  | succ n ih =>
    let f (y : K) := y^n • beam y
    have l : Lifts f := (LiftsOn.id.pow n).smul beam_band.lifts
    have s : BoundSupportZ f := ⟨_,fun y hy =>
      beam_band.support y (by intro w; exact hy (by simp [f,w]))⟩
    intro x hx
    have d := (hasDifZ_fourierZ l s x 1).congr
      (g := fun _ => if n = 0 then 1 else 0)
      (Filter.mem_of_superset
        (mem_nhdsZ.mpr ((WideZ.disc 0 0).near (by simpa [disc] using hx)))
        (fun y hy => ih y (by simpa [disc] using hy)))
    have h := d.difZ.symm.trans (HasDifZ.const _).difZ
    have e y : (-(KC.I * KC.ofK (pairZ y 1))) • f y =
        (-KC.I) • (y ^ (n+1) • beam y) := by
      rw [pairZ_k,mul_one,← neg_mul,mul_smul,pow_succ',mul_smul,KC.smul_def y]
      rfl
    simp only [e,fourierZ_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr KC.I_ne_zero)

lemma beamR_moment (n : ℕ) :
    (∫ᶻ y, beamR y * y ^ n) = if n = 0 then 1 else 0 := by
  have h := beam_weight n 0 .zero
  rw [fourierZ_zero_index, ← integralZ_smul] at h
  have e := congrArg KC.reₗ h
  rw [map_integralZ] at e
  simpa [beamR,mul_comm,mul_left_comm,mul_assoc,apply_ite] using e

lemma beamR_band : PhaseBand 0 0 beamR where
  lifts := (LiftsOn.const _).mul beam_band.lifts.re
  support x hx := beam_band.support x (by intro h; exact hx (by simp [beamR,h]))
  hol x _ hf hm := (Arc.const _).mul (beam_band.hol x hf hm).re

lemma beamR_price (x) : Price 0 (beamR x) := by
  unfold beamR
  zprice [ExactPrice.fourierScale K,(beam_price x).re]

theorem gasket_spec [IntegrationTheory] : IsGasket gasket := by
  apply Classical.epsilon_spec
  obtain ⟨r,lo,pr,Supp⟩ := radius (DetectOn.neK beamR_band.lifts (.const 0))
    (by simpa using beamR_band.support)
  have pos : 0 < r := by linarith
  let g (x : K) := r * beamR (r*x)
  have moment (n : ℕ) : (∫ᶻ x in -1..1, g x * x^n) = if n = 0 then 1 else 0 := by
    let f (y : K) := beamR y * y^n
    have l : Lifts f := beamR_band.lifts.mul (LiftsOn.id.pow n)
    apply mul_left_cancel₀ (pow_ne_zero n pos.ne')
    have e : r^n * (if n = 0 then 1 else 0 : K) = integralZ volumeZ f := by
      dsimp only [f]; rw [beamR_moment]; split
      · subst n; simp
      · simp
    rw [e, vol_eq l pos.le (fun y hy => Supp y
      (fun h => hy (by simp [f,h])))]
    have s := scale r (-1) 1 l
    rw [mul_neg,mul_one] at s
    rw [← s, ← integralZ_smul, ← integralZ_const_mul]
    apply integralZ_congr
    intro x _
    simp only [f,g,mul_pow,smul_eq_mul]
    ring
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, by simpa using moment 0, fun n => moment (n+1)⟩
  · exact (LiftsOn.const r).mul (beamR_band.lifts.comp ((LiftsOn.const r).mul .id)
      (fun _ _ => trivial))
  · intro x
    refine (Hol.const _).mul ((beamR_band.hol (r*x)).comp ((Hol.const r).mul .id) ?_)
    intro y hy
    change High _ (r*y - _)
    rw [← mul_sub]; zprice [pr,show High _ _ from hy]
  · intro x; dsimp only [g]; zprice [pr,beamR_price (r*x)]
  · intro x hx
    have h := Supp (r*x) (fun h => hx (by simp [g,h]))
    rw [abs_mul,abs_of_pos pos] at h
    exact le_of_mul_le_mul_left (by simpa using h) pos
  · intro x; simp only [g,mul_neg,beamR,beam_even]

end

/-! ## Core convolution -/

def weight (q : ℝ) (t u : K) : K := (mon q)⁻¹ * gasket ((t-u)/mon q)

namespace Core
variable (H : IsGasket gasket)
include H

lemma comm (q : ℝ) (t u : K) : weight q t u = weight q u t := by
  rw [weight,weight,← neg_sub u,neg_div,H.even]

lemma lifts (q) : Lifts (Function.uncurry (weight q)) := by
  unfold Function.uncurry weight
  simp only [div_eq_mul_inv]
  exact (LiftsOn.const _).mul
    (H.lifts.comp ((LiftsOn.id.fst.sub LiftsOn.id.snd).mul (.const _)) (fun _ _ => trivial))

lemma price {q t u} (h : weight q t u ≠ 0) : Price q (t-u) := by
  have e := H.support _ (right_ne_zero_of_mul (show _ * _ ≠ 0 from h))
  zprice +sign [e]

lemma hol (q t) : TimeHol q (weight q t) := by
  intro u
  unfold weight
  simp only [div_eq_mul_inv]
  refine (Hol.const _).mul ((H.hol ((t-u)*(mon q)⁻¹)).comp
    (((Hol.const _).sub .id).mul (.const _)) ?_)
  intro x hx
  change High _ (_ - _)
  rw [← sub_mul,sub_sub_sub_cancel_left,← neg_sub x]
  zprice [show High _ _ from hx]

lemma integrable [IntegrationTheory] (q t) : IntegrableZ (weight q t) volumeZ := by
  obtain ⟨p,hp⟩ := exists_price t
  refine integrableZ_volumeZ.mpr ⟨(lifts H q).comp (.pair (.const t) .id) (fun _ _ => trivial),
    min p q, fun u h => ?_⟩
  zprice [hp,price H h]

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {f : K → A}
variable [IntegrationTheory]

omit H [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
lemma integ_affine {c : K} (hc : c ≠ 0) (t) (hf : IntegrableZ f volumeZ) :
    IntegrableZ (fun x => f (c*x+t)) volumeZ := by
  obtain ⟨l,p,s⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨q,g⟩ := exists_price t
  obtain ⟨r,h⟩ := exists_price c⁻¹
  refine integrableZ_volumeZ.mpr ⟨l.comp (((LiftsOn.const c).mul .id).add (.const t))
    (fun _ _ => trivial), r + min p q, fun _ hx => ?_⟩
  zprice [hc,h,g,s _ hx]

omit H in
lemma vol_scale {c : K} (hc : c ≠ 0) (hf : IntegrableZ f volumeZ) :
    |c| • (∫ᶻ x, f (c*x)) = integralZ volumeZ f := by
  simpa only [dim,pow_one,smul_eq_mul] using volumeZ_scale hf hc

omit H in
lemma affine {c : K} (hc : c ≠ 0) (t) (hf : IntegrableZ f volumeZ) :
    |c| • (∫ᶻ x, f (c*x+t)) = integralZ volumeZ f :=
  (vol_scale (f := fun x => f (x+t)) hc
    (by simpa using integ_affine one_ne_zero t hf)).trans (volumeZ_translate t hf)

lemma kernel (q) (lf : Lifts f) (t) :
    LP q f t = ∫ᶻ u, weight q t u • f u := by
  have L : Lifts (fun u => gasket u • f (t-mon q * u)) :=
    H.lifts.smul (lf.comp ((LiftsOn.const t).sub ((LiftsOn.const (mon q)).mul .id))
      (fun _ _ => trivial))
  have m := mon_pos q
  rw [LP,← vol_eq L zero_le_one (fun u h => H.support u (fun e => h (by rw [e,zero_smul]))),
    ← affine (neg_ne_zero.mpr m.ne') t ((integrable H q t).smul_right lf),
    ← integralZ_smul,abs_neg,abs_of_pos m]
  apply integralZ_congr
  intro u _
  beta_reduce
  rw [weight,neg_mul,neg_add_eq_sub,sub_sub_cancel,mul_div_cancel_left₀ _ m.ne',
    ← mul_smul,mul_inv_cancel_left₀ m.ne']

lemma timeHol (q) (lf : Lifts f) : TimeHol q (LP q f) := by
  intro t
  rw [show LP q f = _ from funext (kernel H q lf)]
  refine hol_integralZ (fun u _ => ?_) (fun x _ => (integrable H q x).smul_right lf)
  simp only [comm H q _ u]
  exact (hol H q u t).smul (.const _)

omit [IntegrationTheory] [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
lemma reproduce (c : K) (b : ℕ → A) (n : ℕ) :
    (∫ᶻ u in -1..1, gasket u • ∑ i ∈ Finset.range (n+1), (c*u)^i • b i) = b 0 := by
  simp only [Finset.smul_sum, integralZ_sum]
  rw [Finset.sum_range_succ']
  have e i : (∫ᶻ u in -1..1, gasket u • (c*u)^(i+1) • b (i+1)) = 0 := by
    simp only [mul_comm c, mul_pow,mul_smul]
    simp only [← mul_smul (gasket _) (_ ^ (i+1)), integralZ_smul_const,
      H.moment,zero_smul]
  simp [e,integralZ_smul_const,H.integral]

lemma local_id [GenericTheory] [ArcTheory] {t p q}
    (lf : Lifts f) (hf : Hol f (kBall p t)) (lt : p < q) : LP q f t = f t := by
  let g z := f (t - mon p * z)
  let c := mon (q-p)
  have ge u : f (t - mon q * u) = g (c*u) := by
    dsimp only [g,c]; rw [← mul_assoc,← mon_add,add_sub_cancel]
  have a : Arc g := by
    refine hf ((Arc.const t).sub ((Arc.const (mon p)).mul .id)) ?_
    intro z hz
    change High _ ((t-_) - _)
    rw [sub_sub_cancel_left]
    zprice [show High 0 z from hz]
  obtain ⟨r,pr,lr⟩ := exists_between (sub_pos.mpr lt)
  obtain ⟨p',b⟩ := a.exists_price pr
  apply eq_of_price
  intro P
  obtain ⟨n,hn⟩ := exists_nat_gt ((P-p')/(q-p-r))
  have le : P ≤ 0 + (p' + ((n+1:ℕ):ℝ) * (q-p-r)) := by
    push_cast
    linarith only [(div_lt_iff₀ (sub_pos.mpr lr)).mp hn, lr]
  let F u := f (t-mon q*u) - ∑ i ∈ Finset.range (n+1), (c*u)^i • coeffZ g i
  have L : Lifts F :=
    (lf.comp ((LiftsOn.const _).sub ((.const _ : Lifts _).mul .id)) (fun _ _ => trivial)).sub
      (.sum (fun i _ => (((LiftsOn.const c).mul .id).pow i).smul (.const _)))
  have e : LP q f t - f t = ∫ᶻ u in -1..1, gasket u • F u := by
    simp only [F,smul_sub,integralZ_sub,reproduce H,coeffZ_zero,g,mul_zero,sub_zero]
    rfl
  rw [e]
  refine (price_integralZ_finite ?_ ((H.lifts.smul L).restrict _) ?_).mono le
  · rw [boxZ_mass_k]; zprice []
  · intro u hu
    rw [boxZ_set_k,Set.uIcc_of_le (by norm_num)] at hu
    have pu : Price 0 u := by zprice +sign [hu.1,hu.2]
    have cost : Price (p' + ((n+1:ℕ):ℝ) * (q-p-r)) (F u) := by
      unfold F
      rw [ge]
      exact a.price_sub_sum_range_of_bound pr b lr.le (by unfold c; zprice [pu]) _
    simpa only [zero_add] using (H.price u).smul cost

lemma fundamental (q) (lf : Lifts f) (t) :
    HasDifZ (lop q f) t 1 (f t - LP q f t) := by
  let P t := integralZ (boxZ 0 t) f
  have l : Lifts P := liftsOn_boxZ (f := fun _ => f) (.const _) .id
    (lf.comp (.snd .id) (fun _ _ => trivial))
  have d t : HasDifZ P t 1 (f t) := hasDifZ_primitive lf (Set.subset_univ _) .univ
  have shift t c : c • (∫ᶻ v in 0..1, f (t-c*v)) = P t - P (t-c) := by
    have s := scale (-c) 0 1 (lf.comp (LiftsOn.id.add (.const t)) (fun _ _ => trivial))
    simp only [mul_zero,mul_one,neg_mul,neg_add_eq_sub,neg_smul] at s
    rw [boxZ_translate (lf.restrict _),zero_add,neg_add_eq_sub] at s
    exact (neg_eq_iff_eq_neg.mp s).trans (by
      have e : P t + integralZ (boxZ t (t-c)) f = P (t-c) := boxZ_add_k (lf.restrict _)
      rw [← e]; abel)
  have form : lop q f = fun t => P t - LP q P t := by
    funext t
    simp only [lop,mul_smul (gasket _),shift,smul_sub,integralZ_sub,
      integralZ_smul_const,H.integral,one_smul]
    rfl
  rw [form]
  refine (d t).sub (hasDifZ_integralZ (μ := boxZ (-1) 1)
    (f := fun t u => gasket u • P (t-mon q*u))
    (g := fun t u => gasket u • f (t-mon q*u)) .univ ?_ ?_ ?_)
  · exact (H.lifts.comp (.snd .id) (fun _ _ => trivial)).smul
      (l.comp (.sub (.fst .id) ((LiftsOn.const _).mul (.snd .id))) (fun _ _ => trivial))
  · exact (H.lifts.comp (.snd .id) (fun _ _ => trivial)).smul
      (lf.comp (.sub (.fst .id) ((LiftsOn.const _).mul (.snd .id))) (fun _ _ => trivial))
  · intro x _ u _
    refine HasDifZ.const_smul ?_ _
    refine (d _).congr_line (Filter.Eventually.of_forall (fun v => ?_))
    rw [add_sub_right_comm]

end Core

omit [Zoom] in
theorem time [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [FourierTheory] :
    TimeTheory where
  isGasket := gasket_spec
  LP_kernel q _ l := Core.kernel gasket_spec q l
  timeHol_LP := Core.timeHol gasket_spec _
  LP_of_hol := Core.local_id gasket_spec
  hasDifZ_lop q _ l := Core.fundamental gasket_spec q l

/-! ## Testing for gaps -/

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {f : K → A} {φ : K → K}
variable [GenericTheory] [IntegrationTheory] [TimeTheory]

lemma adjoint_volume (q) (lf : Lifts f) (h : IntegrableZ φ volumeZ) :
    (∫ᶻ t, φ t • LP q f t) = ∫ᶻ t, LP q φ t • f t := by
  obtain ⟨l,p,s⟩ := integrableZ_volumeZ.mp h
  simp only [Core.kernel isGasket q lf, Core.kernel isGasket q l,
    ← integralZ_smul, ← integralZ_smul_const]
  rw [integralZ_swap]
  · refine integralZ_congr (fun t _ => integralZ_congr (fun u _ => ?_))
    rw [Core.comm isGasket q u t, smul_eq_mul, ← mul_smul, mul_comm (φ u)]
  · exact (l.comp (.fst .id) (fun _ _ => trivial)).smul
      (((Core.lifts isGasket q).restrict _).smul (lf.comp (.snd .id) (fun _ _ => trivial)))
  · change SupportZ _ (Set.univ ×ˢ Set.univ)
    rw [Set.univ_prod_univ]
    apply hasCompactSupportZ_iff_bound.mpr
    refine ⟨min p q, ?_⟩
    rintro ⟨t,u⟩ nz
    change φ t • weight q t u • f u ≠ 0 at nz
    have e := s t (fun h => nz (by rw [h,zero_smul]))
    have d := Core.price isGasket (q := q) (t := t) (u := u)
      (fun h => nz (by rw [h,zero_smul,smul_zero]))
    exact ⟨e.mono (min_le_left ..), by zprice [e,d]⟩

lemma test {l} (lf : Lifts f) :
    Gap l f ↔ ∀ q < l, ∀ φ, IntegrableZ φ volumeZ → TimeHol q φ →
      (∫ᶻ t, (φ t : K) • f t) = 0 := by
  constructor
  · intro g q lt φ i hol
    obtain ⟨r,lo,hi⟩ := exists_between lt
    rw [← hol.LP_id i.lifts lo,← adjoint_volume r lf i,g r hi]
    simp
  · intro h q lt
    funext t
    rw [Core.kernel isGasket q lf]
    exact h q lt _ (Core.integrable isGasket q t) (Core.hol isGasket q t)

end

/-! ## Periodic adjunction -/

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {f : K → A} {φ : K → K} {P : K}

section
variable [IntegrationTheory]

lemma period_base (lf : Lifts f) (h : Function.Periodic f P) (x) :
    integralZ (boxZ x (x+P)) f = integralZ (boxZ 0 P) f := by
  have e := boxZ_translate (a := 0) (b := x) (t := P) (lf.restrict _)
  rw [zero_add, show (fun x => f (x+P)) = f from funext h] at e
  have add b c := boxZ_add_k (a := 0) (b := b) (c := c) (lf.restrict _)
  have t := (add x (x+P)).trans (add P _).symm
  rw [← e,add_comm (integralZ (boxZ 0 P) f)] at t
  exact add_left_cancel t

lemma period_translate (lf : Lifts f) (h : Function.Periodic f P) (x) :
    (∫ᶻ t in 0..P, f (t+x)) = integralZ (boxZ 0 P) f := by
  rw [boxZ_translate (lf.restrict _), zero_add, add_comm P,period_base lf h]

variable [TimeTheory]

lemma LP_other (q) (lf : Lifts f) (t) :
    LP q f t = ∫ᶻ u in -1..1, gasket u • f (t + mon q*u) := by
  rw [← neg_neg t, ← congrFun (LP_reflect q lf) (-t)]
  simp only [LP, neg_sub', neg_neg,sub_neg_eq_add]

lemma adjoint_period [GenericTheory] (q)
    (lf : Lifts f) (pf : Function.Periodic f P)
    (l : Lifts φ) (h : Function.Periodic φ P) :
    (∫ᶻ t in 0..P, φ t • LP q f t) = ∫ᶻ t in 0..P, LP q φ t • f t := by
  simp only [LP_other q l]
  simp only [LP, ← integralZ_smul, ← integralZ_smul_const]
  rw [integralZ_swap_finite]
  · refine Eq.trans ?_ (integralZ_swap_finite ?_).symm
    · apply integralZ_congr
      intro u _
      beta_reduce
      rw [← period_translate _ _ (mon q*u)]
      · apply integralZ_congr
        intro t _
        beta_reduce
        rw [add_sub_cancel_right,smul_eq_mul, ← mul_smul, mul_comm (φ _)]
      · exact l.smul ((LiftsOn.const _).smul (.post (.sub .id (.const _)) lf))
      · intro t
        beta_reduce
        rw [h, add_sub_right_comm, pf]
    · exact ((LiftsOn.post (.snd .id) isGasket.lifts).smul
        (.post (.add (.fst .id) (.mul (.const _) (.snd .id))) l)).smul
        (.post (.fst .id) lf)
  · exact (LiftsOn.post (.fst .id) l).smul ((LiftsOn.post (.snd .id) isGasket.lifts).smul
      (.post (.sub (.fst .id) (.mul (.const _) (.snd .id))) lf))

end

/-! ## Unfolding compact tests -/

@[expose] def coils (P : K) (g : K → A) (x) :=
  ∫ᶻ j, g (x+P*j) ∂gridZ

section
variable [IntegrationTheory] (hp : 0 < P)
include hp

omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
lemma integ_coils (i : IntegrableZ f volumeZ) (x) :
    IntegrableZ (fun j => f (x+P*j)) gridZ := by
  simp_rw [add_comm x]
  obtain ⟨l,p,s⟩ := integrableZ_volumeZ.mp (Core.integ_affine hp.ne' x i)
  exact integrableZ_gridZ.mpr ⟨l.restrict _,p,fun x _ => s x⟩

omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
lemma integ_scale (i : IntegrableZ f volumeZ) :
    IntegrableZ (fun x => f (P*x)) volumeZ := by
  simpa only [add_zero] using Core.integ_affine hp.ne' 0 i

lemma coils_per (i : IntegrableZ f volumeZ) (x j) (hj : IntK j) :
    coils P f (x+P*j) = coils P f x := by
  unfold coils
  exact Eq.trans (integralZ_congr (fun k _ => congrArg f (by ring)))
    (gridZ_translate (integ_coils hp i x) (cartInt_k.mpr hj))

lemma coils_lifts (i : IntegrableZ f volumeZ) : Lifts (coils P f) := by
  have l := lifts_gridZ_periodize (integ_scale hp i)
  unfold coils Lifts
  simpa only [mul_add,mul_inv_cancel_left₀ hp.ne'] using
    LiftsOn.post ((LiftsOn.const P⁻¹).mul LiftsOn.id) l

lemma coils_unfold (i : IntegrableZ f volumeZ) :
    (∫ᶻ x in 0..P, coils P f x) = integralZ volumeZ f := by
  rw [← Core.vol_scale hp.ne' i,volumeZ_tile (integ_scale hp i),abs_of_pos hp]
  have e := scale P 0 1 (coils_lifts hp i)
  rw [mul_zero,mul_one] at e
  rw [← e]
  simp only [coils,mul_add]
  rfl

lemma coils_test (i : IntegrableZ φ volumeZ)
    (lf : Lifts f) (pf : ∀ x j, IntK j → f (x+P*j) = f x) :
    (∫ᶻ x in 0..P, coils P φ x • f x) = ∫ᶻ x, φ x • f x := by
  rw [← coils_unfold hp (i.smul_right lf)]
  simp only [coils,← integralZ_smul_const]
  refine integralZ_congr (fun x _ => integralZ_congr (fun j hj => ?_))
  rw [pf x j (cartInt_k.mp hj)]

lemma coils_hol (i : IntegrableZ f volumeZ) (x q)
    (h : ∀ j, IntK j → Hol f (kBall q (x+P*j))) :
    Hol (coils P f) (kBall q x) := by
  unfold coils
  refine hol_integralZ (fun j hj => ?_) (fun _ _ => integ_coils hp i _)
  refine (h j (cartInt_k.mp hj)).comp (Hol.id.add (.const _)) ?_
  intro y hy
  change High _ (_ - _)
  rwa [add_sub_add_right_eq_sub]

end

/-! ## Support-sensitive criterion -/

variable [GenericTheory] [IntegrationTheory] [TimeTheory] {a l h : ℝ} {E : Set K}

open Classical in
def Silent (P : K) (a l h : ℝ) (E : Set K) (f : K → A) : Prop :=
  ∀ r, a < r → r < l → ∀ φ : K → K, Lifts φ →
    (∀ t j, IntK j → φ (t + P*j) = φ t) →
    (∀ t, Hol φ (kBall (if t ∈ E then r else h) t)) →
    (∫ᶻ t in 0..P, φ t • f t) = 0

lemma silent (lf : Lifts f) (pf : ∀ x j, IntK j → f (x+P*j) = f x)
    (gap : Gap l f) (supp : ∀ x, x ∉ E → f x = 0) : Silent P a l h E f := by
  intro r _ hi ψ lψ per hol
  obtain ⟨q,rq,ql⟩ := exists_between hi
  have adj := adjoint_period (P := P) q lf (fun x => by simpa using pf x 1 .one)
    lψ (fun x => by simpa using per x 1 .one)
  rw [gap _ ql] at adj
  simp only [Pi.zero_apply,smul_zero,integralZ_zero] at adj
  rw [adj]
  refine integralZ_congr (fun x _ => ?_)
  by_cases hx : x ∈ E
  · specialize hol x
    rw [ite_eq_left hx] at hol
    rw [LP_of_hol lψ hol rq]
  · rw [supp x hx,smul_zero,smul_zero]

namespace Silent

variable (w : Silent P a l h E f) (hp : 0 < P) (lo : a < l) (hi : l ≤ h)
  (per : ∀ x j, IntK j → x ∈ E → x+P*j ∈ E)
  (lf : Lifts f) (pf : ∀ x j, IntK j → f (x+P*j) = f x)
include w hp lo hi per lf pf

omit [GenericTheory] [TimeTheory] hi in
lemma probe {q} (lt : q < l) (i : IntegrableZ φ volumeZ) (hol : TimeHol h φ)
    (onE : ∀ x ∈ E, Hol φ (kBall q x)) :
    (∫ᶻ x, φ x • f x) = 0 := by
  rw [← coils_test hp i lf pf]
  obtain ⟨r,m,rl⟩ := exists_between (max_lt lo lt)
  refine w r ((max_lt_iff.mp m).1) rl _ (coils_lifts hp i) (coils_per hp i) (fun x =>
    coils_hol hp i _ _ (fun j hj => ?_))
  split
  · exact (onE _ (per x j hj ‹_›)).mono (kBall_anti ((max_lt_iff.mp m).2).le)
  · exact hol _

lemma gap : Gap l f :=
  (test lf).mpr fun _ lt _ i hol =>
    probe w hp lo per lf pf lt i (hol.mono (lt.le.trans hi)) (fun _ _ => hol _)

omit [GenericTheory] [TimeTheory] in
lemma support [ElemTheory] (stable : ∀ y z, High a (z-y) → y ∈ E → z ∈ E)
    (hf : TimeHol h f) (x) (hx : x ∉ E) : f x = 0 := by
  apply Cart.coord.injective
  rw [map_zero]
  funext i
  let u t := Cart.coord (f t) i
  change u x = 0
  by_contra bad
  have lu : Lifts u := lf.coord.apply i
  let ψ t := tent (mon (-h) * (t-x)) * u t
  have nz {t} (ne : ψ t ≠ 0) : Price h (t-x) := by
    have b := tent_support _ (left_ne_zero_of_mul (show _ * _ ≠ 0 from ne))
    zprice +sign [b]
  have int : IntegrableZ ψ volumeZ := by
    obtain ⟨p,b⟩ := exists_price x
    refine integrableZ_volumeZ.mpr ⟨(LiftsOn.post
      (.mul (.const _) (.sub .id (.const x))) tent_lifts).mul lu, min p h, ?_⟩
    intro t ht
    zprice [b,nz ht]
  have z : (∫ᶻ t, ψ t • f t) = 0 := by
    apply probe w hp lo per lf pf lo int
    · refine TimeHol.mul ?_ (TimeHol.coord_iff.mp hf i)
      simpa only [zero_add,neg_neg,sub_eq_add_neg] using (tent_hol.rebase (-h)).shift (-x)
    · intro y hy
      refine (Hol.const 0).congr (fun t ht => Eq.symm (of_not_not (fun ne => hx ?_)))
      refine stable y x ?_ hy
      rw [← sub_sub_sub_cancel_left _ _ t]
      zprice [show High _ _ from ht,nz ne,lo,hi]
  have pos : 0 < ∫ᶻ t, ψ t * u t := by
    apply volumeZ_pos (x := x) (int.smul_right lu)
    · intro y
      dsimp only [ψ]; rw [smul_eq_mul,mul_assoc]
      exact mul_nonneg (tent_nonneg _) (mul_self_nonneg _)
    · dsimp only [ψ]
      rw [sub_self,mul_zero,tent_one .zero,one_mul]
      exact mul_self_pos.mpr bad
  have w' := congrArg (fun z => Cart.coord z i) z
  simp only [Cart.coord_integralZ,map_smul,map_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at w'
  exact pos.ne' w'

end Silent

end
section

open ZoomCalc

theorem tests [GenericTheory] [IntegrationTheory] [ElemTheory] [TimeTheory] :
    TimeTestTheory where
  test_iff := test
  test_per_iff hp _ lo hi pe st lf pf hf :=
    ⟨fun w => ⟨Silent.gap w hp lo hi pe lf pf,
      Silent.support w hp lo hi pe lf pf st hf⟩, fun h => silent lf pf h.1 h.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.LowPass.time
  SmoothBranching.ADS.Screen.Pulse.LowPass.tests

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.LowPass
