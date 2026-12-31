module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import Mathlib.LinearAlgebra.Vandermonde
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Dipoles for probing the equator

In atlas (null-pair) coordinates, we use pure fiber sources, null
squares at leading order. We make dipoles with two close scalar bumps.
They have zero total mass and their log potential on the equator has
a simple pole model, at a price adequate to invert any finite Vandermonde.

ADS. These are our trial sources in the disk,
before the conservation adjustment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise
open ZoomCalc Ell Ell.Mer Soft

variable [Request] [Design] [Block]

def eqt (r : K) : KV 2 := vec2 r 0

def abscissa (p t : K) := p + DZ * t

lemma eqt_sub (r t) : eqt (r-t) = eqt r - eqt t := by
  ext i; fin_cases i <;> simp [eqt]

lemma eqt_price {r p} (h : Price p r) : Price p (eqt r) :=
  price_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨h,.zero⟩)

lemma eqt_low {r p} (h : Low p r) : Low p (eqt r) :=
  fun g => h (g.apply 0)

/-! ## Making the bumps -/
namespace Dip

private def saw (x : K) : K :=
  K.smoothTransition (2 + x) * K.smoothTransition (2 - x)

private def mask (x : KV 2) := saw (x 0) * saw (x 1)

private def bulk : K := ∫ᶻ x, mask x

abbrev bill : ℝ := 0.000005 * hVal
abbrev scale : ℝ := DVal + 2 * bill

private lemma saw_price {x} (h : saw x ≠ 0) : Price 0 x := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  have a : 0 < 2+x := lt_of_not_ge (fun f => ha (K.smoothTransition.zero_of_nonpos f))
  have b : 0 < 2-x := lt_of_not_ge (fun f => hb (K.smoothTransition.zero_of_nonpos f))
  zprice +sign [show -2 < x by linarith only [a], sub_pos.mp b]

private lemma saw_one {x : K} (h : x ∈ Set.Icc 0 1) : saw x = 1 := by
  rcases h with ⟨l,u⟩
  rw [saw, K.smoothTransition.one_of_one_le (by linarith only [l]),
    K.smoothTransition.one_of_one_le (by linarith only [u]), one_mul]

private lemma mask_support {x} (h : mask x ≠ 0) : Price 0 x := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  rw [price_pi_iff]
  exact Fin.forall_fin_two.mpr ⟨saw_price a, saw_price b⟩

private lemma mask_swap (x) : mask (swap x) = mask x := by
  simp only [mask, swap, vec2_zero, vec2_one, saw, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [mul_comm (K.smoothTransition (2 - x 1))]

private lemma mask_price (x) : Price 0 (mask x) :=
  (Price.smoothTransition _ |>.mul (.smoothTransition _)
    |>.mul ((Price.smoothTransition _).mul (.smoothTransition _))).mono (by norm_num)

private lemma mask_lifts : Lifts mask :=
  have s (i : Fin 2) := LiftsOn.id (A := KV 2) (U := Set.univ) |>.apply i
  have a (i : Fin 2) : LiftsOn (fun x : KV 2 => saw (x i)) Set.univ :=
    .mul (.smoothTransition (.add (.const _) (s i)))
      (.smoothTransition (.sub (.const _) (s i)))
  (a 0).mul (a 1)

private lemma mask_hol [ElemTheory] (x) : Hol mask (disc 0 x) := by
  have a (i) : Hol (fun y => saw (y i)) (disc 0 x) := by
    have g : Hol (fun y => y i) (disc 0 x) := Hol.id.apply _
    refine ((hol_smoothTransition (2+x i)).comp (.add (.const 2) g) ?_).mul
      ((hol_smoothTransition (2-x i)).comp (.sub (.const 2) g) ?_)
    · intro y hy
      change High _ (2 + _ - _)
      rw [add_sub_add_left_eq_sub]
      exact (show High _ _ from hy).apply i
    · intro y hy
      change High _ (2 - _ - _)
      rw [sub_sub_sub_cancel_left]
      rw [← neg_sub]
      exact ((show High _ _ from hy).apply i).neg
  exact (a _).mul (a _)

section
variable [IntegrationTheory]

private lemma mask_int : IntegrableZ mask volumeZ :=
  integrableZ_volumeZ.mpr ⟨mask_lifts, _, fun _ => mask_support⟩

private lemma period {x : KV 2} (hx : x ∈ unitZ.set) :
    1 ≤ ∫ᶻ z, mask (x+z) ∂gridZ := by
  have nz (t : K) : 0 ≤ saw t :=
    mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)
  have a (i : Fin 2) : x i ∈ Set.Icc 0 1 := mem_unitZ_set.mp hx ⟨i,()⟩
  have e : mask x = 1 := by rw [mask, saw_one (a 0), saw_one (a 1), one_mul]
  have px := mask_support (e.trans_ne one_ne_zero)
  have int : IntegrableZ (fun z => mask (x+z)) gridZ := by
    refine integrableZ_gridZ.mpr
      ⟨mask_lifts.comp (.add (.const x) .id) (fun _ _ => Set.mem_univ _), 0, fun z _ h => ?_⟩
    zprice [mask_support h, px]
  exact le_trans (by rw [add_zero,e])
    (le_gridZ int (fun _ _ => mul_nonneg (nz _) (nz _)) CartInt.zero)

variable [GenericAPI.BoundTheory]

private lemma bulk_low : Low 0 bulk := by
  have h := integralZ_mono_finite (by rw [unitZ_mass]; exact zero_le_one) (.const 1)
    ((lifts_gridZ_periodize mask_int).mono (Set.subset_univ _)) (fun _ => period)
  rw [integralZ_const, unitZ_mass, one_smul, ← volumeZ_tile mask_int] at h
  change 1 ≤ bulk at h
  zprice +sign [h]

end

private abbrev s : K := mon (-scale)
private def grain (x : KV 2) := mask (s • x)
private def bump (a : K) (x : KV 2) :=
  (s^2 / bulk) * grain (x - eqt a)

private lemma grain_lifts : Lifts grain :=
  mask_lifts.comp (.smul (.const _) .id) fun _ _ => Set.mem_univ _

private lemma bump_lifts (a) : Lifts (bump a) :=
  .mul (.const _) (grain_lifts.comp (.sub .id (.const _)) fun _ _ => Set.mem_univ _)

private lemma bump_hol [ElemTheory] (a x) : Hol (bump a) (disc scale x) := by
  refine .mul (.const _) ((mask_hol (s • (x - eqt a))).comp
    (.smul (.const _) (.sub .id (.const _))) ?_)
  intro y hy
  change High _ (_ • (y - _) - _)
  rw [← smul_sub, sub_sub_sub_cancel_right]
  zprice [hy]

private lemma bump_swap (a x) : bump a (swap x) = bump a x := by
  have e : s • (swap x - eqt a) = swap (s • (x - eqt a)) := by
    ext i; fin_cases i <;> simp [eqt, swap]
  simp only [bump, grain, e, mask_swap]

private lemma grain_support {x} (h : grain x ≠ 0) : Price scale x := by
  zprice [mask_support h]

private lemma bump_support {a x} (h : bump a x ≠ 0) : Price scale (x - eqt a) :=
  grain_support (mul_ne_zero_iff.mp h).2

section
variable [IntegrationTheory]

private lemma bump_int (a) : IntegrableZ (bump a) volumeZ := by
  obtain ⟨p,hp⟩ := exists_price (eqt a)
  refine integrableZ_volumeZ.mpr ⟨bump_lifts _, min scale p, fun x h => ?_⟩
  simpa only [sub_add_cancel] using
    ((bump_support h).mono (min_le_left _ p)).add (hp.mono (min_le_right _ _))

variable [GenericAPI.BoundTheory]

private lemma bump_mass (a) : (∫ᶻ x, bump a x) = 1 := by
  have g := volumeZ_scale mask_int (c := s) (mon_pos _).ne'
  have e : Nat.card (Cart.Index (KV 2)) = 2 := by
    change Nat.card (Σ _ : Fin 2, Unit) = _
    rw [Nat.card_eq_fintype_card]
    simp
  rw [e, abs_of_pos (mon_pos _), smul_eq_mul] at g
  change s^2 * (∫ᶻ x, grain x) = bulk at g
  have u : IntegrableZ grain volumeZ :=
    integrableZ_volumeZ.mpr ⟨grain_lifts, _, fun _ => grain_support⟩
  simp only [bump, sub_eq_add_neg, integralZ_const_mul]
  rw [volumeZ_translate _ u, div_mul_eq_mul_div, g, div_self bulk_low.ne_zero]

private lemma bump_price (a x) : Price (-2*scale) (bump a x) := by
  rw [bump, grain]
  zprice [mask_price (s • (x - eqt a)), bulk_low]

private lemma bump_far [LogTheory] (a x) (hx : Low DVal (x - eqt a)) :
    Price (2*bill) (pot (bump a) x - kernel (x - eqt a)) := by
  have y := (pot_laws (bump_int a)).ball (bump_price a) (fun _ => bump_support)
  have d := y.far (fun _ => bump_support) hx
  rw [bump_mass, smul_eq_mul, mul_one] at d
  exact d.mono (by price [])

end

private abbrev h : K := mon bill
private abbrev gap := DZ * h
private abbrev norm := 2 * K.pi / h

/-- Pole at a marked point on the equator (in atlas coordinates). -/
@[no_expose] def pairB (a : K) (x : KV 2) : K :=
  norm * (bump (a-gap) x - bump a x)

lemma pairB_lifts (a) : Lifts (pairB a) :=
  .mul (.const _) ((bump_lifts _).sub (bump_lifts _))

lemma pairB_hol [ElemTheory] (a x) : Hol (pairB a) (disc scale x) :=
  .mul (.const _) ((bump_hol _ _).sub (bump_hol _ _))

lemma pairB_swap (a x) : pairB a (swap x) = pairB a x := by
  rw [pairB, pairB, bump_swap, bump_swap]

lemma pairB_mass [IntegrationTheory] [GenericAPI.BoundTheory] (a) :
    (∫ᶻ x, pairB a x) = 0 := by
  simp only [pairB, integralZ_const_mul, integralZ_sub, bump_mass, sub_self, mul_zero]

lemma pairB_support {a x} (nz : pairB a x ≠ 0) :
    High DVal (x - eqt a) := by
  by_cases h0 : bump a x = 0
  · rw [pairB, h0, sub_zero] at nz
    have e := bump_support (mul_ne_zero_iff.mp nz).2
    rw [eqt_sub, sub_sub_eq_add_sub, add_sub_right_comm] at e
    zprice [e, eqt_price (r := gap) (p := DVal+bill) (by zprice [])]
  · exact (bump_support h0).high (by price [])

section
variable [IntegrationTheory] [GenericAPI.BoundTheory]

lemma pairB_price (a x) : Price (-2.001 * hVal) (pairB a x) := by
  rw [pairB]
  zprice [bump_price (a-gap) x, bump_price a x]

variable [ArcTheory] [LogTheory]

lemma pairB_far (p) {c t} (ht : Low 0 (t-c)) :
    Price bill (pot (pairB (abscissa p c)) (eqt (abscissa p t)) - (t-c)⁻¹) := by
  let a := abscissa p c
  let x := eqt (abscissa p t)
  let v := x - eqt a
  let z := x - eqt (a-gap)
  have ev : v = eqt (DZ * (t-c)) := by
    unfold v x
    rw [← eqt_sub]; simp [a, abscissa, mul_sub]
  have ez : z-v = eqt gap := by
    simp only [z,v,sub_sub_sub_cancel_left, eqt_sub, sub_sub_cancel]
  have lv : Low DVal v := ev ▸ eqt_low (by zprice [ht])
  have gap' : Price (DVal + bill) (z-v) := ez ▸ eqt_price (by zprice [])
  have lz : Low DVal z := by zprice [lv, gap']
  have m := (hol_kernel lv).price_sub_difZ_disc (fun y _ => price_kernel y)
    (gap'.high (by price [])) gap'
  have before : Price (2*bill)
      (pot (bump (a-gap)) x - pot (bump a) x - difZ kernel v (z-v)) := by
    rw [← sub_add_sub_cancel (pot (bump (a-gap)) x) (kernel z),
      ← sub_add_sub_cancel (kernel z) (kernel v),
      ← neg_sub (pot (bump a) x), add_sub_assoc, add_sub_right_comm]
    exact (bump_far _ x lz).add ((m.mono (by price [])).add (bump_far a x lv).neg)
  have id : norm * difZ kernel v (z-v) = (t-c)⁻¹ := by
    rw [dif_kernel lv.ne_zero, ez, ev]
    simp only [dotProduct,eqt,Fin.sum_univ_two,vec2_zero,vec2_one,mul_zero,add_zero,norm,gap]
    have hp : 2 * K.pi ≠ 0 := by zprice []
    generalize 2 * K.pi = q at hp ⊢
    generalize hu : t-c = u
    have nz : u ≠ 0 := hu ▸ ht.ne_zero
    have hd : DZ ≠ 0 := (mon_pos _).ne'
    have hh : h ≠ 0 := (mon_pos _).ne'
    field_simp
  change Price _ (pot (fun y => norm • (bump (a-gap) y - bump a y)) x - _)
  rw [pot_smul, pot_sub, ← id, smul_eq_mul, ← mul_sub]
  zprice [before]

end
end Dip

/-! ## A finite comb -/

/-- Poles relative to a main-lane crossing, in units D. -/
structure Grid (n : ℕ) where
  p : K
  c : Fin (n+1) → K
  place : Price DVal p
  offset (i) : ExactPrice 0 (c i)
  sep (i j) : i ≠ j → Low 0 (c i - c j)

abbrev Keys (n : ℕ) := Fin (n+1) → KV 2

namespace Grid

variable {n : ℕ} (a : Grid n)

def focus (t : K) : KV 2 := eqt (abscissa a.p t)
def pole (i) := abscissa a.p (a.c i)

lemma price_focus {t} (ht : Price 0 t) : Price DVal (a.focus t) :=
  eqt_price (by rw [abscissa]; zprice [a.place, ht])

def wave (z : Keys n) (t : K) : KV 2 :=
  ∑ i, (t - a.c i)⁻¹ • z i

open Dip

def line (z : Keys n) (x : KV 2) : KV 2 :=
  ∑ i, pairB (a.pole i) x • z i

/-- Trial density in atlas coordinates. -/
def comb (z : Keys n) : ProfileM :=
  fun x => -dual (duo (a.line z x))

lemma arc {z : K → Keys n} (g : Arc z) (x) : Arc (fun t => a.comb (z t) x) :=
  have : Arc (fun t => a.line (z t) x) :=
    Arc.sum fun i _ => .smul (.const _) (g.apply i)
  ((this.linear duoMap).linear dualMap).neg

lemma lifts (z) : Lifts (a.comb z) :=
  have : Lifts (a.line z) := .sum fun _ _ => (pairB_lifts _).smul (.const _)
  ((this.linear duoMap).linear dualMap).neg

lemma hol [ElemTheory] (z x) : Hol (a.comb z) (disc scale x) :=
  have : Hol (a.line z) (disc scale x) :=
    .sum fun _ _ => (pairB_hol _ _).smul (.const _)
  ((this.linear duoMap).linear dualMap).neg

lemma diag (z x) :
    a.comb z x = Matrix.diagonal (vec4 (-a.line z x 1) (-a.line z x 0) 0 0) := by
  ext i j
  rw [comb, Matrix.neg_apply, dual_apply, duo_diag]
  change -(_ - _ * (0+0+0+0) * _) = _
  rw [add_zero, add_zero, add_zero, mul_zero, zero_mul, sub_zero, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]
  split
  · fin_cases i
    · rfl
    · rfl
    · exact neg_zero
    · exact neg_zero
  · exact neg_zero

lemma swap (z x) : a.comb z (Mer.swap x) = switch (a.comb z x) := by
  have l : a.line z (Mer.swap x) = a.line z x := by simp only [line, pairB_swap]
  rw [a.diag, a.diag, l, switch, flipMat, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> simp

lemma patch [ElemTheory] (z) : Patch scale (a.comb z) where
  lifts := (a.lifts z).mono (Set.subset_univ _)
  hol x _ := a.hol z x
  symm x _ := by rw [a.diag]; exact Matrix.isSymm_diagonal _
  rev x _ := a.swap z x

lemma around {z x} (h : a.comb z x ≠ 0) :
    ∃ i, High DVal (x - eqt (a.pole i)) := by
  by_contra! f
  have e (i) : pairB (a.pole i) x = 0 :=
    by_contra fun g => f i (pairB_support g)
  exact h (by simp [comb,line,e])

lemma inside {z x} (h : a.comb z x ≠ 0) : Price DVal x := by
  obtain ⟨i,g⟩ := a.around h
  have y : Price DVal (eqt (a.pole i)) := a.price_focus (a.offset i).price
  zprice [g,y]

section
variable [IntegrationTheory] [GenericAPI.BoundTheory]

lemma mass (z) : (∫ᶻ x, a.comb z x) = 0 := by
  change (∫ᶻ x, -dualMap (duoMap (a.line z x))) = 0
  simp only [line, integralZ_neg, ← map_integralZ, integralZ_sum, integralZ_smul_const,
    pairB_mass, zero_smul, Finset.sum_const_zero, map_zero, neg_zero]

lemma cheap {z} (hz : Price 0 z) (x) :
    Price (-2.001 * hVal) (a.comb z x) :=
  (dual_price (duo_price (Price.sum fun i _ =>
    ((pairB_price _ _).smul (hz.apply i)).mono (by rw [add_zero])))).neg

lemma potential [ArcTheory] [LogTheory] {z} (hz : Price 0 z)
    {t} (ht : High 0 t) :
    Price bill (-dual (pot (a.comb z) (a.focus t)) - duo (a.wave z t)) := by
  change Price _ (-dualMap (pot (fun x => -dualMap (duoMap (a.line z x))) _) -
    duoMap _)
  rw [pot_neg, pot_map, pot_map, map_neg, neg_neg, dualMap_apply,
    dualMap_apply, dual_dual, ← map_sub]
  apply duo_price
  unfold line
  simp only [pot_sum, pot_smul_const, wave, ← Finset.sum_sub_distrib, ← sub_smul]
  exact Price.sum fun i _ =>
    ((pairB_far a.p (c := a.c i) (t := t) (by zprice [ht,a.offset i])).smul (hz.apply i)).mono (by rw [add_zero])

end

/-! ## Inverting the equator wave jet -/

private lemma away {t} (ht : t ∈ delta) (i) : Low 0 (t - a.c i) := by
  zprice [ht, a.offset i]

lemma wave_price {t} (ht : t ∈ delta) {z} (hz : Price 0 z) :
    Price 0 (a.wave z t) :=
  Price.sum fun i _ =>
    (((a.away ht i).inv).smul (hz.apply i)).mono (by norm_num)

section
variable [ArcTheory]

private lemma arc_term (i) : Arc (fun t => (t - a.c i)⁻¹) :=
  (Arc.id.sub (.const _)).inv
    (fun _ h => by zprice [h,a.offset i]) (a.away zero_mem_delta i)

lemma wave_arc (z) : Arc (a.wave z) :=
  Arc.sum fun i _ => (a.arc_term i).smul (.const _)

private lemma coeff_term (i k) :
    coeffZ (fun t => (t - a.c i)⁻¹) k =
      ((a.c i)⁻¹)^k * (-(a.c i)⁻¹) := by
  induction k with
  | zero =>
    rw [coeffZ_zero, zero_sub, inv_neg, pow_zero, one_mul]
  | succ k ih =>
    rw [← (a.arc_term i).coeffZ_shift, pow_succ', mul_assoc, ←ih,
      ←smul_eq_mul, ← (a.arc_term i).coeffZ_const_smul]
    apply coeffZ_congr
    filter_upwards [show delta ∈ nhdsZ 0 from ⟨0, by simp [disc, delta]⟩] with t ht
    have off := (a.offset i).ne_zero
    have q : HasDifZ (fun t => t - a.c i) 0 1 1 := by
      simpa using (HasDifZ.id (x := 0) (v := 1)).sub (.const (a.c i))
    unfold shiftZ
    rw [smul_eq_mul]
    by_cases e : t = 0
    · rw [e, slopeZ_zero, (q.inv (a.away zero_mem_delta i).ne_zero).difZ, zero_sub]
      field_simp
    · rw [slopeZ_of_ne _ _ _ e]
      simp only [smul_eq_mul, mul_one, zero_add, zero_sub]
      have d := (a.away ht i).ne_zero
      field_simp
      ring

end

open scoped Matrix

private def form : KMat (n+1) (n+1) :=
  (Matrix.vandermonde fun i => (a.c i)⁻¹)ᵀ *
    Matrix.diagonal (fun i => -(a.c i)⁻¹)

private lemma entry (k i) :
    a.form k i = ((a.c i)⁻¹)^k.val * (-(a.c i)⁻¹) := by
  rw [form,Matrix.mul_diagonal]
  rfl

private lemma card : Price 0 a.form := by
  rw [price_matrix_iff]
  intro k i
  rw [a.entry]
  zprice [a.offset i]

private lemma many {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Low 0 (f i)) : Low 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; zprice []
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    zprice [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

private lemma det : Low 0 a.form.det := by
  rw [form, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_vandermonde]
  refine (Low.mul (many _ _ (fun i _ => many _ _ fun j hj => ?_))
    (many _ _ fun i _ => by zprice [a.offset i])).mono (by norm_num)
  rw [inv_sub_inv (a.offset j).ne_zero (a.offset i).ne_zero]
  zprice [a.offset j,a.offset i,a.sep i j (Finset.mem_Ioi.mp hj).ne]

/-- Right inverse for the wave jet through n. -/
@[no_expose] def pick (v : Keys n) : Keys n :=
  fun i => ∑ j, a.form⁻¹ i j • v j

lemma pick_arc {v : K → Keys n} (hv : Arc v) :
    Arc (fun t => a.pick (v t)) :=
  arc_pi_iff.mpr fun _ => Arc.sum fun j _ => (Arc.const _).smul (hv.apply j)

lemma pick_price {v : Keys n} {r} (hv : Price r v) : Price r (a.pick v) := by
  have m : Price 0 (a.form⁻¹) := (a.card.matrix_invZ a.det).mono (by simp)
  exact price_pi_iff.mpr fun i =>
    Price.sum fun j _ => ((price_matrix_iff.mp m i j).smul (hv.apply j)).mono (by simp)

lemma pick_zero : a.pick 0 = 0 := by funext i; simp [pick]

lemma comb_zero : a.comb 0 = 0 := by
  funext x; simp [comb,line]

lemma pick_coeff [ArcTheory] (v : Keys n) (k : Fin (n+1)) :
    coeffZ (a.wave (a.pick v)) k = v k := by
  unfold wave
  rw [coeffZ_sum (f := fun t i => (t - a.c i)⁻¹ • a.pick v i)
    (fun i _ => (a.arc_term i).smul (.const _))]
  simp only [(a.arc_term _).coeffZ_smul_const, a.coeff_term, ← a.entry]
  simp only [pick, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.det.ne_zero)]
  simp [Matrix.one_apply]

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
