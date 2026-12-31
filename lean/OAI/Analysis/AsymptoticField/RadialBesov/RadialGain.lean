module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2OperatorBounds
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.RadialBesov.HalfOrderNorm
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Representatives


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace RadialBesov

open Set
open scoped FastCol

variable [Scale] {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]

namespace BesovProof

def mass (ν : CMeasure Y) (f : Y → 𝓒) : ℝ :=
  ‖ν.intR (fun y => cabs (f y))‖

/-- Kernel from radial interval I to an auxiliary space. Schur bounds and a
column L¹ bound on its column difference. -/
structure Good (ν : CMeasure Y) (I : CIvl) (K : Y × 𝓡 → 𝓒) : Prop where
  ni : NearlyInternalOn K (ν.base ×ˢ I.set)
  row : ∀ y ∈ ν.base, mass I.vol (fun s => K (y, s)) ≤ 1
  col : ∀ s ∈ I.set, mass ν (fun y => K (y, s)) ≤ 1
  diffCol : ∀ h : 𝓡, 0 < h → ∀ p ∈ I.set ×ˢ I.set,
    mass ν (fun y => bDiff h K (y, p)) ≤ 1

variable {μ : CMeasure X} {ν : CMeasure Y} {I : CIvl}

def weighted (h : 𝓡) (f : 𝓡 → 𝓒) (p : 𝓡 × 𝓡) : 𝓒 :=
  (((h + |p.1 - p.2|)⁻¹ : 𝓡) : 𝓒) * f p.1

lemma ni_weighted {h : 𝓡} (hh : 0 < h) {f : 𝓡 → 𝓒} (hf : NearlyInternalOn f I.set) :
    NearlyInternalOn (weighted h f) (I.set ×ˢ I.set) :=
  ((((NearlyInternalOn.const h).add (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd).abs).inv
    (fun _ _ => (add_pos_of_pos_of_nonneg hh (abs_nonneg _)).ne')).ofReal).mul hf.liftLeft

lemma weighted_mass {h : 𝓡} (hh : 0 < h) {f : 𝓡 → 𝓒} (hf : NearlyInternalOn f I.set) :
    mass (I.vol.prod I.vol) (weighted h f) ≤ mass I.vol f := by
  have ni := NearlyInternalOn.cabs (ni_weighted hh hf)
  apply I.vol.norm_intR_le' (NearlyInternalOn.intR ni (μ := I.vol))
    (NearlyInternalOn.cabs hf) (fun _ _ => cabs_nonneg _)
  intro x hx
  rw [I.intR_eq (ni.holdLeft hx)]
  apply norm_intervalIntegral_le_of_center (I.uIcc_eq ▸ ni.holdLeft hx) x
  intro s _
  dsimp only [weighted]
  rw [norm_cabs, norm_cabs, norm_mul, norm_algebraMap', norm_inv, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (one_mul ‖f x‖).le
  rw [← div_eq_mul_inv]
  have pos := add_pos_of_pos_of_nonneg hh (abs_nonneg (x - s))
  rw [div_le_one (norm_pos_iff.mpr pos.ne'), norm_sub_rev, ← norm_abs_eq_norm (x - s)]
  exact norm_mono (abs_nonneg _) (le_add_of_nonneg_left hh.le)

/-- Differencing maps L¹ to L¹ of pairs: weight integrates with only log loss. -/
lemma diff_mass {h : 𝓡} (hh : 0 < h) {f : X × 𝓡 → 𝓒} {x : X}
    (hf : NearlyInternalOn (fun y => f (x, y)) I.set) :
    mass (I.vol.prod I.vol) (fun p => bDiff h f (x, p)) ≤ mass I.vol (fun y => f (x, y)) := by
  let W := weighted h (fun y => f (x, y))
  have e : (fun p => bDiff h f (x, p)) = (fun p => W p - W (p.2, p.1)) := by
    funext p
    dsimp only [W, weighted, bDiff]
    rw [mul_sub, abs_sub_comm p.1 p.2]
  rw [e]
  have n := ni_weighted hh hf
  let ρ := I.vol.prod I.vol
  have pos := ρ.intR_nonneg (NearlyInternalOn.cabs (n.sub n.swapPair)) (fun _ _ => cabs_nonneg _)
  have le := ρ.mono (NearlyInternalOn.cabs (n.sub n.swapPair))
    ((NearlyInternalOn.cabs n).add (NearlyInternalOn.cabs n.swapPair))
    (fun _ _ => cabs_sub_le ..)
  refine (norm_mono pos le).trans ?_
  rw [ρ.intR_add]
  have sw : ρ.intR (fun p => cabs (W (p.2, p.1))) =
      ρ.intR (fun p => cabs (W p)) :=
    (I.vol.intR_swap I.vol (NearlyInternalOn.cabs n)).symm
  rw [sw]
  exact um_add (weighted_mass hh hf) (weighted_mass hh hf)

def flip (K : Y × Z → 𝓒) (p : Z × Y) := K (p.2, p.1)

lemma commute (h k : 𝓡) (K : 𝓡 × 𝓡 → 𝓒) (p q : 𝓡 × 𝓡) :
    bDiff h (flip (bDiff k (flip K))) (p, q) = bDiff k (flip (bDiff h K)) (q, p) := by
  dsimp only [bDiff, flip]
  rw [← mul_sub, mul_left_comm, sub_sub_sub_comm]
  congr 1
  rw [mul_sub]

/-- Preservation under row difference provided transpose is good too. -/
lemma good_diff {K : 𝓡 × 𝓡 → 𝓒}
    (h : Good I.vol I K) (h' : Good I.vol I (flip K))
    {k : 𝓡} (hk : 0 < k) :
    Good (I.vol.prod I.vol) I (flip (bDiff k (flip K))) where
  ni := (NearlyInternalOn.bDiff h'.ni hk).swapPair
  row p hp := h'.diffCol _ hk p hp
  col y hy := (diff_mass hk (h'.ni.holdLeft hy)).trans (h'.row _ hy)
  diffCol a ha q hq := by
    simp_rw [commute a k K _ q]
    exact (diff_mass hk (f := flip (bDiff a K)) ((NearlyInternalOn.bDiff h.ni ha).holdRight hq)).trans
      (h.diffCol _ ha _ hq)

lemma Good.op {K : Y × 𝓡 → 𝓒} (h : Good ν I K) :
    OpBound ν I.vol K 1 :=
  OpBound.schur h.ni zero_le_one h.row h.col

lemma Good.diff_op {K : Y × 𝓡 → 𝓒} (h : Good ν I K)
    {k : 𝓡} (hk : 0 < k) :
    OpBound ν (I.vol.prod I.vol) (bDiff k K) 1 :=
  OpBound.schur (NearlyInternalOn.bDiff h.ni hk) zero_le_one
    (fun _ hy => (diff_mass hk (h.ni.holdLeft hy)).trans (h.row _ hy)) (h.diffCol k hk)

open CMeasure (act)

lemma diff_act (ρ : CMeasure Z) (K : 𝓡 × Z → 𝓒) (f : X × Z → 𝓒) (k : 𝓡) :
    bDiff k (CMeasure.act ρ K f) = CMeasure.act ρ (flip (bDiff k (flip K))) f := by
  funext p
  dsimp only [bDiff, CMeasure.act, CMeasure.op, flip]
  rw [← ρ.intC_sub, ← ρ.intC_const_mul]
  exact ρ.intC_congr fun z _ => by rw [← sub_mul, ← mul_assoc]

/-- Transpose of a good kernel takes L² to positive half-order. -/
lemma Good.bplus_adjoint {K : Y × 𝓡 → 𝓒} (h : Good ν I K)
    {f : X × Y → 𝓒} (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) :
    BPlus μ I (CMeasure.act ν (flip K) f) ((μ.prod ν).l2 f) := by
  refine ⟨NearlyInternalOn.act h.ni.swapPair hf,
    (h.op.flip.passive μ hf).trans (one_mul _).le, fun k hk => ?_⟩
  rw [diff_act]
  exact ((h.diff_op hk).flip.passive μ hf).trans (one_mul _).le

structure Dual (μ : CMeasure X) (I : CIvl) (f : X × 𝓡 → 𝓒) (A : ℝ) : Prop where
  ni : NearlyInternalOn f (μ.base ×ˢ I.set)
  test : ∀ {g B}, BPlus μ I g B → ‖(μ.prod I.vol).intC (fun p => f p * g p)‖ ≤ A * B

lemma Dual.nonneg {f A} (hf : Dual μ I f A) : 0 ≤ A :=
  (norm_nonneg _).trans
    ((hf.test ((BPlus.zero μ I).mono zero_le_one)).trans_eq (mul_one _))

/-- A good kernel takes the dual of positive half-order to L². -/
lemma Good.dual {K : Y × 𝓡 → 𝓒} (h : Good ν I K) {f A} (hf : Dual μ I f A) :
    (μ.prod ν).l2 (CMeasure.act I.vol K f) ≤ A := by
  apply (μ.prod ν).l2_dual (NearlyInternalOn.act h.ni hf.ni) hf.nonneg
  intro g hg
  have e : (μ.prod ν).intC (fun p => CMeasure.act I.vol K f p * g p) =
      (μ.prod I.vol).intC (fun p => f p * CMeasure.act ν (flip K) g p) := by
    rw [CMeasure.intC_prod, CMeasure.intC_prod]
    refine μ.intC_congr fun x hx => (CMeasure.op_swap (μ := ν) (ν := I.vol)
      (f := fun y => f (x, y)) (g := fun y => g (x, y)) h.ni
      (hf.ni.holdLeft hx) (hg.holdLeft hx)).trans ?_
    exact I.vol.intC_congr fun _ _ => mul_comm _ _
  rw [e]
  exact hf.test (h.bplus_adjoint hg)

/-- Good both ways → takes dual of positive half-order to positive half-order. -/
lemma good_soft {K : 𝓡 × 𝓡 → 𝓒}
    (h : Good I.vol I K) (h' : Good I.vol I (flip K)) {f A} (hf : Dual μ I f A) :
    BPlus μ I (CMeasure.act I.vol K f) A := by
  refine ⟨NearlyInternalOn.act h.ni hf.ni, h.dual hf, fun k hk => ?_⟩
  rw [diff_act]
  exact (good_diff h h' hk).dual hf

/-- Approximate Heaviside; zero on the left. -/
def soft (r t : 𝓡) : 𝓡 := max t 0 / (r + |t|)

variable {r : 𝓡}

lemma ni_soft (hr : 0 < r) : NearlyInternal (soft r) :=
  NearlyInternalOn.div (NearlyInternalOn.id.max (.const 0))
    ((NearlyInternalOn.const r).add NearlyInternalOn.id.abs)
    (fun _ _ => (add_pos_of_pos_of_nonneg hr (abs_nonneg _)).ne')

lemma soft_zero (r : 𝓡) {t} (ht : t ≤ 0) : soft r t = 0 := by
  rw [soft, max_eq_right ht, zero_div]

lemma soft_bound (hr : 0 < r) (t) : ‖soft r t‖ ≤ 1 := by
  have d := add_pos_of_pos_of_nonneg hr (abs_nonneg t)
  rw [soft, norm_div, div_le_one (norm_pos_iff.mpr d.ne')]
  exact norm_mono (le_max_right ..)
    (max_le ((le_abs_self _).trans (le_add_of_nonneg_left hr.le)) d.le)

lemma soft_eq (hr : 0 < r) (t) : (r + |t|) * soft r t = max t 0 := by
  rw [soft, mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg hr (abs_nonneg t)).ne']

lemma soft_grad (hr : 0 < r) (t s) : ‖t‖ * ‖soft r t - soft r s‖ ≤ ‖t - s‖ := by
  have e : (r + |t|) * (soft r t - soft r s) =
      (max t 0 - max s 0) + (|s| - |t|) * soft r s := by
    rw [← soft_eq hr t, ← soft_eq hr s]
    ring
  have d : ‖t‖ ≤ ‖r + |t|‖ := by
    rw [← norm_abs_eq_norm t]
    exact norm_mono (abs_nonneg _) (le_add_of_nonneg_left hr.le)
  refine (mul_le_mul_of_nonneg_right d (norm_nonneg _)).trans ?_
  rw [← norm_mul, e]
  apply um_add (HasSolidNorm.solid (abs_max_sub_max_le_abs ..))
  apply um_mul_right _ (soft_bound hr s)
  rw [norm_sub_rev |s|]
  exact HasSolidNorm.solid (abs_abs_sub_abs_le_abs_sub t s)

lemma soft_error (hr : 0 < r) {t} (ht : 0 ≤ t) :
    ‖t‖ * ‖soft r t - 1‖ ≤ ‖r‖ := by
  have d := norm_mono ht (le_add_of_nonneg_left hr.le)
  refine (mul_le_mul_of_nonneg_right d (norm_nonneg _)).trans ?_
  have e : (r + t) * soft r t = t := by
    simpa only [abs_of_nonneg ht, max_eq_left ht] using soft_eq hr t
  rw [← norm_mul, mul_sub, e, mul_one, show t - (r + t) = -r by ring, norm_neg]

/-- Bound differences in a column by a simple pole in row; integrates
with only log loss. -/
lemma good_of_grad (hI : I.Unit) {K : 𝓡 × 𝓡 → 𝓒} (hn : NearlyInternal K)
    (h : ∀ p, ‖K p‖ ≤ 1)
    (hd : ∀ x y s, ‖x - y‖ * ‖K (x, y) - K (x, s)‖ ≤ ‖y - s‖) :
    Good I.vol I K := by
  have ni : NearlyInternalOn K (I.set ×ˢ I.set) := hn.mono (subset_univ _)
  have mass_le {g} (ng : NearlyInternalOn g I.set) (bg : ∀ x, ‖g x‖ ≤ 1) :
      mass I.vol g ≤ 1 := by
    have b : ‖I.vol.intR (fun _ => 1)‖ = 1 := by
      rw [← CMeasure.mass, CIvl.mass_vol, hI]
    exact (I.vol.norm_intR_le' (NearlyInternalOn.cabs ng) (.const 1) (fun _ _ => zero_le_one)
      (fun x _ => by simpa using bg x)).trans b.le
  refine ⟨ni, fun x hx => mass_le (ni.holdLeft hx) (fun _ => h _),
    fun y hy => mass_le (ni.holdRight hy) (fun _ => h _), ?_⟩
  intro k hk p hp
  have n := NearlyInternalOn.cabs ((NearlyInternalOn.bDiff ni hk).holdRight hp)
  rw [mass, I.intR_eq n]
  apply norm_intervalIntegral_le_of_center (I.uIcc_eq ▸ n) p.1
  intro x _
  rw [norm_cabs, norm_bDiff hk, ← mul_div_assoc]
  exact (div_le_one (lt_max_of_lt_left (norm_pos_iff.mpr hk.ne'))).mpr
    ((hd x p.1 p.2).trans (le_max_right _ _))

def kernel (r : 𝓡) (p : 𝓡 × 𝓡) : 𝓒 := soft r (p.1 - p.2)

lemma ni_kernel (hr : 0 < r) : NearlyInternal (kernel r) :=
  ((ni_soft hr).after (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)).ofReal

lemma kernel_bound (hr : 0 < r) (p) : ‖kernel r p‖ ≤ 1 := by
  rw [kernel, norm_algebraMap']
  exact soft_bound hr _

lemma kernel_good (hr : 0 < r) (hI : I.Unit) : Good I.vol I (kernel r) := by
  apply good_of_grad hI (ni_kernel hr) (kernel_bound hr)
  intro x y s
  dsimp only [kernel]
  rw [← map_sub, norm_algebraMap']
  refine (soft_grad hr (x - y) (x - s)).trans ?_
  rw [show x - y - (x - s) = -(y - s) by ring, norm_neg]

lemma flip_good (hr : 0 < r) (hI : I.Unit) : Good I.vol I (flip (kernel r)) := by
  apply good_of_grad hI ((ni_kernel hr).after (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst))
    (fun _ => kernel_bound hr _)
  intro x y s
  dsimp only [flip, kernel]
  rw [← map_sub, norm_algebraMap', norm_sub_rev x y]
  exact (soft_grad hr (y - x) (s - x)).trans (by rw [show y - x - (s - x) = y - s by ring])

/-- Soft kernel approximates primitive arbitrarily well, by log-loss estimate. -/
lemma primitive_error (hr : 0 < r) {f : 𝓡 → 𝓒} {C}
    (hf : NearlyInternalOn f I.set) (b : ∀ s ∈ I.set, ‖f s‖ ≤ C) {y} (hy : y ∈ I.set) :
    ‖intervalIntegral I.lo y f - I.vol.op (kernel r) f y‖ ≤ ‖r‖ * C := by
  have ng : NearlyInternalOn (fun s => kernel r (y, s)) I.set :=
    (ni_kernel hr).after ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
  have src := ng.mul hf
  rw [CMeasure.op, I.intC_eq src, ← src.intervalIntegral_extend ordConnected_Icc
      (left_mem_Icc.mpr I.le) hy (right_mem_Icc.mpr I.le) (by
      rw [uIcc_of_le hy.2]
      intro s hs
      rw [kernel, soft_zero _ (sub_nonpos.mpr hs.1), map_zero, zero_mul])]
  have sub := CIvl.uIcc_lo_sub hy
  rw [norm_sub_rev, ← intervalIntegral_sub (src.mono sub) (hf.mono sub)]
  apply norm_intervalIntegral_le_of_center ((src.sub hf).mono sub) y
  intro s hs
  have e : kernel r (y, s) * f s - f s =
      ((soft r (y - s) - 1 : 𝓡) : 𝓒) * f s := by
    rw [map_sub, sub_mul, map_one, one_mul]
    rfl
  rw [e, norm_sub_rev, norm_mul, norm_algebraMap', ← mul_assoc]
  have hsy : s ≤ y := (uIcc_of_le hy.1 ▸ hs : s ∈ Icc I.lo y).2
  exact mul_le_mul (soft_error hr (sub_nonneg.mpr hsy)) (b s (sub hs))
    (norm_nonneg _) (norm_nonneg _)

end BesovProof

theorem CRect.compact (R : CRect) : KSet R.vol.base :=
  kSet_Icc.prod kSet_Icc

namespace BMinus

variable {μ : CMeasure X} {I : CIvl} {f g : X × 𝓡 → 𝓒} {A B : ℝ}

open BesovProof in
/-- Obtain a negative half-order bound by pairing against positive half-order tests. -/
theorem dual (compact : KSet μ.base) (hI : I.Unit)
    (hf : NearlyInternalOn f (μ.base ×ˢ I.set))
    (test : ∀ {g B}, BPlus μ I g B → ‖(μ.prod I.vol).intC (fun p => f p * g p)‖ ≤ A * B) :
    BMinus μ I f A := by
  have hf' : Dual μ I f A := ⟨hf, test⟩
  refine ⟨hf, BPlus.approx (NearlyInternalOn.radial_primitive hf) hf'.nonneg ?_⟩
  intro B hb ε hp
  obtain ⟨C, hc, b⟩ := ((compact.prod kSet_Icc).image hf).isBounded.exists_pos_norm_le
  obtain ⟨r, hr, eq⟩ := exists_col_pos (div_pos hp hc)
  have g := good_soft (kernel_good hr hI) (flip_good hr hI) hf'
  refine ⟨_, g.mono hb.le, fun p hs => ?_⟩
  exact (primitive_error hr (hf.holdLeft hs.1)
    (fun s h => b _ ⟨(p.1, s), ⟨hs.1, h⟩, rfl⟩) hs.2).trans ((le_div_iff₀ hc).mp eq.le)

/-! ## Consequences -/

theorem of_l2 (compact : KSet μ.base) (hI : I.Unit) (hf : NearlyInternalOn f (μ.base ×ˢ I.set))
    (h : (μ.prod I.vol).l2 f ≤ A) : BMinus μ I f A := by
  refine dual compact hI hf fun {g B} hg => ?_
  exact ((μ.prod I.vol).norm_intC_mul_le hf hg.ni).trans
    (mul_le_mul h hg.l2 ((μ.prod I.vol).l2_nonneg _)
      (((μ.prod I.vol).l2_nonneg _).trans h))

/-- Simple poles are allowed: radial slices can even blow up in scale like 1/(y-a),
by trace on the test function and a log-loss estimate. -/
theorem singular (compact : KSet μ.base) (hI : I.Unit)
    (hf : NearlyInternalOn f (μ.base ×ˢ I.set)) (a : 𝓡)
    (h : ∀ y ∈ I.set, ‖y - a‖ * μ.l2 (fun x => f (x, y)) ≤ A) :
    BMinus μ I f A := by
  refine dual compact hI hf fun {g B} hg => ?_
  rw [CMeasure.intC_prod_symm _ _ (hf.mul hg.ni)]
  have ni := NearlyInternalOn.intC (hf.mul hg.ni).swapPair (μ := μ)
  rw [I.intC_eq ni]
  apply norm_intervalIntegral_le_of_center (I.uIcc_eq ▸ ni) a
  rw [I.uIcc_eq]
  intro y hy
  have e := (μ.norm_intC_mul_le (hf.holdRight hy) (hg.ni.holdRight hy)).trans
    (mul_le_mul_of_nonneg_left (hg.trace hI hy) (μ.l2_nonneg _))
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y hy) hg.nonneg

/-- Negative half-order multiplier estimate. -/
theorem mul (hf : BMinus μ I f A) (compact : KSet μ.base) (hI : I.Unit)
    {g'} (m : BMultiplier μ I g g' B) :
    BMinus μ I (fun p => g p * f p) (B * A) := by
  -- Primitive of gf via integration by parts: gv minus primitive of g'v.
  let v := CIvl.primitive I f
  have hv : BPlus μ I v A := hf.prim
  have h₁ := hv.mul hI m
  have n := m.ni.mul hf.ni
  have n' := m.ni'.mul hv.ni
  have h₂ : BMinus μ I (fun p => g' p * v p) (B * A) :=
    of_l2 compact hI n' (CMeasure.l2_mul_est _ m.ni' hv.ni m.nonneg m.bound' hv.l2)
  refine ⟨n, ((h₁.sub h₂.prim).mono (max_le le_rfl le_rfl)).congr ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have lo : I.lo ∈ I.set := left_mem_Icc.mpr I.le
  have hvd : ∀ s ∈ I.set,
      HasDerivWithinAt (fun s => v (x, s)) (f (x, s)) I.set s := fun s hs =>
    hasDerivWithinAt_intervalIntegral ordConnected_Icc (hf.ni.holdLeft hx) lo hs
  have sub := CIvl.uIcc_lo_sub hy
  have e : intervalIntegral I.lo y (fun s => g' (x, s) * v (x, s) + g (x, s) * f (x, s)) =
      g (x, y) * v (x, y) - g (x, I.lo) * v (x, I.lo) :=
    intervalIntegral_eq_sub_of_derivWithin ordConnected_Icc (h₁.ni.holdLeft hx)
      (fun s hs => (m.deriv x hx _ hs).mul (hvd _ hs)) lo hy
  rw [intervalIntegral_add ((n'.holdLeft hx).mono sub) ((n.holdLeft hx).mono sub),
    show v (x, I.lo) = 0 from intervalIntegral_same _ _, mul_zero, sub_zero] at e
  exact eq_sub_of_add_eq' e

end BMinus

/-!
## Radial gain for oscillatory kernels

Suppose we have a family of kernels `K_y` on X × Z. We want to estimate
a trilinear form
  ∭ K_y(x, z) f(z, y) g(x, y) dz dx dy
for inputs of radial order +1/2 in y. Suppose that when the test function
on the left or on the right is constant in y we have a bound in L² instead.
Then by the diagonal trace lemma we immediately have the bound in question
with only one of f, g tested in radial order +1/2; the other only needs L².

How can we gain another half-power? Suppose there is an approximate identity
w(y, s) of width h, with each column annihilated by the kernel:
  ∫ K_y(x, z) w(y, s) dy = 0.
This corresponds to the low+low case in Paper II §A10.4. We introduce a
simultaneous second radius s using this weight, and replace the product
f(z, y) g(x, y) with differences. The cost in L² of the factor with the
difference is now √h times its radial half-derivative norm, as desired.

We allow the approximate identity to lose mass (e.g. near the boundary)
up to order √h in L².

-/

variable {μ : CMeasure X} {ν : CMeasure Z} {I : CIvl} {A B C D : ℝ}
  {f : Z × 𝓡 → 𝓒} {g : X × 𝓡 → 𝓒}

/-- Diagonal estimate: we can evaluate the extra radial variable at a radius
depending on the output point. The proof is a direct application of trace. -/
theorem OpBound.diag {K} (k : OpBound μ ν K A) (hI : I.Unit)
    (hf : BPlus ν I f B) {q} (qn : NearlyInternalOn q μ.base) (qm : MapsTo q μ.base I.set) :
    let u x := ν.intC (fun z => K (x, z) * f (z, q x))
    NearlyInternalOn u μ.base ∧ μ.l2 u ≤ A * B := by
  let F (p : X × 𝓡) := ν.op K (fun z => f (z, p.2)) p.1
  -- Spell out congruence for NIOn to help definitional equality.
  suffices hp : BPlus μ I F (A * B) from
    ⟨(hp.ni.comp (NearlyInternalOn.id.prod qn) (fun _ hx => ⟨hx, qm hx⟩)).congr (fun _ _ => rfl),
      hp.diag hI qn qm⟩
  refine ⟨(NearlyInternalOn.act k.ni hf.ni.swapPair).swapPair,
    (k.passive_right (ρ := I.vol) hf.ni).trans
      (mul_le_mul_of_nonneg_left hf.l2 k.nonneg), fun h hh => ?_⟩
  have e : bDiff h F = fun p => ν.op K (fun z => bDiff h f (z, p.2)) p.1 := by
    funext p
    simp only [bDiff, F, CMeasure.op, ← CMeasure.intC_sub,
      ← CMeasure.intC_const_mul, ← mul_sub]
    simp_rw [mul_left_comm (K _)]
  rw [e]
  exact (k.passive_right (ρ := I.vol.prod I.vol) (NearlyInternalOn.bDiff hf.ni hh)).trans
    (mul_le_mul_of_nonneg_left (hf.diff h hh) k.nonneg)

namespace RadialGain

variable {K : (X × 𝓡) × Z → 𝓒} {h : 𝓡} {w : 𝓡 × 𝓡 → 𝓒}

def transpose (K : (X × 𝓡) × Z → 𝓒) (p : (Z × 𝓡) × X) :=
  K ((p.2, p.1.2), p.1.1)

/-- Averaging kernel with small gain parameter D. Row bound would hold
with D = √‖h‖ for a kernel of unit mass concentrated at scale h
(with natural magnitude). -/
structure Window (I : CIvl) (w : 𝓡 × 𝓡 → 𝓒) (h : 𝓡) (D : ℝ) : Prop where
  pos : 0 < h
  ni : NearlyInternalOn w (I.set ×ˢ I.set)
  row : ∀ y ∈ I.set,
    I.vol.l2 (fun s => w (y, s) * ((h + |y - s| : 𝓡) : 𝓒)) ≤ D
  err : I.vol.l2 (fun y => 1 - I.vol.intC (fun s => w (y, s))) ≤ D

theorem Window.nonneg (hw : Window I w h D) : 0 ≤ D :=
  (I.vol.l2_nonneg _).trans hw.err

/-- Pairing kernel at radius y, functions at radii t and u respectively. -/
private def pair (μ : CMeasure X) (ν : CMeasure Z) (K : (X × 𝓡) × Z → 𝓒)
    (f : Z × 𝓡 → 𝓒) (g : X × 𝓡 → 𝓒) (y t u : 𝓡) :=
  μ.intC (fun x => (ν.intC fun z => K ((x, y), z) * f (z, t)) * g (x, u))

private theorem pair_swap (k : OpBound (μ.prod I.vol) ν K A)
    (hf : BPlus ν I f B) (hg : BPlus μ I g C)
    {y t u} (hy : y ∈ I.set) (ht : t ∈ I.set) (hu : u ∈ I.set) :
    pair μ ν K f g y t u = pair ν μ (transpose K) g f y u t :=
  CMeasure.op_swap (μ := μ) (ν := ν) (K := fun p => K ((p.1, y), p.2))
    (f := fun z => f (z, t)) (g := fun x => g (x, u)) (k.ni.comp
    ((NearlyInternalOn.id.fst.prod (.const y)).prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨⟨hp.1, hy⟩, hp.2⟩))
    (hf.ni.holdRight ht) (hg.ni.holdRight hu)

/-- Gain when differencing in g:
on one side the extra weight and diagonal evaluation, on the other weighted differences. -/
private theorem high (k : OpBound (μ.prod I.vol) ν K A) (hI : I.Unit)
    (hf : BPlus ν I f B) (hg : BPlus μ I g C) (hw : Window I w h D)
    {q} (qn : NearlyInternalOn q (I.set ×ˢ I.set)) (qm : MapsTo q (I.set ×ˢ I.set) I.set) :
    ‖(I.vol.prod I.vol).intC (fun p => w p *
      (pair μ ν K f g p.1 (q p) p.1 - pair μ ν K f g p.1 (q p) p.2))‖ ≤
        D * A * B * C := by
  let ρ := I.vol.prod I.vol
  let weight (p : 𝓡 × 𝓡) := w p * ((h + |p.1 - p.2| : 𝓡) : 𝓒)
  let term (p : X × 𝓡 × 𝓡) :=
    ν.intC (fun z => weight p.2 * K ((p.1, p.2.1), z) * f (z, q p.2))
  have wn : NearlyInternalOn weight ρ.base :=
    hw.ni.mul (((NearlyInternalOn.const h).add
      (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd).abs).ofReal)
  -- Inflate kernel by weight (adding the s variable); diagonal evaluation.
  obtain ⟨tn, cost⟩ : NearlyInternalOn term (μ.base ×ˢ ρ.base) ∧ (μ.prod ρ).l2 term ≤ D * A * B := by
    have i := NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd
      (S := (μ.prod I.vol).base ×ˢ I.set)
    have mp : MapsTo (fun p => (p.1.2, p.2)) ((μ.prod I.vol).base ×ˢ I.set) ρ.base :=
      fun _ hp => ⟨hp.1.2, hp.2⟩
    have infld := k.inflate (ρ := I.vol) (wn.comp i mp) hw.nonneg (fun _ hp => hw.row _ hp.2)
    obtain ⟨n, cost⟩ := OpBound.diag infld hI hf (qn.comp i mp) (qm.comp mp)
    rw [CMeasure.l2_assoc] at cost
    exact ⟨(n.comp
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).congr (fun _ _ => rfl), cost⟩
  -- Pair `term` against bDiff h g; remains to check the integral identity.
  have dn := NearlyInternalOn.bDiff hg.ni hw.pos
  refine le_trans ?_ (((μ.prod ρ).norm_intC_mul_le tn dn).trans
    (mul_le_mul cost (hg.diff h hw.pos) ((μ.prod ρ).l2_nonneg _)
      (((μ.prod ρ).l2_nonneg _).trans cost)))
  rw [μ.intC_prod_symm ρ (tn.mul dn)]
  apply le_of_eq
  apply congrArg norm
  apply ρ.intC_congr
  intro p _
  simp only [pair, ← CMeasure.intC_sub, ← mul_sub]
  rw [← CMeasure.intC_const_mul]
  apply μ.intC_congr
  intro x _
  unfold term
  simp_rw [mul_assoc (weight _), CMeasure.intC_const_mul]
  dsimp only [weight, bDiff]
  rw [mul_assoc, mul_assoc, mul_left_comm (algebraMap 𝓡 𝓒 _)]
  have hz := add_pos_of_pos_of_nonneg hw.pos (abs_nonneg (p.1 - p.2))
  rw [← mul_assoc (algebraMap 𝓡 𝓒 _), ← map_mul, mul_inv_cancel₀ hz.ne', map_one, one_mul]

/-- Cancellation against each column of the window. -/
def Cancels (I : CIvl) (μ : CMeasure X) (ν : CMeasure Z)
    (K : (X × 𝓡) × Z → 𝓒) (w : 𝓡 × 𝓡 → 𝓒) : Prop :=
  ∀ s ∈ I.set, ∀ x ∈ μ.base, ∀ z ∈ ν.base,
    I.vol.intC (fun y => w (y, s) * K ((x, y), z)) = 0

/-- Both radial arguments replaced by s (second radius) ⇒ zero. -/
private theorem low (k : OpBound (μ.prod I.vol) ν K A)
    (hf : BPlus ν I f B) (hg : BPlus μ I g C) (hw : Window I w h D)
    (hc : Cancels I μ ν K w) :
    (I.vol.prod I.vol).intC (fun p => w p * pair μ ν K f g p.1 p.2 p.2) = 0 := by
  let L (p : 𝓡 × 𝓡) (r : X × Z) :=
    w p * K ((r.1, p.1), r.2) * f (r.2, p.2) * g (r.1, p.2)
  have n : NearlyInternalOn (fun p => L p.1 p.2) ((I.set ×ˢ I.set) ×ˢ (μ.prod ν).base) :=
    ((hw.ni.liftLeft.mul (k.ni.comp
      ((NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst.fst).prod
        NearlyInternalOn.id.snd.snd)
      (fun _ hp => ⟨⟨hp.2.1, hp.1.1⟩, hp.2.2⟩))).mul
        (hf.ni.comp (NearlyInternalOn.id.snd.snd.prod NearlyInternalOn.id.fst.snd)
          (fun _ hp => ⟨hp.2.2, hp.1.2⟩))).mul
      (hg.ni.comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst.snd)
        (fun _ hp => ⟨hp.2.1, hp.1.2⟩))
  have e p : w p * pair μ ν K f g p.1 p.2 p.2 = (μ.prod ν).intC (L p) := by
    simp only [pair, L, CMeasure.intC_prod, CMeasure.intC_mul_const, mul_assoc (w p),
      CMeasure.intC_const_mul]
  simp_rw [e]
  rw [(I.vol.prod I.vol).intC_swap (μ.prod ν) n, ← (μ.prod ν).intC_zero]
  apply CMeasure.intC_congr
  intro r hr
  dsimp only
  rw [I.vol.intC_prod_symm I.vol (n.holdRight hr), ← I.vol.intC_zero]
  apply CMeasure.intC_congr
  intro s hs
  dsimp only [L]
  rw [I.vol.intC_mul_const, I.vol.intC_mul_const, hc s hs _ hr.1 _ hr.2, zero_mul, zero_mul]

/-- Cost of the term with window insertion. Difference in g or in f
(U, V respectively), plus the zero term L. -/
private theorem main (k : OpBound (μ.prod I.vol) ν K A)
    (kt : OpBound (ν.prod I.vol) μ (transpose K) A)
    (hI : I.Unit) (hf : BPlus ν I f B) (hg : BPlus μ I g C)
    (hw : Window I w h D) (hc : Cancels I μ ν K w) :
    ‖I.vol.intC (fun y => I.vol.intC (fun s => w (y, s)) * pair μ ν K f g y y y)‖ ≤
      D * A * B * C := by
  let ρ := I.vol.prod I.vol
  let F := pair μ ν K f g
  let G := pair ν μ (transpose K) g f
  let U p := w p * (F p.1 p.1 p.1 - F p.1 p.1 p.2)
  let V p := w p * (G p.1 p.2 p.1 - G p.1 p.2 p.2)
  let L p := w p * F p.1 p.2 p.2
  have b₁ : ‖ρ.intC U‖ ≤ _ := high k hI hf hg hw NearlyInternalOn.id.fst (fun _ hp => hp.1)
  have b₂ : ‖ρ.intC V‖ ≤ D * A * B * C := by
    rw [mul_right_comm]
    exact high kt hI hg hf hw NearlyInternalOn.id.snd (fun _ hp => hp.2)
  have eL : ρ.intC L = 0 := low k hf hg hw hc
  have e : ρ.intC (fun p => w p * F p.1 p.1 p.1) = ρ.intC U + ρ.intC V := by
    rw [← add_zero (_ + _), ← eL, ← ρ.intC_add, ← ρ.intC_add]
    apply ρ.intC_congr
    intro p hp
    dsimp only [U, V, L, F, G]
    rw [← pair_swap k hf hg hp.1 hp.1 hp.2, ← pair_swap k hf hg hp.1 hp.2 hp.2,
      ← mul_add, ← mul_add, sub_add_sub_cancel, sub_add_cancel]
  dsimp only [ρ, F] at e
  rw [CMeasure.intC_prod] at e
  simp_rw [I.vol.intC_mul_const] at e
  rw [e]
  exact um_add b₁ b₂

/-- Half-order radial gain. The kernel has L² bounds in both orientations
(`k` and `kt`); the factor D is a gain from cancellation against the window. -/
theorem estimate (k : OpBound (μ.prod I.vol) ν K A)
    (kt : OpBound (ν.prod I.vol) μ (transpose K) A)
    (hI : I.Unit) (hf : BPlus ν I f B)
    (hw : Window I w h D) (hc : Cancels I μ ν K w) (compact : KSet μ.base) :
    BMinus μ I (fun p => ν.intC fun z => K (p, z) * f (z, p.2)) (D * A * B) := by
  let u (p : X × 𝓡) := ν.intC fun z => K (p, z) * f (z, p.2)
  -- Raw bound without gain D
  obtain ⟨un, ub⟩ : NearlyInternalOn u (μ.base ×ˢ I.set) ∧ (μ.prod I.vol).l2 u ≤ A * B :=
    OpBound.diag k hI hf NearlyInternalOn.id.snd (fun _ hp => hp.2)
  apply BMinus.dual compact hI un
  intro g C hg
  -- Split into window-row term (handled by `main`) and error term.
  let row y := I.vol.intC (fun s => w (y, s))
  let e y := 1 - row y
  have rn : NearlyInternalOn row I.set := I.vol.intC_niOn hw.ni
  have en : NearlyInternalOn e I.set := (NearlyInternalOn.const _).sub rn
  have egn := en.liftRight.mul hg.ni
  let τ := μ.prod I.vol
  -- Error times g is small via trace; thus raw bound suffices for pairing.
  have eb : τ.l2 (fun p => e p.2 * g p) ≤ C * D := by
    rw [show τ = μ.prod I.vol from rfl, μ.l2_swap _ egn]
    refine (I.vol.l2_from_fiber μ egn.swapPair en hg.nonneg ?_).trans
      (mul_le_mul_of_nonneg_left hw.err hg.nonneg)
    intro y hy
    dsimp only
    rw [μ.l2_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg.trace hI hy) (norm_nonneg _)
  have eq : τ.intC (fun p => u p * g p) =
      τ.intC (fun p => row p.2 * (u p * g p)) + τ.intC (fun p => u p * (e p.2 * g p)) := by
    simp only [mul_left_comm (u _) (e _), ← CMeasure.intC_add, ← add_mul,
      e, add_sub_cancel, one_mul]
  rw [eq]
  apply um_add
  · dsimp only [τ]
    rw [μ.intC_prod_symm I.vol (rn.liftRight.mul (un.mul hg.ni))]
    simp_rw [μ.intC_const_mul]
    exact main k kt hI hf hg hw hc
  · exact (τ.norm_intC_mul_le un egn).trans
      ((mul_le_mul ub eb (τ.l2_nonneg _) (mul_nonneg k.nonneg hf.nonneg)).trans
        (le_of_eq (by ring)))

end RadialGain
end RadialBesov

end

end OAI.Analysis.AsymptoticField
