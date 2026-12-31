module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Polynomial smoothness calculus

The `PolyAt` predicate is local on a negligible monad. We prove
closure under algebra and calculus operations. A positive order
is needed to transport monads automatically, as opposed to just
having moderate values on the monad.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
open scoped Sat.Tactic

open Topology Filter Metric
open scoped Accelerate FastAdditive

variable {K : Scale} {E F G H : ℋ (Type*)} {x y z : ℋ E}

/-! ## Auxiliary results on negligible monads -/

section Monotonicity
variable [∀ [Cur], Norm E] [∀ [Cur], Norm F] {v : ℋ F}

theorem Negl.mono_left (hx : K.Negl x) (h : Ev (‖v‖ ≤ ‖x‖)) : K.Negl v :=
  fun b => (hx b).mono_left h

theorem Modt.mono_left (hx : K.Modt x) (h : Ev (‖v‖ ≤ ‖x‖)) : K.Modt v :=
  hx.elim fun _ hb => (hb.mono_left h).modt

theorem Negl.mono_norm {r : ℋ ℝ} (hr : K.Negl r) (h : Ev (‖x‖ ≤ r)) : K.Negl x :=
  hr.mono_left (h.mono fun h => h.trans (le_abs_self _))

theorem Modt.mono_norm {r : ℋ ℝ} (hr : K.Modt r) (h : Ev (‖x‖ ≤ r)) : K.Modt x :=
  hr.mono_left (h.mono fun h => h.trans (le_abs_self _))

theorem modt_of_bound (C : ℝ) (h : Ev (‖x‖ ≤ C)) : K.Modt x :=
  (K.const_bd C).modt.mono_norm h

end Monotonicity

section Basic
variable [∀ [Cur], SeminormedAddCommGroup E]

theorem Negl.refl : K.Negl (x - x) :=
  Negl.zero.congr (Ev.all (sub_self x).symm)

theorem Negl.symm (h : K.Negl (x - y)) : K.Negl (y - x) :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem Negl.trans (h : K.Negl (x - y)) (h' : K.Negl (y - z)) : K.Negl (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem Modt.transfer (hx : K.Modt x) (h : K.Negl (y - x)) : K.Modt y :=
  (h.modt.add hx).congr (Ev.all (sub_add_cancel ..))

theorem Modt.zero : K.Modt (0 : ℋ E) := Negl.zero.modt

theorem Modt.sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E)}
    (h : ∀ i ∈ s, K.Modt (f i)) : K.Modt (∑ i ∈ s, f i) :=
  seq_sum_induction K.Modt Modt.add Modt.zero h

theorem Modt.pow {R : ℋ (Type*)} [∀ [Cur], SeminormedRing R]
    [∀ [Cur], NormOneClass R] {r : ℋ R} (hr : K.Modt r) (i : ℕ) : K.Modt (r ^ i) :=
  hr.elim fun _ hb => (hb.pow i).modt

variable [∀ [Cur], SeminormedAddCommGroup F] {v : ℋ F} {w : ℋ (E × F)}

theorem Negl.prodMk (hx : K.Negl x) (hv : K.Negl v) : K.Negl (x, v) :=
  (hx.norm.add hv.norm).mono_norm (Ev.all (max_le_add_of_nonneg (norm_nonneg x) (norm_nonneg v)))

theorem Negl.fst (hw : K.Negl w) : K.Negl w.1 :=
  hw.mono_left (Ev.all (le_max_left ..))

theorem Negl.snd (hw : K.Negl w) : K.Negl w.2 :=
  hw.mono_left (Ev.all (le_max_right ..))

theorem Modt.prodMk (hx : K.Modt x) (hv : K.Modt v) : K.Modt (x, v) :=
  (hx.norm.add hv.norm).mono_norm (Ev.all (max_le_add_of_nonneg (norm_nonneg x) (norm_nonneg v)))

theorem Modt.fst (hw : K.Modt w) : K.Modt w.1 :=
  hw.mono_left (Ev.all (le_max_left ..))

theorem Modt.snd (hw : K.Modt w) : K.Modt w.2 :=
  hw.mono_left (Ev.all (le_max_right ..))

theorem Negl.ev_ball (hx : K.Negl (x - y)) (b : ℝ) :
    Ev (x ∈ ball y (K.val ^ b)) := by
  obtain ⟨a, ha⟩ := exists_lt b
  evt [(hx a).ev_lt (K.pow_mag b).lo ha] with h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)] at h
  exact mem_ball_iff_norm.mpr h

/-- Overspill from a monad to an internal closed ball. -/
theorem monad_overspill {p : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (p y)) :
    ∃ b : ℝ, Ev (∀ y ∈ closedBall x (K.val ^ b), p y) := by
  obtain ⟨b, hb⟩ := Negl.overspill (P := fun y : ℋ E => Ev (p y))
    (f := fun y => y - x) (by sati) h
  refine ⟨b, Ev.forall_dep.mpr fun y => Ev.imp_iff.mpr fun hy => ?_⟩
  exact hb y (Bd.of_le (hy.mono fun h => mem_closedBall_iff_norm.mp h))

theorem monad_nhds {p : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) := by
  obtain ⟨b, hb⟩ := monad_overspill (p := p) h
  evt [hb]
  exact eventually_of_mem (closedBall_mem_nhds x (Real.rpow_pos_of_pos K.pos b)) fun _ hy => hb _ hy

end Basic

section ConstantSpace
variable {U : Type*} [SeminormedAddCommGroup U] {u : ℋ U}

theorem Negl.cv (h : K.Negl u) : Cv u 0 := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Ev (dist u 0 < ε)
  evt [(h (-1)).ev_lt (K.const_mag hε.ne').lo (by norm_num)] with h
  rwa [Real.norm_of_nonneg hε.le, ← dist_zero_right] at h

theorem Modt.of_cv {u₀ : U} (h : Cv u u₀) : K.Modt u :=
  modt_of_bound (‖u₀‖+1)
    (h.norm.eventually (ge_mem_nhds (lt_add_of_pos_right _ zero_lt_one)))

theorem cv_transfer {v : ℋ U} {u₀ : U} (h : Cv u u₀) (hv : K.Negl (v - u)) : Cv v u₀ := by
  exact Cv.congr_ev (show Cv (v - u + u) u₀ from zero_add u₀ ▸ hv.cv.add h)
    (Ev.all (sub_add_cancel ..))

end ConstantSpace

variable
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
  [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
  [∀ [Cur], NormedAddCommGroup G] [∀ [Cur], NormedSpace ℝ G]
  [∀ [Cur], NormedAddCommGroup H] [∀ [Cur], NormedSpace ℝ H]
  {f g : ℋ (E → F)} {f' : ℋ (E → E →L[ℝ] F)} {m n : ℕ∞}

/-- Moderate first derivative gives power Lipschitz on a power ball. -/
theorem monad_mvt (hf : ∀ y : ℋ E, K.Negl (y - x) →
    Ev (HasFDerivAt f (f' y) y) ∧ K.Modt (f' y)) :
    ∃ a b : ℝ, Ev (∀ y ∈ closedBall x (K.val ^ a), ∀ z ∈ closedBall x (K.val ^ a),
      ‖f y - f z‖ ≤ K.val ^ b * ‖y - z‖) := by
  obtain ⟨b, hb⟩ := Modt.uniform (P := fun y : ℋ E => K.Negl (y - x))
    (f := f') (by sati) (fun y hy => (hf y hy).2)
  obtain ⟨a, ha⟩ := monad_overspill (K := K) (x := x)
    (p := fun y => HasFDerivAt f (f' y) y ∧ ‖f' y‖ ≤ K.val ^ b)
    (fun y hy => (hf y hy).1.and (hb y hy))
  refine ⟨a, b, ?_⟩
  evt [ha]
  intro y hy z hz
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (ha u hu).1.hasFDerivWithinAt) (fun u hu => (ha u hu).2)
    (convex_closedBall ..) hz hy

theorem monad_mvt_negl (hf : ∀ y : ℋ E, K.Negl (y - x) →
    Ev (HasFDerivAt f (f' y) y) ∧ K.Modt (f' y)) (hy : K.Negl (y - x)) :
    K.Negl (f y - f x) := by
  obtain ⟨a, b, h⟩ := monad_mvt hf
  apply ((K.pow_mag b).bd.modt.mul_negl hy.norm).mono_norm
  evt [h, hy.ev_ball a] with h hy
  exact h _ (ball_subset_closedBall hy) _
    (mem_closedBall_self (Real.rpow_nonneg K.pos.le _))

/-! ## Basic API -/

theorem PolyAt.transfer (hf : K.PolyAt n f x) (hy : K.Negl (y - x)) : K.PolyAt n f y :=
  fun z hz => hf z (hz.trans hy)

theorem PolyAt.lower (hf : K.PolyAt n f x) (hm : m ≤ n) : K.PolyAt m f x :=
  fun y hy i hi => hf y hy i (hi.trans hm)

theorem PolyAt.of_nat (h : ∀ i : ℕ, (i : ℕ∞) ≤ n → K.PolyAt i f x) : K.PolyAt n f x :=
  fun y hy i hi => h i hi y hy i le_rfl

theorem PolyAt.reg (hf : K.PolyAt n f x) (i : ℕ) (hi : (i : ℕ∞) ≤ n) :
    Ev (ContDiffAt ℝ i f x) :=
  (hf x Negl.refl i hi).1

theorem PolyAt.iter (hf : K.PolyAt n f x) (i : ℕ) (hi : (i : ℕ∞) ≤ n) :
    K.Modt (iteratedFDeriv ℝ i f x) :=
  (hf x Negl.refl i hi).2

theorem PolyAt.val (hf : K.PolyAt n f x) : K.Modt (f x) :=
  (hf.iter 0 zero_le).mono_left (Ev.all norm_iteratedFDeriv_zero.ge)

/-- Can change f by equality on the monad. -/
theorem PolyAt.congr (hf : K.PolyAt n f x)
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (f y = g y)) :
    K.PolyAt n g x := by
  intro y hy i hi
  obtain ⟨hreg, hb⟩ := hf y hy i hi
  have hfg : Ev (f =ᶠ[𝓝 y] g) :=
    monad_nhds (p := fun z => f z = g z) (fun z hz => h z (hz.trans hy))
  constructor
  · evt [hreg, hfg]
    exact hreg.congr_of_eventuallyEq hfg.symm
  · exact hb.congr (hfg.mono fun h => (h.iteratedFDeriv ℝ i).eq_of_nhds)

theorem PolyAt.of_zero
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (ContinuousAt f y) ∧ K.Modt (f y)) :
    K.PolyAt 0 f x := by
  intro y hy i hi
  obtain rfl : i = 0 := by simpa using hi
  refine ⟨?_, (h y hy).2.mono_left (Ev.all norm_iteratedFDeriv_zero.le)⟩
  evt [monad_nhds (p := fun z => ContinuousAt f z)
    (fun z hz => (h z (hz.trans hy)).1)] with h
  exact contDiffAt_zero.mpr ⟨_, h, fun _ hz => hz.continuousWithinAt⟩

theorem PolyAt.fderiv (hf : K.PolyAt n f x) (hm : m + 1 ≤ n) :
    K.PolyAt m (fderiv ℝ f) x := by
  intro y hy i hi
  obtain ⟨hr, hb⟩ := hf y hy (i+1) (by push_cast; exact (add_le_add_left hi _).trans hm)
  exact ⟨hr.mono fun h => h.fderiv_right (by simp),
    hb.mono_left (Ev.all norm_iteratedFDeriv_fderiv.le)⟩

/-- Upgrade regularity by exhibiting the derivative on the monad.
Moderateness of values need only be given at center: extend to the
monad via mean value. -/
theorem PolyAt.of_succ
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (HasFDerivAt f (f' y) y))
    (hv : K.Modt (f x)) (hf' : K.PolyAt n f' x) : K.PolyAt (n+1) f x := by
  have hd : K.PolyAt n (_root_.fderiv ℝ f) x :=
    hf'.congr fun y hy => (h y hy).mono fun h => h.fderiv.symm
  have h0 : K.PolyAt 0 f x := by
    refine of_zero fun y hy => ⟨(h y hy).mono (fun h => h.continuousAt), hv.transfer ?_⟩
    exact monad_mvt_negl (f' := f') (fun z hz => ⟨h z hz, (hf'.transfer hz).val⟩) hy
  intro y hy i hi
  cases i with
  | zero => exact h0 y hy 0 zero_le
  | succ i =>
    have hi : (i : ℕ∞) ≤ n := by simpa using hi
    constructor
    · have hn := monad_nhds (p := fun z => HasFDerivAt f (f' z) z) (x := y) (K := K)
        (fun z hz => h z (hz.trans hy))
      evt [hn, (hf'.transfer hy).reg i hi] with hn hc
      rw [Nat.cast_succ]
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, hn, fun _ hz => hz⟩, hc⟩
    · exact ((hd.transfer hy).iter i hi).mono_left (Ev.all norm_iteratedFDeriv_fderiv.ge)

theorem PolyAt.has (hf : K.PolyAt n f x) (hn : 1 ≤ n) :
    Ev (HasFDerivAt f (_root_.fderiv ℝ f x) x) ∧ K.Modt (_root_.fderiv ℝ f x) :=
  ⟨(hf.reg 1 hn).mono fun h => (h.differentiableAt (by simp)).hasFDerivAt,
    (hf.fderiv (m := 0) (by simpa using hn)).val⟩

theorem PolyAt.negl (hf : K.PolyAt n f x) (hn : 1 ≤ n)
    (hy : K.Negl (y - x)) : K.Negl (f y - f x) :=
  monad_mvt_negl (f' := _root_.fderiv ℝ f) (fun _ hz => (hf.transfer hz).has hn) hy

/-- Fixed smooth function, sequence converging to the point of smoothness. -/
theorem PolyAt.of_cv {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℋ U} {u : U} {f : U → V} (hf : ContDiffAt ℝ n f u) (hx : Cv x u) :
    K.PolyAt n f x := by
  intro y hy i hi
  have hc := cv_transfer hx hy
  have hi : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  exact ⟨hc.ev ((hf.of_le hi).eventually (by simp)),
    Modt.of_cv (hc.post (hf.continuousAt_iteratedFDeriv hi))⟩

/-! ## Composition -/

private theorem modt_prod {ι : Type*} (s : Finset ι) {f : ℋ (ι → ℝ)}
    (h : ∀ i, K.Modt (f i)) : K.Modt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (K.const_bd (1 : ℝ)).modt
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

section
variable {k : ℋ (F → G)}

/-- Composition given that f maps the monad of x into the monad of `f x`.
See also `comp` (automatic at positive order). -/
theorem PolyAt.comp_maps (hk : K.PolyAt n k (f x)) (hf : K.PolyAt n f x)
    (h : ∀ y : ℋ E, K.Negl (y - x) → K.Negl (f y - f x)) :
    K.PolyAt n (fun y => k (f y)) x := by
  intro y hy i hi
  have hf := hf.transfer hy
  have hk := hk.transfer (h y hy)
  have rf := hf.reg i hi
  have rk := hk.reg i hi
  constructor
  · evt [rf, rk]
    exact rk.comp y rf
  · -- Faà di Bruno: each term is moderate by a product of moderate norms.
    let term : ℋ (OrderedFinpartition i → (E [×i]→L[ℝ] G)) := fun c =>
      (ftaylorSeries ℝ k (f y)).compAlongOrderedFinpartition (ftaylorSeries ℝ f y) c
    have ht (c : OrderedFinpartition i) : K.Modt (term c) := by
      have hout := (hk.iter _ ((Nat.cast_le.mpr c.length_le).trans hi)).norm
      have hin := modt_prod Finset.univ (f := fun j => ‖iteratedFDeriv ℝ (c.partSize j) f y‖)
        (fun j => (hf.iter _ ((Nat.cast_le.mpr (c.partSize_le j)).trans hi)).norm)
      exact (hout.mul hin).mono_norm (Ev.all (c.norm_compAlongOrderedFinpartition_le ..))
    refine (Modt.sum (f := term) Finset.univ fun c _ => ht c).congr ?_
    evt [rf, rk]
    exact (iteratedFDeriv_comp rk rf le_rfl).symm

theorem PolyAt.comp (hk : K.PolyAt n k (f x)) (hf : K.PolyAt n f x) (hn : 1 ≤ n) :
    K.PolyAt n (fun y => k (f y)) x :=
  hk.comp_maps hf fun _ => hf.negl hn

@[elab_without_expected_type]
theorem PolyAt.thenPost (hf : K.PolyAt n f x) (hk : K.PolyAt n k (f x)) (hn : 1 ≤ n) :
    K.PolyAt n (fun y => k (f y)) x :=
  hk.comp hf hn

end

/-! ## Linear operations -/

theorem PolyAt.const {v : ℋ F} (hv : K.Modt v) : K.PolyAt n (fun _ => v) x := by
  intro y _ i _
  refine ⟨Ev.all contDiffAt_const, ?_⟩
  cases i with
  | zero => exact hv.mono_left (Ev.all norm_iteratedFDeriv_zero.le)
  | succ i => exact Modt.zero.congr (Ev.all (congrFun (iteratedFDeriv_succ_const i v) y).symm)

theorem PolyAt.zero : K.PolyAt n (fun _ => (0 : F)) x := PolyAt.const Modt.zero

/-- The identity, or the increment around a potentially non-moderate center. -/
theorem PolyAt.translation {t : ℋ (E → E)} (hx : K.Modt (t x))
    (h : ∀ y : ℋ E, K.Negl (y - x) → Ev (HasFDerivAt t (.id ℝ E) y)) :
    K.PolyAt n t x := by
  have hi : K.Modt (ContinuousLinearMap.id ℝ E) :=
    modt_of_bound 1 (Ev.all ContinuousLinearMap.norm_id_le)
  exact (PolyAt.of_succ (f' := fun _ => .id ℝ E) h hx (PolyAt.const (n := n) hi)).lower
    (le_self_add ..)

theorem PolyAt.id (hx : K.Modt x) : K.PolyAt n (fun y => y) x :=
  PolyAt.translation hx fun _ _ => Ev.all (hasFDerivAt_id _)

theorem PolyAt.increment : K.PolyAt n (fun y => y - x) x :=
  PolyAt.translation Negl.refl.modt fun _ _ => Ev.all ((hasFDerivAt_id _).sub_const x)

theorem PolyAt.add (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => f y + g y) x := by
  intro y hy i hi
  obtain ⟨rf, bf⟩ := hf y hy i hi
  obtain ⟨rg, bg⟩ := hg y hy i hi
  constructor
  · evt [rf, rg]
    exact rf.add rg
  · apply (bf.add bg).congr
    evt [rf, rg]
    exact (fun_iteratedFDeriv_add_apply rf rg).symm

theorem PolyAt.sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E → F)}
    (h : ∀ i ∈ s, K.PolyAt n (f i) x) : K.PolyAt n (fun y => ∑ i ∈ s, f i y) x := by
  have h' := seq_sum_induction (A := E → F) (f := f) (s := s)
    (fun f => K.PolyAt n f x) (fun hx hy => hx.add hy) PolyAt.zero h
  exact h'.congr fun _ _ => Ev.all (Finset.sum_apply ..)

open ContinuousLinearMap

theorem PolyAt.clm (hf : K.PolyAt n f x) {L : ℋ (F →L[ℝ] G)} (hL : K.Modt L) :
    K.PolyAt n (fun y => L (f y)) x := by
  intro y hy i hi
  obtain ⟨rf, bf⟩ := hf y hy i hi
  constructor
  · evt [rf]
    exact L.contDiff.contDiffAt.comp y rf
  · exact (hL.norm.mul bf.norm).mono_norm
      (rf.mono fun h => L.norm_iteratedFDeriv_comp_left h le_rfl)

theorem PolyAt.clm_unit (hf : K.PolyAt n f x) (L : ℋ (F →L[ℝ] G))
    (h : ∀ [Cur] (v : F), ‖L v‖ ≤ ‖v‖) :
    K.PolyAt n (fun y => L (f y)) x :=
  hf.clm (modt_of_bound 1 (Ev.all <|
    L.opNorm_le_bound zero_le_one (fun v => (h v).trans_eq (one_mul _).symm)))

theorem PolyAt.neg (hf : K.PolyAt n f x) : K.PolyAt n (fun y => -f y) x :=
  hf.clm_unit (-ContinuousLinearMap.id ℝ F) (fun v => (norm_neg v).le)

theorem PolyAt.sub (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => f y - g y) x :=
  (hf.add hg.neg).congr fun _ _ => Ev.all (sub_eq_add_neg ..).symm

theorem PolyAt.fst {u : ℋ (E → F × G)} (hu : K.PolyAt n u x) :
    K.PolyAt n (fun y => (u y).1) x :=
  hu.clm_unit (.fst ℝ F G) norm_fst_le

theorem PolyAt.snd {u : ℋ (E → F × G)} (hu : K.PolyAt n u x) :
    K.PolyAt n (fun y => (u y).2) x :=
  hu.clm_unit (.snd ℝ F G) norm_snd_le

theorem PolyAt.prodMk (hf : K.PolyAt n f x) {g : ℋ (E → G)} (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => (f y, g y)) x :=
  ((hf.clm_unit (.inl ℝ F G) (fun v => max_le le_rfl (by simp))).add
    (hg.clm_unit (.inr ℝ F G) (fun v => max_le (by simp) le_rfl))).congr
      fun y _ => Ev.all (Prod.ext (add_zero (f y)) (zero_add (g y)))

section
variable {ι : Type*} [Fintype ι] {V : ℋ (ι → Type*)}
  [∀ [Cur] i, NormedAddCommGroup (V i)] [∀ [Cur] i, NormedSpace ℝ (V i)]

theorem PolyAt.apply {f : ℋ (E → ∀ i, V i)} (hf : K.PolyAt n f x) (i : ι) :
    K.PolyAt n (fun y => f y i) x :=
  hf.clm_unit (.proj i) (fun v => norm_le_pi_norm v i)

/-- Apply this backwards to split into coordinates. -/
theorem PolyAt.pi {f : ℋ (E → ∀ i, V i)}
    (h : ∀ i, K.PolyAt n (fun y => f y i) x) : K.PolyAt n f x := by
  classical
  refine (PolyAt.sum (f := fun i y => Pi.single i (f y i)) Finset.univ
    (fun i _ => (h i).clm_unit (.single ℝ V i) (fun v => (Pi.norm_single v).le))).congr ?_
  intro y _
  evt []
  exact Finset.univ_sum_single (f y)

end

/-! ## Bilinear operations -/

theorem PolyAt.clm_apply {f : ℋ (E → F →L[ℝ] G)}
    (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => f y (g y)) x := by
  intro y hy i hi
  have hr := (hf y hy i hi).1.and (hg y hy i hi).1
  refine ⟨hr.mono fun h => h.1.clm_apply h.2, ?_⟩
  -- Majorize by the sum in the Leibniz bound; its terms are moderate.
  let w : ℋ (ℕ → ℝ) := fun j =>
    (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f y‖ * ‖iteratedFDeriv ℝ (i - j) g y‖
  have hw (j : ℕ) (hj : j ∈ Finset.range (i+1)) : K.Modt (w j) := by
    have hj : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 := (hf y hy j ((Nat.cast_le.mpr hj).trans hi)).2.norm
    have h2 := (hg y hy (i-j) ((Nat.cast_le.mpr (Nat.sub_le ..)).trans hi)).2.norm
    exact ((K.const_bd (i.choose j : ℝ)).modt.mul h1).mul h2
  refine (Modt.sum (f := w) _ hw).mono_norm ?_
  evt [hr]
  -- Work on a small open neighborhood to apply the bound.
  obtain ⟨s, h, hs, hys⟩ := _root_.mem_nhds_iff.mp ((hr.1.eventually (by simp)).and
    (hr.2.eventually (by simp)))
  have hf : ContDiffOn ℝ i f s := fun _ hu => (h hu).1.contDiffWithinAt
  have hg : ContDiffOn ℝ i g s := fun _ hu => (h hu).2.contDiffWithinAt
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hys, w] using
    norm_iteratedFDerivWithin_clm_apply (n := i) hf hg hs.uniqueDiffOn hys le_rfl

theorem PolyAt.bilinear (hf : K.PolyAt n f x) {g : ℋ (E → G)} (hg : K.PolyAt n g x)
    {B : ℋ (F →L[ℝ] G →L[ℝ] H)} (hB : K.Modt B) :
    K.PolyAt n (fun y => B (f y) (g y)) x :=
  (hf.clm hB).clm_apply hg

private theorem bounded_op (hf : K.PolyAt n f x) {g : ℋ (E → G)} (hg : K.PolyAt n g x)
    (B : ℋ (F →L[ℝ] G →L[ℝ] H)) (hB : ∀ [Cur], ‖B‖ ≤ 1) :
    K.PolyAt n (fun y => B (f y) (g y)) x :=
  hf.bilinear hg (modt_of_bound 1 (Ev.all hB))

theorem PolyAt.clm_comp {f : ℋ (E → G →L[ℝ] H)} {g : ℋ (E → F →L[ℝ] G)}
    (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => (f y).comp (g y)) x :=
  bounded_op hf hg (compL ℝ F G H) (norm_compL_le ..)

theorem PolyAt.smul {R : ℋ (Type*)} [∀ [Cur], NormedRing R]
    [∀ [Cur], NormedAlgebra ℝ R] [∀ [Cur], Module R F]
    [∀ [Cur], IsBoundedSMul R F] [∀ [Cur], IsScalarTower ℝ R F]
    {f : ℋ (E → R)} (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => f y • g y) x :=
  bounded_op hf hg (lsmul ℝ R) opNorm_lsmul_le

theorem PolyAt.mul {R : ℋ (Type*)} [∀ [Cur], NonUnitalNormedRing R]
    [∀ [Cur], NormedSpace ℝ R] [∀ [Cur], IsScalarTower ℝ R R]
    [∀ [Cur], SMulCommClass ℝ R R]
    {f g : ℋ (E → R)} (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => f y * g y) x :=
  bounded_op hf hg (ContinuousLinearMap.mul ℝ R) (opNorm_mul_le ..)

theorem PolyAt.uc {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℋ (U → V)} {x : ℋ U} (hf : K.PolyAt n f x) : UCAt n f x :=
  fun i hi => hf.reg i hi

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
