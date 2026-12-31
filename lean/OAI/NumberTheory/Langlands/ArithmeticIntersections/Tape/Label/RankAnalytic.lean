module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossAlignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.Horizon
import Mathlib.NumberTheory.Chebyshev
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich

/-!
# Rank theorem, analytic part

Here we deduce probe and interpolation from an arithmetic input, the
single-slot charge inequality.

* First, we formulate a point test. If at a given distant time and a
  fixed label the horizon of the profile exceeds width, then the
  kernel seen on a narrow band near this label is small.
* The point test gives the probe property at once.
* With the horizon law and mass bigger than width, compactness extends
  smallness to every label. By testing enough narrow bands to cover
  one period of a big prime we deduce vanishing of the kernel.
  This variation avoids assuming maximal rank in the finish.
* Conversely (to prove the point test), we use the charge inequality
  with a separator profile piercing the given slot near our label.
  The arithmetic bound uses alignment payments. Here we exhibit
  the required payments by oscillation, deducing smallness from
  the cheapness of narrow separators.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {f : Profile G} {w : ℝ}

/-!
## The single-slot charge inequality

An interface between arithmetic and analytic parts of interpolation.

Suppose translating the regular source profile F by each retained prime,
on some finite sum, covers the target separator with duration surplus D.
If these surpluses total (on average) more than width, the rank of the
source kernel as seen on the target label-cell is paid for. The bound
uses the separator's cost and a source cost which decays after dividing
by frequency.
-/

@[expose] public section

def SingleCharge (l : t.Label G) (m : PrimeMotion P G) : Prop :=
  ∀ {w}, 0 ≤ w → ∀ {F}, l.Regular F →
    ∃ C : ℝ, ∀ {B : Box L} {K U : Set G} {c Q}, l.IsSeparator B K U c Q → MeasurableSet K →
    ∀ {q}, q ∈ t.uses → B.age * logPrime q ≤ w →
    ∀ (s : Finset Nat.Primes) (D : Nat.Primes → G → ℝ), (∀ p, Continuous (D p)) →
      (∀ p ∈ s, p ∈ m.retained → ∀ e, 0 < D p (m.h p e) →
        Aligned p (m.alpha p e) (B.band.lower * D p (m.h p e)) F Q) →
    ∀ {ε : ℝ}, 0 ≤ ε →
      w * Real.exp B.band.len + ε ≤ ∑ p ∈ s, ∫ g, D p g ∂m.measure p →
      gap ((t.evG B w).push (l.kernel w F)) (l.cell B w Kᶜ) * ε ≤
        B.age * (t.mult * (c + B.age * logPrime q * Real.exp B.band.len))
        + C / B.band.lower

end

/-!
## One-point evanescence test

For distant slots around a fixed label g, if the cost Df of the
translates exceeds w with a fixed slack, then the tape kernel uses
an evanescent fraction of the slot near g.
-/

section

/-- Horizon on a translate of a profile. -/
def echo (m : PrimeMotion P G) (f : Profile G) (g : G) : ℝ → ℝ :=
  horizonSum m.measure (fun z => f ((1,g)*z⁻¹))

def PointTest (l : t.Label G) (m : PrimeMotion P G) : Prop :=
  ∀ {f : Profile G} {w}, Continuous f.toFun → 0 < w →
  ∀ (g : G) {ε : ℝ}, 0 < ε →
    ∃ K ∈ 𝓝 g, MeasurableSet K ∧
     ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ η > (0 : ℝ),
     ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ y in atTop, w + ε ≤ echo m f g y →
      ∀ B : Box L, B.band.lo = y → B.band.len = x → B.age = a →
      gap ((t.evG B w).push (l.kernel w f)) (l.cell B w Kᶜ) ≤ a * η

end

/-! Consequences of the point test. -/

section

variable (h : l.PrePhase m)
include h

lemma PointTest.probe (pt : l.PointTest m) : l.Probe m := by
  intro w hw f hf F hF ep ε he
  obtain ⟨K, nh, ms, bd⟩ := pt hf hw 1 he
  have mk : 0 < (haarProb G).real K := ENNReal.toReal_pos
    ((haarProb G).measure_pos_of_mem_nhds nh).ne' (measure_ne_top _ _)
  obtain ⟨x, ⟨hx, xL⟩, ux, bx⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT h.tape.pos)).and (ep.and bd)).exists
  let k := t.mult * x * (haarProb G).real K
  have hk : 0 < k := mul_pos (mul_pos h.tape.mult_pos hx) mk
  obtain ⟨a, ha, ua, ba⟩ := ((eventually_mem_nhdsWithin).and
    (ux.and (bx (k/2) (half_pos hk)))).exists
  change 0 < a at ha
  filter_upwards [ua, hF ba] with y uy by'
  by_contra! lt
  have cost : w + ε ≤ echo m f 1 y := by simpa [echo, show ((1,1) : TimeGroup G) = 1 from rfl] using lt.le
  let B : Box L := ⟨⟨y,y+x, by linarith, by linarith⟩,a,ha⟩
  have len : B.band.len = x := by simp [B, FBand.len]
  specialize by' cost B rfl len rfl
  rw [uy B rfl len rfl, gap, top_inf_eq, h.label.cell_rank _ _ ms.compl,
    measureReal_compl ms, probReal_univ] at by'
  have top : rk (⊤ : (t.S B w).Cut) = (t.S B w).rank := Sb.rk_top _
  rw [top, h.tape.rankS, Box.mass, len] at by'
  have age : B.age = a := rfl
  rw [age] at by'
  dsimp [k] at *
  linarith only [by', mul_pos ha hk]

omit h

lemma gap_inf {α : Type*} [Lattice α] [Ranked α] (x y z : α) :
    gap x (y ⊓ z) ≤ gap x y + gap x z := by
  simpa using (le_add_of_nonneg_left (gap_nonneg _ _)).trans
    (gap_sup_add_gap_inf x x y z)

variable [SecondCountableTopology G]

lemma tendsto_echo (hz : m.Horizon) (hf : Continuous f.toFun) (g : G) :
    Tendsto (echo m f g) atTop (𝓝 f.mass) := by
  let e := (Homeomorph.inv (TimeGroup G)).trans (.mulLeft (1,g))
  have := hz _ (hf.comp e.continuous) (f.hasCompactSupport.comp_homeomorph e)
  have eq : f.toFun ∘ e = fun z => f ((1,g)*z⁻¹) := by
    ext z
    simp [e]
  rw [eq] at this
  rw [integral_inv_eq_self (fun z => f ((1,g)*z)), integral_mul_left_eq_self] at this
  exact this

include h

lemma PointTest.rank_bound (pt : l.PointTest m) (hz : m.Horizon)
    (hf : Continuous f.toFun) (hw : 0 < w) (lt : w < f.mass) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ y in atTop,
        ∀ B : Box L, B.band.lo = y → B.band.len = x → B.age = a →
          rk ((t.evG B w).push (l.kernel w f)) ≤ a * η := by
  let ok (K : Set G) := MeasurableSet K ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ y in atTop,
        ∀ B : Box L, B.band.lo = y → B.band.len = x → B.age = a →
          gap ((t.evG B w).push (l.kernel w f)) (l.cell B w Kᶜ) ≤ a * η
  suffices ∃ K, univ ⊆ K ∧ ok K by
    obtain ⟨K,u,_,e⟩ := this
    rw [univ_subset_iff.mp u, compl_univ] at e
    have bot (A : R.Bundle) : rk (⊥ : A.Cut) = 0 := Sb.rk_bot _
    simpa only [h.label.cell_empty, gap, inf_bot_eq, bot, sub_zero] using e
  have point (g : G) : ∃ K ∈ 𝓝 g, ok K := by
    obtain ⟨K,n,hK,a⟩ := pt hf hw g (show 0 < (f.mass - w)/2 by linarith)
    refine ⟨K,n,hK,?_⟩
    filter_upwards [a] with x hx
    intro η he
    filter_upwards [hx _ he] with b hb
    have gt : w + (f.mass - w)/2 < f.mass := by linarith
    filter_upwards [hb, (tendsto_echo hz hf g).eventually (lt_mem_nhds gt)] with y hy hcost
    exact hy (le_of_lt hcost)
  apply isCompact_univ.induction_on (p := fun s => ∃ K, s ⊆ K ∧ ok K)
  · obtain ⟨K,_,k⟩ := point 1
    exact ⟨K,empty_subset _,k⟩
  · rintro _ _ i ⟨K,j,k⟩
    exact ⟨K,i.trans j,k⟩
  · rintro _ _ ⟨K,i,hK,k⟩ ⟨U,j,hU,u⟩
    refine ⟨K ∪ U, union_subset_union i j, hK.union hU, ?_⟩
    filter_upwards [k,u] with x kx ux
    intro η he
    filter_upwards [kx _ (half_pos he), ux _ (half_pos he)] with a ka ua
    filter_upwards [ka,ua] with y ky uy
    intro B lo len age
    rw [compl_union, h.label.inter _ _ hK.compl hU.compl]
    exact (gap_inf _ _ _).trans (((add_le_add (ky B lo len age) (uy B lo len age))).trans
      (by rw [← mul_add, add_halves]))
  · intro g _
    obtain ⟨K,n,k⟩ := point g
    exact ⟨K,mem_nhdsWithin_of_mem_nhds n,K,subset_rfl,k⟩

end

/-!
## Period tiling

Apply the point test bounds to equal tiles covering a period
of huge retained prime. The age is proportional to the inverse period.
The period axiom now bounds the entire kernel, forcing zero when
mass exceeds width.
-/

section

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
private lemma split_slab {y z s a : ℝ} (ha : 0 ≤ a) :
    slab (G := G) y z a ≤ slab y s a ⊔ slab s z a := by
  intro x
  by_cases h : 0 < slab y z a x
  · obtain ⟨⟨l,r⟩,b⟩ := (le_slab ha).mp le_rfl x h
    refine b.trans ?_
    rcases le_or_gt x.1.toAdd s with p|p
    · apply le_max_of_le_left
      rw [bar_mem _ _ ⟨⟨l,p⟩,mem_univ _⟩,max_eq_left ha]
    · apply le_max_of_le_right
      rw [bar_mem _ _ ⟨⟨p,r⟩,mem_univ _⟩,max_eq_left ha]
  exact (le_of_not_gt h).trans (nonneg_apply _ _)

private lemma gap_bot {C : Ac} [Abel C] [Measured C] {X : C.Obj} (S : Sb X) :
    gap S ⊥ = rk S := by rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero]

variable [LengthComplete R.G] (h : l.PrePhase m)
include h

private lemma tile_gap (hw : 0 ≤ w) (S : (t.T w).Cut)
    {a x y k : ℝ} (ha : 0 < a) (hx : 0 < x) (small : x ≤ L)
    (bd : ∀ B : Box L, y ≤ B.band.lo → B.band.len = x → B.age = a →
      rk ((t.evG B w).push S) ≤ k)
    (n : ℕ) :
    gap S (l.kernel w (slab y (y + n*x) a)) ≤ n * k := by
  have K := h.label.kernel_laws h.tape hw
  induction n with
  | zero =>
    have e : slab (G := G) y y a = 0 := by
      ext z
      rw [bar_notMem]
      · rfl
      · rintro ⟨m,_⟩
        exact (not_lt_of_ge m.2) m.1
    rw [Nat.cast_zero, zero_mul, zero_mul, add_zero, e, K.zero]
    exact gap_nonpos.mpr le_top
  | succ n ih =>
    let z := y + n*x
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_mul, one_mul]
    refine (gap_anti_right (K.anti (split_slab (s := z) ha.le)) _).trans ?_
    rw [K.sup]
    refine (gap_inf _ _ _).trans (add_le_add ih ?_)
    let B : Box L := ⟨⟨z,z+x, by linarith, by linarith⟩,a,ha⟩
    change gap S (l.kernel w B.profile) ≤ _
    rw [h.label.kernel_profile h.tape hw, ← Mor.pull_bot, ← Mor.gap_gc, gap_bot]
    exact bd B (le_add_of_nonneg_right (by positivity)) (by simp [B,FBand.len]) rfl

private lemma period_tile_bound (hw : 0 ≤ w) (S : (t.T w).Cut)
    {a x y η : ℝ} (ha : 0 < a) (hx : 0 < x) (small : x ≤ L) (he : 0 ≤ η)
    {p} (hp : p ∈ t.uses) (long : x ≤ logPrime p) (width : w = a * logPrime p)
    (bd : ∀ B : Box L, y ≤ B.band.lo → B.band.len = x → B.age = a →
      rk ((t.evG B w).push S) ≤ a * (x * η)) :
    rk S ≤ 2 * w * η := by
  let n := ⌈logPrime p / x⌉₊
  have low : logPrime p ≤ n * x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have high : ↑n * x ≤ 2 * logPrime p := by
    rw [← le_div_iff₀ hx, show 2 * logPrime p = logPrime p + logPrime p by ring, add_div]
    exact (Nat.ceil_lt_add_one (div_nonneg (hx.le.trans long) hx.le)).le.trans
      (add_le_add le_rfl ((one_le_div hx).mpr long))
  rw [← gap_bot S, ← h.label.kernel_period h.tape hp
    (show y + logPrime p - y = logPrime p by ring) ha width]
  refine (gap_anti_right ((h.label.kernel_laws h.tape hw).anti
    (slab_mono le_rfl (by gcongr) le_rfl ha.le)) _).trans
    ((tile_gap h hw S ha hx small bd n).trans ?_)
  apply le_of_eq_of_le (show ↑n * _ = a * (n*x) * η by ring)
  rw [width, mul_left_comm 2]
  gcongr

variable [SecondCountableTopology G]

lemma PointTest.rank_vanish (pt : l.PointTest m) (hz : m.Horizon)
    (hf : Continuous f.toFun) (hw : 0 < w) (lt : w < f.mass) :
    rk (l.kernel w f) ≤ 0 := by
  obtain ⟨x, ⟨hx,small⟩, b⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT h.tape.pos)).and
    (pt.rank_bound h hz hf hw lt)).exists
  apply le_of_forall_pos_le_add
  intro ε he
  let η := ε / (2*w)
  have pos : 0 < 2*w := by positivity
  have he' : 0 < η := div_pos he pos
  obtain ⟨δ,hd,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (b _ (mul_pos hx he'))
  obtain ⟨p,hp,large⟩ := h.tape.exists_large (max x (w/δ))
  obtain ⟨long,cheap⟩ := max_lt_iff.mp large
  let a := w / logPrime p
  have hp' := hx.trans long
  have ha : 0 < a := div_pos hw hp'
  have small' : a < δ := by
    rw [div_lt_iff₀ hd, mul_comm] at cheap
    exact (div_lt_iff₀ hp').mpr cheap
  obtain ⟨y, bd⟩ := eventually_atTop.mp (j ⟨ha,small'⟩)
  rw [zero_add, ← mul_div_cancel₀ ε pos.ne']
  exact period_tile_bound h hw.le _ ha hx small he'.le hp long.le
    (div_mul_cancel₀ w hp'.ne').symm (fun B le => bd _ le B rfl)

lemma PointTest.interpolates (pt : l.PointTest m) (hz : m.Horizon) :
    l.Interpolates := by
  intro w hw
  have K := h.label.kernel_laws h.tape hw
  have dense : Dense {f : Profile G | Continuous f.toFun} := by
    intro f
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨g,c,j⟩ := approx_continuous f he
    exact ⟨g,c,(dist_comm ..).trans_lt j⟩
  let good := {f | rk (l.kernel w f) = t.mult * max (w - f.mass) 0}
  have closed : IsClosed good := by
    exact isClosed_eq (continuous_rk.comp K.continuous) (continuous_const.mul
      ((continuous_const.sub continuous_mass).max continuous_const))
  have ok : {f : Profile G | Continuous f.toFun} ⊆ good := by
    intro f hf
    change rk (l.kernel w f) = _
    have top {u} (hu : 0 ≤ u) : rk (⊤ : (t.T u).Cut) = t.mult * u :=
      Eq.trans (Sb.rk_top _) (h.tape.rank hu)
    rw [show max (w - f.mass) 0 = w - min w f.mass by
      cases min_cases w f.mass <;> cases max_cases (w - f.mass) 0 <;> linarith]
    apply le_antisymm
    · have cod : t.mult * min w f.mass ≤ gap ⊤ (l.kernel w f) := by
        apply le_of_tendsto ((show Tendsto (fun u : ℝ => u) (𝓝[<] min w f.mass)
            (𝓝 (min w f.mass)) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _)
        filter_upwards [eventually_mem_nhdsWithin] with u hu
        obtain ⟨uw,um⟩ := lt_min_iff.mp (show u < min w f.mass from hu)
        rcases le_or_gt u 0 with hu|hu
        · exact (mul_nonpos_of_nonneg_of_nonpos K.nonneg hu).trans (gap_nonneg _ _)
        obtain ⟨p,hp,_⟩ := h.tape.exists_large 0
        refine le_trans ?_ (gap_mono_left
          (show (t.radTG p u w).push ⊤ ≤ ⊤ from le_top) _)
        rw [Mor.gap_gc,h.label.kernel_rad_pull h.tape hp hu.le uw.le,
          gap,top_inf_eq,top hu.le]
        linarith only [pt.rank_vanish h hz hf hu um]
      rw [gap, top_inf_eq, top hw] at cod
      linarith
    · rcases le_total w f.mass with le|le
      · rw [min_eq_left le, sub_self, mul_zero]
        exact (gap_nonneg _ _).trans_eq (gap_bot _)
      · have := K.rank_le f
        rw [top hw] at this
        rw [min_eq_right le]
        linarith
  exact fun f => closure_minimal ok closed (dense f)

end

/-! Payments in the point test. -/

section

open Multiplicative

/-- Candidate durations, per unit lower frequency. -/
def payment (f : Profile G) (g : G) (γ y : ℝ) (p : Nat.Primes) (h : G) : ℝ :=
  deltaPrime p * (f ((1,g) * (ofAdd (logPrime p - y),h)⁻¹) - γ)

omit [BorelSpace G] [CompactSpace G] in
lemma continuous_payment (hf : Continuous f.toFun) (g : G) (γ y : ℝ) (p : Nat.Primes) :
    Continuous (payment f g γ y p) := by
  unfold payment
  fun_prop

private lemma window_bound (c : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ y in atTop, ∑ p ∈ primeWindow y c, deltaPrime p ≤ C := by
  refine ⟨Real.log 4 * Real.exp (c+c),
    mul_pos (Real.log_pos (by norm_num)) (Real.exp_pos _),
    Eventually.of_forall fun y => ?_⟩
  let X := Real.exp (y+c)
  have pe (p : Nat.Primes) : Real.exp (logPrime p) = (p : ℕ) :=
    Real.exp_log (by exact_mod_cast p.property.pos)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (y-c))
  rw [Finset.mul_sum, mul_left_comm (Real.exp (y-c)),← Real.exp_add,show y-c + (c+c) = y+c by ring]
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le)
  refine le_trans (b := ∑ p ∈ primeWindow y c, logPrime p) (Finset.sum_le_sum ?_) ?_
  · intro p hp
    have le := (abs_le.mp (mem_primeWindow.mp hp)).1
    rw [deltaPrime,mul_comm,div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast p.property.pos),
      ← pe]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (logPrime_pos p).le
  · let s := primeWindow y c
    have sub : s.image Subtype.val ⊆ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
      have le := (abs_le.mp (mem_primeWindow.mp hp')).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos, Nat.le_floor ?_⟩,
        p.property⟩
      exact (pe p).symm.trans_le (Real.exp_le_exp.mpr (by linarith : _ ≤ y+c))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)))
    erw [Finset.sum_image Subtype.val_injective.injOn]
    exact le_rfl

private lemma pay_term (hm : m.Valid) (hf : Continuous f.toFun) (g : G)
    (p : Nat.Primes) (y : ℝ) {γ : ℝ} (pos : 0 < γ) :
    horizonTerm m.measure (fun z => f ((1,g)*z⁻¹)) y p ≤
      (∫ h, payment f g γ y p h ∂m.measure p) + deltaPrime p * γ := by
  unfold horizonTerm payment
  by_cases hp : p ∈ m.retained
  · have prob : IsProbabilityMeasure (m.measure p) := by
      rw [m.measure_of_mem hp, m.law_eq_map p (hm.measurable p).aemeasurable]
      exact (Measure.isProbabilityMeasure_map_iff (hm.measurable p).aemeasurable).mpr inferInstance
    rw [integral_const_mul, integral_sub _ (integrable_const _), integral_const,
      probReal_univ, one_smul, mul_sub, sub_add_cancel]
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · apply HasCompactSupport.of_compactSpace
  rw [m.measure_of_notMem hp]
  simpa using mul_nonneg (deltaPrime_pos p).le pos.le

lemma payment_approx (hm : m.Valid) (hf : Continuous f.toFun)
    (g : G) {ε : ℝ} (he : 0 < ε) :
    ∃ γ > (0 : ℝ), ∀ᶠ y in atTop, ∃ s : Finset Nat.Primes,
      echo m f g y - ε ≤ ∑ p ∈ s, ∫ h, payment f g γ y p h ∂m.measure p := by
  obtain ⟨c,b⟩ := exists_time_bound f.hasCompactSupport
  have b' : ∀ z : TimeGroup G, f ((1,g)*z⁻¹) ≠ 0 → |z.1.toAdd| ≤ c := by
    intro z h
    simpa using b _ h
  obtain ⟨C,pos,j⟩ := window_bound c
  have pg := div_pos he pos
  refine ⟨ε/C,pg,?_⟩
  filter_upwards [j] with y hy
  use primeWindow y c
  rw [echo, horizonSum_eq_sum b', sub_le_iff_le_add]
  refine (Finset.sum_le_sum (fun p _ => pay_term hm hf g p y pg)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  gcongr
  exact (mul_le_mul_of_nonneg_right hy pg.le).trans_eq (mul_div_cancel₀ _ pos.ne')

end

/-!
## Uniform aperture

Translate a continuous profile (regular minorant) to the target
by a prime motion. Around a fixed target label, for all sufficiently
narrow bands of short age, a duration based on the profile minus a
small constant guarantees alignment.
-/

section

open Multiplicative

lemma PrePhase.minorant [LengthComplete R.G] (h : l.PrePhase m)
    (hf : Continuous f.toFun) {ε : ℝ} (he : 0 < ε) :
    ∃ F, l.Regular F ∧ F ≤ f ∧ ∀ z, f z - ε ≤ F z := by
  have c : Continuous (fun x : ℝ => max (x-ε) 0) := by fun_prop
  let φ : Profile G := ⟨_,f.isSignal.map c (by simp [he.le]),fun _ => le_max_right ..⟩
  have ts : tsupport φ.toFun ⊆ {z | ε ≤ f z} := by
    apply closure_minimal _ (isClosed_le continuous_const hf)
    intro z hz
    change ε ≤ f z
    contrapose! hz
    simpa [Function.mem_support, φ] using hz.le
  have gap (z) (hz : z ∈ tsupport φ.toFun) : φ z < f z :=
    max_lt (by linarith) (he.trans_le (ts hz))
  obtain ⟨F,reg,_,lb,ub⟩ := h.separation.sandwich h.label h.tape (f := φ)
    (c.comp hf).upperSemicontinuous hf.lowerSemicontinuous gap
  exact ⟨F,reg,ub,fun z => (le_max_left ..).trans (lb z)⟩

omit [CompactSpace G] [BorelSpace G] in
private lemma osc (hf : Continuous f.toFun) {ε : ℝ} (he : 0 < ε) (g : G) :
    ∃ U, IsOpen U ∧ g ∈ U ∧ ∃ δ > (0 : ℝ), ∀ h ∈ U, ∀ x ∈ Ioo 0 δ, ∀ z,
      f z - ε ≤ f ((ofAdd x,h*g⁻¹)*z) := by
  have op : IsOpen {p : TimeGroup G × (ℝ × G) |
      f p.1 - ε < f ((ofAdd p.2.1, p.2.2*g⁻¹)*p.1)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨s,t,_,ot,is,it,b⟩ := generalized_tube_lemma f.hasCompactSupport
    (isCompact_singleton (x := (0,g))) op (by
      rintro ⟨z,w⟩ ⟨-,hw⟩
      obtain rfl := mem_singleton_iff.mp hw
      simp [show ((1,1) : TimeGroup G) = 1 from rfl, he])
  obtain ⟨u,U,ou,h0,ouv,hg,i⟩ := mem_nhds_prod_iff'.mp (ot.mem_nhds (it rfl))
  obtain ⟨δ,pos,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds h0))
  refine ⟨U,ouv,hg,δ,pos,fun h hh x hx z => ?_⟩
  by_cases hz : f z = 0
  · exact (show f z - ε ≤ 0 by linarith).trans (nonneg_apply ..)
  exact le_of_lt (@b (z,x,h) ⟨is (subset_tsupport _ hz),i ⟨j hx,hh⟩⟩)

omit [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
private lemma aperture_lower (m : PrimeMotion P G) (p : Nat.Primes) (e : P.Eval p)
    (z : TimeGroup G) {y : ℝ} (hy : y < (z * m.alpha p e).1.toAdd) :
    Real.exp y * deltaPrime p ≤ aperture p z (z * m.alpha p e) := by
  have pos : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have eq : ∀ a, Real.exp a * deltaPrime p = logPrime p * Real.exp (a-logPrime p) := by
    intro a; rw [Real.exp_sub, deltaPrime, logPrime, Real.exp_log pos]; ring
  rw [eq, aperture]
  apply mul_le_mul_of_nonneg_left _ (logPrime_pos p).le
  apply le_min
  · exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mpr hy.le)
  · exact Real.exp_le_exp.mpr (by linarith [logPrime_pos p])

lemma payment_align (l : t.Label G) (m : PrimeMotion P G) (hf : Continuous f.toFun)
    (g : G) {γ : ℝ} (pos : 0 < γ) {F : Profile G} (low : ∀ z, f z - γ/3 ≤ F z) :
    ∃ U, IsOpen U ∧ g ∈ U ∧ ∃ δ > (0 : ℝ),
    ∀ {B : Box L} {K c Q}, l.IsSeparator B K U c Q →
      B.band.len ≤ δ → B.age ≤ γ/3 →
      ∀ (p : Nat.Primes) (e : P.Eval p),
        let d := payment f g γ B.band.lo p (m.h p e)
        0 < d → Aligned p (m.alpha p e) (B.band.lower * d) F Q := by
  obtain ⟨U,o,i,δ,hd,b⟩ := osc hf (show 0 < γ/3 by linarith) g
  refine ⟨U,o,i,δ,hd,?_⟩
  intro B K c Q sep short age p e d pd z hz
  let r := z * m.alpha p e
  obtain ⟨⟨lo,hi⟩,hr,bq⟩ := sep.bound_interior r hz.ne'
  have x : r.1.toAdd - B.band.lo ∈ Ioo 0 δ :=
    ⟨sub_pos.mpr lo,lt_of_lt_of_le (by unfold FBand.len; linarith only [hi]) short⟩
  let z' := (1,g) * (ofAdd (logPrime p - B.band.lo), m.h p e)⁻¹
  have eq : (ofAdd (r.1.toAdd - B.band.lo), r.2 * g⁻¹)*z' = z := by
    apply Prod.ext
    · apply toAdd.injective
      simp [r,PrimeMotion.alpha,z']
    · simp [r,PrimeMotion.alpha,z',mul_assoc]
  specialize b _ hr _ x z'
  rw [eq] at b
  have gain : f z' - γ ≤ F z - Q r := by linarith only [low z,b,bq,age]
  have gp : 0 < f z' - γ := pos_of_mul_pos_right pd (deltaPrime_pos p).le
  calc
    _ = (f z' - γ) * (B.band.lower * deltaPrime p) := by
      change _ * (_ * (f z' - γ)) = _
      ring
    _ ≤ _ := mul_le_mul gain (aperture_lower m p e z lo)
      (mul_nonneg B.band.lower_pos.le (deltaPrime_pos _).le) (gp.le.trans gain)

end

/-! Derive the point test from the single-slot charge. -/

section

variable [LengthComplete R.G] [T2Space G]

private lemma small_age {c : ℝ → ℝ} (tc : Tendsto c (𝓝[>] 0) (𝓝 0))
    {ε w : ℝ} (he : 0 < ε) (hw : 0 < w) (x M l C : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), a*l ≤ w ∧ ∀ᶠ y in atTop,
      a * (M * (c a + a*l*Real.exp x)) + C / Real.exp y ≤ a*ε := by
  have ta : Tendsto (fun a => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u : Tendsto (fun a => M * (c a + a*l*Real.exp x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tc.add ((ta.mul_const l).mul_const (Real.exp x))).const_mul M
  filter_upwards [eventually_mem_nhdsWithin,
    (ta.mul_const l).eventually (gt_mem_nhds (show 0*l < w by simpa)),
    u.eventually (gt_mem_nhds he)] with a ha le b
  refine ⟨le_of_lt le,?_⟩
  have ty := (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_exp_atTop
  exact (ty.const_add _).eventually (ge_mem_nhds (by
    rw [add_zero]
    exact mul_lt_mul_of_pos_left b ha))

lemma SingleCharge.pointTest (h : l.PrePhase m) (sc : l.SingleCharge m) :
    l.PointTest m := by
  intro f w hf hw g ε he
  have ep : 0 < ε/3 := by linarith
  obtain ⟨γ,hg,approx⟩ := payment_approx h.motion hf g ep
  have pg : 0 < γ/3 := by linarith
  obtain ⟨F,reg,le,low⟩ := h.minorant hf pg
  obtain ⟨U,o,i,δ,hd,align⟩ := payment_align l m hf g hg low
  obtain ⟨K,n,k,sub⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds i)
  obtain ⟨d,pd,sep⟩ := h.separation K U k.isCompact o sub
  obtain ⟨C,bd⟩ := sc hw.le reg
  obtain ⟨q,hq,_⟩ := h.tape.exists_large 0
  refine ⟨K,n,k.measurableSet,?_⟩
  have tx : Tendsto (fun x => w * Real.exp x) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((Real.continuous_exp.tendsto 0).const_mul w)
  filter_upwards [Ioc_mem_nhdsGT hd,Ioc_mem_nhdsGT pd,
    tx.eventually (ge_mem_nhds (show w < w + ε/3 by linarith))]
      with x xδ xd pen
  change w * Real.exp x ≤ w + ε/3 at pen
  obtain ⟨c,tc,sp⟩ := sep x xd.1 xd.2
  intro η pe
  filter_upwards [Ioc_mem_nhdsGT pg, small_age tc (mul_pos pe ep) hw x t.mult (logPrime q) C]
    with a ag sm
  filter_upwards [approx,sm.2] with y sy cheap
  intro big B lo len age
  subst x a y
  obtain ⟨s,pay⟩ := sy
  obtain ⟨Q,is⟩ := sp B rfl
  refine (gap_mono_left ((t.evG B w).push_mono
    ((h.label.kernel_laws h.tape hw.le).anti le)) _).trans ?_
  apply le_of_mul_le_mul_right _ ep
  rw [mul_assoc B.age]
  exact le_trans (bd is k.measurableSet hq sm.1 s _
    (continuous_payment hf g γ B.band.lo)
    (fun p _ _ => align is xδ.2 ag.2 p) ep.le (le_trans (by linarith only [pen,big]) pay))
    cheap

end

public lemma fromCharge [LengthComplete R.G] [T2Space G]
    [SecondCountableTopology G] (h : l.PrePhase m) (sc : l.SingleCharge m) :
    l.Probe m ∧ (m.Horizon → l.Interpolates) :=
  have pt : l.PointTest m := sc.pointTest h
  ⟨pt.probe h,pt.interpolates h⟩

public lemma returnWindow_bound (c : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ y in atTop, ∑ p ∈ returnWindow y (Icc (-c) c), deltaPrime p ≤ C :=
  window_bound c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
