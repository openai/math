module

import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Octave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Landmarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.RecordGeometry
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Exact digit price
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

open Copy Tensor Classical

def mast (o : Octave p) (v : Plane) :=
  o.band.indicator (fun q => |⟪v,q⟫|)

section
omit [VerticalSystem] [Fact p.Prime]
variable (o : Octave p)

lemma mast_nonneg (v q) : 0 ≤ mast o v q :=
  Set.indicator_nonneg (fun _ _ => abs_nonneg _) _

lemma mast_depth (v) : IsDepth (mast o v) :=
  (IsDepth.of_continuous (by fun_prop)).indicator isOpen_slab

lemma mast_int (v) : Integrable (mast o v) (Λ Plane) :=
  (integrable_indicator_iff measurableSet_slab).mpr (o.inner v).abs

end

omit [VerticalSystem] [Finite D] in
lemma mast_bill (o : Octave p) (A : Axes p D) (v : Plane) :
    (∫⁻ q, A.mass * ENNReal.ofReal (mast o v q) ∂Λ Plane) =
    ENNReal.ofReal (meanWidth {v,-v} * Real.log (Nat.card D)) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have e : (fun q => |⟪v,q⟫|) = suppFun {v,-v} := by
    funext q
    rw [suppFun_pair,inner_neg_right,real_inner_comm q,abs_eq_max_neg]
  rw [lintegral_const_mul' _ _ (by simp),
    ← ofReal_integral_eq_lintegral_ofReal (mast_int o v)
      (.of_forall <| mast_nonneg o v),
    mast, e, Octave.band, integral_indicator measurableSet_slab,
    integral_slab_supp o.hu o.hr (le_mul_of_one_le_left o.hr.le hp),
    mul_div_cancel_right₀ _ o.hr.ne', ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), A.log_card]
  ring_nf

variable [SaveAPI]

lemma erect (A : Axes p D) (o : Octave p) {s : State c.D.data D}
    (h : c.Held s (0,t) id) (a : Apt N) (v : Plane) :
    ENNReal.ofReal (meanWidth {v,-v} * Real.log (Nat.card D)) ≤
    s.val.price.toENNReal +
      ∫⁻ q, (c.spectrum s).capacity a t id q (A.wheel (mast o v q)) ∂Λ Plane := by
  let S := ({v,-v} : Finset Plane)
  let T := (S.image a.site).image (higher t)
  have ne : T.Nonempty := ((Finset.insert_nonempty ..).image _).image _
  rw [← c.bookLaw.width_apt a, ← c.D.width_higher t,
    ← EReal.real_coe_toENNReal, ← c.D.price_records_id _ ne]
  let w := ⨆ i, c.test a t (A.row i).reading (mast o v)
  refine (EReal.toENNReal_le_toENNReal (Probe.price_mono (State.val_mono ?_))).trans
    ((price_gap h (s ⊔ w)).trans (add_le_add le_rfl ?_))
  · have hx : c.Held (s ⊔ w) (0,t) id :=
      c.held_iff.mpr ((c.held_iff.mp h).trans le_sup_left)
    apply Finset.sup_le
    simp only [T,Finset.mem_image]
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [show higher t (a.site z) = a.atTime t z by simp [Apt.atTime,Apt.site,higher,add_comm]]
    rw [← c.held_iff, A.held_iff hx o.hu o.hr]
    intro i
    have hi : c.test a t (A.row i).reading (mast o v) ≤ w :=
      le_iSup (fun j => c.test a t (A.row j).reading (mast o v)) i
    filter_upwards [((c.test_le_iff_id (A.row i).valid_reading
      (mast_depth o v)).mp (hi.trans (show w ≤ s ⊔ w from le_sup_right))).ae] with q hq hband
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hq
    rw [mast,Set.indicator_of_mem (show q ∈ o.band from hband)]
    simp [S] at hz
    rcases hz with rfl|rfl
    · exact le_abs_self _
    rw [inner_neg_left]
    exact neg_le_abs _
  · rw [State.gap_sup]
    simpa only [State.pull_id,w,Axes.wheel] using
      c.colength (a:=a) h (fun i => (A.row i).valid_reading) (fun _ => mast_depth o v)

namespace Cut

open ArithmeticGeometry.Langlands

variable (P : Cut p D) (o : Octave p) (u : Finset P.I)

def On := ∀ i, ∀ q ∉ o.band, P.d i q ≤ 0

def good (n : ℕ) : Set Plane := {q | ∀ i : u, (P.d i q)⁺ ≤ n * o.r}

section
omit [SaveAPI] [VerticalSystem]

lemma measurable_good (n) : MeasurableSet (P.good o u n) := by
  rw [good,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (P.valid i).measurable_posPart measurable_const

lemma mono_good : Monotone (P.good o u) := fun _ _ h _ hq i =>
  (hq i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) o.hr.le)

lemma all_good : ⋃ n, P.good o u n = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  have : ∀ᶠ n in atTop, q ∈ P.good o u n := by
    refine eventually_all.mpr fun i => ?_
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const o.hr).eventually
      (eventually_ge_atTop _)
  exact Set.mem_iUnion.mpr this.exists

lemma good_le (h : P.On o) (n : ℕ) {q} (hq : q ∈ P.good o u n) (i : u) :
    P.d i q ≤ mast o ((n : ℝ) • o.u) q := by
  by_cases hq' : q ∈ o.band
  · rw [mast,Set.indicator_of_mem hq',real_inner_smul_left,abs_mul,Nat.abs_cast]
    exact (le_posPart _).trans ((hq i).trans
      (mul_le_mul_of_nonneg_left hq'.1.le (by positivity)))
  exact (h _ q hq').trans (mast_nonneg ..)

end

lemma exact_price [PPower p D] (h : P.On o) (c : LocalScene p N) (a : Apt N) (t) :
    (P.state c a t).val.price = P.bill := by
  rw [← EReal.coe_toENNReal (nonneg (P.held c a t))]
  refine congrArg _ (le_antisymm (P.upper c a t) ?_)
  rw [bill_eq]
  refine iSup_le fun u => ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← P.all_good o u, (P.mono_good o u).measure_iUnion]
  refine iSup_le fun n => ?_
  rw [withDensity_apply _ (P.measurable_good _ _ _)]
  obtain ⟨A⟩ := axes p D
  let v := (n : ℝ) • o.u
  refine (ENNReal.add_le_add_iff_left
    (ENNReal.ofReal_ne_top (r := meanWidth {v,-v} * Real.log (Nat.card D)))).mp ?_
  refine (add_le_add (erect A o (P.held c a t) a v) le_rfl).trans ?_
  rw [add_assoc,add_comm _ (∫⁻ q in P.good o u n, P.fee u q ∂Λ Plane),add_comm (ENNReal.ofReal _)]
  refine add_le_add le_rfl ?_
  rw [← mast_bill o A, ← lintegral_indicator (P.measurable_good _ _ _),
      ← lintegral_add_left ((P.measurable_fee _).indicator (P.measurable_good _ _ _))]
  apply lintegral_mono_ae
  filter_upwards [Λ_ae_ne_zero] with q hq0
  refine le_trans ?_ (A.wheel_cost (mast o v q))
  by_cases hq : q ∈ P.good o u n
  · rw [Set.indicator_of_mem hq]
    refine (P.credit hq0 ..).trans (boxOut_mono le_rfl (le_inf (P.le_kernel.mpr
      (fun i hi => A.wheel_implies (P.good_le o u h n hq ⟨i,hi⟩) _)) le_rfl))
  rw [Set.indicator_of_notMem hq,zero_add]
  exact Capacity.le_boxOut _ (Capacity.top _) _

end Cut

theorem digitPrice : DigitPriceTheorem := by
  intro p _ N D I _ _ _ _ _ c a t r d hd u hu b hb h
  exact (Cut.mk I r d hd).exact_price ⟨u,b,hu,hb⟩ h c a t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
