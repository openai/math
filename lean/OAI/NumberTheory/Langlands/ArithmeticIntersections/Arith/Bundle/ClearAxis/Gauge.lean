module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis.Separations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.Probability.Langlands.Call

/-!
# Step gauges on a clear axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis

open Probability.Langlands

open Filter _root_.MeasureTheory Set
open scoped Ac _root_.Topology
variable {R : Arith} [Coherent R] {X : R.Bundle} (P : X.ClearAxis)

open Place

variable (v : R.Place) [v.Central] {s t : Set Table}

abbrev snap (s) := v.atL.map (P.focus s)
abbrev Step := SimpleFunc Table ℝ

def lamp (f : Step) : Mor (v.atL X.inB) (v.atL X.inB) :=
  ∑ z ∈ f.range, P.snap v (f ⁻¹' {z}) ≫ₐ (tauIso (-z) _).hom

private lemma sweep {α : Type} [Inhabited α] (f : SimpleFunc Table α) (p : Set Table → Prop)
    (atom : ∀ u, MeasurableSet u → ∀ z, (∀ x ∈ u, f x = z) → p u)
    (add : ∀ u v, MeasurableSet u → MeasurableSet v → Disjoint u v → p u → p v → p (u ∪ v))
    (hs : MeasurableSet s) :
    p s := by
  classical
  suffices h : ∀ l : Finset α, p (s ∩ f ⁻¹' l) by
    have e : (f ⁻¹' (f.range : Set α)) = univ := eq_univ_of_forall (fun x => f.mem_range_self x)
    simpa only [e, inter_univ] using h f.range
  intro l
  induction l using Finset.induction_on with
  | empty =>
    simpa using atom ∅ MeasurableSet.empty default (by simp)
  | insert z l hz ih =>
    rw [Finset.coe_insert, ← singleton_union, preimage_union, inter_union_distrib_left]
    have m := hs.inter (f.measurableSet_preimage {z})
    apply add _ _ m (hs.inter (f.measurableSet_preimage _)) _
      (atom _ m z (fun _ h => h.2)) ih
    exact Set.disjoint_left.mpr (fun x hx k => hz ((show f x = z from hx.2) ▸ (show f x ∈ l from k.2)))

@[simp] lemma snap_empty : P.snap v ∅ = 0 := by simp [snap]

@[simp] lemma snap_univ : P.snap v univ = aid _ := by simp [snap]

lemma snap_seq (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.snap v s ≫ₐ P.snap v t = P.snap v (s ∩ t) := by
  unfold snap
  rw [P.focus_inter hs ht, AF.map_seq]

lemma snap_union (hs : MeasurableSet s) (ht : MeasurableSet t) (d : Disjoint s t) :
    P.snap v (s ∪ t) = P.snap v s + P.snap v t := by
  unfold snap
  rw [P.focus_union hs ht d, AF.map_add]

lemma lamp_comm (f : Step) (hs : MeasurableSet s) :
    P.lamp v f ≫ₐ P.snap v s = P.snap v s ≫ₐ P.lamp v f := by
  rw [lamp, Mor.sum_seq, Mor.seq_sum]
  apply Finset.sum_congr rfl
  intro z _
  have m := f.measurableSet_preimage {z}
  rw [Mor.seq_assoc, tauIso_nat, ← Mor.seq_assoc, P.snap_seq v m hs,
    ← Mor.seq_assoc, P.snap_seq v hs m, inter_comm]

lemma lamp_on (f : Step) (hs : MeasurableSet s) (z) (h : ∀ x ∈ s, f x = z) :
    P.snap v s ≫ₐ P.lamp v f = P.snap v s ≫ₐ (tauIso (-z) _).hom := by
  obtain rfl | ⟨x,hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hz : z ∈ f.range := h x hx ▸ f.mem_range_self x
  rw [lamp, Mor.seq_sum, Finset.sum_eq_single_of_mem z hz]
  · rw [← Mor.seq_assoc, P.snap_seq v hs (f.measurableSet_preimage _),
      show s ∩ f ⁻¹' {z} = s from inter_eq_left.mpr (fun y hy => h y hy)]
  · intro w _ ne
    have e : s ∩ f ⁻¹' {w} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => ne ((show f y = w from hy.2).symm.trans (h y hy.1))
    rw [← Mor.seq_assoc, P.snap_seq v hs (f.measurableSet_preimage _), e, snap_empty, Mor.zero_seq]

@[simp] lemma lamp_zero : P.lamp v 0 = aid _ := by
  simpa using P.lamp_on v 0 MeasurableSet.univ 0 (by simp)

lemma lamp_seq (f g : Step) : P.lamp v f ≫ₐ P.lamp v g = P.lamp v (f+g) := by
  let p u := P.snap v u ≫ₐ (P.lamp v f ≫ₐ P.lamp v g) = P.snap v u ≫ₐ P.lamp v (f+g)
  suffices h : p univ by simpa [p] using h
  refine sweep (f.pair g) p ?_ ?_ MeasurableSet.univ
  · rintro u hu ⟨a,b⟩ h
    have ha (x) (hx : x ∈ u) : f x = a := congrArg Prod.fst (h x hx)
    have hb (x) (hx : x ∈ u) : g x = b := congrArg Prod.snd (h x hx)
    unfold p
    rw [← Mor.seq_assoc, P.lamp_on v f hu a ha, Mor.seq_assoc, tauIso_nat, ← Mor.seq_assoc,
      P.lamp_on v g hu b hb,
      P.lamp_on v (f+g) hu (a+b) (fun x hx => congrArg₂ _ (ha x hx) (hb x hx)),
      neg_add_rev, tauIso_add, Mor.seq_assoc]
    rfl
  · intro u w hu hw d pu pw
    unfold p at *
    rw [P.snap_union v hu hw d, Mor.add_seq, Mor.add_seq, pu, pw]

def gauge (f : Step) : IsoA (v.atL X.inB) (v.atL X.inB) :=
  ⟨P.lamp v f, P.lamp v (-f), by simp [lamp_seq], by simp [lamp_seq]⟩

private lemma cost_finite (f : Step) (k : ℝ) :
    Integrable (fun x => max (f x - k) 0) P.board.law :=
  (f.map (fun r => max (r-k) 0)).integrable_of_isFiniteMeasure

variable [LocalSingAPI R] (e : v.Eval)

lemma snap_call (hs : MeasurableSet s) (k : ℝ) :
    v.singCall e (P.snap v s) k = P.board.law.real s * max (-k) 0 := by
  rw [Place.singCall, snap, v.singLaw_neutral e P.neutral P.neutral, P.range_focus hs,
    callPayoff_smul_measure, callPayoff_dirac, zero_sub]
  change (ENNReal.ofReal (rk (P.region s))).toReal * _ = _
  rw [P.region_mass hs, ENNReal.toReal_ofReal measureReal_nonneg]

lemma lamp_upper (f : Step) (hs : MeasurableSet s) (k : ℝ) :
    v.singCall e (P.snap v s ≫ₐ P.lamp v f) k ≤ ∫ x in s, max (f x - k) 0 ∂P.board.law := by
  refine sweep f (fun s => v.singCall e (P.snap v s ≫ₐ P.lamp v f) k ≤
    ∫ x in s, max (f x - k) 0 ∂P.board.law) ?_ ?_ hs
  · intro u hu z h
    rw [P.lamp_on v f hu z h, v.singCall_shift, P.snap_call v e hu, show -(k + -z) = z-k by ring,
      ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_congr_fun hu (fun x hx => by rw [h x hx])).le
  · intro u w hu hw d pu pw
    rw [P.snap_union v hu hw d, Mor.add_seq, setIntegral_union d hw
      (P.cost_finite f k).integrableOn (P.cost_finite f k).integrableOn]
    exact (v.singCall_add ..).trans (add_le_add pu pw)

/-- The call of a step gauge is the integral of its scalar calls.
Reverse inequality: on the gain set, the inverse with a high payout
makes a perfect complementary payoff. -/
lemma lamp_call (f : Step) (k : ℝ) :
    v.singCall e (P.lamp v f) k = ∫ x, max (f x - k) 0 ∂P.board.law := by
  apply le_antisymm
  · simpa using P.lamp_upper v e f MeasurableSet.univ k
  obtain ⟨a,ha⟩ := f.range.finite_toSet.bddAbove
  let s := {x | k ≤ f x}
  have hs : MeasurableSet s := measurableSet_le measurable_const f.measurable
  have bound := v.singCall_seq e (P.snap v s ≫ₐ P.lamp v (-f)) (P.lamp v f) (-a) k
  rw [Mor.seq_assoc, lamp_seq, neg_add_cancel, lamp_zero, Mor.seq_aid,
    P.snap_call v e hs, ← smul_eq_mul, ← setIntegral_const] at bound
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ x ∉ s, max (f x - k) 0 = 0 from
      fun x hx => max_eq_right (sub_nonpos.mpr (not_le.mp hx).le))]
  apply le_of_add_le_add_left
  refine le_trans (add_le_add (P.lamp_upper v e (-f) hs (-a)) le_rfl) (le_trans ?_ bound)
  rw [← integral_add (P.cost_finite (-f) (-a)).integrableOn (P.cost_finite f k).integrableOn]
  refine (setIntegral_congr_fun hs ?_).le
  intro x hx
  have : f x ≤ a := ha (f.mem_range_self x)
  change k ≤ f x at hx
  change max (-f x - -a) 0 + max (f x - k) 0 = max (-(-a+k)) 0
  rw [max_eq_left (by linarith : 0 ≤ -f x - -a), max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (by linarith : 0 ≤ -(-a+k))]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis
