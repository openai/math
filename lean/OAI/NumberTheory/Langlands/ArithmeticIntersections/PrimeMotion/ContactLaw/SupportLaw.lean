module

public import OAI.NumberTheory.Langlands.BraidSupport
public import OAI.NumberTheory.Langlands.ContactAPI

/-!
# Support calculus for contact depth

Works directly with positive functionals, also prior to knowing finiteness.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open _root_.MeasureTheory Profile Filter Topology Set
open scoped ENNReal NNReal

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

namespace ContactLaw

variable (h : m.ContactLaw) {v : B.R.Place} (e : v.Eval) {a b : Profile G}
include h

theorem depth_mono_test (ha : a.ContactTest) (hb : b.ContactTest) (hab : a ≤ b) :
    m.contactDepth e a ≤ m.contactDepth e b :=
  h.depth_mono e (h.cone ha) (h.cone hb) (ae_of_all _ hab)

theorem depth_add_test (ha : a.ContactTest) (hb : b.ContactTest) :
    m.contactDepth e (a+b : Profile G) = m.contactDepth e a + m.contactDepth e b :=
  h.depth_add e (h.cone ha) (h.cone hb)

theorem depth_smul_test (ha : a.ContactTest) (c : ℝ≥0) :
    m.contactDepth e (c • a : Profile G) = c * m.contactDepth e a := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact h.depth_smul e (h.cone ha) c.prop

theorem depth_adjoint_test (ha : a.ContactTest) :
    m.contactDepth e a.adjoint = m.contactDepth e a := by
  rw [contactDepth, h.ideal.check a ha, contactDepth]

theorem majorant_off_support {s} (hs : IsCompact s)
    (hd : Disjoint (m.depthSupport e) s) (C : ℝ) :
    ∃ b : Profile G, b.ContactTest ∧ m.contactDepth e b = 0 ∧ ∀ z ∈ s, C < b z := by
  refine hs.induction_on ⟨0, .zero, h.depth_zero e, fun _ => notMem_empty _ |>.elim⟩
    ?_ ?_ ?_
  · rintro _ _ hst ⟨b,hb,hb0,hbt⟩
    exact ⟨b,hb,hb0,fun _ hz => hbt _ (hst hz)⟩
  · rintro _ _ ⟨a,ha,ha0,haC⟩ ⟨b,hb,hb0,hbC⟩
    refine ⟨a+b, ha.add hb, by rw [h.depth_add_test e ha hb, ha0,hb0,add_zero], ?_⟩
    rintro z (hz|hz)
    · exact (haC z hz).trans_le (le_add_of_nonneg_right (b.nonneg _))
    · exact (hbC z hz).trans_le (le_add_of_nonneg_left (a.nonneg _))
  · intro z hz
    have hn := Set.disjoint_right.mp hd hz
    change ¬ (∀ b : Profile G, _) at hn
    push Not at hn
    obtain ⟨b,hb,hbz,hb0⟩ := hn
    obtain ⟨n,hn⟩ := exists_nat_gt (C / b z)
    let c : ℝ≥0 := n
    have hx : C < (c • b) z := by
      rw [Profile.smul_apply]
      simpa only [c, NNReal.coe_natCast] using (div_lt_iff₀ hbz).mp hn
    exact ⟨{x | C < (c • b) x},
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (hb.smul c).continuous).mem_nhds hx),
      c • b, hb.smul c, by rw [h.depth_smul_test e hb, hb0.antisymm zero_le, mul_zero],
      fun _ h => h⟩

theorem depth_zero_of_disjoint (ha : a.ContactTest)
    (hd : Disjoint (m.depthSupport e) (tsupport a)) :
    m.contactDepth e a = 0 := by
  obtain ⟨C,hC⟩ := a.bdd
  obtain ⟨b,hb,hb0,hbC⟩ := h.majorant_off_support e a.hasCompactSupport hd C
  refine le_antisymm ((h.depth_mono_test e ha hb ?_).trans hb0.le) zero_le
  intro z
  by_cases hz : z ∈ tsupport a
  · exact (le_trans (le_abs_self _) (hC z)).trans (hbC z hz).le
  rw [image_eq_zero_of_notMem_tsupport hz]
  exact b.nonneg _

theorem exists_mem_support (ha : a.ContactTest) (hp : 0 < m.contactDepth e a) :
    ∃ z ∈ m.depthSupport e, z ∈ tsupport a := by
  by_contra! hz
  exact hp.ne' (h.depth_zero_of_disjoint e ha (Set.disjoint_left.mpr hz))

theorem inv_mem_depthSupport {z} (hz : z ∈ m.depthSupport e) :
    z⁻¹ ∈ m.depthSupport e := by
  intro b hb hbz
  rw [← h.depth_adjoint_test e hb]
  apply hz _ hb.adjoint
  rw [adjoint_apply]
  exact mul_pos (TimeGroup.scale_pos _) hbz

theorem depth_le_on_support (fin : m.FiniteDepth v)
    (ha : a.ContactTest) (hb : b.ContactTest)
    (hab : ∀ z ∈ m.depthSupport e, a z ≤ b z) :
    m.contactDepth e a ≤ m.contactDepth e b := by
  obtain ⟨c,hc,_,hc1,_⟩ := ContactTest.exists_bump a.hasCompactSupport ha.off isOpen_univ
    (Set.subset_univ _)
  suffices ht : ∀ t : ℝ≥0, 0 < t →
      m.contactDepth e a ≤ m.contactDepth e b + t * m.contactDepth e c by
    have ht0 : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
      ENNReal.continuous_coe.continuousWithinAt
    simpa only [zero_mul, add_zero] using
      ge_of_tendsto ((tendsto_const_nhds (x := m.contactDepth e b)).add (ENNReal.Tendsto.mul_const ht0 (Or.inr (fin e c hc).ne)))
        (eventually_mem_nhdsWithin.mono (fun _ ht' => ht _ ht'))
  intro t ht
  let s := tsupport a.toFun ∩ {z | (b + t • c) z ≤ a z}
  have hs : IsCompact s := a.hasCompactSupport.inter_right
    (isClosed_le (hb.add (hc.smul t)).continuous ha.continuous)
  have hd : Disjoint (m.depthSupport e) s := Set.disjoint_left.mpr (by
    rintro z hz ⟨hz',hle⟩
    change (b + t • c) z ≤ a z at hle
    rw [Profile.add_apply, Profile.smul_apply, hc1 z hz', mul_one] at hle
    exact not_le_of_gt (lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht)) (hle.trans (hab z hz)))
  obtain ⟨C,hC⟩ := a.bdd
  obtain ⟨d,hd,hd0,hds⟩ := h.majorant_off_support e hs hd C
  suffices a ≤ (b+t • c)+d by
    have ht := h.depth_mono_test e ha ((hb.add (hc.smul t)).add hd) this
    rwa [h.depth_add_test e (hb.add (hc.smul t)) hd,
      h.depth_add_test e hb (hc.smul t), h.depth_smul_test e hc, hd0, add_zero] at ht
  intro z
  rcases lt_or_ge ((b+t • c) z) (a z) with hz|hz
  · have hz' := subset_tsupport a (lt_of_le_of_lt ((b+t • c).nonneg z) hz).ne'
    exact ((le_abs_self _).trans (hC z)).trans ((hds z ⟨hz',hz.le⟩).le.trans
      (le_add_of_nonneg_left ((b+t • c).nonneg z)))
  exact hz.trans (le_add_of_nonneg_right (d.nonneg z))

theorem depth_eq_on_support (fin : m.FiniteDepth v)
    (ha : a.ContactTest) (hb : b.ContactTest)
    (hab : ∀ z ∈ m.depthSupport e, a z = b z) :
    m.contactDepth e a = m.contactDepth e b :=
  le_antisymm (h.depth_le_on_support e fin ha hb (fun z hz => (hab z hz).le))
    (h.depth_le_on_support e fin hb ha (fun z hz => (hab z hz).ge))

theorem depth_pos_iff (fin : m.FiniteDepth v) (ha : a.ContactTest) :
    0 < m.contactDepth e a ↔ ∃ z ∈ m.depthSupport e, 0 < a z := by
  refine ⟨fun hp => ?_, fun ⟨z,hz,hp⟩ => hz a ha hp⟩
  by_contra! k
  exact not_le.mpr hp ((h.depth_le_on_support e fin ha .zero k).trans (h.depth_zero e).le)

section Map

variable {J : Type} [Group J] [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
    [IsCompactLie J] {n : PrimeMotion B.P J} (k : n.ContactLaw) (hn : n.IsLevel)
    {f : G →ₜ* J} (hf : Function.Surjective f)
    (ht : m.Transition n (TimeGroup.map f))
include k hn hf ht

theorem depth_pull {b : Profile J} (hb : b.ContactTest) :
    m.contactDepth e (b.pull f) = n.contactDepth e b := by
  unfold contactDepth
  rw [← h.project hn hf ht (k.cone hb) hb.at_one]
  rfl

theorem image_depthSupport :
    (TimeGroup.map f) '' m.depthSupport e = n.depthSupport e := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩ b hb hp
    rw [← h.depth_pull e k hn hf ht hb]
    exact hz _ (hb.pull f) hp
  intro z hz
  by_contra hi
  have hne : z ≠ 1 := fun he => hi ⟨1, one_mem_depthSupport m e, (map_one _).trans he.symm⟩
  have hpMap : IsProperMap (TimeGroup.map f) :=
    isProperMap_of_comp_of_t2 (map_continuous _) continuous_fst isProperMap_fst_of_compactSpace
  have hc := (hpMap.isClosedMap _ (m.isClosed_depthSupport e))
  obtain ⟨b,hb,hs,hp⟩ := exists_depth_pos hz hne (hc.isOpen_compl.mem_nhds hi)
  rw [← h.depth_pull e k hn hf ht hb] at hp
  obtain ⟨x,hx,hxt⟩ := h.exists_mem_support e (hb.pull f) hp
  have hx' : (TimeGroup.map f) x ∈ tsupport b :=
    closure_minimal (s := Function.support (b.pull f))
      (t := (TimeGroup.map f) ⁻¹' tsupport b)
      (fun _ hx => subset_tsupport b hx)
      ((isClosed_tsupport b).preimage (map_continuous (TimeGroup.map f))) hxt
  exact hs hx' ⟨x,hx,rfl⟩

end Map
end ContactLaw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
