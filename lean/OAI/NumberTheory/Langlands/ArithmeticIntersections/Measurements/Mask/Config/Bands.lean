module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaBand

/-!
# Band geometry and integrability for the mask
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {I J W : Type} (r : Config I J W)

theorem isOpen_band (s) : IsOpen (r.band s) :=
  isOpen_Ioo.preimage Complex.continuous_im

theorem measurableSet_band (s) : MeasurableSet (r.band s) :=
  (r.isOpen_band s).measurableSet

theorem trunc_center (i) {q : Plane} (hq : |q.im| < r.near) :
    r.trunc i q = r.head i q := ite_eq_left hq

theorem trunc_eq_zero (i) {q : Plane} (hq : ¬ |q.im| < r.near)
    (h : ∀ s, q ∉ r.band s) :
    r.trunc i q = 0 := by simp only [trunc,hq,h,ite_false]

theorem continuous_head (i) : Continuous (r.head i) := by unfold head; fun_prop

theorem continuous_term (i s j w) : Continuous (r.term i s j w) := by
  unfold term
  fun_prop

lemma of_max_iSup {X ι E : Type*} [Finite ι] [Nonempty ι]
    [ConditionallyCompleteLattice E]
    (P : (X → E) → Prop) (hp : ∀ f g, P f → P g → P (f ⊔ g))
    {u : ι → X → E} (hu : ∀ i, P (u i)) :
    P (fun x => ⨆ i, u i x) := by
  let := Fintype.ofFinite ι
  have e : (fun x => ⨆ i, u i x) = Finset.univ.sup' Finset.univ_nonempty u := by
    funext x
    rw [Finset.sup'_apply]
    exact le_antisymm (ciSup_le fun i => Finset.le_sup' (fun i => u i x) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ => le_ciSup (Set.finite_range (fun i => u i x)).bddAbove i)
  rw [e]
  exact Finset.sup'_induction _ _ (fun f hf g => hp f g hf) (fun i _ => hu i)

lemma of_min_iInf {X ι E : Type*} [Finite ι] [Nonempty ι]
    [ConditionallyCompleteLattice E]
    (P : (X → E) → Prop) (hp : ∀ f g, P f → P g → P (f ⊓ g))
    {u : ι → X → E} (hu : ∀ i, P (u i)) :
    P (fun x => ⨅ i, u i x) :=
  of_max_iSup (E := Eᵒᵈ) P hp hu

theorem continuous_clause [Finite W] [Nonempty W] (i s j) : Continuous (r.clause i s j) :=
  of_max_iSup Continuous (fun _ _ => Continuous.max) (r.continuous_term i s j)

theorem continuous_profile [Finite J] [Nonempty J] [Finite W] [Nonempty W] (i s) :
    Continuous (r.profile i s) :=
  (r.continuous_head i).min (of_min_iInf Continuous (fun _ _ => Continuous.min)
    (fun j => r.continuous_clause i s j))

theorem continuous_g [Finite W] [Nonempty W] : Continuous r.g :=
  of_max_iSup Continuous (fun _ _ => Continuous.max) (u := fun w q => ⟪r.w w,q⟫)
    (by intro; fun_prop)

theorem continuous_F [Finite W] [Nonempty W] (i s j) : Continuous (r.F i s j) :=
  (r.continuous_clause ..).max (r.continuous_g.add continuous_const)

namespace Valid

variable {r} (hr : r.Valid) {q : Plane} {s : Bool}
include hr

theorem nonempty : Nonempty W := hr.zero_mem.nonempty

theorem far_pos : 0 < r.far := hr.near_pos.trans hr.near_lt

theorem lo_lt (s) : r.lo s < r.hi s := by cases s <;> simp [lo,hi,hr.near_lt]

theorem near_far (h : q ∈ r.band s) : |q.im| ∈ Ioo r.near r.far := by
  cases s
  · simp only [band,lo,hi,Bool.false_eq_true,ite_false,mem_ofPred_eq,mem_Ioo] at h
    rw [abs_of_neg (h.2.trans (neg_neg_of_pos hr.near_pos))]
    exact ⟨lt_neg.mpr h.2,neg_lt.mpr h.1⟩
  · rw [abs_of_pos (hr.near_pos.trans h.1)]
    exact h

theorem away (s) : 0 ∉ closure (r.band s) := by
  have h : closure (r.band s) ⊆ {q : Plane | r.near ≤ |q.im|} :=
    closure_minimal (fun _ h => (hr.near_far h).1.le)
      (isClosed_le continuous_const Complex.continuous_im.abs)
  exact fun hz => hr.near_pos.not_ge (by simpa using h hz)

theorem mass_lt_top (s) : Λ Plane (r.band s) < ⊤ := Λ_lt_top (hr.away s)

theorem int_inner (s) (x : Plane) :
    IntegrableOn (fun q => ⟪x,q⟫) (r.band s) (Λ Plane) :=
  Λ_integrableOn_inner_band _ (hr.away s) _ (fun _ h => (hr.near_far h).2.le) x

theorem int_const (s) (c : ℝ) :
    IntegrableOn (fun _ => c) (r.band s) (Λ Plane) :=
  integrableOn_const (hr.mass_lt_top s).ne

theorem sign_unique (h : q ∈ r.band s) {s'} (h' : q ∈ r.band s') : s = s' := by
  have e : ¬ (q ∈ r.band false ∧ q ∈ r.band true) :=
    fun hh => (hr.near_pos.trans hh.2.1).asymm
      (hh.1.2.trans (neg_neg_of_pos hr.near_pos))
  cases s <;> cases s'
  exacts [rfl,(e ⟨h,h'⟩).elim,(e ⟨h',h⟩).elim,rfl]

theorem trunc_band (i) (h : q ∈ r.band s) : r.trunc i q = r.profile i s q := by
  rw [trunc, ite_eq_right (hr.near_far h).1.asymm]
  cases s
  · rw [ite_eq_right fun h' => Bool.false_ne_true (hr.sign_unique h h'),ite_eq_left h]
  · rw [ite_eq_left h]

theorem trunc_pos_le (i) (q : Plane) :
    (r.trunc i q)⁺ ≤
      {q : Plane | |q.im| < r.far}.indicator (fun q => (r.head i q)⁺) q := by
  rw [trunc]
  split
  next h =>
    rw [indicator_of_mem (show q ∈ {q : Plane | |q.im| < r.far} from (h.trans hr.near_lt))]
  next =>
    have hb (s) (h : q ∈ r.band s) :
        (r.profile i s q)⁺ ≤
          {q : Plane | |q.im| < r.far}.indicator (fun q => (r.head i q)⁺) q := by
      rw [indicator_of_mem (show q ∈ {q : Plane | |q.im| < r.far} from (hr.near_far h).2)]
      exact sup_le_sup_right (min_le_left _ _) _
    split
    next h => exact hb _ h
    split
    next h => exact hb _ h
    rw [posPart_zero]
    exact indicator_nonneg (fun _ _ => posPart_nonneg _) _

theorem trunc_lsc [Finite J] [Nonempty J] [Finite W] (i) :
    LowerSemicontinuous (fun q => (r.trunc i q)⁺) := by
  intro q a ha
  let := hr.nonempty
  change a < (r.trunc i q)⁺ at ha
  by_cases hc : |q.im| < r.near
  · rw [r.trunc_center i hc] at ha
    filter_upwards [((r.continuous_head i).max continuous_const).continuousAt.eventually
      (lt_mem_nhds ha), Complex.continuous_im.abs.continuousAt.eventually
      (gt_mem_nhds hc)] with q' h h'
    change _ < (r.trunc _ _)⁺
    rwa [r.trunc_center i h']
  by_cases hb : ∃ s, q ∈ r.band s
  · obtain ⟨s,hb⟩ := hb
    rw [hr.trunc_band i hb] at ha
    filter_upwards [((r.continuous_profile i s).max continuous_const).continuousAt.eventually
      (lt_mem_nhds ha),(r.isOpen_band s).mem_nhds hb] with q' h h'
    change _ < (r.trunc _ _)⁺
    rwa [hr.trunc_band i h']
  rw [r.trunc_eq_zero i hc (not_exists.mp hb),posPart_zero] at ha
  exact .of_forall fun _ => ha.trans_le (posPart_nonneg _)

theorem trunc_integrable [Finite J] [Nonempty J] [Finite W] (i) :
    Integrable (fun q => (r.trunc i q)⁺) (Λ Plane) := by
  have hs : MeasurableSet {q : Plane | |q.im| < r.far} :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet
  have hi : Integrable ({q : Plane | |q.im| < r.far}.indicator
      (fun q => (r.head i q)⁺)) (Λ Plane) :=
    (integrable_indicator_iff hs).mpr (Λ_integrableOn_affine_pos_band
      _ r.far (fun _ h => le_of_lt h) _ (hr.h_neg i))
  refine hi.mono' (hr.trunc_lsc i).measurable.aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
  exact hr.trunc_pos_le i q

theorem int_head (i s) :
    IntegrableOn (r.head i) (r.band s) (Λ Plane) :=
  (hr.int_inner ..).add (hr.int_const ..)

theorem int_term (i s j w s') :
    IntegrableOn (r.term i s j w) (r.band s') (Λ Plane) :=
  (hr.int_inner ..).add (hr.int_const ..)

variable [Finite W]

theorem int_clause (i s j s') : IntegrableOn (r.clause i s j) (r.band s') (Λ Plane) :=
  letI := hr.nonempty
  of_max_iSup (fun f => IntegrableOn f (r.band s') (Λ Plane))
    (fun _ _ => Integrable.sup) (fun w => hr.int_term i s j w s')

theorem int_g (s) : IntegrableOn r.g (r.band s) (Λ Plane) :=
  letI := hr.nonempty
  of_max_iSup (fun f => IntegrableOn f (r.band s) (Λ Plane))
    (fun _ _ => Integrable.sup) (fun w => hr.int_inner s (r.w w))

theorem int_F (i s j s') : IntegrableOn (r.F i s j) (r.band s') (Λ Plane) :=
  (hr.int_clause ..).sup ((hr.int_g _).add (hr.int_const ..))

theorem int_iInf_F [Finite J] [Nonempty J] (i s s') :
    IntegrableOn (fun q => ⨅ j, r.F i s j q) (r.band s') (Λ Plane) :=
  of_min_iInf (fun f => IntegrableOn f (r.band s') (Λ Plane))
    (fun _ _ => Integrable.inf) (fun j => hr.int_F i s j s')

theorem int_tax [Fintype J] [Nonempty J] (i s) :
    IntegrableOn (r.tax i s) (r.band s) (Λ Plane) := by
  have h : IntegrableOn (fun q => ∑ j, (r.F i s j q - r.d i s j)) (r.band s) (Λ Plane) :=
    integrable_finsetSum _ fun _ _ => (hr.int_F ..).sub (hr.int_const ..)
  exact h.add ((hr.int_head ..).sub (hr.int_iInf_F ..)).pos_part

theorem g_nonneg (q) : 0 ≤ r.g q := by
  obtain ⟨w,hw⟩ := hr.zero_mem
  exact le_ciSup_of_le (finite_range _).bddAbove w (by simp [hw])

theorem le_F (i s j q) : r.d i s j ≤ r.F i s j q :=
  (le_add_of_nonneg_left (hr.g_nonneg q)).trans (le_max_right _ _)

theorem tax_nonneg [Fintype J] (i s q) : 0 ≤ r.tax i s q :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr (hr.le_F ..)))
    (posPart_nonneg _)

end Valid
end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
