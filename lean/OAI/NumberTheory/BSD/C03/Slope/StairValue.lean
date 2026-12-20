module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Law.Defs
import OAI.NumberTheory.BSD.C03.Slope.Staircase
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.Staircase
open HeckeWeil.AR Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {P : Type*} [RankLat P]

section measure

variable {Ω : Type*} [MeasurableSpace Ω] (F : Degree P)
    (μ : Measure Ω) (f : Ω → ℝ)

/-- Staircase predicate: cut can collect the value integrated over the set. -/
private structure Good (x : P × Set Ω) : Prop where
  reg : F.reg x.1
  meas : MeasurableSet x.2
  rank : len x.1 = μ.real x.2
  le : ∫ w in x.2, f w ∂μ ≤ F.d x.1

/-- Overlap predicate: degree bounded above by value. -/
private def Cap (x : P × Set Ω) : Prop :=
  len x.1 = μ.real x.2 ∧ F.d x.1 ≤ ∫ w in x.2, f w ∂μ

private theorem good_bot : Good F μ f ⊥ :=
  show Good F μ f (⊥, ∅) from ⟨F.reg_bot, .empty, by simp, by simp⟩

variable {F μ f}
variable [IsFiniteMeasure μ]

private theorem good_sup (hf : Integrable f μ) (x y : P × Set Ω)
    (hx : Good F μ f x) (hy : Good F μ f y) (hi : Cap F μ f (x ⊓ y)) :
    Good F μ f (x ⊔ y) := by
  have i_rank : len (x.1 ⊓ y.1) = μ.real (x.2 ∩ y.2) := hi.1
  have i_le : F.d (x.1 ⊓ y.1) ≤ ∫ w in x.2 ∩ y.2, f w ∂μ := hi.2
  refine ⟨F.reg_sup hx.reg hy.reg, hx.meas.union hy.meas, ?_, ?_⟩
  · change len (x.1 ⊔ y.1) = μ.real (x.2 ∪ y.2)
    cash only [i_rank, hx.rank, hy.rank, len_val x.1 y.1,
      measureReal_union_add_inter (μ := μ) (s := x.2) hy.meas]
  · have h : (∫ w in x.2 ∪ y.2, f w ∂μ) + (∫ w in x.2 ∩ y.2, f w ∂μ) =
        (∫ w in x.2, f w ∂μ) + (∫ w in y.2, f w ∂μ) := by
      rw [← integral_add_measure hf.restrict hf.restrict,
        Measure.restrict_union_add_inter _ hy.meas, integral_add_measure hf.restrict hf.restrict]
    change (∫ w in x.2 ∪ y.2, f w ∂μ) ≤ F.d (x.1 ⊔ y.1)
    cash only [h, i_le, hx.le, hy.le, F.supermod hx.reg hy.reg]

private theorem good_limit {ι : Type*} [Countable ι] [Preorder ι]
    [Nonempty ι] [IsDirectedOrder ι]
    (hF : F.Closed) (hf : Integrable f μ)
    (x : ι → P × Set Ω) (hm : Monotone x) (hx : ∀ i, Good F μ f (x i)) :
    Good F μ f (⨆ i, x i) := by
  have ha : Monotone (fun i => (x i).1) := fun _ _ h => (hm h).1
  have hb : Monotone (fun i => (x i).2) := fun _ _ h => (hm h).2
  have he (i) := (hx i).meas
  have ht := tendsto_atTop_iSup ha
  have lim := hF.limit ht (tendsto_setIntegral_of_monotone he hb hf.integrableOn)
    (.of_forall fun i => ⟨(hx i).reg, (hx i).le⟩)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_iSup, Prod.snd_iSup]
  · exact lim.1
  · exact MeasurableSet.iUnion he
  · exact tendsto_nhds_unique_of_eventuallyEq ht.len
      ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hb))
      (.of_forall fun i => (hx i).rank)
  · exact lim.2

end measure

private theorem tail_mean (m : Law) (s : ℝ) :
    ∫ x in Ioi s, x ∂m.μ = m.call s + s * m.tail s := by
  have hc : m.call s = ∫ x in Ioi s, x - s ∂m.μ := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact .of_forall fun x => by
      by_cases h : s < x
      · rw [indicator_of_mem (mem_Ioi.mpr h)]
        exact max_eq_left (sub_nonneg.mpr h.le)
      · rw [indicator_of_notMem (mt mem_Ioi.mp h)]
        exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))
  rw [hc, integral_sub m.int.restrict (integrable_const s),
    setIntegral_const, smul_eq_mul, mul_comm _ s, Law.tail]
  abel

public structure ValueData (F : Degree P) (m n : Law) (a b : ℝ → P) : Prop where
  anti_a : Antitone a
  anti_b : Antitone b
  reg (s t) : F.reg (a s ⊓ b t)
  rank (s t) : len (a s ⊓ b t) = m.tail s * n.tail t
  deg (s t) : F.d (a s ⊓ b t) =
    (m.call s + s * m.tail s) * n.tail t + m.tail s * (n.call t + t * n.tail t)

namespace ValueData

variable {F : Degree P} {m n : Law} {a b : ℝ → P}

private theorem rectangle (h : ValueData F m n a b) (s t : ℝ) :
    Good F (m.μ.prod n.μ) (fun z => z.1 + z.2) (a s ⊓ b t, Ioi s ×ˢ Ioi t) ∧
    Cap F (m.μ.prod n.μ) (fun z => z.1 + z.2) (a s ⊓ b t, Ioi s ×ˢ Ioi t) := by
  have r : len (a s ⊓ b t) = (m.μ.prod n.μ).real (Ioi s ×ˢ Ioi t) := by
    rw [h.rank, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have e : ∫ z in Ioi s ×ˢ Ioi t, z.1 + z.2 ∂(m.μ.prod n.μ) = F.d (a s ⊓ b t) := by
    rw [h.deg, ← tail_mean, ← tail_mean,
      integral_add (m.int.comp_fst _).restrict (n.int.comp_snd _).restrict]
    congr 1
    · simpa only [mul_one, setIntegral_const, smul_eq_mul, Law.tail] using
        setIntegral_prod_mul (μ := m.μ) (ν := n.μ)
          (fun x => x) (fun _ => (1:ℝ)) (Ioi s) (Ioi t)
    · simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Law.tail] using
        setIntegral_prod_mul (μ := m.μ) (ν := n.μ)
          (fun _ => (1:ℝ)) (fun x => x) (Ioi s) (Ioi t)
  exact ⟨⟨h.reg s t, measurableSet_Ioi.prod measurableSet_Ioi, r, e.le⟩, r, e.ge⟩

private theorem good_stair (h : ValueData F m n a b) (hF : F.Closed)
    {ι : Type*} [LinearOrder ι] [Countable ι] (q : ι → ℝ) (hq : Monotone q)
    (hd : DenseRange q) (t : ℝ) :
    Good F (m.μ.prod n.μ) (fun z => z.1 + z.2)
      (⨆ i, a (q i) ⊓ b (t - q i), (fun z => z.1 + z.2) ⁻¹' Ioi t) := by
  let A (i : ι) : P × Set (ℝ × ℝ) := (a (q i), Prod.fst ⁻¹' Ioi (q i))
  let B (i : ι) : P × Set (ℝ × ℝ) := (b (t - q i), Prod.snd ⁻¹' Ioi (t - q i))
  have ha : Antitone A := fun _ _ hij =>
    ⟨h.anti_a (hq hij), preimage_mono (Ioi_subset_Ioi (hq hij))⟩
  have hb : Monotone B := fun _ _ hij =>
    ⟨h.anti_b (sub_le_sub le_rfl (hq hij)),
      preimage_mono (Ioi_subset_Ioi (sub_le_sub le_rfl (hq hij)))⟩
  have e : (⨆ i, A i ⊓ B i) =
      (⨆ i, a (q i) ⊓ b (t - q i), (fun z => z.1 + z.2) ⁻¹' Ioi t) := by
    refine Prod.ext (Prod.fst_iSup _) ?_
    rw [Prod.snd_iSup]
    ext ⟨x,y⟩
    change (x, y) ∈ ⋃ i, (A i ⊓ B i).2 ↔ _
    rw [mem_iUnion]
    change (∃ i, q i < x ∧ t - q i < y) ↔ t < x + y
    constructor
    · rintro ⟨i,hx,hy⟩
      cash only [hx, hy]
    · intro hxy
      obtain ⟨i, hi, hj⟩ := hd.exists_mem_open isOpen_Ioo
        (nonempty_Ioo.mpr (sub_lt_iff_lt_add.mpr hxy))
      exact ⟨i, hj, by cash only [hi]⟩
  have hi : Integrable (fun z => z.1 + z.2) (m.μ.prod n.μ) :=
    (m.int.comp_fst _).add (n.int.comp_snd _)
  rw [← e]
  exact Staircase.iSup _ (Cap F (m.μ.prod n.μ) (fun z => z.1 + z.2))
    ha hb (good_bot ..)
    (fun i => (h.rectangle (q i) (t - q i)).1)
    (fun i j _ => (h.rectangle (q i) (t - q j)).2)
    (good_sup hi) (good_limit hF hi)

private theorem good_dense (h : ValueData F m n a b) (hF : F.Closed)
    {ι : Type*} {q : ι → ℝ} (hd : DenseRange q) (t : ℝ) :
    Good F (m.μ.prod n.μ) (fun z => z.1 + z.2)
      (⨆ i, a (q i) ⊓ b (t - q i), (fun z => z.1 + z.2) ⁻¹' Ioi t) := by
  obtain ⟨S, hsub, hc, hS⟩ := Dense.exists_countable_dense_subset hd
  have ok (T : Set ℝ) (c : T.Countable) (d : Dense T) := by
    have := c.to_subtype
    exact h.good_stair hF (Subtype.val : T → ℝ) (fun _ _ h => h)
      (denseRange_subtype_val.mpr d) t
  let f (x : ℝ) := a x ⊓ b (t - x)
  have base := ok S hc hS
  have e : (⨆ i, f (q i)) = ⨆ x : S, f x := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      let T := insert (q i) S
      have hst : S ⊆ T := subset_insert ..
      have ext := ok T (hc.insert _) (hS.mono hst)
      have he : (⨆ x : S, f x) = ⨆ x : T, f x :=
        eq_of_len_eq
          (iSup_le fun x => le_iSup (fun x : T => f x) ⟨x,hst x.2⟩)
          (base.rank.trans ext.rank.symm)
      exact he.symm ▸ le_iSup (fun x : T => f x) ⟨q i,mem_insert ..⟩
    · refine iSup_le ?_
      rintro ⟨x, hx⟩
      obtain ⟨i,rfl⟩ := hsub hx
      exact le_iSup (fun i => f (q i)) i
  change Good _ _ _ (⨆ i, f (q i), _)
  rw [e]
  exact base

public theorem lower (h : ValueData F m n a b) (hF : F.Closed)
    {ι : Type*} {q : ι → ℝ} (hd : DenseRange q) (t : ℝ) :
    let x := ⨆ i, a (q i) ⊓ b (t - q i)
    F.reg x ∧ len x = (m * n).tail t ∧ (m * n).call t ≤ F.d x - t * len x := by
  intro x
  let f (z : ℝ × ℝ) := z.1 + z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have g := h.good_dense hF hd t
  have er : len x = (m * n).tail t := by
    refine g.rank.trans ?_
    change _ = ((m.μ.prod n.μ).map f (Ioi t)).toReal
    rw [Measure.map_apply hf measurableSet_Ioi]
    rfl
  refine ⟨g.reg, er, ?_⟩
  rw [er, le_sub_iff_add_le, ← tail_mean]
  change (∫ y in Ioi t, y ∂(m.μ.prod n.μ).map f) ≤ _
  rw [setIntegral_map measurableSet_Ioi (by fun_prop) hf.aemeasurable]
  exact g.le

public theorem call_le (h : ValueData F m n a b) (hF : F.Closed) (t : ℝ) :
    (m * n).call t ≤ F.call t :=
  let g := h.lower hF denseRange_id t
  g.2.2.trans (F.le_call g.1 t)

end ValueData
end
end OAI.NumberTheory.BSD.Staircase
