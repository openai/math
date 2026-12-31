module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Optics
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Float

/-! Phase-local triangle jet test via subadditivity of the loss defect. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


private lemma branching (f : Fin (n+1) → ℝ) (g d : Fin n → ℝ) (total : ℝ)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 0 ≤ d i)
    (step : ∀ i, g i + f i.castSucc = d i + f i.succ) (endpay : f (Fin.last n) = total) :
    (∀ i, g i ≤ (∑ i, d i) + total) ∧ (∀ j, f j ≤ (∑ i, d i) + total) := by
  let S (j : Fin (n+1)) := {i : Fin n | j ≤ i.castSucc}.toFinset
  have tail (i : Fin n) :
      ∑ k ∈ S i.castSucc, d k = d i + ∑ k ∈ S i.succ, d k := by
    have ins : S i.castSucc = insert i (S i.succ) := by
      ext k; simp [S]; omega
    rw [ins,Finset.sum_insert (by simp [S,Fin.succ_le_castSucc_iff])]
  have bound j : f j ≤ (∑ i ∈ S j, d i) + total := by
    induction j using Fin.reverseInduction with
    | last => rw [endpay]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hd i)
    | cast i ih => rw [tail]; linarith only [ih,step i,hg i]
  have hi j : (∑ i ∈ S j, d i) + total ≤ (∑ i, d i) + total :=
    add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hd i)) le_rfl
  refine ⟨fun i => le_trans ?_ (hi i.castSucc),fun j => (bound j).trans (hi j)⟩
  rw [tail]; linarith only [bound i.succ,step i,hf i.castSucc]

structure Peeks (s t r budget : ℝ) (loss : ℝ → ℝ≥0∞) (e : ℝ) : Prop where
  trail : Trail s loss r (-e)
  finite : loss t ≠ ⊤
  bound : (loss t).toReal ≤ budget + t^2/(2*s)
  error : (loss t).toReal - r*t^2/(2*s) + t/s*e ∈ Set.Icc 0 budget

variable {s t : ℝ}
namespace Shadow

lemma still_floats {o : Shadow F} (f : Film o.g o.p o.M.val 1) (hs : 0 < s) :
    o.Floats s (o.still s) 0 :=
  ⟨F.rolls_triangle .., by
    rw [neg_zero]
    exact (Trail.area hs zero_le_one).transfer
      ((eventually_ge_atTop 0).mono fun _ => f.triangle hs)⟩

variable [F.Sound] [AxisAPI] [BasicAPI]

lemma Clean.peek {o : Shadow F} {C : FlagChain F.Generic n} (c : o.Clean C)
    (hs : 0 < s) (ht : 0 < t) :
    let budget := ∑ i, (ding o.g o.M (C.lo i) (C.hi i)).toReal
    (∀ i, Peeks s t (C.mass i) budget (fun u => o.loss s u C i) (o.tick s C i)) ∧
    (∀ j, Peeks s t (rk (C.cut j)) budget (fun u => o.lossUp s u (C.cut j)) (o.reading s (C.cut j))) := by
  have h := still_floats c.film hs
  let d i := (ding o.g o.M (C.lo i) (C.hi i)).toReal
  let f j := (o.lossUp s t (C.cut j)).toReal
  let g i := (o.loss s t C i).toReal
  let b := c.berth h hs
  have vf j := (c.prefix_film j).estimate hs h.rolls (c.read h hs j) ht
  have vg i := (b i).film.estimate hs (b i).rolls (b i).trail ht
  have step i : g i + f i.castSucc = d i + f i.succ := by
    exact (ENNReal.toReal_add (vg i).1 (vf i.castSucc).1).symm.trans
      ((congrArg ENNReal.toReal (fragment_split o.M o.g (C.le i) (o.still s t)).symm).trans
        (ENNReal.toReal_add (c.intact i) (vf i.succ).1))
  have last : f (Fin.last n) = t^2/(2*s) := by
    simp only [f,lossUp]
    simp
    rw [still,c.film.triangle hs ht.le,one_mul,ENNReal.toReal_ofReal (by positivity)]
  have costs := branching f g d _ (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) step last
  let f' j := f j - rk (C.cut j)*t^2/(2*s) + t/s*o.reading s (C.cut j)
  let g' i := g i - C.mass i*t^2/(2*s) + t/s*o.tick s C i
  have errors := branching f' g' d 0 (fun j => (vf j).2) (fun i => (vg i).2)
    (fun _ => ENNReal.toReal_nonneg) (fun i => by
      unfold f' g' tick Shadow.step reading FlagChain.mass FlagChain.lo FlagChain.hi
      rw [show g i = _ from eq_sub_of_add_eq (step i)]
      ring) (by
      have zero : o.reading s ⊤ = 0 := by
        simp [reading,depth,F.basic.rk_top,h.total.second_eq]
      simp [f',last,F.basic.rk_top,zero])
  simp only [add_zero] at errors
  exact ⟨fun i => ⟨(b i).trail,(vg i).1,costs.1 i,(vg i).2,errors.1 i⟩,
    fun j => ⟨c.read h hs j,(vf j).1,costs.2 j,(vf j).2,errors.2 j⟩⟩

end Shadow

private theorem local_estimate {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d} (budget : Integrable d μ) {q} (cost : ∫ z, d z ∂μ ≤ q)
    (hs : 0 < s) (ht : 0 < t) {r : ℝ}
    (loss : ℝ → X → ℝ≥0∞) (meas : ∀ u, AEMeasurable (loss u) μ)
    {e} (peek : ∀ᵐ z ∂μ, Peeks s t r (d z) (fun u => loss u z) (e z)) :
    Estimate μ s t r q (loss t) e := by
  let c := r*t^2/(2*s)
  let error z := (loss t z).toReal - c + t/s*e z
  have pos : 0 ≤ᵐ[μ] error := peek.mono fun _ h => h.error.1
  have li : Integrable (fun z => (loss t z).toReal) μ := by
    refine (budget.add (integrable_const (t^2/(2*s)))).mono'
      (meas _).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [peek] with z h
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact h.bound
  have mi : Integrable (fun z => (loss t z).toReal - c) μ := li.sub (integrable_const c)
  have ei : Integrable error μ := by
    have em : AEMeasurable e μ := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop
        (f := fun u z => -(s/u*(loss u z).toReal - r*u/2))
        (fun _ => ((aemeasurable_const.mul (meas _).ennreal_toReal).sub aemeasurable_const).neg)
        (peek.mono fun _ h => ?_)
      simpa using h.trail.limit.neg
    refine budget.mono' ((mi.aestronglyMeasurable).add
      (aemeasurable_const.mul em).aestronglyMeasurable) ?_
    filter_upwards [peek,pos] with z h hz
    rw [Real.norm_of_nonneg hz]; exact h.error.2
  have te : Integrable (fun z => t/s*e z) μ :=
    (ei.sub mi).congr (Eventually.of_forall fun _ => add_sub_cancel_left ..)
  refine ⟨peek.mono fun _ h => h.finite,li,(te.div_const (t/s)).congr
    (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ (by positivity)), fun A => ?_⟩
  rw [mul_comm _ (μ.real A),← smul_eq_mul,← setIntegral_const,
    ← integral_sub li.integrableOn (integrable_const _), ← integral_const_mul,
    ← integral_add mi.integrableOn te.integrableOn]
  exact ⟨setIntegral_nonneg_of_ae pos,(setIntegral_le_integral ei pos).trans
    ((integral_mono_ae ei budget (peek.mono fun _ h => h.error.2)).trans cost)⟩

theorem triangleTests [F.Sound] [AxisAPI] [BasicAPI] [RRAPI]
    {R : Radar F} (jet : R.JetLaws) {M : F.Model} (hm : M.Admissible) : TriangleTests R M := by
  intro n C hc p hp s hs t ht
  have cost := jet.defect_cost hm hc.1 {p} (by simpa)
  rw [Finset.sum_singleton] at cost
  have budget := jet.defect_integrable hp hm hc.1
  have ae := Shadow.clean_ae jet hm hc hp
  constructor
  · exact fun i => local_estimate budget cost hs ht (fun u z => (shadow R M p z).loss s u C i)
      (fun u => jet.meas hp (M.sect (C.lo i) (C.hi i))
        (fragment M (C.lo i) (C.hi i) (F.triangle p s u M.val))) (ae.mono fun _ c => (c.peek hs ht).1 i)
  · exact fun i => local_estimate budget cost hs ht
      (fun u z => (shadow R M p z).lossUp s u (C.cut i))
      (fun u => jet.meas hp (M.tip (C.cut i)) (F.triangle p s u M.val)) (ae.mono fun _ c => (c.peek hs ht).2 i)
