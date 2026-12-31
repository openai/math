module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fair
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Near

/-! From summed-cost certificates to pointwise bills. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


private lemma sum_fatou {I : Type} [Fintype I] (f : ℕ → I → ℝ≥0∞) :
    ∑ i, liminf (fun k => f k i) atTop ≤ liminf (fun k => ∑ i, f k i) atTop := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  simpa only [lintegral_count,tsum_fintype] using
    lintegral_liminf_le (μ := Measure.count) (f := f) (fun _ => measurable_of_finite _)

private lemma fatou {I : Type} [Fintype I] {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (f : ℕ → ∀ i, Ω i → ℝ) (c : ℝ)
    (int : ∀ k i, Integrable (f k i) (μ i))
    (nonneg : ∀ k i, 0 ≤ᵐ[μ i] f k i)
    (bound : ∀ k, ∑ i, ∫ z, f k i z ∂μ i ≤ c) :
    ∃ d : ∀ i, Ω i → ℝ,
      (∀ i, Integrable (d i) (μ i)) ∧
      ∑ i, ∫ z, d i z ∂μ i ≤ c ∧
      ∀ i, ∀ᵐ z ∂μ i, ∀ ε > 0, ∃ᶠ k in atTop, f k i z ≤ d i z + ε := by
  have hn k i := integral_nonneg_of_ae (nonneg k i)
  have hc : 0 ≤ c := le_trans (Finset.sum_nonneg fun i _ => hn 0 i) (bound 0)
  let g i k z := ENNReal.ofReal (f k i z)
  have mg i k : AEMeasurable (g i k) (μ i) := (int k i).aemeasurable.ennreal_ofReal
  let h i z := liminf (fun k => g i k z) atTop
  have mh i : AEMeasurable (h i) (μ i) := by
    unfold h
    simp_rw [liminf_eq_iSup_iInf_of_nat]
    exact .iSup fun _ => .iInf fun k => .iInf fun _ => mg i k
  have cost : ∑ i, ∫⁻ z, h i z ∂μ i ≤ ENNReal.ofReal c := by
    refine le_trans (Finset.sum_le_sum (fun i _ => lintegral_liminf_le' (mg i)))
      (le_trans (sum_fatou (fun k i => ∫⁻ z, g i k z ∂μ i)) ?_)
    refine le_trans (liminf_le_liminf (Eventually.of_forall fun k => ?_)) (liminf_const _).le
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (bound k))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn k i)]
    exact Finset.sum_le_sum fun i _ => (ofReal_integral_eq_lintegral_ofReal (int k i) (nonneg k i)).ge
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  have finite i := ENNReal.sum_ne_top.mp fin i (Finset.mem_univ _)
  have ae i := ae_lt_top' (mh i) (finite i)
  refine ⟨fun i z => (h i z).toReal,
    fun i => integrable_toReal_of_lintegral_ne_top (mh i) (finite i), ?_, ?_⟩
  · rw [← ENNReal.toReal_ofReal hc]
    refine le_trans ?_ (ENNReal.toReal_mono ENNReal.ofReal_ne_top cost)
    rw [ENNReal.toReal_sum (fun i _ => finite i)]
    exact Finset.sum_le_sum fun i _ => (integral_toReal (mh i) (ae i)).le
  · intro i
    filter_upwards [ae i] with z hz
    intro ε he
    have lt : h i z < ENNReal.ofReal ((h i z).toReal + ε) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hz.ne).mpr (lt_add_of_pos_right _ he)
    exact (frequently_lt_of_liminf_lt (h := lt)).mono fun k hk =>
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hk |>.le

lemma Shadow.Near.total {o : Shadow F} {Y Z : m.Index → ℝ → F}
    (near : o.Near Y Z) (s) {e} (h : o.Floats s.val (Y s) e) :
    Trail s.val (fun t => o.g o.M.val (Z s t)) 1 (-e) := by
  have tri x y z : o.g x y ≤ o.g x z + o.g (x ⊓ z) y :=
    (o.g.triangle x (x ⊓ z) y).trans_eq (by rw [o.g.inf])
  exact Trail.like s.pos h.total (near s).2 (near s).1
    (fun _ => tri ..) (fun _ => tri ..)

variable {R : Radar F} {M : F.Model}

namespace Basin.Pass
variable {p : Nat.Primes} {z : PhasePair G p} {b : Basin F p} {P : Curve b.m}
    {a c : ℝ}

lemma mono (h : b.Pass R M z P a) (le : a ≤ c) : b.Pass R M z P c := by
  obtain ⟨Z,r,n,k,t,u,v⟩ := h
  exact ⟨Z,r,n,k,t,u,v.trans (by gcongr)⟩

lemma nonneg (f : Film (R.j p z) p M.val 1)
    (h : ∀ s, (shadow R M p z).Floats s.val (b.Y z s) 0)
    (pass : b.Pass R M z P c) (convex : 0 ≤ P.curv) : 0 ≤ c := by
  obtain ⟨Z,r,n,k,t,u,v⟩ := pass
  have pay := (f.support r t u (e := 0)
    (fun s => by rw [Curve.eval_zero]; exact n.total s (h s)) convex).trans v
  rw [one_smul,sub_zero,real_inner_self_eq_norm_sq,inner_zero_right] at pay
  linarith

end Basin.Pass

theorem Trial.Receipted.sponsored [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]
    (jet : R.JetLaws) (hm : M.Admissible)
    {S} {b : Trial F S} (h : b.Level R M)
    {A cost} (receipts : b.Receipted R M A cost) :
    b.Sponsored R M A cost := by
  unfold Receipted at receipts
  rw [frequently_atTop] at receipts
  choose t ht bills using fun n : ℕ => receipts n
  choose f i pay pass using bills
  have high : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have nonneg (n : ℕ) (p : S) : 0 ≤ᵐ[legMeasure G p] f n p := by
    filter_upwards [pass n p,(h.level p).floats] with z ok floats
    exact ok.nonneg (jet.film_model (h.good _ p.property) z hm) floats
      (fun s => mul_nonneg ((Nat.cast_nonneg _).trans (ht n)) ((A p).pos z s).le)
  obtain ⟨d,int,cheap,low⟩ := fatou (fun p : S => legMeasure G p) f (2*cost) i nonneg pay
  refine ⟨d,int,cheap,fun p => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => pass n p),(h.level p).floats,low p]
    with z ok floats low
  refine ⟨fun s => by rw [Curve.eval_zero]; exact floats s,fun ε he => ?_⟩
  rw [frequently_atTop]
  intro x
  obtain ⟨n,le,ge⟩ := ((low ε he).and_eventually (high.eventually (eventually_ge_atTop x))).exists
  exact ⟨t n, ge, (ok n).mono le⟩
