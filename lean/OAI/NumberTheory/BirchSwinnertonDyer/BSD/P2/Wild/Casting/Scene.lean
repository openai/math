module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Paid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Typical outcomes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level}
open TopologicalSpace

/-- Multiplicative symmetry of a displacement law. -/
def Inverts (μ : Measure F.Time) : Prop :=
  μ.map (·⁻¹) = μ.withDensity (fun x => ENNReal.ofReal x⁻¹.R)

/-- Composition inequality for two compact sets. -/
def Composes (μ : Measure F.Time) (I J : Set F.Time) (r : ℝ) : Prop :=
  Good I → Good J → Good (I * J) → Disjoint I (I * J) →
  0 < r → (∀ x ∈ I, r ≤ x.R) →
  min (μ I) (ENNReal.ofReal r * μ J) ≤ μ (I * J)

/-- Simultaneous identities at an outcome. -/
structure Scene (C : Casting) (ω : Sample) : Prop where
  project {F L : Level} (h : F ≤ L) (I : Set F.Time) :
    MeasurableSet I → 1 ∉ I → C.xi L ω (Level.restrTime h ⁻¹' I) = C.xi F ω I
  support (F : Level) (w : Place F) :
    ω ∈ C.event F w → ∀ᵐ x ∂(C.xi F ω), x.g • w = w
  inverts (F : Level) : Inverts (C.xi F ω)
  composes (F : Level) (I J : Set F.Time) (r : ℝ) : Composes (C.xi F ω) I J r

private theorem bank (F : Level) :
    ∃ S : Set (Set F.Time), S.Countable ∧ ∀ K U, IsCompact K → IsOpen U → K ⊆ U →
      1 ∉ U → ∃ J ∈ S, Good J ∧ K ⊆ J ∧ J ⊆ U := by
  obtain ⟨b,c,-,h⟩ := exists_countable_basis F.Time
  have := c.to_subtype
  use range (fun t : Finset b => closure (⋃ i ∈ t, i.val)), countable_range _
  intro K U k u sub nu
  obtain ⟨L,l,kl,lu⟩ := exists_compact_between k u sub
  have cov : K ⊆ ⋃ i ∈ {i : b | i.val ⊆ L}, i.val := by
    intro x hx
    obtain ⟨V,v,xv,vl⟩ := h.exists_subset_of_mem_open (kl hx) isOpen_interior
    exact mem_iUnion₂.mpr ⟨⟨V,v⟩, vl.trans interior_subset, xv⟩
  obtain ⟨t,subt,tf,cover⟩ := k.elim_finite_subcover_image (fun i _ => h.isOpen i.prop) cov
  have jl : closure (⋃ i ∈ t, i.val) ⊆ L :=
    closure_minimal (iUnion₂_subset fun _ hi => subt hi) l.isClosed
  exact ⟨_, ⟨tf.toFinset,by simp⟩,
    ⟨l.of_isClosed_subset isClosed_closure jl, fun m => nu (lu (jl m))⟩,
    cover.trans subset_closure, jl.trans lu⟩

variable {C : Casting}

private theorem slim {I : Set F.Time} {ω : Sample} {r} (i : Good I) (lt : C.xi F ω I < r) :
    ∃ U, I ⊆ U ∧ IsOpen U ∧ 1 ∉ U ∧ C.xi F ω U < r := by
  obtain ⟨K,k,ik,kc⟩ := exists_compact_between i.1 isOpen_compl_singleton
    (subset_compl_singleton_iff.mpr i.2)
  have : IsFiniteMeasure ((C.xi F ω).restrict K) :=
    isFiniteMeasure_restrict.mpr (C.xi_finite ω ⟨k,subset_compl_singleton_iff.mp kc⟩).ne
  obtain ⟨U,sub,u,lu⟩ := I.exists_isOpen_lt_of_lt r ((Measure.restrict_apply_le K _).trans_lt lt)
  rw [Measure.restrict_apply u.measurableSet] at lu
  exact ⟨_, subset_inter sub ik, u.inter isOpen_interior,
    fun m => kc (interior_subset m.2) rfl,
    (measure_mono (inter_subset_inter_right U interior_subset)).trans_lt lu⟩

private lemma Law.compose' (h : C.Law) (I J : Set F.Time) (r : ℝ) :
    ∀ᵐ ω ∂C.P, Composes (C.xi F ω) I J r := by
  unfold Composes
  simp only [eventually_imp_distrib_left]
  intro i j k d p l
  filter_upwards [h.compose I J r i j k d p l] with ω hm
  replace hm := ENNReal.ofReal_le_ofReal hm
  rwa [ENNReal.ofReal_min, ENNReal.ofReal_mul p.le,
    ofReal_measureReal (C.xi_finite _ i).ne, ofReal_measureReal (C.xi_finite _ j).ne,
    ofReal_measureReal (C.xi_finite _ k).ne] at hm

private theorem Law.compose_all (h : C.Law) (F : Level) :
    ∀ᵐ ω ∂C.P, ∀ I J r, Composes (C.xi F ω) I J r := by
  obtain ⟨S,c,s⟩ := bank F
  have := c.to_subtype
  have ae : ∀ᵐ ω ∂C.P, ∀ I J : S, ∀ r : ℚ, Composes (C.xi F ω) I J r := by
    simp only [ae_all_iff]
    exact fun I J r => h.compose' _ _ _
  filter_upwards [ae] with ω hω I J r i j k d p l
  have lim : Tendsto ENNReal.ofReal (𝓝[<] r) (𝓝 (ENNReal.ofReal r)) :=
    ENNReal.continuous_ofReal.continuousWithinAt
  refine le_of_tendsto (tendsto_const_nhds.min (ENNReal.Tendsto.mul lim
    (.inr (C.xi_finite _ j).ne) tendsto_const_nhds (.inr ENNReal.ofReal_ne_top))) ?_
  filter_upwards [Ioo_mem_nhdsLT p] with a ha
  by_contra! bad
  obtain ⟨q,aq,qr⟩ := exists_rat_btwn ha.2
  obtain ⟨U,ku,u,un,lu⟩ := slim k bad
  obtain ⟨A,B,o,b,ia,kb,ab⟩ := normal_separation i.1.isClosed k.1.isClosed d
  obtain ⟨P,Q,po,qo,ip,jq,pq⟩ := generalized_tube_lemma i.1 j.1
    ((u.inter b).preimage continuous_mul)
    (fun x hx => subset_inter ku kb (mul_mem_mul hx.1 hx.2))
  have ne : IsOpen ({1}ᶜ : Set F.Time) := isOpen_compl_singleton
  obtain ⟨I',si,gi,ii,si'⟩ := s I _ i.1 (po.inter (o.inter
    ((isOpen_lt continuous_const TimeType.continuous_R).inter ne)))
    (fun x hx => ⟨ip hx, ia hx, qr.trans_le (l x hx), subset_compl_singleton_iff.mpr i.2 hx⟩)
    (fun m => m.2.2.2 rfl)
  obtain ⟨J',sj,gj,jj,sj'⟩ := s J _ j.1 (qo.inter ne)
    (subset_inter jq (subset_compl_singleton_iff.mpr j.2)) (fun m => m.2 rfl)
  have mul : I' * J' ⊆ U ∩ B := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact @pq (x,y) ⟨(si' hx).1, (sj' hy).1⟩
  have e := hω ⟨I',si⟩ ⟨J',sj⟩ q gi gj
    ⟨gi.1.mul gj.1, fun m => un (mul m).1⟩
    (ab.mono (fun _ hx => (si' hx).2.1) (fun _ hy => (mul hy).2))
    (ha.1.trans aq) (fun _ hx => (si' hx).2.2.1.le)
  exact lu.not_ge <| (min_le_min (measure_mono ii) (mul_le_mul'
    (ENNReal.ofReal_le_ofReal aq.le) (measure_mono jj))).trans
    (e.trans (measure_mono (mul.trans inter_subset_left)))

theorem Law.scene (h : C.Law) : ∀ᵐ ω ∂C.P, C.Scene ω := by
  filter_upwards [
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun L =>
      ae_all_iff.mpr fun e : F ≤ L => h.project e,
    ae_all_iff.mpr fun F => ae_all_iff.mpr (h.support F),
    ae_all_iff.mpr h.inversion, ae_all_iff.mpr h.compose_all] with ω p s i c
  exact ⟨fun e => p _ _ e, s, i, c⟩

lemma paid_xi (C : Casting) {s : Set F.Time} (hs : MeasurableSet s) :
    Paid C.P (fun ω => C.xi F ω s) (gammaTotal F s) :=
  ⟨((C.xi F).measurable_coe hs).aemeasurable, C.lintegral_xi F hs⟩

variable {X : Type*} [MeasurableSpace X]

/-- Local agreement of measures. -/
def Agree (μ ν : Measure X) (s : Set X) : Prop := μ.restrict s = ν.restrict s

namespace Agree
variable {μ ν : Measure X} {s t : Set X}

lemma apply (h : Agree μ ν s) (sub : t ⊆ s) : μ t = ν t := by
  rw [← Measure.restrict_eq_self μ sub, h, Measure.restrict_eq_self ν sub]

lemma mono (h : Agree μ ν s) (sub : t ⊆ s) : Agree μ ν t := by
  rw [Agree, ← Measure.restrict_restrict_of_subset sub, h,
    Measure.restrict_restrict_of_subset sub]

lemma of_null (a : μ s = 0) (b : ν s = 0) : Agree μ ν s := by
  rw [Agree, Measure.restrict_eq_zero.mpr a, Measure.restrict_eq_zero.mpr b]

lemma ext (hs : MeasurableSet s) (h : ∀ u, MeasurableSet u → u ⊆ s → μ u = ν u) :
    Agree μ ν s := by
  unfold Agree
  ext u hu
  rw [Measure.restrict_apply hu,Measure.restrict_apply hu]
  exact h _ (hu.inter hs) inter_subset_right

lemma singleton {x : X} (h : μ {x} = ν {x}) : Agree μ ν {x} := by
  rw [Agree,Measure.restrict_singleton,Measure.restrict_singleton,h]

lemma union (h : Agree μ ν s) (k : Agree μ ν t) : Agree μ ν (s ∪ t) :=
  Measure.restrict_union_congr.mpr ⟨h,k⟩

lemma iUnion {ι : Type*} [Countable ι] {u : ι → Set X} (h : ∀ i, Agree μ ν (u i)) :
    Agree μ ν (⋃ i, u i) :=
  Measure.restrict_iUnion_congr.mpr h
end Agree

namespace Inverts
variable {μ ν : Measure F.Time}

lemma apply (h : Inverts μ) {s} (hs : MeasurableSet s) :
    μ s⁻¹ = ∫⁻ x in s, ENNReal.ofReal x⁻¹.R ∂μ := by
  rw [← withDensity_apply _ hs, ← h, Measure.map_apply measurable_inv hs]
  rfl

lemma flip (h : Inverts μ) (k : Inverts ν) {s} (hs : MeasurableSet s)
    (eq : Agree μ ν s) : Agree μ ν s⁻¹ := by
  apply Agree.ext hs.inv
  intro u hu sub
  rw [← inv_inv u,h.apply hu.inv,k.apply hu.inv, eq.mono (by simpa using inv_subset_inv.mpr sub)]

lemma gamma_smul (w : Place F) (r : ℝ≥0∞) : Inverts (r • gamma F w) := by
  unfold Inverts
  ext s hs
  rw [Measure.map_apply measurable_inv hs, Measure.smul_apply,withDensity_apply _ hs,
    Measure.restrict_smul,lintegral_smul_measure]
  congr 1
  have e := lintegral_gamma_inv F w ((measurable_const (a := (1:ℝ≥0∞))).indicator hs.inv)
  rw [lintegral_indicator hs.inv, setLIntegral_one] at e
  change gamma F w s⁻¹ = _
  rw [← e, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

end Inverts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
