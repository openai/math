module

public import OAI.NumberTheory.BSD.C02.Charge.Gauge
public import OAI.NumberTheory.RankCircuits.Spectrum.Action
import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
import OAI.NumberTheory.RankCircuits.Virtual.Dominated
import OAI.NumberTheory.RankCircuits.Momentum.Tails
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Existence and accuracy of gauge quadratures

Piecewise arguments will use cutting along finitely many walls. We encode
the partition construction in a filter `diced` on cells, with an
elimination rule for any predicate that glues under cuts.

As a first application: almost every point has an open pane neighborhood
where tagging a tile with that point is permitted. Finitely many such
neighborhoods suffice except for a small tail. Cut them up into disjoint
tiles (dropping the walls, which are null). Thus `gauge` is nontrivial.

Also: `gauge_scale` (equivariance under dilations) and `gauge_accurate`
(L¹ accuracy of sampling, via Vitali–Carathéodory).
-/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Sampler

open RankCircuits Spectrum Momentum
open Filter Set MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

local notation "μ" => Λ Plane

structure Glues (Q : Set Plane → Prop) : Prop where
  empty : Q ∅
  cut {U : Set Plane} {x : Plane} {b : ℝ} (h : IsCut U x b)
    (l : Q (U ∩ half x b)) (r : Q (U ∩ half (-x) (-b))) : Q U

private def Tail (s : Set (Set Plane)) (U : Set Plane) : Prop :=
  ∀ V ⊆ U, IsCell V → V.Nonempty → V ∈ s

/-- Filter of cells small enough to decide finitely many cell predicates. -/
def diced : Filter (Set Plane) where
  sets := {s | ∀ Q, Glues Q →
    (∀ U, IsCell U → Tail s U → Q U) → ∀ U, IsCell U → Q U}
  univ_sets _ _ h U hU := h U hU fun _ _ _ _ => trivial
  sets_of_superset hs h _ g good := hs _ g fun U hU t =>
    good U hU fun V sub hV n => h (t V sub hV n)
  inter_sets {a b} ha hb Q g good := by
    apply ha Q g
    apply hb (fun U => Tail a U → Q U)
    · refine ⟨fun _ => g.empty, fun h l r t => g.cut h (l ?_) (r ?_)⟩
      all_goals exact fun V sub => t V (sub.trans inter_subset_left)
    · exact fun U hU t' t => good U hU fun V sub v n => ⟨t V sub v n, t' V sub v n⟩

lemma Glues.of_diced {Q} (g : Glues Q) (h : ∀ᶠ U in diced, Q U)
    (U) (hU : IsCell U) : Q U := by
  refine h Q g ?_ U hU
  intro V hV t
  rcases V.eq_empty_or_nonempty with rfl | n
  · exact g.empty
  · exact t V (Subset.refl _) hV n

lemma diced_cell : ∀ᶠ U in diced, IsCell U ∧ U.Nonempty :=
  fun _ _ h U hU => h U hU fun _ _ v n => ⟨v,n⟩

lemma disjoint_half (x : Plane) (b : ℝ) : Disjoint (half x b) (half (-x) (-b)) :=
  disjoint_left.mpr fun _ h h' => (mem_half.mp h).not_gt (by simpa [inner_neg_left] using h')

lemma diced_decides {V} (hV : IsCell V) :
    ∀ᶠ U in diced, U ⊆ V ∨ Disjoint U V := by
  induction hV with
  | univ => exact Eventually.of_forall fun _ => .inl (subset_univ _)
  | empty => simp
  | @cut V _ x b hx hok ih =>
    intro Q g good
    apply ih Q g
    intro U hU t
    rcases U.eq_empty_or_nonempty with rfl | n
    · exact g.empty
    rcases t U (Subset.refl _) hU n with s | d
    · have h : IsCut U x b := ⟨hU, hx, fun h => hok (s h)⟩
      apply g.cut h
      · exact good _ h.left fun _ sub _ _ => .inl (sub.trans (inter_subset_inter_left _ s))
      · exact good _ h.flip.left fun _ sub _ _ => .inr
          ((disjoint_half x b).symm.mono (sub.trans inter_subset_right) inter_subset_right)
    · exact good U hU fun _ sub _ _ => .inr (d.mono sub inter_subset_left)

lemma diced_decides_all {ι : Type*} [Finite ι] (V : ι → Pane) :
    ∀ᶠ U in diced, ∀ i, U ⊆ (V i).U ∨ Disjoint U (V i).U :=
  eventually_all.mpr fun i => diced_decides (V i).cell

lemma ae_cut {x : Plane} (hx : x ≠ 0) (b : ℝ) :
    ∀ᵐ q ∂μ, q ∈ half x b ∨ q ∈ half (-x) (-b) := by
  filter_upwards [Virtual.wall_null hx b] with q h
  simpa only [mem_half, inner_neg_left, neg_lt_neg_iff] using lt_or_gt_of_ne h

lemma ae_ne : ∀ᵐ q ∂μ, q ≠ 0 :=
  (compl_mem_ae_iff.mpr (Λ_singleton_zero Plane))

lemma ae_momentum_neBot : (ae μ).NeBot := by
  rw [ae_neBot]
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : Plane)
  have e := Λ_halfspace x zero_lt_one
  rw [h, Measure.coe_zero, Pi.zero_apply, div_one] at e
  exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx)).ne e

lemma exists_cell {q : Plane} {V : Set Plane} (hV : V ∈ 𝓝 q) :
    ∃ U : Set Plane, IsCell U ∧ q ∈ U ∧ U ⊆ V := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp hV
  let I := {U : Set Plane // IsCell U ∧ q ∈ U}
  have : Nonempty I := ⟨⟨univ,.univ,trivial⟩⟩
  suffices H : ∃ i : I, Metric.sphere q r ⊆ interior i.valᶜ by
    obtain ⟨i,hi⟩ := H
    refine ⟨_, i.2.1, i.2.2, subset_trans ?_ s⟩
    intro z hz
    rw [Metric.mem_ball]
    by_contra! bad
    obtain ⟨y,hy,hy'⟩ := i.2.1.convex.isPreconnected.intermediate_value i.2.2 hz
      (continuous_id.dist continuous_const).continuousOn
      ⟨by simpa using hr.le, bad⟩
    exact interior_subset (hi hy') hy
  apply (isCompact_sphere q r).elim_directed_cover
    (fun i : I => interior i.valᶜ) (fun _ => isOpen_interior)
  · intro z hz
    have ne : z ≠ q := dist_pos.mp ((Metric.mem_sphere.mp hz).symm ▸ hr)
    let x := z - q
    have lt : ⟪x, q⟫ < ⟪x, z⟫ := by
      rw [← sub_pos, ← inner_sub_right]
      exact real_inner_self_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨b,hb,hq,hz⟩ : ∃ b : ℝ, b ≠ 0 ∧ ⟪x, q⟫ < b ∧ b < ⟪x, z⟫ := by
      obtain ⟨b,a,c⟩ := exists_between lt
      by_cases h : b = 0
      · obtain ⟨d,f,g⟩ := exists_between a
        exact ⟨d,(h ▸ g.ne),f,g.trans c⟩
      · exact ⟨b,h,a,c⟩
    refine mem_iUnion.mpr ⟨⟨_,isCell_half x hb,hq⟩, ?_⟩
    have g := (isCell_half (-x) (neg_ne_zero.mpr hb)).isOpen
    exact interior_maximal (disjoint_half x b).symm.subset_compl_right g
      (by simpa [inner_neg_left])
  · intro i j
    refine ⟨⟨_,i.2.1.inter j.2.1,i.2.2,j.2.2⟩, ?_, ?_⟩
    · exact interior_mono (compl_subset_compl.mpr inter_subset_left)
    · exact interior_mono (compl_subset_compl.mpr inter_subset_right)

lemma exists_pane {q : Plane} (hq : q ≠ 0) {V : Set Plane} (hV : V ∈ 𝓝 q) :
    ∃ U : Pane, q ∈ U.U ∧ U.U ⊆ V := by
  obtain ⟨U,h,qU,s⟩ := exists_cell (inter_mem hV (isOpen_ne_fun continuous_id
    continuous_const |>.mem_nhds hq))
  exact ⟨⟨U,h,fun z => (s z).2 rfl⟩,qU,s.trans inter_subset_left⟩

namespace Pane

lemma ext {U V : Pane} (e : U.U = V.U) : U = V := by
  cases U; cases V; cases e; rfl

@[expose] def empty : Pane := ⟨∅, .empty, notMem_empty _⟩

variable (U : Pane)

lemma meas : MeasurableSet U.U := U.cell.isOpen.measurableSet

lemma finite : (μ U.U) < ∞ := by
  have h : 0 ∈ (closure U.U)ᶜ := fun h => U.away (U.cell.closedAt_zero h)
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds h)
  refine lt_of_le_of_lt (measure_mono ?_) (Λ_tail_lt_top Plane hr)
  intro q hq
  by_contra bad
  have : q ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt bad
  exact s this (subset_closure hq)

lemma integrable (d : ℝ) :
    Integrable (U.U.indicator (fun _ => d)) μ :=
  (integrable_indicator_iff U.meas).mpr (integrableOn_const U.finite.ne)

lemma costed (d : ℝ) :
    Costed (U.U.indicator (fun _ => d)) :=
  (U.integrable d).pos_part

@[expose] def mass : ℝ := (μ).real U.U

lemma mass_nonneg : 0 ≤ U.mass := measureReal_nonneg

end Pane

/-! ## Producing fine partial partitions -/

namespace Sample

@[expose] def unit (U : Pane) (q : Plane) : Sample where
  ι := Unit
  tile _ := U
  tag _ := q
  disj _ _ h := (h (Subsingleton.elim ..)).elim

lemma union_unit (U q) : (unit U q).union = U.U := by
  change (⋃ _ : Unit, U.U) = _
  exact iUnion_const _

lemma tile_sub (s : Sample) (i) : (s.tile i).U ⊆ s.union :=
  subset_iUnion (fun j => (s.tile j).U) i

lemma meas (s : Sample) : MeasurableSet s.union :=
  MeasurableSet.iUnion fun i => (s.tile i).meas

private def join (s t : Sample) (h : Disjoint s.union t.union) : Sample where
  ι := s.ι ⊕ t.ι
  tile := Sum.elim s.tile t.tile
  tag := Sum.elim s.tag t.tag
  disj := by
    rintro (i|i) (j|j) n
    · exact s.disj (fun e => n (congrArg _ e))
    · exact h.mono (s.tile_sub i) (t.tile_sub j)
    · exact h.symm.mono (t.tile_sub i) (s.tile_sub j)
    · exact t.disj (fun e => n (congrArg _ e))

private lemma union_join (s t : Sample) (h) :
    (join s t h).union = s.union ∪ t.union := by
  change (⋃ i : s.ι ⊕ t.ι, (Sum.elim s.tile t.tile i).U) = _
  rw [iUnion_sum]
  rfl

private lemma partition {P : Pane → Plane → Prop} (hp : Fine P)
    {ι : Type} [Finite ι] (V : ι → Pane)
    (good : ∀ i, ∃ q, ∀ U : Pane, U.U ⊆ (V i).U → P U q) :
    ∃ s : Sample, Nonempty s.ι ∧ s.Good P ∧
      ∀ᵐ q ∂μ, (∃ i, q ∈ (V i).U) → q ∈ s.union := by
  let Q (U : Set Plane) : Prop :=
    ∃ s : Sample, Nonempty s.ι ∧ s.Good P ∧ s.union ⊆ U ∧
      ∀ᵐ q ∂μ, (∃ i, q ∈ (V i).U) → q ∈ U → q ∈ s.union
  suffices h : Q univ by
    obtain ⟨s,n,g,_,hs⟩ := h
    exact ⟨s,n,g,hs.mono fun _ a b => a b trivial⟩
  have trivialCase (U : Set Plane) (h : ∀ i, Disjoint U (V i).U) : Q U := by
    have := ae_momentum_neBot
    obtain ⟨z,A,_,a⟩ := Eventually.exists hp
    refine ⟨unit .empty z, ⟨()⟩, fun _ => a .empty (empty_subset A), ?_, ?_⟩
    · rw [union_unit]; exact empty_subset _
    · filter_upwards
      rintro q ⟨i,hi⟩ hq
      exact (disjoint_left.mp (h i) hq hi).elim
  have g : Glues Q := by
    refine ⟨trivialCase ∅ (by simp), ?_⟩
    rintro U x b hx ⟨s,⟨i⟩,gs,su,hs⟩ ⟨t,_,gt,tu,ht⟩
    have d := (disjoint_half x b).mono (su.trans inter_subset_right) (tu.trans inter_subset_right)
    refine ⟨join s t d, ⟨Sum.inl i⟩, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact gs i
      · exact gt j
    · rw [union_join]
      exact union_subset (su.trans inter_subset_left) (tu.trans inter_subset_left)
    · filter_upwards [hs,ht,ae_cut hx.dir b] with q l r c hq qu
      rw [union_join]
      exact c.imp (fun a => l hq ⟨qu,a⟩) (fun a => r hq ⟨qu,a⟩)
  refine g.of_diced ?_ univ .univ
  filter_upwards [diced_cell,diced_decides_all V] with U hU h
  by_cases hin : ∃ i, U ⊆ (V i).U
  · obtain ⟨i,sub⟩ := hin
    obtain ⟨q,hq⟩ := good i
    let A : Pane := ⟨U,hU.1, fun z => (V i).away (sub z)⟩
    refine ⟨unit A q, ⟨()⟩, fun _ => hq A sub, ?_, ?_⟩
    · rw [union_unit]
    · rw [union_unit]; exact Eventually.of_forall fun _ _ => id
  · exact trivialCase U fun i => (h i).resolve_left (fun s => hin ⟨i,s⟩)

end Sample

lemma Audit.exists_accept (a : Audit) : ∃ s, a.Accept s := by
  classical
  -- Suitable pane neighborhoods cover a.e.
  let I := {V : Pane // ∃ q, ∀ U : Pane, U.U ⊆ V.U → a.P U q}
  have cov : ∀ᵐ q ∂μ, q ∈ ⋃ i : I, i.val.U := by
    filter_upwards [ae_ne, a.fine] with q ne h
    obtain ⟨W,w,g⟩ := h
    obtain ⟨V,hq,s⟩ := exists_pane ne w
    exact mem_iUnion.mpr ⟨⟨V,q,fun U u => g U (u.trans s)⟩,hq⟩
  -- Finite subcover up to small tail.
  obtain ⟨T,c,e⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : I => i.val.U) (fun i => i.val.cell.isOpen)
  rw [← e] at cov
  have := c.to_subtype
  let R (F : Finset T) := (⋃ i ∈ F, i.val.val.U)ᶜ
  have ma (F) : MeasurableSet (R F) :=
    (isOpen_biUnion (fun i _ => i.val.val.cell.isOpen)).measurableSet.compl
  have an : Antitone R := fun _ _ h => compl_subset_compl.mpr (biUnion_subset_biUnion_left h)
  have lim := tendsto_setIntegral_of_antitone ma an ⟨∅,a.integrable.integrableOn⟩
  have z : ∫ q in ⋂ F, R F, a.w q ∂μ = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [cov] with q h hh
    obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp h
    exact False.elim ((mem_iInter.mp hh {⟨i,hi⟩}) (mem_iUnion₂.mpr
      ⟨⟨i,hi⟩, Finset.mem_singleton_self _, hqi⟩))
  rw [z] at lim
  obtain ⟨F,hF⟩ := (lim.eventually (gt_mem_nhds a.pos)).exists
  -- Partition the corresponding finite family.
  obtain ⟨s,n,g,hs⟩ := Sample.partition a.fine
    (fun i : F => i.val.val.val) (fun i => i.val.val.property)
  refine ⟨s,n,g,lt_of_le_of_lt ?_ hF⟩
  apply setIntegral_mono_set a.integrable.integrableOn (Eventually.of_forall a.nonneg)
  filter_upwards [hs] with q h hq hin
  obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp hin
  exact hq (h ⟨⟨i,hi⟩,hqi⟩)

lemma Fine.of_ae {P : Pane → Plane → Prop} (h : ∀ᵐ q ∂μ, ∀ U, P U q) : Fine P :=
  h.mono fun _ g => ⟨univ,univ_mem,fun U _ => g U⟩

lemma fine_true : Fine (fun _ _ => True) :=
  .of_ae (Eventually.of_forall fun _ _ => trivial)

lemma Fine.and {P Q} (h : Fine P) (g : Fine Q) : Fine (fun U q => P U q ∧ Q U q) := by
  filter_upwards [h,g]
  rintro q ⟨V,v,a⟩ ⟨W,w,b⟩
  exact ⟨_,inter_mem v w, fun U s => ⟨a U (s.trans inter_subset_left),
    b U (s.trans inter_subset_right)⟩⟩

lemma Audit.eventually (a : Audit) : ∀ᶠ s in gauge, a.Accept s :=
  le_principal_iff.mp (iInf_le _ a)

instance : gauge.NeBot := by
  have : Nonempty Sample := ⟨.unit .empty 0⟩
  unfold gauge
  refine iInf_neBot_of_directed ?_ (fun a => principal_neBot_iff.mpr a.exists_accept)
  intro a b
  let c : Audit := ⟨_,a.fine.and b.fine,a.w + b.w,a.integrable.add b.integrable,
    fun q => add_nonneg (a.nonneg q) (b.nonneg q), _, lt_min a.pos b.pos⟩
  suffices h : ∀ s, c.Accept s → a.Accept s ∧ b.Accept s from
    ⟨c,principal_mono.mpr (fun s e => (h s e).1),principal_mono.mpr (fun s e => (h s e).2)⟩
  rintro s ⟨n,g,t⟩
  have h (d : Audit) (hw : d.w ≤ c.w) (he : c.ε ≤ d.ε) : s.tail d.w < d.ε :=
    lt_of_le_of_lt (integral_mono d.integrable.restrict c.integrable.restrict hw)
      (t.trans_le he)
  exact ⟨⟨n, fun i => (g i).1, h a (le_add_of_nonneg_right b.nonneg) (min_le_left ..)⟩,
    n, fun i => (g i).2, h b (le_add_of_nonneg_left a.nonneg) (min_le_right ..)⟩

private lemma privateGood {P} (h : Fine P) : ∀ᶠ s in gauge, Nonempty s.ι ∧ s.Good P :=
  (Audit.eventually ⟨P,h,0,integrable_zero _ _ _, fun _ => le_rfl,1,zero_lt_one⟩).mono
    fun _ hs => ⟨hs.1,hs.2.1⟩

lemma gauge_nonempty : ∀ᶠ s in gauge, Nonempty s.ι :=
  (privateGood fine_true).mono fun _ h => h.1

lemma Fine.eventually {P} (h : Fine P) : ∀ᶠ s in gauge, s.Good P :=
  (privateGood h).mono fun _ g => g.2

lemma gauge_tail {w : Plane → ℝ} (hw : Integrable w μ) (hn : ∀ q, 0 ≤ w q)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ s in gauge, s.tail w < ε :=
  (Audit.eventually ⟨_,fine_true,w,hw,hn,ε,he⟩).mono fun _ g => g.2.2

/-! ## Equivariance under dilations -/

open scoped Pointwise
variable {r : ℝ}

lemma me_scale (hr : 0 < r) : MeasurableEmbedding (fun q : Plane => r • q) :=
  (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv.measurableEmbedding

lemma integrable_scale (hr : 0 < r) {f : Plane → ℝ} (hf : Integrable f μ) :
    Integrable (fun q => f (r • q)) μ := by
  apply (me_scale hr).integrable_map_iff.mp
  rw [map_Λ _ hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma ae_scale (hr : 0 < r) {P : Plane → Prop} (h : ∀ᵐ q ∂μ, P q) : ∀ᵐ q ∂μ, P (r • q) := by
  apply (me_scale hr).ae_map_iff.mp
  rw [map_Λ _ hr, ae_iff, Measure.smul_apply, ae_iff.mp h, smul_zero]

lemma setIntegral_scale (hr : 0 < r) (f : Plane → ℝ) (S) :
    (∫ q in (r • ·) ⁻¹' S, f (r • q) ∂μ) = r * ∫ q in S, f q ∂μ := by
  rw [← (me_scale hr).setIntegral_map, map_Λ _ hr, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul]

@[expose] def Pane.scale (U : Pane) (hr : 0 < r) : Pane where
  U := r • U.U
  cell := U.cell.smul hr
  away := by rw [← smul_zero r, smul_mem_smul_set_iff₀ hr.ne']; exact U.away

lemma Pane.preimage_scale (U : Pane) (hr : 0 < r) :
    (r • ·) ⁻¹' (U.scale hr).U = U.U := by
  ext x
  change r • x ∈ r • U.U ↔ _
  rw [smul_mem_smul_set_iff₀ hr.ne']

lemma Pane.mul_mass_scale (U : Pane) (hr : 0 < r) :
    r * (U.scale hr).mass = U.mass := by
  simpa only [mass, preimage_scale, setIntegral_const, smul_eq_mul, mul_one] using
    (setIntegral_scale hr (fun _ => 1) (U.scale hr).U).symm

lemma Fine.scale {P} (h : Fine P) (hr : 0 < r) :
    Fine (fun U q => P (U.scale hr) (r • q)) := by
  filter_upwards [ae_scale hr h]
  rintro q ⟨V,v,g⟩
  exact ⟨_, (continuous_const_smul r).continuousAt.preimage_mem_nhds v,
    fun U s => g (U.scale hr) (image_subset_iff.mpr s)⟩

@[expose] def Sample.scale (s : Sample) (hr : 0 < r) : Sample where
  ι := s.ι
  tile i := (s.tile i).scale hr
  tag i := r • s.tag i
  disj _ _ h := disjoint_image_of_injective (me_scale hr).injective (s.disj h)

lemma Sample.tail_scale (s : Sample) (hr : 0 < r) (f) :
    r * (s.scale hr).tail f = s.tail (fun q => f (r • q)) := by
  have e : (r • ·) ⁻¹' (s.scale hr).union = s.union := by
    change (r • ·) ⁻¹' (⋃ i, ((s.tile i).scale hr).U) = ⋃ i, (s.tile i).U
    simp_rw [preimage_iUnion, Pane.preimage_scale]
  rw [tail, ← setIntegral_scale hr, preimage_compl, e]
  rfl

lemma gauge_scale (hr : 0 < r) :
    Tendsto (fun s : Sample => s.scale hr) gauge gauge := by
  apply tendsto_iInf.mpr
  intro a
  apply tendsto_principal.mpr
  filter_upwards [gauge_nonempty, (a.fine.scale hr).eventually,
    gauge_tail (integrable_scale hr a.integrable) (fun _ => a.nonneg _) (mul_pos hr a.pos)]
    with s n g t
  exact ⟨n,g,(mul_lt_mul_iff_right₀ hr).mp (by rwa [s.tail_scale])⟩

/-! ## Accuracy of gauge quadratures -/

set_option backward.isDefEq.respectTransparency false in
/-- An economical majorant with local slack. -/
lemma envelope {f : Plane → ℝ} (hf : Integrable f μ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Plane → ℝ, Integrable g μ ∧
      (∫ x, g x ∂μ) < (∫ x, f x ∂μ) + ε ∧
      (∀ᵐ q ∂μ, f q < g q) ∧
      Fine (fun U q => ∀ᵐ x ∂μ, x ∈ U.U → f q < g x) := by
  -- Apply Vitali–Carathéodory on the punctured plane.
  let i : ({0}ᶜ : Set Plane) → Plane := Subtype.val
  let v := Measure.comap i μ
  have me : MeasurableEmbedding i := .subtype_coe (measurableSet_singleton _).compl
  have e : v.map i = μ :=
    (me.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem
      (ae_ne.mono fun q h => ⟨⟨q,h⟩,rfl⟩))
  have : IsLocallyFiniteMeasure v := by
    refine ⟨fun q => ?_⟩
    obtain ⟨U,hq,_⟩ := exists_pane q.property univ_mem
    refine ⟨i ⁻¹' U.U, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (U.cell.isOpen.mem_nhds hq), ?_⟩
    rw [← me.map_apply, e]
    exact U.finite
  have hv : Integrable (fun x => f (i x)) v :=
    me.integrable_map_iff.mp (e.symm ▸ hf)
  obtain ⟨b,lt,lsc,ib,top,cost⟩ := exists_lt_lowerSemicontinuous_integral_lt _ hv he
  let g := Function.extend i (fun x => (b x).toReal) (fun _ => 0)
  have eq (x) : g (i x) = (b x).toReal := me.injective.extend_apply ..
  have ed : ∀ᵐ x ∂v, (g (i x) : EReal) = b x := by
    filter_upwards [top] with x h
    rw [eq]
    exact EReal.coe_toReal h.ne ((lt x).ne_bot)
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [← e, me.integrable_map_iff, Function.comp_def]
    simp_rw [eq]
    exact ib
  · rw [← e, me.integral_map, me.integral_map]
    simp_rw [eq]
    exact cost
  · rw [← e, me.ae_map_iff]
    filter_upwards [ed] with x h
    rw [← EReal.coe_lt_coe_iff, h]
    exact lt x
  · filter_upwards [ae_ne] with q hq
    have ht := lsc ⟨q,hq⟩ _ (lt ⟨q,hq⟩)
    rw [nhds_subtype_eq_comap] at ht
    obtain ⟨V,hV,good⟩ := ht
    refine ⟨V,hV,fun U sub => ?_⟩
    rw [← e, me.ae_map_iff]
    filter_upwards [ed] with x h hx
    rw [← EReal.coe_lt_coe_iff, h]
    exact good (sub hx)

namespace Sample

variable (s : Sample) (f : Plane → ℝ)

lemma step_in {q : Plane} {i} (h : q ∈ (s.tile i).U) :
    s.step f q = f (s.tag i) := by
  rw [step, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [indicator_of_mem h]
  · intro j _ n
    rw [indicator_of_notMem (show q ∉ (s.tile j).U from
      disjoint_left.mp (s.disj n.symm) h)]
  · simp

lemma step_out {q : Plane} (h : q ∉ s.union) : s.step f q = 0 := by
  rw [step, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun g => h (s.tile_sub i g)) _

lemma integrable_step : Integrable (s.step f) μ :=
  integrable_finsetSum' _ fun i _ => (s.tile i).integrable _

lemma integral_step : (∫ q, s.step f q ∂μ) = ∑ i, f (s.tag i) * (s.tile i).mass := by
  unfold step
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (s.tile i).integrable _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (s.tile i).meas, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

end Sample

lemma gauge_accurate {f : Plane → ℝ} (hf : Integrable f μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in gauge, (∫ q, |s.step f q - f q| ∂μ) < ε := by
  have d : 0 < ε / 3 := by positivity
  obtain ⟨g,ig,cg,fg,G⟩ := envelope hf d
  obtain ⟨b,ib,cb,fb,B⟩ := envelope (show Integrable (fun q => - f q) μ from hf.neg) d
  rw [integral_neg] at cb
  filter_upwards [G.eventually, B.eventually,
    gauge_tail hf.abs (fun _ => abs_nonneg _) d] with s hg hb tail
  unfold Sample.tail at tail
  calc
    _ ≤ ∫ q, g q + b q + (s.unionᶜ.indicator (fun x => |f x|)) q ∂μ := by
      apply integral_mono_ae (((s.integrable_step f).sub hf).abs)
        ((ig.add ib).add (hf.abs.indicator s.meas.compl))
      filter_upwards [fg,fb,eventually_all.mpr hg,eventually_all.mpr hb] with q u v U V
      change |s.step f q - f q| ≤ _
      simp only [Pi.add_apply]
      by_cases h : q ∈ s.union
      · rw [indicator_of_notMem (show q ∉ s.unionᶜ from not_not_intro h)]
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        rw [s.step_in f hi]
        cash [U i hi, V i hi]
      · rw [indicator_of_mem (show q ∈ s.unionᶜ from h), s.step_out f h]
        cash
    _ < ε := by
      have plus : Integrable (fun q => g q + b q) μ := ig.add ib
      rw [integral_add plus (hf.abs.indicator s.meas.compl), integral_add ig ib,
        integral_indicator s.meas.compl]
      cash

lemma gauge_integral {f : Plane → ℝ} (hf : Integrable f μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in gauge, |(∫ q, s.step f q ∂μ) - (∫ q, f q ∂μ)| < ε := by
  filter_upwards [gauge_accurate hf he] with s h
  rw [← integral_sub (s.integrable_step f) hf]
  exact (abs_integral_le_integral_abs ..).trans_lt h

end OAI.NumberTheory.BSD.C02.Sampler
