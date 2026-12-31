module

public import OAI.NumberTheory.Langlands.GridCountable
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Extending from axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open MeasureTheory Set Topology
open Filter hiding map_sup map_inf map_top map_bot
open scoped symmDiff

variable {I : Type*} [Fintype I]

def ray (i : I) (t : ℝ) : Set (I → ℝ) := {x | -t ≤ x i}
def fan (a : I → ℝ) : Set (I → ℝ) := ⋃ i, ray i (a i)

omit [Fintype I] in
lemma ray_upper (i : I) (t) : UpperEvent (ray i t) :=
  ⟨measurableSet_le measurable_const (measurable_pi_apply _), fun _ _ h hx => le_trans hx (h i)⟩

lemma fan_upper (a : I → ℝ) : UpperEvent (fan a) :=
  .iUnion fun _ => ray_upper ..

inductive FinFans : Set (I → ℝ) → Prop where
  | fan (a) : FinFans (fan a)
  | univ : FinFans univ
  | inter {s t} : FinFans s → FinFans t → FinFans (s ∩ t)

lemma FinFans.upper {s : Set (I → ℝ)} (h : FinFans s) : UpperEvent s := by
  induction h with
  | fan => exact fan_upper _
  | univ => exact .univ
  | inter _ _ hs ht => exact hs.inter ht

lemma separate {K H : Set (I → ℝ)} (hK : IsCompact K) (hH : IsCompact H)
    (h : ∀ x ∈ K, ∀ y ∈ H, ¬ x ≤ y) : ∃ t, FinFans t ∧ K ⊆ t ∧ H ⊆ tᶜ := by
  obtain ⟨u,v,-,hv,hKu,hHv,huv⟩ := generalized_tube_lemma hK hH
    isClosed_le_prod.isOpen_compl (fun _ h' => h _ h'.1 _ h'.2)
  refine hH.induction_on ⟨univ,.univ,subset_univ _,empty_subset _⟩
    (fun _ _ s ⟨t,a,b,c⟩ => ⟨t,a,b,s.trans c⟩) ?_ ?_
  · rintro _ _ ⟨t,a,b,c⟩ ⟨s,d,e,f⟩
    refine ⟨_,a.inter d, subset_inter b e,
      union_subset (c.trans (compl_subset_compl.mpr inter_subset_left))
        (f.trans (compl_subset_compl.mpr inter_subset_right))⟩
  intro y hy
  let f (r : ℝ) (i : I) := y i + r
  have hf : Tendsto f (𝓝[>] 0) (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => by simpa [f] using
      (tendsto_const_nhds (x := y i)).add (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨r,hr,hy'⟩ := (eventually_mem_nhdsWithin.and
    (hf.eventually (hv.mem_nhds (hHv hy)))).exists
  have eq (x) : x ∈ fan (-f r) ↔ ∃ i, f r i ≤ x i := by simp [fan,ray]
  have hc : IsClosed (fan (-f r)) := isClosed_iUnion_of_finite
    fun i => isClosed_le continuous_const (continuous_apply i)
  have hn : y ∈ (fan (-f r))ᶜ := fun h' => by
    obtain ⟨i,hi⟩ := (eq _).mp h'
    exact hi.not_gt (lt_add_of_pos_right _ hr)
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn),_,.fan _,?_,Subset.rfl⟩
  intro x hx
  rw [eq]
  by_contra! hh
  exact @huv (x,f r) ⟨hKu hx,hy'⟩ (fun i => (hh i).le)

lemma approximate (μ : Measure (I → ℝ)) [IsFiniteMeasure μ] {s} (hs : UpperEvent s) :
    ∃ t : ℕ → Set (I → ℝ), (∀ n, FinFans (t n)) ∧ Tendsto (fun n => μ (t n ∆ s)) atTop (𝓝 0) := by
  obtain ⟨ε,-,hε,h⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ENNReal)
  have app (n) : ∃ t, FinFans t ∧ μ (t ∆ s) ≤ ε n + ε n := by
    obtain ⟨K,hKs,hK,eK⟩ := hs.meas.exists_isCompact_sdiff_lt (measure_ne_top μ _) (hε n).1.ne'
    obtain ⟨H,hHs,hH,eH⟩ := hs.meas.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) (hε n).1.ne'
    obtain ⟨t,ht,hKt,hHt⟩ := separate hK hH (fun x hx y hy hxy => hHs hy (hs.upper hxy (hKs hx)))
    exact ⟨_,ht,(measure_union_le ..).trans <| add_le_add
      ((measure_mono (show t \ s ⊆ sᶜ \ H from fun x hx => ⟨hx.2,fun hh => hHt hh hx.1⟩)).trans eH.le)
      ((measure_mono (sdiff_subset_sdiff Subset.rfl hKt)).trans eK.le)⟩
  choose t ht he using app
  exact ⟨t,ht,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.add h) (fun _ => bot_le) he⟩

attribute [local instance 10] Ranked.metricSpace RankMetric.topologicalLattice

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]

omit [Fintype I] in
lemma tendsto_cut (G : Grid (I → ℝ) L)
    {s} (hs : UpperEvent s) {t : ℕ → Set (I → ℝ)} (ht : ∀ n, UpperEvent (t n))
    {μ : Measure (I → ℝ)} (hm : G.law ≤ μ)
    (h : Tendsto (fun n => μ (t n ∆ s)) atTop (𝓝 0)) :
    Tendsto (fun n => G.cut (t n)) atTop (𝓝 (G.cut s)) := by
  have h' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun _ => hm _)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_rdist, fun n => G.rdist_cut (ht n) hs, Measure.real]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h'

lemma cut_induction (G : Grid (I → ℝ) L) {P : L → Prop}
    (hc : IsClosed {x | P x}) (hf : ∀ a, P (G.cut (fan a))) (htop : P ⊤)
    (hi : ∀ x y, P x → P y → P (x ⊓ y)) {s} (hs : UpperEvent s) : P (G.cut s) := by
  have hp {t} (h : FinFans t) : P (G.cut t) := by
    induction h with
    | fan => exact hf _
    | univ => rwa [G.cut_univ]
    | inter ht hu a b => rw [G.cut_inter ht.upper hu.upper]; exact hi _ _ a b
  obtain ⟨t,ht,e⟩ := approximate G.law hs
  exact hc.mem_of_tendsto (tendsto_cut G hs (fun n => (ht n).upper) le_rfl e)
    (Eventually.of_forall fun n => hp (ht n))

variable [CutOK L] [CutOK M]

lemma lift_cut (G : Grid (I → ℝ) L) (H : Grid (I → ℝ) M) (f : LatticeHom L M)
    (hc : Continuous f)
    {u v} (hu : UpperEvent u) (hv : UpperEvent v)
    (hb : f ⊥ = H.cut u) (ht : f ⊤ = H.cut v)
    (hr : ∀ i r, f (G.cut (ray i r)) = f ⊥ ⊔ (H.cut (ray i r) ⊓ f ⊤))
    {s} (hs : UpperEvent s) :
    f (G.cut s) = f ⊥ ⊔ (H.cut s ⊓ f ⊤) := by
  let P t := f (G.cut t) = H.cut (u ∪ (t ∩ v))
  have iff {t} (h : UpperEvent t) : P t ↔ f (G.cut t) = f ⊥ ⊔ (H.cut t ⊓ f ⊤) := by
    unfold P
    rw [hb,ht,H.cut_union hu (h.inter hv), H.cut_inter h hv]
  have pe : P ∅ := (iff .empty).mpr (by simp)
  have pu {a b} (ha : UpperEvent a) (hb : UpperEvent b) (h : P a) (k : P b) : P (a ∪ b) := by
    unfold P at *
    rw [G.cut_union ha hb, map_sup, h, k, ← H.cut_union (hu.union (ha.inter hv))
        (hu.union (hb.inter hv))]
    congr 1; exact Set.ext fun _ => by simp only [mem_union, mem_inter_iff]; tauto
  have pf (a) : P (fan a) := by
    classical
    suffices ∀ w : Finset I, P (⋃ i ∈ w, ray i (a i)) by simpa [fan] using this Finset.univ
    intro w
    induction w using Finset.induction_on with
    | empty => simpa
    | @insert i w _ ih =>
      rw [Finset.set_biUnion_insert]
      have e := ray_upper i (a i)
      exact pu e (.biUnion_finset (fun _ => ray_upper ..) _) ((iff e).mpr (hr ..)) ih
  have app {t} (h : FinFans t) : P t := by
    induction h with
    | fan => exact pf _
    | univ => exact (iff .univ).mpr (by rw [G.cut_univ, H.cut_univ, top_inf_eq,
        sup_eq_right.mpr (OrderHomClass.monotone f bot_le)])
    | inter h k a b =>
      unfold P at a b ⊢
      rw [G.cut_inter h.upper k.upper, map_inf, a, b, ← H.cut_inter
        (hu.union (h.upper.inter hv)) (hu.union (k.upper.inter hv))]
      congr 1; exact Set.ext fun _ => by simp only [mem_union, mem_inter_iff]; tauto
  obtain ⟨t,h,e⟩ := approximate (G.law + H.law) hs
  have tg := tendsto_cut G hs (fun n => (h n).upper) (Measure.le_add_right le_rfl) e
  have th := tendsto_cut H hs (fun n => (h n).upper) (Measure.le_add_left le_rfl) e
  exact tendsto_nhds_unique (((hc.tendsto _).comp tg).congr (fun n => (iff (h n).upper).mp
      (app (h n))))
    (tendsto_const_nhds.sup_nhds (th.inf_nhds tendsto_const_nhds))

lemma pad_cut (G : Grid (I → ℝ) L) (H : Grid (I → ℝ) M)
    (f : BoundedLatticeHom L M) (hc : Continuous f)
    (hr : ∀ i r, f (G.cut (ray i r)) = H.cut (ray i r))
    {s} (hs : UpperEvent s) : f (G.cut s) = H.cut s := by
  simpa using lift_cut G H f.toLatticeHom hc .empty .univ (by simp) (by simp)
    (by simpa using hr) hs

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
