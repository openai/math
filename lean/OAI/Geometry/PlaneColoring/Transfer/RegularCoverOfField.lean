module

public import OAI.Geometry.PlaneColoring.Transfer.EquivariantRecoloring

/-!
Resolve overlaps by priority to obtain a regular cover, measurably
and equivariantly, and push forward the law of our initial field.
-/

@[expose] public section

noncomputable section
open _root_.MeasureTheory Filter _root_.Topology Set

namespace OAI.Geometry.PlaneColoring.Transfer

open TopologicalSpace

def piece (c : ℂ → Fin 6) (i : Fin 6) : Set ℂ :=
  interior (K c i) ∩ ⋂ j : {j // j < i}, (K c j.val)ᶜ

def region (c : ℂ → Fin 6) (i : Fin 6) : Set ℂ :=
  closure (piece c i)

lemma piece_open (c : ℂ → Fin 6) (i : Fin 6) : IsOpen (piece c i) :=
  isOpen_interior.inter
    (isOpen_iInter_of_finite fun _ => (K_closed _ _).isOpen_compl)

variable {c : ℂ → Fin 6} {i j : Fin 6}

lemma region_sub : region c i ⊆ K c i :=
  closure_minimal (inter_subset_left.trans interior_subset) (K_closed _ _)

lemma regular (c : ℂ → Fin 6) (i : Fin 6) :
    closure (interior (region c i)) = region c i :=
  (closure_minimal interior_subset isClosed_closure).antisymm
    (closure_mono (interior_maximal subset_closure (piece_open c i)))

lemma priority {x : ℂ} (hi : x ∈ interior (region c i)) (hj : x ∈ region c j) : ¬ i < j := by
  intro hij
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hj _ isOpen_interior hi
  exact mem_iInter.mp hy'.2 ⟨i,hij⟩ (region_sub (interior_subset hy))

lemma coverage (hc : Measurable c) (hw : Weak c) (x : ℂ) : ∃ i, x ∈ region c i := by
  have hd : Dense (⋂ i, interior (K c i) ∪ (K c i)ᶜ) := by
    apply dense_iInter_of_isOpen
      (fun i => isOpen_interior.union (K_closed _ _).isOpen_compl)
    intro i y
    rw [closure_union, closure_compl]
    exact (em (y ∈ interior (K c i))).imp_left (fun h => subset_closure h)
  have hs : IsClosed (⋃ i, region c i) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  apply mem_iUnion.mp
  refine closure_minimal ?_ hs (hd x)
  intro y hy
  let s := {i | y ∈ K c i}
  have h : s.Nonempty := K_cover hc hw y
  let i := wellFounded_lt.min s h
  have hi : y ∈ K c i := wellFounded_lt.min_mem s h
  refine mem_iUnion.mpr ⟨i, subset_closure (show y ∈ piece c i from ⟨?_, ?_⟩)⟩
  · exact (mem_iInter.mp hy i).resolve_right (not_not.mpr hi)
  · exact mem_iInter.mpr fun j hj => wellFounded_lt.not_lt_min s hj j.property

def finish (c : ℂ → Fin 6) (hc : Measurable c) (hw : Weak c) : Cover where
  region := region c
  cover := coverage hc hw
  regular := regular c
  unique := fun _ _ _ hi hj =>
    le_antisymm (le_of_not_gt (priority hj (interior_subset hi)))
      (le_of_not_gt (priority hi (interior_subset hj)))
  proper := fun _ _ _ hx hy =>
    K_proper hc hw (region_sub (interior_subset hx)) (interior_mono region_sub hy)

lemma region_shift (hc : Measurable c) {d : ℂ → Fin 6} (hd : Measurable d) {z : Site}
    (h : ∀ x, d x = c (x + Site.vec z)) (i : Fin 6) (x : ℂ) :
    x ∈ region d i ↔ x + Site.vec z ∈ region c i := by
  let e := Homeomorph.addRight (Site.vec z)
  have hk (j) : K d j = e ⁻¹' K c j := Set.ext (K_shift hc hd h j)
  have hp : piece d i = e ⁻¹' piece c i := by
    simp only [piece, hk, preimage_inter, e.preimage_interior, preimage_iInter,
      preimage_compl]
  rw [region, hp, ← e.preimage_closure]
  exact Iff.rfl

section Measurable

variable {A : Type*} [MeasurableSpace A] {C : A → ℂ → Fin 6}

private lemma open_sub {s t : Set ℂ} (hs : IsOpen s) (ht : IsClosed t) :
    s ⊆ t ↔ ∀ n, denseSeq ℂ n ∈ s → denseSeq ℂ n ∈ t := by
  refine ⟨fun h n hn => h hn, fun h x hx => ?_⟩
  by_contra h'
  obtain ⟨_, ⟨h1,h2⟩, n, rfl⟩ := (denseRange_denseSeq ℂ).inter_open_nonempty _
    (hs.inter ht.isOpen_compl) ⟨x,hx,h'⟩
  exact h2 (h n h1)

lemma measurableSet_piece (hC : Measurable (Function.uncurry C)) (i : Fin 6) (x : ℂ) :
    MeasurableSet {a | x ∈ piece (C a) i} := by
  simp only [piece, mem_inter_iff, mem_iInter, mem_interior_iff_mem_nhds,
    Metric.nhds_basis_ball_inv_nat_succ.mem_iff,
    open_sub Metric.isOpen_ball (K_closed _ _), true_and,
    ofPred_and, ofPred_forall, ofPred_exists]
  exact (MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_K hC _ _).inter
      (MeasurableSet.iInter fun _ => (measurableSet_K hC _ _).compl)

lemma region_hit (c : ℂ → Fin 6) (i : Fin 6) {U : Set ℂ} (hU : IsOpen U) :
    (region c i ∩ U).Nonempty ↔ ∃ n, denseSeq ℂ n ∈ U ∧ denseSeq ℂ n ∈ piece c i := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨_,hy,n,rfl⟩ := (denseRange_denseSeq ℂ).inter_open_nonempty _
      (hU.inter (piece_open c i)) (mem_closure_iff.mp hx _ hU hx')
    exact ⟨n,hy⟩
  · rintro ⟨n,hn,hn'⟩
    exact ⟨_,subset_closure hn',hn⟩

lemma measurableSet_weak (hC : Measurable (Function.uncurry C)) :
    MeasurableSet {a | Weak (C a)} :=
  measurableSet_ae (μ := edgeMeasure) (p := fun a p => C a p.1 ≠ C a (p.1 + step p.2))
    (measurableSet_eq_fun
      (hC.comp (measurable_fst.prodMk measurable_snd.fst))
      (hC.comp (measurable_fst.prodMk (edge_end.measurable.comp measurable_snd)))).compl

open scoped Classical in
lemma law_from_field (hC : Measurable (Function.uncurry C)) {μ : Measure A}
    [IsProbabilityMeasure μ] (hw : ∀ᵐ a ∂μ, Weak (C a))
    {T : Site → A → A} (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (hs : ∀ z a x, C (T z a) x = C a (x + Site.vec z)) :
    Cover.HasLaw := by
  have hm (a) : Measurable (C a) := hC.comp (measurable_const.prodMk measurable_id)
  obtain ⟨a₀, h₀⟩ := hw.exists
  let H₀ := finish (C a₀) (hm _) h₀
  let F (a) := if h : Weak (C a) then finish (C a) (hm _) h else H₀
  have hF : Measurable F := by
    apply Cover.measurable_of_hit
    intro i U hU
    have he (a) : (F a i ∩ U).Nonempty ↔ if Weak (C a)
        then ∃ n, denseSeq ℂ n ∈ U ∧ denseSeq ℂ n ∈ piece (C a) i
        else (H₀ i ∩ U).Nonempty := by
      unfold F
      split_ifs
      · exact region_hit _ _ hU
      · exact Iff.rfl
    simp only [he]
    apply measurableSet_setOfPred.mpr
    apply Measurable.ite (measurableSet_weak hC) _ measurable_const
    apply measurableSet_setOfPred.mp
    simp only [ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun _ =>
      (measurableSet_setOfPred.mpr measurable_const).inter (measurableSet_piece hC i _)
  refine ⟨⟨μ.map F, inferInstance⟩, ?_⟩
  intro z
  have hmz := (Cover.continuous_shift (Site.vec z)).measurable
  refine ⟨hmz, ?_⟩
  have he : (fun H : Cover => H.shift (Site.vec z)) ∘ F =ᵐ[μ] F ∘ T z := by
    filter_upwards [hw, (hT z).quasiMeasurePreserving.ae hw] with a ha ha'
    simp only [Function.comp_apply, F, dite_eq_left ha, dite_eq_left ha']
    refine Cover.ext fun i => Set.ext fun x => ?_
    exact (region_shift (hm a) (hm _) (hs z a) i x).symm
  change (μ.map F).map _ = μ.map F
  rw [Measure.map_map hmz hF, Measure.map_congr he, ← Measure.map_map hF (hT z).measurable,
      (hT z).map_eq]

end Measurable
end OAI.Geometry.PlaneColoring.Transfer
