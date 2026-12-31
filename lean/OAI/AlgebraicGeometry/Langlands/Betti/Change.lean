module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Probe

/-!
Local-to-global mass transfer, and change of variables for conull embeddings.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology _root_.MeasureTheory TopologicalSpace

structure SheetLaw {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (f : X → Y) (r : Set X) (μ : Measure X) (ν : Measure Y) : Prop where
  full : μ r = μ univ
  sheet (x) (hx : x ∈ r) :
    ∃ u, x ∈ u ∧ IsOpen u ∧ u ⊆ r ∧
      ∀ s, s ⊆ u → MeasurableSet s → MeasurableSet (f '' s) ∧ μ s = ν (f '' s)

namespace SheetLaw
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  {f : X → Y} {r : Set X} {μ : Measure X} {ν : Measure Y}

lemma pieces (h : SheetLaw f r μ ν) :
    ∃ s : ℕ → Set X, (⋃ i, s i) = r ∧ Pairwise (fun i j => Disjoint (s i) (s j)) ∧
      (∀ i, MeasurableSet (f '' s i)) ∧ μ univ = ∑' i, ν (f '' s i) := by
  choose u hx ho hs hl using fun x : r => h.sheet x x.property
  obtain ⟨t,ht,hc⟩ := isOpen_iUnion_countable u ho
  have he : (⋃ i, u i) = r :=
    Subset.antisymm (iUnion_subset hs) fun x hxr => mem_iUnion.mpr ⟨⟨x,hxr⟩,hx ⟨x,hxr⟩⟩
  rcases t.eq_empty_or_nonempty with rfl|hne
  · have hr : r = ∅ := by rw [← he, ← hc]; simp
    exact ⟨fun _ => ∅, by rw [← h.full, hr]; simp [Pairwise]⟩
  obtain ⟨p,rfl⟩ := ht.exists_eq_range hne
  let s := disjointed (fun i => u (p i))
  have he' : (⋃ i, s i) = r := by
    rw [iUnion_disjointed]
    simpa using hc.trans he
  have hm i : MeasurableSet (s i) := .disjointed (fun _ => (ho _).measurableSet) i
  have hl' i := hl (p i) (s i) (disjointed_le _ _) (hm i)
  refine ⟨s, he', disjoint_disjointed _, fun i => (hl' i).1, ?_⟩
  calc
    μ univ = μ (⋃ i, s i) := by rw [he', h.full]
    _ = ∑' i, μ (s i) := measure_iUnion (disjoint_disjointed _) hm
    _ = _ := tsum_congr fun i => (hl' i).2

lemma inj (h : SheetLaw f r μ ν) (hj : Function.Injective f) :
    μ univ = ν (f '' r) := by
  obtain ⟨s,he,hd,hm,hl⟩ := h.pieces
  rw [hl, ← he, image_iUnion, measure_iUnion _ hm]
  intro i j hn
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  exact disjoint_left.mp (hd hn) hx (hj hyx ▸ hy)
end SheetLaw

lemma Window.sub_image {X Y : Type} [TopologicalSpace X] [PlotSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PlotSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : Window X Y) {u : Set X} {s : Set Y} (hu : u ⊆ e.source) (hm : MeasurableSet s)
    (hs : s ⊆ e '' u) :
    ∃ t, t ⊆ u ∧ MeasurableSet t ∧ e '' t = s := by
  have hst : s ⊆ e.target := hs.trans (image_subset_iff.mpr fun _ hx => e.map_source (hu hx))
  refine ⟨e.symm '' s, ?_, e.flip.mimg hm hst, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hs hy
    rwa [e.left_inv (hu hx)]
  · rw [image_image]
    exact (image_congr (g := id) (fun _ hy => e.right_inv (hst hy))).trans (image_id _)

namespace Form
variable {X Y : Type} [TopologicalSpace X] [PlotSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Nice X] [Nice Y] (n : ℕ) [PureDim X n] [PureDim Y n] {f : X → Y}

lemma pull_sheet (hf : LocalIso f) (p : Probe) (a : Form Y) :
    SheetLaw f univ (mass n p (pull hf.holo a)) (mass n p a) := by
  refine ⟨rfl, fun x _ => ?_⟩
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  have hi : IsoAt (f ∘ e) z := hf.isoAt.comp (e.isoAt hz)
  obtain ⟨d,hd,he⟩ := hi
  obtain ⟨u,hu,ho,hzu⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (e.open_source.mem_nhds hz) (d.open_source.mem_nhds hd)) he)
  have hue : u ⊆ e.source := fun _ hw => (hu hw).1.1
  have hud : u ⊆ d.source := fun _ hw => (hu hw).1.2
  have heq : EqOn (f ∘ e) d u := fun _ hw => (hu hw).2
  refine ⟨e '' u, mem_image_of_mem _ hzu, e.isOpen_image_of_subset_source ho hue,
    subset_univ _, fun s hs hm => ?_⟩
  obtain ⟨t,ht,htm,rfl⟩ := e.sub_image hue hm hs
  rw [← image_comp, image_congr (heq.mono ht)]
  refine ⟨d.mimg htm (ht.trans hud), ?_⟩
  rw [mass_image _ _ _ htm (ht.trans hue), mass_image _ _ _ htm (ht.trans hud)]
  apply setLIntegral_congr_fun htm
  intro w hw
  dsimp only [read]
  rw [ev_pull _ _ (e.plot (hue (ht hw))),
    ← a.ev_congr (d.plot (hud (ht hw)))
      (heq.symm.eventuallyEq_of_mem (ho.mem_nhds (ht hw)))]

lemma conull_transfer (hf : LocalIso f) (hj : Function.Injective f)
    (hn : PatchNull n (range f)ᶜ) (a : Form Y) :
    (LOne n (pull hf.holo a) ↔ LOne n a) ∧ total n (pull hf.holo a) = total n a := by
  have hm := hf.isOpenMap.isOpen_range.measurableSet
  apply transfer
  intro p
  rw [(pull_sheet n hf p a).inj hj, image_univ, ← measure_add_measure_compl hm,
    mass_null n p a hm.compl hn, add_zero]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
