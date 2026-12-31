module

public import OAI.Geometry.PlaneColoring.RegularCover

/-!
# Basic topology on regular covers

A family of regular covers varies continuously iff each color has closed graph.
-/

public section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

lemma tendsto_iff {α : Type*} {f : α → Cover} {l : Filter α} {H : Cover} :
    Tendsto f l (𝓝 H) ↔
      ∀ a (B : Set ℂ), IsCompact B → Disjoint (H a) B → ∀ᶠ i in l, Disjoint (f i a) B := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.trans ⟨?_, ?_⟩
  · exact fun h a B hB hd => h _ ⟨a, B, hB, rfl⟩ hd
  · rintro h _ ⟨a, B, hB, rfl⟩ hd
    exact h a B hB hd

lemma isOpen_miss (a : Color) {B : Set ℂ} (hB : IsCompact B) :
    IsOpen {H : Cover | Disjoint (H a) B} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, B, hB, rfl⟩

lemma isClosed_mem (a : Color) :
    IsClosed {p : Cover × ℂ | p.2 ∈ p.1 a} := by
  refine ⟨isOpen_iff_forall_mem_open.mpr ?_⟩
  rintro ⟨H, x⟩ hn
  obtain ⟨B, hB, hx, hs⟩ := exists_compact_subset (H.closed a).isOpen_compl (x := x) hn
  refine ⟨_, ?_, (isOpen_miss a hB).prod isOpen_interior, disjoint_right.mpr hs, hx⟩
  rintro _ ⟨hd, hm⟩
  exact disjoint_right.mp hd (interior_subset hm)

variable {X : Type*} [TopologicalSpace X]

lemma isClosed_mem_of {f : X → Cover} (hf : Continuous f) {g : X → ℂ} (hg : Continuous g)
    (a : Color) : IsClosed {x | g x ∈ f x a} :=
  (isClosed_mem a).preimage (hf.prodMk hg)

lemma isClosed_proj {Y : Type*} [TopologicalSpace Y] {B : Set Y} (hB : IsCompact B)
    {p : X → Y → Prop} (hp : IsClosed {t : X × Y | p t.1 t.2}) :
    IsClosed {x | ∃ y ∈ B, p x y} := by
  have := isCompact_iff_compactSpace.mp hB
  have hc : IsClosed {t : X × B | p t.1 t.2} :=
    hp.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext
  simp

lemma continuous_of_isClosed {f : X → Cover}
    (h : ∀ a, IsClosed {p : X × ℂ | p.2 ∈ f p.1 a}) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr fun a B hB hd => ?_
  have hc := isClosed_proj (p := fun x y => y ∈ f x a) hB (h a)
  filter_upwards [hc.isOpen_compl.mem_nhds (x := x) (by simpa [disjoint_right] using hd)] with y hy
  simpa [disjoint_right] using hy

lemma continuous_shift_of {f : X → Cover} (hf : Continuous f)
    {g : X → ℂ} (hg : Continuous g) :
    Continuous (fun x => (f x).shift (g x)) :=
  continuous_of_isClosed fun a =>
    isClosed_mem_of (hf.comp continuous_fst) (continuous_snd.add (hg.comp continuous_fst)) a

lemma continuous_shift (z : ℂ) : Continuous (fun H : Cover => H.shift z) :=
  continuous_shift_of continuous_id continuous_const

lemma isOpen_unique (a : Color) {p : Color → X → Prop}
    (hp : ∀ b, IsClosed {x | p b x}) :
    IsOpen {x | ∀ b, p b x → b = a} := by
  simp_rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun b => ?_
  by_cases hb : b = a
  · simp [hb]
  · simpa [hb, compl_ofPred] using (hp b).isOpen_compl

lemma interior_criterion (H : Cover) (a : Color) (x : ℂ) :
    x ∈ interior (H a) ↔ ∀ b, x ∈ H b → b = a := by
  refine ⟨fun hx b hb => ?_, fun hb => ?_⟩
  · rw [← H.regular b] at hb
    obtain ⟨_, h₁, h₂⟩ := mem_closure_iff.mp hb _ isOpen_interior hx
    exact H.unique h₂ h₁
  · rw [mem_interior_iff_mem_nhds]
    have ho := isOpen_unique a (p := fun b x => x ∈ H b) (H.closed)
    filter_upwards [ho.mem_nhds hb] with y hy
    obtain ⟨b, hb⟩ := H.cover y
    exact hy b hb ▸ hb

lemma isOpen_hit (a : Color) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {H : Cover | (H a ∩ U).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro H ⟨x, hx, hxU⟩
  rw [← H.regular a] at hx
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hx U hU hxU
  have ho := isOpen_unique a (p := fun b (K : Cover) => y ∈ K b)
    (isClosed_mem_of continuous_id continuous_const)
  filter_upwards [ho.mem_nhds ((H.interior_criterion a y).mp hy)] with K hK
  exact ⟨y, interior_subset ((K.interior_criterion a y).mpr hK), hyU⟩

end OAI.Geometry.PlaneColoring.Cover
