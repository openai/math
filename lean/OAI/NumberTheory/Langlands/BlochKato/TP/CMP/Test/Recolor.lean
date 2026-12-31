module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album

/-!
# Split a color by palettes

Binary cuts are taken on one leaf hue, using an arbitrary clopen.
All splits are finite; we can keep track of a cost per split.

The label space makes localization especially simple: membership in
a narrower test is itself a clopen condition.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Test

open TopologicalSpace

variable {X Y Z : Test}

/-- Same shape, narrower colors. -/
structure Patch (Y X : Test) : Prop where
  fan : Y.toFan = X.toFan
  sub : Y.labels ⊆ X.labels

lemma Patch.le (h : Y.Patch X) : Y ≤ X := ⟨le_of_eq h.fan,h.sub⟩
lemma Patch.root (h : Y.Patch X) : Y.root = X.root := by rw [h.fan]
lemma Patch.face (h : Y.Patch X) : Y.face = X.face := by rw [h.fan]
lemma Patch.leaves (h : Y.Patch X) : Y.leaves = X.leaves := by rw [h.fan]
lemma Patch.refl (X) : Patch X X := ⟨rfl,by rfl⟩
lemma Patch.trans (h : Z.Patch Y) (k : Y.Patch X) : Z.Patch X := ⟨h.fan.trans k.fan,h.sub.trans k.sub⟩

lemma Patch.refine {g} (h : Y.Patch X) (k : Z.Patch X) (m : g ∈ Y.labels) (n : g ∈ Z.labels) :
    ∃ T, Patch T Y ∧ Patch T Z ∧ g ∈ T.labels := by
  cases X; rcases Y with ⟨_,a⟩; rcases Z with ⟨_,b⟩
  rcases h with ⟨e,_⟩; rcases k with ⟨d,_⟩
  cases e; cases d
  exact ⟨⟨_,fun i => a i ⊓ b i⟩,
    ⟨rfl,fun _ p i hi => (p i hi).1⟩,⟨rfl,fun _ p i hi => (p i hi).2⟩,
    fun i hi => ⟨m i hi,n i hi⟩⟩

abbrev Sand := Clopens (AbsGal ℚ)

/-- Relative label, on any axis. -/
def hue (X : Test) (i : ℕ) (g : Labels) := g i * (g X.root)⁻¹

lemma hue_cont (X : Test) i : Continuous (X.hue i) :=
  (continuous_apply _).mul (continuous_apply _).inv

lemma label_mem {g} : g ∈ X.labels ↔ ∀ i ∈ X.leaves, X.hue i g ∈ X.tint i := .rfl

lemma Patch.hue (h : Y.Patch X) : Y.hue = X.hue := by
  unfold Test.hue; rw [h.root]

lemma labels_clopen (X : Test) : IsClopen X.labels := by
  rw [show X.labels = ⋂ i ∈ X.leaves, X.hue i ⁻¹' X.tint i from Set.ext fun _ => by simp [label_mem]]
  exact isClopen_biInter_finset fun _ _ => (X.tint _).isClopen.preimage (X.hue_cont _)

lemma labels_compact (X : Test) : IsCompact X.labels := X.labels_clopen.isClosed.isCompact

lemma reroot_label {g} (m : g ∈ X.labels) (σ : AbsGal ℚ) :
    ∃ g' ∈ X.labels, g' X.root = σ :=
  ⟨fun i => g i * ((g X.root)⁻¹ * σ), fun i hi => by simpa [mul_assoc] using m i hi, by simp⟩

def stripe (X : Test) (i : ℕ) (U : Sand) : Test :=
  ⟨X.toFan, Function.update X.tint i (X.tint i ⊓ U)⟩

lemma stripe_patch (X : Test) (i) (U) : (X.stripe i U).Patch X := by
  refine ⟨rfl,fun g m j hj => ?_⟩
  by_cases e : j = i
  · subst j
    have := m i hj; simp only [stripe,Function.update_self] at this; exact this.1
  · simpa [stripe,e] using m j hj

lemma stripe_mem {g i U} (hi : i ∈ X.leaves) :
    g ∈ (X.stripe i U).labels ↔ g ∈ X.labels ∧ X.hue i g ∈ U := by
  constructor
  · intro m
    have := m i hi; simp only [stripe,Function.update_self] at this
    exact ⟨(X.stripe_patch i U).sub m, this.2⟩
  · rintro ⟨m,u⟩ j hj
    by_cases e : j = i
    · subst j; simp only [stripe,Function.update_self]; exact ⟨m i hj,u⟩
    · simpa [stripe,e] using m j hj

lemma stripe_or {g i} (hi : i ∈ X.leaves) (U) (m : g ∈ X.labels) :
    g ∈ (X.stripe i U).labels ∨ g ∈ (X.stripe i Uᶜ).labels := by
  simp [stripe_mem hi,m]
  exact Classical.em _

/-- A patch reached by a cut. -/
lemma Patch.more (h : Y.Patch X) (i) (U) : (Y.stripe i U).Patch X :=
  (Y.stripe_patch i U).trans h

/-- Binary splitting induction on a finite stencil `s` of stripes.
Index the property also by remaining number of cuts. -/
theorem stencil (X : Test) (s : Finset (ℕ × Sand))
    (axes : ∀ i U, (i,U) ∈ s → i ∈ X.leaves)
    (P : ∀ Y, Patch Y X → ℕ → Prop)
    (base : ∀ Y (h : Patch Y X),
      (∀ i U, (i,U) ∈ s → ∀ g ∈ Y.labels, ∀ g' ∈ Y.labels,
        X.hue i g ∈ U → X.hue i g' ∈ U) →
      P Y h 0)
    (step : ∀ Y (h : Patch Y X) n i U, (i,U) ∈ s →
      P _ (h.more i U) n → P _ (h.more i Uᶜ) n → P Y h (n+1)) :
    P X (.refl X) s.card := by
  let done (Y : Test) i U := ∀ g ∈ Y.labels, ∀ g' ∈ Y.labels,
    X.hue i g ∈ U → X.hue i g' ∈ (U : Sand)
  suffices aux : ∀ t : Finset (ℕ × Sand), t ⊆ s → ∀ Y (h : Patch Y X),
      (∀ i U, (i,U) ∈ s → (i,U) ∉ t → done Y i U) → P Y h t.card by
    exact aux s (by rfl) _ _ (fun _ _ m n => (n m).elim)
  intro t
  induction t using Finset.induction with
  | empty => exact fun _ Y h k => base Y h fun i U m => k i U m (by simp)
  | @insert a t ne ih =>
    obtain ⟨i,U⟩ := a
    intro ts Y h k
    have m := ts (Finset.mem_insert_self ..)
    have iy : i ∈ Y.leaves := h.leaves.symm ▸ axes i U m
    have rc V (ok : done (Y.stripe i V) i U) : P _ (h.more i V) t.card := by
      refine ih ((Finset.subset_insert ..).trans ts) _ _ (fun j W w n => ?_)
      by_cases e : (j,W) = (i,U)
      · cases e; exact ok
      · have z := (Y.stripe_patch i V).sub
        exact fun _ a _ b => k j W w (by simp only [Finset.mem_insert,e,n]; simp) _ (z a) _ (z b)
    rw [Finset.card_insert_of_notMem ne]
    refine step Y h _ i U m (rc U ?_) (rc Uᶜ ?_)
    · intro _ _ _ v _
      rw [← h.hue]; exact ((stripe_mem iy).mp v).2
    · intro _ v _ _ n
      rw [← h.hue] at n; exact (((stripe_mem iy).mp v).2 n).elim

section Palette
variable {A : Type} {χ : AbsGal ℚ → A}

/-- Predicate defined on the palette. -/
def Follows (χ : AbsGal ℚ → A) (U : Sand) :=
  ∀ ⦃g h⦄, χ g = χ h → g ∈ U → h ∈ U

def paintSet (lc : IsLocallyConstant χ) : Finset Sand :=
  lc.range_finite.toFinset.image (fun a => ⟨_,lc.isClopen_fiber a⟩)

theorem palette (X : Test) {s : Finset ℕ} (hs : s ⊆ X.leaves)
    (lc : IsLocallyConstant χ) (P : ∀ Y, Patch Y X → ℕ → Prop)
    (base : ∀ Y (h : Patch Y X),
      (∀ i ∈ s, ∀ g ∈ Y.labels, ∀ g' ∈ Y.labels, χ (X.hue i g) = χ (X.hue i g')) →
      P Y h 0)
    (step : ∀ Y (h : Patch Y X) n i U, i ∈ s → Follows χ U →
      P _ (h.more i U) n → P _ (h.more i Uᶜ) n → P Y h (n+1)) :
    P X (.refl X) (s.card * (paintSet lc).card) := by
  rw [← Finset.card_product]
  apply stencil X _ (fun i U m => hs (Finset.mem_product.mp m).1) P
  · intro Y h k
    apply base
    intro i hi g m g' n
    let U : Sand := ⟨_,lc.isClopen_fiber (χ (X.hue i g'))⟩
    have u : U ∈ paintSet lc := Finset.mem_image.mpr
      ⟨_,lc.range_finite.mem_toFinset.mpr (Set.mem_range_self _),rfl⟩
    exact k i U (Finset.mem_product.mpr ⟨hi,u⟩) g' n g m rfl
  · intro Y h _ i U m
    obtain ⟨hi,u⟩ := Finset.mem_product.mp m
    refine step Y h _ i U hi ?_
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp u
    exact fun _ _ e a => e.symm.trans a

end Palette

/-- Resolve a collection of patches into constant membership by binary cuts. -/
theorem resolve (X : Test) (s : Finset Test) (shape : ∀ T ∈ s, T.Patch X)
    (P : ∀ Y, Patch Y X → Prop)
    (base : ∀ Y (h : Patch Y X),
      (∀ T ∈ s, ∀ g ∈ Y.labels, g ∈ T.labels → Patch Y T) →
      P Y h)
    (step : ∀ Y (h : Patch Y X) i U, i ∈ Y.leaves →
      P _ (h.more i U) → P _ (h.more i Uᶜ) → P Y h) :
    P X (.refl X) := by
  let c (T : Test) i := (i,T.tint i)
  let d := s.biUnion fun T => X.leaves.image (c T)
  have ax i U (m : (i,U) ∈ d) : i ∈ X.leaves := by
    obtain ⟨_,_,w⟩ := Finset.mem_biUnion.mp m
    obtain ⟨_,hi,e⟩ := Finset.mem_image.mp w
    cases e; exact hi
  apply X.stencil d ax (fun Y h _ => P Y h)
  · intro Y h k
    apply base
    intro T t g n m
    have sh := shape T t
    refine ⟨h.fan.trans sh.fan.symm,fun g' n' => label_mem.mpr (fun i hi => ?_)⟩
    have ix : i ∈ X.leaves := sh.leaves ▸ hi
    rw [← sh.hue] at k
    exact k i (T.tint i)
      (Finset.mem_biUnion.mpr ⟨T,t,Finset.mem_image_of_mem (c T) ix⟩)
      g n g' n' (m i hi)
  · intro Y h _ i U m
    exact step Y h i U (by rw [h.leaves]; exact ax i U m)

/-- Apply compactness to certify a split-stable property. -/
theorem tight (X : Test) (P : ∀ Y, Patch Y X → Prop)
    (empty : ∀ Y (h : Patch Y X), ¬ Y.labels.Nonempty → P Y h)
    (cover : ∀ g ∈ X.labels, ∃ T, Patch T X ∧ g ∈ T.labels ∧
      ∀ Y (h : Patch Y X), Patch Y T → P Y h)
    (step : ∀ Y (h : Patch Y X) i U, i ∈ Y.leaves →
      P _ (h.more i U) → P _ (h.more i Uᶜ) → P Y h) :
    P X (.refl X) := by
  choose f p m w using fun g : X.labels => cover g g.prop
  obtain ⟨s,k⟩ := X.labels_compact.elim_finite_subcover
    (fun g => (f g).labels) (fun _ => labels_clopen _ |>.isOpen)
    (fun g h => Set.mem_iUnion.mpr ⟨⟨g,h⟩,m _⟩)
  refine X.resolve (s.image f) (fun T t => ?_) P ?_ step
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp t
    exact p _
  intro Y h r
  by_cases e : Y.labels.Nonempty
  · obtain ⟨g,n⟩ := e
    obtain ⟨a,t,u⟩ := Set.mem_iUnion₂.mp (k (h.sub n))
    exact w a Y h (r _ (Finset.mem_image_of_mem _ t) g n u)
  · exact empty Y h e

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Test
