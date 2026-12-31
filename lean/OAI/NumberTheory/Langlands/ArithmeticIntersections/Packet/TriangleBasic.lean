module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Triangle and finite-rectangle API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ : Type} {f g : Profile G} {s t : Strip G}
    {E F : Set ι} {i : ι}

theorem Test.mono (h : Test f s t) (hle : f ≤ g) : Test g s t := by
  intro r hr v hv
  obtain ⟨c, hc, e⟩ := h r hr v hv
  exact ⟨c, hc, e.mono fun z hz => hz.trans (hle z)⟩

theorem not_test_zero (s t : Strip G) : ¬Test 0 s t := by
  intro h
  obtain ⟨r, hr⟩ := s.cell.nonempty
  obtain ⟨v, hv⟩ := t.cell.nonempty
  obtain ⟨c, hc, e⟩ := h r (subset_closure hr) v (subset_closure hv)
  exact not_lt_of_ge e.self_of_nhds
    ((add_pos t.pos (div_pos s.pos (scale_pos _))).trans hc)

namespace Slots

section PP
variable {S : PP Mat} (A : Slots G ι S) (P Q : Chart G ι)

/-- Finite list of rectangles as a subobject of the box. -/
def menu [Fintype κ] (X Y : κ → MP G ι) : Cut S :=
  (A.box P Q).lo ⊔ Finset.univ.sup fun k => A.rect P Q (X k) (Y k)

/-- Finite list of strips as a subobject. -/
abbrev sampler [Fintype κ] (i : κ → ι) (s t : κ → Strip G) : Cut S :=
  A.menu P Q (fun k => .single (i k) (s k).profile) (fun k => .single (i k) (t k).profile)

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem box_def : A.box P Q = A.obj P ⊗ᵥ A.obj Q := rfl

theorem has_rect (X Y) : (A.box P Q).Has (A.rect P Q X Y) :=
  ⟨le_sup_right, sup_le (Cut.tensor_mono (A.slot_le ..) (A.slot_le ..)) (A.box P Q).le⟩

theorem menu_le [Fintype κ] {X Y : κ → MP G ι} {B} :
    A.menu P Q X Y ≤ B ↔ (A.box P Q).lo ≤ B ∧ ∀ k, A.rect P Q (X k) (Y k) ≤ B := by
  simp [menu, Finset.sup_le_iff]

theorem rect_le_menu [Fintype κ] (X Y : κ → MP G ι) (k) :
    A.rect P Q (X k) (Y k) ≤ A.menu P Q X Y :=
  ((A.menu_le (X := X) (Y := Y) P Q).mp le_rfl).2 k

theorem has_menu [Fintype κ] (X Y : κ → MP G ι) :
    (A.box P Q).Has (A.menu P Q X Y) :=
  ⟨le_sup_left, (A.menu_le P Q).mpr ⟨(A.box P Q).le, fun _ => (A.has_rect ..).2⟩⟩

end

theorem has_tile (i s t) : (A.box P Q).Has (A.tile P Q i s t) := A.has_rect ..

theorem triOn_le_of {B : Cut S}
    (lo : (A.box P Q).lo ≤ B)
    (h : ∀ i ∈ E, ∀ s t, Test f s t → A.tile P Q i s t ≤ B) :
    A.triOn P Q f E ≤ B :=
  sup_le lo (Cut.span_le fun ⟨⟨i, hi⟩, ⟨⟨s, t⟩, hst⟩⟩ => h i hi s t hst)

theorem has_triOn (f E) : (A.box P Q).Has (A.triOn P Q f E) :=
  ⟨le_sup_left, A.triOn_le_of P Q (A.box P Q).le fun _ _ _ _ _ => (A.has_tile ..).2⟩

theorem has_tri (f) : (A.box P Q).Has (A.tri P Q f) :=
  A.has_triOn ..

@[simp] theorem triOn_univ (f) : A.triOn P Q f univ = A.tri P Q f := rfl

@[simp] theorem triOn_zero (E) : A.triOn P Q 0 E = (A.box P Q).lo :=
  le_antisymm (A.triOn_le_of P Q le_rfl fun _ _ s t h => (not_test_zero s t h).elim) le_sup_left

@[simp] theorem tri_zero : A.tri P Q 0 = (A.box P Q).lo := A.triOn_zero ..

@[simp] theorem triOn_empty (f) : A.triOn P Q f ∅ = (A.box P Q).lo :=
  le_antisymm (A.triOn_le_of P Q le_rfl fun _ hi => hi.elim) le_sup_left

@[simp] theorem kernel_zero_zero (f) :
    A.kernel P Q f 0 0 = (A.box P Q).lo := by
  rw [kernel, P.cut_zero, Q.cut_zero, inf_of_le_right (A.has_tri ..).1]

abbrev TestIndex (f : Profile G) (E : Set ι) :=
  E × {p : Strip G × Strip G // Test f p.1 p.2}

private theorem bdd_tile (f : Profile G) (E : Set ι) : BddAbove (range (fun u : TestIndex f E =>
    A.tile P Q u.1 u.2.val.1 u.2.val.2)) := by
  refine ⟨(A.box P Q).hi, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (A.has_tile ..).2

end PP

variable {S : RankPP Mat} [S.Complete]
variable (A : Slots G ι S) (P Q : Chart G ι)

theorem tile_le_triOn (hi : i ∈ E) (h : Test f s t) :
    A.tile P Q i s t ≤ A.triOn P Q f E :=
  (Cut.le_span (A.bdd_tile P Q f E) ⟨⟨i, hi⟩, ⟨(s, t), h⟩⟩).trans le_sup_right

theorem tile_le_tri (i) (h : Test f s t) :
    A.tile P Q i s t ≤ A.tri P Q f :=
  A.tile_le_triOn P Q (mem_univ i) h

theorem triOn_le {B : Cut S} :
    A.triOn P Q f E ≤ B ↔ (A.box P Q).lo ≤ B ∧
      ∀ i ∈ E, ∀ s t, Test f s t → A.tile P Q i s t ≤ B :=
  ⟨fun h => ⟨le_sup_left.trans h, fun _ hi _ _ ht => (A.tile_le_triOn P Q hi ht).trans h⟩,
    fun h => A.triOn_le_of P Q h.1 h.2⟩

theorem tri_le {B : Cut S} :
    A.tri P Q f ≤ B ↔ (A.box P Q).lo ≤ B ∧
      ∀ i s t, Test f s t → A.tile P Q i s t ≤ B := by
  rw [tri, A.triOn_le]
  simp only [mem_univ, true_implies]

theorem triOn_mono (h : f ≤ g) (k : E ⊆ F) :
    A.triOn P Q f E ≤ A.triOn P Q g F :=
  A.triOn_le_of P Q le_sup_left fun _ hi _ _ ht => A.tile_le_triOn P Q (k hi) (ht.mono h)

theorem tri_mono (h : f ≤ g) : A.tri P Q f ≤ A.tri P Q g :=
  A.triOn_mono P Q h (Subset.refl _)

theorem triOn_le_tri (f E) : A.triOn P Q f E ≤ A.tri P Q f :=
  A.triOn_mono P Q le_rfl (subset_univ _)

theorem sampler_le_triOn [Fintype κ] {i : κ → ι} {s t : κ → Strip G}
    (hi : ∀ k, i k ∈ E) (ht : ∀ k, Test f (s k) (t k)) :
    A.sampler P Q i s t ≤ A.triOn P Q f E :=
  (A.menu_le P Q).mpr
    ⟨le_sup_left, fun k => A.tile_le_triOn P Q (hi k) (ht k)⟩

theorem sampler_le_tri [Fintype κ] (i : κ → ι) {s t : κ → Strip G}
    (ht : ∀ k, Test f (s k) (t k)) :
    A.sampler P Q i s t ≤ A.tri P Q f :=
  A.sampler_le_triOn P Q (fun _ => mem_univ _) ht

/-- To prove a closed property of a triangle, it suffices to prove it of
every finite join of its defining tiles (including the empty join,
i.e. the box denominator). -/
theorem triOn_induction (f E) {r : Cut S → Prop} (hc : IsClosed {u | r u})
    (h : ∀ (κ : Type) [Fintype κ] (i : κ → ι) (s t : κ → Strip G),
      (∀ k, i k ∈ E) → (∀ k, Test f (s k) (t k)) → r (A.sampler P Q i s t)) :
    r (A.triOn P Q f E) := by
  classical
  refine hc.mem_of_tendsto
    (tendsto_const_nhds.sup_nhds (Cut.tendsto_span (A.bdd_tile P Q f E)))
    (.of_forall fun u => ?_)
  have hu := h u (fun k => k.val.1) (fun k => k.val.2.val.1) (fun k => k.val.2.val.2)
    (fun k => k.val.1.property) (fun k => k.val.2.property)
  rw [← Finset.sup_attach]
  exact hu

theorem tri_induction (f) {r : Cut S → Prop} (hc : IsClosed {u | r u})
    (h : ∀ (κ : Type) [Fintype κ] (i : κ → ι) (s t : κ → Strip G),
      (∀ k, Test f (s k) (t k)) → r (A.sampler P Q i s t)) :
    r (A.tri P Q f) :=
  A.triOn_induction P Q f univ hc fun k _ i s t _ => h k i s t

theorem size_tri_le {c : ℝ}
    (h : ∀ (κ : Type) [Fintype κ] (i : κ → ι) (s t : κ → Strip G),
      (∀ k, Test f (s k) (t k)) → (A.box P Q).size (A.sampler P Q i s t) ≤ c) :
    (A.box P Q).size (A.tri P Q f) ≤ c :=
  A.tri_induction P Q f (r := fun X => (A.box P Q).size X ≤ c)
    (isClosed_le (Cut.continuous_rk.sub continuous_const) continuous_const) h

theorem triOn_eq_of_movable
    (h : ∀ (κ : Type) [Fintype κ] (i : κ → ι) (s t : κ → Strip G),
      ∃ i' : κ → ι, (∀ k, i' k ∈ E) ∧
        (A.box P Q).size (A.sampler P Q i s t) = (A.box P Q).size (A.sampler P Q i' s t))
    (f : Profile G) :
    A.triOn P Q f E = A.tri P Q f := by
  refine Ivl.eq_of_le_of_size_ge (A.triOn_le_tri P Q f E) (A.size_tri_le P Q ?_)
  intro κ _ i s t ht
  obtain ⟨i', hi, e⟩ := h κ i s t
  exact e.le.trans (Ivl.size_mono _ (A.sampler_le_triOn P Q hi ht))

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
