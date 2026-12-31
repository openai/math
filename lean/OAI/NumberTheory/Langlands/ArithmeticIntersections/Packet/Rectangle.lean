module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.TimeGrid

/-!
# Arbitrary closed-rectangle generators

Supplement to `stabilization:triangles`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {A : Slots G ι S}
variable {P Q : Chart G ι} [T2Space G]

private lemma coverAt {p : MP G ι → Prop} (j : SlotJoin p)
    (mono : ∀ {x y}, x ≤ y → p y → p x)
    (i : ι) {X : Profile G} {s : Set (TimeGroup G)} {a : ℝ}
    (hs : IsCompact s) (bx : ∀ x, X x ≤ a) (xs : Function.support X ⊆ s)
    {U : Set (TimeGroup G)} (u : IsOpen U) (su : s ⊆ U)
    (ha : 0 < a)
    (step : ∀ c : Cell G, closure c.set ⊆ U → p (.single i (Strip.profile ⟨c, a, ha⟩))) :
    p (.single i X) := by
  classical
  have find (x : s) : ∃ c : Cell G, x.val ∈ c.set ∧ closure c.set ⊆ U := by
    obtain ⟨w, r, m, k⟩ := exists_isOpenRect_mem (u.mem_nhds (su x.property))
    exact ⟨⟨w, r, _, m⟩, m, k⟩
  choose c hc k using find
  obtain ⟨t, covers⟩ := hs.elim_finite_subcover (fun x => (c x).set)
    (fun x => (c x).isOpen) (fun x hx => mem_iUnion.mpr ⟨_, hc ⟨x, hx⟩⟩)
  refine mono ?_ (j.finset_sup (s := t) fun x _ => step _ (k x))
  simp only [Strip.profile]
  intro k x
  by_cases h : i = k
  · subst k
    rw [Finsupp.single_eq_same]
    by_cases hz : X x = 0
    · rw [hz]
      exact Profile.nonneg _ _
    obtain ⟨y, hy, xy⟩ := mem_iUnion₂.mp (covers (xs hz))
    have le : Finsupp.single i ((c y).strip a) ≤
        t.sup (fun k => Finsupp.single i ((c k).strip a)) :=
      Finset.le_sup (f := fun k => Finsupp.single i ((c k).strip a)) hy
    refine le_trans ?_ (le i x)
    rw [Finsupp.single_eq_same, Cell.strip_apply, indicator_of_mem xy]
    exact (bx x).trans (le_max_left ..)
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact Profile.nonneg _ _

/-- If two strips in closed patches pass the manuscript test
(strict inequality against a lower semicontinuous profile on
every point of that closed rectangle), their rectangle
lies in the triangle. Even ages varying under the caps. -/
theorem Slots.Seams.closed_rectangle (h : A.Seams) (sep : P.wire ≠ Q.wire)
    (i : ι) {f X Y : Profile G} {s t : Set (TimeGroup G)} {a b : ℝ}
    (hf : LowerSemicontinuous f) (ha : 0 < a) (hb : 0 < b)
    (hs : IsCompact s) (ht : IsCompact t)
    (bx : ∀ x, X x ≤ a) (xs : Function.support X ⊆ s)
    (by' : ∀ y, Y y ≤ b) (yt : Function.support Y ⊆ t)
    (test : ∀ x ∈ s, ∀ y ∈ t, b + a / scale (y * x⁻¹) < f (y * x⁻¹)) :
    A.rect P Q (.single i X) (.single i Y) ≤ A.tri P Q f := by
  -- Enlarge once.
  have op : IsOpen {p : TimeGroup G × TimeGroup G | TestAt f a b (p.2 * p.1⁻¹)} := by
    have u : IsOpen {z | TestAt f a b z} :=
      isOpen_iff_mem_nhds.mpr (fun _ hz => TestAt.eventually hz)
    change IsOpen ((fun p : TimeGroup G × TimeGroup G => p.2 * p.1⁻¹) ⁻¹' {z | TestAt f a b z})
    exact u.preimage (continuous_snd.mul continuous_fst.inv)
  have sub (x : TimeGroup G × TimeGroup G) (hx : x ∈ s ×ˢ t) :
      TestAt f a b (x.2 * x.1⁻¹) := by
    rw [testAt_iff_lt_lower, Profile.lower_eq hf]
    exact test _ hx.1 _ hx.2
  obtain ⟨U, V, u, v, su, tv, all⟩ := generalized_tube_lemma hs ht op (fun x => sub x)
  -- Finite joins, first one side then the other.
  let r : Cut S → Prop := (· ≤ A.tri P Q f)
  have l : r (A.box P Q).lo := (A.has_tri ..).1
  have pair := h.pair sep
  refine coverAt (pair.rect_join_left (r := r) l sup_le (.single i Y))
    (fun e ok => (pair.rect_mono e le_rfl).trans ok) i hs bx xs u su ha (fun c hc => ?_)
  refine coverAt (pair.rect_join_right (r := r) l sup_le (.single i (Strip.profile ⟨c, a, ha⟩)))
    (fun e ok => (pair.rect_mono le_rfl e).trans ok) i ht by' yt v tv hb (fun d hd => ?_)
  have test : Test f ⟨c, a, ha⟩ ⟨d, b, hb⟩ :=
    fun x hx y hy => @all (x, y) ⟨hc hx, hd hy⟩
  exact A.tile_le_tri P Q i test

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
