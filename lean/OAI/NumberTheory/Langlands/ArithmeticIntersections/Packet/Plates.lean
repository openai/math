module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Rectangles over general patches versus the elementary triangle

For reading the energy in `transfer:height`. Compare the analogous
Book-independent result at `Station`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
variable {ι : Type}

omit [T2Space G] [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma plate_test (f : Profile G) (lsc : LowerSemicontinuous f)
    (a b : ℝ) (z : TimeGroup G) :
    TestAt f a b z ↔ b + a / TimeGroup.scale z < f z := by
  constructor
  · rintro ⟨_,le,e⟩
    exact le.trans_le e.self_of_nhds
  · intro lt
    obtain ⟨c,l,r⟩ := exists_between lt
    exact ⟨_,l,(lsc z c r).mono fun _ => le_of_lt⟩

private lemma SlotJoin.cover_patch {p : MP G ι → Prop} (j : SlotJoin p)
    {a : ℝ} (pos : 0 < a)
    (X : Profile G) (bound : ∀ z, X z ≤ a)
    {V : Set (TimeGroup G)} (o : IsOpen V) (sub : tsupport X ⊆ V) (i : ι)
    (cell : ∀ c : Cell G, closure c.set ⊆ V → p (.single i (Strip.profile ⟨c,a,pos⟩))) :
    ∃ Y : MP G ι, Finsupp.single i X ≤ Y ∧ p Y := by
  classical
  let C := {c : Cell G // closure c.set ⊆ V}
  obtain ⟨s,cover⟩ := X.hasCompactSupport.elim_finite_subcover
    (fun c : C => c.1.set) (fun c => c.1.isOpen) (by
      intro z hz
      obtain ⟨c,zc,h⟩ := Cell.exists_mem (o.mem_nhds (sub hz))
      exact mem_iUnion.mpr ⟨⟨c,h⟩,zc⟩)
  let layer : C → MP G ι := fun c => .single i (Strip.profile ⟨c.1,a,pos⟩)
  refine ⟨s.sup layer, ?_, j.finset_sup fun c _ => cell _ c.2⟩
  intro k
  by_cases hk : i = k
  · subst k
    rw [Finsupp.single_eq_same]
    intro z
    by_cases hz : X z = 0
    · rw [hz]; exact Profile.nonneg_apply ..
    obtain ⟨c,cs,zc⟩ := mem_iUnion₂.mp (cover (subset_tsupport X hz))
    refine (bound z).trans ((le_of_eq ?_).trans (Finset.le_sup (f := layer) cs i z))
    dsimp only [layer,Strip.profile]
    rw [Finsupp.single_eq_same,c.1.strip_apply,indicator_of_mem zc,max_eq_left pos.le]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]
    intro z
    exact Profile.nonneg_apply ..

namespace Slots.Pair

variable {S : Space} {A : Slots G ι S} {P Q : Chart G ι}

/-- For a lower semicontinuous profile the triangle contains not just
the rectangles over Cells but **all** passing rectangles. -/
theorem general_patch (h : A.Pair P Q)
    (f : Profile G) (lsc : LowerSemicontinuous f)
    {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (X Y : Profile G) (ax : ∀ z, X z ≤ a) (by' : ∀ z, Y z ≤ b)
    (test : ∀ r ∈ tsupport X, ∀ v ∈ tsupport Y,
      b + a / TimeGroup.scale (v * r⁻¹) < f (v * r⁻¹))
    (i : ι) :
    A.rect P Q (.single i X) (.single i Y) ≤ A.tri P Q f := by
  have op : IsOpen {z | TestAt f a b z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => TestAt.eventually hz
  have op₂ : IsOpen {t : TimeGroup G × TimeGroup G | TestAt f a b (t.2 * t.1⁻¹)} :=
    op.preimage (continuous_snd.mul continuous_fst.inv)
  obtain ⟨U,V,o,p,s,t,ok⟩ := generalized_tube_lemma X.hasCompactSupport
    Y.hasCompactSupport op₂ (fun _ hz => (plate_test f lsc a b _).mpr
      (test _ hz.1 _ hz.2))
  have bot : (A.box P Q).lo ≤ A.tri P Q f := le_sup_left
  let X₀ : MP G ι := .single i X
  let Y₀ : MP G ι := .single i Y
  let r := fun x => x ≤ A.tri P Q f
  have add : ∀ {x y}, r x → r y → r (x ⊔ y) := fun u v => sup_le u v
  have left := h.rect_join_left (r := r) bot add Y₀
  suffices ∃ X' ≥ X₀, r (A.rect P Q X' Y₀) by
    obtain ⟨_,le,included⟩ := this
    exact (h.rect_mono le le_rfl).trans included
  refine left.cover_patch pa X ax o s i fun c hc => ?_
  let x : MP G ι := .single i (Strip.profile ⟨c,a,pa⟩)
  have right := h.rect_join_right (r := r) bot add x
  suffices ∃ Y' ≥ Y₀, r (A.rect P Q x Y') by
    obtain ⟨_,le,included⟩ := this
    exact (h.rect_mono le_rfl le).trans included
  refine right.cover_patch pb Y by' p t i fun d hd => ?_
  have edge : Test f ⟨c,a,pa⟩ ⟨d,b,pb⟩ :=
    fun r hr v hv => @ok (r,v) ⟨hc hr,hd hv⟩
  exact A.tile_le_tri P Q i edge

end Slots.Pair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
