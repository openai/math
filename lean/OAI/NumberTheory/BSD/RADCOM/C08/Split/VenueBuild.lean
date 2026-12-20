module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Inc
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Of

/-!
# Constructing venues

For finite positions, direct from weave. For countable, `Tail` suffices.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Arr Ob Slot
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
variable {ι : Type} {w : C.Weave ι}

omit [C.Length] in
/-- Connecting adjacent previous/next embeddings. The next host Q
is P enlarged by E. We place P in P*F and Q in Q*G. As E*G is
isomorphic to F, the placement of P factors through Q. -/
private theorem connect {P Q E F G : C.Ob} {a b : C.Arr}
    (ha : a :ₒ P * E ⟶ Q) (ai : a.Iso)
    (hb : b :ₒ E * G ⟶ F) (bi : b.Iso) :
    ∃ t : Slot (Q * G) (P * F),
      t.comp ((right Q G).comp (byFactor E a ha ai)) = right P F := by
  let c := (P.id * b) ⊚ (a * G.id).inv
  have hc : c :ₒ Q * G ⟶ P * F := by unfold c; wt
  have ci : c.Iso := by unfold c; wt
  refine ⟨ofIso c hc ci, ?_⟩
  rw [← Slot.comp_assoc, ← byFactor, byFactor_comp]
  trans byFactor (E * G) (P.id * b) (by wt) (by wt)
  · apply byFactor_congr rfl
    unfold c
    rwₒ [Arr.comp_assoc, (ai.mul G.iso_id).inv_comp, comp_id]
  · rw [byFactor, right_iso (show P.id :ₒ P ⟶ P by wt) hb (by wt) bi]
    exact comp_ofEq_refl _

variable [C.ProductLength]

private theorem chain (g : w.Good) (c : Tail C) (h : ∀ s, 0 < (w.obj s).rk)
    (chain : ℕ → Finset ι) (mono : Monotone chain) :
    ∃ Z : C.Ob, 0 < Z.rk ∧ ∃ k : ∀ i, Slot (w.obj (chain i)) Z,
      ∀ i j (e : i ≤ j), (k j).comp (inc g (mono e)) = k i := by
  let E := fun i => w.obj (chain (i + 1) \ chain i)
  obtain ⟨F, h0, adj⟩ := c E (fun _ => h _)
  let P := fun i => w.obj (chain i)
  let r := fun i => right (P i) (F i)
  have (i : ℕ) : ∃ t : Slot (P (i + 1) * F (i + 1)) (P i * F i),
      t.comp ((r (i + 1)).comp (inc g (mono (Nat.le_succ i)))) = r i := by
    obtain ⟨_, hb, bi⟩ := adj i
    exact connect _ _ hb bi
  choose t ht using this
  let T : ∀ i, Slot (P i * F i) (P 0 * F 0) :=
    Nat.rec (ofEq rfl) (fun i s => s.comp (t i))
  refine ⟨_, by rw [rk_mul]; exact mul_pos (h _) h0, fun i => (T i).comp (r i), ?_⟩
  intro i j e
  induction j, e using Nat.le_induction with
  | base => rw [inc_refl, comp_ofEq_refl]
  | succ j e ih =>
    rw [← inc_trans g (mono e) (mono (Nat.le_succ j))]
    exact (congrArg (fun s => ((T j).comp s).comp (inc g (mono e))) (ht j)).trans ih

private theorem countableVenue [Countable ι] (g : w.Good) (c : Tail C)
    (h : ∀ s, 0 < (w.obj s).rk) :
    ∃ V : Venue C ι, V.w = w := by
  obtain ⟨f, mf, t⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  obtain ⟨Z, pos, k, hk⟩ := chain g c h f mf
  have (s : Finset ι) : ∃ i, s ⊆ f i := (t.eventually (Filter.eventually_ge_atTop s)).exists
  choose i hi using this
  let atSet s := (k (i s)).comp (inc g (hi s))
  refine ⟨⟨Z, pos, w, g, atSet, ?_⟩, rfl⟩
  have ex (s : Finset ι) {j} (e : i s ≤ j) :
      atSet s = (k j).comp (inc g ((hi s).trans (mf e))) := by
    rw [← inc_trans g (hi s) (mf e), ← Slot.comp_assoc, hk _ _ e]
  intro s t d
  let j := max (i (s ∪ t)) (i s)
  rw [← inc_union g d, ex _ (show i (s ∪ t) ≤ j from le_max_left ..),
    ex _ (show i s ≤ j from le_max_right ..), Slot.comp_assoc, inc_trans]

omit [C.ProductLength] in
private theorem finiteVenue [Finite ι] (g : w.Good) (h : ∀ s, 0 < (w.obj s).rk) :
    ∃ V : Venue C ι, V.w = w := by
  let := Fintype.ofFinite ι
  refine ⟨⟨_, h Finset.univ, w, g, fun s => inc g (Finset.subset_univ s), ?_⟩, rfl⟩
  intro s t d
  rw [← inc_union g d, inc_trans]

private theorem posWeave (g : w.Good) (h : ∀ i, 0 < (w.obj {i}).rk)
    (s : Finset ι) : 0 < (w.obj s).rk := by
  induction s using Finset.induction_on with
  | empty =>
    have k := g.unit_iso.rk_eq
    rw [g.unit_on.src, g.unit_on.tgt, rk_one] at k
    rw [← k]; exact zero_lt_one
  | @insert i s hi ih =>
    have d : Disjoint ({i} : Finset ι) s := Finset.disjoint_singleton_left.mpr hi
    have k := (g.mul_iso d).rk_eq
    rw [(g.mul_on _ _).src, (g.mul_on _ _).tgt, rk_mul,
      Finset.singleton_union] at k
    rw [← k]
    exact mul_pos (h i) ih

public theorem venue_provider : VenueTask where
  finite X h := by
    obtain ⟨V, e⟩ := finiteVenue (Weave.of_good X)
      (posWeave (Weave.of_good X) (by simpa))
    exact ⟨V, by simp [e]⟩
  countable X h c := by
    obtain ⟨V, e⟩ := countableVenue (Weave.of_good X) c
      (posWeave (Weave.of_good X) (by simpa))
    exact ⟨V, by simp [e]⟩

end OAI.NumberTheory.BSD.RADCOM.Split
