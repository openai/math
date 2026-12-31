module

public import OAI.NumberTheory.Langlands.SmRep.MackeyBasic
public import OAI.NumberTheory.Langlands.SmRep.LengthDefs
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
import OAI.NumberTheory.Langlands.SmRep.Mackey
import OAI.NumberTheory.Langlands.SmRep.JordanHolder
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-!
# Compact induction with finite double cosets

When there are finitely many double cosets, we can perform induction on open unions of
them, adding one at a time; we don't need an explicit order. Applied to compact induction
and an exact operation this computes Jordan-Hölder factors from the Mackey layers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open SmRep Set _root_.Topology Filter

variable {G H L : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L] {f : H →ₜ* G} {j : L →ₜ* G}
variable {I : Type*} {w : I → G} {U : Set G}

lemma coset_subset {x y : G} (h : y ∈ doubleCoset f x j) :
    doubleCoset f y j ⊆ doubleCoset f x j := by
  rintro _ ⟨a,b,rfl⟩
  exact doubleCoset_right (doubleCoset_left a h) b

lemma coset_symm {x y : G} (h : y ∈ doubleCoset f x j) : x ∈ doubleCoset f y j := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a⁻¹,b⁻¹,by simp [mul_assoc]⟩

lemma coset_disjoint (p : MackeyPatch f j U) {x : G} (hx : x ∉ U) :
    Disjoint U (doubleCoset f x j) :=
  disjoint_left.mpr fun _ hu h ↦ hx (p.doubleCoset_subset hu (coset_symm h))

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SigmaCompactSpace H] [SigmaCompactSpace L]

private lemma patch_next [Countable I]
    (hall : ∀ g, ∃ i, g ∈ doubleCoset f (w i) j)
    (p : MackeyPatch f j U) (hu : U ≠ univ) :
    ∃ i, w i ∉ U ∧ MackeyPatch f j (U ∪ doubleCoset f (w i) j) := by
  have : LocallyCompactSpace (↥(Uᶜ)) := p.isOpen.isClosed_compl.locallyCompactSpace
  have : Nonempty (↥(Uᶜ)) := nonempty_coe_sort.mpr (nonempty_iff_ne_empty.mpr (by simpa using hu))
  let φ (i : I) (x : H × L) := f x.1 * w i * j x.2
  let A (k : I × ℕ) : Set (↥(Uᶜ)) :=
    Subtype.val ⁻¹' (φ k.1 '' compactCovering _ k.2)
  have hc k : IsClosed (A k) := by
    have : Continuous (φ k.1) := by unfold φ; fun_prop
    exact ((isCompact_compactCovering _ _).image this).isClosed.preimage continuous_subtype_val
  have e : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    rintro ⟨g,hg⟩
    obtain ⟨i,a,b,rfl⟩ := hall g
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (a,b)
    exact mem_iUnion.mpr ⟨(i,n), (a,b), hn, rfl⟩
  obtain ⟨⟨i,n⟩,⟨x,hx⟩,h⟩ := nonempty_interior_of_iUnion_of_closed hc e
  let V := U ∪ doubleCoset f (w i) j
  have hV : V ∈ 𝓝 x := by
    rw [mem_interior_iff_mem_nhds, nhds_subtype] at h
    obtain ⟨W,hW,hs⟩ := h
    apply mem_of_superset hW
    intro g hg
    by_cases hm : g ∈ U
    · exact Or.inl hm
    obtain ⟨⟨a,b⟩,-,e'⟩ := hs (show (⟨g,hm⟩ : ↥(Uᶜ)) ∈ Subtype.val ⁻¹' W from hg)
    exact Or.inr ⟨a,b,e'.symm⟩
  have hx' : x ∈ doubleCoset f (w i) j := (mem_of_mem_nhds hV).resolve_left hx
  have hl a g : g ∈ V → f a * g ∈ V := Or.imp (p.left a g) (doubleCoset_left a)
  have hr b g : g ∈ V → g * j b ∈ V := Or.imp (p.right b g) (doubleCoset_right · b)
  refine ⟨i, fun hw ↦ hx (p.doubleCoset_subset hw hx'), ?_, hl, hr⟩
  rw [isOpen_iff_mem_nhds]
  rintro g (hg|hg)
  · exact mem_of_superset (p.isOpen.mem_nhds hg) subset_union_left
  obtain ⟨a,b,ex⟩ := coset_subset (coset_symm hg) hx'
  have ht : Tendsto (fun y ↦ f a * y * j b) (𝓝 g) (𝓝 x) := by
    rw [ex]
    exact ((continuous_const.mul continuous_id).mul continuous_const).tendsto _
  filter_upwards [ht.eventually hV] with y hy
  simpa [V, ← mul_assoc] using hl a⁻¹ _ (hr b⁻¹ _ hy)

variable [Fintype I]

lemma patch_induction
    (hall : ∀ g, ∃ i, g ∈ doubleCoset f (w i) j)
    (P : ∀ U, MackeyPatch f j U → Prop)
    (step : ∀ U p, P U p → ∀ i, w i ∉ U →
      ∀ q, P (U ∪ doubleCoset f (w i) j) q)
    (p : MackeyPatch f j U) (base : P U p) :
    P univ (.univ f j) := by
  classical
  let m (V : Set G) := Finset.univ.filter fun i ↦ w i ∉ V
  induction hn : (m U).card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hu : U = univ
    · subst U
      exact base
    obtain ⟨i,hi,q⟩ := patch_next hall p hu
    refine ih _ ?_ q (step U p base i hi q) rfl
    rw [← hn]
    apply Finset.card_lt_card
    constructor
    · intro l hj
      simp [m] at hj ⊢
      exact hj.1
    intro hs
    have := hs (show i ∈ m U by simpa [m] using hi)
    simp [m] at this

variable [IsTopologicalGroup H] [IsTopologicalGroup L]
  [LocallyCompactSpace H] [LocallyCompactSpace L] [TotallyDisconnectedSpace G]
  {N : Type} [Group N] [TopologicalSpace N]

def Contribution (F : SmRep L → SmRep N) (f : H →ₜ* G) (j : L →ₜ* G)
    (π : SmRep H) (x : G) (m : Multiset (Irr N)) : Prop :=
  ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (a : M →ₜ* H) (b : M →ₜ* L),
    MackeySquare f j x a b ∧ (F ((π.pull a).cind b)).HasFactors m

lemma mackey_sum {F : SmRep L → SmRep N} {π : SmRep H} {m : I → Multiset (Irr N)}
    (hall : ∀ g, ∃ i, g ∈ doubleCoset f (w i) j)
    (hu : ∀ i l, w l ∈ doubleCoset f (w i) j → l = i)
    (hex : ExactOp F) (hlayers : ∀ i, Contribution F f j π (w i) (m i)) :
    (F ((π.cind f).pull j)).HasFactors (∑ i, m i) := by
  classical
  let s (V : Set G) := Finset.univ.filter fun i ↦ w i ∈ V
  let P (V : Set G) (p : MackeyPatch f j V) :=
    (F (p.rep π)).HasFactors (∑ i ∈ s V, m i)
  suffices h : P univ (.univ f j) by
    unfold P at h
    rw [show s univ = Finset.univ by simp [s]] at h
    exact h.of_isIso (hex.iso (((MackeyPatch.univ f j).repUniv rfl π).isIso))
  have base : P ∅ (.empty f j) := by
    unfold P
    rw [show s ∅ = ∅ by simp [s], Finset.sum_empty]
    exact .zero (hex.zero ((MackeyPatch.empty f j).rep_empty rfl π))
  refine patch_induction hall P ?_ _ base
  intro V p hp i hi q
  have e : s (V ∪ doubleCoset f (w i) j) = insert i (s V) := by
    ext l
    have h : w l ∈ doubleCoset f (w i) j ↔ l = i :=
      ⟨hu i l, by rintro rfl; exact mem_doubleCoset_self ..⟩
    simp [s, h, or_comm]
  unfold P
  rw [e, Finset.sum_insert (by simpa [s] using hi)]
  obtain ⟨M,_,_,a,b,sq,hm⟩ := hlayers i
  have hd : V = (V ∪ doubleCoset f (w i) j) \ doubleCoset f (w i) j := by
    ext g
    exact ⟨fun hg ↦ ⟨Or.inl hg, disjoint_left.mp (coset_disjoint p hi) hg⟩,
      fun hg ↦ hg.1.resolve_right hg.2⟩
  obtain ⟨_,_,h⟩ := q.exists_ses sq (Or.inr (mem_doubleCoset_self ..)) p hd π
  rcases hex.ses h with he|he
  · rw [add_comm]
    exact he.hasFactors hp hm
  exact he.hasFactors hm hp

end OAI.NumberTheory.Langlands.BZ
