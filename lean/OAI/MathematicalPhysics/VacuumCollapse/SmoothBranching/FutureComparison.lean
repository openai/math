module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.CountAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureMaximal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import Mathlib.Analysis.Real.Cardinality

/-!
# Comparison and selection of extensions

This file packages several parts of theorem `Smooth futures`, also useful e.g. in the theorem on wall records.
For any family `X` of physical spacetimes, we state a local separation
condition—there's a point of each with no germ match via local homothety
to any other—that ensures, along with the other hypotheses:

* countability of labels admitting conformal immersion into any fixed target;
* the same after arbitrary enlargements;
* no pairwise conformal immersions;
* chronology distinction;
* existence of continuum pairs (label, maximal enlargement) per prescribed record
  yielding mutually conformally inequivalent spacetimes.

See `Distinction` and `Separated.distinction`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open Set
open scoped ContDiff

/-- A chronological isomorphism (possibly reversing). -/
def Region.ChronMatch (X Y : Region) (f : X.M → Y.M) : Prop :=
  BijOn f X.U Y.U ∧
    ((∀ x ∈ X.U, ∀ y ∈ X.U, X.g.Chron X.U x y ↔ Y.g.Chron Y.U (f x) (f y)) ∨
     (∀ x ∈ X.U, ∀ y ∈ X.U, X.g.Chron X.U x y ↔ Y.g.Chron Y.U (f y) (f x)))

namespace Future

open Cardinal

/-- Countable immersion into each possible target. -/
def Sparse {α : Type} (X : α → Region) : Prop :=
  ∀ N h V, {i | Projects (X i) N h V}.Countable

theorem Sparse.mfd {α : Type} {X : α → Region} (h : Sparse X) (N : Mfd 4)
    (g : N → Mat 4 4) (V : Set N) : {i | Immerses (X i) N g V}.Countable :=
  (h (.global N) (.global N g) V).mono fun _ hi => projects_global.mpr hi

/-- The family admits continuum many choices per record robustly under enlargement,
even seeking pairwise inequivalence *across* records. We use this also with a singleton
for `ρ` if there is no prescription. -/
def Selects {α ρ : Type} (X : α → Region) (record : α → ρ) : Prop :=
  ∀ Y : α → Region, (∀ i, ∃ f, (X i).IsoEmb (Y i) ∞ f) →
    ∃ e : ρ × ℝ ↪ α, (∀ p, record (e p) = p.1) ∧
      Pairwise fun p q => ¬ Mutual (Y (e p)) (Y (e q))

/-- Strong distinction between labels. -/
structure Distinguished {α : Type} (X : α → Region) : Prop where
  noImmersion : Pairwise fun i j => ¬ Immerses (X i) (X j).M (X j).g.mat (X j).U
  noChron : Pairwise fun i j => ∀ f, ¬ (X i).ChronMatch (X j) f

/-- `f` presents a maximal enlargement in the physical Einstein category. -/
def MaximalEnlargement (Λ : ℝ) (X Y : Region) (f : X.M → Y.M) : Prop :=
  X.IsoEmb Y ∞ f ∧ Y.Einstein Λ ∞ ∧ IsConnected Y.U ∧ Y.IsMaximalΛ Λ

/-- All comparison and selection properties. Selects after *any* enlargement;
in particular, `selects` and `maximal` together give continuum many labels for
each record with pairwise conformally inequivalent maximal spacetimes. -/
structure Distinction {α ρ : Type} (Λ : ℝ) (X : α → Region) (record : α → ρ) : Prop
    extends Distinguished X where
  sparse : Sparse X
  enlarge : ∀ Y : α → Region, (∀ i, ∃ f, (X i).IsoEmb (Y i) ∞ f) → Sparse Y
  selects : Selects X record
  maximal : ∃ Y : α → Region, ∀ i, ∃ f, MaximalEnlargement Λ (X i) (Y i) f

/-- Sufficient local separation condition. -/
structure Separated {α : Type} (Λ : ℝ) (X : α → Region) : Prop where
  einstein : ∀ i, (X i).Einstein Λ ∞
  connected : ∀ i, IsConnected (X i).U
  strong : ∀ i, (X i).g.StronglyCausal (X i).U
  witness : ∀ i, ∃ x ∈ (X i).U, (X i).g.kretsch x ≠ 8 * Λ ^ 2 / 3
  local_sep : ∀ i, ∃ p ∈ (X i).U, ∀ j A f c, A ⊆ (X i).U → p ∈ A →
    Homothety _ _ (X i).g.mat (X j).g.mat A (X j).U f c →
    c ^ 2 * Λ = Λ → i = j

class ComparisonAPI : Prop where
  conformal {X Y : Region} {f : X.M → Y.M} :
    X.ChronMatch Y f → X.Regular ∞ → X.g.StronglyCausal X.U →
    Y.Regular ∞ → Y.g.StronglyCausal Y.U →
    Conformal X.M Y.M X.g.mat Y.g.mat X.U Y.U f
  distinguished {α : Type} {Λ : ℝ} {X : α → Region} :
    Separated Λ X → Distinguished X

/-! ## Cardinal arguments -/

/-- Pick one representative per index. If each has uncountably many options (at
least as many as indices), we can avoid all pairwise conflicts when each option
conflicts with only countably many. -/
private theorem pick {α ι : Type} (s : ι → Set α) (R : α → α → Prop)
    (ha : ∀ i, ℵ₀ < #(s i)) (hs : ∀ i, #ι ≤ #(s i))
    (hc : ∀ x, {y | R y x}.Countable) (hR : ∀ {x y}, R x y → R y x) :
    ∃ f : ι → α, (∀ i, f i ∈ s i) ∧ Pairwise (fun i j => ¬ R (f i) (f j)) := by
  obtain ⟨_, wf, ho⟩ := exists_ord_eq_type_lt ι
  have step (i) (f : ∀ j : ι, j < i → α) : ∃ x ∈ s i, ∀ j (h : j < i), ¬ R x (f j h) := by
    let U (j : Iio i) := {x | R x (f j.1 j.2)}
    have h : #(⋃ j, U j) < #(s i) := by
      refine (mk_iUnion_le U).trans_lt (mul_lt_of_lt (ha i).le
        ((mk_Iio_lt i ho).trans_le (hs i)) (lt_of_le_of_lt ?_ (ha i)))
      exact ciSup_le' fun _ => mk_le_aleph0_iff.mpr (hc _)
    obtain ⟨x, hx, hx'⟩ := not_subset.mp (fun hsub => h.not_ge (mk_le_mk_of_subset hsub))
    exact ⟨x, hx, fun j hj he => hx' (mem_iUnion.mpr ⟨⟨j, hj⟩, he⟩)⟩
  let f : ι → α := wellFounded_lt.fix (fun i g => (step i g).choose)
  have ok (i) : f i ∈ s i ∧ ∀ j, j < i → ¬ R (f i) (f j) := by
    have : f i = (step i (fun j _ => f j)).choose := wellFounded_lt.fix_eq _ i
    rw [this]
    exact (step _ _).choose_spec
  refine ⟨f, fun i => (ok i).1, ?_⟩
  intro i j h e
  rcases lt_or_gt_of_ne h with hij | hij
  · exact (ok j).2 i hij (hR e)
  · exact (ok i).2 j hij e

theorem small_card (α : Type) [TopologicalSpace α] [SecondCountableTopology α] [T0Space α] :
    #α ≤ 𝔠 := by
  obtain ⟨b, hc, _, hb⟩ := TopologicalSpace.exists_countable_basis α
  calc
    #α ≤ #(Set b) := by
      refine mk_le_of_injective (f := fun x => {s : b | x ∈ s.val}) ?_
      intro x y h
      exact (hb.inseparable_iff.mpr fun s hs => Set.ext_iff.mp h ⟨s, hs⟩).eq
    _ = 2 ^ #b := mk_set
    _ ≤ 𝔠 := power_le_power_left (by simp) (mk_le_aleph0_iff.mpr hc)

variable {α ρ : Type} {X : α → Region}

private theorem selects_of_sparse
    (hs : ∀ Y : α → Region, (∀ i, ∃ f, (X i).IsoEmb (Y i) ∞ f) → Sparse Y)
    (record : α → ρ) (hr : #ρ ≤ 𝔠) (hf : ∀ a, 𝔠 ≤ #{i // record i = a}) :
    Selects X record := by
  intro Y emb
  let R (i j : α) := i = j ∨ Mutual (Y i) (Y j)
  have hc (j) : {i | R i j}.Countable :=
    (((hs Y emb).mfd (Y j).M _ (Y j).U).insert j).mono (fun _ => Or.imp_right And.left)
  have hR {i j} (h : R i j) : R j i := h.imp Eq.symm And.symm
  have hcard : #(ρ × ℝ) ≤ 𝔠 := by
    simpa [mk_prod, mk_real] using (mul_le_mul_left hr 𝔠)
  obtain ⟨e, he, hp⟩ := pick (fun p : ρ × ℝ => {i | record i = p.1}) R
    (fun _ => aleph0_lt_continuum.trans_le (hf _)) (fun _ => hcard.trans (hf _))
    hc hR
  have hi : Function.Injective e := fun _ _ h =>
    not_ne_iff.mp fun hn => hp hn (.inl h)
  exact ⟨⟨e, hi⟩, he, fun _ _ hn h => hp hn (.inr h)⟩

variable {Λ : ℝ}

theorem Separated.distinction [ComparisonAPI] [CountAPI] [MaximalAPI]
    (h : Separated Λ X)
    (record : α → ρ) (hr : #ρ ≤ 𝔠) (hf : ∀ a, 𝔠 ≤ #{i // record i = a}) :
    Distinction Λ X record := by
  choose p mem sep using h.local_sep
  have sparse : Sparse X :=
    CountAPI.einstein (fun _ => Λ) X h.einstein (fun i => (h.connected i).isPreconnected)
      h.witness (fun i => (X i).U) p (fun i => (h.einstein i).isOpen)
      (fun _ => subset_rfl) mem sep
  have enlarge : ∀ Y : α → Region, (∀ i, ∃ f, (X i).IsoEmb (Y i) ∞ f) → Sparse Y := by
    intro Y e N g V
    exact (sparse N g V).mono fun i hY => CountAPI.of_isoEmb hY (e i).choose_spec
  refine ⟨ComparisonAPI.distinguished h, sparse, enlarge,
    selects_of_sparse enlarge record hr hf, ?_⟩
  choose Y ein conn maximal emb using
    fun i => MaximalAPI.exists_maximalΛ Λ (X i) (h.einstein i) (h.connected i)
  exact ⟨Y, fun i => ⟨_, (emb i).choose_spec, ein i, conn i, maximal i⟩⟩

theorem Separated.distinction_unit [ComparisonAPI] [CountAPI] [MaximalAPI]
    (h : Separated Λ X) (hc : 𝔠 ≤ #α) :
    Distinction Λ X (fun _ => ()) :=
  h.distinction _ (small_card _) fun _ =>
    hc.trans (mk_le_of_injective (f := fun i => ⟨i, rfl⟩)
      fun _ _ e => congrArg Subtype.val e)

/-- Explicitly, continuum many labels per record and a corresponding choice of
maximal enlargements giving pairwise inequivalence even across records. -/
theorem Distinction.exists_maximal {record : α → ρ} (h : Distinction Λ X record) :
    ∃ (e : ρ × ℝ ↪ α) (Y : ρ × ℝ → Region),
      (∀ p, record (e p) = p.1) ∧
      (∀ p, ∃ f, MaximalEnlargement Λ (X (e p)) (Y p) f) ∧
      (Pairwise fun p q => ¬ Mutual (Y p) (Y q)) ∧ Sparse Y := by
  obtain ⟨Y, hY⟩ := h.maximal
  have hy (i) : ∃ f, (X i).IsoEmb (Y i) ∞ f := (hY i).imp (fun _ => And.left)
  obtain ⟨e, he, hp⟩ := h.selects Y hy
  exact ⟨e, Y ∘ e, he, fun p => hY _, hp, fun N g V =>
    (h.enlarge Y hy N g V).preimage e.injective⟩

end Future

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
