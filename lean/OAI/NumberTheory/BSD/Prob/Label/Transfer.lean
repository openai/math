module

public import OAI.NumberTheory.BSD.Prob.Label.UltraDefs
public import OAI.NumberTheory.BSD.Prob.Label.Cell

/-!
# Filter transfer of cuts and cells

`CutTransfer cut` says the function `cut` preserves finite lattice operations.
`CutAlong F cut` if moreover it respects eventual equality.
`CutLimit` implies this for an ultrafilter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M} {F : Filter ι} {U : Ultrafilter ι} {s : ι → ℝ}

/-- Transfer along a filter (respects eventual equality). -/
structure CutAlong (F : Filter ι) (cut : (∀ i, L i) → M) : Prop extends CutTransfer cut where
  congr {u v} : (∀ᶠ i in F, u i = v i) → cut u = cut v

/-- Transfer cells, assuming `CutTransfer`. -/
def Cell.transfer (cut : (∀ i, L i) → M) (p : ∀ i, Cell (L i)) : Cell M :=
  split (cut (fun i => (p i).yes)) (cut (fun i => (p i).no))

variable {u v : ∀ i, L i} {p q : ∀ i, Cell (L i)}

namespace CutTransfer
variable (h : CutTransfer cut)
include h

lemma along_top : CutAlong ⊤ cut where
  toCutTransfer := h
  congr he := congrArg cut (funext (eventually_top.mp he))

lemma mono : Monotone cut := by
  intro u v huv
  rw [← inf_eq_left, ← h.inf]
  exact congrArg cut (funext fun i => inf_eq_left.mpr (huv i))

lemma isCompl (hc : ∀ i, IsCompl (u i) (v i)) : IsCompl (cut u) (cut v) := by
  apply IsCompl.of_eq
  · rw [← h.inf, ← h.bot]
    exact congrArg cut (funext fun i => (hc i).inf_eq_bot)
  · rw [← h.sup, ← h.top]
    exact congrArg cut (funext fun i => (hc i).sup_eq_top)

lemma transfer_yes (p : ∀ i, Cell (L i)) :
    (Cell.transfer cut p).yes = cut (fun i => (p i).yes) :=
  Cell.yes_split (h.isCompl fun i => (p i).isCompl)

lemma transfer_no (p : ∀ i, Cell (L i)) :
    (Cell.transfer cut p).no = cut (fun i => (p i).no) :=
  Cell.no_split (h.isCompl fun i => (p i).isCompl)

lemma transfer_compl (p : ∀ i, Cell (L i)) :
    Cell.transfer cut (fun i => (p i)ᶜ) = (Cell.transfer cut p)ᶜ := by
  apply Cell.ext
  · rw [h.transfer_yes, Cell.yes_compl, h.transfer_no]; rfl
  · rw [h.transfer_no, Cell.no_compl, h.transfer_yes]; rfl

lemma transfer_bot : Cell.transfer cut (fun _ => ⊥) = ⊥ := by
  ext <;> simp [h.transfer_yes, h.transfer_no, h.bot, h.top]

lemma transfer_top : Cell.transfer cut (fun _ => ⊤) = ⊤ := by
  ext <;> simp [h.transfer_yes, h.transfer_no, h.bot, h.top]

lemma transfer_mono : Monotone (Cell.transfer cut) := by
  intro p q hp
  constructor
  · rw [h.transfer_yes, h.transfer_yes]; exact h.mono fun i => (hp i).1
  · rw [h.transfer_no, h.transfer_no]; exact h.mono fun i => (hp i).2

lemma finset_sup {κ : Type*} (I : Finset κ) (a : κ → ∀ i, L i) :
    cut (fun i => I.sup fun j => a j i) = I.sup fun j => cut (a j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [h.bot]
  | insert j I _ ih =>
    simp only [Finset.sup_insert]
    rw [← ih, ← h.sup]

lemma finset_inf {κ : Type*} (I : Finset κ) (a : κ → ∀ i, L i) :
    cut (fun i => I.inf fun j => a j i) = I.inf fun j => cut (a j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [h.top]
  | insert j I _ ih =>
    simp only [Finset.inf_insert]
    rw [← ih, ← h.inf]

end CutTransfer

namespace CutAlong
variable (h : CutAlong F cut)
include h

lemma le (huv : ∀ᶠ i in F, u i ≤ v i) : cut u ≤ cut v := by
  rw [← inf_eq_left, ← h.inf]
  exact h.congr (huv.mono fun _ h => inf_eq_left.mpr h)

lemma transfer_congr (he : ∀ᶠ i in F, p i = q i) :
    Cell.transfer cut p = Cell.transfer cut q := by
  unfold Cell.transfer
  rw [h.congr (he.mono fun _ h => congrArg Cell.yes h),
    h.congr (he.mono fun _ h => congrArg Cell.no h)]

lemma transfer_le (he : ∀ᶠ i in F, p i ≤ q i) :
    Cell.transfer cut p ≤ Cell.transfer cut q := by
  constructor
  · rw [h.transfer_yes, h.transfer_yes]; exact h.le (he.mono fun _ h => h.1)
  · rw [h.transfer_no, h.transfer_no]; exact h.le (he.mono fun _ h => h.2)

lemma transfer_preserves₀ (hp : ∀ᶠ i in F, (p i).Preserves (u i)) :
    (Cell.transfer cut p).Preserves (cut u) := by
  rw [Cell.Preserves, h.transfer_yes, h.transfer_no, ← h.inf, ← h.inf, ← h.sup]
  exact h.congr hp

lemma transfer_comm₀ (hc : ∀ᶠ i in F, (p i).Comm (q i)) :
    (Cell.transfer cut p).Comm (Cell.transfer cut q) := by
  constructor
  · rw [h.transfer_yes]; exact h.transfer_preserves₀ (hc.mono fun _ h => h.1)
  · rw [h.transfer_no]; exact h.transfer_preserves₀ (hc.mono fun _ h => h.2)

lemma transfer_meet₀ (hc : ∀ᶠ i in F, (p i).Comm (q i)) :
    Cell.transfer cut (fun i => (p i).meet (q i)) =
      (Cell.transfer cut p).meet (Cell.transfer cut q) := by
  ext
  · rw [h.transfer_yes, (h.transfer_comm₀ hc).yes_meet, h.transfer_yes, h.transfer_yes, ← h.inf]
    exact h.congr (hc.mono fun _ h => h.yes_meet)
  · rw [h.transfer_no, (h.transfer_comm₀ hc).no_meet, h.transfer_no, h.transfer_no, ← h.sup]
    exact h.congr (hc.mono fun _ h => h.no_meet)

lemma transfer_join₀ (hc : ∀ᶠ i in F, (p i).Comm (q i)) :
    Cell.transfer cut (fun i => (p i).join (q i)) =
      (Cell.transfer cut p).join (Cell.transfer cut q) := by
  unfold Cell.join
  rw [h.transfer_compl, h.transfer_meet₀ (hc.mono fun _ h => h.compl_left.compl_right),
    h.transfer_compl, h.transfer_compl]

end CutAlong

namespace CutTransfer
variable (h : CutTransfer cut)
include h

lemma transfer_preserves (hp : ∀ i, (p i).Preserves (u i)) :
    (Cell.transfer cut p).Preserves (cut u) :=
  h.along_top.transfer_preserves₀ (Eventually.of_forall hp)

lemma transfer_comm (hc : ∀ i, (p i).Comm (q i)) :
    (Cell.transfer cut p).Comm (Cell.transfer cut q) :=
  h.along_top.transfer_comm₀ (Eventually.of_forall hc)

lemma transfer_meet (hc : ∀ i, (p i).Comm (q i)) :
    Cell.transfer cut (fun i => (p i).meet (q i)) =
      (Cell.transfer cut p).meet (Cell.transfer cut q) :=
  h.along_top.transfer_meet₀ (Eventually.of_forall hc)

lemma transfer_join (hc : ∀ i, (p i).Comm (q i)) :
    Cell.transfer cut (fun i => (p i).join (q i)) =
      (Cell.transfer cut p).join (Cell.transfer cut q) :=
  h.along_top.transfer_join₀ (Eventually.of_forall hc)

end CutTransfer

namespace CutLimit
variable (h : CutLimit U s cut)
include h

lemma tendsto_total : Tendsto (fun i => s i * total (L i)) U (𝓝 (total M)) := by
  simpa [h.top] using h.tendsto_len (fun _ => ⊤)

lemma tendsto_dist (u v : ∀ i, L i) :
    Tendsto (fun i => s i * dist (u i) (v i)) U (𝓝 (dist (cut u) (cut v))) := by
  simp only [dist_eq_d1, d1_eq_sub, mul_sub, ← h.sup, ← h.inf]
  exact (h.tendsto_len _).sub (h.tendsto_len _)

lemma eq_iff : cut u = cut v ↔ Tendsto (fun i => s i * dist (u i) (v i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun e => e ▸ h.tendsto_dist u v, tendsto_nhds_unique (h.tendsto_dist u v)⟩

lemma congr (he : ∀ᶠ i in (U : Filter ι), u i = v i) : cut u = cut v :=
  h.eq_iff.mpr (tendsto_const_nhds.congr' (he.mono fun _ h => by simp [h]))

lemma along : CutAlong U cut := ⟨h.toCutTransfer, h.congr⟩

lemma tendsto_transfer_dist (p q : ∀ i, Cell (L i)) :
    Tendsto (fun i => s i * dist (p i) (q i)) U
      (𝓝 (dist (Cell.transfer cut p) (Cell.transfer cut q))) := by
  have d (a b : Cell M) : dist a b = max (dist a.yes b.yes) (dist a.no b.no) := rfl
  rw [d, h.transfer_yes, h.transfer_yes, h.transfer_no, h.transfer_no]
  refine ((h.tendsto_dist _ _).max (h.tendsto_dist _ _)).congr' ?_
  filter_upwards [h.nonneg] with i hi using (mul_max_of_nonneg _ _ hi).symm

end CutLimit

end OAI.NumberTheory.BSD
