module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

/-- A cell: two complementary cuts together specify a projection. -/
@[ext]
structure Cell (L : Type*) [RankLat L] where
  yes : L
  no : L
  inf_eq_bot : yes ⊓ no = ⊥
  sup_eq_top : yes ⊔ no = ⊤

variable {L : Type*} [RankLat L]

namespace Cell

instance : PartialOrder (Cell L) where
  le p q := p.yes ≤ q.yes ∧ q.no ≤ p.no
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  le_antisymm _ _ h k := Cell.ext (h.1.antisymm k.1) (k.2.antisymm h.2)

instance : BoundedOrder (Cell L) where
  bot := ⟨⊥, ⊤, inf_top_eq _, sup_top_eq _⟩
  top := ⟨⊤, ⊥, inf_bot_eq _, sup_bot_eq _⟩
  bot_le _ := ⟨bot_le, le_top⟩
  le_top _ := ⟨le_top, bot_le⟩

instance : Compl (Cell L) where
  compl p := ⟨p.no, p.yes, (inf_comm ..).trans p.inf_eq_bot, (sup_comm ..).trans p.sup_eq_top⟩

@[simp] lemma yes_bot : (⊥ : Cell L).yes = ⊥ := rfl
@[simp] lemma no_bot : (⊥ : Cell L).no = ⊤ := rfl
@[simp] lemma yes_top : (⊤ : Cell L).yes = ⊤ := rfl
@[simp] lemma no_top : (⊤ : Cell L).no = ⊥ := rfl
@[simp] lemma yes_compl (p : Cell L) : pᶜ.yes = p.no := rfl
@[simp] lemma no_compl (p : Cell L) : pᶜ.no = p.yes := rfl

instance : MetricSpace (Cell L) :=
  MetricSpace.induced (fun p : Cell L => (p.yes, p.no)) (fun _ _ h =>
    Cell.ext (congrArg (Prod.fst : L × L → L) h) (congrArg (Prod.snd : L × L → L) h)) inferInstance

/-- Smart constructor using two cuts; bottom if not complementary. -/
def split (u v : L) : Cell L :=
  open scoped Classical in
  if h : u ⊓ v = ⊥ ∧ u ⊔ v = ⊤ then ⟨u,v,h.1,h.2⟩ else ⊥

/-- On commuting cells, joint truth. -/
def meet (p q : Cell L) : Cell L := split (p.yes ⊓ q.yes) (p.no ⊔ q.no)

/-- On commuting cells, disjunction. -/
def join (p q : Cell L) : Cell L := (pᶜ.meet qᶜ)ᶜ

/-- Invariance of a cut under the projection. -/
def Preserves (p : Cell L) (u : L) : Prop :=
  (u ⊓ p.yes) ⊔ (u ⊓ p.no) = u

/-- Compatibility of two cells (symmetric). -/
def Comm (p q : Cell L) : Prop := p.Preserves q.yes ∧ p.Preserves q.no

/-- Predicate on cells preserved by joint labels. -/
structure Closed (P : Cell L → Prop) : Prop where
  top : P ⊤
  compl {p} : P p → P pᶜ
  meet {p q} : p.Comm q → P p → P q → P (p.meet q)
  isClosed : IsClosed {p | P p}

end Cell

/-- Label: a projection-valued measure. -/
structure Label (L : Type*) [RankLat L] (α : Type*) [MeasurableSpace α] where
  /-- Measure in absolute rank units -/
  mass : Measure α
  raw : ∀ (s : Set α), MeasurableSet s → Cell L
  len_raw {s} (hs) : ENNReal.ofReal (len (raw s hs).yes) = mass s
  raw_mono {s t hs ht} : s ⊆ t → raw s hs ≤ raw t ht
  raw_univ : raw univ .univ = ⊤
  raw_compl {s} (hs) : raw sᶜ (MeasurableSet.compl hs) = (raw s hs)ᶜ

namespace Label

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {M : Type*} [RankLat M]

/-- Law in probability units (zero on zero objects). -/
def law (x : Label L α) : Measure α :=
  (x.mass univ)⁻¹ • x.mass

/-- Cell for an event (uses measurable hull). -/
def cell (x : Label L α) (s : Set α) : Cell L :=
  x.raw (toMeasurable x.mass s) (measurableSet_toMeasurable ..)

/-- Event cut (uses measurable hull). -/
def ev (x : Label L α) (s : Set α) : L := (x.cell s).yes

/-- Predicate holding on all cell values. -/
def All (x : Label L α) (P : Cell L → Prop) : Prop := ∀ s, P (x.cell s)

/-- All projections of a label preserve the cut. -/
def Preserves (x : Label L α) (u : L) : Prop :=
  ∀ s, (x.cell s).Preserves u

/-- Commuting labels, i.e. all projections of their events commute. -/
def Comm (x : Label L α) (y : Label L β) : Prop :=
  ∀ s t, (x.cell s).Comm (y.cell t)

/-- Pushforward spec along a cut operation. -/
def Push (x : Label L α) (f : L → M) (y : Label M α) : Prop :=
  ∀ s, MeasurableSet s → y.ev s = f (x.ev s)

@[simp] lemma mass_univ (x : Label L α) : x.mass univ = ENNReal.ofReal (total L) := by
  rw [← x.len_raw .univ, x.raw_univ]; rfl

instance mass_finite (x : Label L α) : IsFiniteMeasure x.mass where
  measure_univ_lt_top := by simp

lemma mass_univ_pos [Nontrivial L] (x : Label L α) : 0 < x.mass univ := by
  simp only [mass_univ, ENNReal.ofReal_pos]
  rw [← len_bot (L := L)]
  exact strictMono_len bot_lt_top

instance law_probability [Nontrivial L] (x : Label L α) : IsProbabilityMeasure x.law where
  measure_univ := ENNReal.inv_mul_cancel (mass_univ_pos x).ne' (measure_ne_top _ _)

instance law_finite (x : Label L α) : IsFiniteMeasure x.law where
  measure_univ_lt_top := by
    simp only [law, Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt (by simp)

open scoped Classical in
/-- Constant label. -/
def const (a : α) : Label L α where
  mass := ENNReal.ofReal (total L) • Measure.dirac a
  raw s _ := if a ∈ s then ⊤ else ⊥
  len_raw {s} hs := by
    by_cases h : a ∈ s <;> simp [Measure.dirac_apply' _ hs, h]
  raw_univ := by simp
  raw_compl {s} hs := by
    by_cases h : a ∈ s <;> simp only [mem_compl_iff, h, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> rfl
  raw_mono {s t _ _} h := by
    by_cases hs : a ∈ s
    · simp [hs, h hs]
    · simp [hs]

instance [Subsingleton L] : Subsingleton (Cell L) where
  allEq _ _ := Cell.ext (Subsingleton.elim ..) (Subsingleton.elim ..)

/-- Label on a zero-rank object. -/
def trivial [Subsingleton L] : Label L α where
  mass := 0
  raw _ _ := ⊥
  len_raw _ := by simp
  raw_mono _ := le_rfl
  raw_univ := Subsingleton.elim ..
  raw_compl _ := Subsingleton.elim ..

lemma nonempty_value [Nontrivial L] (x : Label L α) : Nonempty α :=
  ⟨(nonempty_of_measure_ne_zero (mass_univ_pos x).ne').choose⟩

lemma inhabited_iff :
    Nonempty (Label L α) ↔ (Nontrivial L → Nonempty α) := by
  constructor
  · rintro ⟨x⟩ _; exact nonempty_value x
  · intro h
    rcases subsingleton_or_nontrivial L with _|hL
    · exact ⟨trivial⟩
    obtain ⟨a⟩ := h hL
    exact ⟨const a⟩

open scoped Classical in
def choose (p : Label L α → Prop) (h : Nontrivial L → Nonempty α) : Label L α :=
  if w : ∃ x, p x then w.choose else (inhabited_iff.mpr h).some

lemma choose_spec {p : Label L α → Prop} {h : Nontrivial L → Nonempty α} (w : ∃ x, p x) :
    p (choose p h) := by
  unfold choose; rw [dite_eq_left w]; exact w.choose_spec

/-- Applying a measurable function. -/
def map (x : Label L α) (f : α → β) : Label L β :=
  choose (fun y => ∀ s, MeasurableSet s → y.ev s = x.ev (f ⁻¹' s))
    fun _ => (nonempty_value x).map f

/-- Pair commuting labels. -/
def pair (x : Label L α) (y : Label L β) : Label L (α × β) :=
  choose (fun z => z.map Prod.fst = x ∧ z.map Prod.snd = y)
    fun _ => ⟨(nonempty_value x).some, (nonempty_value y).some⟩

abbrev triple (x : Label L α) (y : Label L β) (z : Label L γ) := (x.pair y).pair z

/-- Joint label for a commuting family. -/
def joint {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (x : ∀ i, Label L (S i)) : Label L (∀ i, S i) :=
  choose (fun y => ∀ i, y.map (fun a => a i) = x i)
    fun _ => ⟨fun i => (nonempty_value (x i)).some⟩

def push' (x : Label L α) (f : L → M) (h : Nontrivial M → Nonempty α) : Label M α :=
  choose (x.Push f) h

/-- Change object via a cut operation. Use `push'` to allow possibly empty `α`. -/
abbrev push [Nonempty α] (x : Label L α) (f : L → M) : Label M α :=
  x.push' f (fun _ => inferInstance)

end Label
end OAI.NumberTheory.BSD
