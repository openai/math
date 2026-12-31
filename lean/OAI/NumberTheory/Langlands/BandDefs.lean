module

public import Mathlib.Data.SetLike.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

/-!
# Bands and step profiles in the slope-label plane

Definitions (non-measure layer).

* `IsGrid C f` says the finite cut set `C` captures all jumps.
* `Band G`: set of pairs `(s,g)` (log-slope, label).
* `StepProfile G`: compact step function `x s g : ℝ` nonnegative.

All designed for finite `G`. For entropy interpolation we use `s = -log r` and total
mass (counting, not probability, on the labels). Representatives are right continuous;
this convention removes a.e. qualifiers. An interval is `[a,b)`.

See `OAI.NumberTheory.Langlands.MeasureDefs`, `OAI.NumberTheory.Langlands.StepProfile.FoldDefs` for
mass, cost and folding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Grid of cuts; cells are closed on the left. -/
def IsGrid {α : Type*} (C : Finset ℝ) (f : ℝ → α) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ c ∈ C, c ≤ s ↔ c ≤ t) → f s = f t

/-- Right continuous finite step function, equal to `z` outside a compact set. -/
structure CompactStep {α : Type*} (z : α) (f : ℝ → α) : Prop where
  exists_grid : ∃ C, IsGrid C f
  left : ∃ a, ∀ s < a, f s = z
  right : ∃ b, ∀ s ≥ b, f s = z

namespace CompactStep

variable {α β γ : Type*} {z : α} {w : β} {f : ℝ → α} {g : ℝ → β}

lemma const (z : α) : CompactStep z (fun _ => z) :=
  ⟨⟨∅, fun _ _ _ => rfl⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

lemma map (hf : CompactStep z f) (h : α → β) (hw : h z = w) :
    CompactStep w (fun s => h (f s)) := by
  subst w
  obtain ⟨⟨C, hC⟩, ⟨a, ha⟩, b, hb⟩ := hf
  exact ⟨⟨C, fun _ _ hs => congrArg h (hC hs)⟩,
    ⟨a, fun _ hs => congrArg h (ha _ hs)⟩, ⟨b, fun _ hs => congrArg h (hb _ hs)⟩⟩

lemma map₂ {u : γ} (hf : CompactStep z f) (hg : CompactStep w g)
    (h : α → β → γ) (hu : h z w = u) :
    CompactStep u (fun s => h (f s) (g s)) := by
  obtain ⟨⟨C, hC⟩, ⟨a, ha⟩, b, hb⟩ := hf
  obtain ⟨⟨D, hD⟩, ⟨a', ha'⟩, b', hb'⟩ := hg
  refine ⟨⟨C ∪ D, ?_⟩, ⟨a ⊓ a', fun s hs => ?_⟩, b ⊔ b', fun s hs => ?_⟩
  · intro s t hst
    dsimp only
    rw [hC (fun _ hc => hst _ (Finset.mem_union_left _ hc)),
      hD (fun _ hc => hst _ (Finset.mem_union_right _ hc))]
  · rw [ha s (hs.trans_le inf_le_left), ha' s (hs.trans_le inf_le_right), hu]
  · rw [hb s (le_sup_left.trans hs), hb' s (le_sup_right.trans hs), hu]

lemma shift (hf : CompactStep z f) (t : ℝ) :
    CompactStep z (fun s => f (s - t)) := by
  obtain ⟨⟨C, hC⟩, ⟨a, ha⟩, b, hb⟩ := hf
  refine ⟨⟨C.image (· + t), ?_⟩, ⟨a + t, fun _ hs => ha _ (sub_lt_iff_lt_add.mpr hs)⟩,
    b + t, fun _ hs => hb _ (le_sub_iff_add_le.mpr hs)⟩
  intro u v huv
  apply hC
  intro c hc
  rw [le_sub_iff_add_le, le_sub_iff_add_le]
  exact huv _ (Finset.mem_image_of_mem _ hc)

lemma ico (a b : ℝ) : CompactStep False (fun s => s ∈ Set.Ico a b) := by
  refine ⟨⟨{a,b}, ?_⟩, ⟨a, fun s hs => ?_⟩, b, fun s hs => ?_⟩
  · intro s t h
    simp only [Set.mem_Ico, h a (by simp), ← not_le, h b (by simp)]
  · simp [hs.not_ge]
  · simp [hs.not_gt]

end CompactStep

/-- Compact labelled union of half-open intervals. -/
structure Band (G : Type*) where
  carrier : Set (ℝ × G)
  compactStep' : CompactStep (fun _ => False) (fun s g => (s, g) ∈ carrier)

/-- Nonnegative compact step function in log-slope (first) and labels (second). -/
structure StepProfile (G : Type*) where
  toFun : ℝ → G → ℝ
  compactStep' : CompactStep (fun _ => 0) toFun
  nonneg' : ∀ s g, 0 ≤ toFun s g

variable {G H : Type*}

namespace Band

instance : SetLike (Band G) (ℝ × G) :=
  ⟨carrier, by rintro ⟨⟩ ⟨⟩ h; cases h; rfl⟩

theorem compactStep (J : Band G) :
    CompactStep (fun _ => False) (fun s g => (s, g) ∈ J) := J.compactStep'

@[ext]
theorem ext {J K : Band G} (h : ∀ s g, (s, g) ∈ J ↔ (s, g) ∈ K) : J = K :=
  SetLike.ext fun _ => h _ _

instance : PartialOrder (Band G) := .ofSetLike (Band G) (ℝ × G)

instance : Bot (Band G) :=
  ⟨⟨∅, CompactStep.const (fun _ => False)⟩⟩

instance : Max (Band G) := ⟨fun J K =>
  ⟨(J : Set _) ∪ K, J.compactStep.map₂ K.compactStep (fun f h g => f g ∨ h g) (by simp)⟩⟩

instance : Min (Band G) := ⟨fun J K =>
  ⟨(J : Set _) ∩ K, J.compactStep.map₂ K.compactStep (fun f h g => f g ∧ h g) (by simp)⟩⟩

instance : SDiff (Band G) := ⟨fun J K =>
  ⟨(J : Set _) \ K, J.compactStep.map₂ K.compactStep (fun f h g => f g ∧ ¬h g) (by simp)⟩⟩

instance : GeneralizedBooleanAlgebra (Band G) :=
  SetLike.coe_injective.generalizedBooleanAlgebra _ .rfl .rfl
    (by intros; rfl) (by intros; rfl) rfl (by intros; rfl)

variable (J : Band G)

/-- Single interval, all labels. -/
def Ico (a b : ℝ) : Band G :=
  ⟨{p | p.1 ∈ Set.Ico a b}, (CompactStep.ico a b).map (fun p _ => p) rfl⟩

/-- Restrict to selected labels. -/
def onLabels (S : Set G) : Band G :=
  ⟨{p | p ∈ J ∧ p.2 ∈ S}, J.compactStep.map (fun f g => f g ∧ g ∈ S) (by simp)⟩

/-- Single interval with one label. -/
def one (g : G) (a b : ℝ) : Band G :=
  (Ico a b).onLabels {g}

/-- Relabel by pullback. -/
def comap (e : H → G) : Band H :=
  ⟨{p | (p.1, e p.2) ∈ J}, J.compactStep.map (fun f h => f (e h)) rfl⟩

/-- Send `(s,g)` to `(s+t, e g)`. -/
def shift (t : ℝ) (e : G ≃ H) : Band H :=
  ⟨{p | (p.1 - t, e.symm p.2) ∈ J}, (J.comap e.symm).compactStep.shift t⟩

def fiber (g : G) : Set ℝ := {s | (s, g) ∈ J}

def slopes : Set ℝ := {s | ∃ g, (s, g) ∈ J}

/-- Leftmost slope (0 on the empty band). -/
def left : ℝ := sInf J.slopes

/-- Right endpoint (0 on the empty band). -/
def right : ℝ := sSup J.slopes

def span : ℝ := J.right - J.left

/-- At most `k` intervals per label, measured by number of cuts needed. -/
def PiecesLE (k : ℝ) : Prop :=
  ∀ g, ∃ C, IsGrid C (fun s => (s, g) ∈ J) ∧ (C.card : ℝ) ≤ 2 * k

open Classical in
/-- The profile equal to `max w 0` on `J` and zero off it. -/
def profile (w : ℝ) : StepProfile G where
  toFun s g := if (s, g) ∈ J then max w 0 else 0
  compactStep' := J.compactStep.map (fun f g => if f g then max w 0 else 0) (by simp)
  nonneg' s g := by split <;> simp

end Band

namespace StepProfile

instance : FunLike (StepProfile G) ℝ (G → ℝ) :=
  ⟨toFun, by rintro ⟨⟩ ⟨⟩ h; cases h; rfl⟩

@[ext]
theorem ext {x y : StepProfile G} (h : ∀ s g, x s g = y s g) : x = y :=
  DFunLike.ext _ _ fun s => funext (h s)

variable (x : StepProfile G)

theorem compactStep : CompactStep (fun _ => 0) (⇑x) := x.compactStep'

theorem nonneg (s : ℝ) (g : G) : 0 ≤ x s g := x.nonneg' _ _

def support : Band G :=
  ⟨{p | x p.1 p.2 ≠ 0}, x.compactStep.map (fun f g => f g ≠ 0) (by simp)⟩

def peak : ℝ := ⨆ p : ℝ × G, x p.1 p.2

instance : PartialOrder (StepProfile G) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

instance : Zero (StepProfile G) :=
  ⟨⟨fun _ _ => 0, .const _, fun _ _ => le_rfl⟩⟩

instance : OrderBot (StepProfile G) where
  bot := 0
  bot_le y := y.nonneg

instance : Max (StepProfile G) := ⟨fun x y =>
  ⟨fun s g => max (x s g) (y s g),
    x.compactStep.map₂ y.compactStep (fun f h g => max (f g) (h g)) (by simp),
    fun _ _ => (x.nonneg _ _).trans (le_max_left ..)⟩⟩

instance : Min (StepProfile G) := ⟨fun x y =>
  ⟨fun s g => min (x s g) (y s g),
    x.compactStep.map₂ y.compactStep (fun f h g => min (f g) (h g)) (by simp),
    fun _ _ => le_min (x.nonneg _ _) (y.nonneg _ _)⟩⟩

instance : DistribLattice (StepProfile G) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (by intros; rfl) (by intros; rfl)

instance : Add (StepProfile G) := ⟨fun x y =>
  ⟨fun s g => x s g + y s g,
    x.compactStep.map₂ y.compactStep (fun f h g => f g + h g) (by simp),
    fun _ _ => add_nonneg (x.nonneg _ _) (y.nonneg _ _)⟩⟩

@[simp] theorem zero_apply (s : ℝ) (g : G) : (0 : StepProfile G) s g = 0 := rfl

@[simp] theorem add_apply (y : StepProfile G) (s : ℝ) (g : G) :
    (x + y) s g = x s g + y s g := rfl

instance : AddCommMonoid (StepProfile G) where
  add_assoc := by intros; ext; simp [add_assoc]
  add_comm := by intros; ext; simp [add_comm]
  add_zero := by intros; ext; simp
  zero_add := by intros; ext; simp
  nsmul := nsmulRec

instance : Sub (StepProfile G) := ⟨fun x y =>
  ⟨fun s g => max (x s g - y s g) 0,
    x.compactStep.map₂ y.compactStep (fun f h g => max (f g - h g) 0) (by simp),
    fun _ _ => le_max_right ..⟩⟩

/-- Scale by `max t 0`. -/
def scale (t : ℝ) : StepProfile G :=
  ⟨fun s g => max t 0 * x s g,
    x.compactStep.map (fun f g => max t 0 * f g) (by simp),
    fun _ _ => mul_nonneg (le_max_right ..) (x.nonneg _ _)⟩

open Classical in
/-- Restrict profile to a band. -/
def restrict (J : Band G) : StepProfile G where
  toFun s g := if (s, g) ∈ J then x s g else 0
  compactStep' := J.compactStep.map₂ x.compactStep (fun f h g => if f g then h g else 0) (by simp)
  nonneg' s g := by split; exact x.nonneg _ _; exact le_rfl

/-- Relabel by pullback. -/
def comap (e : H → G) : StepProfile H :=
  ⟨fun s h => x s (e h), x.compactStep.map (fun f h => f (e h)) rfl, fun _ _ => x.nonneg _ _⟩

/-- Send `(s,g)` to `(s+t, e g)`. -/
def shift (t : ℝ) (e : G ≃ H) : StepProfile H :=
  ⟨fun s h => x (s - t) (e.symm h), (x.comap e.symm).compactStep.shift t,
    fun _ _ => x.nonneg _ _⟩

end StepProfile

end OAI.NumberTheory.Langlands
