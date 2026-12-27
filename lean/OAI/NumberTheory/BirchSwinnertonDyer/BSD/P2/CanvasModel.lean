module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair

/-!
# The categorical section model

Definitions of the ordinary tapes and marker scores at a fixed level.
Use for valid markers, pencils and profiles as in the lemmas to follow.
We use a fallback convention if level formulas would not define
bounded real scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Count

variable {L : Type*} [CompleteLattice L]

def Regular (g : ℝ → L) : Prop :=
  ∃ f : Score L, f.Bounded ∧ f.level = g

open Classical in
def regularize (g : ℝ → L) : Score L :=
  if h : Regular g then h.choose else 0

theorem regularize_bounded (g : ℝ → L) : (regularize g).Bounded := by
  unfold regularize
  split
  · rename_i h; exact h.choose_spec.1
  · exact .zero

theorem Regular.level {g : ℝ → L} (h : Regular g) :
    (regularize g).level = g := by
  rw [regularize, _root_.dite_eq_left h]; exact h.choose_spec.2

variable {σ : Scale} (c : Coords σ) (F : Level) (p d : Pole)

/-- Room at q viewed as a cut at p. Use when q ≤ p. -/
def roomCut (q : Pole) : Subobject (room c F p) :=
  imageSubobject (roomIncl c F q p)

open Classical in
/-- Score of a place marker. -/
def pinScore : Score (Subobject (room c F p)) :=
  if d.IsPin ∧ 0 < d then
    regularize (fun t => roomCut c F p (p - t⁺ • d))
  else 0

theorem pinScore_bounded : (pinScore c F p d).Bounded := by
  unfold pinScore
  split
  · exact regularize_bounded _
  · exact .zero

end Count

namespace Canvas

variable (C : Canvas) {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : ι → Pencil) (a : ι → ℚ) (p : Pole)

abbrev obj : CountCat (C.scale ι) := room (C.coords P a) C.F p

theorem len_obj : len (C.obj P a p) = volume a⁺ / C.c * p.width⁺ := by
  rw [len_room, volume_coords]
  have h : (C.F.degree : ℝ) ≠ 0 := by exact_mod_cast C.F.degree_pos.ne'
  rw [mul_comm (C.F.degree : ℝ), ← div_div, div_mul_cancel₀ _ h]

/-- Literal read. -/
abbrev read (I : Index) (x : Lists I (Box P a)) : (C.obj P a p).Test I :=
  roomRead (C.coords P a) C.F p I x

variable (i : ι) (b : (P i).Point)

/-- Test prescription for a cut via literal vanishing on differences. -/
def JetTest (m : ℕ → ℕ) (U : Subobject (C.obj P a p)) : Prop :=
  ∀ (I : Index) (x : Lists I (Box P a)), BB (C.scale ι) C.F p x →
    (In (C.read P a p I x) U ↔
      ∀ᶠ r in pairs (C.scale ι) I, Vanish P (degrees P a r.n) i b (m r.n) (delta x r))

open Classical in
def jetCut (m : ℕ → ℕ) : Subobject (C.obj P a p) :=
  if h : ∃ U, C.JetTest P a p i b m U then h.choose else ⊥

def jetScore : Score (Subobject (C.obj P a p)) :=
  regularize fun t => C.jetCut P a p i b (rows t)

theorem jetScore_bounded : (C.jetScore P a p i b).Bounded := regularize_bounded _

/-- Ordinary marker score. -/
def mark : Marker P → Score (Subobject (C.obj P a p))
  | .pin d => pinScore (C.coords P a) C.F p d
  | .jet i b => C.jetScore P a p i b

theorem mark_bounded (m : Marker P) : (C.mark P a p m).Bounded := by
  cases m with
  | pin => exact pinScore_bounded ..
  | jet => exact jetScore_bounded ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
