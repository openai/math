module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

/-!
# Block prices in a directed pricing scene

The finite price rule to be used in the film construction.
The block price at height H is explicitly a probe price on the pair of end labels,
multiplying
* the arrow (color zero, from time 0 to time H),
* the lower end's state with scored label at center,
* the upper end's state translated, with scored label at translated center
  (negate the scores).

See `TariffWorks` for the interface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))


/-- The concrete canvas at this guarding cluster. -/
@[instance_reducible] def canvas : Canvas D where
  data := p.data
  guard := p.records w id
  ok := good
  allows f c := p.size 0 0 f ≤ (c : WithBot ℝ)
  code a := Shrink.{0} (State p.data a)
  unpack _ := (equivShrink _).symm

variable {w}

/-- State with center label scored. -/
def window (X : Panel (p.canvas w)) : Probe p.data X.space.abc :=
  X.state.val * p.score (0,0) id X.score

/-- As `window`, reversing scores. -/
def window' (X : Panel (p.canvas w)) : Probe p.data X.space.abc :=
  X.state.val * p.score (0,0) id (-X.score)

/-- Block as probe on lower and upper labels. -/
def bill (H : ℝ) (b : Block (p.canvas w)) :
    Probe p.data (b.lower.space.abc × b.upper.space.abc) :=
  p.arrow (.leaf b.lower.space.port 0 0) (.leaf b.upper.space.port H 0)
      (fun l => b.matrix l.1 l.2) *
    (p.window b.lower).pull Prod.fst * (p.vert H (p.window' b.upper)).pull Prod.snd

variable (w)

open Classical in
/-- Guarding sites at both ends. -/
def guards (H : ℝ) : Finset (Book N) := w ∪ w.image (higher H)

@[instance_reducible] def tariff : Tariff D where
  K := p.canvas w
  p H b := (p.bill H b).price
  w H := p.width (guards w H)
  toll n := p.width w * Real.log n

/-- Besides the book law we use basic compatibility with binary biproducts. -/
structure ForTariff : Prop where
  center : (0,0) ∈ w
  rays : Nontrivial N
  book : p.BookLaw good
  bip_good {X Y} : good X → good Y → good (bip X Y)
  inl {X Y} (hx : good X) (hy : good Y) : p.size 0 0 (bip.inl : Mor X (bip X Y)) ≤ 0
  inr {X Y} (hx : good X) (hy : good Y) : p.size 0 0 (bip.inr : Mor Y (bip X Y)) ≤ 0
  fst {X Y} (hx : good X) (hy : good Y) : p.size 0 0 (bip.fst : Mor (bip X Y) X) ≤ 0
  snd {X Y} (hx : good X) (hy : good Y) : p.size 0 0 (bip.snd : Mor (bip X Y) Y) ≤ 0

/-- Interface: finite chart rules in any such scene. -/
def TariffWorks : Prop :=
  ∀ {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
    {p : Scene D (RayStar N) good} {w : Finset (Book N)},
    p.ForTariff w → (p.tariff w).Lawful

variable {w}

theorem bill_zero (H : ℝ) (X Y : Panel (p.canvas w)) :
    p.bill H ⟨X,Y,0⟩ = ⊥ := by
  unfold bill
  change p.arrow (.leaf _ 0 0) (.leaf _ H 0)
    (0 : X.space.abc × Y.space.abc → Mor X.space.port Y.space.port) * _ * _ = _
  simp

theorem window_shift (X : Panel (p.canvas w)) (t) :
    p.window (X.shift t) = (p.window X).shift t := by
  unfold window
  rw [← Probe.mul_shift, ← p.score_shift]
  rfl

theorem window'_shift (X : Panel (p.canvas w)) (t : ℝ) :
    p.window' (X.shift t) = (p.window' X).shift ↑(-t) := by
  unfold window'
  rw [← Probe.mul_shift, ← p.score_shift]
  have e : -(X.shift t).score = (fun i => (-X.score) i + -t) :=
    funext fun i => neg_add ..
  rw [e]
  rfl

theorem window_blank (S : Space D) :
    p.window (.blank (p.canvas w) S) = (p.record (0,0) id).val := by
  rw [window, Panel.blank, Panel.state_of, State.val_bot]
  exact one_mul _

theorem window'_blank (S : Space D) :
    p.window' (.blank (p.canvas w) S) = (p.record (0,0) id).val := by
  rw [window', Panel.blank, Panel.state_of, State.val_bot,
      show -(Panel.of (p.canvas w) S 0 ⊥).score = 0 from neg_zero]
  exact one_mul _

theorem bill_shift_lower (H : ℝ) (X Y : Panel (p.canvas w)) (m) (t) :
    p.bill H ⟨X.shift t,Y,m⟩ = (p.bill H ⟨X,Y,m⟩).shift t := by
  simp only [bill, window_shift, Probe.pull_shift, Probe.mul_shift, Probe.shift_mul]
  rfl

theorem bill_shift_upper (H : ℝ) (X Y : Panel (p.canvas w)) (m) (t : ℝ) :
    p.bill H ⟨X,Y.shift t,m⟩ = (p.bill H ⟨X,Y,m⟩).shift ↑(-t) := by
  simp only [bill, window'_shift, vert_shift, Probe.pull_shift, Probe.mul_shift]
  rfl

variable {L : Type} [Finite L]

theorem mosaic_record {x : Book N} (hx : x ∈ w) {I : Type} [Finite I] (f : L → I) :
    Mosaic (p.canvas w).guard (p.record x f) := by
  change Mosaic (p.records w id) _
  apply Mosaic.mono _ (p.record_mem hx id)
  intro M _ t l r
  rw [pull_record, pull_record, pull_record, pull_record, ← record_prod, ← record_prod]
  apply p.record_le
  simp only [Prod.mk.injEq, id_eq]
  rintro i j ⟨⟨h1,h2⟩,h3⟩
  rw [h1]
  split <;> assumption

theorem mosaic_records {u : Finset (Book N)} (hu : u ⊆ w) {I : Type} [Finite I]
    (f : L → I) :
    Mosaic (p.canvas w).guard (p.records u f) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [records_empty]; exact Mosaic.bot
  | insert x u _ ih =>
    rw [records_insert]
    obtain ⟨hx, hu⟩ := Finset.insert_subset_iff.mp hu
    exact (p.mosaic_record hx f).sup (ih hu)

theorem mosaic_guard (w) :
    Mosaic (p.canvas w).guard (p.canvas w).guard := p.mosaic_records (by rfl) id

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
