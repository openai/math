module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot

/-!
# Time-dependent operations

For operations on bounded histories we combine two properties, time
translation equivariance (epoch or batch shifts) and causality on
`K.Past` (respecting agreement there).

`RefTime` sets up comparisons to express these as a single condition.
`Regular` bundles the **three** conditions typically propagated by our
constructions: estimates, respect of these comparisons (agreement), and
analyticity via plots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Which comparisons we make to express time translation equivariance
and causality. Compare to shifted history by `epochs` (positive means
second history read later); use all times or only the macro past according
to `past`. -/
structure RefTime where
  past : Bool
  epochs : ℋ ℤ

namespace RefTime

/-- No shift; full axis. -/
def here : RefTime := ⟨false, 0⟩

/-- No shift; past macro times. -/
def test : RefTime := ⟨true, 0⟩

variable (τ : RefTime) {F : Type} [NormedAddCommGroup F]

/-- Predicate on cylinder times: where to make comparisons. -/
def has (t : ℋ ℝ) : Prop := τ.past = true → K.Past t

/-- Restricted view. -/
def view (d : View K (X 4)) : View K (X 4) := d.restrict fun x => τ.has (x 0)

variable [Epoch]

/-- The offset in cylinder time. -/
def seconds : ℋ ℝ := mark τ.epochs

/-- The offset in coordinates. -/
def offset : ℋ (X 4) := X.cons τ.seconds 0

/-- Offset by an integer number of batches. -/
def Batch : Prop := Ev (B ∣ τ.epochs)

/-- Agreement of spacetime fields for the comparison.
Ignores view weights. -/
def Agrees (d : View K (X 4)) (f g : ℋ (X 4 → F)) : Prop :=
  ∀ x : ℋ (X 4), d.has x → τ.has (x 0) → K.Negl (f x - g (x + τ.offset))

/-- Agreement of epoch streams for the comparison. -/
def Sync (f g : ℋ (ℤ → F)) : Prop :=
  ∀ i : ℋ ℤ, τ.has (mark i) → K.Negl (f i - g (i + τ.epochs))

end RefTime

/-- Unbundled conditions to be propagated through maps in Part V. -/
structure Range (A : Type*) where
  good : (ℋ A) → Prop
  agrees : RefTime → (ℋ A) → (ℋ A) → Prop
  plot : (ℋ (ℝ → A)) → Prop

namespace Range

variable {A D : Type*} (r : Range A)

def prod (q : Range D) : Range (A × D) where
  good x := r.good x.1 ∧ q.good x.2
  agrees τ x y := r.agrees τ x.1 y.1 ∧ q.agrees τ x.2 y.2
  plot f := r.plot (fun t => (f t).1) ∧ q.plot (fun t => (f t).2)

/-- Replace the goodness condition (domain of inputs). -/
def on (p : (ℋ A) → Prop) : Range A := { r with good := p }

variable [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Range for fields with specified Band bound (`y` positive for growth). -/
def band (d : View K (X 4)) (n : ℕ) (x y : ℝ) : Range (X 4 → E) where
  good := d.Band n x y
  agrees τ := τ.Agrees d
  plot := d.Plot .arc

/-- Range for epoch streams (`y` positive for growth). -/
def stream (y : ℝ) : Range (ℤ → E) where
  good f := ∀ i : ℋ ℤ, K.Bd y (f i)
  agrees τ := τ.Sync
  plot f := ∀ i : ℋ ℤ, K.Plot .arc (fun t => f t i)

end Range

variable [Epoch] {A D E : Type*}

/-- An operation obeying the three basic criteria in the regeneration
scheme: estimates, agreement on shifted/past histories, analyticity. -/
structure Regular (r : Range A) (q : Range D) (f : ℋ (A → D)) : Prop where
  good {x : ℋ A} : r.good x → q.good (f x)
  agrees {τ : RefTime} {x y : ℋ A} : τ.Batch → r.good x → r.good y →
    r.agrees τ x y → q.agrees τ (f x) (f y)
  plot {p : ℋ (ℝ → A)} : (∀ t : ℋ ℝ, K.Bd 0 t → r.good (p t)) →
    r.plot p → q.plot (fun t => f (p t))

namespace Regular

variable {r : Range A} {q : Range D} {u : Range E}

theorem id (r : Range A) : Regular r r (fun x => x) :=
  ⟨fun h => h, fun _ _ _ h => h, fun _ h => h⟩

theorem comp {f : ℋ (A → D)} {g : ℋ (D → E)} (hg : Regular q u g) (hf : Regular r q f) :
    Regular r u (fun x => g (f x)) where
  good hx := hg.good (hf.good hx)
  agrees h hx hy ha := hg.agrees h (hf.good hx) (hf.good hy) (hf.agrees h hx hy ha)
  plot hb hp := hg.plot (fun t ht => hf.good (hb t ht)) (hf.plot hb hp)

theorem pair {f : ℋ (A → D)} {g : ℋ (A → E)} (hf : Regular r q f) (hg : Regular r u g) :
    Regular r (q.prod u) (fun x => (f x, g x)) where
  good h := ⟨hf.good h, hg.good h⟩
  agrees h hx hy ha := ⟨hf.agrees h hx hy ha, hg.agrees h hx hy ha⟩
  plot h hp := ⟨hf.plot h hp, hg.plot h hp⟩

theorem fst {f : ℋ (A → D × E)} (h : Regular r (q.prod u) f) :
    Regular r q (fun x => (f x).1) where
  good hx := (h.good hx).1
  agrees hb hx hy ha := (h.agrees hb hx hy ha).1
  plot hb hp := (h.plot hb hp).1

theorem snd {f : ℋ (A → D × E)} (h : Regular r (q.prod u) f) :
    Regular r u (fun x => (f x).2) where
  good hx := (h.good hx).2
  agrees hb hx hy ha := (h.agrees hb hx hy ha).2
  plot hb hp := (h.plot hb hp).2

end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
