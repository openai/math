module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Circuit
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Readings
public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import OAI.Probability.Langlands.Cov.ResponseAPI

/-!
# Ray saturation and dummy tests on calibrated charts

An interface between

* physical word readings and their thermal interaction observed locally, and
* the lever argument on a finite-dimensional Hermitian chart.

This is a common language for the three calibration arguments and SR activation.
See SW C1–2 and SR §§10,30. We use positive (reward) sign for interactions
`j`; thus apply the response theorem to `-j`. On a chart the observation
is normalized to zero at identity, and divided by word rate (squared speed of
heating one word). Define "hot/cold incidence" *directly* by saturation of `j`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter _root_.Matrix Probability.Langlands.Cov EN

variable {I κ m n : Type}

/-- Family of thermal probes. -/
abbrev Probes (L : I → Lab finiteKit) := ∀ i, Tone (L i)

/-- Thermal observation on a covariance chart. -/
abbrev Reward (L : I → Lab finiteKit) (m : Type) :=
  Probes L → Point m → ℝ

/-- Register of `m` words. Definitionally the same label as
`Lab.fpi (fun _ : m ↦ Lab.ofFinite R)`. -/
abbrev reg (m R : Type) [Finite m] [Finite R] [Nonempty R] : Lab finiteKit :=
  Lab.ofFinite (m → R)

variable (q : Filter I) (G : I → Geo finiteKit) (r : ℝ) {L : I → Lab finiteKit}

/-- Admissible probes of bounded temperature and bounded thermal norm. -/
structure Moderate (t : Probes L) : Prop where
  good : ∀ᶠ i in q, Tone.Good (t i)
  temp : ∃ c : ℝ, ∀ᶠ i in q, ∀ x y, |t i x y| ≤ c
  bdd : ∃ c : ℝ, ∀ᶠ i in q, dist (Tone.state (G i) (t i)) 0 ≤ c

/-- Compatibility of word rate. -/
structure WordRate (W : I → Type) [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] : Prop where
  pos : 0 < r
  eq : ∀ᶠ i in q, (G i).rate (Lab.ofFinite (W i)) = r

/-- Analytic axioms on observations; only needed on moderate probes. -/
structure JLaw [Fintype m] [DecidableEq m] (j : Reward L m) : Prop where
  zero : j 0 = 0
  origin {t} : Moderate q G t → j t 1 = 0
  lip {t u} {c : ℝ} : Moderate q G t → Moderate q G u →
    (∀ᶠ i in q, dist (Tone.state (G i) (t i)) (Tone.state (G i) (u i)) ≤ Real.sqrt r * c) →
    Lip c (j t - j u)
  concave {t} : Moderate q G t → ∀ x y, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (1-s) * j t x + s * j t y ≤ j t (line x y s)

/-! ## Marker coordinates -/

/-- Marker coordinates on a possibly larger register. On activated charts
the readings may include functions of the hidden coordinates. -/
@[ext]
structure Port (A m R : Type) [AddCommGroup R] where
  read : A → (m → R)
  shift : A → (m → R) → A
  shift_zero (x) : shift x 0 = x
  shift_add (x u v) : shift x (u+v) = shift (shift x u) v
  read_shift (x u) : read (shift x u) = read x + u

section
variable {A B R : Type} [AddCommGroup R]

def Port.std : Port (m → R) m R where
  read := id
  shift := (· + ·)
  shift_zero := add_zero
  shift_add _ _ _ := (add_assoc ..).symm
  read_shift _ _ := rfl

def Port.pull (p : Port A m R) (e : B ≃ A) : Port B m R where
  read x := p.read (e x)
  shift x u := e.symm (p.shift (e x) u)
  shift_zero x := by rw [p.shift_zero, e.symm_apply_apply]
  shift_add x u v := by rw [p.shift_add, e.apply_symm_apply]
  read_shift x u := by rw [e.apply_symm_apply, p.read_shift]

def Port.right : Port (A × (m → R)) m R where
  read x := x.2
  shift x u := (x.1, x.2 + u)
  shift_zero x := by simp
  shift_add x u v := by simp [add_assoc]
  read_shift x u := rfl

def Port.prod (p : Port A m R) (p' : Port B n R) : Port (A × B) (m ⊕ n) R where
  read x := Sum.elim (p.read x.1) (p'.read x.2)
  shift x u := (p.shift x.1 (u ∘ Sum.inl), p'.shift x.2 (u ∘ Sum.inr))
  shift_zero _ := Prod.ext (p.shift_zero _) (p'.shift_zero _)
  shift_add _ _ _ := Prod.ext (p.shift_add ..) (p'.shift_add ..)
  read_shift _ _ := by rw [p.read_shift, p'.read_shift]; funext i; cases i <;> rfl

end

abbrev Ports (L : I → Lab finiteKit) (m : Type) (W : I → Type)
    [∀ i, AddCommGroup (W i)] :=
  ∀ i, Port (L i) m (W i)

/-! ### Hot and cold probes -/

section
variable {A : Lab finiteKit} {R : Type} [CommRing R]

/-- Heat the row `B` by temperature `a` (normally nonnegative). -/
def heat [Fintype m] (p : Port A m R) (B : Matrix n m R) (a : ℝ) : Tone A :=
  Tone.single (fun x ↦ B *ᵥ p.read x) a

open scoped Classical in
/-- Cool along the column `B` by temperature `a` (normally nonnegative).
Depends only on `p.shift`. -/
def cool [Fintype n] (p : Port A m R) (B : Matrix m n R) (a : ℝ) : Tone A :=
  fun x y ↦ if x ≠ y ∧ ∃ v, y = p.shift x (B *ᵥ v) then -a else 0

/-- Probes in the lever theorem have this property. -/
structure Tempered {R' : Type} [AddCommGroup R'] (p : Port A m R') (d : ℝ)
    (t : Tone A) : Prop where
  bounds (x y) : t x y ∈ Set.Icc 0 d
  shift (x y v) : t (p.shift x v) (p.shift y v) = t x y

end

/-! ## Saturation -/

variable {W : I → Type} [∀ i, CommRing (W i)]

section
variable [Fintype m] [DecidableEq m] [Fintype n]

/-- Hot incidence of a row by reward saturation. Normally used with
full row rank in both languages. -/
def SatHot (j : Reward L m) (p : Ports L m W)
    (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → HotBound (-j (fun i ↦ heat (p i) (A i) a)) a M

/-- Cold incidence of a column by reward saturation. Normally used with
full column rank in both languages. -/
def SatCold (j : Reward L m) (p : Ports L m W)
    (A : ∀ i, Matrix m n (W i)) (M : Matrix m n ℂ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ColdBound (-j (fun i ↦ cool (p i) (A i) a)) (-a) M

end

/-- Product probes on an identified label. -/
def pair {L L' L'' : I → Lab finiteKit}
    (e : ∀ i, (L'' i) ≃ L i × L' i) (t : Probes L) (u : Probes L') : Probes L'' :=
  fun i ↦ Tone.pull (e i) (Tone.product (t i) (u i))

/-! ## Calibrating a family of stacks -/

variable [∀ i, Finite (W i)] {E : κ → Type}

abbrev Words (W : I → Type) [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (m : Type) [Finite m] : I → Lab finiteKit := fun i ↦ reg m (W i)

/-- Observations for all passive marker stacks by themselves. -/
structure Album (W : I → Type) [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (E : κ → Type) where
  j : ∀ {m : Type} [Fintype m] [DecidableEq m], Stack E m → Reward (Words W m) m

def reindexProbes [Finite m] [Finite n] (e : m ≃ n)
    (t : Probes (Words W m)) : Probes (Words W n) :=
  fun i x y ↦ t i (x ∘ e) (y ∘ e)

def sumProbes [Finite m] [Finite n] (t : Probes (Words W m)) (u : Probes (Words W n)) :
    Probes (Words W (m ⊕ n)) :=
  pair (fun _ ↦ Equiv.sumArrowEquivProdArrow ..) t u

/-- Analytic axioms on observations on passive stacks. -/
structure Album.Sound (B : Album W E) : Prop where
  law {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) : JLaw q G r (B.j S)
  full {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) (a : ℝ) (x) :
    B.j S (fun _ ↦ Tone.full _ a) x = -a * logVol x
  perm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Stack E m) (e : m ≃ n) {t} (ht : Moderate q G t) (x : Point m) :
    B.j (S.reindex e) (reindexProbes e t) (x.reindex e) = B.j S t x
  prod {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Stack E m) (T : Stack E n) {t} (ht : Moderate q G t) (a : ℝ)
    (x : Point m) (y : Point n) :
    B.j (S.sum T) (sumProbes t (fun _ ↦ Tone.full _ a)) (x.prod y) =
      B.j S t x - a * logVol y

/-- A hot graph. Enough to verify on generating wires. -/
def Album.Wire (B : Album W E) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Stack E m) (T : Stack E n)
    (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop :=
  SatHot (B.j (S.sum T)) (fun _ ↦ Port.std) (fun i ↦ graph (A i)) (graph M)

variable {q}

/-- An album fulfills a circuit if it witnesses saturation for
all full-rank circuit readings. -/
structure Album.Fulfills (B : Album W E) (C : Circuit q W E) : Prop where
  hot {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {S : Stack E m} {T : Stack E n} {A M} :
    C S T A M → (∀ᶠ i in q, On (A i)) → On M →
    SatHot (B.j S) (fun _ ↦ Port.std) A M
  cold {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {S : Stack E m} {T : Stack E n} {A M} :
    C T S A M → (∀ᶠ i in q, Into (A i)) → Into M →
    SatCold (B.j S) (fun _ ↦ Port.std) A M

/-! ## Lever with hidden labels -/

variable [Fintype m] [Fintype n] {L' : I → Lab finiteKit}

def Ports.extend (p : Ports L m W) (e : ∀ i, L' i ≃ L i × (n → W i)) :
    Ports L' (m ⊕ n) W :=
  fun i ↦ ((p i).prod Port.std).pull (e i)

def extendProbe (e : ∀ i, L' i ≃ L i × (n → W i)) (t : Probes L) (a : ℝ) : Probes L' :=
  pair (L' := Words W n) e t (fun _ ↦ Tone.full _ a)

variable [DecidableEq m] [DecidableEq n]

/-- Attaching dummies. We can probe on the extended chart using circuit
graphs from the markers to the dummies (or vice versa). -/
structure Dock (C : Circuit q W E) (S : Stack E m) (j : Reward L m) (p : Ports L m W)
    (T : Stack E n) (e : ∀ i, L' i ≃ L i × (n → W i))
    (j' : Reward L' (m ⊕ n)) : Prop where
  law : JLaw q G r j'
  split {t} : Moderate q G t → ∀ a (x : Point m) (y : Point n),
    j' (extendProbe e t a) (x.prod y) = j t x - a * logVol y
  hot {A M} : C S T A M →
    SatHot j' (Ports.extend p e) (fun i ↦ fromCols (A i) 1) (fromCols M 1)
  cold {A M} : C T S A M →
    SatCold j' (Ports.extend p e) (fun i ↦ fromRows (A i) 1) (fromRows M 1)

/-- Analytic chart admitting two successive dummy extensions (as needed
in the proof of the response bounds). -/
structure Dockable (C : Circuit q W E) (S : Stack E m) (j : Reward L m)
    (p : Ports L m W) : Prop where
  law : JLaw q G r j
  dock {n : Type} [Fintype n] [DecidableEq n] (T : Stack E n) :
    ∃ (L' : I → Lab finiteKit) (e : ∀ i, L' i ≃ L i × (n → W i)), ∃ j',
      Dock G r C S j p T e j' ∧
      ∀ {n' : Type} [Fintype n'] [DecidableEq n'] (T' : Stack E n'),
        ∃ (L'' : I → Lab finiteKit) (e' : ∀ i, L'' i ≃ L' i × (n' → W i)), ∃ j'',
          Dock G r C (S.sum T) j' (Ports.extend p e) T' e' j''

end OAI.NumberTheory.Langlands.BlochKato.Cal
