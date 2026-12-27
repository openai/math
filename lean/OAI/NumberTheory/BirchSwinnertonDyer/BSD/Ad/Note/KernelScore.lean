module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit

/-!
# Kernel matrices: scalar-analytic interface

Definitions and scalar analytic interface (`Score`) for meromorphic kernel matrices on
surfaces with holes. Entirely scalar (no B). Graph matrix used through
finite bands. Existence by meromorphic interpolation & estimates. The
proofs using these matrices only need the abstraction here.

Reading guide:

* Graph = infinite coefficient matrix at hole centers. `Pane` = exterior
  evaluator, one function per input pole mode; collar expansion recovering
  graph columns to exponential accuracy. Graphs portable through hole
  insertion form our main family of cost tests.
* `Instrument`: query packets and echo pole columns for the interpolation
  construction. `Transposes`: turns pole data into query values up to a
  controlled diagonal.
* `Pairs`: exponential-accuracy compressed submatrix for the tangent test.
* `Postal`, `Tracks`: finitely many multiplication/reading matrices for
  meromorphic transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note
open RS Set Filter
open scoped Topology Classical

variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type}

/-- Entrywise bound on a scalar array, function notation. -/
def Sotto {T S : Type} (b : ℝ) (a : T → S → ℂ) : Prop :=
  ∀ i j, ‖a i j‖ ≤ b

/-- Graph coefficient matrix. Output hole, output exponent,
input hole, input mode `m` of exponent `-(m+1)`. -/
abbrev Graph (ι : Type) := ι → ℕ → ι → ℕ → ℂ

def minus (m : ℕ) : ℤ := -(m : ℤ) - 1

/-- Truncated evaluation for a single input. -/
def lar (g : Graph ι) (i : ι) (M : ℕ) (w : ℂ) (j : ι) (m : ℕ) : ℂ :=
  (if i = j then w ^ minus m else 0) + ∑ n : Fin M, w ^ n.1 * g i n j m

/-- An exterior evaluator for a graph. -/
structure Pane (H : Config X ι) (g : Graph ι) where
  /-- Column: value per unit input at one hole and negative mode. -/
  val : X → ι → ℕ → ℂ
  /-- Reading into normalized collar coordinates (multiply actual by this). -/
  read : ι → ℂ → ℂ
  domain : Set X
  neighborhood : H.outside ⊆ interior domain
  hol (j m) : HolOn (fun z => val z j m) domain
  bounded : ∃ C : ℝ, ∀ i n j m, ‖g i n j m‖ ≤ C
  crude : ∃ C : ℝ, ∀ z ∈ domain, ∀ j m, ‖val z j m‖ ≤ C * Real.exp (C * m)
  collar : ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ i (w : ℂ),
    ‖w‖ ∈ Icc (Real.exp (-α)) (Real.exp α) →
    ‖read i w‖ ≤ C ∧ 1 ≤ C * ‖read i w‖ ∧
    ∀ M j m, ‖read i w * val ((H.hole i).map w) j m - lar g i M w j m‖ ≤
      C * Real.exp (-α * M)

/-- Candidate family of graphs on this surface (no finiteness hypotheses
needed yet). -/
abbrev Family (X : Type) [MetricSpace X] [Surface X] :=
  {κ : Type} → Config X κ → Graph κ → Prop

/-- Closed under insertions, with evaluators available. -/
structure Touring (P : Family X) : Prop where
  pane {κ} [Fintype κ] [Nonempty κ] {H : Config X κ} {g} :
    P H g → Nonempty (Pane H g)
  extend {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
      (H : Config X κ) (e : ι ↪ κ) {g} :
    P (H.reindex e) g → ∃ G, P H G ∧ ∀ i n j m, G (e i) n (e j) m = g i n j m

/-- Graph in some touring family. -/
def Portable (H : Config X ι) (g : Graph ι) : Prop :=
  ∃ P : Family X, Touring P ∧ P H g

lemma Portable.pane [Fintype ι] [Nonempty ι] {H : Config X ι} {g} (h : Portable H g) :
    Nonempty (Pane H g) := by
  obtain ⟨_, hp, h⟩ := h
  exact hp.pane h

lemma Portable.extend {κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (H : Config X κ) (e : ι ↪ κ) {g} (h : Portable (H.reindex e) g) :
    ∃ G, Portable H G ∧ ∀ i n j m, G (e i) n (e j) m = g i n j m := by
  obtain ⟨P, hp, h⟩ := h
  obtain ⟨G, hG, he⟩ := hp.extend H e h
  exact ⟨G, ⟨P, hp, hG⟩, he⟩

/-- Small deformations through nearby points. -/
def Slides (H : Config X ι) : Prop :=
  ∃ C : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ H.outside, ∀ y, dist z y < r →
    ∃ φ, HolOn φ H.outside ∧ φ z = y ∧ ∀ x ∈ H.outside, dist x (φ x) ≤ C * dist z y

section Play

abbrev Band (L M : ℕ) := Fin L ⊕ Fin M

variable {N p : ℕ} {H : Config X ι} {g : Graph ι}

/-- In transposition we move from band (N, 2N) to band (2N, N),
by a local mixer at each hole. -/
abbrev Mixer (ι : Type) (N : ℕ) :=
  ι → Band (2*N) N → Band N (2*N) → ℂ

def runs (a : Mixer ι N) (b : ι → Band N (2*N) → ℂ) : ι → Band (2*N) N → ℂ :=
  fun i k => ∑ l, a i k l * b i l

def modeColumn (g : Graph ι) (j : ι) (m : Fin N) (i : ι) : Band N (2*N) → ℂ
  | .inl k => if i = j ∧ k = m then 1 else 0
  | .inr n => g i n j m

def echoColumn (e : Fin p → ι → ℕ → ℂ) (u : Fin p) (i : ι) : Band N (2*N) → ℂ
  | .inl _ => 0
  | .inr n => e u i n

/-- In the target band: nonnegative modes correctly reproduced and query values
recovered. -/
def Reads [Fintype ι] (P : Pane H g) (y : Fin p → X)
    (x : ι → Band (2*N) N → ℂ) (v : Fin p → ℂ) : Prop :=
  (∀ i n, x i (.inr n) =
    ∑ j, ∑ m : Fin (2*N), g i n j m * x j (.inl m)) ∧
  ∀ t, v t = ∑ j, ∑ m : Fin (2*N), P.val (y t) j m * x j (.inl m)

/-- The key transposition certificate. Source test columns are unit pole
inputs at negative modes, or at query points respectively. Local mixers put
the columns back into the evaluator graph and recover exactly the query-pole
coordinates up to a controlled diagonal factor. -/
def Transposes [Fintype ι] (P : Pane H g) (N : ℕ)
    (y : Fin p → X) (e : Fin p → ι → ℕ → ℂ) (B : ℝ) : Prop :=
  ∃ a : Mixer ι N, (∀ i, Sotto B (a i)) ∧
    (∀ j (m : Fin N), Reads P y (runs a (modeColumn g j m)) 0) ∧
    (∀ u, ∃ d : ℂ, ‖d‖ ≤ B ∧ 1 ≤ B * ‖d‖ ∧
      Reads P y (runs a (echoColumn e u)) (fun t => if t = u then d else 0))

/-- Analytic queries with small displacement and column-wise echoes, regular
also when queries collide. One such instrument per member of a *finite*
portfolio, so that at each point some instrument can transpose. Only the
own echoes of the chosen instrument have to recover there. -/
structure Instrument (P : Pane H g) (α ε : ℝ) where
  ask : (p : ℕ) → X → Fin p → X
  echo : (p : ℕ) → X → Fin p → ι → ℕ → ℂ
  hol (p : ℕ) (u) : HolOn (fun x => ask p x u) H.outside
  hol_echo (p : ℕ) (u i n) : HolOn (fun x => echo p x u i n) H.outside
  near (p : ℕ) : ∀ x ∈ H.outside, ∀ u, ask p x u ∈ P.domain ∧ dist x (ask p x u) ≤ ε
  crude : ∃ C : ℝ, ∀ p, ∀ x ∈ H.outside, ∀ u i n, ‖echo p x u i n‖ ≤ C * Real.exp (C * n)
  /-- At a boundary the echo column factors through that hole's input and
  output sectors with cheap mixers, up to exponential tail. -/
  edge : ∃ C : ℝ, ∀ p u j, ∀ x ∈ (H.hole j).edge, ∀ N : ℕ,
    ∃ a : Fin N → ℂ, ∃ b : Fin (2*N) → ℂ,
      (∀ m, ‖a m‖ ≤ C * Real.exp (ε * (2*N))) ∧
      (∀ n, ‖b n‖ ≤ C * Real.exp (ε * (2*N))) ∧
      ∀ i, ∀ n : Fin (2*N), ‖echo p x u i n - ((∑ m : Fin N, g i n j m * a m) +
        if i = j then b n else 0)‖ ≤ C * Real.exp (-α * N)

def Plays [Fintype ι] (P : Pane H g) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ k : ℕ,
    ∃ I : Fin k → Instrument P α ε,
    ∀ p N : ℕ, 0 < p → C * p < N → ∀ x ∈ H.outside, ∃ j,
      Transposes P N ((I j).ask p x) ((I j).echo p x) (Real.exp (C * p))

end Play

section Pair

variable {S : Type}

def through {L M : ℕ} (a : Fin L → ℂ) (g : Graph ι) (i j : ι) (b : Fin M → ℂ) : ℂ :=
  ∑ n, a n * (∑ m : Fin M, g i n.val j m * b m)

/-- Local submatrix compressed through the graph, reading an approximate
identity between paired holes. The cost of local mixers grows exponentially
(rate h); error decays exponentially in the input index. -/
def Pairs (g : Graph ι) (src tgt : S → ι) (h : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ a b : S → Fin N → Fin (2*N) → ℂ,
    (∀ i n k, ‖a i n k‖ ≤ C * Real.exp (h * n.val)) ∧
    (∀ j m k, ‖b j m k‖ ≤ C * Real.exp (h * m.val)) ∧
    ∀ i n j m,
      ‖through (a i n) g (tgt i) (src j) (b j m) -
        (if i = j ∧ n = m then 1 else 0)‖ ≤ C * Real.exp (-(m.val : ℝ))

end Pair

section Post

variable {S : Type}

abbrev Sorter (S : Type) (M : ℕ) := S → S → Fin M → Fin M → ℂ

/-- Single-column multiplication with local data. -/
def sorted {M : ℕ} (a : Sorter S M) (u : S) (v : S → Fin M → ℂ) :
    S × Fin M → ℂ :=
  fun im => ∑ k, a im.1 u im.2 k * v im.1 k

def Separates [Fintype S] {M : ℕ} (b : Sorter S M) (C : ℝ) : Prop :=
  ∃ r : Sorter S M, (∀ t i, Sotto C (r t i)) ∧
    ∀ t n u k, (∑ i, ∑ m, r t i n m * b i u m k) =
      if t = u ∧ n = k then 1 else 0

abbrev Link (S : Type) (L M : ℕ) := S → Fin M → S → Fin L → ℂ

def delivered [Fintype S] {L M : ℕ} (f : Link S L M) (x : S × Fin L → ℂ) :
    S × Fin M → ℂ :=
  fun im => ∑ j, ∑ n, f im.1 im.2 j n * x (j,n)

/-- A link transports meromorphic letters, after local multiplication by
label columns, up to a low-dimensional error space. Target columns admit
joint decoding. -/
def Postal [Fintype S] {L M : ℕ} (H : Config X (S ⊕ S)) (d : X → ℕ) (δ : S ⊕ S → ℂ)
    (f : Link S L M) (C : ℝ) : Prop :=
  ∃ a : Sorter S L, ∃ b : Sorter S M,
    (∀ j u, Sotto C (a j u)) ∧
    (∀ i u, Sotto C (b i u)) ∧
    Separates b C ∧
    ∃ W : Submodule ℂ (S × Fin M → ℂ), Module.finrank ℂ W ≤ C ∧
      ∀ x y, Letter H d δ x y → ∀ u,
        sorted b u y - delivered f (sorted a u x) ∈ W

/-- Link entries obtainable from a fixed-center graph, up to small error, via
local output and input mixers of bounded entries. -/
def Tracks {L M : ℕ} (g : Graph (S ⊕ S)) (N : ℕ) (f : Link S L M) (B err : ℝ) : Prop :=
  ∃ r : S → Fin M → Fin N → ℂ, ∃ s : S → Fin L → Fin N → ℂ,
    (∀ i, Sotto B (r i)) ∧
    (∀ j, Sotto B (s j)) ∧
    ∀ i n j m, ‖f i n j m - through (r i n) g (.inr i) (.inl j) (s j m)‖ ≤ err

/-- Postal service nearby zero center-shift, uniform in lengths. The longer
through-graph cutoff can be taken arbitrarily large; the mixer growth rate
tends to zero. -/
def Service [Fintype S] (H : Config X (S ⊕ S)) (g : Graph (S ⊕ S)) (d : X → ℕ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∃ w : (S ⊕ S → ℂ) → ℝ,
    Tendsto w (𝓝 0) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝 0, ∀ L M N : ℕ, C * ((L:ℝ) + M) < N →
      ∃ f : Link S L M, Postal H d δ f C ∧
        Tracks g N f (C * Real.exp (w δ * N)) (C * Real.exp (-α * N))

end Post

/-- Purely scalar analytic input package. -/
structure Score : Prop where
  slides {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Fintype ι] [Nonempty ι] (H : Config X ι) : Slides H
  plays {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Fintype ι] [Nonempty ι] (H : Config X ι) :
    ∃ g, Portable H g ∧ ∃ P : Pane H g, Plays P
  pairs : ∃ R : ℝ, 4 ≤ R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Fintype S] [Nonempty S] (H : Config X (S ⊕ S)) (r : ℝ), Twins R r H →
    (∃ g, Portable H g ∧ Pairs g Sum.inl Sum.inr (C * (1 - Real.log r))) ∧
    (∃ g, Portable H g ∧ Pairs g Sum.inr Sum.inl (C * (1 - Real.log r)))
  post {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Fintype S] [Nonempty S] (H : Config X (S ⊕ S)) (d : X → ℕ)
    (hd : (Function.support d).Finite) :
    ∃ g, Portable H g ∧ Service H g d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note
