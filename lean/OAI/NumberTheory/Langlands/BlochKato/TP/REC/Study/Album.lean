module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Portrait
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Cards
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View

/-!
# Local-page reconstruction targets

Proof-independent definitions.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream Crown Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)} [Fintype J]

structure Study (E : Point) (F : Fabric E.R (HD I K)) (J : Type) where
  b : ℕ → ℝ
  S : Finset (Place ℚ)
  M : Roll F J
  spin : F.Spin
  v : Poles K
  d : Shift (HD I K)

namespace Study

variable (s : Study E F J)

section

variable {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)

/-- Reserved: unchanged unit. -/
def Free (x : ℕ) := s.b x = 1 ∧ s.v x = 0

abbrev V (η : ℝ) (A : Set ℕ) := Volume s.S η A s.M s.spin s.d

abbrev Recovery (η : ℝ) := Recovers s.S η s.M s.spin s.d

abbrev Page (y : ℕ) := Leaf s.S F J s.d y

structure Test (y : ℕ) where
  x : ℕ
  e : Seam K
  free : s.Free x
  ne : x ≠ y
  heavy : Heavy (width s.b s.v y + 1) e

variable {s} in
abbrev Test.scan {y} (t : s.Test y) : Gaze E (s.Page y) :=
  probe s.S s.d s.M t.x y t.e

/-- What none of our tests detects. -/
def blank (y : ℕ) : Submodule T.target.R (T.Obj fun _ => s.Page y) :=
  ⨅ t : s.Test y, t.scan.blur T

/-- Local measured page. -/
abbrev Photo (y : ℕ) := (T.Obj fun _ => s.Page y) ⧸ s.blank T y

variable (η : ℝ)

abbrev Full (A : Set ℕ) := T.Obj fun _ => s.V η A

def snap (A : Set ℕ) (y : ℕ) : s.Full T η A →ₗ[T.target.R] s.Photo T y :=
  (s.blank T y).mkQ ∘ₗ T.lin fun _ => selectLeaf y

/-- Pairwise relation: the two photos are compatible if they arise together
from a transferred pair of pages satisfying all the raw equations. -/
def buddy (x y : ℕ) : Submodule T.target.R (s.Photo T x × s.Photo T y) :=
  ((s.snap T η {x, y} x).prod (s.snap T η {x, y} y)).range

/-- Solutions: photo at each site, with the pairwise relation. -/
abbrev album := portrait (s.buddy T η)

/-- Room needed for the main album conclusions. -/
def Room (_T : Point.Transfer (fun _ => E) u (fun _ => 1) κ) (η : ℝ) :=
  ∀ᶠ i in u, Cardinal.mk (s.V η Set.univ) ≤ κ i

section

variable {s η} {A : Set ℕ} (r : s.Recovery η)

/-- Joint gaze via recovery (so native for active observers). -/
abbrev duo (ha : A.Nontrivial) (x x' : ℕ) : Gaze E (s.V η A) :=
  Gaze.duo (r.observe ha x) (r.observe ha x')

end

/-- Identification with sight, via measuring pages separately on transferred solutions. -/
def Identifies (A : Set ℕ) (g : Gaze E (s.V η A)) : Prop :=
  ∃ e : g.Sight T ≃ₗ[T.target.R] s.album T η A,
    ∀ w y, (e (g.see T w)).val y = s.snap T η A y.val w

structure Displays (r : s.Recovery η) (m : ℝ≥0∞) : Prop where
  restriction {A B : Set ℕ} (hb : B.Nontrivial) (sub : B ⊆ A) :
    Bijective (crop (s.buddy T η) sub)
  unique {A} {v w : s.album T η A} {y : A} : v.val y = w.val y → v = w
  length {A : Set ℕ} (ha : A.Nontrivial) :
    T.target.length (s.album T η A) = m
  sight {A : Set ℕ} (ha : A.Nontrivial) {x x'} (hx : s.Free x) (hx' : s.Free x') :
    s.Identifies T η A (duo r ha x x')
  ker {A : Set ℕ} (ha : A.Nontrivial) {x x'} (hx : s.Free x) (hx' : s.Free x')
      {y} (hy : y ∈ A) :
    (s.snap T η A y).ker = (duo r ha x x').blur T
  probe {A : Set ℕ} (ha : A.Nontrivial) {y} (hy : y ∈ A) (t : s.Test y) :
    (t.scan.pull (selectLeaf y)).blur T = (s.snap T η A y).ker

-- Thus any individual probe works too, on transferred solutions:
-- by ker the indicated kernel is exactly the joint blur.

end

structure Edition (m : ℝ≥0∞) : Prop where
  finite : m ≠ ⊤
  tests (y) : Nonempty (s.Test y)
  recovery {η : ℝ} (h : 0 < η) : s.Recovery η
  mass {η : ℝ} (h : 0 < η) {A : Set ℕ} (ha : A.Nontrivial)
      {x x'} (hx : s.Free x) (hx' : s.Free x') :
    (duo (recovery h) ha x x').mass = m
  spy {η : ℝ} (h : 0 < η) {A : Set ℕ} (ha : A.Nontrivial) {y} (hy : y ∈ A) (t : s.Test y) :
    ∀ᶠ δ in atTop,
      (t.scan.pull (selectLeaf y)).ker δ = ((recovery h).observe ha t.x).ker δ
  eta {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
      {η : ℝ} (h : 0 < η) (A) :
    s.album T η A = s.album T 0.06 A
  displays {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
      {η : ℝ} (h : 0 < η) :
    s.Room T η → s.Displays T η (recovery h) m

end Study

namespace Study

variable {s : Study E F J} {η : ℝ} {A : Set ℕ} {x x' : ℕ} {m : ℝ≥0∞}
variable {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)

lemma duo_here (r : s.Recovery η) (ha : A.Nontrivial) (hx : x ∈ A) (hx' : x' ∈ A) :
    duo r ha x x' = Gaze.duo (gaze x) (gaze x') := by
  rw [duo, r.observe_here ha hx, r.observe_here ha hx']

lemma Edition.sight_here (e : s.Edition m) (h : 0 < η) (room : s.Room T η)
    (ha : A.Nontrivial) (hx : x ∈ A) (hx' : x' ∈ A) (fx : s.Free x) (fx' : s.Free x') :
    s.Identifies T η A (Gaze.duo (gaze x) (gaze x')) := by
  rw [← duo_here (e.recovery h) ha hx hx']
  exact (e.displays T h room).sight ha fx fx'

end Study

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
