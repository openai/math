module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Corner stabilization: value sought
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Topology ENNReal

namespace Corner

section
variable {S : UnitPP ℝ} (h : S.Height)

/-- A finite "volume" additive on disjoint pairs of height zero. -/
structure Additive (v : S.pred Mat.one → ℝ≥0∞) : Prop where
  finite (x) : v x ≠ ∞
  add {x y} (hd : Disjoint x y) (hx : h x = 0) (hy : h y = 0) :
    v (x ⊔ y) = v x + v y

/-- An equipartition corner. The averaging property will follow from an
actual direct-sum decomposition with common complements. -/
structure Piece where
  n : ℕ
  cell : S.pred Mat.one
  len : n * S.len cell = (1 : ℝ)
  flat : h cell = 0
  average (v : S.pred Mat.one → ℝ≥0∞) (hv : Additive h v) :
    n * v cell = v ⊤

def Piece.trivial : Piece h where
  n := 1
  cell := ⊤
  len := by simp [S.len_one]
  flat := h.top
  average := by simp
end

abbrev P (K : WordKit) (X : Word) := (K.sys X).pred Mat.one

abbrev Choice {K : WordKit} (h : K.Height) := ∀ a, Piece (h (.leaf a))

variable {K : WordKit} {h : K.Height} (c : Choice h) {X Y : Word}

def pair (x : P K X) (y : P K Y) : P K (X.pair Y) :=
  K.cyl (X.inl Y) x ⊓ K.cyl (X.inr Y) y

/-- Add tags from tail towards head. -/
def extend (X : Word) : List Tag → Word
  | [] => X
  | a::l => (extend X l).pair (.leaf a)

def emb (X : Word) : ∀ l, X.Ar (extend X l)
  | [] => X.refl
  | a::l => (emb X l).seq ((extend X l).inl (.leaf a))

def pad : ∀ l, P K X → P K (extend X l)
  | [], x => x
  | a::l, x => pair (pad l x) (c a).cell

def scale : List Tag → ℕ
  | [] => 1
  | a::l => scale l * (c a).n

/-- Relaxed height ≤ v, padding by corners.
Measure distance and height in the original unit. As in MS, approximants
can be taken within the padded active word. Can limit the passive extensions (to `allowed`). -/
def CanPay (allowed : List Tag → Prop) (x : P K X) (v : ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ b > v,
    ∃ l, allowed l ∧ ∃ y ≤ pad c l (⊤ : P K X),
      scale c l * edist (pad c l x) y < ε ∧
      scale c l * h (extend X l) y < b

/-- We can rebase passive lists by `r` (e.g., sending extra tags back to registered
packets of which they are copies), when approximating with full padding. -/
def Rebase (h : K.Height) (X : Word) (r : List Tag → List Tag) : Prop :=
  ∀ (l) (x : P K X) (y : P K (extend X l)), ∃ y' : P K (extend X (r l)),
    dist (K.cyl (emb X (r l)) x) y' = dist (K.cyl (emb X l) x) y ∧
    h _ y' ≤ h _ y

theorem rebase_id (h : K.Height) (X : Word) : Rebase h X id :=
  fun _ _ y => ⟨y,rfl,le_rfl⟩

end Corner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
