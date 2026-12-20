module

public import OAI.NumberTheory.BSD.C02.Atmos
public import OAI.NumberTheory.BSD.C02.RackFormat
public import OAI.NumberTheory.BSD.C02.Wall
public import OAI.NumberTheory.BSD.C02.Mark.Cost

@[expose] public noncomputable section

open Filter
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

universe u

/-- Arithmetic background for internal prices. -/
structure Canvas (I : Type u) (K : Type) [Field K] extends Atmos I K where
  price : ∀ i, HeckeWeil.T.Price Arena2 (tariff i)

/-- Internal tensor array. `R` is the rack of extra legs. -/
structure Tile (I : Type u) (K : Type) {D : Catalog Arena2} (R : Rack D) where
  fmt : I → Format Arena2
  data : ∀ i, fmt i → R → K

variable {I : Type u} {K : Type} {D : Catalog Arena2}

namespace Tile
variable {R S : Rack D}

def prod [Mul K] (T : Tile I K R) (V : Tile I K S) : Tile I K (R * S) where
  fmt i := T.fmt i * V.fmt i
  data i x r := T.data i x.1 r.1 * V.data i x.2 r.2

def pi [CommMonoid K] {J : Type} [Fintype J] [DecidableEq J] {r : J → Rack D}
    (T : ∀ j, Tile I K (r j)) : Tile I K (Rack.pi r) where
  fmt i := Format.pi fun j => (T j).fmt i
  data i x y := ∏ j, (T j).data i (x j) (y j)

/-- Identity at zero (and to the rack). -/
def wire (I : Type u) (K : Type) [Zero K] [One K] (R : Rack D) : Tile I K R where
  fmt _ := Format.atom 0 R.slot
  data _ x y := if (x : R) = y then 1 else 0

/-- Ordinary tile: rack empty. -/
def ordinary (D : Catalog Arena2) (F : I → Format Arena2) (t : ∀ i, F i → K) :
    Tile I K (1 : Rack D) where
  fmt := F
  data i x _ := t i x

def one (I : Type u) (K : Type) [One K] (D : Catalog Arena2) :
    Tile I K (1 : Rack D) :=
  ordinary D (fun _ => 1) (fun _ _ => 1)

def via (T : Tile I K R) (e : R.Iso S) : Tile I K S where
  fmt := T.fmt
  data i x r := T.data i x (e.perm.symm r)

def shift (T : Tile I K R) (s : I → ℝ) : Tile I K R where
  fmt i := (T.fmt i).shift (s i)
  data := T.data

/-- Reindex internal arrays. -/
def pull {J : Type*} (T : Tile I K R) (f : J → I) : Tile J K R where
  fmt j := T.fmt (f j)
  data j := T.data (f j)

def map {k' : Type} (T : Tile I K R) (f : K → k') : Tile I k' R where
  fmt := T.fmt
  data i x r := f (T.data i x r)

/-- Bounded placements. -/
def Near (T : Tile I K R) (U : Ultrafilter I) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in U, ∀ x ∈ (T.fmt i).supp, ‖x‖ ≤ B

/-- Duplicate permutation label occupying both marks. -/
def tag (a : ℝ) (A : Slot) : Format Arena2 :=
  Format.shared {0, wall a} (by simp) A

/-- Marked sum (all permutations within rack kinds). The tag factor
precedes all ordinary legs. For tag `e`, legs are sent forward along
`e.pos`. -/
def mark (T : Tile I K R) (a : ℝ) : Tile I K R where
  fmt i := tag a (Slot.of R.Aut) * T.fmt i
  data i x r := T.data i x.2 ((x.1 : R.Aut).perm.symm r)

def scramble (T : Tile I K R) (e : ∀ i, T.fmt i → R.Aut) : Tile I K R where
  fmt := T.fmt
  data i x r := T.data i x ((e i x).perm.symm r)

-- These constructors affect the type of the tensor, via `fmt`.
attribute [implicit_reducible] prod pi wire ordinary one via shift pull map tag mark scramble

end Tile

variable [Field K]

/-- Price on arbitrary rack tensors, in internal units mod infinitesimals. -/
structure Ink (C : Canvas I K) (D : Catalog Arena2) where
  val : ∀ {R : Rack D}, Tile I K R → WithBot (Cost C.U)

namespace Canvas

variable {R : Rack D} (C : Canvas I K)

def score (i : I) (F : Format Arena2) (t : F → K) : WithBot ℝ :=
  (C.price i).score F.view F.score t

/-- One-index ordinary price treating the rack as ordinary. -/
def cashAt (T : Tile I K R) (i : I) : WithBot ℝ :=
  C.score i (T.fmt i * R.format)
    (fun x => T.data i x.1 x.2)

def orig (D : Catalog Arena2) : Ink C D where
  val T := Cost.mkB C.U (C.cashAt T)

/-- One-index tester: ordinary price after contracting with an arbitrary
array over the rack carrying ordinary legs `G`. -/
def probe (i : I) (G : Format Arena2) (L : G → (R → K) →ₗ[K] K)
    (T : Tile I K R) : WithBot ℝ :=
  C.score i (T.fmt i * G)
    (fun x => L x.2 (T.data i x.1))

end Canvas

namespace Ink

variable {C : Canvas I K} {R S : Rack D} (p : Ink C D)

instance : Preorder (Ink C D) where
  le p₁ p₂ := ∀ {R} (T : Tile I K R), p₁.val T ≤ p₂.val T
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ T := (h T).trans (k T)

/-- Identity price, with a dummy zero for bottom. -/
def fee (R : Rack D) : Cost C.U :=
  (p.val (Tile.wire I K R)).unbotD 0

def d (a : ℝ) (T : Tile I K R) : WithBot (Cost C.U) :=
  p.val (T.mark a) + ↑(Cost.real C.U (- (a * Real.log (Fintype.card R.Aut))))

/-- Basic requirements, no placement bounds needed. -/
structure Sound : Prop where
  eq_bot {R : Rack D} (T : Tile I K R) :
    p.val T = ⊥ ↔ ∀ᶠ i in C.U, T.data i = 0
  ordinary (F : I → Format Arena2) (t : ∀ i, F i → K) :
    p.val (Tile.ordinary D F t) = Cost.mkB C.U (fun i => C.score i (F i) (t i))
  dom : C.orig D ≤ p
  prod {R S : Rack D} (T : Tile I K R) (V : Tile I K S) :
    p.val (T.prod V) = p.val T + p.val V
  via {R S : Rack D} (T : Tile I K R) (e : R.Iso S) :
    p.val (T.via e) = p.val T
  test {R : Rack D} {T V W : Tile I K R} {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (c : I → ℝ)
      (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤
        Cost.mixB a b (C.probe i G L V) (C.probe i G L W) + ↑(c i)) :
    p.val T ≤ Cost.mixB a b (p.val V) (p.val W) + ↑(Cost.mk C.U c)

/-- Identity prices are finite for every rack. -/
def FiniteFee : Prop :=
  ∀ R : Rack D, ∃ r : ℝ, p.fee R = Cost.real C.U r

end Ink

namespace Cost

variable {U : Ultrafilter I}

/-- Soft sum in price units. Temperature units vary along the filter. -/
def soft {J : Type} [Fintype J]
    (w : I → ℝ) (f : J → WithBot (Cost U)) : WithBot (Cost U) :=
  mkB U (fun i => ExtendedRiemannHypothesis.soft (w i) (fun j => reprB (f j) i))

def soft2 (w : I → ℝ) (x y : WithBot (Cost U)) : WithBot (Cost U) :=
  soft w (fun b : Bool => if b then y else x)

end Cost

namespace Ink

variable {C : Canvas I K} (p : Ink C D)

/-- Two-mark requirements, second mark at `wall a`. Direct sums are
binary, with bounded placements; iterate to any fixed finite count. -/
structure Sharp (a : ℝ) : Prop extends Sound p where
  pos : 0 < a
  control {R : Rack D} (T : Tile I K R) (e : ∀ i, T.fmt i → R.Aut)
      (h : ∀ᶠ i in C.U, ∀ x y, T.data i x ≠ 0 → T.data i y ≠ 0 →
        ((T.fmt i).rel 0 x y ∨ (T.fmt i).rel (wall a) x y) → e i x = e i y) :
    p.val (T.scramble e) = p.val T
  direct {R : Rack D} (s : I → Finset Arena2)
      (bounded : ∃ B : ℝ, ∀ᶠ i in C.U, ∀ v ∈ s i, ‖v‖ ≤ B)
      (F : I → Format Arena2) (x y : ∀ i, F i → R → K)
      (h : ∀ᶠ i in C.U, 0 ∈ s i ∧ wall a ∈ s i ∧ (F i).supp ⊆ ↑(s i) ∧
        ∀ v ∈ s i, ∀ t u, x i t ≠ 0 → y i u ≠ 0 → ¬(F i).rel v t u) :
    p.val (R := R) ⟨F, x + y⟩ = Cost.soft2 (fun i => HeckeWeil.T.width (s i))
      (p.val (R := R) ⟨F, x⟩) (p.val (R := R) ⟨F, y⟩)

/-- Upper bound on the fresh permutation price, on all tiles. -/
def Cover (q : Ink C D) (a : ℝ) : Prop :=
  ∀ {R} (T : Tile I K R), q.d a T ≤ p.val T

end Ink

namespace Ink

variable {C : Canvas I K}

structure Tender (p : Ink C D) (a : ℝ) where
  offer : ∀ {R : Rack D}, Tile I K R → WithBot (Cost C.U) → Prop
  near {R : Rack D} {T : Tile I K R} {c} : offer T c → T.Near C.U
  admiss {J : Type} [Fintype J] [DecidableEq J] {R : J → Rack D}
      (T : ∀ j, Tile I K (R j)) (c : J → WithBot (Cost C.U))
      (h : ∀ j, offer (T j) (c j)) :
    p.d a (Tile.pi T) ≤ ∑ j, c j
  wire (k : D.kind) :
    ∃ r : ℝ, offer (Tile.wire I K (Rack.single k)) ↑(Cost.real C.U r)

class ExtendAPI : Prop where
  extend {I : Type 1} {K : Type} [Field K] {D : Catalog Arena2}
      {C : Canvas I K} {p : Ink C D} {a : ℝ} (ha : 0 < a)
      (start : p = C.orig D ∨ ∃ b, a ≤ b ∧ p.Sharp b)
      (t : Tender p a) :
    ∃ q : Ink C D, q.Sharp a ∧ q.FiniteFee ∧ p ≤ q ∧ q.Cover p a ∧
      ∀ {R : Rack D} {T : Tile I K R} {c}, t.offer T c → q.val T ≤ c

end Ink
end OAI.NumberTheory.BSD.C02
