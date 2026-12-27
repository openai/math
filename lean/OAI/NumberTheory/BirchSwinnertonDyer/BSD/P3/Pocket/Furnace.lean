module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits SharedCat

open SharedCat.FM

/-- Limit property at infinity, in FM, given a tower. -/
structure Filled {C : Type*} [Category* C] [Abelian C] (X : ℕ∞ → C)
    (p : ∀ {i j}, i ≤ j → (X j ⟶ X i)) : Prop where
  detect (y : El (X ⊤)) : (∀ n : ℕ, ap (p (i := (n : ℕ∞)) le_top) y = 0) → y = 0
  fill : ∀ x : ∀ n : ℕ, El (X n),
    (∀ (n m : ℕ) (h : n ≤ m), ap (p (by exact_mod_cast h)) (x m) = x n) →
    ∃ y : El (X ⊤), ∀ n : ℕ, ap (p le_top) y = x n

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P : Type*} [Fintype I] [Preorder P] {k : Kit I P}
  {V : Finset ℝ}

/-- Square conditions, on supported faces (raw form to share with the input). -/
def TwoFree (r : Finset ℝ) (X : Faces V → C)
    (map : ∀ {s t}, (s ⟶ t) → (X s ⟶ X t)) : Prop :=
  ∀ (i j : ℝ), i ≠ j → ∀ (s t u w : Faces V),
    r ⊆ s.val → i ∉ s.val → j ∉ s.val →
    t.val = insert i s.val → u.val = insert j s.val →
    w.val = insert i u.val →
    ∀ (a : s ⟶ t) (b : s ⟶ u) (c : t ⟶ w) (d : u ⟶ w),
      BicartesianSq (map a) (map b) (map c) (map d)

/-- Billing a diagram by successive pieces with free-pair cancellation.
The bill is only meaningful when paid. -/
inductive Bill (paid : Prop) : (Faces V ⥤ C) → ℝ → Prop where
  | zero {F} (h : IsZero F) : Bill paid F 0
  | piece (F : Faces V ⥤ C) (r : Finset ℝ) (x : ℝ)
      (mandatory : r.Nonempty)
      (support : ∀ s : Faces V, ¬r ⊆ s.val → IsZero (F.obj s))
      (sq : TwoFree r F.obj F.map)
      (finite : paid → ∀ s, FinLen (F.obj s))
      (nonneg : paid → 0 ≤ x)
      (bound : paid → V.card ≤ r.card + 6 → ∀ s, flen (F.obj s) ≤ x) : Bill paid F x
  | extension {A B D : Faces V ⥤ C} {x y} {f : A ⟶ B} {g : B ⟶ D} (e : IsSES f g) :
      Bill paid A x → Bill paid D y → Bill paid B (x+y)
  | mono {F x y} : Bill paid F x → (paid → x ≤ y) → Bill paid F y

/-- Legal stages (for a marker set). -/
abbrev Kit.Stage (k : Kit I P) (m : Finset ℝ) := {p // k.ok m p}

namespace Kit.Legal

variable (g : k.Legal)

def depth (i : ℕ∞) : k.Stage ∅ := ⟨_, g.depth_ok i⟩
def narrow (n : ℕ) : k.Stage ∅ := ⟨_, g.narrow_ok n⟩
def wide (n : ℕ) : k.Stage ∅ := ⟨_, g.wide_ok n⟩

end Kit.Legal

/-- The Euler game. Termwise filtration recorded only as a length identity;
steps identify kernel or cokernel *as diagrams*. -/
structure Game (E : Faces V ⥤ C) (k : Kit I P) (price : Finset ℝ → P → I → ℝ)
    (g : k.Legal) where
  /-- Stage of the cell system. -/
  D {m} (p : k.Stage m) : Faces V ⥤ C
  drop {m} {p q : k.Stage m} : p ≤ q → (D q ⟶ D p)
  drop_self {m} (p : k.Stage m) : drop (le_refl p) = 𝟙 _
  drop_trans {m} {p q r : k.Stage m} (h : p ≤ q) (h' : q ≤ r) :
    drop (h.trans h') = drop h' ≫ drop h
  /-- Overlap rows and relative rows. -/
  Y {m} (p : k.Stage m) (a : I) : Faces V ⥤ C
  L {m} (p : k.Stage m) (a : I) : Faces V ⥤ C
  bill_Y {m} (p : k.Stage m) (a : I) : Bill (k.paid m p) (Y p a) (price m p a)
  bill_L {m} (p : k.Stage m) (a : I) : Bill (k.paid m p) (L p a) (price m p a)
  account {m} (p : k.Stage m) (s : Faces V) :
    (∀ a, FinLen ((L p a).obj s)) → FinLen ((D p).obj s) ∧
      flen ((D p).obj s) = ∑ a, flen ((L p a).obj s)
  easy {m} {p q : k.Stage m} {a : I} (h : p ≤ q) (_ : k.easy a p q) :
    Epi (drop h) ∧ ∃ f : L q a ⟶ L p a, Epi f ∧ Nonempty (kernel (drop h) ≅ kernel f)
  hard {m} {p q : k.Stage m} {a : I} (h : p ≤ q) (_ : k.hard a p q) :
    Mono (drop h) ∧ ∃ f : Y q a ⟶ Y p a, Epi f ∧ Nonempty (cokernel (drop h) ≅ kernel f)
  asleep {m} (p : k.Stage m) : k.asleep m p → IsZero (D p)
  marker {m} (p : k.Stage m) (h : k.ok ∅ p) :
    (∀ s : Faces V, ¬m ⊆ s.val → IsZero ((D p).obj s)) ∧
    ∃ f : D p ⟶ D ⟨p.1,h⟩, ∀ s : Faces V, m ⊆ s.val → IsIso (f.app s)
  complete (s : Faces V) :
    Filled (fun i => (D (g.depth i)).obj s)
      (fun h => (drop (g.depth_mono h)).app s)
  /-- Measurement map. -/
  measure (p : k.Stage ∅) : E ⟶ D p
  measure_drop {p q : k.Stage ∅} (h : p ≤ q) :
    measure q ≫ drop h = measure p
  detect (s : Faces V) (x : El (E.obj s)) :
    (∀ n, ap ((measure (g.narrow n)).app s) x = 0) → x = 0
  collar (s : Faces V) (x : ∀ n, El ((D (g.wide n)).obj s)) :
    (∀ i j (h : i ≤ j), ap ((drop (g.wide_mono h)).app s) (x j) = x i) →
    ∃ y, ∀ i, ap ((measure (g.narrow i)).app s) y =
      ap ((drop (g.widen i)).app s) (x i)

end BSD.P3.Pocket
/-! ## FM readings -/
namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

variable (C : Type*) [Category* C] [Abelian C]
  (W : Type*) [AddCommGroup W] [Module (R C) W]

/-- One associated-graded test on an arbitrary FM module `W`.
The roles of `K` and `ι` are specified in `Ribbon.Ready`. If not
`live` this test is skipped (no requirements). -/
structure Tooth where
  live : Prop
  Q : C
  K : C
  ι : K ⟶ Q
  peek : W →ₗ[R C] El Q

/-- A family of associated-graded tests. -/
structure Ribbon (κ : Type*) where
  tooth : κ → Tooth C W

variable {C W} {W' : Type*} [AddCommGroup W'] [Module (R C) W']

/-- A test map whose image on certain inputs is exactly the specified piece. -/
structure Hits {K Q : C} (ι : K ⟶ Q) (π : W →ₗ[R C] El Q) (ok : W → Prop) : Prop where
  mono : Mono ι
  in_piece : ∀ x, ok x → ∃ y, ap ι y = π x
  onto : ∀ y, ∃ x, ok x ∧ π x = ap ι y

/-- The image on prior-zero output is exactly the specified piece. -/
abbrev Tooth.Hits (t : Tooth C W) (ok : W → Prop) : Prop :=
  Pocket.Hits t.ι t.peek ok

/-- Compatibility on prior-zero inputs (when testing at the target). -/
structure Tooth.Shifts (t : Tooth C W) (ok : W → Prop) (t' : Tooth C W') (f : W → W')
    (g : t.K ⟶ t'.K) : Prop where
  skip : ¬t.live → ∀ x, ok x → t'.peek (f x) = 0
  act : t.live → ∀ x, ok x → ∀ y,
    ap t.ι y = t.peek x → ap t'.ι (ap g y) = t'.peek (f x)

namespace Ribbon

variable {κ : Type*} (r : Ribbon C W κ) (s : Finset κ)

/-- Zero readings on all of `s`. -/
def Blank (x : W) : Prop :=
  ∀ a ∈ s, (r.tooth a).live → (r.tooth a).peek x = 0

variable [LinearOrder κ]

/-- Zero readings on `s` strictly before `a`. -/
def Prior (a : κ) (x : W) : Prop :=
  ∀ b ∈ s, b < a → (r.tooth b).live → (r.tooth b).peek x = 0

/-- The image condition, at each live test in `s`. -/
def Ready : Prop :=
  ∀ a ∈ s, (r.tooth a).live → (r.tooth a).Hits (r.Prior s a)

/-- Associated-graded compatibility, required only at target-live tests. -/
def Rises (r' : Ribbon C W' κ) (f : W → W') (g : ∀ a, (r.tooth a).K ⟶ (r'.tooth a).K) : Prop :=
  ∀ a ∈ s, (r'.tooth a).live →
    (r.tooth a).Shifts (r.Prior s a) (r'.tooth a) f (g a)

end Ribbon

end BSD.P3.Pocket

/-!
## Pocket: compatibility interface

Before building the cell systems. Over the ambient face diagram `E`, in FM:

* `veil`: kernel of readings for a cell, or for the overlap.
* `sol`: module of coherent solutions over a face.
* tape of graded cell readings, with face movement on pieces.

See `Furnace.Ready` below for the requirements.

Bool overlap flag: false = whole cell (X), true = overlap (Y).
-/


namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] {I P κ : Type*} {V : Finset ℝ}

/-- Data to build the system; requirements in `Ready`.
`S` is solution carrier, `I` states, `P` knob settings, `κ` keys,
`V` vertex set. -/
structure Furnace (E : Faces V ⥤ C)
    (S : Type*) [AddCommGroup S] [Module (R C) S]
    (k : Kit I P) (r : Rack I P κ) where
  /-- Packed set of a state. -/
  pack : I → Finset ℝ
  veil : P → I → (s : Faces V) → Bool → Submodule (R C) (El (E.obj s))
  sol : P → Faces V → Submodule (R C) S
  /-- Coordinate. -/
  atCell : I → (s : Faces V) → S →ₗ[R C] El (E.obj s)
  /-- Ambient solution, compatible with all stages. -/
  diag : (s : Faces V) → El (E.obj s) →ₗ[R C] S
  /-- Overlap keys. -/
  inner : Finset ℝ → P → I → Finset κ
  tape : Finset ℝ → P → I → (s : Faces V) → Ribbon C (El (E.obj s)) κ
  grow (m) (p) (a) {s t} (f : s ⟶ t) (z : κ) :
    ((tape m p a s).tooth z).K ⟶ ((tape m p a t).tooth z).K

namespace Furnace

variable [PartialLength C] [LinearOrder I] [Preorder P] [LinearOrder κ]
  {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  (F : Furnace E S k r)

/-- Keys of whole cell or of overlap. -/
def labels (m : Finset ℝ) (p : P) (a : I) : Bool → Finset κ
  | false => r.keys m p a
  | true => F.inner m p a

/-- Cell grading conditions. Core criterion (`live`) on *all* faces;
further laws only needed with marker present. -/
structure Grade (m : Finset ℝ) (p : P) (a : I) : Prop where
  inner_subset : F.inner m p a ⊆ r.keys m p a
  cores : ∀ z ∈ r.keys m p a, r.core m a z ⊆ V
  mandatory : ∀ z ∈ r.keys m p a,
    (r.core m a z).Nonempty ∧ m ⊆ r.core m a z ∧ F.pack a ⊆ r.core m a z
  live : ∀ z ∈ r.keys m p a, ∀ s : Faces V,
    ((F.tape m p a s).tooth z).live ↔ r.core m a z ⊆ s.val
  ready (s : Faces V) : m ⊆ s.val → ∀ o,
    (F.tape m p a s).Ready (F.labels m p a o)
  blank (s : Faces V) : m ⊆ s.val → ∀ o x,
    (F.tape m p a s).Blank (F.labels m p a o) x ↔ x ∈ F.veil p a s o
  grows {s t : Faces V} (f : s ⟶ t) : m ⊆ s.val → F.pack a ⊆ s.val → ∀ o,
    (F.tape m p a s).Rises (F.labels m p a o) (F.tape m p a t)
      (ap (E.map f)) (F.grow m p a f)
  two : ∀ z ∈ r.keys m p a,
    TwoFree (r.core m a z) (fun s => ((F.tape m p a s).tooth z).K) (fun f => F.grow m p a f z)
  cost : k.paid m p → ∀ z ∈ r.keys m p a, ∀ s : Faces V, r.core m a z ⊆ s.val →
    FinLen ((F.tape m p a s).tooth z).K ∧ flen ((F.tape m p a s).tooth z).K ≤ r.weight m p a z

/-- Solution properties. -/
structure Solves (p : P) (s : Faces V) : Prop where
  /-- Composition: solutions are already defined coherently on all superfaces. -/
  upward (t : Faces V) : s ≤ t → F.sol p s ≤ F.sol p t
  outside {t} (f : s ⟶ t) : ∀ x ∈ F.sol p s, ∀ a, F.pack a ⊆ s.val →
    ap (E.map f) (F.atCell a s x) - F.atCell a t x ∈ F.veil p a t false
  /-- Face maps descend from solutions to cell-value tuples. -/
  transfers (t : Faces V) : s ≤ t → ∀ x ∈ F.sol p s,
    (∀ a, F.atCell a s x ∈ F.veil p a s false) → ∀ a, F.atCell a t x ∈ F.veil p a t false
  /-- Overlap prescribed by earlier states (in fact only those packed inside). -/
  ancestor (a : I) : ∀ x ∈ F.sol p s,
    (∀ b < a, F.pack b ⊆ F.pack a → F.atCell b s x ∈ F.veil p b s false) →
    F.atCell a s x ∈ F.veil p a s true
  /-- Adjusting a state (MS: extend compatibly from states up to this one). -/
  onto (a : I) : ∀ y ∈ F.veil p a s true, ∃ x ∈ F.sol p s,
    (∀ b < a, F.atCell b s x ∈ F.veil p b s false) ∧ F.atCell a s x - y ∈ F.veil p a s false
  diag_mem (x) : F.diag s x ∈ F.sol p s

/-- Properties for comparable stages, especially one-state steps. -/
structure Move (p q : P) (s : Faces V) : Prop where
  sol_le : F.sol q s ≤ F.sol p s
  veil_le (a o) : F.veil q a s o ≤ F.veil p a s o
  other (a) : k.easy a p q ∨ k.hard a p q → ∀ b, b ≠ a → ∀ o, F.veil q b s o = F.veil p b s o
  /-- Easy steps need surjectivity on the relative cell. -/
  easy (a) : k.easy a p q → ∀ x ∈ F.veil p a s true, ∃ y ∈ F.veil q a s true, y - x ∈ F.veil p a s false
  /-- For a hard step the cell doesn't change; only its overlap does. -/
  hard (a) : k.hard a p q → F.veil q a s false = F.veil p a s false

/-- Requirements to start the furnace. -/
structure Ready : Prop where
  grade (m p) : k.ok m p → ∀ a, F.Grade m p a
  solves (m p) : k.ok m p → ∀ s : Faces V, m ⊆ s.val → F.Solves p s
  move (m p q) : k.ok m p → k.ok m q → p ≤ q → ∀ s : Faces V, m ⊆ s.val → F.Move p q s
  asleep (m p) : k.ok m p → k.asleep m p → ∀ s : Faces V, m ⊆ s.val → ∀ a, F.veil p a s false = ⊤
  diag_at (a : I) {s t : Faces V} (f : s ⟶ t) (x) : F.atCell a t (F.diag s x) = ap (E.map f) x
  /-- Measurements detect vanishing on the depth-limit cells/overlaps. -/
  deep (a s o x) : (∀ n : ℕ, x ∈ F.veil (k.depth n) a s o) → x ∈ F.veil (k.depth ⊤) a s o
  detect (s : Faces V) (x : El (E.obj s)) :
    (∀ n a, x ∈ F.veil (k.narrow n) a s false) → x = 0
  /-- MS: image of the wide limit in the narrow limit comes from ambient. -/
  collar (s : Faces V) (x : ℕ → S) :
    (∀ i, x i ∈ F.sol (k.wide i) s) →
    (∀ i j, i ≤ j → ∀ a, F.atCell a s (x j - x i) ∈ F.veil (k.wide i) a s false) →
    ∃ y, ∀ i a, F.atCell a s (x i) - y ∈ F.veil (k.narrow i) a s false

end Furnace
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
