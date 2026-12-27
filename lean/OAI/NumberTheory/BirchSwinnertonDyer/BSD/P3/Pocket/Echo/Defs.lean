module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena.Mute

/-!
Row and glued echo solution spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

/-!
### Definitions
-/

/-- Global key admitted, optionally in overlap. -/
structure Key (k : Dial Y) (o : Bool) (A : Pack Y) (z : Tile Y) : Prop where
  play : z.Play A (k A)
  shade : o = true → z.Overlap A (k A)

/-- Admitted on the face. -/
structure On (k : Dial Y) (s : Finset ℝ) (o : Bool) (A : Pack Y) (z : Tile Y) : Prop
    extends Key k o A z where
  face : s ⊆ Y.V
  packed : A.U ⊆ s
  off : z.On s

variable (a)

/-- Ambient entries on this face, one representative per cell.
Many representatives may give the same readings. -/
abbrev Tuple (s : Finset ℝ) := Pack Y → a.E s
/-- Ambient entries on all faces. -/
abbrev Band := ∀ s, Tuple a s

/-- Kernel of the reading at one tuple (at assigned depth). -/
def cut (k : Dial Y) (s : Finset ℝ) (A : Pack Y) (z : Tile Y) :
    Submodule (R C) (a.E s) :=
  LinearMap.ker (a.read (z.slot A s) (z.depth A (k A) f))

/-- `o=false`: kernel for `X`; `o=true` for `Y`. -/
def blank (k : Dial Y) (s : Finset ℝ) (o : Bool) (A : Pack Y) :
    Submodule (R C) (a.E s) :=
  ⨅ z, ⨅ (_ : On k s o A z), cut a k s A z

/-- Same germ on a cell (`o=false`) or on its overlap (`o=true`):
agree as germs in each principal reading. -/
def Heard (k : Dial Y) (s : Finset ℝ) (o : Bool) (A : Pack Y)
    (t : ℝ → ℝ) (x y : a.E s) : Prop :=
  ∀ z, On k s o A z → a.Mute (z.slot A s) t x y

/-- B currently triggers in A: earlier with score above A's overlap threshold.
Applicability of A for such comparisons comes from testing only on A's overlap. -/
structure Trigger (k : Dial Y) (s : Finset ℝ) (A B : Pack Y) (t : ℝ → ℝ) : Prop where
  packed : B.U ⊆ s
  prior : B < A
  score : (k A).h < B.score s t

/-- From a given face to A: a state B with reference advantage and high score. -/
structure Driver (s : Finset ℝ) (A B : Pack Y) (θ : ℝ) (t : ℝ → ℝ) : Prop where
  packed : B.U ⊆ s
  ahead : A.p t + Y.δ / 2 < B.p t
  score : θ < B.score s t

/-- Compatibility equations targeting A. Imposed exactly on the overlap,
automatically vacuous outside support or if A not applicable here. -/
def Binds (k : Dial Y) (s : Finset ℝ) (u : Tuple a s) (A : Pack Y) : Prop :=
  ∀ B t, Trigger k s A B t → Heard a k s true A t (u A) (u B)

/-- All trigger equations. Tuples in this relation represent the face term. -/
def Compatible (k : Dial Y) (s : Finset ℝ) (u : Tuple a s) : Prop :=
  ∀ A, Binds a k s u A

/-- Equations for adding vertices. Either an outside addition (out), or an
addition of packed vertices (via), with value prescribed by high drivers. -/
structure Sends (k : Dial Y) (hs : s ⊆ s') (u : Tuple a s) (v : Tuple a s') : Prop where
  out : ∀ A, A.U ⊆ s → ∀ t, Heard a k s' false A t (v A) (a.via hs (u A))
  via : ∀ A, ¬ A.U ⊆ s → ∀ B t, Driver s A B (Y.ρ / 2) t →
    Heard a k s' false A t (v A) (a.via hs (u B))

/-- Equations on all faces above this one. -/
structure Carries (k : Dial Y) (s : Finset ℝ) (u : Band a) : Prop where
  good : ∀ t, s ⊆ t → t ⊆ Y.V → Compatible a k t (u t)
  sends : ∀ t t', s ⊆ t → (h : t ⊆ t') → t' ⊆ Y.V → Sends a k h (u t) (u t')

variable {a}
variable {t : ℝ → ℝ}

/-!
### Algebra
-/

lemma On.loosen (h : On k s o A z) : On k s false A z where
  face := h.face
  packed := h.packed
  off := h.off
  play := h.play
  shade := by simp

lemma mem_blank : x ∈ blank a k s o A ↔ ∀ z, On k s o A z → x ∈ cut a k s A z := by
  simp [blank, Submodule.mem_iInf]

lemma blank_le : blank a k s false A ≤ blank a k s o A :=
  fun _ h => mem_blank.mpr fun z hz => mem_blank.mp h z hz.loosen

namespace Heard

@[refl]
lemma refl (x : a.E s) : Heard a k s o A t x x :=
  fun _ _ => .refl _

@[symm]
lemma symm (h : Heard a k s o A t x y) : Heard a k s o A t y x :=
  fun z g => (h z g).symm

lemma trans {u} (h : Heard a k s o A t x y) (g : Heard a k s o A t y u) :
    Heard a k s o A t x u :=
  fun z r => (h z r).trans (g z r)

lemma loosen (h : Heard a k s false A t x y) : Heard a k s o A t x y :=
  fun z g => h z g.loosen

lemma add {x' y'} (h : Heard a k s o A t x y) (g : Heard a k s o A t x' y') :
    Heard a k s o A t (x + x') (y + y') :=
  fun z r => (h z r).add (g z r)

lemma smul (c : R C) (h : Heard a k s o A t x y) :
    Heard a k s o A t (c • x) (c • y) :=
  fun z r => (h z r).smul c

end Heard

namespace Compatible

variable {u v : Tuple a s}

lemma diag (x : a.E s) : Compatible a k s (fun _ => x) :=
  fun _ _ _ _ => .refl _

lemma zero : Compatible a k s 0 := diag 0

lemma add (h : Compatible a k s u) (g : Compatible a k s v) :
    Compatible a k s (u + v) :=
  fun _ _ _ r => (h _ _ _ r).add (g _ _ _ r)

lemma smul (c : R C) (h : Compatible a k s u) : Compatible a k s (c • u) :=
  fun _ _ _ r => (h _ _ _ r).smul c

end Compatible

namespace Sends

variable {hs : s ⊆ s'} {u u' : Tuple a s} {v v' : Tuple a s'}

lemma diag (hs : s ⊆ s') (x : a.E s) :
    Sends a k hs (fun _ => x) (fun _ => a.via hs x) where
  out _ _ _ := .refl _
  via _ _ _ _ _ := .refl _

lemma zero : Sends a k hs 0 0 := by
  have e := diag (k := k) hs (0 : a.E s)
  rw [map_zero] at e
  exact e

lemma add (h : Sends a k hs u v) (g : Sends a k hs u' v') :
    Sends a k hs (u + u') (v + v') where
  out A p t := by
    simp only [Pi.add_apply, map_add]
    exact (h.out A p t).add (g.out A p t)
  via A p _ _ r := by
    simp only [Pi.add_apply, map_add]
    exact (h.via A p _ _ r).add (g.via A p _ _ r)

lemma smul (c : R C) (h : Sends a k hs u v) :
    Sends a k hs (c • u) (c • v) where
  out A p t := by
    simp only [Pi.smul_apply, map_smul]
    exact (h.out A p t).smul c
  via A p _ _ r := by
    simp only [Pi.smul_apply, map_smul]
    exact (h.via A p _ _ r).smul c

end Sends

variable (a)

/-- Representatives for the term on the face and for all its face additions. -/
def solution (k : Dial Y) (s : Finset ℝ) : Submodule (R C) (Band a) where
  carrier := {u | Carries a k s u}
  zero_mem' := ⟨fun _ _ _ => .zero, fun _ _ _ _ _ => .zero⟩
  add_mem' {_ _} (h : Carries _ _ _ _) (g : Carries _ _ _ _) :=
    ⟨fun _ i j => (h.good _ i j).add (g.good _ i j),
     fun _ _ i j l => (h.sends _ _ i j l).add (g.sends _ _ i j l)⟩
  smul_mem' c _ (h : Carries _ _ _ _) :=
    ⟨fun _ i j => (h.good _ i j).smul c,
     fun _ _ i j l => (h.sends _ _ i j l).smul c⟩

variable {a}

lemma mem_solution {u} : u ∈ solution a k s ↔ Carries a k s u := Iff.rfl

lemma solution_up (h : s ⊆ s') : solution a k s ≤ solution a k s' := by
  intro u hu
  have c := mem_solution.mp hu
  exact mem_solution.mpr
    ⟨fun t i => c.good t (h.trans i), fun t t' i => c.sends t t' (h.trans i)⟩

/-- Restriction of ambient sections: all states receive the same value. -/
def broadcast (x : a.E s) : Band a :=
  fun s' _ => if h : s ⊆ s' then a.via h x else 0

lemma broadcast_apply (x : a.E s) (i : s ⊆ s') :
    broadcast x s' = fun _ => a.via i x := by
  funext
  exact _root_.dite_eq_left i

lemma broadcast_mem (x : a.E s) : broadcast x ∈ solution a k s := by
  apply mem_solution.mpr
  constructor
  · intro t i _
    rw [broadcast_apply x i]
    apply Compatible.diag
  · intro t t' i j _
    rw [broadcast_apply x i, broadcast_apply x (i.trans j), ← a.via_via i j]
    apply Sends.diag

/-!
### Groups
-/

/-- Vertices required in a group: mandatory (packed or marked) or positive-layer. -/
def spine (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : Finset ℝ :=
  A.U ∪ m ∪ Y.V.filter fun i => (z i).lev ≠ 0

/-- Free (layer-zero and optional) positions use the top representative. -/
def Basic (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : Prop :=
  ∀ i, i ∉ spine m A z → z i = Y.last

/-- Free vertices of a group (optional, layer zero). -/
def holes (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : Finset ℝ :=
  Y.V \ spine m A z

def offset (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : ℝ → Window :=
  z.offsets A (holes m A z)

lemma mem_spine :
    i ∈ spine m A z ↔ (i ∈ A.U ∨ i ∈ m) ∨ i ∈ Y.V ∧ (z i).lev ≠ 0 := by
  simp only [spine, Finset.mem_union, Finset.mem_filter]

lemma packed_spine : A.U ⊆ spine m A z :=
  fun _ h => mem_spine.mpr (.inl (.inl h))

lemma mark_spine : m ⊆ spine m A z :=
  fun _ h => mem_spine.mpr (.inl (.inr h))

lemma hole_lev (h : i ∈ holes m A z) : (z i).lev = 0 := by
  obtain ⟨v, q⟩ := Finset.mem_sdiff.mp h
  by_contra hn
  exact q (mem_spine.mpr (.inr ⟨v, hn⟩))

/-!
### Individual readings
-/

lemma On.live (h : On k s o A z) :
    (Y.fielding f).Live (z.slot A s) :=
  ⟨h.face, h.packed A.mem⟩

/-- Kernel of the principal reading at full depth. -/
def whole (a : Arena C (Y.fielding f)) (s : Finset ℝ) (A : Pack Y) (z : Tile Y) :
    Submodule (R C) (a.E s) :=
  LinearMap.ker (a.read (z.slot A s) ⊤)

/-- The principal reading lies in the simultaneous kernel: after
lowering one window to its predecessor sum (or to zero for a free leaf in F)
it vanishes at assigned depth. -/
def Dies (a : Arena C (Y.fielding f)) (k : Dial Y) (s : Finset ℝ) (A : Pack Y)
    (z : Tile Y) (F : Finset ℝ) (x : a.E s) : Prop :=
  a.Clear (z.slot A s) (z.offsets A F) (z.depth A (k A) f) x

lemma sub_mem_whole : x - y ∈ whole a s A z ↔
    a.read (z.slot A s) ⊤ x = a.read (z.slot A s) ⊤ y := by
  rw [whole, LinearMap.mem_ker]
  rw [map_sub, sub_eq_zero]

lemma Key.mono (le : k ≤ k') (h : Key k o A z) : Key k' o A z where
  play := h.play.up (le A)
  shade e := (h.shade e).up (Dial.wider le A).h

lemma On.mono (le : k ≤ k') (h : On k s o A z) : On k' s o A z where
  toKey := h.toKey.mono le
  face := h.face
  packed := h.packed
  off := h.off

lemma keys_finite (g : k.Good f) : {z | Key k o A z}.Finite :=
  (Tile.finite_play _ g).subset fun _ (h : Key ..) => h.play

lemma On.root (h : On k s o A z) : A.r ∈ s :=
  h.packed A.mem

lemma On.layer' (g : k.Good f) (h : On k s o A z) {F : Finset ℝ} :
    (Y.fielding f).Layer (z.slot A s) (z.offsets A F) (z.depth A (k A) f) :=
  h.play.layer g h.face h.root _

lemma On.ok (g : k.Good f) (h : On k s o A z) :
    (Y.fielding f).Ok (z.slot A s) (z.depth A (k A) f) :=
  (h.layer' g (F := ∅)).toOk

end Echo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
