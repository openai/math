module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Room
public import OAI.NumberTheory.Langlands.StepAction

/-!
# Physical boards

Given a 'full ring' and price and a notion of finite support in the base, we
define the space D of finitely supported physical inputs on the board, and
similarly on full principal opens. These are subspaces (not necessarily closed)
of a single Hilbert space P. The property HaveRaw realizes each such subspace
in harmonic sections via approximating sequences; thus producing the Room
used for the recovery proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Filter Topology

/-- Physical data on a test R. `total` usually the localization at elements
full in some pool. `words` for control of supports to pack after merging. -/
structure Board {k : Type} [Field k] [Points k] (R : CommAlgCat.{0} k) where
  d : Deco R
  words : Set (Set R)
  total : CommAlgCat.{0} k
  inc : R ⟶ total
  q : RatPSD (Phi total)
  [turn : q.TurnInvariant]

attribute [instance] Board.turn

namespace Board

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable (B : Board R)

/-- Full open test: usually id or principal. -/
structure Open where
  S : CommAlgCat.{0} k
  dec : Deco S
  map : R ⟶ S
  into : S ⟶ B.total

abbrev P := B.q.H

def Full (x : R) := IsUnit (B.inc x)

abbrev whole : B.Open := ⟨R, B.d, 𝟙 _, B.inc⟩

abbrev patch (x : R) (h : B.Full x) : B.Open :=
  ⟨_, Patch B.d x, toAway R x, (principal_toAway R x).lift B.inc h⟩

namespace Open

open scoped TensorProduct

variable {B} (V : B.Open)

/-- Point supported on A: a semantic condition, determined under all maps
restricting to A. -/
def On (A : Set R) (p : Phi V.S) : Prop :=
  ∀ ⦃T : CommAlgCat.{0} k⦄ (f g : V.S ⟶ T),
    (∀ x ∈ A, f (V.map x) = g (V.map x)) → Phi.map f p = Phi.map g p

/-- Power bounded points. -/
abbrev Pb : Submodule ℚ (Phi V.S) :=
  LinearMap.range (Phi.map V.dec.inc)

/-- Physical reading. -/
def val : Phi V.S →ₗ[ℚ] B.P := B.q.of.comp (Phi.map V.into)

/-- Approximating sequence. -/
structure Represents (a : ℕ → Phi V.S) (x : B.P) : Prop where
  written : ∃ A ∈ B.words, ∀ n, V.On A (a n)
  pb (n) : a n ∈ V.Pb
  lim : Tendsto (fun n => V.val (a n)) atTop (𝓝 x)

/-- Physical inputs (on words). -/
def D : Submodule ℂ B.P :=
  Submodule.span ℂ {x | ∃ a, V.Represents a x}

lemma Represents.mem {a x} (h : V.Represents a x) : x ∈ V.D :=
  Submodule.subset_span (show x ∈ {x | ∃ a, V.Represents a x} from ⟨_, h⟩)

/-- `raw` sends physical inputs to harmonic sections; specified via symbols. -/
def Sends (f : V.D →ₗ[ℂ] V.dec.O) : Prop :=
  ∀ (a : Symbol V.dec) (x : V.D), V.Represents a x →
    f x = Expr.realize (1 ⊗ₜ[ℚ] a)

@[no_expose] def raw : V.D →ₗ[ℂ] V.dec.O := Classical.epsilon V.Sends

structure Raw : Prop where
  repr (x : V.D) : ∃ a, V.Represents a x
  symbol {a x} : V.Represents a x → IsSymbol V.dec a
  has : ∃ f, V.Sends f

lemma Raw.sends {V : B.Open} (h : V.Raw) : V.Sends V.raw :=
  Classical.epsilon_spec h.has

lemma Raw.exists_symbol {V : B.Open} (h : V.Raw) (x : V.D) :
    ∃ a : Symbol V.dec, V.Represents a x := by
  obtain ⟨a,ha⟩ := h.repr x
  exact ⟨⟨a, h.symbol ha⟩, ha⟩

end Open

structure HaveRaw : Prop where
  base : B.whole.Raw
  patch (x h) : (B.patch x h).Raw
  lcq : B.q.IsLCQ

variable {B}

/-- The room for recovery. -/
@[implicit_reducible] def HaveRaw.room [RatPSD.StepAction] (h : B.HaveRaw) : Room B.d where
  P := B.P
  act := h.lcq.action.comp (Steps.map (loc B.inc))
  D := B.whole.D
  raw := B.whole.raw
  Full := B.Full
  DL x hx := (B.patch x hx).D
  rawL x hx := (B.patch x hx).raw

variable (B) (C : Board S)

/-- Board map. -/
structure Map where
  f : R ⟶ S
  ok : B.d.Hom C.d f
  g : B.total ⟶ C.total
  comm : B.inc ≫ g = f ≫ C.inc
  travel : B.P →L[ℂ] C.P
  travel_of (p) : travel (B.q.of p) = C.q.of (Phi.map g p)
  word (A) : A ∈ B.words → ∃ A' ∈ C.words, Set.MapsTo f A A'

namespace Map

variable {B C} (m : B.Map C)

lemma full {x} (h : B.Full x) : C.Full (m.f x) := by
  change IsUnit ((m.f ≫ C.inc) x)
  rw [← m.comm]; exact IsUnit.map m.g.hom h

/-- Map compatible on full opens. -/
structure Restricts {V : B.Open} {W : C.Open} (i : V.S ⟶ W.S) : Prop where
  ok : V.dec.Hom W.dec i
  comm : V.map ≫ i = m.f ≫ W.map
  into : V.into ≫ m.g = i ≫ W.into

lemma whole : Restricts (V := B.whole) (W := C.whole) m m.f := ⟨m.ok, (by simp), m.comm⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma patch (x h) : Restricts (V := B.patch x h) (W := C.patch _ (m.full h))
    m (awayMap m.f x) := by
  refine ⟨m.ok.away _, toAway_awayMap .., ?_⟩
  rw [← cancel_epi (toAway R x)]
  simp only [Board.patch, IsPrincipal.comp_lift_assoc, toAway_awayMap_assoc,
    IsPrincipal.comp_lift, m.comm]

namespace Restricts
variable {m} {V : B.Open} {W : C.Open} {i : V.S ⟶ W.S}
  (hi : Restricts (V := V) (W := W) m i)

include hi

lemma repr {a x} (h : V.Represents a x) :
    W.Represents (fun n => Phi.map i (a n)) (m.travel x) where
  written := by
    obtain ⟨A,hA,ha⟩ := h.written
    obtain ⟨A',hA',hf⟩ := m.word _ hA
    refine ⟨_, hA', fun n T f g hg => ?_⟩
    rw [← Phi.map_comp, ← Phi.map_comp]
    refine ha n _ _ (fun x hx => ?_)
    change f ((V.map ≫ i) x) = g ((V.map ≫ i) x)
    rw [hi.comm]; exact hg _ (hf hx)
  pb n := by
    obtain ⟨p, hp⟩ := h.pb n
    refine ⟨Phi.map hi.ok.pbMap p, ?_⟩
    rw [← Phi.map_comp, hi.ok.pbMap_inc, Phi.map_comp, hp]
  lim := by
    refine ((m.travel.continuous.tendsto x).comp h.lim).congr (fun n => ?_)
    simp only [Open.val, Function.comp_apply, LinearMap.comp_apply,
      m.travel_of, ← Phi.map_comp, hi.into]

lemma mem (h : V.Raw) (x : V.D) : m.travel x ∈ W.D := by
  obtain ⟨_, hx⟩ := h.repr x
  exact (hi.repr hx).mem

lemma raw [HaveOmega k] (h : V.Raw) (h' : W.Raw) (x : V.D) :
    W.raw ⟨_,hi.mem h x⟩ = hi.ok.omap (V.raw x) := by
  obtain ⟨a,hx⟩ := h.exists_symbol x
  rw [h.sends a x hx, hi.ok.omap_realize,
    h'.sends (Symbol.map hi.ok a) ⟨_,hi.mem h x⟩ (hi.repr hx)]
  simp

end Restricts

/-- Room transfer for a board map. -/
def transfer [HaveOmega k] [RatPSD.StepAction] (h : B.HaveRaw) (h' : C.HaveRaw) :
    h.room.Transfer h'.room where
  f := m.f
  good := m.ok
  travel := m.travel
  mem := m.whole.mem h.base
  raw := m.whole.raw h.base h'.base
  full := m.full
  memL x hx := (m.patch x hx).mem (h.patch _ _)
  rawL x hx := (m.patch x hx).raw (h.patch _ _) (h'.patch _ _)
  act c x := by
    change m.travel (h.lcq.action (Steps.map (loc B.inc) c) x) =
      h'.lcq.action (Steps.map (loc C.inc) (Steps.map (loc m.f) c)) (m.travel x)
    rw [h.lcq.action_map m.g h'.lcq m.travel_of]
    change h'.lcq.action (Steps.map (loc (B.inc ≫ m.g)) c) (m.travel x) = _
    rw [m.comm]; rfl

end Map
