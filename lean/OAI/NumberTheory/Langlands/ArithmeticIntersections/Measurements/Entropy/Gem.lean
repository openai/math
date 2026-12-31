module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Syntax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid.Frame

/-!
# K special starters

Cores of the two initializations. Also the constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Thin NumberField
open Real (log exp)
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Desk

section
open Real (exp)

variable {K : Type} [Field K] [NumberField K]

private lemma embeds_finite : Finite (K →+* ℂ) :=
  Finite.of_injective RingHom.toRatAlgHom (fun _ _ h => congrArg AlgHom.toRingHom h)

/-- Uniform archimedean bound. -/
lemma small_uniform {X : Type} [Finite X] (f : X → K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ x (σ : K →+* ℂ), ‖σ (f x)‖ ≤ exp W := by
  let : Finite (K →+* ℂ) := embeds_finite
  obtain ⟨b,h⟩ := (Set.finite_range (fun p : X × (K →+* ℂ) => ‖p.2 (f p.1)‖)).bddAbove
  exact ⟨max 0 b,le_max_left .., fun x σ => (h (Set.mem_range_self (x,σ))).trans
    ((le_max_right ..).trans (by linarith [Real.add_one_le_exp (max 0 b)]))⟩

end

/-- Constant for initialization. -/
def spread (g : Grid) :=
  Classical.choose (small_uniform (fun i => (g.basis i : g.F))) + log g.d


lemma spread_nonneg (g : Grid) : 0 ≤ spread g :=
  add_nonneg (Classical.choose_spec (small_uniform _)).1
    (Real.log_nonneg (by exact_mod_cast g.F.d_pos))

def seedFee (g : Grid) := 10 + spread g

lemma die_small (g : Grid) {N : ℕ} (hn : 0 < N) (x : g.Die N)
    (σ : g.F →+* ℂ) :
    ‖σ (x.val : g.F)‖ ≤ exp (log N + spread g) := by
  let h := small_uniform (fun i => (g.basis i : g.F))
  let f := σ.comp (algebraMap (𝓞 g.F) g.F)
  change ‖f x.val‖ ≤ _
  have hd : 0 < (g.d : ℝ) := by exact_mod_cast g.F.d_pos
  rw [← g.basis.sum_repr x.val,map_sum]
  have each (i) :
      ‖f (g.basis.repr x.val i • g.basis i)‖ ≤ N * exp (Classical.choose h) := by
    have xi := x.property i
    erw [g.coord] at xi
    rw [map_zsmul,norm_zsmul ℝ,Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast xi.1)]
    exact mul_le_mul (by exact_mod_cast xi.2.le) ((Classical.choose_spec h).2 i σ)
      (norm_nonneg _) (by positivity)
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => each i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,g.card,nsmul_eq_mul,
    Real.exp_add, Real.exp_log (by positivity),spread,Real.exp_add,Real.exp_log hd]
  exact le_of_eq (by ring)

end Desk

namespace Literal

open Desk

/-- Right (dir plus) or left (dir minus) outward facet,
specified as slope and positive multiple of the standard normal. -/
structure Bevel where
  slope : ℝ
  len : ℝ
  pos : 0 < len

structure Hood where
  side : Pole → Option Bevel
  lt : ∀ l h, side .minus = some l → side .plus = some h → l.slope < h.slope

namespace Hood

variable (C : Hood)

def cut : Set ℝ :=
  {x | ∀ d k, C.side d = some k → d.sign * (x - k.slope) < 0}

def arch := (slopeMeasure C.cut).toReal

abbrev Edge := {d // (C.side d).isSome}

def bevel (i : C.Edge) := (C.side i).get i.prop

def edge (i : C.Edge) : Entropy.Edge := ⟨i.val,(C.bevel i).slope⟩

def wall (o : Pole) (i : C.Edge) := (C.bevel i).len • (C.edge i).vec o

end Hood


variable [VerticalSystem]

structure Hilt (V : Venue) where
  ap : Apt V.N
  o : Pole
  hood : Hood
  P : Palette
  allowed : P.F ∈ V.fields

/-- Template. Only spark and marker (below) are special. -/
structure Gem (V : Venue) (I X : Type) extends Hilt V where
  band : I → Band
  root : I
  y : I → X → 𝓞 P.F
  fee : ℝ

namespace Gem

abbrev frame := Frame.seq 3

abbrev C := Fin 3

variable {V : Venue} {I X : Type} [Finite X] (g : Gem V I X)

def flag (i : I) : Pennant V C X :=
  let h := small_uniform (fun x => (g.y i x : g.P.F))
  ⟨g.ap,g.o,g.band i,1,g.P,g.allowed,X,id,g.y i,h.choose,h.choose_spec.1,
    fun σ x => h.choose_spec.2 x σ⟩

def duplicate (i : I) : Rod V C X :=
  ⟨g.ap,0,0,info id,[g.flag i],by simp [flag]⟩

section
omit [Finite X]

def back : Rod V C X := Rod.post (-g.o.sign • Dial.tick 0) (info id)

def wall (i : g.hood.Edge) : Rod V C X :=
  let z := g.hood.wall g.o i
  Rod.bare g.ap (z.re • Dial.tick 0) (z.im • Dial.tick 0) (info id)

def initial : Quiver V C X :=
  {Rod.post 0 (info id)} + ({g.back} + ∑ᶠ i, {g.wall i})

def forward := g.o.sign • Dial.tick (2 : C)

def port : Rod V C X := Rod.post g.forward (info id)

end

def quiver : Quiver V C X :=
  g.initial + (∑ᶠ i, {g.duplicate i}) + {g.port}


abbrev file [Nonempty X] : File V := ⟨frame,X,g.quiver,g.fee⟩

abbrev bundle [Nonempty X] : Bundle V :=
  ⟨g.file,g.port,by change _ ∈ g.quiver; simp [quiver],rfl⟩

end Gem

variable {V : Venue} {I : Type}

/-- Tagged box. -/
def Hilt.spark (h : Hilt V) (b : Band) (N : ℕ) : Gem V Unit (h.P.Die N) where
  toHilt := h
  band _ := b
  root := ()
  y _ := Subtype.val
  fee := h.hood.arch * ((1/b.a - 1/b.b)*log N + seedFee h.P.toGrid/b.a)

structure Mark (I : Type) where
  p : Nat.Primes
  n : I → ℕ
  a : I → ℝ
  root : I
  pos : ∀ i, 0 < n i
  ha : ∀ i, 0 < a i
  lt {i} : i ≠ root → a root < a i

namespace Mark

abbrev Word (I : Type) := Bool × (I → Bool)

variable (m : Mark I)

def Z (i) := m.n i * log m.p.val

structure Gap (G : ℝ) : Prop where
  one_le : 1 ≤ G
  big : 2*G ≤ m.Z m.root / 2
  fine (i) : i ≠ m.root → m.Z i + 2*G ≤ m.Z m.root / 2

def octave (i : I) : Band := ⟨m.a i,2*m.a i,m.ha i,by linarith [m.ha i]⟩

def symbol {R : Type*} [Semiring R] (i : I) (w : Word I) : R :=
  m.p.val ^ m.n i * w.1.toNat + (w.2 i).toNat

end Mark


/-- Marker; integer readings so the choice of field and basis does
not matter. -/
def Hilt.marker (h : Hilt V) (m : Mark I) (G : ℝ) : Gem V I (Mark.Word I) where
  toHilt := h
  band := m.octave
  root := m.root
  y := m.symbol
  fee := h.hood.arch *
    (m.Z m.root / (2*m.a m.root) + 100 * exp (-G) * ∑ᶠ i, 1 / m.a i)

/-- The promoted special stocks; one display for each special
initialization. Sparks can be restricted to selected fields,
bases, colors. All sensors (including the marker integer ones)
use a field in V.fields. -/
inductive SpecialStock (P : Set Palette) : Bundle V → Prop
| spark (h : Hilt V) (b : Band) (N : ℕ) (hp : h.P ∈ P) (hn : 0 < N) :
    letI := h.P.toGrid.die_nonempty hn
    SpecialStock P (h.spark b N).bundle
| marker {I : Type} [Finite I] (h : Hilt V) (m : Mark I) (G : ℝ) (hg : m.Gap G) :
    SpecialStock P (h.marker m G).bundle

def special (P : Set Palette) (F : File V) : Prop :=
  ∃ u, SpecialStock P u ∧ F = u.file

/-- Shape of a special promoted stock. -/
def Podium (u : Bundle V) : Prop :=
  u.file.A = Gem.frame ∧ u.port.code = info id

lemma SpecialStock.podium {P} {u : Bundle V} (h : SpecialStock P u) : Podium u := by
  cases h <;> exact ⟨rfl,rfl⟩

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
