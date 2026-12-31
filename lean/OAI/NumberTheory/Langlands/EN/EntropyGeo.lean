module

public import OAI.NumberTheory.Langlands.EntropyLabels
public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Entropy geometry: states and label gates

Base data common to generic and local geometries. See Paper 7,
wave-spaces `Wv:interface:geometry` and wave-entropy `Wflag:sec:EN1`;
Paper 1, specifications `realization:ordinary`. Labels need not be
additive; products are ordered pairs. We axiomatize the longitudinal
Euclidean factor by the exact squared-distance formula for translations.
No positivity assumption on the rate is needed (nonnegativity follows).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

/-- One entropy geometry: a symmetric tensor system of pointed complete
CAT(0) spaces, with temperature translations along Euclidean factors.
Field names are intended for *constructing* geometries; otherwise use the
API (`State`, `push`, `tens`, `warm`, `anchor`, ...).
-/
structure Geo (K : LabelKit) where
  carrier : Lab K → Type
  [metric (A : Lab K) : MetricSpace (carrier A)]
  [zero (A : Lab K) : Zero (carrier A)]
  complete (A : Lab K) : CompleteSpace (carrier A)
  cat (A : Lab K) : CAT0 (carrier A)
  unit : Subsingleton (carrier K.unit)
  act {A B : Lab K} : Gate A B → carrier A → carrier B
  prod {A B : Lab K} : carrier A → carrier B → carrier (A.prod B)
  rate : Lab K → ℝ
  translate {A : Lab K} : carrier A → ℝ → carrier A
  longitude {A : Lab K} : carrier A → ℝ

  act_refl {A} (x : carrier A) : act (.refl A) x = x
  act_trans {A B C} (e : Gate A B) (f : Gate B C) (x) :
    act (e.trans f) x = act f (act e x)
  act_zero {A B} (e : Gate A B) : act e 0 = 0
  dist_act {A B} (e : Gate A B) (x y) : dist (act e x) (act e y) = dist x y
  act_prod {A B C D} (e : Gate A C) (f : Gate B D) (x y) :
    act (e.prod f) (prod x y) = prod (act e x) (act f y)
  act_assoc {A B C} (x : carrier A) (y : carrier B) (z : carrier C) :
    act (Gate.assoc A B C) (prod (prod x y) z) = prod x (prod y z)
  act_swap {A B} (x : carrier A) (y : carrier B) :
    act (Gate.swap A B) (prod x y) = prod y x
  act_unit {A} (x : carrier A) : act (Gate.prodUnit A) (prod x 0) = x
  prod_zero (A B : Lab K) : prod (0 : carrier A) (0 : carrier B) = 0
  dist_prod {A B} (x x' : carrier A) (y y' : carrier B) :
    dist (prod x y) (prod x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2

  longitude_zero (A : Lab K) : longitude (0 : carrier A) = 0
  translate_add {A} (x : carrier A) (s t : ℝ) : translate (translate x s) t = translate x (s+t)
  dist_translate {A} (x y : carrier A) (t : ℝ) :
    dist (translate x t) y ^ 2 =
      dist x y ^ 2 + 2*t*(longitude x - longitude y) + t^2*rate A
  act_translate {A B} (e : Gate A B) (x t) :
    act e (translate x t) = translate (act e x) t
  translate_prod {A B} (x : carrier A) (y : carrier B) (t) :
    translate (prod x y) t = prod (translate x t) (translate y t)
  anchor_control {A B : Lab K} (e : Gate (A.prod B) (A.prod B))
      (he : ∀ a b, (e (a,b)).1 = a) (s t : ℝ) (h : t ≤ s) :
    act e (prod (translate 0 s) (translate 0 t)) = prod (translate 0 s) (translate 0 t)

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

/-- State space. This synonym is not an abbreviation, to help inference
in concrete geometries. If needed, change between `State G A` and the
underlying concrete type by definitional equality. -/
def State (G : Geo K) (A : Lab K) := G.carrier A

instance : MetricSpace (State G A) := G.metric A
instance : Zero (State G A) := G.zero A
instance : Nonempty (State G A) := ⟨0⟩
instance : CompleteSpace (State G A) := G.complete A
instance : CAT0 (State G A) := G.cat A
instance : Subsingleton (State G K.unit) := G.unit

/-- Cone condition for the generic geometry. -/
class IsCone (G : Geo K) : Prop where
  cone (A : Lab K) : CAT0Cone (State G A)

attribute [instance] IsCone.cone

/-- Pushforward along a gate (relabeling). -/
def push (e : Gate A B) (x : State G A) : State G B := G.act e x

/-- Tensor two states on separate registers. -/
def tens (x : State G A) (y : State G B) : State G (A.prod B) := G.prod x y

scoped infixr:70 " ⊗ₑ " => tens

/-- Temperature translation; add `t` to the temperature. -/
def warm (x : State G A) (t : ℝ) : State G A := G.translate x t

export Geo (rate)

/-- Anchor, the translate of zero. -/
def anchor (G : Geo K) (A : Lab K) (t : ℝ) : State G A := warm 0 t

/-- Longitude, or length. -/
def lon (x : State G A) : ℝ := G.longitude x

end OAI.NumberTheory.Langlands.EN
