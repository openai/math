module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Owns.OwnAPI

/-!
# Tests at a concert without bounds

Two setups: one solution, blind at some axis; two solutions,
both blind at one axis and with matching pages at another.
Test: shave pulse, resp. difference of matched dawn pulses.
The predicates are stable and tests are equivariant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Studio Scale Gait
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)
  {J : Type} [Fintype J] (r : Echo.Radar K J) (d e : Desk K)

local notation:max "concert " d:arg => Desk.concerto d B T r

def lane (x) (j : J) : (concert d).Score →ₗ[T.target.R] d.Ray B T x where
  toFun z k := z x k j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shade (x : ℕ) (t : ℝ) (k : ℕ) (j : J) :
    (concert d).Score →ₗ[T.target.R] B.Plot T (d.pad x (d.flush x t)) :=
  (d.slicer (B.cut T) x (d.flush x t) (d.run k)).comp
    ((LinearMap.proj k).comp (lane B T r d x j))

def light (x : ℕ) (t : ℝ) (j : J) :
    (concert d).Score →ₗ[T.target.R] B.Plot T (d.sun x t) :=
  (d.crop B T x t).comp (lane B T r d x j)

def glimmer (x : ℕ) (t t' : ℝ) (j : J) :
    (concert d).Score × (concert e).Score →ₗ[T.target.R] B.Plot T (e.sun x t') :=
  (B.rise T _ _).comp ((light B T r d x t j).comp (.fst _ _ _)) -
    (light B T r e x t' j).comp (.snd _ _ _)

def dark (x : ℕ) : Set (concert d).Score :=
  {z | ∀ j, d.Blind B T x (fun k => z x k j)}

def dusk (x y : ℕ) : Set ((concert d).Score × (concert e).Score) :=
  {z | z.1 ∈ dark B T r d x ∧ z.2 ∈ dark B T r e x ∧
    ∀ k j, B.rise T _ _ (z.1 y k j) = z.2 y k j}

lemma stable_dark (x : ℕ) : T.target.Stable (dark B T r d x) := by
  intro m z hz j
  exact (hz j).smul m

lemma stable_dusk (x y : ℕ) : T.target.Stable (dusk B T r d e x y) := by
  intro m z hz
  refine ⟨stable_dark B T r d x m hz.1, stable_dark B T r e x m hz.2.1, fun k j => ?_⟩
  let f := B.rise T (d.page y k) (e.page y k)
  exact (T.target.equivar_linearMap f m (z.1 y k j)).trans
    (congrArg (m • ·) (hz.2.2 k j))

variable {B T r d} {x : ℕ}

lemma compatible_clips {z : (concert d).Score}
    (co : (concert d).Compatible (z x)) (j : J) :
    d.Clips B T x (fun k => z x k j) := by
  intro i k h; exact congrFun (co h) j

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
