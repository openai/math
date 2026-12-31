module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tuning

/-!
# Coefficient action (P9 reconstruction, changed model)

Claim (`Conduct`): the equation on the allowed ports transports
along coefficient intertwiners, by the actual matrix on all prefix
coordinates. This is for a **single** edge between two distinct
vertices. The *level* must be tiny (see `X.Level`); this includes
the slow level used for the solution space (`auditorium`).
The claim also includes action on actual solutions.

"Transports" only requires one direction: if the equation holds, so
on the transported pair. To detect the equation, one can thus e.g.
use action in both directions, along a matrix with left inverse
(assuming both act, as in the mode→packet insertions with their left
inverses: see `Glyph.lean`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  {I J : Type} [Fintype I] [Fintype J]
  (B : Braid D dye) (T : TanShift D.E)

abbrev stage (d : Desk K) (r : Echo.Radar K I) (v : X.Level) :=
  X.music (d.orchestra B T r) v

/-- Port at one vertex: allowed streams. -/
abbrev port (d : Desk K) (r : Echo.Radar K I) (v : X.Level) (x : ℕ) :=
  (stage B T d r v).tune x

/-- All notes of one tune, broken out by depth and coefficient index. -/
def notes (d : Desk K) (r : Echo.Radar K I) (v : X.Level) (x : ℕ) :
    (port B T d r v x).tame →ₗ[T.target.R]
      ∀ k, I → (B.cloud T (d.page x k)).tame where
  toFun u k := ACloud.piFinite _ ⟨_, (stage B T d r v).tune_eval u.property k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma notes_apply (d : Desk K) (r : Echo.Radar K I) (v : X.Level) (x u k i) :
    (notes B T d r v x u k i).val = u.val k i := rfl

lemma notes_injective (d : Desk K) (r : Echo.Radar K I) (v : X.Level) (x) :
    Function.Injective (notes B T d r v x) := by
  intro u v h
  refine Subtype.ext (funext fun k => funext fun i => ?_)
  exact congrArg (fun f => (f k i).val) h

def PlaysThrough (d : Desk K) (r : Echo.Radar K I) (s : Echo.Radar K J)
    (M : Matrix J I ℝ) : Prop :=
  -- There's an action on ports at all levels...
  (∀ v : X.Level,
    ∃ f : ∀ x, (port B T d r v x).tame →ₗ[T.target.R] (port B T d s v x).tame,
      -- by M on notes,
      (∀ x, Tuning (notes B T d r v x) (notes B T d s v x) M (f x)) ∧
      -- transporting the equation on each edge when at a tiny level.
      (v.tiny → ∀ x y, x ≠ y → ∀ l : Label K, l.Valid →
        ∀ (u : (port B T d r v x).tame) (w : (port B T d r v y).tame),
          (d.orchestra B T r).Eqn x y l u.val w.val →
          (d.orchestra B T s).Eqn x y l (f x u).val (f y w).val)) ∧
  -- And on solutions for any choice of active axes.
  ∀ A, Sounds (d.chord B T r A) (d.chord B T s A) M

/-- Action of intertwiners by matrices on actual data.
Here `X`, `Y` are the raw matrix-valued functions used in the
experiments; thus intertwining is the condition
`∀ z, Y z * M = M * X z`.
Quantifies over all desks with `d.Plays D S`. -/
def Conduct (R : Rates K) (S : Finset (Place ℚ))
    (X : TimeGroup K → Matrix I I ℝ) (Y : TimeGroup K → Matrix J J ℝ) : Prop :=
  ∀ M : Matrix J I ℝ, (∀ z, Y z * M = M * X z) →
    ∀ d : Desk K, d.Plays D S →
      PlaysThrough B T d ⟨R, S, X⟩ ⟨R, S, Y⟩ M

variable {B T} {d : Desk K} {r : Echo.Radar K I} {s : Echo.Radar K J}
  {A C : Finset ℕ} {M : Matrix J I ℝ}

/-! A couple of ways to read the action. -/

/-- Action on solutions acts on their actual components. -/
theorem serves {f} (hf : Tuning (d.chord B T r A) (d.chord B T s A) M f)
    {x g} (hg : Tuning (notes B T d r .slow x) (notes B T d s .slow x) M g) (u) :
    (d.concerto B T s).hallTag A (tests 0.06) x (f u) =
      g ((d.concerto B T r).hallTag A (tests 0.06) x u) := by
  apply notes_injective B T d s .slow x
  funext k
  erw [hg]
  exact hf u (x,k)

/-- When recovering by restriction (`keep`), compatibility
(e.g. with complex structure). -/
theorem preserves_keep {f} (hf : Tuning (d.chord B T r A) (d.chord B T s A) M f)
    {g} (hg : Tuning (d.chord B T r C) (d.chord B T s C) M g)
    {u v} (h : (d.concerto B T r).keep C u.val = v.val) :
    (d.concerto B T s).keep C (f u).val = (g v).val := by
  funext x
  have old := congrFun h x
  rw [Concerto.keep_apply] at old ⊢
  split at old
  · rw [ite_eq_left (by assumption)]
    funext k j
    have agree : d.chord B T r A u (x,k) = d.chord B T r C v (x,k) :=
      funext fun i => Subtype.ext (congrFun (congrFun old k) i)
    have step : d.chord B T s A (f u) (x,k) = d.chord B T s C (g v) (x,k) := by
      rw [hf, hg, agree]
    exact congrArg (fun z => (z j).val) step
  · rw [ite_eq_right (by assumption)]
    funext k j
    have agree : d.chord B T r C v (x,k) = 0 :=
      funext fun i => Subtype.ext (congrFun (congrFun old.symm k) i)
    have step : d.chord B T s C (g v) (x,k) = 0 := by
      rw [hg, agree, mix_zero]
    exact congrArg (fun z => (z j).val) step.symm

/-- Restrict by keeping a subset of active axes, as an iso
respecting endomorphisms tuned to a common matrix
(e.g., the coefficient's i-action for complex coefficients).

Here stated for the standard (`auditorium`) solutions; under
`Recovery`, this actually covers other levels, spans, etc.,
by the literal equality of solution submodules
`X.Recovery.change_level`. -/
theorem restrict (h : X.Recovery (d.orchestra B T r))
    (sub : C ⊆ A) (many : 2 ≤ C.card) :
    ∃ e : ((d.orchestra B T r).auditorium A).tame ≃ₗ[T.target.R]
            ((d.orchestra B T r).auditorium C).tame,
      (∀ z, (e z).val = (d.concerto B T r).keep C z.val) ∧
      ∀ M f g,
        Tuning (d.chord B T r A) (d.chord B T r A) M f →
        Tuning (d.chord B T r C) (d.chord B T r C) M g →
        ∀ z, e (f z) = g (e z) := by
  have b := h.bijOn sub many
  refine ⟨LinearEquiv.ofBijective (((d.concerto B T r).keep C).restrict b.mapsTo)
      b.bijective, fun _ => rfl, ?_⟩
  intro _ _ _ hf hg z
  exact Subtype.ext (preserves_keep hf hg rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
