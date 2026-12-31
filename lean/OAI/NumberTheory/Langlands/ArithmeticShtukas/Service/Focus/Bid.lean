module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Camera

/-!
# Continuous bids in a fixed terrain
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Service

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]

variable {I : Type} {U : UFrame I} {R : RGov g K L} {D : Depot L}
variable {P : Nat.Primes} {g' : FieldSetup F} (Q : Service g' L P)
variable {y : ℕ → g'.QuakeShape}
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

def Focus (a : E → Q.film.Tariff D) (A B : Face) (t : Terrain Q.scope y) : Prop :=
  ∃ d k, ∀ w : ℝ, 1 ≤ w → Rush.Film.Camera a A B t w d k

theorem Focus.bid [Price.InitialAPI] [Lab.BookLaw]
    {Q : Service g' L P} {a : E → Q.film.Tariff D} {A B : Face} {t : Terrain Q.scope y}
    (h : Q.Focus a A B t)
    (r : Q.RHitch R) (c : I → Multiplier)
    (i : R.Pad U) (Y : (R.hub D A i).C.Obj) :
    ∃ f : E →L[ℂ] ℂ, ∀ u, f u = Q.rClaim r (a u) c A B (fun _ => t) i Y := by
  obtain ⟨d,k,b⟩ := h
  exact Rush.Film.camera_collect
    (a := a) (A := A) (B := B) (T := fun _ => t) (d := d) (k := k)
    ((Draw.wide U c).mono fun _ hw => b _ hw) (Q.rMeter r U c) i Y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
