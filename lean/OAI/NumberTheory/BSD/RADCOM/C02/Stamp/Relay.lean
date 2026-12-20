module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pi
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Hand

/-!
# Relay and picker rules

* Relay: rearrange the extra legs by a permutation controlled by a label
  readable at both marking sites.
* Picker: in some high power select a total-weight slice, losing little
  price per copy.

These two rules suffice for the direct sum law.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

/-- Project onto a slice. -/
@[instance_reducible] def slice {K R : Type} [Zero K] (g : Gen K R)
    (w : g.X → ℕ) (k : ℕ) : Gen K R :=
  g.set (Matrix.of fun r x => if w x = k then g.T r x else 0)

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

@[instance_reducible] def Decor.twirl (D : Decor τ) (g : Card K D L)
    (σ : g.X → Hom L L) : Card K D L :=
  g.set (Matrix.of fun r x => (D.rename (σ x) g).T r x)

def Hand.Relay (F : Hand s D) (a : ℝ) : Prop :=
  ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g →
    ∀ σ : ∀ i, (g i).X → Hom L L,
      (∀ᶠ i in S.u, (g i).view.Has 0 (σ i) ∧ (g i).view.Has (D.spot a) (σ i)) →
      F.val (fun i => D.twirl (g i) (σ i)) = F.val g

def Hand.Picker (F : Hand s D) : Prop :=
  ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g → Live S.u g →
    ∀ w : ∀ i, (g i).X → ℕ, (∃ N, ∀ i x, w i x ≤ N) →
    ∀ (ε : ℝ), 0 < ε →
      ∃ (n : ℕ), 0 < n ∧ ∃ k : ℕ,
        n • F.val g ≤
          F.val (fun i =>
            Gen.slice (D.pi (fun _ : Fin n => g i))
              (fun x => ∑ j, w i (x j)) k)
            + ↑(Money.cast s.u (n * ε))

class SliceAPI : Prop where
  direct {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
      {τ : Type} {D : Decor τ} {s : Spec S} {F : Hand s D}
      {a J : ℝ} (ha : 0 < a) (h : a ≤ J)
      (relay : F.Relay a) (picker : F.Picker) : F.Direct J
  picker {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
      {τ : Type} {D : Decor τ} {s : Spec S} {F : Hand s D}
      (raw : ∀ {L : Layout τ} (g : I → Card K D L), F.val g = s.ordinary D g) :
      F.Picker

end OAI.NumberTheory.BSD.RADCOM.Stamp
