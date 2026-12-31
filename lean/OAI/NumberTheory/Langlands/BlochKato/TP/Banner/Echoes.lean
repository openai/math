module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Laws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Test for real solutions by replay in zoom

`Echoes` tests a family of would-be solution columns indexed by H.
The input of such a column is an element of an Archimedean cloud;
the test asks about batched inputs. It wants alignment of prefixes,
actual zoom solutions, and (in singleton batch) independence in
a quantitative form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp Concerto
open scoped NNReal ENNReal

set_option autoImplicit false

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {L : ACloud E X} {C : Concerto E Amp.w} {H : Type} [Fintype H]

variable (act : Finset ℕ) (e : H → L.tame →ₗ[E.R] C.Score)

section

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable (L) in
abbrev input (U : Zoom E) (I : Batch) := row U I (fun _ => L.tame.subtype)

def Echoes {U : Zoom E} {I : Batch} (F : Cascade C U I) : Prop :=
  ∀ x : H → Chorus U I (fun _ => L.tame),
    (∀ i, input L U I (x i) ∈ U.ice (tray I fun _ => L) room) →
    ∃ q : H → ∀ s, F.Thread s,
      (∀ i, F.Lines act 0.06 (q i)) ∧
      (∀ i, F.Accepts (row U I (fun _ => e i) (x i)) (q i)) ∧
      (∀ i s k, Fine k → C.Low room (C.pre s k (row U I (fun _ => e i) (x i)))) ∧
      ((∀ n, Subsingleton (I n)) → ∑ i, q i = 0 → ∀ i,
        U.target.h {input L U I (x i)} (U.ice (tray I fun _ => L) pitch⁻¹) = 0)

end

/-- Batch replay at any epoch (it suffices to have some zoom). -/
def SameTune (P : Tactus C) : Prop :=
  ∀ {t : Unit} [Epoch t] (I : Batch),
    ∃ (U : Zoom E) (F : Cascade C U I), F.Flowing P ∧ Echoes act e F

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
