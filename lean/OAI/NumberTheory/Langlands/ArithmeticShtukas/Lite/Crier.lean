module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Settlement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Statics

/-!
# Racing with an active shelf

Plays annual packed at the table must be compatible with a
`Session` for the matching panel; pinnings later.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}
open Emission Lab
variable {Λ : Type}
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}

open SSP
variable [Finite Λ]

omit [Finite Λ] [Serre.Available] in
def rekey {X Y : Type} (P : Panel Λ X) (cmd : Y → Mor P.W P.W) : Panel Λ Y :=
  { P with play := cmd }

omit [Serre.Available] in
lemma rescore {X Y : Type} (P : Panel Λ X) (cmd : Y → Mor P.W P.W)
    (e : X → Y) (r : ∀ a, cmd (e a) = P.play a) (x : Λ → X) :
    (rekey P cmd).score (e ∘ x) = P.score x := by
  unfold Panel.score Panel.cone
  have h : (rekey P cmd).column (e ∘ x) = P.column x := by
    change bipro.lift (fun i => cmd (e (x i)) ≫ₐ P.u i) = _
    simp only [r]
    rfl
  rw [h]; rfl

namespace Ticker

variable {H : Ac.{0}} [Tensor H] {Ω : Store.{0}} {B : Stock H Ω}
variable (t : Ticker D o s q b Λ (Shelf B))
variable {field : J → Donor K}
variable (U : UFrame I) (V : UFrame J)
variable (ws : ∀ j, Wave g s q (field j) I) (hp : ∀ j, (field j).p ∉ g.S₀)

def race : Race Λ (dial U V) B :=
  fun j => (t.posted (ws j) U (hp j)).score

variable {t U V ws}
variable [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [BookLaw] [Price.InitialAPI]
variable [Arch.ServiceAPI]
variable [BUP.Law] [SplitLaw]

lemma source (s' : t.Sponsor) (book : ∀ j, t.Funded (ws j) U) :
    (t.race U V ws hp).Source :=
  ⟨t.C, t.a/4, div_pos s'.positive (by norm_num),
   .of_forall fun j => (report s' (book j)).2⟩

variable [Abel H] [Measured H] [TensorMeasured H]

lemma matched (s' : t.Sponsor) (book : ∀ j, t.Funded (ws j) U)
    {Δ : Type} {A : UFrame Δ} {v : B.F.Scales 1}
    (σ : Session ((dial U V).tableF A) B v) :
    let P := t.settlement hp ws U V A
    t.Outbound ws U V A ∧ P.price.Regular ∧ P.Capped t.C ∧
    ∀ cmd : Shelf σ.stock → Mor P.W P.W, (∀ a, cmd (entry σ a) = P.play a) →
      (t.race U V ws hp).Matches (t := σ) (rekey P cmd) := by
  obtain ⟨out, reg, cap, flow⟩ := dispatch s' book hp V A
  intro P
  refine ⟨out, reg, cap, fun cmd r x => ?_⟩
  change Tendsto _ _ (𝓝 ((rekey P cmd).score (entry σ ∘ x)))
  rw [rescore P cmd _ r]
  exact flow x
