module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Projection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reads
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Pocket

/-!
Passing a campaign through to fees.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Rush Filter Topology

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I}
variable {S : Script}

variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (Rush.stage V)}

variable {q : Film l L S}
variable {d : q.Dials} {s : ℕ → ℕ} {F : Face}
variable {T : J → Terrain l y} {W : J → ℝ}
variable [Serre.Available.{0}] {D : Depot L}

variable {γ : TempoBand (Rush.stage V)}
variable {k : Shift x b (q.finalYears W)} {e : x.Buttons}
variable {i : R.Pad U} {A : R.Patch} {β : TempoBand U} {r : Face → ℝ}
variable [Lab.BookLaw] [Theme.GrowLaw] [CableKit]

lemma reads_collect (dl : D.Law)
    (h : q.Finale β γ e d s A F T W k r) (hi : A.Fits β F F i) (hr : r F = 1)
    {a : q.Tariff D} (ha : a.Pocket V F F T W) :
    Reads q D e d s F T W k i (a.fees F F T W) (a.collect F F T W k i) := by
  have st := h.active.stock dl h.sunrise.nonempty le_rfl
  exact ⟨ha.cash,_, hr ▸ projects_direct dl.toBasicLaw h hi,
    fun X => quote_take st ha.cash ((q.direct D F F T W k i).h.obj X)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
