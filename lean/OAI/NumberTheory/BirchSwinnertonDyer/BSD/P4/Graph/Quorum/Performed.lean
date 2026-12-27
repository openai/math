module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Common
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Whiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Voyage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Rectangle.Rectangle

/-!
# Relations and independence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum

open _root_.CategoryTheory CategoryTheory BSD.Common

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]

abbrev marks (Q : Quorum B Y ι) (p : Nat.Primes) :=
  fun i => (Q.ms i).z p

variable {Q : Quorum B Y ι}
    {b : ∀ p : Nat.Primes, Module.Basis ι ℚ_[p] (Y.tangent p)}
    {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} {k : h.Load}

lemma Smoke.sync (smo : Smoke b h k) (p q) : Y.obj.Frost p → Y.obj.Frost q :=
  (smo.frost q).mpr ∘ (smo.frost p).mp

open Rectangle Nest Depth

namespace Call.Load
variable (k) {κ : Type} [Fintype κ] (ms : κ → Marking Y) (w : κ → ℚ) (M : Matrix ι κ ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hm : ∀ i j, B.pool.wickCol (ms i) ≫ Q.atReal.row j = ((w i : ℝ) * M j i) • 𝟙 _)

include hw hm

omit [Fintype κ] in
private lemma periods : Periods (fun i => k.note (ms i)) w M := by
  obtain ⟨f, eq⟩ := h.flash k
  refine ⟨Prism.dim _, hw, fun j => ⟨f ≫ (Nest.arch B).map (Q.atReal.row j), fun i => ?_⟩⟩
  have e : (k.note (ms i)).arch ≫ f = (Nest.arch B).map (B.pool.wickCol (ms i)) :=
    eq _ ((ms i).entry h.entry) _ (k.sprout _)
  erw [← Category.assoc, e, ← Functor.map_comp, hm, Prism.map_smul, (Nest.arch B).map_id]
  rfl

lemma chorus_mono (li : LinearIndependent ℝ M.col) :
    Mono (k.chorus ms).toQ :=
  (k.periods ms w M hw hm).mono (eggs B κ) li

end Call.Load

/-- Arbitrary marks have common rational relations at finite places;
independence there can be detected via the archimedean columns too. -/
lemma Smoke.common (smo : Smoke b h k) {κ : Type} [Fintype κ]
    (ms : κ → Marking Y) (w : κ → ℚ)
    (z : ∀ p : Nat.Primes, κ → GalAbs ℚ → Y.obj.ι → ℚ_[p])
    (M : Matrix ι κ ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hz : ∀ p i, (ms i).z p = w i • z p i)
    (hm : ∀ i j, B.pool.wickCol (ms i) ≫ Q.atReal.row j = ((w i : ℝ) * M j i) • 𝟙 _) :
    CommonRelations z M.col ∧
    (LinearIndependent ℝ M.col → ∀ p : Nat.Primes, LinearIndependent ℚ_[p] (z p)) := by
  have periods := k.periods ms w M hw hm
  have chords (p) : Chords (fun i => k.note (ms i)) w p (z p) := by
    intro a
    refine (smo.chord p ms a).trans ?_
    simp only [hz, Rat.cast_smul_eq_qsmul]
  exact ⟨periods.common chords, fun li p => periods.independent (eggs B κ) li (chords p)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
