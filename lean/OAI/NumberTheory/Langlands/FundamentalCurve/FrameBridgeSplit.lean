module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentScope.ScopeExt

/-!
# Access to split gauge with a RunnerBoost
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED Spec
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {L : ℝ} {I : Type} {U : UFrame I}
  {R T S : Arith} {P : PrimePlaces R} {t : Tape P L}
  {Q : PrimePlaces S} {t' : Tape Q L}
  {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
  {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S} {sT : Scalar T}

lemma RunnerBoost.scope {p : Passage U (fun _ => R) T} (b : RunnerBoost p l m s sT l' m' s')
    (hR : R.DescentScope) (ec : ∃ Λ, S.EC Λ) : S.DescentScope := by
  obtain ⟨d⟩ := b.runner.diag
  exact hR.extension b.k d.strong ec.choose_spec

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [ClearSplitAPI] [Division] [FrameAPI]
    [Full T] {X : T.B} {r : Label (X ⊗ₒ X) (Rotation V)}

lemma RunnerBoost.splitsLater {p : Passage U (fun _ => R) T} (b : RunnerBoost p l m s sT l' m' s')
    (hR : R.DescentScope) (ec : ∃ Λ, S.EC Λ) (hr : Edge r) : SplitsLater r := by
  have := ec.choose_spec.full
  exact hr.splitsLater b.g b.diag.strong (b.scope hR ec)

theorem FrameBridge.splitsLater [BoostAPI] [U.CI] [Trimmed T]
    (hR : R.DescentScope)
    (h : l.RunSetup m) (hs : s.Valid)
    {W : Arith} {j : Map T W} (a : ALim U (fun _ => R) j)
    (hT : ∀ x, a.pass.unit.mor a.pass.unit (fun _ => s x) = sT x)
    (hr : Edge r) :
    SplitsLater r := by
  obtain ⟨_,_,_,_,_,_,ec,⟨b⟩⟩ := BoostAPI.exists_boost h hs a hT
  exact b.splitsLater hR ec hr

end OAI.NumberTheory.Langlands.FundamentalCurve
