module

public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Law.ObservePost
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ActionA.Functor

/-! Internal laws: basic properties. -/

public section

namespace OAI.NumberTheory.Langlands.ActionA

open Law

variable {A C D : Ac.{0}} [Tensor A] [Abel D] [Measured D]

theorem law_rk (T : ActionA D A) {X Y : D} (f : Mor X Y) :
    T.law.rk f = (len D).rk f :=
  (len D).respectsSplit.rk_internal T f

theorem law_mass (T : ActionA D A) (X : D) :
    T.law.mass X = len D X := by rw [TLaw.mass, law_rk, Length.rk_aid]

theorem balanced_law (T : ActionA D A) : IsBalanced T T.law :=
  (len D).respectsSplit.balanced_internal T

theorem IsRealizable.compatible [Abel A] [Measured A] {T : ActionA D A}
    (h : T.IsRealizable) : Compatible T T.law := ⟨h, T.balanced_law⟩

variable {S : ActionA C A} {T : ActionA D A}

theorem ModFun.pull_law (i : ModFun S T) :
    T.law.pull i = internal S (fun f => (len D).rk (i.map f)) := by
  refine (observeBi_iso i.isoMove).trans ?_
  funext t
  unfold observeBi internal Test.pair
  rw [← Fmt.map_pair]

theorem ModFun.pull_law_of_balanced (i : ModFun S T) {L : TLaw C A} (h : IsBalanced S L)
    (hr : ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (i.map f) = L.rk f) :
    T.law.pull i = L := by
  funext t
  rw [i.pull_law, internal, hr]
  exact (h t).symm

variable [Abel C] [Measured C]

theorem ModFun.scales_pull {i : ModFun S T} (h : i.toAF.Scales 1) :
    T.law.pull i = S.law :=
  (observeBi_iso i.isoMove).trans (observeBi_post_one h S.toBiAF)

end OAI.NumberTheory.Langlands.ActionA
