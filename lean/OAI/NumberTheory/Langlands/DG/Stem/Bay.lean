module
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

public import OAI.NumberTheory.Langlands.DG.Stem.Phase
public import OAI.NumberTheory.Langlands.UltraStable
public import OAI.NumberTheory.Langlands.BUP.UltraAPI

/-!
# The outer quotient of the germ category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


open Limits

variable {I : Type} {U : UFrame I}

/-- Yearwise stable category and price. -/
structure Bay (U : UFrame I) where
  C : I → DGCat.{0}
  [stable : ∀ i, Stable (C i)]
  P : BUP.Prices C

attribute [instance] Bay.stable

namespace Bay

variable (b : Bay U)

abbrev germ := Stem U.f b.C
abbrev series := BUP.series U b.P
abbrev Bulk (X : b.germ.Obj) := b.series.Bulk X
def Gone (X : b.germ.Obj) := b.Bulk X ∧ b.series.Neg X

lemma bulk_stable : b.germ.triCat.Stable b.Bulk :=
  TriCat.Stable.of_susp (b.series.bulk_isZero ((zero_iff _).mp (isZero_zero _)))
    (fun t => b.series.bulk_susp_iff (susp_year t))
    (fun t => b.series.bulk_ext (ext_year t))

private lemma ret {T : TriCat} (s : Cuts T) {x y : T} (r : Retract x y) {a b}
    (h : s.Ioc a b y) : s.Ioc a b x := by
  refine ⟨s.high_of_orth ?_,s.low_of_orth ?_⟩
  · intro z l f
    rw [← Category.id_comp f, ← r.retract, Category.assoc, s.orth h.1 l (r.r ≫ f), comp_zero]
  · intro z l f
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc, s.orth l h.2 (f ≫ r.i), zero_comp]

lemma gone_thick : b.germ.triCat.Thick b.Gone where
  toStable := by
    apply TriCat.Stable.of_susp
    · exact ⟨b.series.bulk_isZero ((zero_iff _).mp (isZero_zero _)),
        b.series.neg_isZero ((zero_iff _).mp (isZero_zero _))⟩
    · intro _ _ t
      exact and_congr (b.series.bulk_susp_iff (susp_year t)) (b.series.neg_susp_iff (susp_year t))
    · intro _ _ _ t h k
      exact ⟨b.series.bulk_ext (ext_year t) h.1 k.1,b.series.neg_ext (ext_year t) h.2 k.2⟩
  retract {x y} r h := by
    have s : ∀ᶠ i in U.f, Nonempty (Retract (x i) (y i)) := by
      filter_upwards [year_comp r.i r.r,year_id x] with i t e
      exact ⟨⟨year r.i i,year r.r i, t.symm.trans ((congrArg (fun f => year f i) r.retract).trans e)⟩⟩
    have k : ∀ᶠ i in U.f, (b.series.d i).mass (x i) ≤ (b.series.d i).mass (y i) :=
      s.mono fun i r => (b.series.d i).mass_le_of_retract r.some
    obtain ⟨⟨⟨a,c,t⟩,⟨m,v⟩⟩,n⟩ := h
    exact ⟨⟨⟨a,c,(s.and t).mono fun i h => ret _ h.1.some h.2⟩, ⟨m,(k.and v).mono fun _ h => h.1.trans h.2⟩⟩,
      squeeze_zero' (.of_forall fun i => (b.series.d i).mass_nonneg _) k n⟩

/-- Ambient quotient (not itself priced). May include objects without a
uniform phase band. -/
abbrev sky := b.germ.quot b.Gone

abbrev sail := b.germ.quotient b.Gone

lemma verdier [RoofLaw] : IsVerdier b.Gone b.sail := b.germ.quotient_verdier _ b.gone_thick

abbrev standard := BUP.now U b.C b.P
abbrev matchNow := BUP.matches_now U b.C b.P

/-- Finite-bulk quotient, priced. -/
abbrev sea := b.standard.cat

end Bay
end OAI.NumberTheory.Langlands.DG.Stem
