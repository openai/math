module

public import OAI.NumberTheory.Langlands.BlochKato.Ordinary
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Fund

/-!
# Ordinary spectral recording

Pullback via spectral fund reserve.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Section
open scoped RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery} {M : F.Model}
variable [F.Sound] [Fam.AxisAPI] [Fam.RRAPI]

theorem Slate.records_spectral (S : Slate F L) (ha : F.Affine)
    (hd : DenseRange B.score.vec) (hs : ∀ k, (S.model k).Admissible)
    {d : F.Generic → B.score.Space} (he : ∀ k {x}, F.Regular x → (S.model k).spectral x = d x) :
    S.Records d S.chi :=
  S.records_spectral_of_reserve hs (fun k => Fam.Model.reserve_fund ha hd (hs k)) he

variable [Slate.API]

theorem Section.Fam.Model.Admissible.response (hm : M.Admissible)
    (ha : F.Affine) (hd : DenseRange B.score.vec) :
    F.Response M.spectral M.field := by
  let S : Slate F (fun _ => Lottery.unit) := ⟨fun _ => M⟩
  have h : S.Records M.spectral S.chi :=
    S.records_spectral ha hd (fun _ => hm) (by intros; rfl)
  exact (h.pull ⟨by intros; rfl, by intros; rfl⟩).response


theorem Section.Fam.Model.Admissible.field_eq (hm : M.Admissible)
    (ha : F.Affine) (hd : DenseRange B.score.vec)
    {N : F.Model} (hn : N.Admissible)
    (e : ∀ {x}, F.Regular x → M.spectral x = N.spectral x) :
    Set.EqOn M.field N.field F.free.pair.dom :=
  ((hm.response ha hd).congr e).unique (hn.response ha hd) F.trialFacts

end OAI.NumberTheory.Langlands.BlochKato
