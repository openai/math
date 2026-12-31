module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.GmClass
public import OAI.NumberTheory.Langlands.LocalBasis
public import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Schemes are framed -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC Function

variable {S T : Site} {X Y U V : Spc}
variable {A B : CommAlgCat.{0} ℤ} {L M : Line X} {P : Family X} {Q : Family Y}

namespace Gm

/-- Zariski covers are étale covers. -/
lemma zarEt : zariski.Inclusion etale :=
  let h : ∀ {Y X : Spc} {u : Y ⟶ X}, zariski.Chart u → etale.Chart u :=
    fun hu => hu etale (fun _ hg => etChart hg.etale)
  ⟨h, fun hp => ⟨fun i => h (hp.chart i), hp.lift⟩⟩

def Window.ofPoint {x : X A} (e : L.Frame x) : Window L (ofPoint x) :=
  .ofFrame (fun y => e.map y rfl) (fun _ _ => e.map_map ..)

lemma framed_of (h : ∀ L : Line X, (Framed.family S L).Cover S) : Framed S X := by
  intro L M
  let P : Family X :=
    ⟨Framed.Index S L × Framed.Index S M, fun i => pb i.1.f i.2.f, fun i => pb.fst .. ≫ i.1.f⟩
  refine ⟨P, ⟨?_, ?_⟩, ⟨⟨fun i => i.1.win.res (pb.fst ..) rfl⟩⟩,
    ⟨⟨fun i => i.2.win.res _ (pb.condition ..).symm⟩⟩⟩
  · exact fun i => S.comp (S.fst _ i.2.chart) i.1.chart
  · intro p x
    obtain ⟨i, y, rfl⟩ := (h L).lift p x
    obtain ⟨j, z, e⟩ := (h M).lift p (y ≫ i.f)
    exact ⟨(i,j), pb.lift y z e.symm, rfl⟩

lemma framedZar (X : Spc) [IsScheme X] : Framed zariski X := by
  apply framed_of
  intro L
  refine ⟨Framed.Index.chart, fun (p : GeoFld) (x : spec p ⟶ X) => ?_⟩
  let z : (spec p).Pt := (ptSpec _).symm (IsLocalRing.closedPoint p)
  obtain ⟨A, y, hy, hz, ⟨b⟩⟩ := L.isLine.exists_chart_basis (ptMap x z)
  refine ⟨⟨_, _, zarChart hy, .ofPoint ⟨b.equivFun.trans (.funUnique ..)⟩⟩,
    hy.exists_lift x ?_⟩
  rw [range_ptMap_ofPoint]
  rintro _ ⟨z', rfl⟩
  rwa [show z' = z from (ptSpec _).injective (@Subsingleton.elim (PrimeSpectrum p) _ _ _)]

lemma framedEt (X : Spc) [IsScheme X] : Framed etale X :=
  (framedZar X).resite zarEt

end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
