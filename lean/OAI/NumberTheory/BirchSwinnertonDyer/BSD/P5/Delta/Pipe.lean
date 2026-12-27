module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.PipeProof.PipeProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glass.Rebate

/-!
# Local cohomological comparison

The full categorical pipeline from a finite-stage Page to an Answer for
the analytically realized kernel. Includes the PM variant via
passing to entire propagators.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

namespace Source

open _root_.CategoryTheory CategoryTheory Limits P4.Rope Depth P3.Vol

variable {ι : Type} [DecidableEq ι] {k : Schedule ι} {P : Config}
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
variable {C : Type*} [Category* C] [Preadditive C]

section

universe w
variable [∀ a b : C, TopologicalSpace (a ⟶ b)]
variable [IsTopCat C]
variable {R : Type} [AddCommMonoid R] [SemilatticeSup R] [Subsingleton R]
    {S : WSys.{w} C R} [S.Law]
variable {K : Sys P (DCat S)} {L : Ledger k (DCat S)} {t : Track k}

theorem responds (s : Source K L t) (p : Page L)
    (F : DCat S ⥤ D) [F.Additive] : s.Responds p F := by
  exact PipeProof.responds s p F

end

variable [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {K : Sys P (PMCat C)} {L : Ledger k (PMCat C)} {t : Track k}

theorem respondsPM (s : Source K L t) (p : Page L)
    (F : EntCat C ⥤ D) [F.Additive] : s.Responds p (PMCat.entire C ⋙ F) := by
  have r : Retains (PMCat.entire C) :=
    ⟨fun _ h => h,fun _ _ _ h => h,fun _ h => h,fun _ _ h => h⟩
  exact via r ((s.map r).responds (p.map _) F)

end Source

end
end BSD.P5.Delta


/-! ## Application interface

Two independent constructions on a ledger:

* Phase test and crystalline reading.
* Installation of the analytic system.

The former determines a Frobenius action on the reference box. With
the latter one gets the cohomological comparison.
-/

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {A E : Type*} [Category* A] [Category* E] [Preadditive A] [Preadditive E]
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]

open P4.Rope P3.Paired

variable {L : Ledger k A} {H : A ⥤ E} {dty : Duty A} (g : Glass L H dty)

namespace Glass

variable [H.Additive] [H.Faithful]

variable {G : A ⥤ PropCat C} [G.Additive] {σ : (L.map (castStatic G)).Steps}

theorem adjusted (h : Tempo G L σ dty) :
    ∃ q : Page (twirl G L σ),
      q.rot (Desk.reference k) 1 = (castStatic G).map g.frob ≫ stamp _ k.l ∧
      ∀ α, g.Compatible α → q.Compatible (α.map (castStatic G)) := by
  exact let ⟨q,r,c⟩ := g.rebate h; ⟨q,r _,c⟩

end Glass

variable {B : Type*} [Category* B] [Preadditive B]

abbrev fly (W : EntCat C ⥤ B) := PMCat.entire C ⋙ W

abbrev transit (G : A ⥤ PropCat C) (W : EntCat C ⥤ B) := castStatic G ⋙ fly W

abbrev localFactor (G : A ⥤ PropCat C) (W : EntCat C ⥤ B)
    {X : A} (φ : X ⟶ X) (l : ℝ) :=
  𝟙 _ - (fly W).map ((castStatic G).map φ ≫ stamp _ l)

variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
variable {P : Config} {K : Sys P (PMCat C)} {t : Track k}
variable {G : A ⥤ PropCat C} [G.Additive] [H.Additive] [H.Faithful]
  {σ : (L.map (castStatic G)).Steps}

/-- Full application theorem. In an additive realization where the local
factor is mono, kernel cohomology has the predicted answer, compatibly
with all operators compatible with the test and with the source. -/
theorem answer (h : Tempo G L σ dty) (s : Source K (twirl G L σ) t)
    (W : EntCat C ⥤ B) [W.Additive] (x : (program P).Raw (K.map (fly W)))
    (F : B ⥤ D) [F.Additive] :
    Mono (F.map (localFactor G W g.frob k.l)) →
    ∃ j : Answer (F.map (localFactor G W g.frob k.l)) (Curve (x.pair.map F)),
      ∀ α f, g.Compatible α → s.Compatible (α.map (castStatic G)) f →
        j.Compatible (F.map ((transit G W).map α.pin))
          (onCurve (Pair.mapHom F (x.arrow x (f.map (fly W))))) := by
  obtain ⟨q,r,c⟩ := g.adjusted h
  rw [localFactor,F.map_sub,F.map_id,← r]
  intro m
  obtain ⟨j,e⟩ := s.respondsPM q (W ⋙ F) m (x.map F)
  refine ⟨j,fun α f u w => ?_⟩
  rw [x.map_arrow]
  exact e (α.map (castStatic G)) f (c α u) w

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
