module

public import OAI.NumberTheory.Langlands.BlochKato.OrderRat
public import OAI.NumberTheory.Langlands.BlochKato.Headlines
public import OAI.NumberTheory.Langlands.MixedAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FRep.WeightsInd
public import OAI.NumberTheory.Langlands.DualityAPI
import OAI.NumberTheory.Langlands.FRep.Shapiro

/-!
# Reductions among order statements

* Mixed defects come from central ones.
* Central defects occur already over ℚ, by induction.
* Pass between order inequalities and formulas as needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open FRep

variable [PeriodRings] [LocalWDData]
variable {R : ℤ → ℤ → Prop}

def RatAllWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {V : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.HasWeight ι (-1) →
    R (V.hSelmer ∅) (V.ordL ι ∅)

theorem RatAllWith.centralWith [IndFrobAPI] [IndGeomAPI] [AnalyticOrders]
    (rat : RatAllWith R) : CentralWith R := by
  intro F _ _ p _ V ι hg hw
  let f := ClosureHom.of (algebraMap ℚ F)
  rw [← V.hSelmer_galInd_empty f, ← (hg.normalization ι).central_ind hw f]
  exact rat (hg.galInd f) (hw.galInd hg.finitelyRamified f)

section

variable [MixedDefect] [WeightFiltrationTheory]

theorem CentralWith.allOrdersWith
    (r : ∀ {a b a' b'}, b' - a' = b - a → R a b → R a' b')
    (cen : CentralWith R) : AllOrdersWith R := by
  intro F _ _ p _ X hg ι T
  obtain ⟨V,hg,hw,e⟩ := hg.reduce_order ι T
  exact r e (cen hg hw)

theorem Central.allOrders (cen : Central) : AllOrders :=
  CentralWith.allOrdersWith (by intros; omega) cen

end

theorem RatWith.equality (up : RatWith (· ≤ ·)) (lo : LowerRat) : RatWith Eq := by
  intro p _ V ι hg hs hw
  exact le_antisymm (up hg hs hw) (lo hg hs hw)

theorem Central.headline [CentralLocal] (bas : ScalarBasics) (cen : Central) :
    CentralOrder := by
  intro F _ _ p _ ι V hg hw
  obtain ⟨ext,bas⟩ := bas V hg
  obtain ⟨fin,_,right⟩ := bas ∅
  exact ⟨right ι, fin, (hg.geomExt_eq_selmer hw).symm, ext, (cen hg hw).symm⟩

/-- Continuations have honest Euler products. -/
def Products : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → ∀ ι T, RightProduct X ι T

theorem Products.basics [BK.Geo] [FiniteSelmer] (h : Products) : ScalarBasics := by
  intro F _ _ p _ X hg
  refine ⟨fun c => c.mkH1_mem_geomExt hg, fun T => ⟨hg.finite_selmer T, ?_, fun ι => h hg ι T⟩⟩
  intro c
  constructor
  · intro h
    refine ⟨(c.mkH1_mem_geomExt hg).mp (X.selmer_le_geomExt T h), fun v hv => ?_⟩
    simpa only [BK.gOn_notMem hv] using (X.mem_selmer T _).mp h v
  · rintro ⟨he,hf⟩
    rw [mem_selmer]
    intro v
    by_cases hv : v ∈ T
    · rw [BK.gOn_mem hv, c.loc_mem_local_g v hg]
      exact he.loc v
    · rw [BK.gOn_notMem hv]
      exact hf v hv

end OAI.NumberTheory.Langlands.BlochKato
