module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Pivot
public import Mathlib.Algebra.Homology.ShortComplex.Abelian


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits BSD.P3.Vol

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

structure ShortSlack (S : ShortComplex (EntCat C)) (s₁ s₂ s₃ : Speed) : Prop where
  f : SpeedSlack S.f s₁ s₂
  g : SpeedSlack S.g s₂ s₃

variable {S T : ShortComplex (EntCat C)} {P : S ⟶ S}
    {s₁ s₂ s₃ t₁ t₂ t₃ : Speed}

structure EndSlack (P : S ⟶ S) (s₁ s₂ s₃ : Speed) : Prop where
  τ₁ : SpeedSlack P.τ₁ s₁ s₁
  τ₂ : SpeedSlack P.τ₂ s₂ s₂
  τ₃ : SpeedSlack P.τ₃ s₃ s₃

namespace ShortSlack

variable (h : ShortSlack S s₁ s₂ s₃)

variable [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]

@[instance_reducible, simps X₁ X₂ X₃ f g]
def stage : ShortComplex (Entire C) :=
  .mk h.f.operator h.g.operator ((h.f.acts.comp h.g.acts).unique_of_eq .zero S.zero)

@[simps! τ₁ τ₂ τ₃]
def stageMap (k : ShortSlack T t₁ t₂ t₃) (a : S ⟶ T)
    {u₁ u₂ u₃} (h₁ : Acts a.τ₁ s₁ t₁ u₁) (h₂ : Acts a.τ₂ s₂ t₂ u₂)
    (h₃ : Acts a.τ₃ s₃ t₃ u₃) : h.stage ⟶ k.stage :=
  ShortComplex.homMk u₁ u₂ u₃
    ((h₁.comp k.f.acts).unique_of_eq (h.f.acts.comp h₂) a.comm₁₂)
    ((h₂.comp k.g.acts).unique_of_eq (h.g.acts.comp h₃) a.comm₂₃)

@[simps! τ₁ τ₂ τ₃]
def stageP (b : EndSlack P s₁ s₂ s₃) : h.stage ⟶ h.stage :=
  h.stageMap h P b.τ₁.acts b.τ₂.acts b.τ₃.acts

variable {D : Type*} [Category* D] [Abelian D] [HasColimitsOfShape Speed D]
    (F : Entire C ⥤ D) [F.Additive]

@[simps! τ₁ τ₂ τ₃]
def ι : F.mapShortComplex.obj h.stage ⟶ (growth F).mapShortComplex.obj S :=
  ShortComplex.homMk (growthι F S.X₁ s₁) (growthι F S.X₂ s₂) (growthι F S.X₃ s₃)
    (h.f.acts.naturality F) (h.g.acts.naturality F)

@[reassoc]
lemma ι_P (b : EndSlack P s₁ s₂ s₃) :
    h.ι F ≫ (growth F).mapShortComplex.map P =
      F.mapShortComplex.map (h.stageP b) ≫ h.ι F :=
  ShortComplex.hom_ext _ _ (b.τ₁.acts.naturality F)
    (b.τ₂.acts.naturality F) (b.τ₃.acts.naturality F)

open ShortComplex

lemma homology_ι_P (b : EndSlack P s₁ s₂ s₃) :
    homologyMap (h.ι F) ≫ homologyMap ((growth F).mapShortComplex.map P) =
      homologyMap (F.mapShortComplex.map (h.stageP b)) ≫ homologyMap (h.ι F) := by
  rw [← homologyMap_comp, h.ι_P F b, homologyMap_comp]

variable (b : EndSlack P s₁ s₂ s₃)

/-- Comparison on the images of P on homology. -/
def compare :
    image (homologyMap (F.mapShortComplex.map (h.stageP b))) ⟶
      image (homologyMap ((growth F).mapShortComplex.map P)) :=
  image.map (Arrow.homMk' _ _ (h.homology_ι_P F b))

@[reassoc] lemma compare_ι :
    h.compare F b ≫ image.ι _ = image.ι _ ≫ homologyMap (h.ι F) :=
  image.map_ι (Arrow.homMk' _ _ (h.homology_ι_P F b))

/-- Idempotence after passing to homology. -/
abbrev IdempotentOnH {A : Type*} [Category* A] [Abelian A] {X : ShortComplex A}
    (p : X ⟶ X) : Prop :=
  homologyMap p ≫ homologyMap p = homologyMap p

section

variable {A : Type*} [Category* A] {B : Type*} [Category* B] [Abelian B]

lemma idempotentOnH_of_middle {X : ShortComplex B} {p : X ⟶ X}
    (l : X.X₂ ⟶ X.X₁) (r : X.X₃ ⟶ X.X₂)
    (e : p.τ₂ ≫ p.τ₂ - p.τ₂ = l ≫ X.f + X.g ≫ r) :
    IdempotentOnH p := by
  rw [IdempotentOnH, ← homologyMap_comp,
    ← cancel_mono X.homologyι, ← cancel_epi X.homologyπ,
    π_homologyMap_ι, π_homologyMap_ι, comp_τ₂, sub_eq_iff_eq_add.mp e]
  simp

lemma idempotentOnH_map [Preadditive A] (G : A ⥤ B) [G.Additive]
    {X : ShortComplex A} {p : X ⟶ X}
    (l : X.X₂ ⟶ X.X₁) (r : X.X₃ ⟶ X.X₂)
    (e : p.τ₂ ≫ p.τ₂ - p.τ₂ = l ≫ X.f + X.g ≫ r) :
    IdempotentOnH (G.mapShortComplex.map p) := by
  have H : G.map p.τ₂ ≫ G.map p.τ₂ - G.map p.τ₂ =
      G.map l ≫ G.map X.f + G.map X.g ≫ G.map r := by
    rw [← G.map_comp, ← G.map_sub, e, G.map_add, G.map_comp, G.map_comp]
  exact idempotentOnH_of_middle (G.map l) (G.map r) H

end

variable {l : S.X₂ ⟶ S.X₁} {r : S.X₃ ⟶ S.X₂}

omit [HasColimitsOfShape Speed D] in
lemma stage_idempotent (hl : SpeedSlack l s₂ s₁) (hr : SpeedSlack r s₃ s₂)
    (e : P.τ₂ ≫ P.τ₂ - P.τ₂ = l ≫ S.f + S.g ≫ r) :
    IdempotentOnH (F.mapShortComplex.map (h.stageP b)) :=
  idempotentOnH_map F hl.operator hr.operator
    (((b.τ₂.acts.comp b.τ₂.acts).sub b.τ₂.acts).unique_of_eq
      ((hl.acts.comp h.f.acts).add (h.g.acts.comp hr.acts)) e)

end ShortSlack

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
