module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Thin

/-!
# Vertex normalization and exhaustion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Raw P4 Wide _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} {U V : Actual C}

lemma image_epi {Z : Actual C} (f : U ⟶ Z) (p : V ⟶ U) [Epi p] :
    imageSubobject (p ≫ f) = imageSubobject f := by
  rw [Subobject.image_comp,Subobject.image_eq_top_iff.mpr inferInstance,Subobject.push_top]

lemma At.desc {X : Band (Actual C)} {d} {x : U ⟶ X.L}
    {p : V ⟶ U} [Epi p] (h : At X d (p ≫ x)) : At X d x := by
  simpa only [iff_image,image_epi] using h

lemma image_le_window (W : Wide (Place ℚ) (Actual C)) (S : Set (Place ℚ))
    (pole : Pole (Place ℚ)) (y : U ⟶ W.M S) :
    imageSubobject y ≤ W.window S S (depths S pole) ↔
      ∀ v ∈ S, At (W.band v) (-pole v) (y ≫ W.loc S v) := by
  simp only [window,le_iInf_iff,Subtype.forall,At.iff_image,Subobject.image_comp,
    Subobject.push_le_iff_le_pull,depths]

namespace Trial

def Detects (T : Trial C) (M : T.Rep) (v : Place ℚ) (x : T.Pencil M v U) :=
  ∀ ⦃Z : Actual C⦄ (f g : Z ⟶ U), (∀ i, f ≫ x i = g ≫ x i) → f = g

variable (T : Trial C)
/-- Pole of the vertex normalization. -/
abbrev snug (_T : Trial C) : Pole (Place ℚ) := Finsupp.single arch (-C.R.b)

/-- Depth of the vertex normalization. -/
abbrev level (T : Trial C) (v : Place ℚ) := -(T.snug v)

lemma level_arch (T : Trial C) : T.level arch = C.R.b := by simp [level,snug]

lemma level_zero {v} (h : v ≠ arch) : T.level v = 0 := by simp [level,snug,h]
def Near (T : Trial C) (M : T.Rep) (v : Place ℚ) (x : T.Pencil M v U) :=
  ∀ i, At (T.band M (T.pt i) v) (T.level v) (x i)

/-- A Laurent pencil coming from meromorphic vertices. -/
def Filled (T : Trial C) (M : T.Rep) (v : Place ℚ) (x : T.Pencil M v U) : Prop :=
  ∃ y, T.writeN M v y = x

end Trial
open Subobject

lemma At.iff_proj {X : Band (Actual C)} {x : U ⟶ X.L} {d} :
    At X d x ↔ x ≫ (X.depth d).proj = 0 := by
  rw [iff_image,← image_le_kernel_iff,← pull_bot,pull_proj_bot]

namespace Trial
variable (T : Trial C) (M : T.Rep) (i : T.I)

/-! ## Normalization -/

lemma snug_sp : Supported T.region T.snug := by
  intro v hv
  have : v ≠ arch := by rintro rfl; exact hv T.arch_mem
  simp [snug,this]

abbrev vraw := T.raw M (T.pt i)

lemma critical :
    (T.vraw M i).ceil = -C.R.b ∧ (T.vraw M i).floor = -C.R.b := by
  simp [vraw,raw,D,Ribbon.ceil,Ribbon.floor,Ribbon.buffer,Ribbon.leaves,Stars.Aster.single]

lemma snug_low : (T.vraw M i).Low T.snug := by
  change deg T.snug ≤ (T.vraw M i).floor
  rw [(T.critical M i).2, snug, deg_single]

lemma snug_high : (T.vraw M i).High T.snug := by
  change (T.vraw M i).ceil ≤ deg T.snug
  rw [(T.critical M i).1, snug, deg_single]

lemma unique (y : T.Note M U)
    (h : ∀ v ∈ T.region, T.Near M v (T.writeN M v y)) : y = 0 := by
  funext j
  have p := (image_le_window (T.vraw M j) T.region T.snug (y j)).mpr
    (fun v hv => h v hv j)
  rw [window_low _ (T.snug_low M j) T.snug_sp, le_bot_iff, image_eq_bot_iff] at p
  exact p

private abbrev norm :=
  (T.vraw M i).cutParts T.region T.region (depths T.region T.snug)

private lemma isIso_norm : IsIso (T.norm M i) := by
  rw [isIso_iff_mono_and_epi,norm, ← kernel_eq_bot_iff,kernel_cutParts,
    window_low _ (T.snug_low M i) T.snug_sp]
  exact ⟨rfl,(T.vraw M i).epi_cutParts le_rfl ⟨_,T.snug_high M i,T.snug_sp⟩⟩

abbrev Tuple (U : Actual C) := ∀ v : T.region, T.Pencil M v U

abbrev tuple (y : T.Note M U) : T.Tuple M U :=
  fun v => T.writeN M v y

lemma normalize (x : T.Tuple M U) :
    ∃ y : T.Note M U, ∀ v : T.region, T.Near M v (x v - T.tuple M y v) := by
  have aux (j : T.I) : ∃ y : U ⟶ T.G M (T.pt j), ∀ v : T.region,
      At (T.band M (T.pt j) v) (T.level v) (x v j - y ≫ T.loc M (T.pt j) v) := by
    have := T.isIso_norm M j
    let q (w : T.region) : U ⟶ (T.vraw M j).cuts T.region (depths T.region T.snug) w :=
      x w j ≫ ((T.band M (T.pt j) w).depth (T.level w)).proj
    let y := Pi.lift q ≫ inv (T.norm M j)
    have e : y ≫ T.norm M j = Pi.lift q := by simp [y]
    refine ⟨y,fun v => ?_⟩
    rw [At.iff_proj,Preadditive.sub_comp,sub_eq_zero,Category.assoc]
    refine (Pi.lift_comp_π q v).symm.trans ?_
    rw [← e,norm,Category.assoc,cutParts_π]
  choose y hy using aux
  exact ⟨y,fun v j => hy j v⟩

/-! ## Continuity at vertices -/

open SharedCat FM

private lemma at_dark {X : Band (Actual C)} (x : U ⟶ X.L) (d) :
    At X d x ↔ ∀ u, X.Dark d (pap x u) := by
  rw [At.iff_proj]
  simp only [Band.Dark,← pap_proj_zero, ← pap_comp]
  exact ⟨fun h u => by rw [h,pap_zero],fun h => pap_ext fun u => by rw [h,pap_zero]⟩

lemma exhaust (v : Place ℚ) (x : T.Pencil M v U) (d)
    (test : ∀ {V : Actual C} (r : V ⟶ U) (s : ℝ), 0 ≤ s →
      (∀ j, At (T.band M (T.pt j) v) (-s) (r ≫ x j)) →
      At (T.band M (T.pt i) v) d (r ≫ x i)) :
    At (T.band M (T.pt i) v) d (x i) := by
  rw [At.iff_proj]
  apply Pro.const.map_injective
  rw [CategoryTheory.Functor.map_zero]
  apply Band.zero_test_depth (Y := fun j => T.band M (T.pt j) v)
    (fun j => Pro.const.map (x j))
  intro V r s hs h
  have b (j) : At (T.band M (T.pt j) v) (-s) (r ≫ x j) := by
    rw [at_dark]
    intro u
    rw [pap_comp]
    exact h j u
  rw [← Pro.const.map_comp,← Category.assoc,At.iff_proj.mp (test r s hs.le b),
    CategoryTheory.Functor.map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
