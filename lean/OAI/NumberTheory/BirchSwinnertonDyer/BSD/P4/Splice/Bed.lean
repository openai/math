module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTowerLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# A depth at the limit of a tower

`bed U` cuts out a given depth at every level, with no hypothesis.
`Paved p U` says that U comes from a monomorphism out of a flat tower.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject Opposite SharedCat Adic

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : ℕᵒᵖ ⥤ C}

abbrev Levels (X : ℕᵒᵖ ⥤ C) := ∀ n, Subobject (X.obj n)

/-- Each level of U is exhibited compatibly by a flat tower. -/
def Paved (p : ℕ) (U : Levels X) : Prop :=
  ∃ A : ℕᵒᵖ ⥤ C, FlatTower p A ∧
    ∃ f : A ⟶ X, ∀ n, Mono (f.app n) ∧ imageSubobject (f.app n) = U n

variable [HasLimitsOfShape ℕᵒᵖ C] [SubobjectComplete C]

def bed (U : Levels X) : Subobject (limit X) :=
  ⨅ n, (U n).pull (limit.π X n)

namespace bed

lemma maps (U : Levels X) (n) : MapsTo (limit.π X n) (bed U) (U n) :=
  push_le_iff_le_pull.mpr (iInf_le _ n)

lemma factors {T : C} (U : Levels X) (g : T ⟶ limit X) :
    (bed U).Factors g ↔ ∀ n, (U n).Factors (g ≫ limit.π X n) := by
  simp only [← image_le_iff, bed, le_iInf_iff, image_comp, push_le_iff_le_pull]

lemma mono : Monotone (bed (X := X)) :=
  fun _ _ h => iInf_mono fun n => pull_mono _ (h n)

lemma map_lim (f : X ⟶ Y) {U : Levels X} {V : Levels Y}
    (h : ∀ n, MapsTo (f.app n) (U n) (V n)) :
    MapsTo (limMap f) (bed U) (bed V) := by
  refine le_iInf fun n => ?_
  rw [← push_le_iff_le_pull, ← push_comp, limMap_π]
  exact (maps U n).comp (h n)

lemma pull_lim (f : X ⟶ Y) (V : Levels Y) :
    (bed V).pull (limMap f) = bed (fun n => (V n).pull (f.app n)) := by
  simp only [bed, pull_iInf, ← pull_comp, limMap_π]

lemma quot_ext {T : C} {U : Levels X} {f g : T ⟶ (bed U).quot}
    (h : ∀ n, f ≫ (maps U n).quot = g ≫ (maps U n).quot) : f = g := by
  have hbot : ⨅ n, kernelSubobject (maps U n).quot = ⊥ := by
    apply pull_injective (bed U).proj
    simp only [pull_iInf, ← kernel_comp, MapsTo.proj_quot]
    simp only [← pull_bot, pull_comp, pull_proj_bot]
    rfl
  rw [← sub_eq_zero, ← image_eq_bot_iff]
  refine bot_unique ?_
  rw [← hbot]
  exact le_iInf fun n => image_le_kernel_iff.mpr (by rw [Preadditive.sub_comp, h, sub_self])

lemma quot_separated {p : ℕ} (h : FlatTower p X) (U : Levels X) :
    Separated p (bed U).quot := by
  constructor
  intro T f g e
  refine quot_ext fun n => ?_
  have kill : p^n.unop • 𝟙 (U n).quot = 0 := by
    rw [← cancel_epi (U n).proj, Preadditive.comp_nsmul, comp_id,
      ← id_comp (U n).proj, ← Preadditive.nsmul_comp]
    erw [h.killed n.unop, zero_comp, comp_zero]
  have := (separated_of_killed n.unop kill).mono
  rw [← cancel_mono (Adic.ι p (U n).quot), assoc, assoc, ← Hat.ι_map, ← assoc, e, assoc]

lemma fill {U : ℕ → Levels X} (h : ∀ n, Fill (fun i => U i n))
    (hmap : ∀ {n m} (u : n ⟶ m) (i), MapsTo (X.map u) (U i n) (U i m)) :
    Fill (fun i => bed (U i)) := by
  have k : Antitone (fun i => bed (U i)) :=
    fun _ _ e => mono fun n => (h n).anti e
  apply Fill.of_lift k
  · intro T f g eq
    refine limit.hom_ext fun n => (h n).hom_ext fun i => ?_
    rw [assoc, assoc, ← (maps (U i) n).proj_quot, ← assoc, eq, assoc]
  intro T f hf
  have lift (n) : ∃ g : T ⟶ X.obj n, ∀ i,
      g ≫ (U i n).proj = f i ≫ (maps (U i) n).quot := by
    obtain ⟨g,hg⟩ := (h n).transfer k (limit.π X n)
      (fun i => ⟨i,maps _ n⟩) f hf
    exact ⟨g, fun i => hg ..⟩
  choose g hg using lift
  have nat {n m} (u : n ⟶ m) : 𝟙 T ≫ g m = g n ≫ X.map u := by
    rw [id_comp]
    refine (h m).hom_ext fun i => ?_
    rw [assoc, ← (hmap u i).proj_quot, ← assoc, hg, hg, assoc]
    congr 1
    rw [← cancel_epi (bed (U i)).proj, MapsTo.proj_quot, MapsTo.proj_quot_assoc,
      MapsTo.proj_quot, limit.w_assoc]
  let c : Cone X := ⟨T, ⟨g,fun _ _ u => nat u⟩⟩
  refine ⟨limit.lift X c, fun i => quot_ext fun n => ?_⟩
  rw [assoc, MapsTo.proj_quot, limit.lift_π_assoc]
  exact hg n i
end bed

omit [SubobjectComplete C] [Abelian C] in
lemma factors_lim_iff (f : X ⟶ Y) (hf : ∀ n, Mono (f.app n)) {T : C}
    (t : T ⟶ limit Y) :
    (∃ g, g ≫ limMap f = t) ↔ ∀ n, ∃ g, g ≫ f.app n = t ≫ limit.π Y n := by
  constructor
  · rintro ⟨g,rfl⟩ n
    exact ⟨g ≫ limit.π X n, by simp⟩
  · intro h
    choose g hg using h
    have nat {n m} (u : n ⟶ m) : 𝟙 T ≫ g m = g n ≫ X.map u := by
      rw [id_comp, ← cancel_mono (f.app m), hg, assoc, f.naturality, ← assoc, hg, assoc, limit.w]
    let c : Cone X := ⟨T, ⟨g,fun _ _ u => nat u⟩⟩
    refine ⟨limit.lift X c, limit.hom_ext fun n => ?_⟩
    rw [assoc, limMap_π, limit.lift_π_assoc]
    exact hg n

omit [SubobjectComplete C] [Abelian C] in
lemma mono_lim (f : X ⟶ Y) (hf : ∀ n, Mono (f.app n)) : Mono (limMap f) where
  right_cancellation _ _ eq := limit.hom_ext fun n => by
    rw [← cancel_mono (f.app n), assoc, assoc, ← limMap_π, ← assoc, eq, assoc]

lemma image_lim (f : Y ⟶ X) {U : Levels X}
    (hf : ∀ n, Mono (f.app n) ∧ imageSubobject (f.app n) = U n) :
    imageSubobject (limMap f) = bed U := by
  have h : ∀ n, Mono (f.app n) := fun n => (hf n).1
  have test {T} (t : T ⟶ limit X) :
      (bed U).Factors t ↔ ∃ g, g ≫ limMap f = t := by
    rw [bed.factors, factors_lim_iff f h]
    refine forall_congr' fun n => ?_
    rw [← (hf n).2, imageSubobject_mono, mk_factors_iff]
    rfl
  apply le_antisymm
  · rw [image_le_iff, test]
    exact ⟨𝟙 _, id_comp _⟩
  · obtain ⟨g,hg⟩ := (test (bed U).arrow).mp
      (by rw [← image_le_iff, imageSubobject_mono, mk_arrow])
    have := mono_lim f h
    rw [imageSubobject_mono, ← mk_arrow (bed U)]
    exact mk_le_mk_of_comm _ hg

namespace Paved
variable {p : ℕ} {U : Levels X} (h : Paved p U)
include h

omit [HasLimitsOfShape ℕᵒᵖ C] [SubobjectComplete C] in
lemma maps {n m} (u : n ⟶ m) : MapsTo (X.map u) (U n) (U m) := by
  obtain ⟨A, _, f, hf⟩ := h
  rw [← (hf n).2, ← (hf m).2]
  unfold MapsTo
  rw [← image_comp, ← f.naturality u]
  rw [image_comp]
  exact push_le_image ..

lemma push [Replete C] (n) : (bed U).push (limit.π X n) = U n := by
  obtain ⟨A,hA,f,hf⟩ := h
  rw [← image_lim f hf, ← image_comp, limMap_π, image_comp,
    image_eq_top_iff.mpr (hA.epi_π n), push_top, (hf n).2]

omit h in
lemma fill {V : ℕ → Levels X} (hV : ∀ i, Paved p (V i))
    (fills : ∀ n, Fill (fun i => V i n)) :
    Fill (fun i => bed (V i)) :=
  bed.fill fills (fun u i => (hV i).maps u)

open FM
open Preadditive

lemma quot_tf (hX : FlatTower p X) : TF p (bed U).quot := by
  obtain ⟨A,hA,f,hf⟩ := h
  have : ∀ n, Mono (f.app n) := fun n => (hf n).1
  refine (FM.mono_iff_injective _).mpr ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := surjective_ap (bed U).proj y
  rw [ap_proj_eq_zero, ← image_lim f hf, mem_imageSubobject]
  rw [← ap_comp, comp_nsmul, comp_id,
    ← id_comp (bed U).proj, ← nsmul_comp, ap_comp, ap_proj_eq_zero,
    ← image_lim f hf, mem_imageSubobject] at hy
  obtain ⟨a,ha⟩ := hy
  have ha0 : ap (limit.π A (op 1)) a = 0 := by
    apply injective_ap (f.app (op 1))
    rw [← ap_comp, ← limMap_π, ap_comp, ha, ← ap_comp, map_zero]
    simpa using (ap_congr (hX.pow_π 1) x)
  obtain ⟨b,hb⟩ := (exact_iff _).mp (hA.exact_limit 1) a ha0
  change ap (p^1 • 𝟙 (limit A)) b = a at hb
  rw [pow_one] at hb
  have := hX.tf.mono
  refine ⟨b, injective_ap (p • 𝟙 _) ?_⟩
  rw [← ha, ← hb, ← ap_comp, ← ap_comp, comp_nsmul, nsmul_comp, id_comp, comp_id]

end Paved
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
