module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Nakayama
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Excision

`Displays` identifies a window closed at all finite places by given depths;
`Ferries` says the cut map is epic. Both pass to the limit, under
appropriate hypotheses on p-flatness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject Opposite SharedCat Adic

variable {C : Type*} [Category* C] [Abelian C]

variable {I : Type}

section
variable {G B X : C} {L : I → C}

/-- The window described by the depths U. Tested via its arrow to B. -/
def Displays (g : ∀ i, G ⟶ L i) (U : ∀ i, Subobject (L i))
    (α : G ⟶ B) (x : X ⟶ B) : Prop :=
  Mono x ∧ ∀ {T : C} (y : T ⟶ B),
    (∃ t, t ≫ x = y) ↔ ∃ z, z ≫ α = y ∧ ∀ i, (U i).Factors (z ≫ g i)

/-- Excision surjectivity. -/
def Ferries [Finite I] (g : ∀ i, G ⟶ L i) (U : ∀ i, Subobject (L i)) : Prop :=
  Epi (Pi.lift (fun i => g i ≫ (U i).proj))

namespace Displays
omit [Abelian C]
variable {g : ∀ i, G ⟶ L i} {U : ∀ i, Subobject (L i)} {α : G ⟶ B} {x : X ⟶ B}

lemma exists_foot (h : Displays g U α x) :
    ∃ z, z ≫ α = x ∧ ∀ i, (U i).Factors (z ≫ g i) :=
  (h.2 x).mp ⟨𝟙 _, id_comp _⟩

def foot (h : Displays g U α x) : X ⟶ G := h.exists_foot.choose

@[reassoc (attr := simp)]
lemma foot_α (h : Displays g U α x) : h.foot ≫ α = x :=
  h.exists_foot.choose_spec.left

lemma foot_factors (h : Displays g U α x) (i) : (U i).Factors (h.foot ≫ g i) :=
  h.exists_foot.choose_spec.right i

lemma range (h : Displays g U α x) [Mono α] {T : C} (z : T ⟶ G) :
    (∃ t, t ≫ h.foot = z) ↔ ∀ i, (U i).Factors (z ≫ g i) := by
  constructor
  · rintro ⟨t,rfl⟩ i
    rw [assoc]
    exact factors_of_factors_right _ (h.foot_factors i)
  · intro hz
    obtain ⟨t,ht⟩ := (h.2 (z ≫ α)).mpr ⟨z,rfl,hz⟩
    exact ⟨t, by rw [← cancel_mono α, assoc, foot_α, ht]⟩

end Displays
open FM

lemma ferries_iff [Finite I] {g : ∀ i, G ⟶ L i} {U : ∀ i, Subobject (L i)} :
    Ferries g U ↔ ∀ y : ∀ i, El (L i), ∃ x : El G, ∀ i, y i - ap (g i) x ∈ U i := by
  rw [Ferries, FM.epi_iff_surjective]
  constructor
  · intro h y
    obtain ⟨t,ht⟩ := pi_exists (fun i => ap (U i).proj (y i))
    obtain ⟨x,rfl⟩ := h t
    refine ⟨x, fun i => ?_⟩
    rw [← ap_proj_eq_zero, map_sub, sub_eq_zero, ← ht i, ← ap_comp, Pi.lift_comp_π, ap_comp]
  · intro h t
    choose y hy using fun i => surjective_ap (U i).proj (ap (Pi.π _ i) t)
    obtain ⟨x,hx⟩ := h y
    refine ⟨x, pi_ext fun i => ?_⟩
    rw [← ap_comp, Pi.lift_comp_π, ap_comp, ← hy]
    have := ap_proj_eq_zero.mpr (hx i)
    rwa [map_sub, sub_eq_zero, eq_comm] at this

end

variable [HasLimitsOfShape ℕᵒᵖ C] [SubobjectComplete C]
variable {G X B : ℕᵒᵖ ⥤ C} {L : I → ℕᵒᵖ ⥤ C}
  {g : ∀ i, G ⟶ L i} {U : ∀ i, Levels (L i)}

lemma Displays.limit {α : G ⟶ B} {x : X ⟶ B}
    (hα : ∀ n, Mono (α.app n))
    (h : ∀ n, Displays (fun i => (g i).app n) (fun i => U i n) (α.app n) (x.app n)) :
    Displays (fun i => limMap (g i)) (fun i => bed (U i)) (limMap α) (limMap x) := by
  refine ⟨mono_lim x (fun n => (h n).1), fun {T} y => ?_⟩
  rw [factors_lim_iff x (fun n => (h n).1)]
  simp only [(h _).2, bed.factors, assoc, limMap_π]
  constructor
  · intro a
    choose z hz hw using a
    obtain ⟨t, ht⟩ := (factors_lim_iff α hα y).mpr (fun n => ⟨_,hz n⟩)
    refine ⟨t,ht,fun i n => ?_⟩
    have ht' : t ≫ limit.π G n = z n := by
      rw [← cancel_mono (α.app n), assoc, ← limMap_π, ← assoc, ht, hz]
    rw [← assoc, ht']
    exact hw n i
  · rintro ⟨z,rfl,hz⟩ n
    refine ⟨z ≫ limit.π G n, by rw [assoc, assoc, limMap_π], fun i => ?_⟩
    rw [assoc]
    exact hz i n

variable [Replete C] {p : ℕ}

open FM
open Preadditive

lemma Paved.quot_div {V : Levels X} (h : Paved p V) (hX : FlatTower p X)
    {y : El (limit X)}
    (hy : ap (limit.π X (op 1)) y ∈ V (op 1)) :
    ∃ z, ap (p • 𝟙 _) z = ap (bed V).proj y := by
  rw [← h.push, mem_push] at hy
  obtain ⟨a,ha,ea⟩ := hy
  have : ap (limit.π X (op 1)) (y - a) = 0 := by rw [map_sub, ea, sub_self]
  obtain ⟨b,hb⟩ := (exact_iff _).mp (hX.exact_limit 1) _ this
  change ap (p^1 • 𝟙 (limit X)) b = y - a at hb
  rw [pow_one] at hb
  have c : (bed V).proj ≫ (p • 𝟙 _) = (p • 𝟙 _) ≫ (bed V).proj := by
    rw [comp_nsmul, nsmul_comp, comp_id, id_comp]
  exact ⟨ap (bed V).proj b, by
    rw [← ap_comp, c, ap_comp, hb, map_sub, ap_proj_eq_zero.mpr ha, sub_zero]⟩

lemma Ferries.limit [Finite I]
    (hG : FlatTower p G) (hL : ∀ i, FlatTower p (L i)) (hU : ∀ i, Paved p (U i))
    (h : Ferries (fun i => (g i).app (op 1)) (fun i => U i (op 1))) :
    Ferries (fun i => limMap (g i)) (fun i => bed (U i)) := by
  let D i := (bed (U i)).quot
  have hD : Separated p (∏ᶜ D) := Separated.of_isLimit
    (limit.isLimit (Discrete.functor D)) (fun i => bed.quot_separated (hL i.as) _)
  apply hG.complete.epi_of_joint hD
  rw [FM.epi_iff_surjective]
  intro t
  choose y hy using fun i =>
    surjective_ap (bed (U i)).proj (ap (Pi.π D i) t)
  obtain ⟨x,hx⟩ := ferries_iff.mp h (fun i => ap (limit.π _ (op 1)) (y i))
  have := hG.epi_π (op 1)
  obtain ⟨x,rfl⟩ := surjective_ap (limit.π G (op 1)) x
  have e (i) : ap (limit.π (L i) (op 1)) (y i - ap (limMap (g i)) x) ∈ U i (op 1) := by
    rw [map_sub, ← ap_comp, limMap_π, ap_comp]
    exact hx i
  choose z hz using fun i => (hU i).quot_div (hL i) (e i)
  obtain ⟨w,hw⟩ := pi_exists z
  refine ⟨biPair x w, pi_ext fun i => ?_⟩
  have c : (p • 𝟙 _) ≫ Pi.π D i = Pi.π D i ≫ (p • 𝟙 _) := by
    rw [comp_nsmul, nsmul_comp, comp_id, id_comp]
  rw [ap_biprod_desc, ap_fst_biPair, ap_snd_biPair, map_add, ← ap_comp, Pi.lift_comp_π,
    ← ap_comp (p • 𝟙 _) _ w, c, ap_comp _ _ w, hw, hz, map_sub, hy, ap_comp, add_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
