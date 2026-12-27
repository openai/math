module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Adic Nakayama

In an abelian category where one can take countable inverse limits of refinements
and obtain a refinement. Also iterating a relation in such a category.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits Category Opposite

variable {C : Type*} [Category* C]

/-- Internal dependent choice for an everywhere-defined binary relation.
Here "everywhere-defined" and the recursion following the relation both
hold up to refinement. -/
lemma Replete.iterate [HasLimitsOfShape ℕᵒᵖ C] [Replete C] {Y S : C}
    (R : ∀ {T : C}, (T ⟶ Y) → (T ⟶ Y) → Prop)
    (hmap : ∀ {T U : C} (f : T ⟶ U) {x y}, R x y → R (f ≫ x) (f ≫ y))
    (step : ∀ {T : C} (x : T ⟶ Y), ∃ U, ∃ e : U ⟶ T, Epi e ∧ ∃ y, R (e ≫ x) y)
    (s : S ⟶ Y) :
    ∃ T, ∃ e : T ⟶ S, Epi e ∧
      ∃ x : ℕ → (T ⟶ Y), x 0 = e ≫ s ∧ ∀ n, R (x n) (x (n+1)) := by
  choose U q hq y hy using @step
  let a : ℕ → Σ T : C, T ⟶ Y := Nat.rec ⟨S,s⟩ (fun _ t => ⟨U t.2, y t.2⟩)
  let F := Functor.ofOpSequence (X := fun n => (a n).1) (fun n => q (a n).2)
  have hF (n) : F.map (homOfLE (Nat.le_succ n)).op = q (a n).2 :=
    Functor.ofOpSequence_map_homOfLE_succ ..
  refine ⟨_, limit.π F (op 0), ?_, fun n => limit.π F (op n) ≫ (a n).2, rfl, fun n => ?_⟩
  · exact Replete.epi_π (F := F) (fun n => by rw [hF]; exact hq _) _
  · dsimp only
    erw [← limit.w F (homOfLE (Nat.le_succ n)).op, assoc, hF]
    exact hmap _ (hy (a n).2)

namespace Adic
open Preadditive

variable [Abelian C] [HasLimitsOfShape ℕᵒᵖ C] {p : ℕ} {X Y : C}

/-- Surjectivity from surjectivity modulo p. -/
lemma Complete.epi_of_joint [Replete C] (hX : Complete p X) (hY : Separated p Y)
    (f : X ⟶ Y) (h : Epi (biprod.desc f (p • 𝟙 Y))) :
    Epi f := by
  let R {T : C} (u v : T ⟶ Y) := ∃ d, u = d ≫ f + p • v
  have rmap {T U : C} (g : T ⟶ U) {u v} (hr : R u v) : R (g ≫ u) (g ≫ v) := by
    obtain ⟨d,rfl⟩ := hr
    exact ⟨g ≫ d, by rw [comp_add, comp_nsmul, assoc]⟩
  have rstep {T : C} (u : T ⟶ Y) :
      ∃ U, ∃ e : U ⟶ T, Epi e ∧ ∃ v, R (e ≫ u) v := by
    obtain ⟨U,e,he,z,hz⟩ :=
      surjective_up_to_refinements_of_epi (biprod.desc f (p • 𝟙 Y)) u
    exact ⟨U,e,he,z ≫ biprod.snd,z ≫ biprod.fst, by
      rw [hz, biprod.desc_eq, comp_add, assoc, comp_nsmul, comp_id, comp_nsmul]⟩
  obtain ⟨T,e,he,y,h0,hy⟩ := Replete.iterate R rmap rstep (𝟙 Y)
  rw [comp_id] at h0
  choose d hd using hy
  have eq (n) : e = trunc p d n ≫ f + p^n • y n := by
    induction n with
    | zero => simp [trunc, h0]
    | succ n ih =>
      rw [ih, hd n, trunc, add_comp, nsmul_comp, add_assoc, smul_add, pow_succ, mul_smul]
  have := hX.isIso
  let x := Hat.series p d ≫ inv (ι p X)
  have hx : x ≫ ι p X = Hat.series p d := by simp [x]
  suffices hx' : x ≫ f = e from epi_of_epi_fac hx'
  apply hY.hom_ext
  intro n
  rw [assoc, ← Red.mk_map, ← assoc, ← Hat.ι_π, ← assoc, hx, Hat.series_π,
    assoc, Red.mk_map, eq n, add_comp, nsmul_comp_mk, add_zero, assoc]

lemma Complete.epi_of_red [Replete C] (hX : Complete p X) (hY : Separated p Y)
    (f : X ⟶ Y) (h : Epi (Red.map p f)) : Epi f := by
  apply hX.epi_of_joint hY
  apply epi_of_cancel_zero
  intro T g hg
  have hg₁ : f ≫ g = 0 := by rw [← biprod.inl_desc f (p • 𝟙 Y), assoc, hg, comp_zero]
  have hg₂ : p • g = 0 := by
    rw [← id_comp g, ← nsmul_comp, ← biprod.inr_desc f (p • 𝟙 Y), assoc, hg, comp_zero]
  have dz : Red.desc p g hg₂ = 0 := by
    rw [← cancel_epi (mk p X ≫ Red.map p f), Red.mk_map,
      assoc, Red.mk_desc, comp_zero, hg₁]
  rw [← Red.mk_desc p g hg₂, dz, comp_zero]

end Adic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
