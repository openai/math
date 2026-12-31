module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Shifts
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand

/-! Connector to earnings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire Stereo Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {c : Seal.Mode} {F : Face} {m : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ}

open Cache
variable [Salaire.Law] [Guild]
variable {k : Gear x U m F} {Z : Type} [GeneralizedBooleanAlgebra Z]
  {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}
local notation "G" => Payee.bare x U m F Seal.Mode.direct

set_option backward.isDefEq.lazyProjDelta false in -- reduce defeq cost comparing years abbreviations
theorem Shifts.issue (h : Shifts k r wide) (Ω : Z) (a : (G).Seed) :
    ∃ (R : Row Z (G).C.Obj) (i : R.src ≅ (G).gen.obj (k.load (G) a)),
    ∀ (q : (G).Packet), F.White ((G).width a q) → wide (k.width (G) a q) →
      ∀ f, k.route (G) a q = mealMap U (x.lamp m) f →
      Stand.Earns x U m F r Ω R (k.load (G) a) i.hom q
        (k.width (G) a q) (k.joint (G) a q) f := by
  have installed : (G).Installed := Guild.installed h.staff (by trivial)
  obtain ⟨_,cash,c⟩ := (h.market Ω).issue .direct installed a
  refine ⟨⟨_,_,cash⟩,Iso.refl _,?_⟩
  intro q w wideq f ef
  have gate : (widthGate k wide).live ((G).width a q) ((G).fee a q) := ⟨w,wideq,rfl⟩
  have u := (h.market Ω).live .direct a q gate
  refine ⟨u,?_⟩
  intro B b d
  obtain ⟨i,e⟩ := c b d q gate u
  refine ⟨i,?_⟩
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [ef] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
