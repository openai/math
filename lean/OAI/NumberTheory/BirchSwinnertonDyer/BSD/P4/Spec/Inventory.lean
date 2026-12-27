module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Inventory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Afloat.Atlantic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Wharf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.System

/-!
# Chart of inventory and static compatibility

We take the natural reels from the Atlantic at each berth. These have
rolls for each smooth arrow; this handles movement and coefficient
maps, and agrees with static by the formulas of the open port.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory OpenPort

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
variable (V : Type) (e : V ≃ opens S)

/-- The inventory of the open port. -/
def inventory : Inventory menu S (chamber B.toContext) (dock B.toContext) V where
  L X a r v := Afloat.L _ (berth B X.obj a r) (e v)
  Y X a r := Afloat.Y _ (berth B X.obj a r) _ (arch_mem_opens S)
  π _ _ _ v := Afloat.π _ _ _ _ (e v)
  σ _ _ _ v := Afloat.σ _ _ _ _ (e v)
  lmove X {_ _} h {_ _} g v := Afloat.lmove _ _ _ _ (convey_lifts B X.obj h g) (e v)
  ymove X {_ _} h {_ _} g := Afloat.ymove _ _ _ _ (convey_lifts B X.obj h g) _ _
  lcoeff f a r v := Afloat.lmove _ _ _ _ (attachCoeff_lifts B f.hom a r) (e v)
  ycoeff f a r := Afloat.ymove _ _ _ _ (attachCoeff_lifts B f.hom a r) _ _

include hs in
theorem inventory_rules [Fintype V] :
    (inventory B S V e).Rules (sandstone B.toContext) where
  niceL X a r v := Afloat.L_nice ..
  niceY X a r := Afloat.Y_nice ..
  nonneg X a r := Afloat.Y_nonneg _ _ _ _
  split X a r p n := by
    refine Eq.trans ?_ (Afloat.split _ (berth B X.obj a r) _ (arch_mem_opens S) p n)
    exact Fintype.sum_equiv e _ _ fun v => rfl
  move X {_ _} h {_ _} g v p n :=
    (Afloat.π_move_square _ _ _ _ (convey_lifts B X.obj h g) _ _
      (allows_switch B hs X h g) (e v) p n).symm
  coeff f a r v p n :=
    (Afloat.π_move_square _ _ _ _ (attachCoeff_lifts B f.hom a r) _ _
      (allows_switchCoeff B hs f a r) (e v) p n).symm
  iso_lrise X a {r s} h hr v := by
    exact @Functor.map_isIso _ _ _ _ _ _ (cold B) _ (iso_switchL B X.obj a hr h (e v))
  iso_yrise X a {r s} h hr := by
    exact @Functor.map_isIso _ _ _ _ _ _ (cold B) _ (iso_switchY B S X.obj a hr h)

section
variable {I D : Type*} [Category* I] [Category* D] (F : I ⥤ D) {A B C : I}

private lemma stripStep {f : F.obj A ⟶ F.obj B}
    {g : A ⟶ B} {h : B ⟶ C} {i : A ⟶ C}
    (e : f = F.map g) (k : g ≫ h = i) :
    f ≫ eqToHom rfl ≫ F.map h = eqToHom rfl ≫ F.map i := by
  simp [e,← k]

private lemma stripCoeff {f : F.obj A ⟶ F.obj B}
    {g i : A ⟶ B} (e : f = F.map g) (k : g = i) :
    f ≫ eqToHom rfl = eqToHom rfl ≫ F.map i := by
  simp [e,k]

end

theorem inventory_reflects :
    (inventory B S V e).Reflects (system B S hs) where
  frame _ _ := rfl
  step X {_ _} h {_} g hr := by
    exact stripStep (cold B) (system_arr_zero B S hs X h) (static_step B hs X h g hr)
  naturality f a := by
    exact stripCoeff (cold B) (system_map_cold B S hs f a) (static_coeff B hs f a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
