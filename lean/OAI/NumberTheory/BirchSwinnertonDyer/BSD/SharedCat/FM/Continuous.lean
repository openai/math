module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product

/-!
# Continuous FM

Element calculations when the FM embedding preserves small limits.
Use on pro-categories; see [ProLimits](ProLimits.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM

open _root_.CategoryTheory CategoryTheory Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [PreservesLimitsOfSize.{0,0} (embedding C)]
  {J : Type} [SmallCategory J] {F : J ⥤ C} {c : Cone F}

lemma limit_unique (hc : IsLimit c) (x : ∀ j, El (F.obj j))
    (hx : ∀ {i j} (u : i ⟶ j), ap (F.map u) (x i) = x j) :
    ∃! y : El c.pt, ∀ j, ap (c.π.app j) y = x j :=
  (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (embedding C ⋙ forget _) hc⟩ x
    (fun u ↦ hx u)

lemma limit_exists (hc : IsLimit c) (x : ∀ j, El (F.obj j))
    (hx : ∀ {i j} (u : i ⟶ j), ap (F.map u) (x i) = x j) :
    ∃ y : El c.pt, ∀ j, ap (c.π.app j) y = x j :=
  (limit_unique hc x hx).exists

lemma limit_ext (hc : IsLimit c) {x y : El c.pt}
    (h : ∀ j, ap (c.π.app j) x = ap (c.π.app j) y) : x = y :=
  (limit_unique hc _ (by intros; erw [← ap_comp, c.w]; rfl)).unique h (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
lemma lift_limit {G : J ⥤ C} [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]
    (g : F ⟶ G) (b : ∀ j, El (G.obj j))
    (hb : ∀ {i j} (u : i ⟶ j), ap (G.map u) (b i) = b j)
    (h : ∀ j, ∃ x, ap (g.app j) x = b j) :
    ∃ x : El (limit F), ∀ j, ap (g.app j) (ap (limit.π F j) x) = b j := by
  obtain ⟨z,hz⟩ := limit_exists (limit.isLimit G) b hb
  have van : ap (cokernel.π (lim.map g)) z = 0 := by
    apply injective_ap (cokernelComparison g lim)
    rw [map_zero, ← ap_comp, π_comp_cokernelComparison]
    apply limit_ext (limit.isLimit _)
    intro j
    obtain ⟨y,hy⟩ := h j
    change ap (limit.π _ _) _ = _
    have e : g.app j ≫ (cokernel.π g).app j = 0 :=
      NatTrans.congr_app (cokernel.condition g) _
    erw [map_zero, ← ap_comp, limMap_π, ap_comp, hz, ←hy, ← ap_comp, e, ap_zero]
  obtain ⟨x, rfl⟩ := (cokernel_iff _ _).mp van
  refine ⟨x, fun j ↦ ?_⟩
  rw [← ap_comp, ← limMap_π]
  exact (ap_comp _ _ _).trans (hz j)

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  {X : C} {ι : Type} {Y : ι → C}

set_option backward.isDefEq.respectTransparency false in
/-- A linear system given by morphisms and FM elements
has a solution if every finite subsystem does. -/
lemma compact_solve
    (g : ∀ i, X ⟶ Y i) (b : ∀ i, El (Y i))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, ap (g i) x = b i) :
    ∃ x, ∀ i, ap (g i) x = b i := by
  let η := (Finset ι)ᵒᵖ
  let y (s : η) (i : s.unop) := Y i
  let restrict {s t : η} (f : s ⟶ t) (i : t.unop) : s.unop := ⟨i, f.unop.le i.property⟩
  let G : η ⥤ C :=
    { obj := fun s ↦ ∏ᶜ y s
      map := fun {s _} f ↦ Pi.lift (fun i ↦ Pi.π (y s) (restrict f i))
      map_id := fun s ↦ by
        apply Pi.hom_ext; intro i
        erw [Category.id_comp, Pi.lift_comp_π]
      map_comp := fun f f' ↦ by
        apply Pi.hom_ext; intro i
        erw [Category.assoc (obj:=C), Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
        }
  let Gπ : (Functor.const η).obj X ⟶ G :=
    { app := fun s ↦ Pi.lift (fun i ↦ g i)
      naturality := by
        intro s t f
        erw [Functor.const_obj_map, Category.id_comp]
        apply Pi.hom_ext; intro i
        erw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
        }
  let bG (s : η) : El (G.obj s) := piTuple (y s) (fun i ↦ b i)
  have step (s : η) (x : El X) :
      ap (Gπ.app s) x = bG s ↔ ∀ i ∈ s.unop, ap (g i) x = b i := by
    erw [ap_pi_lift]
    change (piTuple _ _ = piTuple _ _) ↔ _
    rw [EmbeddingLike.apply_eq_iff_eq, funext_iff]
    exact Subtype.forall
  have solv (s) : ∃ x, ap (Gπ.app s) x = bG s := by
    obtain ⟨x,hx⟩ := h s.unop
    exact ⟨x,(step _ _).mpr hx⟩
  have nat {s t} (a : s ⟶ t) : ap (G.map a) (bG s) = bG t := by
    obtain ⟨x,hx⟩ := h s.unop
    erw [← (step _ _).mpr hx, ← ap_comp, ← Gπ.naturality a,
      Functor.const_obj_map, Category.id_comp]
    exact (step _ _).mpr (fun i hi ↦ hx i (a.unop.le hi))
  obtain ⟨x,hx⟩ := lift_limit Gπ bG nat solv
  refine ⟨ap (limit.π _ (.op ∅)) x, fun i ↦ ?_⟩
  let a : (Opposite.op ({i} : Finset ι)) ⟶ Opposite.op ∅ :=
    (homOfLE (Finset.empty_subset _)).op
  erw [← limit.w _ a, Functor.const_obj_map, Category.comp_id]
  exact (step _ _).mp (hx (.op {i})) i (Finset.mem_singleton_self _)

lemma compact_solve_directed [Preorder ι] [IsDirectedOrder ι]
    (g : ∀ i, X ⟶ Y i) (b : ∀ i, El (Y i))
    (h : ∀ j, ∃ x, ∀ i ≤ j, ap (g i) x = b i) :
    ∃ x, ∀ i, ap (g i) x = b i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0,isEmptyElim⟩
  refine compact_solve g b fun s ↦ ?_
  obtain ⟨j,hj⟩ := s.exists_le
  obtain ⟨x,hx⟩ := h j
  exact ⟨x, fun i hi ↦ hx i (hj i hi)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM
