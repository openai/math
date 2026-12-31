module

public import OAI.NumberTheory.Langlands.AG.Trdeg
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Dimension formula

For schemes locally of finite expansion over a field,
`dimCl` is additive over the base and the fiber.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {K A : CommAlgCat.{0} k} {X Y : Space k}

lemma residueFrom_comp (f : X ⟶ Y) (g : Y ⟶ Spec K)
    [IsScheme Y] (x : X.Pt) (y : Y.Pt) (h : ptMap f x = y) :
    residueFrom g y ≫ residueMap f x y h = residueFrom (f ≫ g) x := by
  change (Spec K).map _ (g.app (residuePoint y)) = _
  rw [← g.naturality, map_residueMap]
  rfl

lemma residue_fiber_square [IsScheme X] [IsScheme Y] (f : X ⟶ Y)
    (y : Y.Pt) (z : (fiber f y).Pt) :
    residueMap f _ _ (fiber.maps f y z) ≫ residueMap (fiber.ι f y) z _ rfl =
    residueFrom (fiber.proj f y) z := by
  apply residue_ext
  rw [map_comp, map_residueMap, ← f.naturality, map_residueMap]
  exact congrArg (·.app (residuePoint z)) (fiber.isPullback f y).w

variable {f : X ⟶ Y} {g : Y ⟶ Spec K}

namespace LocallyFiniteExpansion

lemma onFiber (hf : LocallyFiniteExpansion f) (y : Y.Pt) :
    LocallyFiniteExpansion (fiber.proj f y) :=
  ⟨hf.representable.base (fiber.isPullback f y), hf.charts.base (fiber.isPullback f y)⟩

lemma fiber_dimCl [IsScheme X] [IsScheme Y] (hf : LocallyFiniteExpansion f)
    (y : Y.Pt) (z : (fiber f y).Pt) :
    dimCl z = tdim (residueMap f _ _ (fiber.maps f y z)) := by
  have : IsScheme (fiber f y) := (hf.onFiber y).representable.here
  have := residueMap_iso (fiber.ι f y) z _ rfl
  rw [(hf.onFiber y).dimCl_eq_tdim (Field.toIsField _), ← residue_fiber_square,
    ← tdim_add _ _ (Field.toIsField _) (Field.toIsField _) (Field.toIsField _),
    tdim_zero_iso (residueMap (fiber.ι f y) z _ rfl), add_zero]

lemma dimCl_add' [IsScheme Y] (hX : LocallyFiniteExpansion (f ≫ g))
    (hY : LocallyFiniteExpansion g) (hK : IsField K)
    (x : X.Pt) (y : Y.Pt) (e : ptMap f x = y) :
    dimCl x = dimCl y + tdim (residueMap f x y e) := by
  rw [hX.dimCl_eq_tdim hK, hY.dimCl_eq_tdim hK,
    tdim_add _ _ hK (Field.toIsField _) (Field.toIsField _), residueFrom_comp]

lemma dimCl_formula' (hf : LocallyFiniteExpansion f)
    (hX : LocallyFiniteExpansion (f ≫ g))
    (hY : LocallyFiniteExpansion g) (hK : IsField K)
    (y : Y.Pt) (z : (fiber f y).Pt) :
    dimCl (ptMap (fiber.ι f y) z) = dimCl y + dimCl z := by
  have : IsScheme X := hX.representable.here
  have : IsScheme Y := hY.representable.here
  rw [hf.fiber_dimCl y]
  exact hX.dimCl_add' hY hK _ _ _

end LocallyFiniteExpansion

lemma FibersPureDim.fiber {d : ℕ} (h : FibersPureDim f d) (y : Y.Pt) :
    PureDim (AG.fiber f y) d :=
  h (Field.toIsField _) (AG.fiber.isPullback f y)

namespace Flat

open Langlands

private lemma goingDown_spec {u : X ⟶ Spec A} (h : Flat u) :
    GeneralizingMap (ptMap u) := by
  have : IsScheme X := h.representable.here
  intro x y he
  obtain ⟨B, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  let φ : A ⟶ B := u.app s
  let := φ.hom.toRingHom.toAlgebra
  have : Module.Flat A B := h.charts.here s hs
  have e : GeneralizingMap (primeMap φ) :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp
      (inferInstanceAs (Algebra.HasGoingDown A B))
  have hh := he.map (ptSpec A).continuous
  rw [ptMap_point, ptSpec_point] at hh
  obtain ⟨q, hq, eq⟩ := e hh
  refine ⟨point s q, hq.map (continuous_point s), (ptSpec A).injective ?_⟩
  rw [ptMap_point, ptSpec_point]
  exact eq

lemma goingDown [IsScheme Y] (hf : Flat f) : GeneralizingMap (ptMap f) := by
  intro x y he
  obtain ⟨A, s, hs, hx⟩ := IsScheme.exists_chart (ptMap f x)
  rw [← range_ptMap_ofPoint] at hx
  obtain ⟨q, eq⟩ := he.mem_open (OpenImm.isOpen hs) hx
  obtain ⟨p, ep⟩ := hx
  rw [← eq, ← ep, hs.pt.isInducing.specializes_iff] at he
  have sq := pb.isPullback f (ofPoint s)
  obtain ⟨z, ez, ez'⟩ := sq.exists_pt x p ep.symm
  rw [← ez'] at he
  obtain ⟨w, hw, ew⟩ := goingDown_spec
    ⟨hf.representable.base sq, hf.charts.base sq⟩ he
  exact ⟨ptMap (pb.fst _ _) w, ez ▸ hw.map (continuous_ptMap _),
    by rw [sq.pt_comm, ew, eq]⟩

lemma isMin [IsScheme Y] (hf : Flat f) {x : X.Pt} (hx : IsMin x) :
    IsMin (ptMap f x) := by
  intro y h
  obtain ⟨z, hz, rfl⟩ := hf.goingDown h
  exact ptMap_mono f (hx hz)

end Flat

lemma fiber.isMin [IsScheme X] [IsScheme Y] (y : Y.Pt) {z : (fiber f y).Pt}
    (h : IsMin (ptMap (fiber.ι f y) z)) : IsMin z :=
  fun _ hw => (fiber.embedding f y).isInducing.specializes_iff.mp
    (h (ptMap_mono _ hw))

lemma Flat.pureDim' (h : Flat f) (hf : LocallyFiniteExpansion f)
    (hX : LocallyFiniteExpansion (f ≫ g))
    (hY : LocallyFiniteExpansion g) (hK : IsField K)
    {d e : ℕ} (hd : FibersPureDim f d) (he : PureDim Y e) :
    PureDim X (d + e) := by
  have : IsScheme X := hX.representable.here
  have : IsScheme Y := hY.representable.here
  intro x hx
  obtain ⟨z, hz⟩ := fiber.exists_pt f (ptMap f x) x rfl
  rw [← hz, hf.dimCl_formula' hX hY hK,
    hd.fiber _ z (fiber.isMin _ (by rwa [hz])),
    he _ (h.isMin hx), Nat.cast_add, add_comm]

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

namespace LocallyFiniteExpansion

lemma dimCl_add [IsScheme Y] (f : X ⟶ Y)
    (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    (x : X.Pt) (y : Y.Pt) (e : ptMap f x = y) :
    dimCl x = dimCl y + tdim (residueMap f x y e) :=
  dimCl_add' (f := f) (g := toPt Y ≫ (ptIso k).hom)
    hX.toBase hY.toBase (Field.toIsField k) x y e

lemma dimCl_image_le (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    (f : X ⟶ Y) (x : X.Pt) :
    dimCl (ptMap f x) ≤ dimCl x := by
  have := hY.scheme
  rw [dimCl_add f hX hY x _ rfl]
  exact le_self_add

lemma dimCl_mono (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    (f : X ⟶ Y) [Mono f] (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x := by
  have := hX.scheme
  have := hY.scheme
  have := residueMap_iso f x _ rfl
  rw [dimCl_add f hX hY x _ rfl, tdim_zero_iso, add_zero]

lemma dimCl_formula (hf : LocallyFiniteExpansion f)
    (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    (y : Y.Pt) (z : (fiber f y).Pt) :
    dimCl (ptMap (fiber.ι f y) z) = dimCl y + dimCl z :=
  hf.dimCl_formula' (g := toPt Y ≫ (ptIso k).hom)
    hX.toBase hY.toBase (Field.toIsField k) y z

end LocallyFiniteExpansion

lemma Flat.pureDim (h : Flat f) (hf : LocallyFiniteExpansion f)
    (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    {d e : ℕ} (hd : FibersPureDim f d) (he : PureDim Y e) :
    PureDim X (d + e) :=
  h.pureDim' (g := toPt Y ≫ (ptIso k).hom) hf
    hX.toBase hY.toBase (Field.toIsField k) hd he

end OAI.NumberTheory.Langlands.AG
