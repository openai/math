module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Curves with two marked disks

Geometric data used for excision at 0 and ∞ of P¹ (also after
shrinking the base curve). Over k algebraically closed.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open Polynomial
open scoped PowerSeries LaurentSeries

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

namespace Shore

variable (k : Type) [Field k]

abbrev D := Sp k⟦X⟧
abbrev E := Sp k⸨X⸩

abbrev inc : Sp k ⟶ D k := Sp.map PowerSeries.constantCoeff
abbrev puncture : E k ⟶ D k := Sp.map (algebraMap _ _)
abbrev dep : D k ⟶ Sp k[X] := Sp.map Polynomial.coeToPowerSeries.ringHom

variable {k} (σ : k →+* k)
abbrev rot : D k ⟶ D k := Sp.map (PowerSeries.map σ)
abbrev spin : E k ⟶ E k := Sp.map (La.Lmap σ)


lemma inc_rot : inc k ≫ rot σ = Sp.map σ ≫ inc k := by
  unfold inc rot
  rw [← Sp.map_comp, ← Sp.map_comp]
  refine congrArg Sp.map (RingHom.ext fun x => ?_)
  simpa only [RingHom.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff] using
    PowerSeries.coeff_map σ 0 x

lemma spin_in : spin σ ≫ puncture k = puncture k ≫ rot σ := by
  unfold spin puncture rot
  rw [← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (fun x => La.Lmap_coe σ x))

lemma inc_center (x : Sp k) : inc k x = IsLocalRing.closedPoint _ := by
  rw [Subsingleton.elim x (IsLocalRing.closedPoint _)]
  have := IsLocalHom.of_surjective _ (PowerSeries.constantCoeff_surj (R := k))
  exact IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff (R := k))

end Shore
open Shore

/-- A curve with two boundary disks. -/
structure Coast (k : Type) [Field k] (U : Scheme.{0}) where
  P : Scheme.{0}
  π : P ⟶ Sp k
  j : U ⟶ P
  disk (v : Bool) : D k ⟶ P
  tip (v : Bool) : E k ⟶ U
  sq (v) : tip v ≫ j = puncture k ≫ disk v
  secn (v) : (inc k ≫ disk v) ≫ π = 𝟙 _
  ends : Function.Injective fun v => (inc k ≫ disk v) default
  cmp : (Set.range j)ᶜ = Set.range fun v => (inc k ≫ disk v) default
  chart (v) :
    ∃ (Y : Scheme.{0}) (f : P ⟶ Y) (c : Sp k[X] ⟶ Y),
      IsOpenImmersion c ∧ disk v ≫ f = dep k ≫ c
  [imm : IsOpenImmersion j]
  [conn : ConnectedSpace P]
  dim : SmoothOfRelativeDimension 1 π
  [sep : IsSeparated π]
  [qc : QuasiCompact π]
  affU : IsAffine U

variable {k : Type} [Field k] {U : Scheme.{0}}
namespace Coast
variable (C : Coast k U)
attribute [instance] imm conn sep qc

abbrev base := C.j ≫ C.π
abbrev edge (v : Bool) := inc k ≫ C.disk v

lemma out (v : Bool) : (C.edge v) default ∉ Set.range C.j :=
  C.cmp.ge (Set.mem_range_self v)

instance : Smooth C.π := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp C.dim).1

instance : CompactSpace C.P := QuasiCompact.compactSpace_of_compactSpace C.π

instance : AlgebraicGeometry.IsIntegral C.P := C.π.isIntegral_of_smooth


include C in
lemma connected : ConnectedSpace U := by
  have : Nonempty U := ⟨C.tip false default⟩
  have := C.j.isOpenEmbedding.irreducibleSpace
  infer_instance

instance : IsAffineHom C.j := by
  have := C.affU
  exact IsAffineHom.of_comp _ C.π

instance (v) : IsClosedImmersion (C.edge v) := by
  have : IsClosedImmersion ((C.edge v) ≫ C.π) := by rw [edge, C.secn]; infer_instance
  exact .of_comp _ C.π

lemma closed (v) : IsClosed ({C.edge v default} : Set C.P) := by
  rw [← Set.range_unique]
  exact (C.edge v).isClosedMap.isClosed_range

lemma base_dim : SmoothOfRelativeDimension 1 C.base :=
  letI := C.dim
  smoothOfRelativeDimension_comp 0 1 _ _

/-- Semilinear motion respecting the disks. -/
structure Motion (C : Coast k U) (σ : k →+* k) where
  main : U ⟶ U
  total : C.P ⟶ C.P
  sq : C.j ≫ total = main ≫ C.j
  semi : total ≫ C.π = C.π ≫ Sp.map σ
  disk (v) : C.disk v ≫ total = rot σ ≫ C.disk v

variable {C} {σ : k →+* k} (m : C.Motion σ)

lemma Motion.tip (v) : C.tip v ≫ m.main = spin σ ≫ C.tip v := by
  rw [← cancel_mono C.j, Category.assoc, ← m.sq, ← Category.assoc, C.sq, Category.assoc,
    m.disk, Category.assoc (spin _), C.sq, ← Category.assoc (spin _), spin_in, Category.assoc]

lemma Motion.semi_main : m.main ≫ C.base = C.base ≫ Sp.map σ := by
  rw [base, ← Category.assoc, ← m.sq, Category.assoc, m.semi, Category.assoc]

lemma Motion.edge (v) : C.edge v ≫ m.total = Sp.map σ ≫ C.edge v := by
  rw [Coast.edge, Category.assoc, m.disk, ← Category.assoc, inc_rot, Category.assoc]

/-- Auxiliary cut along a smaller open, with affine curve after restoring
the two boundary points. We don't require a comparison of the
compactifications. -/
structure Cut (C : Coast k U) where
  U' : Scheme.{0}
  small : Coast k U'
  [aff : IsAffine small.P]
  u : U' ⟶ U
  [imm : IsOpenImmersion u]
  sq (v) : small.tip v ≫ u = C.tip v


attribute [instance] Cut.imm Cut.aff

instance (K : C.Cut) : IsAffine K.U' := K.small.affU
instance (K : C.Cut) : ConnectedSpace K.U' := K.small.connected

end Coast
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
