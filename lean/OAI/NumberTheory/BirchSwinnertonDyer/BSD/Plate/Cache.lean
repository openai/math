module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube.CubeAug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# The compact-support diagram
-/

@[expose] public section


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Common AlgebraicGeometry CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

/-! Implementation detail: changing the point types. -/

namespace CacheCopy

structure Pack (A : Type) where
  ty : Type
  eqv : ty ≃ A

variable (X : QP R) (e : ∀ {S : Type} [CommRing S] (a : R →+* S), Pack (X.space.pt a))

@[instance_reducible]
def space : Sch R where
  pt a := (e a).ty
  map i h y := (e _).eqv.symm (X.space.map i h ((e _).eqv y))
  representable := ⟨Sch.modelVia X.space (fun a => (e a).eqv)
    (fun _ _ _ => Equiv.apply_symm_apply ..)⟩

@[instance_reducible]
def spaceIso : space X e ≅ X.space where
  hom := ⟨fun a => (e a).eqv, fun _ _ _ => Equiv.apply_symm_apply ..⟩
  inv := ⟨fun a => (e a).eqv.symm, fun i h y => by
    change _ = (e _).eqv.symm (X.space.map i h ((e _).eqv ((e _).eqv.symm y)))
    rw [Equiv.apply_symm_apply]⟩
  hom_inv_id := Sch.hom_ext fun _ _ => Equiv.symm_apply_apply ..
  inv_hom_id := Sch.hom_ext fun _ _ => Equiv.apply_symm_apply ..

private theorem isIso : IsIso (spaceIso X e).hom.scheme.left :=
  (Sch.isIso_scheme_iff _).mpr inferInstance

@[instance_reducible]
def copy : QP R where
  space := space X e
  smooth := by
    have := isIso X e
    rw [← Over.w (spaceIso X e).hom.scheme]
    infer_instance
  qc := by
    have := isIso X e
    rw [← Over.w (spaceIso X e).hom.scheme]
    infer_instance
  qp := X.qp.of_iso (spaceIso X e)

@[instance_reducible]
def iso : copy X e ≅ X := QP.isoMk (spaceIso X e)

end CacheCopy

/-! Compact formulas for point types and maps, to help definitional equalities. -/

namespace CellCopy

structure Scope (I : Type) where
  A : Type
  Z : I → A → Prop

variable {I : Type}

@[instance_reducible]
def pack (U : Scope I) (s : Finset I) :
    CacheCopy.Pack {x : U.A // ∀ i : s, U.Z i.val x} :=
  if h : s.card = 0 then
    ⟨U.A, ⟨fun x => ⟨x, fun i => (Finset.notMem_empty i.val
      (Finset.card_eq_zero.mp h ▸ (i.property : i.val ∈ s))).elim⟩,
      Subtype.val, fun _ => rfl, fun _ => rfl⟩⟩
  else ⟨_, .refl _⟩

@[instance_reducible]
def along {U V : Scope I} (f : U.A → V.A) (z : ∀ i x, U.Z i x → V.Z i (f x))
    {s t} (h : t ⊆ s) (x : (pack U s).ty) : (pack V t).ty :=
  let y := (pack U s).eqv x
  (pack V t).eqv.symm ⟨f y.val, fun i => z i.val _ (y.property ⟨i.val, h i.property⟩)⟩

variable {X : QP R} (D : Boundary X)

@[instance_reducible]
def here (a : R →+* S) : Scope D.I :=
  ⟨X.space.pt a, fun i x => (D.cut i).s.app x = 0⟩

@[instance_reducible]
def modelCube : DCube (QP R) D.I :=
  (DCube.quick (fun s : Finset D.I => D.stratum s)
    (fun h => D.stratumIncl h) (fun _ => rfl) (fun _ _ => rfl)).copy
    (fun s => CacheCopy.copy (D.stratum s) (fun a => pack (here D a) s))
    (fun _ => CacheCopy.iso ..)

end CellCopy

namespace Boundary

open CellCopy

variable {X : QP R} (D : Boundary X)

/-- Point type of the closed stratum, optimized to leave X unchanged
at the empty face. -/
@[instance_reducible]
def cellPack (s : Finset D.I) (a : R →+* S) :
    CacheCopy.Pack ((D.stratum s).space.pt a) :=
  pack (here D a) s

@[instance_reducible]
def cell (s : Finset D.I) : QP R where
  space := {
    pt a := (pack (here D a) s).ty
    map i w := along (U := here D _) (V := here D _)
      (X.space.map i w) (by refine Dia.proofField _ ?_; exact (fun _ _ h => Cut.Zero.map h i w))
      (Finset.Subset.refl s)
    representable := by refine Dia.proofField _ ?_; exact ((modelCube D).X s).space.representable }
  smooth := by refine Dia.proofField _ ?_; exact ((modelCube D).X s).smooth
  qc := by refine Dia.proofField _ ?_; exact ((modelCube D).X s).qc
  qp := by refine Dia.proofField _ ?_; exact ((modelCube D).X s).qp

/-- Cells are (a re-expression of) closed strata. -/
@[instance_reducible]
def cellIso (s : Finset D.I) : D.cell s ≅ D.stratum s :=
  CacheCopy.iso (D.stratum s) (D.cellPack s)

theorem cell_empty : D.cell ∅ = X := rfl

theorem cell_bc (a : R →+* S) (s) : (D.bc a).cell s = (D.cell s).bc a := rfl

/-- Cube of closed strata, mapping from larger sets of indices
to smaller. -/
@[instance_reducible]
def ccube : DCube (QP R) D.I :=
  DCube.quick D.cell (fun h => ⟨{
    app a := along (U := here D a) (V := here D a) id (fun _ _ z => z) h
    naturality := by refine Dia.proofField _ ?_; exact ((modelCube D).face h).hom.naturality }⟩)
    (modelCube D).face_self (modelCube D).face_trans

theorem ccube_empty : D.ccube.X ∅ = X := rfl

theorem ccube_bc (a : R →+* S) : (D.bc a).ccube = D.ccube.map (QP.baseChange a) := rfl

/-- Compact-support diagram (when X is projective). -/
abbrev cache [LinearOrder D.I] : Dia (QP R) := D.ccube.dia

theorem cache_bc [LinearOrder D.I] (a : R →+* S) :
    (D.bc a).cache = D.cache.bc a := rfl

abbrev cellι (s : Finset D.I) : D.cell s ⟶ X :=
  D.ccube.face (Finset.empty_subset s)

theorem cellι_eq (s) :
    D.cellι s = (D.cellIso s).hom ≫ D.stratumι s := rfl

theorem face_cellι {s t : Finset D.I} (h : t ⊆ s) :
    D.ccube.face h ≫ D.cellι t = D.cellι s := D.ccube.face_trans ..

instance (s : Finset D.I) : IsClosedImmersion (D.cellι s).hom.scheme.left := by
  rw [cellι_eq, QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

instance (s : Finset D.I) : Mono (D.cellι s) := by
  rw [cellι_eq]
  infer_instance

instance {s t : Finset D.I} (h : t ⊆ s) :
    IsClosedImmersion (D.ccube.face h).hom.scheme.left := by
  have : IsClosedImmersion
      ((D.ccube.face h).hom.scheme.left ≫ (D.cellι t).hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← QP.comp_hom, face_cellι]
    infer_instance
  exact IsClosedImmersion.of_comp _ (D.cellι t).hom.scheme.left

theorem cell_proj (h : X.Proj) (s) : (D.cell s).Proj :=
  h.of_proper (D.cellι s)

theorem cell_dim {d} (h : X.Dim d) (s) : (D.cell s).Dim (d - s.card) := by
  have : (D.stratum s).Dim (d - Nat.card ↥s) := (D.sub s).dim h
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  exact this.of_etale (D.cellIso s).hom

theorem range_cellι (s) {a : R →+* S} (x : X.space.pt a) :
    x ∈ Set.range ((D.cellι s).hom.app a) ↔ ∀ i ∈ s, (D.cut i).Zero x := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact ((D.cellIso s).hom.hom.app a y).property ⟨i, hi⟩
  · intro h
    let y : (D.stratum s).space.pt a := ⟨x, fun i => h i.val i.property⟩
    exact ⟨(D.cellPack s a).eqv.symm y,
      congrArg Subtype.val ((D.cellPack s a).eqv.apply_symm_apply y)⟩

theorem range_cellι_singleton (i) {a : R →+* S} (x : X.space.pt a) :
    x ∈ Set.range ((D.cellι {i}).hom.app a) ↔ (D.cut i).Zero x := by
  rw [range_cellι]; simp

theorem cell_zero {s : Finset D.I} {i : D.I} (h : i ∈ s) {a : R →+* S}
    (y : (D.cell s).space.pt a) :
    (D.cut i).Zero ((D.cellι s).hom.app a y) :=
  (D.range_cellι _ _).mp ⟨y, rfl⟩ i h

theorem cell_bad [Nontrivial S] {s : Finset D.I} (h : s.Nonempty) {a : R →+* S}
    (y : (D.cell s).space.pt a) :
    ¬D.Good ((D.cellι s).hom.app a y) := by
  obtain ⟨i, hi⟩ := h
  exact fun e => (e i).not_zero (D.cell_zero hi y)

theorem good_iff_cell {k : Type} [Field k] {a : R →+* k} (x : X.space.pt a) :
    D.Good x ↔ ∀ i, x ∉ Set.range ((D.cellι {i}).hom.app a) := by
  simp only [Good, Cut.field, range_cellι_singleton]

/-- Mapping the cube to a pair, given a lift on each component. -/
@[instance_reducible]
def cellAug {A Y : QP R} (j : A ⟶ Y) [Mono j] (f : X ⟶ Y)
    (u : ∀ i, D.cell {i} ⟶ A) (e : ∀ i, u i ≫ j = D.cellι {i} ≫ f) :
    D.ccube.Aug j :=
  .ofMono f (fun _ h =>
    D.ccube.face (Finset.singleton_subset_iff.mpr h.choose_spec) ≫ u h.choose)
    (fun s h => by rw [Category.assoc, e, ← Category.assoc, face_cellι])

end Boundary

namespace SNC

variable (K : SNC R) [LinearOrder K.D.I]

/-- Cache compact-support diagram. -/
abbrev cache : Dia (QP R) := K.D.cache

theorem cache_bc (a : R →+* S) :
    (K.bc a).cache = K.cache.bc a := by with_reducible_and_instances rfl

theorem cache_proj (s) : (K.cache.X s).Proj := K.D.cell_proj K.proj s

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
