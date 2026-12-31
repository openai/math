module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-! # Changing array coordinates -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Coordinates

open Arith Filter
open scoped Ac

variable {I : Type} {c : Clock I} {R : I → Arith} {J : ∀ i, Ribbon (R i).B}
  {X Y : PureWire c}

@[expose] def toShelf (a : Coordinates J X) (i : I) :
    IsoA (a i).obj (shelf (J i) X i).obj :=
  (a i).iso

theorem incl_toShelf (a : Coordinates J X) (i : I) (j) :
    (a i).incl j ≫ₐ (a.toShelf i).hom = (shelf (J i) X i).incl j :=
  (a i).incl_iso_hom j

theorem toShelf_proj (a : Coordinates J X) (i : I) (j) :
    (a.toShelf i).hom ≫ₐ (shelf (J i) X i).proj j = (a i).proj j :=
  (a i).iso_hom_proj j

theorem IsMap.toShelf {a : Coordinates J X} {b : Coordinates J Y} {f m}
    (h : a.IsMap b f m) :
    ∀ᶠ i in c.U.f, f i ≫ₐ (b.toShelf i).hom =
      (a.toShelf i).hom ≫ₐ shelfMap (J i) X Y i (m i) := by
  refine h.mono fun i hi => (shelf (J i) Y i).ext_in fun k => (a i).ext_out fun j => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, toShelf_proj, hi, raₐ% incl_toShelf, shelfMap_spec]

set_option backward.isDefEq.respectTransparency.types false in
theorem IsMul.toShelf {a : Coordinates J X} {b : Coordinates J Y}
    {t : Coordinates J (X.tensor Y)} {f} (h : a.IsMul b t f) :
    ∀ᶠ i in c.U.f, f i ≫ₐ (t.toShelf i).hom =
      (a.toShelf i).hom ⊗ₐ (b.toShelf i).hom ≫ₐ (shelfMul (J i) X Y i).hom := by
  refine h.mono fun i hi => ((a i).tensor (b i)).ext_out ?_
  rintro ⟨j,k⟩
  change (a i).incl j ⊗ₐ (b i).incl k ≫ₐ _ = (a i).incl j ⊗ₐ (b i).incl k ≫ₐ _
  erw [raₐ% hi j k, incl_toShelf, raₐ% tMap_seq_tMap, incl_toShelf, incl_toShelf, shelfMul_incl]

theorem IsUnit.toShelf {a : Coordinates J c.unit} {f} (h : a.IsUnit f) :
    ∀ᶠ i in c.U.f, f i ≫ₐ (a.toShelf i).hom = aid _ ≫ₐ (shelfUnit (J i) c i).hom := by
  refine h.mono fun i hi => ?_
  erw [hi, Mor.seq_assoc, incl_toShelf, Mor.aid_seq, shelfUnit_hom]

private theorem neu_iso {O : Arith} {A B : O.Bundle} (e : IsoA B.obj A.obj)
    (h : A.Neutral) : B.Neutral := by
  obtain ⟨d,t⟩ := A.neutral_iff_tilt.mp h
  exact B.neutral_iff_tilt.mpr ⟨(O.deg_iso e).trans d, (B.tiltSup_iso A e [] 0).ge.trans t⟩

variable (a : Coordinates J X) (hJ : ∀ i, (J i).Valid)
include hJ

theorem neutral (i : I) : (a.arr i).Neutral := by
  let q := biproData (fun _ : X.idx i => ((hJ i).neutral (X.energy i)).inN)
  let e : IsoA (a i).obj ((R i).nIncl q.obj) :=
    (a i).iso.trans ((R i).nIncl.mapBipro q).iso.symm
  exact neu_iso ((R i).obj.iso e) ((R i).neutral_ofN q.obj)

theorem rank (i : I) : (a.arr i).rank = X.massAt i := by
  let := Fintype.ofFinite (X.idx i)
  refine ((len _).iso ((R i).gen.mapBipro (a i)).iso).trans ?_
  have e : len _ ((R i).gen ((J i).obj (X.energy i))) = _ := (hJ i).rank _
  rw [Length.apply_bipro]
  simp [e, PureWire.massAt, PureWire.size, Nat.card_eq_fintype_card]

theorem ui : UI c.U a.arr := by
  obtain ⟨M,h⟩ := X.bounded_mass
  exact UI.of_neutral ⟨M,h.mono fun i hi => (a.rank hJ i).le.trans hi⟩ (.of_forall (a.neutral hJ))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Coordinates
