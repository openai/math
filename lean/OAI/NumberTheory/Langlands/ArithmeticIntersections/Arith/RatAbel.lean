module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Rational bundles: abelian & measured structure

Use coordinates inherited from G. Rationality by roofs supplies kernels
and cokernels and reflects invertibility. There is a quotient functor from
all coherent objects (`toRat`), also constructed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith}

theorem rat_faithful : R.ratClass.gen.Faithful := fun _ _ _ _ e => Subtype.ext e

namespace Bundle

variable {A B : R.Bundle}

def inRat (A : R.Bundle) : R.RatCat := A

def Rat.arrow {f : Mor A.gen B.gen} (h : A.Rat B f) :
    Mor A.inRat B.inRat := ⟨f,h⟩

theorem rat_arrow (f : Mor A.inRat B.inRat) :
    A.Rat B (R.ratClass.gen.map f) := f.2

def Rat.iso {e : IsoA A.gen B.gen} (h : A.Rat B e.hom) :
    IsoA A.inRat B.inRat :=
  ⟨h.arrow, h.inv.arrow, rat_faithful e.hom_inv, rat_faithful e.inv_hom⟩

end Bundle

theorem tors_isIso (X : R.C) : (R.η.map (R.tors X).proj).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, ← R.exact.sub_ker, Sb.ker_proj, R.sub_tors]
  exact ⟨rfl, R.exact.map_epic (R.tors X).proj_epic⟩

/-- The bundle modulo torsion, presented on exactly the original generic fiber. -/
@[instance_reducible] def ratBundle (R : Arith) (X : R.C) : R.Bundle :=
  ⟨(R.tors X).quot, R.η X, (tors_isIso X).iso.symm, inferInstance⟩

theorem mapIn_ratBundle (X : R.C) : (R.ratBundle X).mapIn (R.tors X).proj = aid _ :=
  (tors_isIso X).iso.hom_inv

theorem Bundle.rat_mapIn (A : R.Bundle) {X : R.C} (i : Mor X A.obj) :
    (R.ratBundle X).Rat A (A.mapIn i) :=
  (show (R.ratBundle X).Roof _ _ (R.tors X).proj i from by
    unfold Roof
    rw [mapIn_ratBundle]; exact Mor.aid_seq _).rat (tors_isIso X).epic

theorem mapIn_ratBundle_seq {X Y : R.C} (f : Mor X Y) :
    (R.ratBundle Y).mapIn (f ≫ₐ (R.tors Y).proj) = R.η.map f := by
  rw [Bundle.mapIn_seq, mapIn_ratBundle]
  exact Mor.seq_aid _

theorem rat_η {X Y : R.C} (f : Mor X Y) :
    (R.ratBundle X).Rat (R.ratBundle Y) (R.η.map f) :=
  mapIn_ratBundle_seq f ▸ Bundle.rat_mapIn _ _

theorem Bundle.rat_iso (A : R.Bundle) : (R.ratBundle A.obj).Rat A A.iso.hom := by
  have h : A.mapIn (aid _) = A.iso.hom := by simp [mapIn]
  exact h ▸ A.rat_mapIn _

def toRat (R : Arith) : AF R.C R.RatCat where
  obj X := (R.ratBundle X).inRat
  map f := (rat_η f).arrow
  map_aid X := rat_faithful (R.η.map_aid X)
  map_seq f g := rat_faithful (R.η.map_seq f g)
  map_add f g := rat_faithful (R.η.map_add f g)

private theorem Bundle.rat_kernel {A B : R.Bundle} {f : Mor A.gen B.gen} (hf : A.Rat B f) :
    ∃ (K : R.Bundle) (i : Mor K.gen A.gen), K.Rat A i ∧ i.Monic ∧ ExactA i f := by
  obtain ⟨D,u,w,r,h⟩ := rat_iff_roof.mp hf
  let U := (w.ker.incl ≫ₐ u).range
  refine ⟨R.ratBundle U.obj, A.mapIn U.incl, A.rat_mapIn _, ?_, ?_⟩
  · exact (R.exact.map_monic U.incl_monic).seq A.iso.hom_monic
  rw [ExactA.iff_range, mapIn_range, Sb.range_incl]
  change A.fiber (w.ker.incl ≫ₐ u).range = _
  rw [← mapIn_range, mapIn_seq, Mor.range_seq]
  change (A.mapIn u).push (R.η.sub w.ker) = _
  have e : (R.η.map w).ker = ((A.mapIn u) ≫ₐ f).ker := by
    unfold Roof at r
    rw [r]
    exact (B.iso.hom_monic.ker_seq _).symm
  rw [R.exact.sub_ker, e, ← Mor.pull_bot, Mor.seq_pull,
    ((A.mapIn_epic _).mpr h).push_pull, Mor.pull_bot]

private theorem Bundle.rat_coker {A B : R.Bundle} {f : Mor A.gen B.gen} (hf : A.Rat B f) :
    ∃ (K : R.Bundle) (p : Mor B.gen K.gen), B.Rat K p ∧ p.Epic ∧ ExactA f p := by
  obtain ⟨D,u,w,r,h⟩ := rat_iff_roof.mp hf
  refine ⟨R.ratBundle w.range.quot, B.iso.inv ≫ₐ R.η.map w.range.proj,
    B.rat_iso.inv.seq (rat_η _), B.iso.inv_epic.seq (R.exact.map_epic w.range.proj_epic),
    ExactA.iff_range.mpr ?_⟩
  unfold Roof at r
  rw [← ((A.mapIn_epic _).mpr h).range_seq f, r]
  change (B.mapIn w).range = (B.iso.inv ≫ₐ R.η.map w.range.proj).ker
  rw [mapIn, Mor.range_seq, ← Mor.pull_bot, Mor.seq_pull, Mor.pull_bot,
    ← R.exact.sub_ker, Sb.ker_proj, R.exact.sub_range, IsoA.push_eq_pull]

instance ratAbel : Abel R.RatCat where
  model := {
    El := fun X => El (R.ratClass.gen X)
    act := fun f => (R.ratClass.gen.map f).addHom
    act_aid := fun x => Mor.aid_apply x
    act_seq := fun f g => Mor.seq_apply (R.ratClass.gen.map f) (R.ratClass.gen.map g)
    act_add := fun f g => Mor.add_apply (R.ratClass.gen.map f) (R.ratClass.gen.map g)
  }
  good := {
    faithful := fun _ _ h => rat_faithful (Mor.ext h)
    hasKer := by
      intro X Y f
      obtain ⟨K,i,hi,m,e⟩ := Bundle.rat_kernel (Bundle.rat_arrow f)
      exact ⟨K.inRat, hi.arrow, m, e⟩
    hasCoker := by
      intro X Y f
      obtain ⟨K,p,hp,m,e⟩ := Bundle.rat_coker (Bundle.rat_arrow f)
      exact ⟨K.inRat, hp.arrow, m, e⟩
    reflects := by
      intro X Y f h
      have u : (R.ratClass.gen.map f).IsIso := Mor.isIso_iff.mpr h
      have r : Bundle.Rat X Y u.iso.hom := Bundle.rat_arrow f
      exact ⟨r.iso.inv, r.iso.hom_inv, r.iso.inv_hom⟩
  }

theorem rat_short {X Y Z : R.RatCat} (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g ↔ ShortExactA (R.ratClass.gen.map f) (R.ratClass.gen.map g) :=
  ⟨fun h => ⟨h.monic,h.exact,h.epic⟩, fun h => ⟨h.monic,h.exact,h.epic⟩⟩

theorem rat_exact : R.ratClass.gen.Exact := fun _ _ _ _ _ h =>
    (rat_short _ _).mp h

theorem toRat_exact : R.toRat.Exact := fun _ _ _ _ _ h =>
    (rat_short _ _).mpr (R.exact h)

instance : Measured R.RatCat where
  len := (len R.G).precomp rat_exact
  faithful X h := by
    have h0 := len_faithful R.G (R.ratClass.gen X) h
    exact rat_faithful h0

instance : TensorMeasured R.RatCat where
  tLeft_exact X := fun _ _ _ _ _ h =>
    (rat_short _ _).mpr (tLeft_exact (R.ratClass.gen X) (rat_exact h))
  tRight_exact X := fun _ _ _ _ _ h =>
    (rat_short _ _).mpr (tRight_exact (R.ratClass.gen X) (rat_exact h))
  len_tUnit' := len_tUnit R.G
  len_tObj X Y := len_tObj (R.ratClass.gen X) (R.ratClass.gen Y)

theorem rat_scales : R.ratClass.gen.Scales 1 :=
  ⟨rat_exact, fun X => (one_mul (len R.RatCat X)).symm, zero_le_one⟩

theorem len_toRat (X : R.C) : len R.RatCat (R.toRat X) = R.rank (R.η X) := rfl

theorem rat_mul (X Y : R.C) :
    ((R.ratBundle X).tensor (R.ratBundle Y)).Rat (R.ratBundle _) (R.ηT.mul X Y).hom := by
  let i := (R.tors X).proj ⊗ₐ (R.tors Y).proj
  let A := (R.ratBundle X).tensor (R.ratBundle Y)
  refine Bundle.Rat.inv (A := R.ratBundle (X ⊗ₒ Y)) (B := A) (e := (R.ηT.mul X Y).symm) ?_
  have e : A.mapIn i = (R.ηT.mul X Y).symm.hom := by
    apply (R.ηT.mul X Y).hom_isIso.cancel_left.mp
    rw [Bundle.mapIn_tensor, mapIn_ratBundle, mapIn_ratBundle]
    exact (tMap_aid _ _).trans (R.ηT.mul X Y).hom_inv.symm
  exact e ▸ A.rat_mapIn i

def toRatT (R : Arith) : TFun R.C R.RatCat where
  toAF := R.toRat
  mul X Y := (rat_mul X Y).iso
  unit := (Bundle.rat_iso (tUnit R.B)).iso.symm
  mul_nat f g := rat_faithful (R.ηT.mul_nat f g)
  assoc X Y Z := rat_faithful (R.ηT.assoc X Y Z)
  braid X Y := rat_faithful (R.ηT.braid X Y)
  lunit X := rat_faithful (R.ηT.lunit X)
  runit X := rat_faithful (R.ηT.runit X)

def Bundle.toRatIso (A : R.Bundle) : IsoA (R.toRat A.obj) A.inRat := A.rat_iso.iso

theorem Bundle.toRatIso_natural {A B : R.Bundle} (f : Mor A.obj B.obj) :
    R.toRat.map f ≫ₐ B.toRatIso.hom =
      A.toRatIso.hom ≫ₐ (A.rat_map B f).arrow :=
  rat_faithful (A.iso_seq_map B f).symm

theorem gen_toRat (X : R.C) : R.ratClass.gen (R.toRat X) = R.η X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
