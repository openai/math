module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
public import OAI.NumberTheory.Langlands.SbFactor

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
public import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Arrows induced on rational cuts and quotients

For convenience the definitions take all arrows and give dummy values
when cuts are not preserved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B C : R.Bundle}
variable {X : A.Cut} {Y : B.Cut} {Z : C.Cut}

lemma map_genIso_iff (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (A.map B f).IsIso ↔ (R.η.map f).IsIso := by
  rw [Bundle.map]
  exact ⟨fun h => (h.of_seq_right A.iso.inv_isIso).of_seq_left B.iso.hom_isIso,
    fun h => A.iso.inv_isIso.seq (h.seq B.iso.hom_isIso)⟩

lemma deg_le_genIso (A B : R.Bundle) {f : Mor A.obj B.obj} (hf : (A.map B f).IsIso) :
    A.deg ≤ B.deg :=
  R.deg_le_of_monic ((A.monic_map_iff B f).mp hf.monic)
    (by rw [← A.rank_eq_rk, ← B.rank_eq_rk]; exact R.rank_iso hf.iso)

namespace Rational

variable (x : A.Rational X) (y : B.Rational Y) (z : C.Rational Z)

def subIncl : Mor x.subbundle.obj A.obj := (A.sat X).incl
def quotProj : Mor A.obj x.quotBundle.obj := (A.sat X).proj

lemma subIncl_monic : x.subIncl.Monic := (A.sat X).incl_monic
lemma quotProj_epic : x.quotProj.Epic := (A.sat X).proj_epic

lemma map_subIncl : x.subbundle.map A x.subIncl = X.incl := x.subbundle_map
lemma map_quotProj : A.map x.quotBundle x.quotProj = X.proj := x.quotBundle_map

lemma deg_sub : x.subbundle.deg = (A.d X).toReal := by
  rw [x.d_eq]; rfl

lemma deg_quot : x.quotBundle.deg = A.deg - (A.d X).toReal := by
  rw [← x.deg_sub]
  exact R.deg_quot (A.sat X)

lemma rank_sub : x.subbundle.rank = R.rank X.obj := rfl

lemma rank_quot : x.quotBundle.rank = A.rank - R.rank X.obj := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact (R.rank_exact X.short).symm

open Classical in
def subLift (f : Mor A.obj B.obj) : Mor x.subbundle.obj y.subbundle.obj :=
  if h : f.Sends (A.sat X) (B.sat Y) then h.restrict else 0

open Classical in
def quotLift (f : Mor A.obj B.obj) : Mor x.quotBundle.obj y.quotBundle.obj :=
  if h : f.Sends (A.sat X) (B.sat Y) then h.onQuot else 0

variable {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
variable (hf : X ≤ (A.map B f).pull Y)
include hf

include x y in
lemma sends_sat : f.Sends (A.sat X) (B.sat Y) := by
  rw [Mor.sends_iff_push,y.le_sat_iff,A.fiber_push B,x.fiber_sat]
  exact Mor.push_le_iff.mpr hf

lemma subLift_incl : x.subLift y f ≫ₐ y.subIncl = x.subIncl ≫ₐ f := by
  rw [subLift,dite_eq_left (x.sends_sat y hf)]
  exact (x.sends_sat y hf).restrict_incl

lemma proj_quotLift : x.quotProj ≫ₐ x.quotLift y f = f ≫ₐ y.quotProj := by
  rw [quotLift,dite_eq_left (x.sends_sat y hf)]
  exact (x.sends_sat y hf).proj_onQuot

lemma subLift_seq (hg : Y ≤ (B.map C g).pull Z) :
    x.subLift z (f ≫ₐ g) = x.subLift y f ≫ₐ y.subLift z g := by
  have h := x.sends_sat y hf
  have k := y.sends_sat z hg
  rw [subLift,subLift,subLift,dite_eq_left h,dite_eq_left k,dite_eq_left (h.seq k)]
  exact h.restrict_seq k

lemma quotLift_seq (hg : Y ≤ (B.map C g).pull Z) :
    x.quotLift z (f ≫ₐ g) = x.quotLift y f ≫ₐ y.quotLift z g := by
  have h := x.sends_sat y hf
  have k := y.sends_sat z hg
  rw [quotLift,quotLift,quotLift,dite_eq_left h,dite_eq_left k,dite_eq_left (h.seq k)]
  exact h.onQuot_seq k

abbrev subLiftG (f : Mor A.obj B.obj) :=
  x.subbundle.map y.subbundle (x.subLift y f)
abbrev quotLiftG (f : Mor A.obj B.obj) :=
  x.quotBundle.map y.quotBundle (x.quotLift y f)

lemma subLiftG_incl : x.subLiftG y f ≫ₐ Y.incl = X.incl ≫ₐ A.map B f := by
  have h := congrArg (x.subbundle.map B) (x.subLift_incl y hf)
  rw [x.subbundle.map_seq y.subbundle B, x.subbundle.map_seq A B,
    x.map_subIncl, y.map_subIncl] at h
  exact h

lemma proj_quotLiftG : X.proj ≫ₐ x.quotLiftG y f = A.map B f ≫ₐ Y.proj := by
  have h := congrArg (A.map y.quotBundle) (x.proj_quotLift y hf)
  rw [A.map_seq x.quotBundle y.quotBundle, A.map_seq B y.quotBundle,
    x.map_quotProj, y.map_quotProj] at h
  exact h

lemma subLiftG_epic_iff : (x.subLiftG y f).Epic ↔ (A.map B f).push X = Y := by
  rw [Mor.epic_iff_range, ← Y.incl_monic.push_injective.eq_iff,
    ← Mor.range_seq,x.subLiftG_incl y hf,Mor.range_seq,X.range_incl,
    Mor.push_top,Y.range_incl]

lemma quotLiftG_monic_iff : (x.quotLiftG y f).Monic ↔ (A.map B f).pull Y = X := by
  rw [Mor.monic_iff_ker, ← X.proj_epic.pull_injective.eq_iff,
    ← Mor.ker_seq,x.proj_quotLiftG y hf,Mor.ker_seq,Y.ker_proj,Mor.pull_bot,X.ker_proj]

lemma subLiftG_monic (m : (A.map B f).Monic) : (x.subLiftG y f).Monic := by
  apply Mor.Monic.of_seq (g := Y.incl)
  rw [x.subLiftG_incl y hf]
  exact X.incl_monic.seq m

lemma quotLiftG_epic (m : (A.map B f).Epic) : (x.quotLiftG y f).Epic := by
  apply Mor.Epic.of_seq (f := X.proj)
  rw [x.proj_quotLiftG y hf]
  exact m.seq Y.proj_epic

omit hf

lemma subLiftG_iso (m : (A.map B f).Monic) (e : (A.map B f).push X = Y) :
    (x.subLiftG y f).IsIso :=
  (x.subLiftG_monic y (Mor.push_le_iff.mp e.le) m).isIso
    ((x.subLiftG_epic_iff y (Mor.push_le_iff.mp e.le)).mpr e)

lemma quotLiftG_iso (m : (A.map B f).Epic) (e : (A.map B f).pull Y = X) :
    (x.quotLiftG y f).IsIso :=
  ((x.quotLiftG_monic_iff y e.ge).mpr e).isIso (x.quotLiftG_epic y e.ge m)

include x y

lemma deg_sub_le (m : (A.map B f).Monic) (e : (A.map B f).push X = Y) :
    (A.d X).toReal ≤ (B.d Y).toReal := by
  rw [← x.deg_sub, ← y.deg_sub]
  exact deg_le_genIso _ _ (x.subLiftG_iso y m e)

lemma deg_quot_le (m : (A.map B f).Epic) (e : (A.map B f).pull Y = X) :
    A.deg - (A.d X).toReal ≤ B.deg - (B.d Y).toReal := by
  rw [← x.deg_quot, ← y.deg_quot]
  exact deg_le_genIso _ _ (x.quotLiftG_iso y m e)

end Rational

namespace Rational

variable (x : A.Rational X) (y : B.Rational Y)

lemma short : ShortExactA x.subIncl x.quotProj := (A.sat X).short

lemma reduce_short (v : R.Place) (a b) :
    ShortExactA ((v.reduce a b).map x.subIncl) ((v.reduce a b).map x.quotProj) :=
  v.short_reduce_bundle _ _ x.short

variable (v : R.Place) {f : Mor A.obj B.obj}

lemma tailLE_sub (i : (R.η.map f).IsIso) (e : (A.map B f).pull Y = X) :
    v.TailLE (x.subLift y f) f := by
  have iso := (map_genIso_iff A B f).mpr i
  have push : (A.map B f).push X = Y := by rw [← e,iso.epic.push_pull]
  exact v.tailLE_mono i
    ((map_genIso_iff x.subbundle y.subbundle _).mp (x.subLiftG_iso y iso.monic push))
    y.subIncl_monic x.short.exact (x.subLift_incl y e.ge)

lemma tailLE_quot (i : (R.η.map f).IsIso) (e : (A.map B f).pull Y = X) :
    v.TailLE (x.quotLift y f) f :=
  v.tailLE_epi i
    ((map_genIso_iff x.quotBundle y.quotBundle _).mp
      (x.quotLiftG_iso y ((map_genIso_iff A B f).mpr i).epic e))
    y.quotProj_epic (x.proj_quotLift y e.ge).symm

variable {v}

lemma vanishesTo_sub (le : X ≤ (A.map B f).pull Y) {d}
    (h : v.VanishesTo f d) : v.VanishesTo (x.subLift y f) d :=
  h.of_mono (fun a b => (y.reduce_short _ a b).monic) (x.subLift_incl y le)

lemma vanishesTo_quot (le : X ≤ (A.map B f).pull Y) {d}
    (h : v.VanishesTo f d) : v.VanishesTo (x.quotLift y f) d :=
  h.of_epi x.quotProj_epic (x.proj_quotLift y le).symm

end Rational
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
