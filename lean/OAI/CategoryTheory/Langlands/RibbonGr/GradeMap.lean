module

public import Mathlib.Data.EReal.Inv
public import OAI.CategoryTheory.Langlands.RibbonGr.Grade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# The strong embedding in grade zero

More generally, we record how degree on cuts transports to any single grade.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

@[instance_reducible]
def atGrade (R : Arith) (i : ℝ) : AddMap R (extn R) where
  c := inc i
  g := inc i
  fiber := {
    app X :=
      iso (IsoA.refl (R.η X))
        (((single_inc i X).map R.η).allows (single_inc ..) _)
    natural f := faithful ((Mor.seq_aid (R.η.map f)).trans (Mor.aid_seq _).symm)
  }
  exactC := exact_inc _
  exactG := exact_inc _
  isBundle := fun {_} hX => ⟨(detect_iff _).mpr hX⟩

@[instance_reducible]
def placeB (i : ℝ) (A : R.Bundle) : (extn R).Bundle := (atGrade R i).bundle A

theorem deg_inc (i : ℝ) (X : R.C) :
    (extn R).deg (inc i X) = Real.exp (-i) * R.deg X :=
  (deg₀ R).lift_single (single_inc ..)

theorem rank_inc (i : ℝ) (X : R.G) :
    (extn R).rank (inc i X) = Real.exp (-i) * R.rank X :=
  (rk₀ R).lift_single (single_inc ..)

theorem deg_cut (i : ℝ) {X : R.C} (s : Sb X) :
    (extn R).deg (cuts i X s).obj = Real.exp (-i) * R.deg s.obj :=
  ((deg₀ R).lift.iso ((exact_inc i).leftExact.objComp_isIso s).iso.symm).trans
    (deg_inc i s.obj)

theorem rank_cut (i : ℝ) {X : R.G} (s : Sb X) :
    (extn R).rank (cuts i X s).obj = Real.exp (-i) * R.rank s.obj :=
  ((rk₀ R).lift.iso ((exact_inc i).leftExact.objComp_isIso s).iso.symm).trans
    (rank_inc i s.obj)

private theorem map_fiber {S : Arith} (m : AddMap R S) (A : R.Bundle) (s : Sb A.obj) :
    (m.bundle A).fiber (m.c.sub s) = m.g.sub (A.fiber s) := by
  dsimp only [Bundle.fiber, AddMap.bundle, IsoA.trans, AF.iso]
  rw [Mor.seq_push, ← m.exactC.seq_sub, m.fiber.push_sub, R.exact.seq_sub, m.exactG.sub_push]

theorem fiber_place (i : ℝ) (A : R.Bundle) (s : Sb A.obj) :
    (placeB i A).fiber (cuts i _ s) = cuts i _ (A.fiber s) :=
  map_fiber (atGrade R i) A s

theorem rational_place (i : ℝ) {A : R.Bundle} {s : A.Cut} (hs : A.Rational s) :
    (placeB i A).Rational (cuts i _ s) := by
  obtain ⟨t,rfl⟩ := hs
  exact ⟨_, fiber_place i A t⟩

theorem cancel_scale (a : ℝ) (x : EReal) :
    (Real.exp a : EReal) * (Real.exp (-a) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    EReal.coe_one, one_mul]

def scale (i : ℝ) : EReal ≃o EReal where
  toFun x := Real.exp (-i) * x
  invFun x := Real.exp i * x
  left_inv := cancel_scale i
  right_inv x := by simpa only [neg_neg] using cancel_scale (-i) x
  map_rel_iff' := by
    intro x y
    change (_ : EReal) * x ≤ _ * y ↔ _
    constructor
    · intro h
      rw [← cancel_scale i x, ← cancel_scale i y]
      exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (Real.exp_pos _).le)
    · intro h
      exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (Real.exp_pos _).le)

theorem d_place (i : ℝ) (A : R.Bundle) (s : A.Cut) :
    (placeB i A).d (cuts i _ s) = scale i (A.d s) := by
  rw [Bundle.d, Bundle.d, (scale i).map_iSup]
  erw [← (cuts i A.obj).surjective.iSup_comp]
  refine iSup_congr fun t => ?_
  rw [(scale i).map_iSup]
  simp only [fiber_place, EmbeddingLike.apply_eq_iff_eq, deg_cut,
    EReal.coe_mul]
  rfl

@[instance_reducible]
def emb (R : Arith) : Map R (extn R) where
  toAddMap := atGrade R 0
  tc := incT.monoidal
  tg := incT.monoidal
  fiber_mul X Y := by
    apply faithful
    change (R.ηT.mul X Y).hom ≫ₐ R.η.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (R.ηT.mul X Y).hom
    simp
  fiber_unit := by
    apply faithful
    change R.ηT.unit.hom ≫ₐ R.η.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ R.ηT.unit.hom
    simp
  rank_eq X := (rank_inc 0 X).trans (by simp)
  deg_eq X := (deg_inc 0 X).trans (by simp)

theorem emb_strong (R : Arith) : (emb R).Strong := by
  intro A J x
  change (placeB 0 A).tiltSup (J.map fun p => (p.1, cuts 0 _ p.2)) x = _
  rw [Bundle.tiltSup, Bundle.tiltSup]
  erw [← (cuts 0 A.gen).surjective.iSup_comp]
  refine iSup_congr fun s => ?_
  have h (t : Sb A.gen) :
      (extn R).rank (cuts 0 A.gen t ⊓ cuts 0 A.gen s).obj = R.rank (t ⊓ s).obj := by
    erw [← (cuts 0 A.gen).map_inf t s, rank_cut]
    rw [neg_zero, Real.exp_zero, one_mul]
  have hs (a : EReal) : scale 0 a = a := by
    change (Real.exp (-0) : EReal) * a = a
    simp
  simp only [d_place, hs, List.map_map, Function.comp_def, h, rank_cut, neg_zero, Real.exp_zero,
    one_mul]

private abbrev isB (R : Arith) (X : Gr R.C) := IsBundle (R := extn R) X

theorem isB_iff (X : Gr R.C) : IsBundle (R := extn R) X ↔ IsBundle (U X) :=
  ⟨fun h => (detect_iff X).mp h.detectInto, fun h => ⟨(detect_iff X).mpr h⟩⟩

@[elab_as_elim]
theorem splitB {P : (extn R).Bundle → Prop} (A : (extn R).Bundle)
    (one : ∀ i B, P (placeB i B))
    (iso : ∀ {A B : (extn R).Bundle}, IsoA A.obj B.obj → P A → P B)
    (plus : ∀ {A B : (extn R).Bundle} {i}, Single A.gen i → proj B.gen i = 0 →
      P A → P B → P (A.bip B)) : P A := by
  refine iso (A := Bundle.of A.obj) (IsoA.refl _) ?_
  refine split_induction (isB R) (fun X => ∀ [isB R X], P (Bundle.of X))
    ?_ ?_ ?_ A.obj A.isBundle
  · intro X Y f h hf
    rw [isB, isB_iff] at h ⊢
    exact IsBundle.of_monic (exact_U.map_monic hf)
  · intro X i hx hB inst
    have := (isB_iff X).mp hB
    exact iso hx.incIso (one i (Bundle.of (U X)))
  · intro X Y T i hx hy e hX hY _ ih ih' inst
    have hp : proj (map R.η Y) i = 0 := by rw [← map_proj, hy, AF.map_zero]
    exact iso e (plus (hx.map R.η) hp ih ih')

def tensorPlace (i j : ℝ) (A B : R.Bundle) :
    IsoA ((placeB i A).tensor (placeB j B)).obj (placeB (i+j) (A.tensor B)).obj :=
  ((single_inc i A.obj).tensor (single_inc j B.obj)).incIso.symm
