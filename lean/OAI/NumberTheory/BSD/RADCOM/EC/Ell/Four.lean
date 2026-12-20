module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Square
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Det
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Walls
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Ample
import OAI.NumberTheory.BSD.RADCOM.EC.H.Products
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination

/-!
# Four-wall Picard identity

Divides out the four walls of the collinearity determinant on E³, then shows
the quotient nowhere vanishing by a fourth-power argument.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

private theorem quad_aux {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G → H)
    (h : ∀ x y, 4 • f x + 4 • f y - (2 • f (x+y) + 2 • f (x-y)) = 0)
    (a b c : G) :
    4 • (3 • (f a + f b + f c) -
      (f (a+b+c) + (f (a-b) + (f (a-c) + f (b-c))))) = 0 := by
  have h₁ := h (a+c) b
  rw [show a+c+b = a+b+c by abel] at h₁
  have h₂ := h a (b-c)
  rw [show a+(b-c) = a+b-c by abel, show a-(b-c) = a+c-b by abel] at h₂
  linear_combination (norm := abel)
    h (a+b) c + h₁ - h₂ + h a b + h a b + h a c + h a c

variable {A : Type} [CommRing A] {Y : Space A}

private theorem unit_everywhere [Y.ProperConnected] {L : Line Y} {s : Y.Fn}
    (hs : s ∈ L.sects) (hpic : 4 • L.pic = 0)
    (test : ∀ R : LR A, ∃ (S : LR A) (f : R →ₐ[A] S) (y : Y S),
      IsLocalHom f ∧ IsUnit (s y)) :
    L.pic = 0 := by
  obtain ⟨t,ht,hu⟩ := Line.pic_eq_zero.mp (show (-(4 • L)).pic = 0 by
    rw [map_neg, map_nsmul, hpic, neg_zero])
  have hreg : t * s^4 ∈ Y.Reg :=
    Line.mem_zero.mp (by simpa using Line.mul_mem ht (Line.pow_mem hs 4))
  refine Line.pic_eq_zero.mpr ⟨s, hs, (Fn.isUnit_iff _).mpr ?_⟩
  intro R x
  obtain ⟨S,f,y,hf,hy⟩ := test R
  have h : IsUnit ((t * s^4) (Y.mapOne f x)) := by
    rw [reg_const hreg _ y]
    exact (((Fn.isUnit_iff _).mp hu) y).mul (hy.pow 4)
  rw [Fn.mul_apply, Fn.pow_apply, L.map_sect_one hs] at h
  have hh := (isUnit_pow_iff (by decide : 4 ≠ 0)).mp (isUnit_of_mul_isUnit_right h)
  exact (isUnit_map_iff f _).mp (isUnit_of_mul_isUnit_right hh)

variable {E : Curve} [E.Smooth A]

private def walls (p q r : Y ⟶ E.X A) := [p+q+r, p-q, p-r, q-r]

private theorem wall_zero (p q r : Y ⟶ E.X A) :
    ∀ w ∈ walls p q r, ∀ R (x : Y R), w x = 0 → Col.sectionFn p q r x = 0 := by
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Hom.add_apply, Hom.sub_apply, sub_eq_zero]
  refine ⟨fun R x h => Col.sum_zero (p x) (q x) (r x) h, ?_, ?_, ?_⟩ <;> intro R x h <;>
    change Col.coeff (p x) (q x) (r x) = 0
  · rw [h, Col.diag]
  · rw [h, Col.cycle, Col.cycle, Col.diag]
  · rw [h, Col.cycle, Col.diag]

namespace Triple

local notation "C" => E.X A
local notation "Z" => Space.prod (Space.prod C C) C
local notation "p" => (fst _ _ ≫ fst _ _ : Z ⟶ C)
local notation "q" => (fst _ _ ≫ snd _ _ : Z ⟶ C)
local notation "r" => (snd _ _ : Z ⟶ C)

private def ins (a b c : C ⟶ C) : C ⟶ Z := (a.pair b).pair c

private theorem ready :
    ∀ w ∈ walls p q r, w.Additive ∧ Walls.Split w 0 := by
  have hp : Hom.Additive p := .comp .fst .fst
  have hq : Hom.Additive q := .comp .fst .snd
  have hr : Hom.Additive r := .snd
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨(hp.add hq).add hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hq, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hq.sub hr, ins 0 (𝟙 _) 0, ?_, rfl⟩⟩ <;>
    apply Hom.ext <;> simp [ins]

private theorem pairs : (walls p q r).Pairwise Walls.Split := by
  simp only [walls, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  refine ⟨⟨⟨ins 0 0 (𝟙 _), ?_, ?_⟩, ⟨ins 0 (𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩,
    ⟨⟨ins 0 (-𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩, ins (𝟙 _) 0 0, ?_, ?_⟩ <;>
    apply Hom.ext <;> simp [ins]

omit [E.Smooth A] in
open IsLocalRing in
private theorem test (R : LR A) :
    ∃ (S : LR A) (f : R →ₐ[A] S) (y : Z S), IsLocalHom f ∧ Col.sectionFn p q r y = 1 := by
  let F := AlgebraicClosure (ResidueField R)
  let φ := (algebraMap (ResidueField R) F).comp (residue R)
  let S : LR A := { carrier := F, alg := (φ.comp (algebraMap A R)).toAlgebra }
  have hex (x : F) : ∃ y, E.On x y :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  obtain ⟨y,hy⟩ := hex 0
  obtain ⟨z,hz⟩ := hex 1
  let : Algebra A F := S.alg
  refine ⟨S, ⟨φ, fun _ => rfl⟩, ((0, Proj.affine 0 y hy), Proj.affine 1 z hz),
    ?_, Col.affine_test y z hy hz⟩
  constructor
  intro a ha
  apply (isUnit_map_iff (residue R) a).mp
  exact (isUnit_map_iff (algebraMap (ResidueField R) F) _).mp ha

private def dline : Line Z :=
  Col.line p q r - ((walls p q r).map (E.theta A).pull).sum

private theorem torsion : 4 • (dline (E := E) (A := A)).pic = 0 := by
  let f := fun x : Z ⟶ C => ((E.theta A).pull x).pic
  have h (x y) : 4 • f x + 4 • f y - (2 • f (x+y) + 2 • f (x-y)) = 0 := by
    have h := Line.pic_eq_zero.mpr ⟨_, sqFactor_mem x y, sqFactor_isUnit x y⟩
    simpa only [map_sub, map_add, map_nsmul] using h
  simpa only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul] using quad_aux f h p q r

private theorem trivial : (dline (E := E) (A := A)).pic = 0 := by
  obtain ⟨t,ht,e⟩ := Walls.divide _ ready pairs (Col.member p q r) (wall_zero p q r)
  refine unit_everywhere ht torsion ?_
  intro R
  obtain ⟨S,f,y,hf,hy⟩ := test (E := E) R
  rw [← e, Fn.mul_apply] at hy
  exact ⟨S,f,y,hf,IsUnit.of_mul_eq_one_right _ hy⟩

/-- Four-wall theta identity for arbitrary families into E. -/
public theorem four_walls (x y z : Y ⟶ C) :
    let f := fun a : Y ⟶ C => a.pic (E.theta A).pic
    3 • (f x + f y + f z) = f (x+y+z) + (f (x-y) + (f (x-z) + f (y-z))) := by
  let g : Y ⟶ Z := (x.pair y).pair z
  have h := congrArg g.pic (trivial (E := E) (A := A))
  simp only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul, map_zero, sub_eq_zero,
    Line.pic_pull, ← comp_pic, Hom.comp_add, Hom.comp_sub] at h
  rw [show g ≫ p = x from rfl, show g ≫ q = y from rfl, show g ≫ r = z from rfl] at h
  exact h

end Triple

end OAI.NumberTheory.BSD.RADCOM.Curve
