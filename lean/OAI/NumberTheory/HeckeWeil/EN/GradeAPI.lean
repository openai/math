module
public import OAI.NumberTheory.HeckeWeil.EN.Ops

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Grading on **states**, also the test defect. Used with `GradeAPI` and `ProjLaw`. -/
class GradeResults (G : Geo s) : Prop where
  grade_tensor {A B} (x : G A) (y : G B) :
    grade (x ⊗ₑ y) = (x, y)
  grade_shift {A B} (x : G (A ×ₑ B)) (t : ℝ) :
    grade (shift x t) = (shift (grade x).1 t, shift (grade x).2 t)
  grade_pair {A B C D} (g : Gate A B) (h : Gate C D) (x : G (A ×ₑ C)) :
    grade ((g.prod h).act x) = (g.act (grade x).1, h.act (grade x).2)
  grade_spectator {A B C} (x : G (A ×ₑ B)) (y : G C) :
    grade ((Gate.assoc _ _ _).act (x ⊗ₑ y)) =
      ((grade x).1, (grade x).2 ⊗ₑ y)
  grade_inter_em {A B C D} (x : G (A ×ₑ B)) (y : Em G (C ×ₑ D)) :
    grade ((Gate.inter _ _ _ _).act (x ⊗ₑ y.val)) =
      ((grade x).1 ⊗ₑ (grade y.val).1, (grade x).2 ⊗ₑ (grade y.val).2)
  grade_inter [GroupLaw G] {A B C D} (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) :
    grade ((Gate.inter _ _ _ _).act (x ⊗ₑ y)) =
      ((grade x).1 ⊗ₑ (grade y).1, (grade x).2 ⊗ₑ (grade y).2)
  grade_dist {A B} (x y : G (A ×ₑ B)) :
    dist (grade x).1 (grade y).1 ^ 2 + dist (grade x).2 (grade y).2 ^ 2 ≤ dist x y ^ 2
  grade_size {A B} (x : G (A ×ₑ B)) :
    size (grade x).1 ^ 2 + size (grade x).2 ^ 2 ≤ size x ^ 2
  grade_len {A B} (x : G (A ×ₑ B)) :
    len (grade x).1 + len (grade x).2 = len x
  grade_entropy {A B} (x : G (A ×ₑ B)) :
    entropy x = -len (grade x).1

  disp_grade1 {A B C} (x : G (A ×ₑ B)) (f : Value A C) (y : G C) :
    disp (grade x).1 f y ≤ disp x (fun i a => f i a.1) y
  grade1 {A B C} {x : G (A ×ₑ B)} (f : Value A C) {y : G C}
      (h : Emit x (fun i a => f i a.1) y) :
    Emit (grade x).1 f y
  disp_target1 {A B C} (x : G C) (f : Value C A) (y : G (A ×ₑ B)) :
    disp x f (grade y).1 ≤ disp x (fun i c => (f i c, 0)) y
  target1 {A B C} {x : G C} (f : Value C A) {y : G (A ×ₑ B)}
      (h : Emit x (fun i c => (f i c, 0)) y) :
    Emit x f (grade y).1
  lower_grade1 {A B} {x : G (A ×ₑ B)} {a} (hx : Lower x a) :
    Lower (grade x).1 a
  upper_grade1 {A B} {x : G (A ×ₑ B)} {a} (hx : Upper x a) :
    Upper (grade x).1 a
  disp_grade2 {A B C} (x : G (A ×ₑ B)) (f : Value B C) (y : G C) :
    disp (grade x).2 f y ≤ disp x (fun i a => f i a.2) y
  grade2 {A B C} {x : G (A ×ₑ B)} (f : Value B C) {y : G C}
      (h : Emit x (fun i a => f i a.2) y) :
    Emit (grade x).2 f y
  disp_target2 {A B C} (x : G C) (f : Value C B) (y : G (A ×ₑ B)) :
    disp x f (grade y).2 ≤ disp x (fun i c => (0, f i c)) y
  target2 {A B C} {x : G C} (f : Value C B) {y : G (A ×ₑ B)}
      (h : Emit x (fun i c => (0, f i c)) y) :
    Emit x f (grade y).2
  lower_grade2 {A B} {x : G (A ×ₑ B)} {a} (hx : Lower x a) :
    Lower (grade x).2 a
  upper_grade2 {A B} {x : G (A ×ₑ B)} {a} (hx : Upper x a) :
    Upper (grade x).2 a

  disp_row_grade [EA G] {A B C} {x : G (A ×ₑ B)} {a} (hx : Lower x a)
      (f : Value A C) (g : Value B C) {y : G C} {b} (hy : Upper y b) :
    disp (grade x).2 g y ≤ disp x (fun i z => f i z.1 + g i z.2) y
  row_grade [EA G] {A B C} {x : G (A ×ₑ B)} {a} (hx : Lower x a)
      (f : Value A C) (g : Value B C) {y : G C} {b} (hy : Upper y b)
      (h : Emit x (fun i z => f i z.1 + g i z.2) y) :
    Emit (grade x).2 g y

  -- Dual version
  disp_col_grade [EA G] {A B C} {x : G C} {a} (hx : Lower x a)
      (f : Value C (A ×ₑ B)) {y : G (A ×ₑ B)} {b} (hy : Upper y b) :
    disp x (fun i z => (f i z).1) (grade y).1 ≤ disp x f y
  col_grade [EA G] {A B C} {x : G C} {a} (hx : Lower x a)
      {f : Value C (A ×ₑ B)} {y : G (A ×ₑ B)} {b} (hy : Upper y b)
      (h : Emit x f y) :
    Emit x (fun i z => (f i z).1) (grade y).1

  defect_nonneg {A B} (x : G A) (f : Value A B) (y : G B) :
    0 ≤ defect x f y
  defect_le {A B} (x : G A) (f : Value A B) (y : G B) :
    defect x f y ≤ Real.sqrt B.rate * disp x f y
  defect_comp {A B C} (x : G A) (f : Value A B) (y : G B) (g : RHom B C) (z : G C) :
    defect x (fun i a => g i (f i a)) z ≤ defect x f y + defect y g.val z
  disp_sq_le {A B} {x : G A} {f : Value A B} {y : G B} {t : ℝ}
      (ht : 0 ≤ t) (h : Emit x f (shift y (-t))) :
    disp x f y ^ 2 ≤ 2 * t * defect x f y
  len_le {A} {x y : G A} (h : Emit x (Value.id _) y) :
    len y ≤ len x
  len_nonneg {A} {x : G A} (h : Lower x 0) :
    0 ≤ len x

export GradeResults (
  grade_spectator grade_inter_em
  grade_tensor grade_shift grade_pair grade_inter grade_dist grade_size grade_len grade_entropy
  disp_grade1 disp_target1 disp_grade2 disp_target2 disp_row_grade disp_col_grade defect_nonneg
  defect_le defect_comp disp_sq_le)

namespace Emit
export GradeResults (
  grade1 target1 grade2 target2 row_grade col_grade len_le)
end Emit

namespace Lower
export GradeResults (
  lower_grade1 lower_grade2 len_nonneg)
end Lower

namespace Upper
export GradeResults (
  upper_grade1 upper_grade2)
end Upper

attribute [simp]
  GradeResults.grade_tensor GradeResults.grade_shift GradeResults.grade_pair

/-- Operations on **emitters** (`Em`), including that tensor, grading,
and additive isomorphisms are compatible with the same operations on states. -/
class LatticeResults (G : Geo s) : Prop where
  -- Tensor
  val_box [EmAPI] [ProjLaw G] {A B} (x : Em G A) (y : Em G B) :
    (x ⊞ₑ y).val = x.val ⊗ₑ y.val
  box_le_box [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    x ⊞ₑ z ≤ y ⊞ₑ w ↔ x ≤ y ∧ z ≤ w
  box_inf [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊓ (y ⊞ₑ w) = (x ⊓ y) ⊞ₑ (z ⊓ w)
  box_sup [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊔ (y ⊞ₑ w) = (x ⊔ y) ⊞ₑ (z ⊔ w)

  -- Additive isomorphism
  val_act [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x : Em G A) :
    (g.act x).val = g.gate.act x.val
  act_le [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act x ≤ g.act y ↔ x ≤ y
  act_inf [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act (x ⊓ y) = g.act x ⊓ g.act y
  act_sup [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act (x ⊔ y) = g.act x ⊔ g.act y

  val_port [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    x.port.val = (grade x.val).1
  val_ker [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    x.ker.val = (grade x.val).2
  port_inf [EmAPI] [ProjLaw G] {A B} (x y : Em G (A ×ₑ B)) :
    (x ⊓ y).port = x.port ⊓ y.port
  ker_sup [EmAPI] [ProjLaw G] {A B} (x y : Em G (A ×ₑ B)) :
    (x ⊔ y).ker = x.ker ⊔ y.ker
  port_emit [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    Emit x.val (fun _ z => z.1) x.port.val
  ker_emit [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    Emit x.ker.val (fun _ z => (0, z)) x.val
  tag_inf [EmAPI] [ProjLaw G] {A B} {a b : ℝ} {x : Em G (A ×ₑ B)}
      (h : a ≤ b) (hx : InCap a b x) :
    x ⊓ (anchor b ⊞ₑ anchor a) = x.port ⊞ₑ anchor a
  tag_sup [EmAPI] [ProjLaw G] {A B} {a b : ℝ} {x : Em G (A ×ₑ B)}
      (h : a ≤ b) (hx : InCap a b x) :
    x ⊔ (anchor b ⊞ₑ anchor a) = anchor b ⊞ₑ x.ker
  grade_sort [EmAPI] [ProjLaw G] {A} (x y : Em G A) :
    grade ((Gate.difference (Value.id _)).act (x.val ⊗ₑ y.val)) =
      ((x ⊓ y).val, (x ⊔ y).val)

  emit_sup_iff [EmAPI] [ProjLaw G] {A B} (x : G A) (f : Value A B) (y z : Em G B) :
    Emit x f (y ⊔ z).val ↔ Emit x f y.val ∧ Emit x f z.val
  disp_sup [EmAPI] [ProjLaw G] {A B} (x : G A) (f : Value A B) (y z : Em G B) :
    disp x f (y ⊔ z).val ≤ disp x f y.val + disp x f z.val
  sort [EmAPI] [ProjLaw G] {A} {x y : G A} (h : Emit x (Value.id _) y)
      {v w : Em G A} (hvw : v ≤ w) :
    dist x w.val ^ 2 + dist y v.val ^ 2 ≤ dist x v.val ^ 2 + dist y w.val ^ 2
  fresh [EmAPI] [ProjLaw G] {A} {x : G A} {y : Em G A}
      (h : Emit x (Value.id _) y.val) (hy : 0 ≤ y) :
    size y ^ 2 + dist x y.val ^ 2 ≤ size x ^ 2

  heat_split [EmAPI] [ProjLaw G] {A B} {a b t : ℝ} {x : Em G (A ×ₑ B)}
      (hx : InCap a b x) (ht : 0 ≤ t) (ht' : b - a ≤ t) :
    heat x.val t = shift x.port.val t ⊗ₑ x.ker.val

namespace Em
export LatticeResults (
  val_box box_le_box box_inf box_sup val_port val_ker port_inf ker_sup port_emit ker_emit tag_inf
  tag_sup)
end Em

namespace RIso
export LatticeResults (
  val_act act_le act_inf act_sup)
end RIso

export LatticeResults (
  grade_sort emit_sup_iff disp_sup heat_split)

namespace Emit
export LatticeResults (
  sort fresh)
end Emit

attribute [simp]
  LatticeResults.val_box LatticeResults.box_le_box LatticeResults.box_inf LatticeResults.box_sup
  LatticeResults.val_act LatticeResults.act_le LatticeResults.act_inf LatticeResults.act_sup
  LatticeResults.val_port LatticeResults.val_ker

class GradeAPI : Prop extends EmAPI where
  grade_inst {s : Scale} (G : Geo s) [ProjLaw G] : GradeResults G
  lattice_inst {s : Scale} (G : Geo s) : LatticeResults G

attribute [instance] GradeAPI.grade_inst GradeAPI.lattice_inst

end OAI.NumberTheory.HeckeWeil.Ent
