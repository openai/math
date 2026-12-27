module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.QOps

/-!
# Tensor identities for finite ambient matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Log

variable {I : Type*} {b : PMBase W I}

namespace QMat
variable {X Y Z U V T : QShape b}
attribute [-simp] End.mul_def End.one_def

def Comm (f : QMat X Y) (g : QMat Z U) : Prop :=
  ∃ a c, f.Represents a ∧ g.Represents c ∧
    ∀ i x y z u, Commute (a i x y) (c i z u)

lemma Supported.comm {f : QMat X Y} {g : QMat Z U} {S R}
    (hf : f.Supported S) (hg : g.Supported R)
    (h : ∀ x ∈ S, ∀ y ∈ R, Commute x y) :
    f.Comm g := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨c,hc,ec⟩ := hg
  exact ⟨a,c,ha,hc,fun _ _ _ _ _ => Formal.support_commute h (ea _ _ _) (ec _ _ _)⟩

lemma Comm.symm {f : QMat X Y} {g : QMat Z U} (h : f.Comm g) : g.Comm f := by
  obtain ⟨a,c,ha,hc,e⟩ := h
  exact ⟨_,_,hc,ha,fun _ _ _ _ _ => (e ..).symm⟩

lemma Comm.one (g : QMat X Y) : (1 : QMat Z Z).Comm g := by
  refine ⟨_,_,.one,g.represents_mat,fun _ _ _ _ _ => ?_⟩
  rw [MF.one_apply,Matrix.one_apply]
  split
  · exact Commute.one_left _
  · exact Commute.zero_left _

lemma Comm.tensor_mul {f : QMat X Y} {g : QMat Z U}
    (h : f.Comm g) (k : QMat Y V) (l : QMat T Z) :
    k.tensor g * f.tensor l = (k*f).tensor (g*l) := by
  obtain ⟨a,c,ha,hc,e⟩ := h
  have hk := k.represents_mat
  have hl := l.represents_mat
  exact ((hk.tensor hc).mul (ha.tensor hl)).eq
    ((hk.mul ha).tensor (hc.mul hl)) (MF.kron_mul _ _ _ _ e)

/-- Acting on the first factor. -/
abbrev first (f : QMat X Y) (Z : QShape b) : QMat (X*Z) (Y*Z) := f.tensor 1

/-- Acting on the second factor. -/
abbrev second (f : QMat X Y) (Z : QShape b) : QMat (Z*X) (Z*Y) := tensor 1 f

lemma one_tensor_one : (1 : QMat X X).tensor (1 : QMat Y Y) = 1 :=
  (Represents.one.tensor .one).eq .one MF.one_kron_one

lemma first_tensor (f : QMat Y Z) (g : QMat X Y) (h : QMat U V) :
    f.first V * g.tensor h = (f*g).tensor h := by
  rw [(Comm.one _).symm.tensor_mul,one_mul]

lemma tensor_second (f : QMat X Y) (g : QMat U V) (h : QMat Z U) :
    f.tensor g * h.second X = f.tensor (g*h) := by
  rw [(Comm.one _).tensor_mul,mul_one]

lemma Comm.second_tensor {f : QMat X Y} {g : QMat Z U} (h : f.Comm g)
    (l : QMat V Z) :
    g.second Y * f.tensor l = f.tensor (g*l) := by
  rw [h.tensor_mul,one_mul]

lemma Comm.tensor_first {f : QMat X Y} {g : QMat Z U} (h : f.Comm g)
    (k : QMat Y V) :
    k.tensor g * f.first Z = (k*f).tensor g := by
  rw [h.tensor_mul,mul_one]

lemma first_second (f : QMat X Y) (g : QMat Z U) :
    f.first U * g.second X = f.tensor g := by
  rw [first_tensor,mul_one]

lemma column_injective : Function.Injective (column : QMat X Y → _) :=
  Function.LeftInverse.injective ofColumn_column

lemma row_injective : Function.Injective (row : QMat X Y → _) :=
  Function.LeftInverse.injective ofRow_row

lemma Represents.rev {f : QMat Y Z} {g : QMat X Y} {a c}
    (hf : f.Represents a) (hg : g.Represents c) :
    (f.rev g).Represents (fun i => ((c i).transpose * (a i).transpose).transpose) :=
  (hg.t.mul hf.t).t

lemma first_column (f : QMat Y Z) (g : QMat X Y) :
    f.first X * g.column = (f*g).column := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  refine ((hf.tensor .one).mul hg.column).eq (hf.mul hg).column ?_
  funext i z j
  rw [MF.mul_apply,Matrix.mul_apply, MF.mul_apply, Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  simp [MF.kron_apply,Matrix.one_apply]

lemma second_column (f : QMat X Y) (g : QMat X Z) :
    g.second Y * f.column = (f.rev g.t).column := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  refine ((Represents.one.tensor hg).mul hf.column).eq (hf.rev hg.t).column ?_
  funext i z j
  rw [MF.mul_apply,Matrix.mul_apply, Matrix.transpose_apply, Matrix.mul_apply]
  erw [Fintype.sum_prod_type_right]
  simp [MF.kron_apply,Matrix.one_apply]

lemma row_first (f : QMat Y Z) (g : QMat X Z) :
    f.row * g.first Y = (g.t.rev f).row := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  refine (hf.row.mul (hg.tensor .one)).eq (hg.t.rev hf).row ?_
  funext i z j
  rw [MF.mul_apply,Matrix.mul_apply, Matrix.transpose_apply, Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  simp [MF.kron_apply,Matrix.one_apply]

lemma row_second (f : QMat Y Z) (g : QMat X Y) :
    f.row * g.second Z = (f*g).row := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  refine (hf.row.mul (Represents.one.tensor hg)).eq (hf.mul hg).row ?_
  funext i z j
  rw [MF.mul_apply,Matrix.mul_apply, MF.mul_apply, Matrix.mul_apply]
  erw [Fintype.sum_prod_type_right]
  simp [MF.kron_apply,Matrix.one_apply]

section Wiring
variable (X Y Z)

abbrev addL : QMat X (1*X) := push (fun _ x => ((),x))
abbrev addR : QMat X (X*1) := push (fun _ x => (x,()))
abbrev cutL : QMat (1*X) X := push (fun _ x => x.2)
abbrev cutR : QMat (X*1) X := push (fun _ x => x.1)

abbrev assoc : QMat (X*Y*Z) (X*(Y*Z)) := push (fun _ x => (x.1.1,x.1.2,x.2))

abbrev assocInv : QMat (X*(Y*Z)) (X*Y*Z) := push (fun _ x => ((x.1,x.2.1),x.2.2))

end Wiring

lemma push_represents_select (f : ∀ i, X.sh i → Y.sh i)
    (g : ∀ i, Y.sh i → X.sh i)
    (r : ∀ i x, g i (f i x) = x)
    (s : ∀ i y, f i (g i y) = y) :
    (push f).Represents (MF.select _ g) := by
  refine (Represents.push f).congr ?_
  funext i y x
  rw [MF.insert_apply, MF.select_apply]
  have h : f i x = y ↔ g i y = x := ⟨by rintro rfl; rw [r], by rintro rfl; rw [s]⟩
  simp only [h]

section

lemma Represents.openLeft {f : QMat Y Z} {P : QMat X U} {a p}
    (hf : f.Represents a) (hp : P.Represents p) :
    (f.column.tensor P * addL X).Represents
      (fun i z x => a i z.1.1 z.1.2 * p i z.2 x) := by
  refine ((hf.column.tensor hp).mul (.push _)).congr ?_
  funext i z x
  rw [MF.mul_insert_apply, MF.kron_apply]

lemma Represents.closeRight {P : QMat Z V} {f : QMat X Y} {p a}
    (hp : P.Represents p) (hf : f.Represents a) :
    (cutR V * P.tensor f.row * assoc Z Y X).Represents
      (fun i v x => p i v x.1.1 * a i x.1.2 x.2) := by
  have hu : (cutR V).Represents (MF.select _ (fun _ x => (x,()))) :=
    push_represents_select _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  refine ((hu.mul (hp.tensor hf.row)).mul (.push _)).congr ?_
  funext i v x
  rw [MF.mul_insert_apply, MF.select_mul_apply, MF.kron_apply]

lemma Represents.openRight {f : QMat Y Z} {a} (hf : f.Represents a) :
    (f.column.second X * addR X).Represents
      (fun i z x => if z.1 = x then a i z.2.1 z.2.2 else 0) := by
  refine ((Represents.one.tensor hf.column).mul (.push _)).congr ?_
  funext i z x
  rw [MF.mul_insert_apply, MF.kron_apply,MF.one_apply,Matrix.one_apply]
  simp

lemma Represents.closeLeft {f : QMat X Y} {a} (hf : f.Represents a) :
    (cutL Z * f.row.first Z * assocInv Y X Z).Represents
      (fun i z x => if z = x.2.2 then a i x.1 x.2.1 else 0) := by
  have hu : (cutL Z).Represents (MF.select _ (fun _ x => ((),x))) :=
    push_represents_select _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  refine ((hu.mul (hf.row.tensor .one)).mul (.push _)).congr ?_
  funext i z x
  rw [MF.mul_insert_apply, MF.select_mul_apply, MF.kron_apply,MF.one_apply,Matrix.one_apply]
  simp

lemma turn_through (f : QMat Y Z) (g : QMat X Y) (p : QMat Z U) (q : QMat V X) :
    cutR U * p.tensor g.row * assoc Z Y X *
        (f.column.tensor q * addL V) =
      p * f.rev g * q := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  have hp := p.represents_mat
  have hq := q.represents_mat
  refine ((hp.closeRight hg).mul (hf.openLeft hq)).eq ((hp.mul (hf.rev hg)).mul hq) ?_
  funext i u v
  rw [MF.mul_apply,Matrix.mul_apply,MF.mul_apply,Matrix.mul_apply]
  erw [Fintype.sum_prod_type_right]
  simp only [MF.mul_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  erw [Fintype.sum_prod_type]
  simp only [_root_.mul_assoc]

/-- The contraction viewed from the other side:
evaluation on the left, coevaluation on the right. -/
lemma turn_other (f : QMat Y Z) (g : QMat X Y) :
    cutL X * f.row.first X * assocInv Z Y X *
        (g.column.second Z * addR Z) =
      (f*g).t := by
  have hf := f.represents_mat
  have hg := g.represents_mat
  refine (hf.closeLeft.mul hg.openRight).eq (hf.mul hg).t ?_
  funext i x z
  rw [MF.mul_apply,Matrix.mul_apply,Matrix.transpose_apply,MF.mul_apply,Matrix.mul_apply]
  erw [Fintype.sum_prod_type_right]
  simp
  erw [Fintype.sum_prod_type]
  simp

lemma turn_regular (f : QMat Y Z) (g : QMat X Y) :
    cutR Z * g.row.second Z * assoc Z Y X *
        (f.column.first X * addL X) = f.rev g := by
  rw [turn_through,one_mul,mul_one]

end

lemma Comm.mul_rev {f : QMat Z U} {h : QMat X Y} (hc : f.Comm h)
    (g : QMat Y Z) :
    f * g.rev h = (f*g).rev h := by
  obtain ⟨a,c,ha,hc,e⟩ := hc
  have hg := g.represents_mat
  refine (ha.mul (hg.rev hc)).eq ((ha.mul hg).rev hc) ?_
  funext i u x
  simp only [MF.mul_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (e ..).left_comm _

lemma Comm.rev_mul {f : QMat Z U} {h : QMat X Y} (hc : f.Comm h)
    (g : QMat Y Z) :
    f.rev g * h = f.rev (g*h) := by
  obtain ⟨a,c,ha,hc,e⟩ := hc
  have hg := g.represents_mat
  refine ((ha.rev hg).mul hc).eq (ha.rev (hg.mul hc)) ?_
  funext i u x
  simp only [MF.mul_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (e ..).right_comm _

lemma turn_filtered {f : QMat Y Z} {g : QMat X Y} {p : QMat Z Z} {q : QMat X X}
    (hp : p.Comm g) (hq : f.Comm q) (hf : p*f = f) (hg : g*q = g) :
    cutR Z * p.tensor g.row * assoc Z Y X *
        (f.column.tensor q * addL X) = f.rev g := by
  rw [turn_through,hp.mul_rev,hf,hq.rev_mul,hg]

end QMat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
