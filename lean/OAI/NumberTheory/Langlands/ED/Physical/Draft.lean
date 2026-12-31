module

public import OAI.NumberTheory.Langlands.ED.Physical.Dance
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

def skim (X : Cargo R e) (L : Matrix d e GaussRat) : Cargo R d :=
  ⟨{W | W.pull L ∈ X.D}, X.A.subst L⟩

variable {X : Cargo R e} (L : Matrix d e GaussRat)
variable (h : s.Vertical X.D X.A)
omit [Division] [Fintype e] in
private lemma sub_pull (W V : Width d) :
    (W - V).pull L = W.pull L - V.pull L := by
  rw [eq_sub_iff_add_eq,← Width.add_pull,sub_add_cancel]

omit h in
lemma skim_compares (X : Cargo R e) :
    Compares (skim X L).D (skim X L).A X.D X.A L :=
  Compares.subst fun _ t => t

include h

lemma skim_upper : Upper (skim X L).D where
  nonempty := ⟨0,show (0 : Width d).pull L ∈ X.D by rw [Width.zero_pull]; exact h.zero⟩
  up {W V} w m := h.upper.up (show W.pull L ∈ X.D from w)
    (show Width.Nonneg (V.pull L - _) by rw [← sub_pull]; exact m.pull L)
  down {W} w := by
    classical
    obtain ⟨U,u,p⟩ := h.upper.down (show W.pull L ∈ X.D from w)
    obtain ⟨q,g,r⟩ := p.exists_sub_smul ((1 : Width d).pull L)
    refine ⟨W - q • 1,?_,by simpa using (Width.positive_one (d := d)).smul g⟩
    refine h.upper.up u (show Width.Nonneg ((W - q • 1).pull L - _) from ?_)
    rw [sub_pull,Width.smul_pull,sub_right_comm]
    exact r.nonneg

variable [PencilExtension.{0}] (v : s.Valid)
include v

lemma skim_vertical : s.Vertical (skim X L).D (skim X L).A := by
  have z := h.family v
  have y : Loaded s (skim X L) := ⟨v,skim_upper L h,PencilExtension.subst z.effective
    h.pencil (skim_upper L h).domain (fun _ t => t)⟩
  refine ⟨y.pencil,y.upper,?_,fun _ t => h.neutral _ t,?_⟩
  · change (0 : Width d).pull L ∈ X.D
    rw [Width.zero_pull]
    exact h.zero
  obtain ⟨m,g⟩ := h.affine
  refine ⟨m.comp (matAct L), fun W => ?_⟩
  rw [y.compare_rank z (skim_compares L X) W,y.compare_rank z (skim_compares L X) 0,map_zero]
  exact g _

variable [Division.Laws]

lemma skim_vert (x y) :
    vert s (skim X L) x y = vert s X (rowAct L x) (rowAct L y) := by
  have z := skim_vertical L h v
  unfold vert
  rw [z.vomega_compare v h (skim_compares L X),vgram,
    dxy_matAct L ((z.family v).compare_rank (h.family v) (skim_compares L X)),map_zero]
  rfl

omit h v
variable [DecidableEq e] (j : Bool → e)

omit [Division] [PencilExtension] [Division.Laws] [Fintype e] in
lemma axis_single (i) :
    rowAct (markMatrix j) (axis i) = Pi.single (j i) 1 := by
  funext k
  cases i <;> simp [rowAct_apply,Matrix.vecMul,dotProduct,markMatrix_apply,mark,axis,
    Pi.single_apply,eq_comm]

def bar (A B : ℚ) : Width e :=
  (A - 1) • Width.sq (Pi.single (j false) 1) + B • Width.sq (Pi.single (j true) 1)

omit [Division] [PencilExtension] [Division.Laws] [Fintype e] in
lemma diagonal_pull (A B : ℚ) :
    (diagonal A B + reset).pull (markMatrix j) = bar j A B := by
  have m i : Matrix.vecMul (mark i) (markMatrix j) = Pi.single (j i) 1 := by
    funext k
    cases i <;> simp [Matrix.vecMul,dotProduct,markMatrix_apply,mark,Pi.single_apply,eq_comm]
  rw [reset,← sub_eq_add_neg,sub_pull,diagonal,Width.add_pull,
    Width.smul_pull,Width.smul_pull,Width.sq_pull,Width.sq_pull,m,m,bar,sub_smul,one_smul]
  abel

include h v

lemma spark_of_pair {q : Labels}
    (bar_rank : ∀ A B : ℚ, 0 < A+B →
      bar j A B ∈ X.D ∧ brank (X.A (bar j A B)) = (A:ℝ) + (B:ℝ))
    (entry : vert s X (Pi.single (j true) 1) (Pi.single (j false) 1) = q.val) :
    ∃ Y, Spark s q Y := by
  refine ⟨_,skim_vertical (markMatrix j) h v,?_,?_⟩
  · intro A B p
    change (diagonal A B + reset).pull (markMatrix j) ∈ X.D ∧
      brank (X.A ((diagonal A B + reset).pull (markMatrix j))) = _
    rw [diagonal_pull]
    exact bar_rank A B p
  · rwa [skim_vert _ h v,axis_single,axis_single]

end OAI.NumberTheory.Langlands.ED.Physical
