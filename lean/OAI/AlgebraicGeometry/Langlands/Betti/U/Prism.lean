module

public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps

/-! Analytification of algebraic forms, given holomorphic coordinates. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory

open Forms

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X] [TopologicalSpace Y] [PlotSpace Y]
  {S T : Type} [CommRing S] [CommRing T]
  {σ : ℂ →+* S} {τ : ℂ →+* T}

structure Prism (X : Type) [TopologicalSpace X] [PlotSpace X] (σ : ℂ →+* S) where
  val : X → S →+* ℂ
  const (x r) : val x (σ r) = r
  holo (s) : Holo (fun x => val x s)

namespace Prism

variable (p : Prism X σ)

def scalar : S →+* Form X := by
  letI := σ.toAlgebra
  exact (Form.scalarMap (fun x => { p.val x with commutes' := p.const x })
    (fun s => (p.holo s).psmooth)).toRingHom

lemma comm (s) (a) : Commute (p.scalar s) a :=
  Form.c_comm (p.holo s).psmooth a

lemma grade (s) : p.scalar s ∈ Form.grade X 0 := Form.c_mem_grade (p.holo s).psmooth

lemma cst (r) : p.scalar (σ r) = r • 1 :=
  (Form.c_congr (p.holo _).psmooth (psmooth_const _) (funext fun x => p.const x r)).trans
    ((Form.c_const r).trans (Algebra.algebraMap_eq_smul_one _))

def ds : S →+ Form X := Form.d.toAddMonoidHom.comp p.scalar.toAddMonoidHom

lemma grade_ds (s) : p.ds s ∈ Form.grade X 1 := Form.d_mem_grade (p.grade s)

lemma ds_mul (s t) : p.ds (s*t) = p.ds s * p.scalar t + p.scalar s * p.ds t := by
  change Form.d (p.scalar (s*t)) = _
  rw [map_mul]
  exact Form.d_c_mul (p.holo s).psmooth _

lemma ds_const (r) : p.ds (σ r) = 0 := by
  change Form.d (p.scalar _) = 0
  rw [cst,map_smul,Form.d_one,smul_zero]

lemma ds_sq (s) : p.ds s * p.ds s = 0 := by
  have e := Form.graded_comm (p.grade_ds s) (p.grade_ds s)
  rw [mul_one,pow_one,neg_smul,one_smul] at e
  exact (smul_eq_zero_iff_right (by norm_num : (2:ℂ) ≠ 0)).mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e)

lemma good : Good σ (fun s l => p.scalar s * (l.map p.ds).prod) where
  -- same verification as ../../EtaleTheory/Forms/Operator
  add := by intros; rw [map_add,add_mul]
  sum := by intros; simp [add_mul,mul_add]
  prod := by
    intro a l x y r
    simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,
      ds_mul, ← (p.comm y (p.ds x)).eq, map_mul, add_mul, mul_add, mul_assoc]
    rw [add_comm, (p.comm x _).symm.left_comm,(p.comm y _).symm.left_comm]
  const := by intros; simp [ds_const]
  alt := by intros; simp [← mul_assoc (p.ds _) (p.ds _),ds_sq]

def sendAdd : Forms σ →+ Form X := lift _ _ p.good

lemma sendAdd_sym (s l) : p.sendAdd (sym σ s l) = p.scalar s * (l.map p.ds).prod := lift_sym ..

def through : Forms σ →+* Form X where
  __ := p.sendAdd
  map_one' := by rw [← sym_one_nil]; change p.sendAdd _ = _; simp [sendAdd_sym]
  map_mul' x y := by
    change p.sendAdd _ = _ * _
    induction x using Forms.induction with
    | add _ _ e f => simpa [add_mul] using congrArg₂ (·+·) e f
    | sym s l =>
      induction y using Forms.induction with
      | add _ _ e f => simpa [mul_add] using congrArg₂ (·+·) e f
      | sym t r =>
        change _ = p.sendAdd _ * p.sendAdd _
        simp only [sym_mul_sym,sendAdd_sym,List.map_append,List.prod_append,map_mul,mul_assoc]
        rw [(p.comm t _).left_comm]

lemma through_C (s) : p.through (C σ s) = p.scalar s :=
  (p.sendAdd_sym s []).trans (by simp)

lemma through_D (s) : p.through (D σ s) = p.ds s :=
  (p.sendAdd_sym 1 [s]).trans (by simp)

lemma through_d (x) : p.through (d σ x) = Form.d (p.through x) := by
  induction x using Forms.induction with
  | add _ _ e f => simp [e,f]
  | sym s l =>
    induction l with
    | nil => rw [sym_nil,d_C,through_C,through_D]; rfl
    | cons t l ih =>
      have vanish : Form.d (p.ds t) = 0 := Form.d_d _
      rw [← D_sym, d_mul (D_mem σ t), d_D,zero_mul,zero_add,map_mul,through_D,
        Form.d_mul_grade (p.grade_ds t),vanish,zero_mul,zero_add]
      simp [through_D,ih]

lemma level {x n} (h : x ∈ Forms.grade σ n) :
    p.through x ∈ Form.grade X n ∧ p.through x ∈ Form.fil X n := by
  induction x, h using Forms.grade_induction with
  | add _ _ _ _ e f =>
    rw [map_add]
    exact ⟨add_mem e.1 f.1, add_mem e.2 f.2⟩
  | sym s l h =>
    subst n
    induction l with
    | nil =>
      rw [sym_nil,through_C]
      exact ⟨p.grade _,Form.mem_fil_zero _⟩
    | cons t l ih =>
      rw [← D_sym,map_mul,through_D,List.length_cons,Nat.add_comm]
      exact ⟨Form.mul_mem_grade (p.grade_ds t) ih.1,
        Form.mul_mem_fil (Form.holo_fil (p.holo t)) ih.2⟩

lemma through_nat (q : Prism Y τ) (i : S →+* T) (h : Allows σ τ i)
    {f : Y → X} (hf : Holo f) (c : ∀ y s, p.val (f y) s = q.val y (i s)) (x) :
    Form.pull hf (p.through x) = q.through (Forms.map i h x) := by
  have e s : Form.pull hf (p.scalar s) = q.scalar (i s) :=
    (Form.pull_c (p.holo s).psmooth hf).trans
      (Form.c_congr _ (q.holo _).psmooth (funext (c · s)))
  induction x using Forms.induction with
  | add _ _ t u => simp [t,u]
  | sym s l =>
    induction l with
    | nil => rw [sym_nil,map_C,through_C,through_C,e]
    | cons t l ih =>
      have d : Form.pull hf (p.ds t) = q.ds (i t) :=
        (Form.pull_d hf (p.scalar t)).trans (congrArg Form.d (e t))
      rw [← D_sym,map_mul,map_mul,map_mul,map_mul,map_D,through_D,through_D,ih,d]

end Prism
end OAI.AlgebraicGeometry.Langlands.Betti.U
