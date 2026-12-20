module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.Probe

structure Pair (T : Tower) (d : HMat ℕ) where
  s : T.A
  t : T.A
  pen : T.Pencil d s t

namespace Pair
variable {T : Tower} {d : HMat ℕ} (p : Pair T d)

/-- Column entries. -/
def c : Bool → T.A
  | false => p.s
  | true => p.t

/-- Row entries. -/
def r : Bool → T.A
  | false => -p.t
  | true => p.s

theorem c_mem : ∀ i, p.c i ∈ T.H d
  | false => p.pen.left
  | true => p.pen.right

theorem r_mem : ∀ i, p.r i ∈ T.H d
  | false => (T.H d).neg_mem p.pen.right
  | true => p.pen.left

end Pair

def axes (x y : ℕ) : Finset ℕ := {x} ∪ {y}

/-- Width constraints. -/
structure Steps (x y : ℕ) where
  w : HMat ℕ
  a : HMat ℕ
  b : HMat ℕ
  u : HMat ℕ
  v : HMat ℕ
  d : HMat ℕ
  e : HMat ℕ
  ne : x ≠ y
  a_width : a.Width {x}
  b_width : b.Width {y}
  u_width : u.Width {x}
  v_width : v.Width {y}
  d_width : d.Width (axes x y)
  e_width : e.Width (axes x y)
  d_step : d.Step
  e_step : e.Step
  ver_step : (u-a).Step
  hor_step : (v-b).Step
  start : w+d = a+b
  stop : w+d+d+e = u+v

/-- Probe plan. -/
structure Plan (T : Tower) (x y : ℕ) extends Steps x y where
  r : Pair T d
  c : Pair T e
  I : Type
  [fin : Fintype I]
  ver : Bool → I → T.A
  hor : Bool → I → T.A
  ver_mem (i k) : ver i k ∈ T.H (u-a)
  hor_mem (j k) : hor j k ∈ T.H (v-b)
  factor (i j) : c.c j * r.r i = ∑ k, ver i k * hor j k
  pad_ver : ∃ p : Pair T (u-a), ∀ (b l : Bool), ∃ k, ∀ i,
    ver i k = if i = b then p.c l else 0
  pad_hor : ∃ p : Pair T (v-b), ∀ (b l : Bool), ∃ k, ∀ j,
    hor j k = if j = b then p.r l else 0

attribute [instance] Plan.fin

variable {T : Tower} {x y : ℕ}

namespace Steps
variable (s : Steps x y)

theorem w_width : s.w.Width (axes x y) := by
  rw [show s.w = s.a + s.b - s.d by rw [← s.start]; abel]
  exact ((s.a_width.mono Finset.subset_union_left).add
    (s.b_width.mono Finset.subset_union_right)).sub s.d_width

theorem ver_width : (s.u-s.a).Width {x} := s.u_width.sub s.a_width

theorem hor_width : (s.v-s.b).Width {y} := s.v_width.sub s.b_width

theorem diff : s.e + s.d = (s.u-s.a)+(s.v-s.b) := by
  rw [show (s.u-s.a)+(s.v-s.b) = s.u+s.v-(s.a+s.b) by abel, ← s.start, ← s.stop]
  abel

/-! Factor a matrix of sections. -/

private def Factored (M : Bool → Bool → T.A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (g h : Bool → I → T.A),
    (∀ i k, g i k ∈ T.H (s.u-s.a)) ∧
    (∀ j k, h j k ∈ T.H (s.v-s.b)) ∧
    (∀ i j, M i j = ∑ k, g i k * h j k)

private theorem Factored.add {s : Steps x y} {M N : Bool → Bool → T.A}
    (p : s.Factored M) (q : s.Factored N) :
    s.Factored (fun i j => M i j + N i j) := by
  obtain ⟨I,_,g,h,hg,hh,e⟩ := p
  obtain ⟨J,_,g',h',hg',hh',e'⟩ := q
  refine ⟨I ⊕ J, inferInstance,
    (fun i => Sum.elim (g i) (g' i)), (fun j => Sum.elim (h j) (h' j)), ?_, ?_, ?_⟩
  · rintro i (_|_)
    · exact hg ..
    · exact hg' ..
  · rintro i (_|_)
    · exact hh ..
    · exact hh' ..
  · intro i j
    simp [Fintype.sum_sum_type, e, e']

private theorem factor_single [T.Laws] (l r : Bool) {c : T.A}
    (hc : c ∈ T.H ((s.u-s.a)+(s.v-s.b))) :
    s.Factored (fun i j => if i = l ∧ j = r then c else 0) := by
  refine Tower.kunneth_induction s.ver_width s.hor_width (by simp [s.ne])
    (motive := fun c _ => s.Factored (fun i j => if i = l ∧ j = r then c else 0)) hc ?_ ?_
  · intro a b ha hb
    refine ⟨Unit, inferInstance,
      (fun i _ => if i = l then a else 0), (fun j _ => if j = r then b else 0), ?_, ?_, ?_⟩
    · intro i _; dsimp only; split; exact ha; exact zero_mem _
    · intro j _; dsimp only; split; exact hb; exact zero_mem _
    · intro i j
      by_cases hi : i = l <;> by_cases hj : j = r <;> simp [hi, hj]
  · intro a b _ _ fa fb
    convert fa.add fb using 1
    funext i j
    split <;> simp

private theorem factor [T.Laws] (M : Bool → Bool → T.A)
    (hm : ∀ i j, M i j ∈ T.H ((s.u-s.a)+(s.v-s.b))) :
    s.Factored M := by
  have h i j := s.factor_single i j (hm i j)
  convert (((h false false).add (h false true)).add (h true false)).add (h true true) using 1
  funext i j
  cases i <;> cases j <;> simp


variable (T)

private theorem cog [T.Laws] {w : HMat ℕ} (hw : w.Step) : Nonempty (Pair T w) :=
  let ⟨a,b,h⟩ := T.exists_pencil hw
  ⟨⟨a,b,h⟩⟩

theorem exists_plan [T.Laws] : ∃ p : Plan T x y, p.toSteps = s := by
  obtain ⟨r⟩ := cog T s.d_step
  obtain ⟨c⟩ := cog T s.e_step
  obtain ⟨m⟩ := cog T s.ver_step
  obtain ⟨n⟩ := cog T s.hor_step
  obtain ⟨I,_,g,h,hg,hh,e⟩ := s.factor (fun i j => c.c j * r.r i)
    (fun i j => by rw [← s.diff]; exact T.mul_mem (c.c_mem j) (r.r_mem i))
  let J := Bool × Bool
  refine ⟨{
    toSteps := s
    r := r
    c := c
    I := I ⊕ J ⊕ J
    ver i := Sum.elim (g i)
      (Sum.elim (fun k => if i = k.1 then m.c k.2 else 0) (fun _ => 0))
    hor j := Sum.elim (h j)
      (Sum.elim (fun _ => 0) (fun k => if j = k.1 then n.r k.2 else 0))
    ver_mem := ?_
    hor_mem := ?_
    factor := ?_
    pad_ver := ⟨m, fun b l => ⟨.inr (.inl (b,l)), fun _ => rfl⟩⟩
    pad_hor := ⟨n, fun b l => ⟨.inr (.inr (b,l)), fun _ => rfl⟩⟩
  }, rfl⟩
  · rintro i (_|_|_)
    · exact hg ..
    · simp only [Sum.elim_inr, Sum.elim_inl]; split; exact m.c_mem _; exact zero_mem _
    · exact zero_mem _
  · rintro i (_|_|_)
    · exact hh ..
    · exact zero_mem _
    · simp only [Sum.elim_inr]; split; exact n.r_mem _; exact zero_mem _
  · intro i j; simp [Fintype.sum_sum_type, e]

end Steps

def test (x y : ℕ) : HMat ℕ := (QMat.unitRow x + QMat.unitRow y).sq

/-- We can probe both the positive and negative test width. -/
theorem plans (T : Tower) [T.Laws] (ne : x ≠ y) (col : color x = color y) :
    (∃ p : Plan T x y, p.w = test x y) ∧
    (∃ p : Plan T x y, p.w = -test x y) := by
  let X := QMat.unitRow x
  let Y := QMat.unitRow y
  let d := (X+Y).sq
  let e := (X-Y).sq
  let A := HMat.diagId {x} + HMat.diagId {x}
  let B := HMat.diagId {y} + HMat.diagId {y}
  have xray : X.Ray (color x) := QMat.Graded.unitRow x
  have yray : Y.Ray (color x) := by rw [col]; exact QMat.Graded.unitRow y
  have xc : X.Cols (axes x y) := QMat.cols_unitRow (by simp [axes])
  have yc : Y.Cols (axes x y) := QMat.cols_unitRow (by simp [axes])
  have dw := (xray.add yray).width (xc.add yc)
  have ew := (xray.sub yray).width (xc.sub yc)
  have ds := (xray.add yray).step
  have es := (xray.sub yray).step
  have aw : A.Width {x} := (HMat.Width.diagId _).add (HMat.Width.diagId _)
  have bw : B.Width {y} := (HMat.Width.diagId _).add (HMat.Width.diagId _)
  have ast : A.Step := by simpa only [two_smul] using (HMat.Step.axis x).nsmul 2
  have bst : B.Step := by simpa only [two_smul] using (HMat.Step.axis y).nsmul 2
  have eq : d + e = A + B := by
    unfold d e X Y A B
    rw [QMat.sq_add, QMat.sq_sub, QMat.sq_unitRow, QMat.sq_unitRow]
    abel
  constructor
  · let s : Steps x y :=
      ⟨d,A,B,A+A,B+B,e,d, ne,aw,bw,aw.add aw,bw.add bw,ew,dw,es,ds,
        by simpa only [add_sub_cancel_right] using ast,
        by simpa only [add_sub_cancel_right] using bst,
        eq, by rw [show A+A+(B+B) = (A+B)+(A+B) by abel, ← eq]; abel⟩
    obtain ⟨p,h⟩ := s.exists_plan T
    exact ⟨p, congrArg Steps.w h⟩
  · let s : Steps x y :=
      ⟨-d,0,0,A,B,d,e, ne,.zero,.zero,aw,bw,dw,ew,ds,es,
        by simpa only [sub_zero] using ast,
        by simpa only [sub_zero] using bst,
        by simp, by rw [← eq]; abel⟩
    obtain ⟨p,h⟩ := s.exists_plan T
    exact ⟨p, congrArg Steps.w h⟩

end OAI.NumberTheory.BSD.RADCOM.Renew.Probe
