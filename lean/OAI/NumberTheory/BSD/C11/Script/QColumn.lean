module

public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C11.B.QOps
public import OAI.NumberTheory.BSD.C09.Chart.Column

/-!
# Quaternionic charts and columns

Assignment of quaternionic degrees with the axioms of `Chart` or
`ColumnChart` at every probe. This file also provides the scalar
version at PSD tests, with automatic compatibility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD

variable {ι : Type} [Fintype ι]

namespace QHerm

def botScalar (A : QHerm ι) : WithBot (QHerm ι) →+ WithBot ℝ where
  toFun := WithBot.map (fun B => ⟪B,A⟫)
  map_zero' := by rw [← WithBot.coe_zero, WithBot.map_coe, inner_zero_left, WithBot.coe_zero]
  map_add' x y := by cases x <;> cases y <;> simp [← WithBot.coe_add, inner_add_left]

@[simp] theorem botScalar_bot (A : QHerm ι) : A.botScalar ⊥ = ⊥ := rfl

@[simp] theorem botScalar_coe (A B : QHerm ι) : A.botScalar B = ↑⟪B,A⟫ := rfl

theorem botScalar_mono (A : QHerm ι) (h : 0 ≤ A) : Monotone A.botScalar := by
  intro x y
  cases x <;> cases y <;> simp
  exact fun h' => inner_le_left h' h

def botProbe (x : QCol ι) : WithBot (QHerm ι) →+ WithBot ℝ :=
  botScalar (rankOne x)

@[simp] theorem botProbe_bot (x : QCol ι) : botProbe x ⊥ = ⊥ := rfl

@[simp] theorem botProbe_coe (x : QCol ι) (A : QHerm ι) :
    botProbe x A = ↑(A.eval x) := by simp [botProbe, inner_rankOne]

theorem bot_le_iff (m n : WithBot (QHerm ι)) :
    m ≤ n ↔ ∀ x, botProbe x m ≤ botProbe x n := by
  cases m <;> cases n <;> simp
  rfl

theorem bot_ext {m n : WithBot (QHerm ι)}
    (h : ∀ x, botProbe x m = botProbe x n) : m = n :=
  le_antisymm ((bot_le_iff ..).mpr fun x => (h x).le)
    ((bot_le_iff ..).mpr fun x => (h x).ge)

end QHerm

namespace QDegree
variable {L : Type*} [RankLat L]

theorem extd_scalar (D : QDegree ι L) (A : QHerm ι) (hA : 0 ≤ A) (u : L) :
    (D.scalar A hA).extd u = A.botScalar (D.extd u) := by
  by_cases h : D.reg u <;> simp [Degree.extd, extd, h]

theorem extd_probe (D : QDegree ι L) (x : QCol ι) (u : L) :
    (D.probe x).extd u = QHerm.botProbe x (D.extd u) :=
  extd_scalar _ _ _ _

end QDegree

variable {G : Stage} [G.Full]

structure QChart (ι : Type) [Fintype ι] (P : Palette G) where
  d : (x : P.Expr) → QDegree ι (P.obj x).Cut
  add (x y : P.Expr) (U V) :
    (d (P.pair x y)).extd (P.pairCut x y U V) = (d x).extd U + (d y).extd V
  diag (x : P.Expr) :
    (d (P.pair x x)).extd (P.graph x x (P.obj x).id) = (d x).extd ⊤
  swap (x y : P.Expr) (U) :
    (d (P.pair y x)).extd ((P.swapIso x y).cut U) = (d (P.pair x y)).extd U
  assoc (x y z : P.Expr) (U) :
    (d (P.pair x (P.pair y z))).extd ((P.assocIso x y z).cut U) =
    (d (P.pair (P.pair x y) z)).extd U

namespace QChart

variable {P : Palette G}
variable (D : QChart ι P)

theorem ext (E : QChart ι P) (h : ∀ x, D.d x = E.d x) : D = E := by
  cases D
  cases E
  congr
  exact funext h

def Closed : Prop := ∀ x, (D.d x).Closed

def scalar (A : QHerm ι) (hA : 0 ≤ A) : Chart P where
  d x := (D.d x).scalar A hA
  add x y U V := by simp only [QDegree.extd_scalar, D.add, map_add]
  diag x := by simp only [QDegree.extd_scalar, D.diag]
  swap x y U := by simp only [QDegree.extd_scalar, D.swap]
  assoc x y z U := by simp only [QDegree.extd_scalar, D.assoc]

@[simp] theorem d_scalar (A hA x) :
    (D.scalar A hA).d x = (D.d x).scalar A hA := rfl

def probe (z : QCol ι) : Chart P :=
  D.scalar _ (QHerm.rankOne_nonneg z)

@[simp] theorem d_probe (z x) : (D.probe z).d x = (D.d x).probe z := rfl

theorem scalar_rankOne (z h) : D.scalar (QHerm.rankOne z) h = D.probe z := rfl

def ofProbe (d : (x : P.Expr) → QDegree ι (P.obj x).Cut)
    (f : QCol ι → Chart P)
    (h : ∀ z x, (f z).d x = (d x).probe z) : QChart ι P where
  d := d
  add x y U V := QHerm.bot_ext fun z => by
    simp only [map_add, ← QDegree.extd_probe, ← h, Chart.add]
  diag x := QHerm.bot_ext fun z => by simp only [← QDegree.extd_probe, ← h, Chart.diag]
  swap x y U := QHerm.bot_ext fun z => by simp only [← QDegree.extd_probe, ← h, Chart.swap]
  assoc x y t U := QHerm.bot_ext fun z => by simp only [← QDegree.extd_probe, ← h, Chart.assoc]

theorem ext_probe (E : QChart ι P) (h : ∀ z, D.probe z = E.probe z) : D = E :=
  D.ext E fun _ => QDegree.ext_probe _ _ fun z => by rw [← d_probe, h, d_probe]

def Integral (x y : P.Expr) (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  ∀ z, (D.probe z).Integral x y f

theorem integral_iff (x y : P.Expr) (f : P.obj x ⟶ₒ P.obj y) :
    D.Integral x y f ↔ (D.d (P.pair x y)).extd (P.graph x y f) = (D.d x).extd ⊤ := by
  change (∀ z, ((D.d (P.pair x y)).probe z).extd (P.graph x y f) =
    ((D.d x).probe z).extd ⊤) ↔ _
  simp only [QDegree.extd_probe]
  exact ⟨QHerm.bot_ext, fun h _ => congrArg _ h⟩

variable {D}

theorem Integral.scalar {x y} {f} (h : D.Integral x y f) (A : QHerm ι) (hA : 0 ≤ A) :
    (D.scalar A hA).Integral x y f := by
  rw [integral_iff] at h
  change ((D.d (P.pair x y)).scalar A hA).extd (P.graph x y f) =
    ((D.d x).scalar A hA).extd ⊤
  rw [QDegree.extd_scalar, QDegree.extd_scalar, h]

theorem Closed.scalar (h : D.Closed) {A : QHerm ι} (hA : A.PD) :
    (D.scalar A hA.nonneg).Closed :=
  fun x => (h x).scalar hA

end QChart

structure QColumn (ι : Type) [Fintype ι] (X : G.Obj) where
  d : (s : Sheet X) → QDegree ι s.obj.Cut
  valid (z : QCol ι) : IsColumnChart fun s => (d s).probe z

namespace QColumn

variable {X : G.Obj} (D : QColumn ι X)

theorem ext (E : QColumn ι X) (h : ∀ s, D.d s = E.d s) : D = E := by
  cases D
  cases E
  congr
  exact funext h

def base : QDegree ι X.Cut :=
  D.d (.one X)

def copies (j : Type) [Finite j] : QDegree ι (G.copies j X).Cut :=
  D.d (.copies X j)

def Closed : Prop := ∀ s, (D.d s).Closed

def probe (z : QCol ι) : ColumnChart X where
  d s := (D.d s).probe z
  valid := D.valid z

@[simp] theorem d_probe (z s) :
    (D.probe z).d s = (D.d s).probe z := rfl

@[simp] theorem base_probe (z) :
    (D.probe z).base = D.base.probe z := rfl

@[simp] theorem copies_probe (z) (j : Type) [Finite j] :
    (D.probe z).copies j = (D.copies j).probe z := rfl

theorem ext_probe (E : QColumn ι X) (h : ∀ z, D.probe z = E.probe z) : D = E :=
  D.ext E fun _ => QDegree.ext_probe _ _ fun z => by rw [← d_probe, h, d_probe]

theorem add (s t : Sheet X) (U : s.obj.Cut) (V : t.obj.Cut) :
    (D.d (s.pair t)).extd (U.prod V) = (D.d s).extd U + (D.d t).extd V :=
  QHerm.bot_ext fun z => by
    simp only [map_add, ← QDegree.extd_probe]
    exact (D.valid z).add s t U V

theorem diag (s : Sheet X) :
    (D.d (s.pair s)).extd s.obj.id.graph = (D.d s).extd ⊤ :=
  QHerm.bot_ext fun z => by
    simp only [← QDegree.extd_probe]
    exact (D.valid z).diag s

theorem perm (s t : Sheet X) (e : s.idx ≃ t.idx) (U : s.obj.Cut) :
    (D.d t).extd ((s.perm t e).cut U) = (D.d s).extd U :=
  QHerm.bot_ext fun z => by
    simp only [← QDegree.extd_probe]
    exact (D.valid z).perm s t e U

def scalar (A : QHerm ι) (hA : 0 ≤ A) : ColumnChart X where
  d s := (D.d s).scalar A hA
  valid := {
    add s t U V := by simp only [QDegree.extd_scalar, D.add, map_add]
    diag s := by simp only [QDegree.extd_scalar, D.diag]
    perm s t e U := by simp only [QDegree.extd_scalar, D.perm] }

@[simp] theorem d_scalar (A hA s) :
    (D.scalar A hA).d s = (D.d s).scalar A hA := rfl

@[simp] theorem base_scalar (A hA) :
    (D.scalar A hA).base = D.base.scalar A hA := rfl

@[simp] theorem copies_scalar (A hA) (j : Type) [Finite j] :
    (D.scalar A hA).copies j = (D.copies j).scalar A hA := rfl

theorem scalar_rankOne (z h) : D.scalar (QHerm.rankOne z) h = D.probe z := rfl

theorem Closed.scalar {D : QColumn ι X} (h : D.Closed) {A : QHerm ι} (hA : A.PD) :
    (D.scalar A hA.nonneg).Closed :=
  fun s => (h s).scalar hA

def chart : QChart ι (.sheets X) :=
  .ofProbe D.d (fun z => (D.probe z).chart) (fun _ _ => rfl)

@[simp] theorem chart_d (s) : D.chart.d s = D.d s := rfl

theorem chart_probe (z) : D.chart.probe z = (D.probe z).chart := rfl

theorem chart_scalar (A hA) : D.chart.scalar A hA = (D.scalar A hA).chart := rfl

def Integral (f : X ⟶ₒ X) : Prop :=
  ∀ z, (D.probe z).Integral f

theorem Integral.scalar {D : QColumn ι X} {f} (h : D.Integral f) (A : QHerm ι) (hA : 0 ≤ A) :
    (D.scalar A hA).Integral f :=
  QChart.Integral.scalar (D := D.chart) (x := .one _) (y := .one _) h A hA

variable {K : Type*} [Semiring K]

def Scalars (S : G.Scalars K) : Prop :=
  ∀ r, D.Integral (S.map X r)

theorem Scalars.probe {D : QColumn ι X} {S : G.Scalars K}
    (h : D.Scalars S) (z : QCol ι) : (D.probe z).Scalars S :=
  fun r => h r z

theorem Scalars.scalar {D : QColumn ι X} {S : G.Scalars K}
    (h : D.Scalars S) (A : QHerm ι) (hA : 0 ≤ A) : (D.scalar A hA).Scalars S :=
  fun r => (h r).scalar A hA

end QColumn

/-! ### Rebase by a change of coordinates (possibly restricting to a smaller subspace).
In particular there is no enlarged domain of regularity;
closedness need not persist.
-/

open scoped Matrix Quaternion

variable {κ : Type} [Fintype κ]

namespace QDegree

variable {L : Type*} [RankLat L]
variable (D : QDegree ι L) (M : Matrix ι κ ℍ)

def rebase : QDegree κ L :=
  D.map
    { toFun := fun x => x.cong (Mᴴ)
      map_add' := fun _ _ => QHerm.cong_add ..
      map_smul' := fun _ _ => QHerm.cong_smul .. }
    (fun _ _ h => QHerm.cong_le h _)

@[simp] theorem reg_rebase : (D.rebase M).reg = D.reg := rfl

@[simp] theorem d_rebase (a : L) : (D.rebase M).d a = (D.d a).cong (Mᴴ) := rfl

theorem scalar_rebase (A h) :
    (D.rebase M).scalar A h = D.scalar (A.cong M) (QHerm.cong_nonneg h M) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ _ => (QHerm.inner_cong_right ..).symm

theorem probe_rebase (x) :
    (D.rebase M).probe x = D.probe (M * x) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ _ => by simp [QHerm.eval_cong]

@[simp] theorem rebase_one [DecidableEq ι] : D.rebase 1 = D :=
  ext _ _ (fun _ => Iff.rfl) fun _ _ => by simp

theorem rebase_rebase {j : Type} [Fintype j] (N : Matrix κ j ℍ) :
    (D.rebase M).rebase N = D.rebase (M * N) :=
  ext _ _ (fun _ => Iff.rfl) fun _ _ => by simp [QHerm.cong_cong]

theorem Closed.rebase {D : QDegree ι L} [DecidableEq ι] (h : D.Closed)
    {M : Matrix ι κ ℍ} (N : Matrix κ ι ℍ) (hN : M * N = 1) :
    (D.rebase M).Closed := by
  rw [closed_iff_scalar]
  intro X hX
  rw [scalar_rebase]
  exact h.scalar (hX.cong_of_rightInverse N hN)

end QDegree

namespace QColumn

variable {X : G.Obj} (D : QColumn ι X) (M : Matrix ι κ ℍ)

def rebase : QColumn κ X where
  d s := (D.d s).rebase M
  valid z := by simp only [QDegree.probe_rebase]; exact D.valid (M * z)

@[simp] theorem d_rebase (s) : (D.rebase M).d s = (D.d s).rebase M := rfl

@[simp] theorem base_rebase : (D.rebase M).base = D.base.rebase M := rfl

@[simp] theorem copies_rebase (j : Type) [Finite j] :
    (D.rebase M).copies j = (D.copies j).rebase M := rfl

theorem scalar_rebase (A h) :
    (D.rebase M).scalar A h = D.scalar (A.cong M) (QHerm.cong_nonneg h M) :=
  ColumnChart.ext _ _ fun _ => QDegree.scalar_rebase _ _ _ h

theorem probe_rebase (x) : (D.rebase M).probe x = D.probe (M * x) :=
  ColumnChart.ext _ _ fun _ => QDegree.probe_rebase ..

@[simp] theorem rebase_one [DecidableEq ι] : D.rebase 1 = D :=
  ext _ _ fun _ => QDegree.rebase_one _

theorem rebase_rebase {j : Type} [Fintype j] (N : Matrix κ j ℍ) :
    (D.rebase M).rebase N = D.rebase (M * N) :=
  ext _ _ fun _ => QDegree.rebase_rebase ..

variable {D M}

theorem Integral.rebase {f} (h : D.Integral f) (M : Matrix ι κ ℍ) :
    (D.rebase M).Integral f := by
  intro z
  rw [probe_rebase]
  exact h _

theorem Scalars.rebase {K : Type*} [Semiring K] {S : G.Scalars K}
    (h : D.Scalars S) (M : Matrix ι κ ℍ) :
    (D.rebase M).Scalars S :=
  fun r => (h r).rebase M

theorem Closed.rebase [DecidableEq ι] (h : D.Closed) (N : Matrix κ ι ℍ)
    (hN : M * N = 1) : (D.rebase M).Closed :=
  fun s => (h s).rebase N hN

end QColumn
end OAI.NumberTheory.BSD
