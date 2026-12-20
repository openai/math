module

public import OAI.NumberTheory.BSD.C10.Sec.Palette
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open scoped Quaternion Matrix

/-- Auxiliary diagonal matrix. -/
def Pack.D (p : Pack palette) : QHerm p.aux.ix := .diagonal p.auxDiag

@[simp] theorem Pack.D_apply (p : Pack palette) (i j : p.aux.ix) :
    p.D i j = if i = j then (p.auxDiag i : ℍ) else 0 := by
  simp [D, Matrix.diagonal_apply]

namespace Config
variable (C : Cfg)

/-- Auxiliary query matrix. -/
def R : Matrix C.A C.aux.ix ℍ :=
  Matrix.of fun i j => Function.extend (C.auxEmb j) (C.aux.g j).q 0 i

/-- Individual-vertex query data over the anchors. -/
def atom (i : C.A) (v : C.Vert) : QAtom :=
  Function.extend (C.ordEmb v.1) (fun k => (C.ord.g v.1).query k v.2) 0 i

/-- Individual-vertex query matrix. -/
def Q : Matrix C.A C.Vert ℍ := Matrix.of fun i v => (C.atom i v).q

/-- All query columns. -/
def queries : Matrix C.A C.Row ℍ := Matrix.fromCols C.Q C.R

/-- Spread block of the matrix. -/
def spread : QHerm C.Spd := .block 1 C.R C.D

def mat : QHerm C.Axis :=
  .block (.diagonal C.ordDiag) (Matrix.fromCols C.Qᴴ 0) C.spread

@[simp] theorem R_in (j : C.aux.ix) (k) :
    C.R (C.auxEmb j k) j = (C.aux.g j).q k :=
  (C.auxEmb j).injective.extend_apply _ _ _

theorem R_out {i : C.A} {j : C.aux.ix} (h : i ∉ Set.range (C.auxEmb j)) :
    C.R i j = 0 := Function.extend_apply' _ _ _ h

@[simp] theorem atom_in (j : C.ord.ix) (x) (k) :
    C.atom (C.ordEmb j k) ⟨j,x⟩ = (C.ord.g j).query k x :=
  (C.ordEmb j).injective.extend_apply _ _ _

theorem atom_out {i : C.A} {v : C.Vert} (h : i ∉ Set.range (C.ordEmb v.1)) :
    C.atom i v = 0 := Function.extend_apply' _ _ _ h

theorem Q_apply (i : C.A) (v : C.Vert) : C.Q i v = (C.atom i v).q := rfl

@[simp] theorem Q_in (j : C.ord.ix) (x) (k) :
    C.Q (C.ordEmb j k) ⟨j,x⟩ = ((C.ord.g j).query k x).q :=
  congrArg QAtom.q (C.atom_in j x k)

theorem Q_out {i : C.A} {v : C.Vert} (h : i ∉ Set.range (C.ordEmb v.1)) :
    C.Q i v = 0 := congrArg QAtom.q (C.atom_out h)

@[simp] theorem queries_inl (i : C.A) (v : C.Vert) :
    C.queries i (.inl v) = C.Q i v := rfl
@[simp] theorem queries_inr (i : C.A) (j : C.aux.ix) :
    C.queries i (.inr j) = C.R i j := rfl

@[simp] theorem spread_ll (i j : C.A) :
    C.spread (.inl i) (.inl j) = if i = j then 1 else 0 := by
  simp [spread, Matrix.one_apply]

@[simp] theorem spread_lr (i : C.A) (j : C.aux.ix) :
    C.spread (.inl i) (.inr j) = C.R i j := rfl
@[simp] theorem spread_rl (j : C.aux.ix) (i : C.A) :
    C.spread (.inr j) (.inl i) = star (C.R i j) := rfl
@[simp] theorem spread_rr (i j : C.aux.ix) :
    C.spread (.inr i) (.inr j) = C.D i j := rfl

@[simp] theorem mat_ll (v w : C.Vert) :
    C.mat (.inl v) (.inl w) = if v = w then (C.ordDiag v : ℍ) else 0 := by
  simp [mat, Matrix.diagonal_apply]

@[simp] theorem mat_lr_anc (v : C.Vert) (i : C.A) :
    C.mat (.inl v) (.inr (.inl i)) = star (C.Q i v) := rfl
@[simp] theorem mat_lr_aux (v : C.Vert) (i : C.aux.ix) :
    C.mat (.inl v) (.inr (.inr i)) = 0 := rfl

@[simp] theorem mat_rl_anc (i : C.A) (v : C.Vert) :
    C.mat (.inr (.inl i)) (.inl v) = C.Q i v := star_star _
@[simp] theorem mat_rl_aux (i : C.aux.ix) (v : C.Vert) :
    C.mat (.inr (.inr i)) (.inl v) = 0 := star_zero _
@[simp] theorem mat_rr (i j : C.Spd) :
    C.mat (.inr i) (.inr j) = C.spread i j := rfl

theorem mat_spread : C.mat.submatrix Sum.inr = C.spread := rfl

/-- Row coordinates (all group indices) as axes. -/
def viaRow : C.Row ↪ C.Axis :=
  (Function.Embedding.refl _).sumMap Function.Embedding.inr

@[simp] theorem viaRow_inl (v : C.Vert) : C.viaRow (.inl v) = .inl v := rfl
@[simp] theorem viaRow_inr (i : C.aux.ix) :
    C.viaRow (.inr i) = .inr (.inr i) := rfl

theorem mat_row (i j : C.Row) :
    C.mat (C.viaRow i) (C.viaRow j) = if i = j then (C.diag i : ℍ) else 0 := by
  cases i <;> cases j <;> simp

theorem mat_anc_row (i : C.A) (j : C.Row) :
    C.mat (.inr (.inl i)) (C.viaRow j) = C.queries i j := by
  cases j <;> simp

namespace Hom

private theorem extend_trans {ι κ μ R : Type} [Zero R] (a : ι ↪ κ) (b : κ ↪ μ)
    (g : ι → R) (i : μ) :
    Function.extend (a.trans b) g 0 i =
      Function.extend b (Function.extend a g 0) 0 i := by
  by_cases h : i ∈ Set.range (a.trans b)
  · obtain ⟨x,rfl⟩ := h
    rw [(a.trans b).injective.extend_apply]
    exact ((b.injective.extend_apply _ _ (a x)).trans (a.injective.extend_apply _ _ x)).symm
  rw [Function.extend_apply' _ _ _ h]
  by_cases h' : i ∈ Set.range b
  · obtain ⟨x,rfl⟩ := h'
    have hx : x ∉ Set.range a := by rintro ⟨y,rfl⟩; exact h ⟨y,rfl⟩
    rw [b.injective.extend_apply, Function.extend_apply' _ _ _ hx]
    rfl
  rw [Function.extend_apply' _ _ _ h']

private theorem extend_aux {g g' : AuxGroup} {A B : Type} {a : g.supp ↪ A}
    {b : A ↪ B} {c : g'.supp ↪ B} (hg : g' = g) (hc : HEq c (a.trans b)) (i : B) :
    Function.extend c g'.q 0 i =
      Function.extend b (Function.extend a g.q 0) 0 i := by
  subst g'
  rw [eq_of_heq hc, extend_trans]

private theorem extend_ord {g g' : OrdGroup} {A B : Type} {a : g.supp ↪ A}
    {b : A ↪ B} {c : g'.supp ↪ B} {x : g.I} {y : g'.I}
    (hg : g' = g) (hc : HEq c (a.trans b)) (hy : HEq y x) (i : B) :
    Function.extend c (fun k => g'.query k y) 0 i =
      Function.extend b (Function.extend a (fun k => g.query k x) 0) 0 i := by
  subst g'
  rw [eq_of_heq hy, eq_of_heq hc, extend_trans]

variable {C} {D : Cfg}

theorem R_extend (f : C.Hom D) (i : D.A) (j : C.aux.ix) :
    D.R i (f.aux.emb j) = Function.extend f.anc (fun k => C.R k j) 0 i :=
  extend_aux (f.aux.g j) (f.auxEmb j) i

@[simp] theorem R_in (f : C.Hom D) (i : C.A) (j : C.aux.ix) :
    D.R (f.anc i) (f.aux.emb j) = C.R i j :=
  (f.R_extend _ _).trans (f.anc.injective.extend_apply _ _ _)

theorem R_out (f : C.Hom D) {i : D.A} (hi : i ∉ Set.range f.anc) (j : C.aux.ix) :
    D.R i (f.aux.emb j) = 0 :=
  (f.R_extend _ _).trans (Function.extend_apply' _ _ _ hi)

theorem atom_extend (f : C.Hom D) (i : D.A) (v : C.Vert) :
    D.atom i (f.vert v) = Function.extend f.anc (fun k => C.atom k v) 0 i :=
  extend_ord (f.ord.g v.1) (f.ordEmb v.1) (f.ord.fiber_heq (fun g => g.I) v.1 v.2) i

@[simp] theorem atom_in (f : C.Hom D) (i : C.A) (v : C.Vert) :
    D.atom (f.anc i) (f.vert v) = C.atom i v :=
  (f.atom_extend _ _).trans (f.anc.injective.extend_apply _ _ _)

theorem atom_out (f : C.Hom D) {i : D.A} (hi : i ∉ Set.range f.anc) (v : C.Vert) :
    D.atom i (f.vert v) = 0 :=
  (f.atom_extend _ _).trans (Function.extend_apply' _ _ _ hi)

@[simp] theorem Q_in (f : C.Hom D) (i : C.A) (v : C.Vert) :
    D.Q (f.anc i) (f.vert v) = C.Q i v := congrArg QAtom.q (f.atom_in i v)

theorem Q_out (f : C.Hom D) {i : D.A} (hi : i ∉ Set.range f.anc) (v : C.Vert) :
    D.Q i (f.vert v) = 0 := congrArg QAtom.q (f.atom_out hi v)

@[simp] theorem queries_in (f : C.Hom D) (i : C.A) (j : C.Row) :
    D.queries (f.anc i) (f.row j) = C.queries i j := by
  cases j <;> simp

theorem queries_out (f : C.Hom D) {i : D.A} (hi : i ∉ Set.range f.anc) (j : C.Row) :
    D.queries i (f.row j) = 0 := by
  cases j <;> simp [f.Q_out hi, f.R_out hi]

theorem queries_extend (f : C.Hom D) (i : D.A) (j : C.Row) :
    D.queries i (f.row j) = Function.extend f.anc (fun k => C.queries k j) 0 i := by
  by_cases h : i ∈ Set.range f.anc
  · obtain ⟨x,rfl⟩ := h
    rw [queries_in, f.anc.injective.extend_apply]
  rw [Function.extend_apply' _ _ _ h]
  exact f.queries_out h j

theorem D_submatrix (f : C.Hom D) : D.D.submatrix f.aux.emb = C.D := by
  apply QHerm.ext
  exact Matrix.ext fun i j => by simp

@[simp] theorem spread_spd (f : C.Hom D) (i j : C.Spd) :
    D.spread (f.spd i) (f.spd j) = C.spread i j := by
  cases i <;> cases j <;> simp

theorem spread_submatrix (f : C.Hom D) :
    D.spread.submatrix f.spd = C.spread :=
  QHerm.ext (Matrix.ext (f.spread_spd))

@[simp] theorem mat_axis (f : C.Hom D) (i j : C.Axis) :
    D.mat (f.axis i) (f.axis j) = C.mat i j := by
  rcases i with v | a <;> rcases j with w | b
  · simp
  · cases b <;> simp
  · cases a <;> simp
  · simp

theorem mat_submatrix (f : C.Hom D) : D.mat.submatrix f.axis = C.mat :=
  QHerm.ext (Matrix.ext (f.mat_axis))

theorem axis_viaRow (f : C.Hom D) (i : C.Row) :
    f.axis (C.viaRow i) = D.viaRow (f.row i) := by cases i <;> rfl

namespace Separated
variable {f : C.Hom D}

theorem R_cross (s : f.Separated) (i : C.A) {j : D.aux.ix}
    (hj : j ∉ Set.range f.aux.emb) : D.R (f.anc i) j = 0 := by
  apply Config.R_out
  rintro ⟨k,hk⟩
  exact hj (s.aux j i k hk)

theorem atom_cross (s : f.Separated) (i : C.A) {v : D.Vert}
    (hv : v ∉ Set.range f.vert) : D.atom (f.anc i) v = 0 := by
  apply Config.atom_out
  rintro ⟨k,hk⟩
  exact hv ((f.range_vert v).2 (s.ord v.1 i k hk))

theorem Q_cross (s : f.Separated) (i : C.A) {v : D.Vert}
    (hv : v ∉ Set.range f.vert) : D.Q (f.anc i) v = 0 :=
  congrArg QAtom.q (s.atom_cross i hv)

theorem queries_cross (s : f.Separated) (i : C.A) {j : D.Row}
    (hj : j ∉ Set.range f.row) : D.queries (f.anc i) j = 0 := by
  rcases j with v | j
  · apply s.Q_cross
    rintro ⟨v,rfl⟩
    exact hj ⟨.inl v,rfl⟩
  · apply s.R_cross
    rintro ⟨j,rfl⟩
    exact hj ⟨.inr j,rfl⟩

theorem spread_cross (s : f.Separated) (i : C.Spd) {j : D.Spd}
    (hj : j ∉ Set.range f.spd) : D.spread (f.spd i) j = 0 := by
  rcases j with j | j
  · have h : j ∉ Set.range f.anc := by rintro ⟨x,rfl⟩; exact hj ⟨.inl x,rfl⟩
    rcases i with i | i
    · have ne : f.anc i ≠ j := fun e => h ⟨i,e⟩
      simp [ne]
    · simp [f.R_out h]
  · have h : j ∉ Set.range f.aux.emb := by rintro ⟨x,rfl⟩; exact hj ⟨.inr x,rfl⟩
    rcases i with i | i
    · simp [s.R_cross _ h]
    · have ne : f.aux.emb i ≠ j := fun e => h ⟨i,e⟩
      simp [ne]

theorem mat_cross (s : f.Separated) (i : C.Axis) {j : D.Axis}
    (hj : j ∉ Set.range f.axis) : D.mat (f.axis i) j = 0 := by
  rcases j with j | j
  · have h : j ∉ Set.range f.vert := by rintro ⟨x,rfl⟩; exact hj ⟨.inl x,rfl⟩
    rcases i with i | (i | i)
    · have ne : f.vert i ≠ j := fun e => h ⟨i,e⟩
      simp [ne]
    · simp [s.Q_cross _ h]
    · simp
  · have h : j ∉ Set.range f.spd := by rintro ⟨x,rfl⟩; exact hj ⟨.inr x,rfl⟩
    rcases i with i | i
    · rcases j with j | j
      · have h' : j ∉ Set.range f.anc := by rintro ⟨x,rfl⟩; exact h ⟨.inl x,rfl⟩
        simp [f.Q_out h']
      · simp
    · simp [s.spread_cross _ h]

end Separated
end Hom
end Config

end OAI.NumberTheory.BSD.C10
