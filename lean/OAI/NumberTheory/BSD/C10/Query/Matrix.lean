module
public import OAI.NumberTheory.BSD.C10.Query.Shot
public import OAI.NumberTheory.BSD.C10.Sec.Matrix

set_option autoImplicit false
open scoped Quaternion Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Shot.At

variable {A B : Type}

/-- Zero-extension of shot atoms. -/
def atom (q : At A) : A → QAtom := Function.extend q.emb q.s.atom 0

@[simp]
theorem atom_emb (q : At A) (i) : q.atom (q.emb i) = q.s.atom i :=
  q.emb.injective.extend_apply _ _ _

theorem atom_of_notMem (q : At A) {i} (h : i ∉ Set.range q.emb) : q.atom i = 0 :=
  Function.extend_apply' _ _ _ h

theorem col_apply (q : At A) (i u) : q.col i u = (q.atom i).q := by
  by_cases h : i ∈ Set.range q.emb
  · obtain ⟨i,rfl⟩ := h
    rw [col_emb, atom_emb]; rfl
  · rw [q.col_of_notMem h, q.atom_of_notMem h]; rfl

theorem atom_push (f : A ↪ B) (q : At A) (i) :
    (q.push f).atom (f i) = q.atom i := by
  by_cases h : i ∈ Set.range q.emb
  · obtain ⟨i,rfl⟩ := h
    exact ((q.push f).atom_emb i).trans (q.atom_emb i).symm
  rw [q.atom_of_notMem h]
  apply atom_of_notMem
  rintro ⟨j,hj⟩; exact h ⟨j,f.injective hj⟩

theorem atom_push_of_notMem (f : A ↪ B) (q : At A) {i} (h : i ∉ Set.range f) :
    (q.push f).atom i = 0 :=
  atom_of_notMem _ (by rintro ⟨j,rfl⟩; exact h ⟨q.emb j,rfl⟩)

variable (c : Cfg) (q : At c.A) (d : ℝ)

/-- Appended vertex. -/
def vert : (q.add c d).Vert := ⟨.inr (), ()⟩

theorem rest_vert (v) : (q.face c d).rest.vert v = q.vert c d := rfl

theorem vert_notMem : q.vert c d ∉ Set.range (q.face c d).vert := by
  rintro ⟨v,h⟩
  exact Sum.inl_ne_inr (congrArg Sigma.fst h)

theorem ne_vert (v : c.Vert) : (q.face c d).vert v ≠ q.vert c d :=
  fun h => q.vert_notMem c d ⟨v,h⟩

def vertEquiv : c.Vert ⊕ Unit ≃ (q.add c d).Vert where
  toFun := Sum.elim (q.face c d).vert fun _ => q.vert c d
  invFun x := match x with
    | ⟨.inl i,v⟩ => .inl ⟨i,v⟩
    | ⟨.inr _,_⟩ => .inr ()
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

@[simp]
theorem vertEquiv_inl (v) : q.vertEquiv c d (.inl v) = (q.face c d).vert v := rfl

@[simp]
theorem vertEquiv_inr (u) : q.vertEquiv c d (.inr u) = q.vert c d := rfl

theorem addHom_vert {c c' : Cfg} (f : c.Hom c') (q : At c.A) (d : ℝ) :
    (q.addHom f d).vert (q.vert c d) = (q.push f.anc).vert c' d := rfl

theorem atom_vert (i) : (q.add c d).atom i (q.vert c d) = q.atom i := rfl

theorem Q_vert (i) : (q.add c d).Q i (q.vert c d) = q.col i () := (q.col_apply i ()).symm

theorem ordDiag_vert {d : ℝ} (hd : 0 < d) :
    (q.add c d).ordDiag (q.vert c d) = d :=
  q.s.pack_ordDiag hd (q.s.vert d)

theorem bg_vert (v) : (q.add c d).bg v (q.vert c d) = 0 := by
  obtain ⟨v,rfl⟩ := (q.vertEquiv c d).surjective v
  cases v with
  | inl v => exact (q.face c d).pack.bg_outside v (q.vert_notMem c d)
  | inr => exact (q.add c d).bg.diag _

theorem bg_vert' (v) : (q.add c d).bg (q.vert c d) v = 0 := by
  rw [← (q.add c d).bg.rev, bg_vert, star_zero]

theorem bg_vertEquiv :
    (q.add c d).bg.sub (q.vertEquiv c d) = c.bg.aug 0 := by
  apply C09.Edges.ext
  rintro (v|_) (w|_)
  · exact (q.face c d).pack.bg_vert v w
  · exact q.bg_vert c d _
  · change (q.add c d).bg (q.vert c d) _ = star 0
    rw [q.bg_vert', star_zero]
  · exact q.bg_vert c d _

theorem fullLen_vert {d : ℝ} (hd : 0 < d) (a : ℕ) :
    (q.add c d).fullLen a (q.vert c d) = a * d :=
  ((q.face c d).rest.fullLen_vert a (q.s.vert d)).trans (q.s.pack_fullLen hd a _)

/-- Extend an anchor column by zero to spread indices. -/
def _root_.OAI.NumberTheory.BSD.C10.Config.extendSpd (c : Cfg) (x : QCol c.A) : QCol c.Spd :=
  Matrix.fromRows x 0

/-- Extend anchor column to all axes, by zero. -/
def _root_.OAI.NumberTheory.BSD.C10.Config.extendAxis (c : Cfg) (x : QCol c.A) : QCol c.Axis :=
  Matrix.fromRows 0 (c.extendSpd x)

theorem mat_vert (i : c.Axis) :
    (q.add c d).mat ((q.face c d).axis i) (.inl (q.vert c d)) =
      c.extendAxis q.col i () := by
  rcases i with v | i
  · rw [Config.Hom.axis_inl, Config.mat_ll, ite_eq_right (q.ne_vert c d v)]
    rfl
  rcases i with i | i
  · rw [Config.Hom.axis_inr, Config.Hom.spd_inl, Config.mat_rl_anc, Q_vert]; rfl
  · rw [Config.Hom.axis_inr, Config.Hom.spd_inr, Config.mat_rl_aux]; rfl

theorem mat_vert' (i : c.Axis) :
    (q.add c d).mat (.inl (q.vert c d)) ((q.face c d).axis i) =
      star (c.extendAxis q.col i ()) := by
  rw [← QHerm.star_apply, mat_vert]

theorem mat_vert_vert {d : ℝ} (hd : 0 < d) :
    (q.add c d).mat (.inl (q.vert c d)) (.inl (q.vert c d)) = (d : ℍ) := by
  simp [q.ordDiag_vert c hd]

end OAI.NumberTheory.BSD.C10.Shot.At

namespace OAI.NumberTheory.BSD.C10.Shot

variable {A B C : Type}

theorem eval_place (s : Shot) [Fintype A] (e : s.supp ↪ A) (X : QHerm A) :
    X.eval (s.place e).col = (X.submatrix e).eval s.col := by
  rw [col_place]
  apply Quaternion.coe_injective
  rw [QHerm.coe_eval, QHerm.coe_eval, QHerm.submatrix_m, submatrix_eq_qpush]
  simp [Matrix.mul_assoc]

theorem At.eval_col (q : At A) [Fintype A] (X : QHerm A) :
    X.eval q.col = (X.submatrix q.emb).eval q.s.col :=
  q.s.eval_place q.emb X

theorem At.eval_push [Fintype A] [Fintype B] (e : A ↪ B) (q : At A) (X : QHerm B) :
    X.eval (q.push e).col = (X.submatrix e).eval q.col :=
  ((q.push e).eval_col X).trans (q.eval_col (X.submatrix e)).symm

theorem link_place (s : Shot) [Fintype A] (e : s.supp ↪ A) (f : B → A) (X : QHerm A) :
    (X.m * (s.place e).col).submatrix f id = X.off f e * s.col := by
  rw [col_place, QHerm.off, ← qpushH_mul, submatrix_eq_qpush]
  simp only [Matrix.mul_assoc]

theorem At.link_col (q : At A) [Fintype A] (f : B → A) (X : QHerm A) :
    (X.m * q.col).submatrix f id = X.off f q.emb * q.s.col :=
  q.s.link_place q.emb f X

theorem At.link_push [Fintype A] [Fintype B] (e : A ↪ B) (q : At A)
    (f : C → A) (X : QHerm B) :
    (X.m * (q.push e).col).submatrix (e ∘ f) id =
      ((X.submatrix e).m * q.col).submatrix f id :=
  ((q.push e).link_col (e ∘ f) X).trans (q.link_col f (X.submatrix e)).symm

/-- Constant unit shot. -/
@[implicit_reducible]
def unit : Shot := Shot.of (1 : QCol Unit)

@[simp] theorem unit_col : Shot.unit.col = (1 : QCol Unit) := rfl

theorem eval_unit [Fintype A] (X : QHerm A) (b : QCol A) (d : ℝ) :
    (X.aug b d).eval (Shot.unit.place .inr).col = d := by
  rw [eval_place, unit_col]
  apply Quaternion.coe_injective
  rw [QHerm.coe_eval, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem link_unit [Fintype A] (X : QHerm A) (b : QCol A) (d : ℝ) :
    ((X.aug b d).m * (Shot.unit.place .inr).col).submatrix Sum.inl id = b := by
  rw [link_place, unit_col, Matrix.mul_one]
  rfl

/-- Concatenate two shots. -/
@[implicit_reducible]
def sum (s t : Shot) : Shot :=
  ⟨s.supp.sum t.supp, Sum.elim s.atom t.atom⟩

theorem col_sum (s t : Shot) :
    (s.sum t).col = Matrix.fromRows s.col t.col := by
  ext (i|i) _ : 1 <;> rfl

theorem At.agree_push {D : Type} (e : A ↪ C) (f : B ↪ D)
    (q : At A) (q' : At (A ⊕ B)) (h : ∀ i, q'.atom (.inl i) = q.atom i) (i : C) :
    (q'.push (e.sumMap f)).atom (.inl i) = (q.push e).atom i := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact (q'.atom_push (e.sumMap f) (.inl j)).trans
      ((h j).trans (q.atom_push e j).symm)
  rw [atom_push_of_notMem e q hi, atom_push_of_notMem]
  rintro ⟨(j|j),h⟩
  · exact hi ⟨j,Sum.inl.inj h⟩
  · exact Sum.inr_ne_inl h

end OAI.NumberTheory.BSD.C10.Shot
