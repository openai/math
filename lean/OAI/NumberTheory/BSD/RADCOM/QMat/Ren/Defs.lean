module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Renaming coordinates of finitary rectangular matrices

A function `f : ι → κ` acts by pushing basis vectors forward. We use finite
partial selector matrices to restrict to supports; there is no injectivity
requirement and coordinates that collide add.

See also `OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic` on injectivity and `OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs` for
Hermitian matrices.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

section SelectOn

/-- The partial coordinate-selection matrix along a map of axes, restricted
to a finite set of rows. -/
def selectOn (s : Finset ι) (f : ι → κ) : QMat ι κ :=
  (pick s).adj * select (fun i : s => f i)

variable {s : Finset ι}

@[simp] theorem rows_selectOn (s : Finset ι) (f : ι → κ) :
    (selectOn s f).Rows s :=
  (cols_pick s).adj.mul _

theorem cols_selectOn {f : ι → κ} {t : Finset κ} (h : Set.MapsTo f s t) :
    (selectOn s f).Cols t :=
  (cols_select (f := fun i : s => f i) (fun i => h i.prop)).mul _

@[simp] theorem unitRow_mul_selectOn {i} (hi : i ∈ s) (f : ι → κ) :
    unitRow i * selectOn s f = unitRow (f i) := by
  classical
  apply ext
  intro k j
  rw [unitRow_mul_apply, unitRow_apply]
  show selectOn s f (⟨i, hi⟩ : s) j = _
  rw [← pick_mul_apply, selectOn, ← mul_assoc, pick_mul_adj, one_mul, select_apply]
  simp [eq_comm]

theorem selectOn_mul_apply {i} (hi : i ∈ s) (f : ι → κ) (A : QMat κ γ) (j) :
    (selectOn s f * A) i j = A (f i) j := by
  rw [← unitRow_mul_apply _ _ () j, ← mul_assoc, unitRow_mul_selectOn hi, unitRow_mul_apply]

theorem selectOn_apply [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (i j) :
    selectOn s f i j = if i ∈ s ∧ f i = j then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [← unitRow_mul_apply _ _ () j, unitRow_mul_selectOn hi, unitRow_apply]
    simp [hi, eq_comm]
  · simp [hi, (rows_selectOn s f).eq_zero hi]

@[simp] theorem selectOn_id (s : Finset ι) : selectOn s id = diagId s :=
  adj_mul_pick s

@[simp] theorem selectOn_univ [Fintype ι] (f : ι → κ) :
    selectOn Finset.univ f = select f := by
  classical
  exact ext fun _ _ => by simp [selectOn_apply, select_apply]

theorem selectOn_mul {f : ι → κ} {t : Finset κ} (hf : Set.MapsTo f s t) (g : κ → γ) :
    selectOn s f * selectOn t g = selectOn s (g ∘ f) := by
  classical
  refine ext fun i j => ?_
  by_cases hi : i ∈ s
  · have hi' : f i ∈ t := hf hi
    rw [selectOn_mul_apply hi]
    simp [selectOn_apply, hi, hi']
  · rw [((rows_selectOn s f).mul _).eq_zero hi, (rows_selectOn ..).eq_zero hi]

theorem selectOn_congr {f g : ι → κ} (hf : Set.EqOn f g s) :
    selectOn s f = selectOn s g := by
  have : (fun i : s => f i) = (fun i : s => g i) := funext fun i => hf i.prop
  unfold selectOn
  rw [this]

private theorem mul_selectOn_eq {A : QMat γ ι} {t : Finset ι}
    (h : A.Cols s) (h' : A.Cols t) (f : ι → κ) :
    A * selectOn s f = A * selectOn t f := by
  classical
  refine ext fun i j => ?_
  rw [mul_apply, mul_apply]
  refine congrArg (fun z : ι → ℍ => ∑ᶠ k, z k) (funext fun k => ?_)
  by_cases hik : A i k = 0
  · simp [hik]
  · simp [selectOn_apply, h hik, h' hik]

end SelectOn

section OneSide

/-- Rename column coordinates. -/
def renR (A : QMat ι κ) (g : κ → γ) : QMat ι γ :=
  A * selectOn A.exists_cols.choose g

/-- Rename row coordinates. -/
def renL (A : QMat ι κ) (f : ι → γ) : QMat γ κ :=
  (A.adj.renR f).adj

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Cols.renR_eq (h : A.Cols t) (g : κ → γ) :
    A.renR g = A * selectOn t g :=
  mul_selectOn_eq A.exists_cols.choose_spec h g

theorem Rows.renL_eq (h : A.Rows s) (f : ι → γ) :
    A.renL f = (selectOn s f).adj * A := by
  rw [renL, h.adj.renR_eq, adj_mul, adj_adj]

theorem renR_eq_mul_select [Finite κ] (A : QMat ι κ) (g : κ → γ) :
    A.renR g = A * select g := by
  let := Fintype.ofFinite κ
  rw [(cols_univ A).renR_eq, selectOn_univ]

theorem renL_eq_adj_select_mul [Finite ι] (A : QMat ι κ) (f : ι → γ) :
    A.renL f = (select f).adj * A := by
  rw [renL, renR_eq_mul_select, adj_mul, adj_adj]

theorem Rows.renR (h : A.Rows s) (g : κ → γ) : (A.renR g).Rows s :=
  h.mul _

theorem Cols.renR_of_mapsTo (h : A.Cols t) {g : κ → γ} {t' : Finset γ}
    (hg : Set.MapsTo g t t') : (A.renR g).Cols t' := by
  rw [h.renR_eq]; exact (cols_selectOn hg).mul _

theorem Cols.renR [DecidableEq γ] (h : A.Cols t) (g : κ → γ) :
    (A.renR g).Cols (t.image g) :=
  h.renR_of_mapsTo fun _ => Finset.mem_image_of_mem _

theorem Cols.renL (h : A.Cols t) (f : ι → γ) : (A.renL f).Cols t :=
  (h.adj.renR f).adj

theorem Rows.renL_of_mapsTo (h : A.Rows s) {f : ι → γ} {s' : Finset γ}
    (hf : Set.MapsTo f s s') : (A.renL f).Rows s' :=
  (h.adj.renR_of_mapsTo hf).adj

theorem Rows.renL [DecidableEq γ] (h : A.Rows s) (f : ι → γ) :
    (A.renL f).Rows (s.image f) :=
  (h.adj.renR f).adj

theorem Cols.renR_congr (h : A.Cols t) {f g : κ → γ} (hf : Set.EqOn f g t) :
    A.renR f = A.renR g := by
  rw [h.renR_eq, h.renR_eq, selectOn_congr hf]

theorem Rows.renL_congr (h : A.Rows s) {f g : ι → γ} (hf : Set.EqOn f g s) :
    A.renL f = A.renL g :=
  congrArg QMat.adj (h.adj.renR_congr hf)

@[simp] theorem adj_renR (A : QMat ι κ) (g : κ → γ) :
    (A.renR g).adj = A.adj.renL g := by rw [renL, adj_adj]

@[simp] theorem adj_renL (A : QMat ι κ) (f : ι → γ) :
    (A.renL f).adj = A.adj.renR f := adj_adj _

@[simp] theorem renR_id (A : QMat ι κ) : A.renR id = A := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [h.renR_eq, selectOn_id, h.mul_diagId]

@[simp] theorem renL_id (A : QMat ι κ) : A.renL id = A := by
  rw [renL, renR_id, adj_adj]

@[simp] theorem renR_renR (A : QMat ι κ) (g : κ → γ) (g' : γ → δ) :
    (A.renR g).renR g' = A.renR (g' ∘ g) := by
  classical
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.renR g).renR_eq, h.renR_eq, h.renR_eq, mul_assoc, selectOn_mul]
  exact fun _ => Finset.mem_image_of_mem _

@[simp] theorem renL_renL (A : QMat ι κ) (f : ι → γ) (f' : γ → δ) :
    (A.renL f).renL f' = A.renL (f' ∘ f) := by
  simp only [renL, adj_adj, renR_renR]

theorem renR_mul (A : QMat ι κ) (B : QMat κ γ) (g : γ → δ) :
    (A * B).renR g = A * B.renR g := by
  obtain ⟨t, h⟩ := B.exists_cols
  rw [(h.mul A).renR_eq, h.renR_eq, mul_assoc]

theorem renL_mul (A : QMat ι κ) (B : QMat κ γ) (f : ι → δ) :
    (A * B).renL f = A.renL f * B := by
  simp only [renL, adj_mul, renR_mul, adj_adj]

theorem renR_renL_comm (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = (A.renR g).renL f := by
  obtain ⟨t, h⟩ := A.exists_cols
  rw [(h.renL f).renR_eq, h.renR_eq, renL_mul]

@[simp] theorem renR_unitRow (i : ι) (g : ι → κ) :
    (unitRow i).renR g = unitRow (g i) := by
  have hi := Finset.mem_singleton_self i
  rw [(cols_unitRow hi).renR_eq, unitRow_mul_selectOn hi]

@[simp] theorem renL_unitCol (i : ι) (f : ι → κ) :
    (unitCol i).renL f = unitCol (f i) := by
  rw [renL, adj_unitCol, renR_unitRow, adj_unitRow]

open Filter in
@[simp] theorem renR_add (A B : QMat ι κ) (g : κ → γ) :
    (A+B).renR g = A.renR g + B.renR g := by
  obtain ⟨t, hA, hB⟩ := (A.eventually_cols.and B.eventually_cols).exists
  rw [(hA.add hB).renR_eq, hA.renR_eq, hB.renR_eq, add_mul]

@[simp] theorem renL_add (A B : QMat ι κ) (f : ι → γ) :
    (A+B).renL f = A.renL f + B.renL f := by
  simp only [renL, adj_add, renR_add]

@[simp] theorem renR_smul (r : ℝ) (A : QMat ι κ) (g : κ → γ) :
    (r • A).renR g = r • A.renR g := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.smul r).renR_eq, h.renR_eq, smul_mul]

@[simp] theorem renL_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) :
    (r • A).renL f = r • A.renL f := by
  simp only [renL, adj_smul, renR_smul]

end OneSide

section Both

/-- Rename row and column coordinates. -/
def ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) : QMat γ δ :=
  (A.renL f).renR g

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem ren_eq (h : A.Rows s) (k : A.Cols t) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (selectOn s f).adj * A * selectOn t g := by
  rw [ren, (k.renL f).renR_eq, h.renL_eq]

theorem On.ren_eq {A : QMat ι ι} (h : A.On s) (f : ι → γ) :
    A.ren f f = (selectOn s f).adj * A * selectOn s f :=
  QMat.ren_eq h.1 h.2 f f

theorem ren_eq_select [Finite ι] [Finite κ] (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (select f).adj * A * select g := by
  rw [ren, renR_eq_mul_select, renL_eq_adj_select_mul]

theorem renR_renL (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = A.ren f g := rfl

theorem renL_renR (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renR g).renL f = A.ren f g :=
  (A.renR_renL_comm f g).symm

theorem Rows.ren [DecidableEq γ] (h : A.Rows s) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Rows (s.image f) :=
  (h.renL f).renR g

theorem Cols.ren [DecidableEq δ] (h : A.Cols t) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Cols (t.image g) :=
  (h.renL f).renR g

theorem On.ren {A : QMat ι ι} [DecidableEq γ] (h : A.On s) (f : ι → γ) :
    (A.ren f f).On (s.image f) :=
  ⟨h.1.ren f f, h.2.ren f f⟩

theorem ren_congr (h : A.Rows s) (k : A.Cols t) {f f' : ι → γ} {g g' : κ → δ}
    (hf : Set.EqOn f f' s) (hg : Set.EqOn g g' t) : A.ren f g = A.ren f' g' := by
  rw [ren_eq h k, ren_eq h k, selectOn_congr hf, selectOn_congr hg]

theorem On.ren_congr {A : QMat ι ι} (h : A.On s) {f f' : ι → γ}
    (hf : Set.EqOn f f' s) : A.ren f f = A.ren f' f' :=
  QMat.ren_congr h.1 h.2 hf hf

@[simp] theorem adj_ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).adj = A.adj.ren g f := by
  rw [ren, adj_renR, adj_renL, renL_renR]

theorem ren_id_left (A : QMat ι κ) (g : κ → γ) :
    A.ren id g = A.renR g := by rw [ren, renL_id]

theorem ren_id_right (A : QMat ι κ) (f : ι → γ) :
    A.ren f id = A.renL f := by rw [ren, renR_id]

@[simp] theorem ren_id (A : QMat ι κ) : A.ren id id = A := by simp [ren]

@[simp] theorem ren_ren {ε ζ : Type} (A : QMat ι κ) (f : ι → γ) (g : κ → δ)
    (f' : γ → ε) (g' : δ → ζ) :
    (A.ren f g).ren f' g' = A.ren (f' ∘ f) (g' ∘ g) := by
  unfold ren
  rw [← renR_renL_comm, renL_renL, renR_renR]

theorem ren_mul {ε : Type} (A : QMat ι κ) (B : QMat κ γ)
    (f : ι → δ) (g : γ → ε) :
    (A * B).ren f g = A.renL f * B.renR g := by rw [ren, renL_mul, renR_mul]

@[simp] theorem ren_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) (g : κ → δ) :
    (single i j q).ren f g = single (f i) (g j) q := by
  simp only [single_eq, ren_mul, renL_mul, renL_unitCol, renR_unitRow]

@[simp] theorem ren_add (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A+B).ren f g = A.ren f g + B.ren f g := by simp [ren]

@[simp] theorem ren_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (r • A).ren f g = r • A.ren f g := by simp [ren]

end Both

def renRLinear (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat ι δ where
  toFun A := A.renR g
  map_add' _ _ := renR_add ..
  map_smul' _ _ := renR_smul ..

@[simp] theorem renRLinear_apply (g : κ → δ) (A : QMat ι κ) :
    renRLinear g A = A.renR g := rfl

@[simp] theorem renR_zero (g : κ → δ) :
    (0 : QMat ι κ).renR g = 0 :=
  map_zero (renRLinear (ι := ι) g)

@[simp] theorem renR_neg (A : QMat ι κ) (g : κ → δ) :
    (-A).renR g = - A.renR g :=
  map_neg (renRLinear g) A

@[simp] theorem renR_sub (A B : QMat ι κ) (g : κ → δ) :
    (A-B).renR g = A.renR g - B.renR g :=
  map_sub (renRLinear g) A B

@[simp] theorem renR_rat_smul (q : ℚ) (A : QMat ι κ) (g : κ → δ) :
    (q • A).renR g = q • A.renR g :=
  map_rat_smul (renRLinear g) q A

@[simp] theorem renR_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (g : κ → δ) :
    (∑ i ∈ s, A i).renR g = ∑ i ∈ s, (A i).renR g :=
  map_sum (renRLinear g) A s

def renLLinear (f : ι → γ) : QMat ι κ →ₗ[ℝ] QMat γ κ where
  toFun A := A.renL f
  map_add' _ _ := renL_add ..
  map_smul' _ _ := renL_smul ..

@[simp] theorem renLLinear_apply (f : ι → γ) (A : QMat ι κ) :
    renLLinear f A = A.renL f := rfl

@[simp] theorem renL_zero (f : ι → γ) :
    (0 : QMat ι κ).renL f = 0 :=
  map_zero (renLLinear (κ := κ) f)

@[simp] theorem renL_neg (A : QMat ι κ) (f : ι → γ) :
    (-A).renL f = - A.renL f :=
  map_neg (renLLinear f) A

@[simp] theorem renL_sub (A B : QMat ι κ) (f : ι → γ) :
    (A-B).renL f = A.renL f - B.renL f :=
  map_sub (renLLinear f) A B

@[simp] theorem renL_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) :
    (q • A).renL f = q • A.renL f :=
  map_rat_smul (renLLinear f) q A

@[simp] theorem renL_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) :
    (∑ i ∈ s, A i).renL f = ∑ i ∈ s, (A i).renL f :=
  map_sum (renLLinear f) A s

def renLinear (f : ι → γ) (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat γ δ where
  toFun A := A.ren f g
  map_add' _ _ := ren_add ..
  map_smul' _ _ := ren_smul ..

@[simp] theorem renLinear_apply (f : ι → γ) (g : κ → δ) (A : QMat ι κ) :
    renLinear f g A = A.ren f g := rfl

@[simp] theorem ren_zero (f : ι → γ) (g : κ → δ) :
    (0 : QMat ι κ).ren f g = 0 :=
  map_zero (renLinear f g)

@[simp] theorem ren_neg (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (-A).ren f g = - A.ren f g :=
  map_neg (renLinear f g) A

@[simp] theorem ren_sub (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A-B).ren f g = A.ren f g - B.ren f g :=
  map_sub (renLinear f g) A B

@[simp] theorem ren_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (q • A).ren f g = q • A.ren f g :=
  map_rat_smul (renLinear f g) q A

@[simp] theorem ren_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) (g : κ → δ) :
    (∑ i ∈ s, A i).ren f g = ∑ i ∈ s, (A i).ren f g :=
  map_sum (renLinear f g) A s

end OAI.NumberTheory.BSD.RADCOM.QMat
