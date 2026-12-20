module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Placing finitely many axes in the common AG marker coordinates

A placement `p : MarkPlace ι` assigns distinct marker axes to a set of
formal axes. This converts rational width labels on `ι` (symmetric matrices)
to Width (finite-support complex matrices). A uniform placement uses
only divided axes, all of one color; then every rational width becomes
a GoodWidth, and a GoodWidth supported on p's image comes from a
rational width iff its entries are real.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

structure MarkPlace (ι : Type) where
  emb : ι ↪ Axis

namespace MarkPlace

variable {ι κ σ : Type} {c : Color}

instance : CoeFun (MarkPlace ι) (fun _ => ι → Axis) := ⟨fun p => p.emb⟩
theorem injective (p : MarkPlace ι) : Function.Injective p := p.emb.injective

@[ext] theorem ext {p q : MarkPlace ι} (h : ∀ i, p i = q i) : p = q := by
  cases p; cases q; exact congrArg _ (Function.Embedding.ext h)

def ofScope (I : Scope) : MarkPlace I :=
  ⟨Function.Embedding.subtype _⟩

@[simp] theorem ofScope_apply (I : Scope) (i : I) : ofScope I i = i := rfl

def comp (p : MarkPlace ι) (e : κ ↪ ι) : MarkPlace κ :=
  ⟨e.trans p.emb⟩

@[simp] theorem comp_apply (p : MarkPlace ι) (e : κ ↪ ι) (j : κ) :
    p.comp e j = p (e j) := rfl

variable [Finite ι] [Finite κ] [Finite σ] (p : MarkPlace ι) (q : MarkPlace κ)

/-- The finite set of axes used by a placement. -/
def scope : Scope := (Set.finite_range p).toFinset

theorem mem_scope {x : Axis} : x ∈ p.scope ↔ ∃ i, p i = x := by
  simp [scope]

@[simp] theorem mem_scope_apply (i : ι) : p i ∈ p.scope :=
  p.mem_scope.mpr ⟨i,rfl⟩

@[simp] theorem scope_ofScope (I : Scope) : (ofScope I).scope = I :=
  Finset.ext fun _ => by simp [mem_scope]

theorem scope_comp_subset (e : κ ↪ ι) : (p.comp e).scope ⊆ p.scope := by
  intro x hx
  obtain ⟨j,rfl⟩ := (p.comp e).mem_scope.mp hx
  simp

def eScope : ι ≃ p.scope :=
  Equiv.ofBijective (fun i => ⟨p i, p.mem_scope_apply i⟩)
    ⟨fun _ _ h => p.injective (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
      exact ⟨i,rfl⟩⟩

@[simp] theorem eScope_apply (i : ι) : (p.eScope i : Axis) = p i := rfl

def Uniform (c : Color) : Prop := BSD.Uniform p.scope c

variable {p q} in
theorem Uniform.comp (hp : p.Uniform c) (e : κ ↪ ι) : (p.comp e).Uniform c :=
  BSD.Uniform.mono hp (p.scope_comp_subset e)

theorem ext_on {A B : Width}
    (ha : A.On p.scope q.scope) (hb : B.On p.scope q.scope)
    (h : ∀ i j, A (p i) (q j) = B (p i) (q j)) : A = B := by
  apply ha.ext_slice hb
  ext i j : 2
  obtain ⟨i,rfl⟩ := p.eScope.surjective i
  obtain ⟨j,rfl⟩ := q.eScope.surjective j
  exact h i j

/-- Place a rational matrix. -/
def mat (m : Matrix ι κ ℚ) : Width :=
  FMat.pad (Matrix.of fun (i : p.scope) (j : q.scope) =>
    (m (p.eScope.symm i) (q.eScope.symm j) : ℂ))

@[simp] theorem on_mat (m : Matrix ι κ ℚ) : (p.mat q m).On p.scope q.scope :=
  FMat.On.pad

@[simp] theorem mat_apply (m : Matrix ι κ ℚ) (i : ι) (j : κ) :
    p.mat q m (p i) (q j) = m i j := by
  rw [mat, FMat.pad_apply, dite_eq_left (p.mem_scope_apply i), dite_eq_left (q.mem_scope_apply j)]
  change (m (p.eScope.symm (p.eScope i)) (q.eScope.symm (q.eScope j)) : ℂ) = _
  simp

def matLin : Matrix ι κ ℚ →ₗ[ℚ] Width where
  toFun := p.mat q
  map_add' m m' := p.ext_on q (by simp) ((p.on_mat ..).add (p.on_mat ..))
    (fun _ _ => by simp)
  map_smul' r m := p.ext_on q (by simp) ((p.on_mat ..).smul _)
    (fun _ _ => by simp [Algebra.smul_def])

/-- Place a rational width. -/
def put (A : Herm ι ℚ) : Width := p.mat p A.mat

@[simp] theorem in_put (A : Herm ι ℚ) : (p.put A).In p.scope := p.on_mat ..

@[simp] theorem put_apply (A : Herm ι ℚ) (i j : ι) :
    p.put A (p i) (p j) = A i j :=
  p.mat_apply ..

theorem put_injective : Function.Injective p.put := by
  intro A B h
  ext i j
  have := congrArg (fun W => W (p i) (p j)) h
  simpa using this

def putLin : Herm ι ℚ →ₗ[ℚ] Width := p.matLin p ∘ₗ Herm.matLin ℚ

theorem exists_get : ∃ f : Width →ₗ[ℚ] Herm ι ℚ, f ∘ₗ p.putLin = LinearMap.id :=
  p.putLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr p.put_injective)

def getLin : Width →ₗ[ℚ] Herm ι ℚ := p.exists_get.choose

/-- Inverse on put widths; arbitrary linear extension. -/
def get (W : Width) : Herm ι ℚ := p.getLin W

@[simp] theorem get_put (A : Herm ι ℚ) : p.get (p.put A) = A :=
  DFunLike.congr_fun p.exists_get.choose_spec A

theorem put_get {W : Width} (hw : GoodWidth W)
    (hr : RealMatrix W) (hi : W.In p.scope) : p.put (p.get W) = W := by
  suffices ∃ A, W = p.put A by
    obtain ⟨A, rfl⟩ := this
    simp
  have (i j : ι) : ∃ r : ℚ, W (p i) (p j) = r :=
    real_mem_QI (hw.rat ..) (hr ..)
  choose m hm using this
  have mm : Matrix.IsHermitian (.of m) := by
    ext i j
    have h : star (W (p j) (p i)) = W (p i) (p j) :=
      congrArg (fun x : Width => x (p i) (p j)) hw.herm
    simpa [hm] using h
  refine ⟨⟨_, mm⟩, p.ext_on p hi (p.in_put _) ?_⟩
  intro i j
  rw [put_apply]
  exact hm ..

/-- Place a rational vector. -/
def row (v : ι → ℚ) : MarkRow :=
  .ofSupportFinite (Function.extend p (fun i => (v i : ℂ)) 0) (by
    apply (Set.finite_range p).subset
    intro x hx
    by_contra h
    exact hx (Function.extend_apply' _ (fun _ => 0) x h))

@[simp] theorem row_apply (v : ι → ℚ) (i : ι) : p.row v (p i) = v i :=
  p.injective.extend_apply (fun i => (v i : ℂ)) (fun _ => 0) i

theorem row_out (v : ι → ℚ) {x : Axis} (hx : x ∉ p.scope) : p.row v x = 0 :=
  Function.extend_apply' (fun i => (v i : ℂ)) (fun _ => 0) x (mt p.mem_scope.mpr hx)

@[simp] theorem support_row (v : ι → ℚ) : (p.row v).support ⊆ p.scope := by
  intro x hx
  by_contra h
  exact Finsupp.mem_support_iff.mp hx (p.row_out _ h)

theorem row_ext {a b : MarkRow} (ha : a.support ⊆ p.scope) (hb : b.support ⊆ p.scope)
    (h : ∀ i, a (p i) = b (p i)) : a = b := by
  ext x : 1
  by_cases hx : x ∈ p.scope
  · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
    exact h i
  · rw [Finsupp.notMem_support_iff.mp (show x ∉ a.support from fun h => hx (ha h)),
        Finsupp.notMem_support_iff.mp (show x ∉ b.support from fun h => hx (hb h))]

theorem eq_row {a : MarkRow} (ha : a.support ⊆ p.scope) (v : ι → ℚ)
    (h : ∀ i, a (p i) = v i) : a = p.row v :=
  p.row_ext ha (p.support_row _) (by simp [h])

def rowLin : (ι → ℚ) →ₗ[ℚ] MarkRow where
  toFun := p.row
  map_add' v v' := by
    ext x : 1
    by_cases hx : x ∈ p.scope
    · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
      simp
    · simp [p.row_out _ hx]
  map_smul' r v := by
    ext x : 1
    by_cases hx : x ∈ p.scope
    · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
      simp [Algebra.smul_def]
    · simp [p.row_out _ hx]

/-! ### Linearity -/

@[simp] theorem putLin_apply (x : Herm ι ℚ) : p.putLin x = p.put x := rfl

@[simp] theorem put_zero : p.put 0 = 0 :=
  map_zero p.putLin

@[simp] theorem put_neg (x : Herm ι ℚ) : p.put (-x) = -p.put x :=
  map_neg p.putLin _

@[simp] theorem put_add (x y : Herm ι ℚ) : p.put (x+y) = p.put x + p.put y :=
  map_add p.putLin _ _

@[simp] theorem put_sub (x y : Herm ι ℚ) : p.put (x-y) = p.put x - p.put y :=
  map_sub p.putLin _ _

@[simp] theorem put_smul (r : ℚ) (x : Herm ι ℚ) : p.put (r • x) = r • p.put x :=
  map_smul p.putLin _ _

@[simp] theorem matLin_apply (x : Matrix ι κ ℚ) : p.matLin q x = p.mat q x := rfl

@[simp] theorem mat_zero : p.mat q 0 = 0 :=
  map_zero (p.matLin q)

@[simp] theorem mat_neg (x : Matrix ι κ ℚ) : p.mat q (-x) = -p.mat q x :=
  map_neg (p.matLin q) _

@[simp] theorem mat_add (x y : Matrix ι κ ℚ) : p.mat q (x+y) = p.mat q x + p.mat q y :=
  map_add (p.matLin q) _ _

@[simp] theorem mat_sub (x y : Matrix ι κ ℚ) : p.mat q (x-y) = p.mat q x - p.mat q y :=
  map_sub (p.matLin q) _ _

@[simp] theorem mat_smul (r : ℚ) (x : Matrix ι κ ℚ) : p.mat q (r • x) = r • p.mat q x :=
  map_smul (p.matLin q) _ _

@[simp] theorem rowLin_apply (x : ι → ℚ) : p.rowLin x = p.row x := rfl

@[simp] theorem row_zero : p.row 0 = 0 :=
  map_zero p.rowLin

@[simp] theorem row_neg (x : ι → ℚ) : p.row (-x) = -p.row x :=
  map_neg p.rowLin _

@[simp] theorem row_add (x y : ι → ℚ) : p.row (x+y) = p.row x + p.row y :=
  map_add p.rowLin _ _

@[simp] theorem row_sub (x y : ι → ℚ) : p.row (x-y) = p.row x - p.row y :=
  map_sub p.rowLin _ _

@[simp] theorem row_smul (r : ℚ) (x : ι → ℚ) : p.row (r • x) = r • p.row x :=
  map_smul p.rowLin _ _

@[simp] theorem getLin_apply (x : Width) : p.getLin x = p.get x := rfl

@[simp] theorem get_zero : p.get 0 = 0 :=
  map_zero p.getLin

@[simp] theorem get_neg (x : Width) : p.get (-x) = -p.get x :=
  map_neg p.getLin _

@[simp] theorem get_add (x y : Width) : p.get (x+y) = p.get x + p.get y :=
  map_add p.getLin _ _

@[simp] theorem get_sub (x y : Width) : p.get (x-y) = p.get x - p.get y :=
  map_sub p.getLin _ _

@[simp] theorem get_smul (r : ℚ) (x : Width) : p.get (r • x) = r • p.get x :=
  map_smul p.getLin _ _

/-! ### Matrix operations -/

open scoped Matrix

theorem sum_scope {ι : Type} [Fintype ι] (p : MarkPlace ι) {G : Type*} [AddCommMonoid G] (f : Axis → G) :
    ∑ i ∈ p.scope, f i = ∑ i, f (p i) := by
  rw [← Finset.sum_attach]
  exact (p.eScope.sum_comp (fun i => f i)).symm

theorem mat_mul {κ : Type} [Fintype κ] (q : MarkPlace κ) (r : MarkPlace σ)
    (a : Matrix ι κ ℚ) (b : Matrix κ σ ℚ) :
    p.mat r (a * b) = p.mat q a * q.mat r b := by
  refine p.ext_on r (p.on_mat ..) ((p.on_mat ..).mul (q.on_mat ..)) ?_
  intro i j
  rw [(p.on_mat ..).2.mul_apply, q.sum_scope]
  simp [Matrix.mul_apply]

@[simp] theorem star_mat (m : Matrix ι κ ℚ) :
    star (p.mat q m) = q.mat p mᵀ :=
  q.ext_on p (p.on_mat ..).adj (q.on_mat ..) (by simp)

@[simp] theorem star_put (A : Herm ι ℚ) : star (p.put A) = p.put A := by
  simp [put]

theorem mat_one [DecidableEq ι] : p.mat p 1 = projW p.scope := by
  refine p.ext_on p (p.on_mat ..) FMat.In.proj ?_
  simp [projW, FMat.proj_apply, p.injective.eq_iff, Matrix.one_apply]
  intro i j; split <;> simp

theorem put_one : p.put 1 = projW p.scope := by
  classical
  simp [put, mat_one]

theorem pullW_mat (m : Matrix ι κ ℚ) (A : Herm ι ℚ) :
    pullW (p.mat q m) (p.put A) = q.put (A.push mᵀ) := by
  let := Fintype.ofFinite ι
  rw [pullW, put, put, star_mat, ← mat_mul, ← mat_mul, Herm.mat_push]
  simp

theorem put_outer (v : ι → ℚ) :
    p.put (Herm.outer v) = FMat.outer (p.row v) :=
  p.ext_on p (p.in_put _) (FMat.In.outer (p.support_row _))
    (fun i j => by simp [Matrix.vecMulVec])

theorem vecMul_mat {ι : Type} [Fintype ι] (p : MarkPlace ι) (q : MarkPlace κ) (m : Matrix ι κ ℚ) (v : ι → ℚ) :
    FMat.vecMul (p.row v) (p.mat q m) = q.row (v ᵥ* m) := by
  have h := p.on_mat q m
  apply q.eq_row
  · intro x hx
    contrapose! hx
    rw [Finsupp.notMem_support_iff, h.1.vecMul_apply]
    simp [h.2 hx]
  · intro j
    rw [h.1.vecMul_apply, p.sum_scope]
    simp [Matrix.vecMul, dotProduct]

/-! ### Validity -/

theorem all_mat (m : Matrix ι κ ℚ) {P : Axis → Axis → ℂ → Prop}
    (h0 : ∀ i j, P i j 0)
    (h : ∀ i j, P (p i) (q j) (m i j)) : ∀ i j, P i j (p.mat q m i j) := by
  intro x y
  by_cases hx : x ∈ p.scope
  · by_cases hy : y ∈ q.scope
    · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
      obtain ⟨j,rfl⟩ := q.mem_scope.mp hy
      rw [mat_apply]
      exact h i j
    · rw [(p.on_mat q m).2 hy]
      exact h0 _ _
  · rw [(p.on_mat q m).1 hx]
    exact h0 _ _

theorem real_mat (m : Matrix ι κ ℚ) : RealMatrix (p.mat q m) :=
  p.all_mat q m (P := fun _ _ z => z.im = 0) (by simp) (by simp)

theorem real_put (A : Herm ι ℚ) : RealMatrix (p.put A) :=
  p.real_mat p A.mat

theorem all_row (v : ι → ℚ) {P : Axis → ℂ → Prop} (h0 : ∀ i, P i 0)
    (h : ∀ i, P (p i) (v i)) : ∀ i, P i (p.row v i) := by
  intro x
  by_cases hx : x ∈ p.scope
  · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
    rw [row_apply]
    exact h i
  · rw [p.row_out _ hx]
    exact h0 x

namespace Uniform
variable {p q} (hp : p.Uniform c)
include hp

theorem color (i : ι) : (p i).color = c := hp.1 (p.mem_scope_apply i)

theorem div (i : ι) : (p i).div = true := hp.2 (p.mem_scope_apply i)

theorem notMem_scope {x : Axis} (hx : x.div = false) : x ∉ p.scope := by
  intro h
  rw [hp.2 h] at hx
  contradiction

theorem ratBlock_mat (hq : q.Uniform c) (m : Matrix ι κ ℚ) : RatBlock (p.mat q m) where
  cross := p.all_mat q m (P := fun i j z => i.color ≠ j.color → z = 0)
    (by simp) (by simp [hp.color, hq.color])
  real _ _ _ := p.real_mat ..
  rat := p.all_mat q m (P := fun _ _ z => z ∈ QI) (by simp) (by simp)

theorem goodSubst_mat (hq : q.Uniform c) (m : Matrix ι κ ℚ) : GoodSubst (p.mat q m) where
  toRatBlock := hp.ratBlock_mat hq m
  int _ _ e := by rw [(p.on_mat ..).2 (hq.notMem_scope e)]; exact ZI.zero_mem
  lower _ _ _ e := (p.on_mat ..).2 (hq.notMem_scope e)
  ordinary _ _ _ e _ h := (h ((p.on_mat ..).2 (hq.notMem_scope e))).elim

theorem goodWidth_put (A : Herm ι ℚ) : GoodWidth (p.put A) where
  toBlock := (hp.ratBlock_mat hp A.mat).toBlock
  herm := p.star_put A
  rat := (hp.ratBlock_mat hp A.mat).rat
  ordinary _ _ e _ := (p.in_put _).1 (hp.notMem_scope e)
  even _ e := by rw [(p.in_put _).1 (hp.notMem_scope e), zero_div]; exact ZI.zero_mem

theorem goodRow_row (v : ι → ℚ) : GoodRow c (p.row v) where
  cross := p.all_row v (P := fun i z => i.color ≠ c → z = 0) (by simp) (by simp [hp.color])
  real _ := p.all_row v (P := fun _ z => z.im = 0) (by simp) (by simp)
  rat := p.all_row v (P := fun _ z => z ∈ QI) (by simp) (by simp)
  divided _ e := p.row_out _ (hp.notMem_scope e)

end Uniform

variable (ι c)

theorem exists_uniform : ∃ p : MarkPlace ι, p.Uniform c := by
  let f : ι ↪ ℝ := (Finite.exists_equiv_fin ι).choose_spec.some.toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding ℝ))
  let p : MarkPlace ι := ⟨⟨fun i => ⟨c, true, f i⟩,
    fun _ _ h => f.injective (congrArg Axis.tag h)⟩⟩
  refine ⟨p, ?_, ?_⟩ <;> intro x hx <;> obtain ⟨i,rfl⟩ := p.mem_scope.mp hx <;> rfl

/-- Fixed uniform placement per color. -/
def std : MarkPlace ι := (exists_uniform ι c).choose

theorem uniform_std : (std ι c).Uniform c :=
  (exists_uniform ι c).choose_spec

variable {ι c}

/-! ### Restricting the placement (padding) -/

theorem put_pad (e : κ ↪ ι) (A : Herm κ ℚ) :
    p.put (A.pad e) = (p.comp e).put A := by
  have out {i : ι} (hi : i ∉ Set.range e) : p i ∉ (p.comp e).scope := by
    intro h
    obtain ⟨j,hj⟩ := (p.comp e).mem_scope.mp h
    exact hi ⟨j,p.injective hj⟩
  have h := (p.comp e).in_put A
  refine p.ext_on p (p.in_put _) (h.mono (p.scope_comp_subset e)) ?_
  intro i j
  rw [put_apply]
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hi; obtain ⟨j,rfl⟩ := hj
      rw [Herm.pad_in]
      exact ((p.comp e).put_apply ..).symm
    · rw [h.2 (out hj), Herm.pad_out_right _ _ _ hj, Rat.cast_zero]
  · rw [h.1 (out hi), Herm.pad_out_left _ _ hi, Rat.cast_zero]

theorem get_comp (e : κ ↪ ι) {W : Width} (hw : GoodWidth W)
    (hr : RealMatrix W) (hi : W.In (p.comp e).scope) :
    ((p.comp e).get W).pad e = p.get W := by
  nth_rw 2 [← (p.comp e).put_get hw hr hi]
  rw [← put_pad, get_put]

end MarkPlace
end OAI.NumberTheory.BSD
