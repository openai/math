module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi

/-!
# Matrices acting on powers of Banach objects
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Vol.Ban

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}

/-- A finite power. -/
protected abbrev pow (W : Ban 𝕜 P) (m : Type) [Finite m] :=
  pi (fun _ : m => W)

variable {m n k : Type} [Finite m] [Finite n]

/-- Matrix as a morphism. -/
def matrixPi (A : Matrix m n (End W)) : W.pow n ⟶ W.pow m :=
  liftPi fun i => descPi (fun j => (A i j).coeHom)

@[reassoc] theorem matrixPi_π (A : Matrix m n (End W)) (i : m) :
    matrixPi A ≫ π _ i = descPi (fun j => (A i j).coeHom) := rfl

@[reassoc (attr := simp)] theorem ι_matrixPi_π (A : Matrix m n (End W)) (j : n) (i : m) :
    ι _ j ≫ matrixPi A ≫ π _ i = (A i j).coeHom := by
  simp [matrixPi_π]

@[reassoc] theorem ι_matrixPi (A : Matrix m n (End W)) (j : n) :
    ι _ j ≫ matrixPi A = liftPi (fun i => (A i j).coeHom) :=
  pi_ext (by simp)

theorem eq_matrixPi_iff (f : W.pow n ⟶ W.pow m) (A : Matrix m n (End W)) :
    f = matrixPi A ↔ ∀ i j, ι _ j ≫ f ≫ π _ i = (A i j).coeHom := by
  constructor
  · rintro rfl; simp
  · intro h
    exact pi_ext fun i => pi_ext' (by simp [h])

@[simp] theorem matrixPi_zero :
    matrixPi (0 : Matrix m n (End W)) = 0 :=
  ((eq_matrixPi_iff _ _).2 (by simp)).symm

@[simp] theorem matrixPi_add (A B : Matrix m n (End W)) :
    matrixPi (A + B) = matrixPi A + matrixPi B :=
  ((eq_matrixPi_iff _ _).2 (by simp)).symm

/-- Matrices identify additively with morphisms between powers. -/
def matrixPiEquiv : Matrix m n (End W) ≃+ (W.pow n ⟶ W.pow m) where
  toFun := matrixPi
  invFun f := Matrix.of fun i j => End.coeEnd (ι (fun _ => W) j ≫ f ≫ π _ i)
  left_inv _ := Matrix.ext (by simp)
  right_inv f := ((eq_matrixPi_iff _ _).2 (by simp)).symm
  map_add' := matrixPi_add

@[simp] theorem matrixPi_inj (A B : Matrix m n (End W)) :
    matrixPi A = matrixPi B ↔ A = B :=
  matrixPiEquiv.injective.eq_iff

@[simp] theorem matrixPi_neg (A : Matrix m n (End W)) :
    matrixPi (-A) = -matrixPi A :=
  map_neg matrixPiEquiv A

@[simp] theorem matrixPi_sub (A B : Matrix m n (End W)) :
    matrixPi (A - B) = matrixPi A - matrixPi B :=
  map_sub matrixPiEquiv A B

theorem matrixPi_sum {α : Type*} (s : Finset α) (A : α → Matrix m n (End W)) :
    matrixPi (∑ i ∈ s, A i) = ∑ i ∈ s, matrixPi (A i) :=
  map_sum matrixPiEquiv A s

theorem matrixPi_smul (r : 𝕜) (A : Matrix m n (End W)) :
    matrixPi (r • A) = r • matrixPi A :=
  ((eq_matrixPi_iff _ _).2 (by simp)).symm

@[simp] theorem matrixPi_one [DecidableEq m] :
    matrixPi (1 : Matrix m m (End W)) = 𝟙 _ := by
  symm
  apply (eq_matrixPi_iff _ _).mpr
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

theorem matrixPi_mul [Fintype k] (A : Matrix m k (End W)) (B : Matrix k n (End W)) :
    matrixPi (A * B) = matrixPi B ≫ matrixPi A := by
  symm
  rw [← Category.id_comp (matrixPi A), ← pi_total]
  apply (eq_matrixPi_iff _ _).mpr
  simp [Preadditive.sum_comp, Preadditive.comp_sum, Matrix.mul_apply]

theorem matrixPi_diagonal [DecidableEq m] (a : m → End W) :
    matrixPi (Matrix.diagonal a) = mapPi (fun i => (a i).coeHom) := by
  symm
  apply (eq_matrixPi_iff _ _).mpr
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

theorem matrixPi_apply [Fintype k] (A : Matrix m k (End W)) {U : P.C} (x : (W.pow k).obj U) (i : m) :
    (matrixPi A).hom x i = ∑ j, (A i j).coeHom.hom (x j) :=
  descPi_apply (X := fun _ => W) _ _

theorem matrixPi_real (A : Matrix m n (End W)) :
    (matrixPi A).real = matrixPi (W := W.real) (Matrix.of fun i j =>
      End.coeEnd (A i j).coeHom.real) := by
  rw [matrixPi, liftPi_real]
  simp_rw [descPi_real]
  rfl

section

variable (W) [Finite k]

/-- Coordinate restriction. -/
def select (f : n → m) : W.pow m ⟶ W.pow n := liftPi (fun i => π _ (f i))

@[reassoc (attr := simp)] theorem select_π (f : n → m) (i : n) :
    select W f ≫ π _ i = π _ (f i) := rfl

theorem select_comp (f : n → m) (g : k → n) :
    select W f ≫ select W g = select W (f ∘ g) := rfl

@[simp] theorem select_id :
    select W (id : m → m) = 𝟙 _ := rfl

/-- Summing coordinates on fibers. -/
def inject (f : n → m) : W.pow n ⟶ W.pow m := descPi (fun i => ι (fun _ => W) (f i))

@[reassoc (attr := simp)] theorem ι_inject (f : n → m) (i : n) :
    ι _ i ≫ inject W f = ι (fun _ => W) (f i) :=
  ι_descPi _ _

theorem inject_comp (f : n → m) (g : k → n) :
    inject W g ≫ inject W f = inject W (f ∘ g) :=
  pi_ext' (by simp)

@[simp] theorem inject_id :
    inject W (id : m → m) = 𝟙 _ :=
  pi_ext' (by simp)

@[reassoc] theorem ι_select_image {f : n → m} (hf : Function.Injective f) (i : n) :
    ι (fun _ => W) (f i) ≫ select W f = ι (fun _ => W) i := by
  apply pi_ext
  intro j
  by_cases h : i = j
  · subst j; simp
  · simp [h, hf.ne h]

@[reassoc] theorem ι_select_zero {f : n → m} {i : m} (hi : i ∉ Set.range f) :
    ι _ i ≫ select W f = 0 := by
  apply pi_ext
  intro j
  simp [show i ≠ f j from fun e => hi ⟨_, e.symm⟩]

@[reassoc] theorem inject_π_image {f : n → m} (hf : Function.Injective f) (i : n) :
    inject W f ≫ π _ (f i) = π _ i := by
  apply pi_ext'
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [h, hf.ne h]

@[reassoc] theorem inject_π_zero {f : n → m} {i : m} (hi : i ∉ Set.range f) :
    inject W f ≫ π _ i = 0 := by
  apply pi_ext'
  intro j
  simp [show f j ≠ i from fun e => hi ⟨_, e⟩]

@[reassoc] theorem inject_select {f : n → m} (hf : Function.Injective f) :
    inject W f ≫ select W f = 𝟙 _ :=
  pi_ext (by simp [inject_π_image W hf])

theorem select_apply (f : n → m) {U : P.C} (x : (W.pow m).obj U) (i : n) :
    (select W f).hom x i = x (f i) := rfl

theorem inject_apply_image {f : n → m} (hf : Function.Injective f) {U : P.C}
    (x : (W.pow n).obj U) (i : n) :
    (inject W f).hom x (f i) = x i :=
  congrArg (fun g => Hom.hom g x) (inject_π_image W hf i)

theorem inject_apply_zero {f : n → m} {U : P.C}
    (x : (W.pow n).obj U) {i : m} (hi : i ∉ Set.range f) :
    (inject W f).hom x i = 0 :=
  congrArg (fun g => Hom.hom g x) (inject_π_zero W hi)

theorem select_ball (f : n → m) {U : P.C} {x : (W.pow m).obj U} {r : ℝ}
    (hx : (W.pow m).ball r x) :
    (W.pow n).ball r ((select W f).hom x) := fun i => hx (f i)

theorem inject_ball {f : n → m} (hf : Function.Injective f) {U : P.C}
    {x : (W.pow n).obj U} {r : ℝ} (hx : (W.pow n).ball r x) :
    (W.pow m).ball r ((inject W f).hom x) := by
  rw [pi_ball]
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [inject_apply_image W hf]
    exact hx j
  · rw [inject_apply_zero W x hi]
    exact Probe.RAb.Part.zero _

@[simp] theorem ocost_select [P.Saturated] (f : n → m) :
    ocost (select W f) 0 = 0 := by simp [select]

theorem ocost_inject [P.Saturated] {f : n → m} (hf : Function.Injective f) :
    ocost (inject W f) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ => inject_ball W hf

variable {W}

theorem matrixPi_submatrix {l : Type} [Finite l] (A : Matrix m n (End W)) (f : k → m) (g : l → n) :
    matrixPi (A.submatrix f g) = inject W g ≫ matrixPi A ≫ select W f :=
  ((eq_matrixPi_iff _ _).mpr (by simp)).symm

theorem matrixPi_select (A : Matrix m n (End W)) (f : k → m) :
    matrixPi A ≫ select W f = matrixPi (A.submatrix f id) := by
  simp [matrixPi_submatrix]

theorem inject_matrixPi (A : Matrix m n (End W)) (g : k → n) :
    inject W g ≫ matrixPi A = matrixPi (A.submatrix id g) := by
  simp [matrixPi_submatrix]

end

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
