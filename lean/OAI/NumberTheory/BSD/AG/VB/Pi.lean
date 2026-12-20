module
public import OAI.NumberTheory.BSD.AG.VB.More
public import OAI.NumberTheory.BSD.AG.VB.Section
public import OAI.NumberTheory.BSD.AG.VB.Exact

/-!
# Finite products

`proj B i`, `single B i`, `Hom.pi`, `Hom.copi`, `piMap`, `piFiber B p`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y : Space} {A B C : ι → VB X} {E F : VB X} {p : Point X}

def piFiber (B : ι → VB X) (p : Point X) :
    (pi B).Fiber p ≃ₗ[p.R] (∀ i, (B i).Fiber p) :=
  LinearEquiv.piCurry p.R (fun i (_ : (B i).ι) => p.R)

theorem piFiber_apply (v : (pi B).Fiber p) (i : ι) (j : (B i).ι) :
    piFiber B p v i j = v ⟨i, j⟩ := rfl

theorem piFiber_symm_apply (v : ∀ i, (B i).Fiber p) (ij : (pi B).ι) :
    (piFiber B p).symm v ij = v ij.1 ij.2 := rfl

theorem blockDiagonal'_mulVec {R : Type*} [CommRing R] {m n : ι → Type}
    [∀ i, Fintype (n i)] (a : ∀ i, Matrix (m i) (n i) R) (v : Sigma n → R)
    (i : ι) (j : m i) :
    (Matrix.blockDiagonal' a *ᵥ v) ⟨i, j⟩ = (a i *ᵥ (fun k => v ⟨i, k⟩)) j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp
  · intro i' h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm]

theorem pi_regAt (s : (pi B).Raw) :
    (pi B).RegAt p s ↔ ∀ i, (B i).RegAt p (fun j => s ⟨i, j⟩) := by
  change (∀ ij, AG.RegAt p ((((piFrameAt B p)⁻¹).val *ᵥ s) ij)) ↔ _
  rw [piFrameAt_eq, Sigma.forall]
  simp only [piFrame, Units.inv_mk, blockDiagonal'_mulVec]
  rfl

def proj (B : ι → VB X) (i : ι) : pi B ⟶ᵥ B i :=
  Hom.ofAct (fun _ => ⟨⟨fun v j => v ⟨i, j⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun _ s h => (pi_regAt s).mp h i)

def Hom.pi (f : ∀ i, E ⟶ᵥ B i) : E ⟶ᵥ pi B :=
  Hom.ofAct (fun p => (piFiber B p).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => (f i).fiber p))
    (fun _ _ h => (pi_regAt _).mpr fun i => (f i).regAt h)

@[simp] theorem proj_pi (f : ∀ i, E ⟶ᵥ B i) (i : ι) :
    (proj B i).comp (Hom.pi f) = f i := rfl

@[simp] theorem pi_proj (B : ι → VB X) : Hom.pi (proj B) = (pi B).id := rfl

theorem Hom.pi_comp (f : ∀ i, E ⟶ᵥ B i) (g : F ⟶ᵥ E) :
    (pi f).comp g = pi (fun i => (f i).comp g) := rfl

theorem pi_ext {f g : E ⟶ᵥ pi B} (h : ∀ i, (proj B i).comp f = (proj B i).comp g) :
    f = g :=
  by
    have := congrArg Hom.pi (funext h)
    exact this

@[simp] theorem proj_fiber (v : (pi B).Fiber p) (i : ι) :
    (proj B i).fiber p v = piFiber B p v i := rfl

@[simp] theorem Hom.pi_fiber (f : ∀ i, E ⟶ᵥ B i) (v : E.Fiber p) :
    (pi f).fiber p v = (piFiber B p).symm (fun i => (f i).fiber p v) := rfl

def singleLin (B : ι → VB X) (i : ι) : (B i).RawLin (pi B) :=
  fun p => (piFiber B p).symm.toLinearMap ∘ₗ LinearMap.single p.R (fun i => (B i).Fiber p) i

def single (B : ι → VB X) (i : ι) : B i ⟶ᵥ pi B :=
  Hom.ofAct (singleLin B i) (by
    intro p s h
    apply (pi_regAt _).mpr
    intro j
    by_cases hij : j = i
    · subst j
      have he : (fun k => rawAct (singleLin B i) s ⟨i, k⟩) = s :=
        raw_ext fun q => Pi.single_eq_same (M := fun i => (B i).Fiber q) i (evalRaw q s)
      rw [he]
      exact h
    · have he : (fun k => rawAct (singleLin B i) s ⟨j, k⟩) = 0 :=
        raw_ext fun q => Pi.single_eq_of_ne (M := fun i => (B i).Fiber q) hij (evalRaw q s)
      rw [he]
      exact regAt_zero _ _)

@[simp] theorem single_fiber (i : ι) (v : (B i).Fiber p) :
    (single B i).fiber p v = (piFiber B p).symm (Pi.single i v) := rfl

@[simp] theorem proj_single (B : ι → VB X) (i : ι) :
    (proj B i).comp (single B i) = (B i).id :=
  Hom.ext fun _ => LinearMap.ext fun _ => by simp

@[simp] theorem proj_single_of_ne (B : ι → VB X) {i j : ι} (h : i ≠ j) :
    (proj B i).comp (single B j) = 0 :=
  Hom.ext fun _ => LinearMap.ext fun _ => by simp [h]

theorem sum_single_comp_proj (B : ι → VB X) :
    ∑ i, (single B i).comp (proj B i) = (pi B).id := by
  apply pi_ext
  intro i
  rw [Hom.comp_sum, Fintype.sum_eq_single i]
  · simp [← Hom.assoc]
  · intro j hj
    rw [← Hom.assoc, proj_single_of_ne _ hj.symm, Hom.zero_comp]

theorem copi_ext {f g : pi B ⟶ᵥ E} (h : ∀ i, f.comp (single B i) = g.comp (single B i)) :
    f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← sum_single_comp_proj]
  simp [← Hom.assoc, h]

namespace Hom

def copi (f : ∀ i, B i ⟶ᵥ E) : VB.pi B ⟶ᵥ E where
  fiber p := ∑ i, (f i).fiber p ∘ₗ (proj B i).fiber p
  regular := by
    let g := ∑ i, (f i).comp (proj B i)
    convert g.regular using 2
    funext p
    exact (sum_fiber (p := p) Finset.univ (fun i => (f i).comp (proj B i))).symm

theorem copi_eq (f : ∀ i, B i ⟶ᵥ E) :
    copi f = ∑ i, (f i).comp (proj B i) :=
  ext fun p => (sum_fiber (p := p) Finset.univ (fun i => (f i).comp (proj B i))).symm

theorem copi_fiber (f : ∀ i, B i ⟶ᵥ E) (v : (VB.pi B).Fiber p) :
    (copi f).fiber p v = ∑ i, (f i).fiber p (piFiber B p v i) :=
  LinearMap.sum_apply ..

@[simp] theorem copi_single (f : ∀ i, B i ⟶ᵥ E) (i : ι) :
    (copi f).comp (single B i) = f i := by
  rw [copi_eq, sum_comp, Fintype.sum_eq_single i]
  · simp [assoc]
  · intro j hj
    simp [assoc, hj]

theorem copi_pi (f : ∀ i, B i ⟶ᵥ E) (g : ∀ i, F ⟶ᵥ B i) :
    (copi f).comp (pi g) = ∑ i, (f i).comp (g i) := by
  simp [copi_eq, assoc]

theorem comp_copi (f : E ⟶ᵥ F) (g : ∀ i, B i ⟶ᵥ E) :
    f.comp (copi g) = copi (fun i => f.comp (g i)) := by
  simp [copi_eq, assoc]

end Hom

def piMap (f : ∀ i, A i ⟶ᵥ B i) : pi A ⟶ᵥ pi B :=
  Hom.pi fun i => (f i).comp (proj A i)

@[simp] theorem proj_piMap (f : ∀ i, A i ⟶ᵥ B i) (i : ι) :
    (proj B i).comp (piMap f) = (f i).comp (proj A i) := rfl

@[simp] theorem piMap_fiber (f : ∀ i, A i ⟶ᵥ B i) (v : (pi A).Fiber p) :
    (piMap f).fiber p v =
      (piFiber B p).symm (fun i => (f i).fiber p (piFiber A p v i)) := rfl

@[simp] theorem piMap_id (B : ι → VB X) :
    piMap (fun i => (B i).id) = (pi B).id := rfl

theorem piMap_comp (g : ∀ i, B i ⟶ᵥ C i) (f : ∀ i, A i ⟶ᵥ B i) :
    (piMap g).comp (piMap f) = piMap (fun i => (g i).comp (f i)) := rfl

@[simp] theorem piMap_single (f : ∀ i, A i ⟶ᵥ B i) (i : ι) :
    (piMap f).comp (single A i) = (single B i).comp (f i) := by
  apply pi_ext
  intro j
  rw [← Hom.assoc, proj_piMap, Hom.assoc, ← Hom.assoc (proj B j)]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

def Iso.pi (e : ∀ i, A i ≃ᵥ B i) : pi A ≃ᵥ pi B where
  hom := piMap fun i => (e i).hom
  inv := piMap fun i => (e i).inv
  inv_hom := by simp [piMap_comp]
  hom_inv := by simp [piMap_comp]

/-! ## Exactness -/

@[simp] theorem surj_proj (B : ι → VB X) (i : ι) : (proj B i).Surj :=
  Hom.surj_of_rightInverse _ (proj_single B i)

@[simp] theorem inj_single (B : ι → VB X) (i : ι) : (single B i).Inj :=
  Hom.inj_of_leftInverse _ (proj_single B i)

section
variable {f : ∀ i, A i ⟶ᵥ B i} {g : ∀ i, B i ⟶ᵥ C i}

theorem Hom.Inj.piMap (h : ∀ i, (f i).Inj) : (piMap f).Inj := by
  intro p x y he
  simp at he
  exact (piFiber A p).injective (funext fun i => h i p (congrFun he i))

theorem Hom.Surj.piMap (h : ∀ i, (f i).Surj) : (piMap f).Surj := by
  intro p y
  choose x hx using fun i => h i p (piFiber B p y i)
  exact ⟨(piFiber A p).symm x, by simp [hx]⟩

theorem Hom.Exact.piMap (h : ∀ i, (f i).Exact (g i)) :
    (piMap f).Exact (piMap g) := by
  intro p y
  constructor
  · intro hy
    simp at hy
    choose x hx using fun i => (h i p _).mp (congrFun hy i)
    exact ⟨(piFiber A p).symm x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    simp
    exact funext fun i => (h i p).apply_apply_eq_zero _

theorem SES.pi (h : ∀ i, SES (f i) (g i)) : SES (piMap f) (piMap g) :=
  ⟨.piMap (fun i => (h i).inj), .piMap (fun i => (h i).exact), .piMap (fun i => (h i).surj)⟩

end

/-! ## Sections -/

def piΓEquiv (B : ι → VB X) : (pi B).Γ ≃ₗ[O X] ∀ i, (B i).Γ where
  toFun s i := ⟨fun j => s.val ⟨i, j⟩, fun p => (pi_regAt _).mp (s.isSection p) i⟩
  invFun t := ⟨fun ij => (t ij.1).val ij.2, fun p => (pi_regAt _).mpr fun i => (t i).isSection p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem piΓEquiv_apply (s : (pi B).Γ) (i : ι) :
    piΓEquiv B s i = (proj B i).Γ s :=
  Subtype.ext (by rw [Hom.Γ_val]; rfl)

theorem piΓEquiv_symm_eval (s : ∀ i, (B i).Γ) :
    (pi B).eval p ((piΓEquiv B).symm s) =
      (piFiber B p).symm (fun i => (B i).eval p (s i)) := rfl

/-! ## Pullback (strict) -/

theorem proj_pull (B : ι → VB X) (i : ι) (k : AG.Hom Y X) :
    (proj B i).pull k = proj (fun j => (B j).pull k) i := rfl

theorem single_pull (B : ι → VB X) (i : ι) (k : AG.Hom Y X) :
    (single B i).pull k = single (fun j => (B j).pull k) i := rfl

theorem piMap_pull (f : ∀ i, A i ⟶ᵥ B i) (k : AG.Hom Y X) :
    (piMap f).pull k = piMap (fun i => (f i).pull k) := rfl

theorem Hom.pi_pull (f : ∀ i, E ⟶ᵥ B i) (k : AG.Hom Y X) :
    (pi f).pull k = pi (fun i => (f i).pull k) := rfl

theorem Hom.copi_pull (f : ∀ i, B i ⟶ᵥ E) (k : AG.Hom Y X) :
    (copi f).pull k = copi (fun i => (f i).pull k) := rfl

end OAI.NumberTheory.BSD.AG.VB
