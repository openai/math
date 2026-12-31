module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# State on the three-torus (Rf2)

The state on spatial increments of the split Cartan fields:
tractor I, spatial connection U, spatial b, spatial a. Augment with
an auxiliary vector potential and its momentum (= spatial current).
Weight I, U and potential by an order-one elliptic spatial multiplier.
Thus lower fields are order −1.

* `LoSp`, `HiSp` for the weighted and remaining slots
* `State := LoSp × HiSp`, with grouping `gather`, `splitSp`;
  `I` the coordinate index
* `ell` the weight, `weigh` the state weighting
* `pack` load state from unweighted real fields on space
* `load` initial packing convention (increments)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! Shortcut for instance search, for use with `FastInstances.Normed`. -/

namespace FastFD
variable (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (ι κ : Type) [Fintype ι] [Fintype κ]

scoped instance (priority := 2000) : FiniteDimensional ℝ (E × G) := by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ (ι → E) := by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ (Matrix ι κ E) := by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ ℝ := by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ ℂ := by infer_instance

end FastFD

open scoped FastFD

/-!
## State components and symbol matrices

Simple choice of coordinates in each fixed finite-dimensional real normed
space `X`: take an arbitrary basis. No formula in coordinates is needed.
We use this for both state and slots in Rf.

* `Idx X` the index type
* `coords` the real basis isomorphism
* `CV X` complex coordinate vector space
* `enc`, `dec`: real inclusion and extraction from `CV X`
* `MatC X Y` complex matrix space (domain first)
* `mtx` prolongation of a real linear map; `mtxR` its real matrix
-/

section Coordinates

variable {ι X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Lin (f : X → Y) := IsLinearMap ℝ f

theorem Lin.comp {g : Y → Z} {f : X → Y} (hg : Lin g) (hf : Lin f) :
    Lin (fun x => g (f x)) := ((hg.mk' g).comp (hf.mk' f)).isLinear

variable (X Y)

def Idx := Fin (Module.finrank ℝ X)
instance : Fintype (Idx X) := inferInstanceAs (Fintype (Fin _))
instance : DecidableEq (Idx X) := inferInstanceAs (DecidableEq (Fin _))

abbrev CV := Idx X → ℂ
abbrev MatC := Matrix (Idx Y) (Idx X) ℂ

variable {X Y} [FiniteDimensional ℝ X]

def coords : X ≃L[ℝ] (Idx X → ℝ) :=
  (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv

def baseV (i : Idx X) : X := coords.symm (Pi.single i 1)

theorem coords_baseV (i : Idx X) : coords (baseV i) = Pi.single i 1 := coords.apply_symm_apply _

theorem sum_baseV (x : X) : ∑ i, coords x i • baseV i = x := by
  apply coords.injective
  simp only [map_sum, map_smul, coords_baseV]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

def encL : X →L[ℝ] CV X :=
  (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (.proj i)).comp
    coords.toContinuousLinearMap

def decL : CV X →L[ℝ] X :=
  coords.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (.proj i))

def enc (x : X) := encL x
def dec (v : CV X) := decL v

theorem enc_apply (x : X) (i : Idx X) : enc x i = coords x i := rfl
theorem coords_dec (v : CV X) (i : Idx X) : coords (dec v) i = (v i).re :=
  congrFun (coords.apply_symm_apply _) i

theorem enc_baseV (i : Idx X) : enc (baseV i) = Pi.single i 1 := by
  funext j; by_cases h : j = i <;> simp [h, enc_apply, coords_baseV]

theorem lin_enc : Lin (enc (X := X)) := encL.toLinearMap.isLinear
theorem lin_dec : Lin (dec (X := X)) := decL.toLinearMap.isLinear

@[simp] theorem dec_enc (x : X) : dec (enc x) = x := coords.symm_apply_apply _
@[simp] theorem star_enc (x : X) : star (enc x) = enc x := funext fun _ => Complex.conj_ofReal _

theorem enc_injective : Function.Injective (enc (X := X)) :=
  Function.LeftInverse.injective dec_enc

local notation "ii" => Complex.I

theorem enc_dec (v : CV X) : enc (dec v) + ii • enc (dec (-ii • v)) = v := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, enc_apply, coords_dec]
  simp [mul_comm ii]

theorem enc_dec_of_real {v : CV X} (h : star v = v) : enc (dec v) = v := by
  funext i
  have := congrFun h i
  simp [enc_apply, coords_dec, Complex.conj_eq_iff_re] at *
  exact this

@[simp] theorem enc_zero : enc (0 : X) = 0 := map_zero encL
theorem enc_smul (c : ℝ) (x : X) : enc (c • x) = c • enc x := map_smul encL c x
theorem enc_add (x y : X) : enc (x + y) = enc x + enc y := map_add encL x y
theorem enc_neg (x : X) : enc (-x) = -enc x := map_neg encL x
theorem enc_sub (x y : X) : enc (x - y) = enc x - enc y := map_sub encL x y
theorem enc_sum (s : Finset ι) (x : ι → X) : enc (∑ i ∈ s, x i) = ∑ i ∈ s, enc (x i) :=
  map_sum encL _ _

theorem cd_enc {k : ℕ∞ω} {z : Z} {f : Z → X} (h : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun t => enc (f t)) z :=
  h.continuousLinearMap_comp encL

@[simp] theorem dec_zero : dec (0 : CV X) = 0 := map_zero decL
theorem dec_smul (c : ℝ) (x : CV X) : dec (c • x) = c • dec x := map_smul decL c x
theorem dec_add (x y : CV X) : dec (x + y) = dec x + dec y := map_add decL x y
theorem dec_neg (x : CV X) : dec (-x) = -dec x := map_neg decL x
theorem dec_sub (x y : CV X) : dec (x - y) = dec x - dec y := map_sub decL x y
theorem dec_sum (s : Finset ι) (x : ι → CV X) : dec (∑ i ∈ s, x i) = ∑ i ∈ s, dec (x i) :=
  map_sum decL _ _

theorem cd_dec {k : ℕ∞ω} {z : Z} {f : Z → CV X} (h : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun t => dec (f t)) z :=
  h.continuousLinearMap_comp decL

theorem dec_csmul_enc (c : ℂ) (x : X) : dec (c • enc x) = c.re • x := by
  apply coords.injective
  funext i
  simp [coords_dec, enc_apply]

theorem cv_ext {u v : CV X} (h : ∀ c : ℂ, dec (c • u) = dec (c • v)) : u = v := by
  have h₁ := h 1
  rw [one_smul, one_smul] at h₁
  exact (enc_dec u).symm.trans (by rw [h₁, h, enc_dec])

theorem cv_split (v : CV X) : ∃ x y, v = enc x + ii • enc y :=
  ⟨_, _, (enc_dec v).symm⟩

/-! ### Matrices -/

theorem mat_ext {a b : Matrix ι (Idx X) ℂ} (h : ∀ x, a *ᵥ enc x = b *ᵥ enc x) :
    a = b := Matrix.ext_of_mulVec_single fun i => enc_baseV i ▸ h (baseV i)

def cols (f : X → ι → ℂ) : Matrix ι (Idx X) ℂ :=
  .of fun i j => f (baseV j) i

theorem cols_enc_baseV (f : X → ι → ℂ) (i : Idx X) : cols f *ᵥ enc (baseV i) = f (baseV i) := by
  rw [enc_baseV, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rfl

theorem cols_enc {f : X → ι → ℂ} (hf : IsLinearMap ℝ f) (x : X) :
    cols f *ᵥ enc x = f x := by
  rw [← sum_baseV x, enc_sum, Matrix.mulVec_sum]
  change _ = (hf.mk' f) _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [enc_smul, Matrix.mulVec_smul, cols_enc_baseV, map_smul]; rfl

theorem cd_cols [Fintype ι] {k : ℕ∞ω} {z : Z} {f : Z → X → ι → ℂ}
    (h : ∀ x, ContDiffAt ℝ k (fun t => f t x) z) :
    ContDiffAt ℝ k (fun t => cols (f t)) z :=
  contDiffAt_pi (Φ := fun t i j => f t (baseV j) i) |>.mpr fun i =>
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (h (baseV j)) i

def mtxR (f : X → Y) [FiniteDimensional ℝ Y] : Matrix (Idx Y) (Idx X) ℝ :=
  .of fun i j => coords (f (baseV j)) i

section
variable [FiniteDimensional ℝ Y]

def mtx (f : X → Y) : MatC X Y := cols (fun x => enc (f x))

theorem mtx_apply (f : X → Y) (i : Idx Y) (j : Idx X) :
    mtx f i j = enc (f (baseV j)) i := rfl

theorem mtx_coe (f : X → Y) (i : Idx Y) (j : Idx X) :
    (mtxR f i j : ℂ) = mtx f i j := rfl

theorem mtx_enc {f : X → Y} (h : Lin f) (x : X) : mtx f *ᵥ enc x = enc (f x) :=
  cols_enc (lin_enc.comp h) _

theorem dec_mtx {f : X → Y} (h : Lin f) (v : CV X) : dec (mtx f *ᵥ v) = f (dec v) := by
  rcases cv_split v with ⟨x,y,rfl⟩
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, mtx_enc h, dec_add, dec_csmul_enc]

theorem cd_mtx {k : ℕ∞ω} {z : Z} {f : Z → X → Y}
    (h : ∀ x, ContDiffAt ℝ k (fun t => f t x) z) :
    ContDiffAt ℝ k (fun t => mtx (f t)) z :=
  cd_cols (f := fun t x => enc (f t x)) fun x => cd_enc (h x)

theorem cd_mtxR {k : ℕ∞ω} {z : Z} {f : Z → X → Y}
    (h : ∀ x, ContDiffAt ℝ k (fun t => f t x) z) :
    ContDiffAt ℝ k (fun t => mtxR (f t)) z :=
  contDiffAt_pi (Φ := fun t i j => coords (f t (baseV j)) i) |>.mpr fun i =>
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mp
      ((h (baseV j)).continuousLinearMap_comp coords.toContinuousLinearMap) i

theorem conj_mtx (f : X → Y) : (mtx f).map (starRingEnd ℂ) = mtx f :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

theorem mtx_congr {f g : X → Y} (h : ∀ x, f x = g x) : mtx f = mtx g :=
  congrArg _ (funext h)

theorem mtx_zero : mtx (fun _ : X => (0 : Y)) = 0 :=
  Matrix.ext fun _ _ => congrFun enc_zero _

theorem mtx_smul (c : ℝ) (f : X → Y) : mtx (fun x => c • f x) = c • mtx f :=
  Matrix.ext fun _ _ => congrFun (enc_smul _ _) _

theorem mtx_add (f g : X → Y) : mtx (fun x => f x + g x) = mtx f + mtx g :=
  Matrix.ext fun _ _ => congrFun (enc_add _ _) _

theorem mtx_sub (f g : X → Y) : mtx (fun x => f x - g x) = mtx f - mtx g :=
  Matrix.ext fun _ _ => congrFun (enc_sub _ _) _

theorem mul_cols {κ : Type} [Fintype ι] (m : Matrix κ ι ℂ) (f : X → ι → ℂ) :
    m * cols f = cols (fun x => m *ᵥ f x) := Matrix.ext fun _ _ => rfl

theorem mtx_mul [FiniteDimensional ℝ Z] {g : Y → Z} (h : Lin g) (f : X → Y) :
    mtx g * mtx f = mtx (fun x => g (f x)) := Matrix.ext fun _ _ => congrFun (mtx_enc h _) _

end

theorem mtx_id : mtx (fun x : X => x) = 1 := by
  apply mat_ext
  intro x
  rw [Matrix.one_mulVec]; exact mtx_enc LinearMap.id.isLinear x

/-! ### Block products -/

variable [FiniteDimensional ℝ Y]

def π₁ : MatC (X × Y) X := mtx Prod.fst
def π₂ : MatC (X × Y) Y := mtx Prod.snd
def ι₁ : MatC X (X × Y) := mtx fun x => (x,0)
def ι₂ : MatC Y (X × Y) := mtx fun y => (0,y)

def duo (u : CV X) (v : CV Y) : CV (X × Y) :=
  ι₁ *ᵥ u + ι₂ *ᵥ v

theorem π₁_enc (p : X × Y) : π₁ *ᵥ enc p = enc p.1 :=
  mtx_enc ⟨fun _ _ => rfl, fun _ _ => rfl⟩ p

theorem π₂_enc (p : X × Y) : π₂ *ᵥ enc p = enc p.2 :=
  mtx_enc ⟨fun _ _ => rfl, fun _ _ => rfl⟩ p

theorem ι₁_enc (x : X) : (ι₁ *ᵥ enc x : CV (X × Y)) = enc (x,0) :=
  mtx_enc (LinearMap.inl ℝ X Y).isLinear x

theorem ι₂_enc (y : Y) : (ι₂ *ᵥ enc y : CV (X × Y)) = enc (0,y) :=
  mtx_enc (LinearMap.inr ℝ X Y).isLinear y

theorem duo_enc (x : X) (y : Y) : duo (enc x) (enc y) = enc (x,y) := by
  rw [duo, ι₁_enc, ι₂_enc, ← enc_add]
  exact congrArg enc (Prod.ext (add_zero _) (zero_add _))

theorem dec_π₁ (w : CV (X × Y)) : dec (π₁ *ᵥ w) = (dec w).1 :=
  dec_mtx ⟨fun _ _ => rfl, fun _ _ => rfl⟩ w

theorem dec_π₂ (w : CV (X × Y)) : dec (π₂ *ᵥ w) = (dec w).2 :=
  dec_mtx ⟨fun _ _ => rfl, fun _ _ => rfl⟩ w

theorem dec_duo (u : CV X) (v : CV Y) : dec (duo u v) = (dec u, dec v) := by
  have l : dec (ι₁ *ᵥ u : CV (X × Y)) = (dec u,0) :=
    dec_mtx (LinearMap.inl ℝ X Y).isLinear u
  have r : dec (ι₂ *ᵥ v : CV (X × Y)) = (0, dec v) :=
    dec_mtx (LinearMap.inr ℝ X Y).isLinear v
  rw [duo, dec_add, l, r]
  exact Prod.ext (add_zero _) (zero_add _)

theorem duo_zero : duo (0 : CV X) (0 : CV Y) = 0 := by
  rw [duo, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

theorem duo_add (u u' : CV X) (v v' : CV Y) :
    duo (u + u') (v + v') = duo u v + duo u' v' := by
  rw [duo, Matrix.mulVec_add, Matrix.mulVec_add, add_add_add_comm]; rfl

theorem duo_smul (c : ℂ) (u : CV X) (v : CV Y) :
    duo (c • u) (c • v) = c • duo u v := by
  rw [duo, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add]; rfl

theorem duo_π (w : CV (X × Y)) : duo (π₁ *ᵥ w) (π₂ *ᵥ w) = w :=
  cv_ext fun _ => by
    rw [← duo_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, dec_duo, dec_π₁, dec_π₂]

theorem π₁_duo (u : CV X) (v : CV Y) : π₁ *ᵥ duo u v = u :=
  cv_ext fun _ => by rw [← Matrix.mulVec_smul, ← duo_smul, dec_π₁, dec_duo]

theorem π₂_duo (u : CV X) (v : CV Y) : π₂ *ᵥ duo u v = v :=
  cv_ext fun _ => by rw [← Matrix.mulVec_smul, ← duo_smul, dec_π₂, dec_duo]

theorem duo_ext {u v : CV (X × Y)} (h : π₁ *ᵥ u = π₁ *ᵥ v) (k : π₂ *ᵥ u = π₂ *ᵥ v) :
    u = v := by
  rw [← duo_π u, h, k, duo_π]

end Coordinates

attribute [irreducible] Idx coords

/-! ## State and Fourier packing -/

open CEFE Micro

def LoSp := Tcr × Sp3 TAlg × V 4
cefe_inst LoSp as Tcr × Sp3 TAlg × V 4
def HiSp := Sp3 LorAlg × Sp3 LorAlg × V 4
cefe_inst HiSp as Sp3 LorAlg × Sp3 LorAlg × V 4

def LoSp.I (u : LoSp) := u.1
def LoSp.U (u : LoSp) := u.2.1
def LoSp.potential (u : LoSp) := u.2.2
def HiSp.b (u : HiSp) := u.1
def HiSp.a (u : HiSp) := u.2.1
def HiSp.momentum (u : HiSp) := u.2.2

abbrev State := LoSp × HiSp
abbrev I := Idx State

def gather (sp : SplitSp) (v m : V 4) : State :=
  ((sp.I,sp.U,v),(sp.b,sp.a,m))

def splitSp (u : State) : SplitSp :=
  (u.1.I,u.1.U,u.2.b,u.2.a)

theorem splitSp_gather (sp : SplitSp) (v m : V 4) : splitSp (gather sp v m) = sp := rfl

def gatherEquiv : (SplitSp × V 4 × V 4) ≃L[ℝ] State :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => gather p.1 p.2.1 p.2.2
    invFun := fun u => (splitSp u,u.1.potential,u.2.momentum)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem lin_splitSp : Lin splitSp := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Elliptic weight -/

def ell (ξ : V 3) : ℝ :=
  Real.sqrt (eucl ξ ^ 2 + lpLowSym 1 ξ)

private theorem ell_base (ξ : V 3) : 1 ≤ eucl ξ ^ 2 + lpLowSym 1 ξ := by
  rcases le_total (eucl ξ) 1 with h|h
  · rw [lpLowSym_one_small h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_le_of_nonneg (one_le_pow₀ h) (lpLowSym_nonneg _ _)

theorem one_le_ell (ξ : V 3) : 1 ≤ ell ξ :=
  Real.sqrt_one ▸ Real.sqrt_le_sqrt (ell_base ξ)

theorem ell_pos (ξ : V 3) : 0 < ell ξ := one_pos.trans_le (one_le_ell ξ)

theorem ell_far {ξ : V 3} (h : 2 ≤ eucl ξ) : ell ξ = eucl ξ := by
  rw [ell, lpLowSym_one_large h, add_zero, Real.sqrt_sq (eucl_nonneg _)]

theorem ell_neg (ξ : V 3) : ell (-ξ) = ell ξ := by
  rw [ell, eucl_neg, lpLowSym_neg]; rfl

theorem contDiff_ell : ContDiff ℝ ∞ ell := by
  unfold ell
  apply ContDiff.sqrt
  · simp only [eucl_sq]
    exact (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).add (contDiff_lpLowSym _)
  · intro ξ; exact (one_pos.trans_le (ell_base ξ)).ne'

theorem eucl_le_ell (ξ : V 3) : eucl ξ ≤ ell ξ :=
  (Real.sqrt_sq (eucl_nonneg ξ)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (lpLowSym_nonneg _ _)))

theorem brk_le_two_ell (ξ : V 3) : brk ξ ≤ 2 * ell ξ := by
  rw [two_mul]
  exact (brk_le_one_add_eucl ξ).trans (add_le_add (one_le_ell ξ) (eucl_le_ell ξ))

theorem ell_le_brk (ξ : V 3) : ell ξ ≤ brk ξ := by
  rw [← Real.sqrt_sq (brk_pos ξ).le, brk_sq_eucl, add_comm]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (lpLowSym_le_one _ _))

/-! ### Packing -/

def weightFn (p : ℝ) (u : State) : State :=
  (p • u.1,u.2)

def weightMat (p : ℝ) : Matrix I I ℂ :=
  mtx (weightFn p)

def weigh : FOp 3 I I :=
  mmulOp (fun k => weightMat (ell (freq k)))

def unweigh : FOp 3 I I :=
  mmulOp (fun k => weightMat (ell (freq k))⁻¹)

section Coordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fourier analysis with encoding. -/
def vhat : (V 3 → E) →ₗ[ℝ] FSeq 3 (Idx E) :=
  (vanalyze.restrictScalars ℝ).comp (LinearMap.compLeft encL.toLinearMap _)

/-- Fourier synthesis and taking real part in the original coordinates. -/
def vreal : FSeq 3 (Idx E) →ₗ[ℝ] (V 3 → E) :=
  (LinearMap.compLeft decL.toLinearMap _).comp (vsynth.restrictScalars ℝ)

theorem vhat_eq (f : V 3 → E) : vhat f = vanalyze (fun x => enc (f x)) := rfl
theorem vreal_eq (u : FSeq 3 (Idx E)) (x : V 3) : vreal u x = dec (vsynth u x) := rfl

end Coordinates

def pack : (V 3 → State) →ₗ[ℝ] FSeq 3 I :=
  (weigh.restrictScalars ℝ).comp vhat

def unpack : FSeq 3 I →ₗ[ℝ] (V 3 → State) :=
  vreal.comp (unweigh.restrictScalars ℝ)

/-- Initial loading: `δsp` split spatial fields minus effective ones
(including the full split potential a); `δm` momentum minus effective
auxiliary momentum (not including the gravitational effective current). -/
def load (δsp : V 3 → SplitSp) (δm : V 3 → V 4) : FSeq 3 I :=
  pack (fun x => gather (δsp x) 0 (δm x))

theorem pack_eq (f : V 3 → State) : pack f = weigh (vhat f) := rfl
theorem unpack_eq (u : FSeq 3 I) : unpack u = vreal (unweigh u) := rfl

/-! ### Weight formulas -/

theorem lin_weightFn (p : ℝ) : Lin (weightFn p) :=
  ⟨fun _ _ => Prod.ext (smul_add ..) rfl, fun _ _ => Prod.ext (smul_comm ..) rfl⟩

theorem weightMat_enc (p : ℝ) (u : State) :
    weightMat p *ᵥ enc u = enc (p • u.1,u.2) :=
  mtx_enc (lin_weightFn p) u

theorem weightMat_one : weightMat 1 = 1 :=
  (mtx_congr (f := weightFn 1) (g := fun u => u) (fun _ => Prod.ext (one_smul _ _) rfl)).trans mtx_id

theorem weightMat_mul (a b : ℝ) : weightMat a * weightMat b = weightMat (a*b) :=
  (mtx_mul (lin_weightFn a) (weightFn b)).trans
    (mtx_congr (g := weightFn (a*b)) (fun _ => Prod.ext (smul_smul ..) rfl))

theorem weightMat_decomp (p : ℝ) :
    weightMat p = p • (ι₁ * π₁) + ι₂ * π₂ := by
  apply mat_ext; intro u
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    π₁_enc, π₂_enc, ← Matrix.mulVec_smul, ← enc_smul, ← duo, duo_enc, weightMat_enc]

theorem unweigh_comp_weigh : unweigh ∘ₗ weigh = LinearMap.id := by
  rw [unweigh, weigh, mmulOp_comp]
  refine Eq.trans (congrArg mmulOp ?_) mmulOp_one
  funext k
  rw [weightMat_mul, inv_mul_cancel₀ (ell_pos _).ne', weightMat_one, Pi.one_apply]

theorem unweigh_weigh (u : FSeq 3 I) : unweigh (weigh u) = u :=
  DFunLike.congr_fun unweigh_comp_weigh u

theorem vflipConj_unweigh (u : FSeq 3 I) : vflipConj (unweigh u) = unweigh (vflipConj u) := by
  rw [unweigh, vflipConj_mmulOp]
  simp only [freq_neg, ell_neg, weightMat, conj_mtx]

theorem weigh_comp_unweigh : weigh ∘ₗ unweigh = LinearMap.id := by
  rw [weigh, unweigh, mmulOp_comp]
  refine Eq.trans (congrArg mmulOp ?_) mmulOp_one
  funext k
  rw [weightMat_mul, mul_inv_cancel₀ (ell_pos _).ne', weightMat_one, Pi.one_apply]

theorem weigh_unweigh (u : FSeq 3 I) : weigh (unweigh u) = u :=
  DFunLike.congr_fun weigh_comp_unweigh u

theorem vflipConj_weigh (u : FSeq 3 I) : vflipConj (weigh u) = weigh (vflipConj u) := by
  rw [weigh, vflipConj_mmulOp]
  simp only [freq_neg, ell_neg, weightMat, conj_mtx]

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem vflipConj_vhat (f : V 3 → E) : vflipConj (vhat f) = vhat f := by
  rw [vhat_eq, vflipConj_vanalyze, show star (fun x => enc (f x)) = _ from
    funext fun _ => star_enc _]

theorem enc_vreal {u : FSeq 3 (Idx E)} (h : vflipConj u = u) (x : V 3) :
    enc (vreal u x) = vsynth u x :=
  enc_dec_of_real (congrFun (show star (vsynth u) = vsynth u by rw [← vsynth_vflipConj, h]) x)

theorem tper_vreal (u : FSeq 3 (Idx E)) : TPer (vreal u) :=
  fun _ _ => congrArg dec (tper_vsynth u _ _)

theorem vreal_vhat {f : V 3 → E}
    (h : vsynth (vhat f) = fun x => enc (f x)) : vreal (vhat f) = f := by
  funext x
  rw [vreal_eq, h, dec_enc]

/-- Act by the same matrix on every Fourier mode. -/
def ap (f : E → G) : FOp 3 (Idx E) (Idx G) :=
  mmulOp (fun _ => mtx f)

theorem vflipConj_ap (f : E → G) (u : FSeq 3 (Idx E)) :
    vflipConj (ap f u) = ap f (vflipConj u) := by
  rw [ap, vflipConj_mmulOp, conj_mtx]

theorem vreal_ap {f : E → G} (hf : Lin f) (u : FSeq 3 (Idx E)) (x : V 3) :
    vreal (ap f u) x = f (vreal u x) := by
  rw [vreal_eq, vreal_eq, ap, vsynth_mmulOp, dec_mtx hf]

theorem ap_vhat {f : E → G} (hf : Lin f) (g : V 3 → E) :
    ap f (vhat g) = vhat (fun x => f (g x)) := by
  rw [ap, vhat_eq, vhat_eq, ← vanalyze_mulVec]
  simp only [mtx_enc hf]

theorem vflipConj_pack (f : V 3 → State) : vflipConj (pack f) = pack f := by
  rw [pack_eq, vflipConj_weigh, vflipConj_vhat]

theorem vflipConj_load (δsp : V 3 → SplitSp) (δm : V 3 → V 4) :
    vflipConj (load δsp δm) = load δsp δm := vflipConj_pack _

theorem tper_unpack (u : FSeq 3 I) : TPer (unpack u) := tper_vreal _

theorem unpack_pack {f : V 3 → State}
    (h : vsynth (vhat f) = fun x => enc (f x)) : unpack (pack f) = f := by
  rw [unpack_eq, pack_eq, unweigh_weigh, vreal_vhat h]

attribute [irreducible] pack unpack vreal vhat load

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
