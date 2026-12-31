module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Basic linear algebra of modes

Paper I periods. Scalar row endomorphisms; route prefix products;
cycle products of valid half modes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Symp ContinuousLinearMap
open scoped FastNormed FastBox FastBoxCLM ContDiff

variable {p P : ℕ}

namespace RowEnd

/-! ### Symplectic multiplier -/

/-- Form multiplier `c` (variant of `Symp.Preserves` keeping `c` explicit). -/
def Multiplies (B : RowEnd p) (c : ℝ) : Prop :=
  ∀ x y, Ω p (B x) (B y) = c * Ω p x y

variable {B C : RowEnd p} {c d : ℝ}

theorem isSymp : IsSymp (Ω p) := isSymp_canon _

theorem Multiplies.preserves (h : B.Multiplies c) : Preserves (c • Ω p) (Ω p) B :=
  h

theorem Multiplies.mul (h : B.Multiplies c) (g : C.Multiplies d) :
    (B*C).Multiplies (c*d) := by
  intro x y
  change Ω p (B (C x)) (B (C y)) = _
  rw [h, g, mul_assoc]

theorem Multiplies.isInvertible (h : B.Multiplies c) (hc : c ≠ 0) : B.IsInvertible :=
  h.preserves.isInvertible (isSymp.smul hc)

theorem Multiplies.inverse (h : B.Multiplies c) (hc : c ≠ 0) :
    Multiplies B.inverse c⁻¹ := by
  intro x y
  exact (eq_inv_mul_iff_mul_eq₀ hc).mpr (h.preserves.inverse (h.isInvertible hc) x y)

theorem multiplies_scale (a b : ℝ) :
    Multiplies (p := p) (SiteRow.scale a b) (a*b) :=
  SiteRow.omega_scale _ _

theorem multiplies_rev : Multiplies (p := p) SiteRow.rev (-1) :=
  one_mul (-1:ℝ) ▸ multiplies_scale 1 (-1)

theorem symplectic_iff_multiplies : B.Symplectic ↔ B.Multiplies 1 :=
  ⟨fun h x y => (h x y).trans (one_mul _).symm, fun h x y => (h x y).trans (one_mul _)⟩

theorem symplectic_one : (1 : RowEnd p).Symplectic :=
  preserves_one _

theorem Symplectic.multiplies (h : B.Symplectic) : B.Multiplies 1 :=
  symplectic_iff_multiplies.mp h

theorem Symplectic.isInvertible (h : B.Symplectic) : B.IsInvertible :=
  h.multiplies.isInvertible one_ne_zero

theorem Symplectic.mul (h : B.Symplectic) (g : C.Symplectic) :
    (B*C).Symplectic :=
  Preserves.mul h g

theorem Symplectic.inverse (h : B.Symplectic) : Symplectic B.inverse :=
  Preserves.inverse h h.isInvertible

/-! ### Leading columns and block -/

theorem omega_hh (i j : Fin p) : Ω p (horiz i) (horiz j) = 0 := by
  simp only [Ω, SiteRow.omega, canon_apply, horiz, inner_zero_right, sub_self]

theorem omega_hv (i j : Fin p) : Ω p (horiz i) (vert j) = if j = i then 1 else 0 := by
  simp [Ω, SiteRow.omega, canon_apply, horiz, vert, EuclideanSpace.inner_single_right]

theorem horiz_ne (i : Fin p) : horiz i ≠ 0 := by
  intro h
  have := omega_hv i i
  simp [h] at this

theorem contDiff_col {n : WithTop ℕ∞} (i : Fin p) : ContDiff ℝ n (fun B : RowEnd p => B.col i) :=
  contDiff_id.clm_apply contDiff_const

theorem continuous_col (i : Fin p) : Continuous (fun B : RowEnd p => B.col i) :=
  (contDiff_col (n := ω) _).continuous

theorem Multiplies.omega_col_col (h : B.Multiplies c) (i j : Fin p) :
    Ω p (B.col i) (B.col j) = 0 := by
  rw [col, col, h, omega_hh, mul_zero]

theorem col_mul (B C : RowEnd p) (i : Fin p) : (B*C).col i = B (C.col i) := rfl

theorem topLeft_apply (B : RowEnd p) (x) : B.topLeft x = (B (x, 0)).1 := rfl

theorem contDiff_topLeft {n : WithTop ℕ∞} : ContDiff ℝ n (topLeft (p := p)) :=
  contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

theorem continuous_topLeft : Continuous (topLeft (p := p)) :=
  (contDiff_topLeft (n := ω)).continuous

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NewtonianGravity.One.RowEnd.Leading
    OAI.MathematicalPhysics.NewtonianGravity.One.RowEnd.leading_iff

theorem isOpen_leading [NeZero p] : IsOpen {B : RowEnd p | B.Leading} := by
  simp only [leading_iff, Set.ofPred_and]
  have h (i j : Fin p) : Continuous (fun B : RowEnd p => (B.col i).1 j) :=
    (EuclideanSpace.proj j).continuous.comp (continuous_col i).fst
  have hi : IsOpen {A : V p →L[ℝ] V p | A.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  exact (isOpen_lt continuous_const (h _ _)).inter
    ((isOpen_ne_fun (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))) continuous_const).inter
      (hi.preimage continuous_topLeft))

/-! ### Diagonal matrices -/

variable (f g : Fin p → ℝ)

theorem diagBlock_apply (x) (i) : diagBlock f x i = f i * x i := rfl

theorem diag_apply (x) : diag f g x = (diagBlock f x.1, diagBlock g x.2) := rfl

theorem diag_fst_apply (x) (i) : (diag f g x).1 i = f i * x.1 i := rfl

theorem diag_snd_apply (x) (i) : (diag f g x).2 i = g i * x.2 i := rfl

theorem diag_horiz (i) : diag f g (horiz i) = f i • horiz i := by
  rw [diag_apply, horiz]
  refine Prod.ext ?_ (by simp)
  ext j
  simp [diagBlock_apply]
  split <;> simp_all

theorem diag_mul (f' g' : Fin p → ℝ) :
    diag f g * diag f' g' = diag (fun i => f i * f' i) (fun i => g i * g' i) := by
  apply ContinuousLinearMap.ext
  intro x
  change diag f g (diag f' g' x) = _
  ext <;> simp only [diag_fst_apply, diag_snd_apply, mul_assoc]

theorem diag_one : diag (p := p) (fun _ => 1) (fun _ => 1) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = x
  ext <;> simp only [diag_fst_apply, diag_snd_apply, one_mul]

def diagL : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] RowEnd p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => diag v.1 v.2
      map_add' := by
        intro a b
        refine ContinuousLinearMap.ext fun x => ?_
        ext <;> simp [diag_fst_apply, diag_snd_apply, add_mul]
      map_smul' := by
        intro a b
        refine ContinuousLinearMap.ext fun x => ?_
        ext <;> simp [diag_fst_apply, diag_snd_apply, mul_assoc] }

def diagBlockL : (Fin p → ℝ) →L[ℝ] (V p →L[ℝ] V p) :=
  LinearMap.toContinuousLinearMap
    { toFun := diagBlock
      map_add' := by
        intro a b
        refine ContinuousLinearMap.ext fun x => ?_
        ext
        simp [diagBlock_apply, add_mul]
      map_smul' := by
        intro a b
        refine ContinuousLinearMap.ext fun x => ?_
        ext
        simp [diagBlock_apply, mul_assoc] }

theorem diagL_pair : diagL (f, g) = diag f g := rfl

theorem diagBlockL_apply : diagBlockL f = diagBlock f := rfl

theorem multiplies_diag (h : ∀ i, f i * g i = c) : (diag f g).Multiplies c := by
  have he (x y : V p) : inner ℝ (diagBlock f x) (diagBlock g y) = c * inner ℝ x y := by
    simp only [PiLp.inner_apply, Real.inner_apply, diagBlock_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← h i, mul_mul_mul_comm]
  intro x y
  simp only [Ω, SiteRow.omega, canon_apply, diag_apply, he, mul_sub]

end RowEnd

/-! ### Prefix products -/

open RowEnd

variable {m : Mass (SplitIx p)}

theorem Leg.multiplies_stepS (l : Leg p) (hm : m.Pos) (g : Gain) {t : ℝ} (ht : 0 < t) :
    Multiplies (l.stepS m g t) g.multiplier :=
  l.omega_stepS hm ht g

namespace Route

theorem prefixes_zero {M : Type} [Monoid M] (A : Fin P → M) :
    prefixes A 0 = 1 := by simp [prefixes]

theorem prefixes_succ {M : Type} [Monoid M] (A : Fin P → M) (i) :
    prefixes A i.succ = A i * prefixes A i.castSucc := by
  simp [prefixes]

variable (route : Route p P) (m : Mass (SplitIx p)) (g : Gain) (t : Fin P → ℝ)

theorem pre_zero : route.pre m g t 0 = 1 :=
  prefixes_zero _

theorem pre_succ (i) :
    route.pre m g t i.succ = (route i).stepS m g (t i) * route.pre m g t i.castSucc :=
  prefixes_succ _ i

variable {m t}

theorem multiplies_pre (hm : m.Pos) (ht : ∀ i, 0 < t i) (i) :
    (route.pre m g t i).Multiplies (g.multiplier ^ i.val) := by
  induction i using Fin.induction with
  | zero =>
    rw [pre_zero, Fin.val_zero, pow_zero]
    exact symplectic_one.multiplies
  | succ i ih =>
    rw [pre_succ, Fin.val_succ, pow_succ']
    exact ((route i).multiplies_stepS hm g (ht i)).mul ih

theorem isInvertible_pre {g : Gain} (hm : m.Pos) (hg : g.Pos) (ht : ∀ i, 0 < t i) (i) :
    (route.pre m g t i).IsInvertible :=
  (route.multiplies_pre g hm ht i).isInvertible (pow_ne_zero _ hg.multiplier_pos.ne')

end Route

/-! ### Half modes -/

namespace HalfModes

variable {A : Type} (M : HalfModes p P A) (m : Mass (SplitIx p))

theorem pre_zero (a) : M.pre m a 0 = 1 :=
  M.route.pre_zero ..

theorem pre_succ (a i) : M.pre m a i.succ =
    (M.route i).stepS m (M.gain a) (M.dur m a i) * M.pre m a i.castSucc :=
  M.route.pre_succ ..

theorem prodChi_zero (w : Fin 0 → A) : M.prodChi w = 1 := by simp [prodChi]

theorem prodChi_succ {n} (w : Fin (n+1) → A) :
    M.prodChi w = M.chi (w (Fin.last _)) * M.prodChi (w ∘ Fin.castSucc) := by
  rw [mul_comm]
  exact Fin.prod_univ_castSucc _

variable {M m} [NeZero p]

namespace Valid

variable (h : M.Valid m)
include h

theorem multiplies_pre (hm : m.Pos) (a i) :
    (M.pre m a i).Multiplies ((M.gain a).multiplier ^ i.val) :=
  M.route.multiplies_pre _ hm (h.duration_pos a) i

theorem isInvertible_pre (hm : m.Pos) (a i) : (M.pre m a i).IsInvertible :=
  M.route.isInvertible_pre hm (h.gain_pos a) (h.duration_pos a) i

theorem isInvertible_base : M.base.IsInvertible :=
  h.base_symplectic.isInvertible

theorem chi_pos (a) : 0 < M.chi a :=
  pow_pos (h.gain_pos a).multiplier_pos _

theorem prodChi_pos {n} (w : Fin n → A) : 0 < M.prodChi w :=
  Finset.prod_pos fun _ _ => h.chi_pos _

theorem multiplies_cycle (n χ) : (M.cycle n χ).Multiplies χ := by
  have hd := multiplies_diag (fun i => M.rate i ^ n) (fun i => χ / M.rate i ^ n)
    (fun i => mul_div_cancel₀ χ (pow_ne_zero _ (h.rate_pos i).ne'))
  simpa only [cycle, one_mul, mul_one] using
    (h.base_symplectic.multiplies.mul hd).mul h.base_symplectic.inverse.multiplies

theorem cycle_zero : M.cycle 0 1 = 1 := by
  unfold cycle
  simp only [pow_zero, div_one, diag_one, mul_one]
  exact h.isInvertible_base.self_comp_inverse

theorem cycle_base (n χ) :
    M.cycle n χ * M.base =
      M.base * diag (fun i => M.rate i ^ n) (fun i => χ / M.rate i ^ n) := by
  have hi : M.base.inverse * M.base = 1 := h.isInvertible_base.inverse_comp_self
  rw [cycle, mul_assoc, hi, mul_one]

theorem cycle_add (n k χ ψ) :
    M.cycle (n+k) (χ*ψ) = M.cycle n χ * M.cycle k ψ := by
  rw [cycle.eq_def M k, ← mul_assoc, ← mul_assoc, h.cycle_base, mul_assoc M.base,
    diag_mul, cycle]
  simp only [pow_add, div_mul_div_comm]

theorem cycle_succ (n a χ) :
    M.cycle (n+1) (M.chi a * χ) = M.pre m a (Fin.last _) * M.cycle n χ := by
  rw [add_comm, h.cycle_add, h.return_eq]

end Valid

end HalfModes
end OAI.MathematicalPhysics.NewtonianGravity.One
