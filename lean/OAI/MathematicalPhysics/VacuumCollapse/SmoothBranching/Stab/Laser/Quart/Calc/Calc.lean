module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini.Palatini
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import Mathlib.Algebra.DualNumber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Flat Palatini algebra and calculus

Part of the Hl quartic computation ([V, K5/K6]).
Here we develop the differential operators and their key algebraic identities,
usable for each of spacetime functions, modes and plane symbols, including with
variation over dual numbers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped TensorRing.Gen

open EAlg EAlg.Palatini

section

def mink (i j : Ix) : ℝ :=
  if i = j then if i = 0 then -1 else 1 else 0

theorem mink_symm (i j : Ix) : mink i j = mink j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp only [mink, ite_eq_right h, ite_eq_right (Ne.symm h)]

variable {R : Type} [CommRing R] [Algebra ℝ R]

def η (i j : Ix) : R := algebraMap ℝ R (mink i j)

theorem η_smul (i j : Ix) (x : R) : mink i j • x = η i j * x :=
  Algebra.smul_def _ _

theorem η_symm (i j : Ix) : (η i j : R) = η j i := by
  rw [η, η, mink_symm]

theorem η_sq (i j : Ix) :
    ∑ l : Ix, (η i l : R) * η j l = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j; by_cases e : i = 0 <;> simp [η, mink, e]
    · simp [η, mink, h, Ne.symm h]
  · intro l _ hl
    simp [η, mink, Ne.symm hl]
  · simp

def base : Ten R := pack η η_symm

theorem base_ix (i j : Ix) : (base (ix i j) : R) = η i j := pack_ix η_symm _ _

/-! ### Trace-reversal with raising/lowering -/

def flipCoeff : SymIx → SymIx → ℝ :=
  pack (fun i j =>
    (∑ l : Ix, ∑ m : Ix, mink i l • mink j m • sel (ix l m)) -
      (1/2 : ℝ) • mink i j • ∑ l : Ix, ∑ m : Ix, mink l m • sel (ix l m)) (by
    intro i j
    rw [Finset.sum_comm, mink_symm i j]
    refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_)
    rw [smul_comm, ix_swap])

abbrev flipTen {R : Type} [AddCommMonoid R] [Module ℝ R] (h : Ten R) : Ten R := lin flipCoeff h

theorem flipTen_ix (h : Ten R) (i j : Ix) :
    flipTen h (ix i j) =
      (∑ l : Ix, ∑ m : Ix, η i l * (η j m * h (ix l m))) -
      (1/2 : ℝ) • (η i j * ∑ l : Ix, ∑ m : Ix, η l m * h (ix l m)) := by
  simp only [flipTen, lin, flipCoeff]
  rw [pack_ix]
  simp only [lin₀_sub_left, lin₀_sum_left, lin₀_smul_left, lin₀_sel]
  simp only [η_smul]

theorem pair_flipTen (h k : Ten R) : pair h (flipTen k) = pair k (flipTen h) := by
  simp only [pair, flipTen_ix]
  tensor_ring over ℝ [η_symm (R := R)]

theorem flipTen_flipTen (h : Ten R) : flipTen (flipTen h) = h := by
  funext s
  induction s using ix_induction
  rename_i i j
  simp only [flipTen_ix]
  tensor_ring! over ℝ [η_symm (R := R), η_sq (R := R)]

/-! ### Inverse compatibility operator -/

def invCoeff : ConnIx → ConnIx → ℝ :=
  fun (k, s) =>
    (1/2 : ℝ) •
      (pack (fun i j =>
         ∑ l : Ix, (mink j l • sel (i, ix k l) + mink i l • sel (j, ix k l)))
         (fun _ _ => Finset.sum_congr rfl fun _ _ => add_comm _ _) s -
       ∑ l : Ix, mink k l • ∑ t, flipCoeff s t • sel (l, t))

abbrev cOp {R : Type} [AddCommMonoid R] [Module ℝ R] (W : Conn R) : Conn R := lin invCoeff W

theorem cOp_ix (W : Conn R) (k i j : Ix) :
    cOp W (k, ix i j) = (1/2 : ℝ) •
      ((∑ l : Ix, (η j l * W (i, ix k l) + η i l * W (j, ix k l))) -
       ∑ l : Ix, η k l * flipTen (slice W l) (ix i j)) := by
  simp only [cOp, lin, invCoeff]
  rw [pack_ix]
  simp only [lin₀_smul_left, lin₀_sub_left, lin₀_sum_left, lin₀_add_left, lin₀_sel]
  simp only [η_smul]
  rfl

theorem cOp_mom (A : Conn R) : cOp (mom base A) = A := by
  funext ⟨k, s⟩
  induction s using ix_induction
  rename_i i j
  simp only [cOp_ix, flipTen_ix, slice, mom_ix, base_ix, traceA, delta]
  tensor_ring over ℝ [η_symm (R := R), η_sq (R := R), conn_symm A]

theorem pair_cOp (A T : Conn R) :
    pair3 A (cOp T) = pair3 T (cOp A) := by
  simp only [pair3, pair, slice, cOp_ix, flipTen_ix]
  tensor_ring over ℝ [η_symm (R := R), conn_symm A, conn_symm T]

/-! ### Contractions at collinear null covectors -/

def tensor (q : Ix → R) (h : Ten R) : Conn R := fun p => q p.1 * h p.2

def connSymb (q : Ix → R) (h : Ten R) : Conn R := -cOp (tensor q h)

def Null (q : Ix → R) : Prop :=
  ∑ i : Ix, ∑ j : Ix, η i j * q i * q j = 0

def Transverse (q : Ix → R) (h : Ten R) : Prop :=
  ∀ j, ∑ i : Ix, q i * h (ix i j) = 0

def tr (h : Ten R) : R :=
  ∑ i : Ix, ∑ j : Ix, η i j * h (ix i j)

variable {q : Ix → R} {h g : Ten R}

theorem traceA_connSymb (q : Ix → R) (h : Ten R) (i : Ix) :
    traceA (connSymb q h) i = -((3/4 : ℝ) • (q i * tr h)) := by
  simp only [traceA, connSymb, Pi.neg_apply, cOp_ix, flipTen_ix, tensor, slice, tr]
  tensor_ring over ℝ [apply_ix_swap h, η_symm (R := R), η_sq (R := R)]

private theorem connSymb_mul (hq : Null q) (hh : Transverse q h) (hg : Transverse q g) (i j : Ix) :
    (∑ k : Ix, ∑ l : Ix, connSymb q h (k, ix i l) * connSymb q g (l, ix j k)) =
      (1/4 : ℝ) • (q i * q j * pair h (flipTen g)) +
      (3/16 : ℝ) • (q i * q j * tr h * tr g) := by
  simp only [pair, connSymb, Pi.neg_apply, cOp_ix, flipTen_ix, tensor, slice, tr]
  unfold Null at hq
  unfold Transverse at hh hg
  tensor_ring over ℝ [apply_ix_swap h, apply_ix_swap g, η_symm (R := R), η_sq (R := R), hq, hh, hg]

theorem quad_collinear (hq : Null q) (hh : Transverse q h) (hg : Transverse q g) (i j : Ix) :
    quad (connSymb q h) (connSymb q g) (ix i j) =
      (1/4 : ℝ) • (q i * q j * pair h (flipTen g)) := by
  simp only [quad_ix, traceA_connSymb, Finset.sum_add_distrib]
  rw [connSymb_mul hq hh hg, connSymb_mul hq hg hh, pair_flipTen g]
  tensor_ring over ℝ

private theorem transverse (q : Ix → R) (W : Conn R)
    (h₁ : ∀ i j, ∑ k : Ix, ∑ l : Ix, q k * η k l * W (l, ix i j) = 0)
    (h₂ : ∀ i j, ∑ k : Ix, q k * W (i, ix k j) = 0)
    (i j : Ix) :
    ∑ k : Ix, q k * cOp W (k, ix i j) = 0 := by
  simp only [cOp_ix, flipTen_ix, slice]
  tensor_ring over ℝ [h₁, h₂]

theorem mom_collinear (hq : Null q) (hh : Transverse q h) (hg : Transverse q g) (i j : Ix) :
    ∑ k : Ix, q k * cOp (mom h (connSymb q g)) (k, ix i j) = 0 := by
  unfold Null at hq
  unfold Transverse at hh hg
  apply transverse <;> intro i j <;> {
    simp only [mom_ix, traceA_connSymb]
    simp only [connSymb, Pi.neg_apply, cOp_ix, flipTen_ix, tensor, slice, delta]
    tensor_ring over ℝ [apply_ix_swap h, apply_ix_swap g, η_symm (R := R), η_sq (R := R), hq, hh, hg]
  }

end

theorem mink_eq (i j : Ix) : mink i j = eta 4 i j := by
  simp only [mink, eta, Matrix.diagonal_apply]
  simp

/-! ## Linearized differential operator -/

/-- A four-gradient. We use it for spacetime derivatives, derivatives on modes, and the
multiplication operators on plane symbols. -/
abbrev Diff4 (R : Type) [AddCommGroup R] [Module ℝ R] := Ix → (R →ₗ[ℝ] R)

section

variable {R : Type} [AddCommGroup R] [Module ℝ R]

def grade (d : Diff4 R) (h : Ten R) : Conn R :=
  fun (i, s) => d i (h s)

def vdiv (d : Diff4 R) (v : Ix → R) : R :=
  ∑ i : Ix, d i (v i)

def cdiv (d : Diff4 R) (A : Conn R) : Ten R :=
  fun s => vdiv d fun i => A (i, s)

def hdiv (d : Diff4 R) (h : Ten R) (j : Ix) : R :=
  vdiv d fun i => h (ix i j)

def box (d : Diff4 R) : R →ₗ[ℝ] R where
  toFun x := ∑ i : Ix, ∑ j : Ix, mink i j • d i (d j x)
  map_add' := by intro x y; simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [map_smul, RingHom.id_apply, smul_comm _ r, Finset.smul_sum]

def P (d : Diff4 R) (h : Ten R) : Ten R :=
  -((1/2 : ℝ) • flipTen (box d ∘ h))

def sym (d : Diff4 R) (v : Ix → R) : Ten R :=
  pack (fun i j => (1/2 : ℝ) • (d i (v j) + d j (v i))) fun i j => by rw [add_comm]

def lower (v : Ix → R) (i : Ix) : R :=
  ∑ j : Ix, mink i j • v j

def gauge (d : Diff4 R) (h : Ten R) : Ten R :=
  sym d (lower (hdiv d h))

def conn (d : Diff4 R) (h : Ten R) : Conn R :=
  -cOp (grade d h)

def Commuting (d : Diff4 R) : Prop :=
  ∀ i j x, d i (d j x) = d j (d i x)

theorem box_eq (d : Diff4 R) (x : R) :
    box d x = ∑ i : Ix, ∑ j : Ix, mink i j • d i (d j x) := rfl

theorem box_eq_spatial (d : Diff4 R) (x : R) :
    box d x = -d 0 (d 0 x) + ∑ i : Fin 3, d i.succ (d i.succ x) := by
  simp only [box_eq, mink, ite_smul, zero_smul, one_smul, neg_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte]

theorem sym_ix (d : Diff4 R) (v : Ix → R) (i j : Ix) :
    sym d v (ix i j) = (1/2 : ℝ) • (d i (v j) + d j (v i)) := pack_ix _ _ _

theorem cdiv_add (d : Diff4 R) (A T : Conn R) : cdiv d (A + T) = cdiv d A + cdiv d T := by
  funext s
  simp only [cdiv, vdiv, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem cdiv_smul (d : Diff4 R) (r : ℝ) (A : Conn R) :
    cdiv d (r • A) = r • cdiv d A := by
  funext s
  simp only [cdiv, vdiv, Pi.smul_apply, map_smul, Finset.smul_sum]

theorem cdiv_neg (d : Diff4 R) (A : Conn R) : cdiv d (-A) = -cdiv d A := by
  funext s
  simp only [cdiv, vdiv, Pi.neg_apply, map_neg, Finset.sum_neg_distrib]

theorem map_lin₀ {S I : Type} [AddCommGroup S] [Module ℝ S] [Fintype I]
    (T : R →ₗ[ℝ] S) (L : I → ℝ) (x : I → R) :
    T (lin₀ L x) = lin₀ L (T ∘ x) := by
  simp only [lin₀, map_sum, map_smul, Function.comp_apply]

theorem map_lin {S I J : Type} [AddCommGroup S] [Module ℝ S] [Fintype I]
    (T : R →ₗ[ℝ] S) (L : J → I → ℝ) (x : I → R) (j : J) :
    T (lin L x j) = lin L (T ∘ x) j :=
  map_lin₀ _ _ _

end

section

variable {R : Type} [CommRing R] [Algebra ℝ R] {d : Diff4 R}

theorem principal (hd : Commuting d) (h : Ten R) :
    -cdiv d (conn d h) - gauge d h = P d h := by
  apply ten_ext
  intro i j
  rw [conn, cdiv_neg, neg_neg]
  simp only [Pi.sub_apply, cdiv, vdiv, cOp, map_lin, P, gauge, sym_ix, Pi.smul_apply,
    Pi.neg_apply]
  simp only [cOp_ix, flipTen_ix, slice, Function.comp_apply, grade, box_eq]
  simp only [lower, hdiv, vdiv, map_sum, map_smul]
  simp only [η_smul]
  unfold Commuting at hd
  tensor_ring over ℝ [hd]

/-- Elimination at a Taylor column. -/
theorem eliminate (hd : Commuting d) (h : Ten R) (A n : Conn R) (b : Ten R)
    (hc : grade d h + (mom base A + n) = 0)
    (hr : -cdiv d A + b - gauge d h = 0) :
    A = conn d h - cOp n ∧ P d h = -(b + cdiv d (cOp n)) := by
  have ha : A = conn d h - cOp n := by
    have h1 := congrArg cOp hc
    simp only [lin_add, lin_zero, cOp_mom] at h1
    unfold conn
    calc
      A = -(cOp (grade d h)) - cOp n + (cOp (grade d h) + (A + cOp n)) := by abel
      _ = _ := by rw [h1, add_zero]
  refine ⟨ha, ?_⟩
  rw [ha, sub_eq_add_neg (conn d h), cdiv_add, cdiv_neg] at hr
  rw [← principal hd, ← add_zero (-(b + _)), ← hr]
  abel

/-! ## Nonlinear interactions -/

/-- Second-order interaction in the compatibility equation. -/
def N (a b : Diff4 R) (f g : Ten R) : Conn R :=
  (1/2 : ℝ) • (mom f (conn b g) + mom g (conn a f))

/-- Second-order source after elimination. -/
def Q (a b c : Diff4 R) (f g : Ten R) : Ten R :=
  quad (conn a f) (conn b g) + cdiv c (cOp (N a b f g))

theorem N_symm (a b : Diff4 R) (f g : Ten R) : N a b f g = N b a g f := by
  rw [N, N, add_comm]

theorem Q_symm (a b c : Diff4 R) (f g : Ten R) : Q a b c f g = Q b a c g f := by
  rw [Q, Q, N_symm, quad_symm]

/-- The cross interaction of a first column `f` with a second column `(h,A)`. -/
def cross (a : Diff4 R) (f h : Ten R) (A : Conn R) : Conn R :=
  mom f A + mom h (conn a f)

def source (a c : Diff4 R) (f h : Ten R) (A : Conn R) : Ten R :=
  (2 : ℝ) • quad (conn a f) A + cdiv c (cOp (cross a f h A))

def current (d a : Diff4 R) (g f h : Ten R) (A : Conn R) : Ix → R :=
  (fun i => pair g (slice (cOp (cross a f h A)) i)) -
    (2 : ℝ) • fun i => pair h (slice (cOp (N d a g f)) i)

def Leibniz (a b c : Diff4 R) : Prop :=
  ∀ i x y, c i (x*y) = a i x * y + x * b i y

theorem pair_add_left (x x' y : Ten R) :
    pair (x + x') y = pair x y + pair x' y := by
  simp only [pair_eq, bil₀_add_left]

theorem pair_neg_left (x y : Ten R) :
    pair (-x) y = -pair x y := by
  simp only [pair_eq, bil₀_neg_left]

theorem pair_smul_left (r : ℝ) (x y : Ten R) :
    pair (r • x) y = r • pair x y := by
  simp only [pair_eq, bil₀_smul_left]

theorem pair_add_right (x y y' : Ten R) :
    pair x (y + y') = pair x y + pair x y' := by
  simp only [pair_eq, bil₀_add_right]

theorem pair_neg_right (x y : Ten R) :
    pair x (-y) = -pair x y := by
  simp only [pair_eq, bil₀_neg_right]

theorem pair_smul_right (r : ℝ) (x y : Ten R) :
    pair x (r • y) = r • pair x y := by
  simp only [pair_eq, bil₀_smul_right]

theorem pair3_add_left (x x' y : Conn R) :
    pair3 (x + x') y = pair3 x y + pair3 x' y := by
  simp only [pair3_eq, bil₀_add_left]

theorem pair3_neg_left (x y : Conn R) :
    pair3 (-x) y = -pair3 x y := by
  simp only [pair3_eq, bil₀_neg_left]

theorem pair3_smul_left (r : ℝ) (x y : Conn R) :
    pair3 (r • x) y = r • pair3 x y := by
  simp only [pair3_eq, bil₀_smul_left]

theorem pair3_add_right (x y y' : Conn R) :
    pair3 x (y + y') = pair3 x y + pair3 x y' := by
  simp only [pair3_eq, bil₀_add_right]

theorem pair3_neg_right (x y : Conn R) :
    pair3 x (-y) = -pair3 x y := by
  simp only [pair3_eq, bil₀_neg_right]

theorem pair3_smul_right (r : ℝ) (x y : Conn R) :
    pair3 x (r • y) = r • pair3 x y := by
  simp only [pair3_eq, bil₀_smul_right]

theorem vdiv_add (d : Diff4 R) (u v : Ix → R) :
    vdiv d (u + v) = vdiv d u + vdiv d v := by
  simp only [vdiv, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem vdiv_sub (d : Diff4 R) (u v : Ix → R) :
    vdiv d (u - v) = vdiv d u - vdiv d v := by
  simp only [vdiv, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem vdiv_smul (d : Diff4 R) (r : ℝ) (u : Ix → R) :
    vdiv d (r • u) = r • vdiv d u := by
  simp only [vdiv, Pi.smul_apply, map_smul, Finset.smul_sum]

theorem vdiv_pair {a b c : Diff4 R} (h : Leibniz a b c)
    (g : Ten R) (W : Conn R) :
    vdiv c (fun i => pair g (slice W i)) =
      pair3 (grade a g) W + pair g (cdiv b W) := by
  unfold Leibniz at h
  simp only [vdiv, pair3, pair, slice, grade, cdiv, map_sum, h]
  tensor_ring over ℝ

theorem vdiv_cOp {a b c : Diff4 R} (h : Leibniz a b c)
    (g : Ten R) (W : Conn R) :
    vdiv c (fun i => pair g (slice (cOp W) i)) =
      -pair3 W (conn a g) + pair g (cdiv b (cOp W)) := by
  rw [vdiv_pair h, pair_cOp, conn, pair3_neg_right, neg_neg]

/-- Key variational symmetry. The interaction of the second column with a first
column field transfers to one between the two first column fields. -/
theorem transfer {a b c d e r : Diff4 R} (h₁ : Leibniz d c r) (h₂ : Leibniz b e r)
    (g f h : Ten R) (A n : Conn R)
    (ha : A = conn b h - cOp n) :
    pair g (source a c f h A) =
      2 * pair h (Q d a e g f) - 2 * pair3 n (cOp (N d a g f)) +
        vdiv r (current d a g f h A) := by
  have hc : conn b h = A + cOp n := by rw [ha, sub_add_cancel]
  rw [source, Q, current, vdiv_sub, vdiv_smul, vdiv_cOp h₁, vdiv_cOp h₂,
    hc, pair3_add_right, pair_cOp (N d a g f)]
  simp only [pair_add_right, pair_smul_right, N, cross, pair3_add_left, pair3_smul_left, pair_mom]
  rw [quad_symm A (conn d g), quad_symm (conn a f) (conn d g)]
  tensor_ring over ℝ

/-! ### Plane symbols -/

def symbol (q : Ix → R) : Diff4 R :=
  fun i => LinearMap.mul ℝ R (q i)

theorem symbol_apply (q : Ix → R) (i : Ix) (x : R) :
    symbol q i x = q i * x := rfl

theorem conn_symbol (s : R) (q : Ix → R) (h : Ten R) :
    conn (symbol (s • q)) h = s • connSymb q h := by
  have e : grade (symbol (s • q)) h = s • tensor q h := by
    funext ⟨k, t⟩
    exact mul_assoc s (q k) (h t)
  simp only [conn, e, connSymb, lin_smul, smul_neg]

theorem Q_collinear (a b c : R) {q : Ix → R} {h g : Ten R}
    (hq : Null q) (hh : Transverse q h) (hg : Transverse q g) (i j : Ix) :
    Q (symbol (a • q)) (symbol (b • q)) (symbol (c • q)) h g (ix i j) =
      a * b * ((1/4 : ℝ) • (q i * q j * pair h (flipTen g))) := by
  simp only [Q, N, conn_symbol, bil_smul_left, bil_smul_right, lin_add, lin_smul]
  simp only [Pi.add_apply, Pi.smul_apply, cdiv, vdiv, symbol_apply]
  simp only [quad_collinear hq hh hg]
  tensor_ring! over ℝ [mom_collinear hq hh hg, mom_collinear hq hg hh]

end

/-! ## Algebra of smooth complex fields

This keeps the equations and integral identities algebraic while still working with
actual smooth fields.
-/

open scoped ContDiff

section

def smoothAlgebra (n : ℕ) : Subalgebra ℝ (V n → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro _ _ hf hg
    exact hf.add hg
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro _ _ hf hg
    exact hf.mul hg
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : V n => algebraMap ℝ ℂ r)
    exact contDiff_const

def Sm (n : ℕ) := ↥(smoothAlgebra n)

namespace Sm
open Extensions

variable {n : ℕ}

instance : CommRing (Sm n) := inferInstanceAs (CommRing ↥(smoothAlgebra n))
instance : Algebra ℝ (Sm n) := inferInstanceAs (Algebra ℝ ↥(smoothAlgebra n))

def toFun (f : Sm n) : V n → ℂ := f.1

instance : CoeFun (Sm n) (fun _ => V n → ℂ) := ⟨toFun⟩

def make (f : V n → ℂ) (h : ContDiff ℝ ∞ f) : Sm n := ⟨f, h⟩

theorem smooth (f : Sm n) : ContDiff ℝ ∞ (fun x => f x) := f.2

theorem diff (f : Sm n) (x : V n) : DifferentiableAt ℝ (fun y => f y) x :=
  f.smooth.differentiable (by simp) x

theorem ext {f g : Sm n} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

@[simp]
theorem make_apply (f : V n → ℂ) (h : ContDiff ℝ ∞ f) (x : V n) :
    (make f h) x = f x := rfl

@[simp]
theorem add_apply (f g : Sm n) (x : V n) : (f + g) x = f x + g x := rfl

@[simp]
theorem mul_apply (f g : Sm n) (x : V n) : (f * g) x = f x * g x := rfl

@[simp]
theorem neg_apply (f : Sm n) (x : V n) : (-f) x = -f x := rfl

@[simp]
theorem sub_apply (f g : Sm n) (x : V n) : (f - g) x = f x - g x := rfl

@[simp]
theorem zero_apply (x : V n) : (0 : Sm n) x = 0 := rfl

@[simp]
theorem one_apply (x : V n) : (1 : Sm n) x = 1 := rfl

@[simp]
theorem smul_apply (r : ℝ) (f : Sm n) (x : V n) : (r • f) x = r • f x := rfl

def evalL (x : V n) : Sm n →ₗ[ℝ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sum_apply {I : Type} (s : Finset I) (f : I → Sm n) (x : V n) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (evalL x) f s

theorem lin₀_apply {I : Type} [Fintype I] (L : I → ℝ) (f : I → Sm n) (x : V n) :
    lin₀ L f x = lin₀ L fun i => f i x := map_lin₀ (evalL x) _ _

def konst (z : ℂ) : Sm n := make (fun _ => z) contDiff_const

@[simp]
theorem konst_apply (z : ℂ) (x : V n) : konst z x = z := rfl

instance : Star (Sm n) :=
  ⟨fun f => make (fun x => star (f x)) (Complex.conjCLE.contDiff.comp f.smooth)⟩

@[simp]
theorem star_apply (f : Sm n) (x : V n) : (star f) x = star (f x) := rfl

instance : StarRing (Sm n) where
  star_involutive f := ext fun x => star_star (f x)
  star_mul f g := ext fun x => star_mul (f x) (g x)
  star_add f g := ext fun x => star_add (f x) (g x)

instance : StarModule ℝ (Sm n) where
  star_smul r f := ext fun x => star_smul r (f x)

/-- Partial differentiation on the field algebra. -/
def diffOp (i : Fin n) : Sm n →ₗ[ℝ] Sm n where
  toFun f := make (pd i f) (f.smooth.pd i (by simp))
  map_add' f g := ext fun x => pd_fun_add (f.diff x) (g.diff x)
  map_smul' r f := ext fun x => pd_fun_const_smul r

theorem diffOp_apply (i : Fin n) (f : Sm n) (x : V n) :
    diffOp i f x = pd i f x := rfl

theorem diffOp_mul (i : Fin n) (f g : Sm n) :
    diffOp i (f * g) = diffOp i f * g + f * diffOp i g :=
  ext fun x => pd_fun_mul (f.diff x) (g.diff x)

theorem diffOp_konst (i : Fin n) (z : ℂ) :
    diffOp i (konst z) = 0 :=
  ext fun _ => pd_const _

theorem diffOp_comm (i j : Fin n) (f : Sm n) :
    diffOp i (diffOp j f) = diffOp j (diffOp i f) :=
  ext fun _ => pd_comm (f.smooth.contDiffAt.of_le (by decide)) _ _

theorem diffOp_star (i : Fin n) (f : Sm n) :
    diffOp i (star f) = star (diffOp i f) :=
  ext fun x => pd_clm_comp Complex.conjCLE.toContinuousLinearMap (f.diff x)

end Sm

end

abbrev Wave := Sm 3

/-! ## With variation -/

def Var (R : Type) := DualNumber R

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

instance : CommRing (Var R) := inferInstanceAs (CommRing (DualNumber R))

instance : Algebra ℝ (Var R) := inferInstanceAs (Algebra ℝ (DualNumber R))

/-- Projection on base (`false`) and variation (`true`). -/
def part (j : Bool) : Var R →ₗ[ℝ] R where
  toFun p := match j with | false => p.1 | true => p.2
  map_add' _ _ := by cases j <;> rfl
  map_smul' _ _ := by cases j <;> rfl

theorem var_ext {x y : Var R} (h : ∀ j, part j x = part j y) : x = y :=
  Prod.ext (h false) (h true)

@[simp]
theorem base_mul (x y : Var R) :
    part false (x * y) = part false x * part false y := rfl

@[simp]
theorem var_mul (x y : Var R) :
    part true (x * y) = part false x * part true y + part true x * part false y := rfl

def withVar (f : Bool → R) : Var R := ⟨f false, f true⟩

@[simp]
theorem part_withVar (f : Bool → R) (j : Bool) : part j (withVar f) = f j := by
  cases j <;> rfl

def varMap (T : R →ₗ[ℝ] S) : Var R →ₗ[ℝ] Var S where
  toFun x := withVar fun j => T (part j x)
  map_add' _ _ := var_ext fun _ => by simp only [part_withVar, map_add]
  map_smul' _ _ := var_ext fun _ => by simp only [part_withVar, map_smul, RingHom.id_apply]

@[simp]
theorem part_varMap (T : R →ₗ[ℝ] S) (j : Bool) (x : Var R) :
    part j (varMap T x) = T (part j x) := part_withVar _ j

def varDiff (d : Diff4 R) : Diff4 (Var R) := fun i => varMap (d i)

@[simp]
theorem part_varDiff (d : Diff4 R) (j : Bool) (i : Ix) (x : Var R) :
    part j (varDiff d i x) = d i (part j x) := part_varMap _ j x

theorem Commuting.var {d : Diff4 R} (h : Commuting d) :
    Commuting (varDiff d) := by
  intro i j x
  exact var_ext fun _ => by simp only [part_varDiff]; apply h

theorem Leibniz.var {a b c : Diff4 R} (h : Leibniz a b c) :
    Leibniz (varDiff a) (varDiff b) (varDiff c) := by
  unfold Leibniz at h
  intro i x y
  apply var_ext
  rintro (_ | _) <;> simp only [part_varDiff, base_mul, map_add, h, var_mul]
  abel

theorem part_box (d : Diff4 R) (j : Bool) (x : Var R) :
    part j (box (varDiff d) x) = box d (part j x) := by
  simp only [box_eq, map_sum, map_smul, part_varDiff]

variable [StarRing R]

instance : Star (Var R) := ⟨fun x => ⟨star x.1, star x.2⟩⟩

@[simp]
theorem part_star (x : Var R) (j : Bool) :
    part j (star x) = star (part j x) := by cases j <;> rfl

instance : StarRing (Var R) where
  star_involutive x := var_ext fun _ => by simp only [part_star, star_star]
  star_add _ _ := var_ext fun _ => by simp only [part_star, map_add, star_add]
  star_mul x y := by
    apply var_ext
    rintro (_ | _) <;> simp only [part_star, base_mul, var_mul, star_mul, star_add]
    rw [add_comm]

instance [StarModule ℝ R] : StarModule ℝ (Var R) where
  star_smul _ _ := var_ext fun _ => by simp only [part_star, map_smul, star_smul]

end

/-! ## Linearly tracking the calculations

To apply formulas in various settings while keeping e.g. a plane-symbol representation,
we use linear relations on scalars that automatically respect all of our operations,
given their rules for multiplication and differentiation.
-/

structure Tracking (R S T : Type) [AddCommGroup R] [Module ℝ R]
    [AddCommGroup S] [Module ℝ S] where
  rel : R → (T → S) → Prop
  zero : rel 0 0
  add : ∀ {x y f g}, rel x f → rel y g → rel (x + y) fun t => f t + g t
  smul : ∀ (r : ℝ) {x f}, rel x f → rel (r • x) fun t => r • f t

namespace Tracking

variable {R S T I J K : Type}

section

variable [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]

def Arr (r : Tracking R S T) (x : I → R) (f : T → I → S) : Prop :=
  ∀ i, r.rel (x i) fun t => f t i

theorem Arr.add {r : Tracking R S T} {x y : I → R} {f g : T → I → S}
    (hx : r.Arr x f) (hy : r.Arr y g) : r.Arr (x + y) fun t => f t + g t :=
  fun i => r.add (hx i) (hy i)

theorem Arr.smul {r : Tracking R S T} {x : I → R} {f : T → I → S}
    (hx : r.Arr x f) (a : ℝ) : r.Arr (a • x) fun t => a • f t :=
  fun i => r.smul a (hx i)

theorem neg (r : Tracking R S T) {x : R} {f : T → S} (hx : r.rel x f) :
    r.rel (-x) (fun t => -f t) := by
  simpa only [neg_one_smul] using r.smul (-1) hx

theorem Arr.neg {r : Tracking R S T} {x : I → R} {f : T → I → S}
    (hx : r.Arr x f) : r.Arr (-x) fun t => -f t :=
  fun i => r.neg (hx i)

theorem sum (r : Tracking R S T) (s : Finset I) {x : I → R} {f : T → I → S}
    (h : ∀ i, r.rel (x i) fun t => f t i) :
    r.rel (∑ i ∈ s, x i) (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact r.zero
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact r.add (h i) ih

variable {r : Tracking R S T}

theorem Arr.lin₀ [Fintype I] {x : I → R} {f : T → I → S}
    (hx : r.Arr x f) (L : I → ℝ) :
    r.rel (lin₀ L x) (fun t => lin₀ L (f t)) :=
  r.sum _ fun i => r.smul (L i) (hx i)

theorem Arr.lin [Fintype I] {x : I → R} {f : T → I → S}
    (hx : r.Arr x f) (L : J → I → ℝ) :
    r.Arr (lin L x) (fun t => lin L (f t)) :=
  fun j => hx.lin₀ (L j)

def Diff (r : Tracking R S T) (d : Diff4 R) (e : T → Diff4 S) : Prop :=
  ∀ i {x f}, r.rel x f → r.rel (d i x) (fun t => e t i (f t))

variable {d : Diff4 R} {e : T → Diff4 S}

theorem Diff.vdiv (h : r.Diff d e) {v : Ix → R} {w : T → Ix → S}
    (hv : r.Arr v w) : r.rel (vdiv d v) (fun t => vdiv (e t) (w t)) :=
  r.sum _ fun i => h i (hv i)

theorem Diff.cdiv (h : r.Diff d e) {A : Conn R} {B : T → Conn S}
    (ha : r.Arr A B) : r.Arr (cdiv d A) (fun t => cdiv (e t) (B t)) :=
  fun s => h.vdiv fun i => ha (i, s)

theorem Diff.hdiv (h : r.Diff d e) {f : Ten R} {g : T → Ten S}
    (hf : r.Arr f g) : r.Arr (hdiv d f) (fun t => hdiv (e t) (g t)) :=
  fun j => h.vdiv fun i => hf (ix i j)

theorem Diff.grade (h : r.Diff d e) {f : Ten R} {g : T → Ten S}
    (hf : r.Arr f g) : r.Arr (grade d f) (fun t => grade (e t) (g t)) :=
  fun (i, s) => h i (hf s)

theorem Diff.conn (h : r.Diff d e) {f : Ten R} {g : T → Ten S}
    (hf : r.Arr f g) : r.Arr (conn d f) (fun t => conn (e t) (g t)) :=
  ((h.grade hf).lin _).neg

theorem Diff.box (h : r.Diff d e) {x : R} {f : T → S} (hx : r.rel x f) :
    r.rel (box d x) (fun t => box (e t) (f t)) :=
  r.sum Finset.univ fun i => r.sum Finset.univ fun j => r.smul (mink i j) (h i (h j hx))

theorem Diff.P (h : r.Diff d e) {f : Ten R} {g : T → Ten S}
    (hf : r.Arr f g) : r.Arr (P d f) (fun t => P (e t) (g t)) := by
  have hbox : r.Arr (Calc.box d ∘ f) (fun t => Calc.box (e t) ∘ (g t)) :=
    fun s => h.box (hf s)
  exact ((hbox.lin _).smul _).neg

end

variable [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

def ProdRule (r s t : Tracking R S T) : Prop :=
  ∀ ⦃x y f g⦄, r.rel x f → s.rel y g → t.rel (x * y) (fun i => f i * g i)

namespace ProdRule

variable {r s t : Tracking R S T}

theorem symm (h : ProdRule r s t) : ProdRule s r t := by
  intro x y f g hx hy
  rw [mul_comm]
  simp only [mul_comm (f _)]
  exact h hy hx

theorem bil₀ [Fintype I] [Fintype J] (h : ProdRule r s t) {x : I → R} {y : J → R}
    {f : T → I → S} {g : T → J → S}
    (B : I × J → ℝ) (hx : r.Arr x f) (hy : s.Arr y g) :
    t.rel (bil₀ B x y) (fun i => bil₀ B (f i) (g i)) :=
  Arr.lin₀ (fun p : I × J => h (hx p.1) (hy p.2)) B

theorem bil [Fintype I] [Fintype J] (h : ProdRule r s t) {x : I → R} {y : J → R}
    {f : T → I → S} {g : T → J → S}
    (B : K → I × J → ℝ) (hx : r.Arr x f) (hy : s.Arr y g) :
    t.Arr (Palatini.bil B x y) (fun i => Palatini.bil B (f i) (g i)) :=
  fun k => h.bil₀ (B k) hx hy

variable {a b c : Diff4 R} {a' b' c' : T → Diff4 S}
  {f g : Ten R} {f' g' : T → Ten S}

theorem N (h : ProdRule r s t)
    (ha : r.Diff a a') (hb : s.Diff b b')
    (hf : r.Arr f f') (hg : s.Arr g g') :
    t.Arr (N a b f g) (fun i => N (a' i) (b' i) (f' i) (g' i)) :=
  ((h.bil momCoeff hf (hb.conn hg)).add (h.symm.bil momCoeff hg (ha.conn hf))).smul _

theorem Q (h : ProdRule r s t)
    (ha : r.Diff a a') (hb : s.Diff b b') (hc : t.Diff c c')
    (hf : r.Arr f f') (hg : s.Arr g g') :
    t.Arr (Q a b c f g) (fun i => Q (a' i) (b' i) (c' i) (f' i) (g' i)) :=
  (h.bil quadCoeff (ha.conn hf) (hb.conn hg)).add
    (hc.cdiv ((h.N ha hb hf hg).lin invCoeff))

end ProdRule

end Tracking

/-! ## Mode calculus -/

open Sm

/-- Derivatives at harmonic `k`. -/
def md (k : ℤ) : Diff4 Wave :=
  Fin.cases (LinearMap.mul ℝ Wave (konst (Complex.I * k))) diffOp

theorem md_zero (k : ℤ) (x : Wave) :
    md k 0 x = konst (Complex.I * k) * x := rfl

theorem md_succ (k : ℤ) (i : Fin 3) :
    md k i.succ = diffOp i :=
  Fin.cases_succ ..

theorem md_comm (k : ℤ) : Commuting (md k) := by
  intro i j x
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rw [md_succ, md_zero, md_zero, diffOp_mul, diffOp_konst, zero_mul, zero_add]
  · rw [md_succ, md_zero, md_zero, diffOp_mul, diffOp_konst, zero_mul, zero_add]
  · rw [md_succ, md_succ, diffOp_comm]

theorem md_leibniz {k l m : ℤ} (he : k + l = m) :
    Leibniz (md k) (md l) (md m) := by
  subst m
  intro i x y
  cases i using Fin.cases
  · simp only [md_zero]
    apply Sm.ext
    intro v
    simp only [mul_apply, add_apply, konst_apply, Int.cast_add]
    ring
  · simp only [md_succ]
    exact diffOp_mul _ _ _

theorem md_star (k : ℤ) (i : Ix) (x : Wave) :
    md (-k) i (star x) = star (md k i x) := by
  cases i using Fin.cases
  · apply Sm.ext
    intro v
    simp [md_zero]
  · simp only [md_succ]
    exact diffOp_star _ _

theorem box_md (k : ℤ) (f : Wave) (x : V 3) :
    box (md k) f x = (∑ i, pd i (pd i f) x) + (k : ℂ)^2 * f x := by
  rw [box_eq_spatial, add_comm]
  simp only [md_zero, md_succ, add_apply, sum_apply, diffOp_apply, neg_apply,
    mul_apply, konst_apply]
  congr 1
  calc
    _ = -(Complex.I^2 * ((k : ℂ)^2 * f x)) := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul, neg_neg]

theorem vdiv_md_zero (v : Ix → Wave) :
    vdiv (md 0) v = ∑ i : Fin 3, diffOp i (v i.succ) := by
  have h : md 0 0 (v 0) = 0 := by
    apply Sm.ext; intro; simp [md_zero]
  rw [vdiv, Fin.sum_univ_succ, h, zero_add]
  simp only [md_succ]

section

variable {R : Type} [CommRing R] [Algebra ℝ R] [StarRing R] [StarModule ℝ R]

def StarRelated (d d' : Diff4 R) : Prop :=
  ∀ i x, d' i (star x) = star (d i x)

omit [StarModule ℝ R] in
theorem StarRelated.var {d d' : Diff4 R} (h : StarRelated d d') :
    StarRelated (varDiff d) (varDiff d') := by
  intro i x
  apply var_ext
  intro j
  simp only [part_varDiff, part_star]
  apply h

private def starTrack : Tracking R R Unit where
  rel x f := star x = f ()
  zero := star_zero _
  add hx hy := by rw [star_add, hx, hy]
  smul r _ _ hx := by rw [star_smul, hx, star_trivial]

private theorem star_prod :
    (starTrack (R := R)).ProdRule starTrack starTrack := by
  intro x y f g hx hy
  change star (x * y) = f () * g ()
  rw [star_mul, show star x = _ from hx, show star y = _ from hy, mul_comm]

private theorem star_diff {d d' : Diff4 R} (h : StarRelated d d') :
    starTrack.Diff d (fun _ => d') := by
  intro i x f hx
  change star (d i x) = d' i (f ())
  rw [← h, show star x = _ from hx]

private theorem star_arr {I : Type} (x : I → R) :
    starTrack.Arr x (fun _ => star x) :=
  fun _ => rfl

theorem star_lin₀ {I : Type} [Fintype I] (L : I → ℝ) (x : I → R) :
    star (lin₀ L x) = lin₀ L (star x) :=
  (star_arr x).lin₀ L

theorem star_lin {I J : Type} [Fintype I] (L : J → I → ℝ) (x : I → R) :
    star (lin L x) = lin L (star x) :=
  funext fun j => star_lin₀ (L j) x

theorem star_bil₀ {I J : Type} [Fintype I] [Fintype J] (B : I × J → ℝ)
    (x : I → R) (y : J → R) :
    star (bil₀ B x y) = bil₀ B (star x) (star y) :=
  star_prod.bil₀ B (star_arr x) (star_arr y)

theorem star_pair (x y : Ten R) : star (pair x y) = pair (star x) (star y) := by
  simp only [pair_eq, star_bil₀]

theorem star_pair3 (x y : Conn R) : star (pair3 x y) = pair3 (star x) (star y) := by
  simp only [pair3_eq, star_bil₀]

variable {a b c a' b' c' : Diff4 R}

theorem star_conn (ha : StarRelated a a') (f : Ten R) :
    star (conn a f) = conn a' (star f) :=
  funext fun p => (star_diff ha).conn (star_arr f) p

theorem star_N (ha : StarRelated a a') (hb : StarRelated b b') (f g : Ten R) :
    star (N a b f g) = N a' b' (star f) (star g) :=
  funext fun p => star_prod.N (star_diff ha) (star_diff hb) (star_arr f) (star_arr g) p

theorem star_Q (ha : StarRelated a a') (hb : StarRelated b b')
    (hc : StarRelated c c') (f g : Ten R) :
    star (Q a b c f g) = Q a' b' c' (star f) (star g) :=
  funext fun p => star_prod.Q (star_diff ha) (star_diff hb) (star_diff hc)
    (star_arr f) (star_arr g) p

end

theorem md_starRelated {k l : ℤ} (h : -k = l) : StarRelated (md k) (md l) := by
  subst l; exact md_star k

abbrev DW := Var Wave

abbrev kd (k : ℤ) : Diff4 DW := varDiff (md k)

theorem kd_starRelated {k l : ℤ} (h : -k = l) : StarRelated (kd k) (kd l) :=
  (md_starRelated h).var

/-! ## The two interaction channels

Pairs are either same-sign, producing mode 2, or mixed-sign, producing mode 0.
Here the first slot always has positive sign, and `sign` applies to the second.
-/

inductive Channel where
  | same
  | mixed
  deriving DecidableEq

namespace Channel

def sign : Channel → ℤ
  | same => 1
  | mixed => -1

/-- Second harmonic frequency (2 or 0). -/
def k (s : Channel) : ℤ := 1 + s.sign

def weight : Channel → ℝ
  | same => 1
  | mixed => 2

/-- Conjugate in the mixed channel. -/
def mate {R : Type} [Star R] (s : Channel) (x : R) : R :=
  match s with
  | same => x
  | mixed => star x

variable (s : Channel)

/-- Interaction in equation for the second column. -/
abbrev Q₂ (f : Ten DW) :=
  Q (kd 1) (kd s.sign) (kd s.k) f (s.mate f)

abbrev N₂ (f : Ten DW) :=
  N (kd 1) (kd s.sign) f (s.mate f)

def n₂ (f : Ten DW) : Conn DW :=
  s.weight • s.N₂ f

/-- Second column connection given second column field. -/
def A₂ (f h : Ten DW) : Conn DW :=
  conn (kd s.k) h - cOp (s.n₂ f)

/-- Interaction in equation for the third column. -/
def src (f h : Ten DW) : Ten DW :=
  source (kd (-s.sign)) (kd 1) (star (s.mate f)) h (s.A₂ f h)

def testCurrent (f g h : Ten DW) : Ix → DW :=
  current (kd (-1)) (kd (-s.sign)) (star g) (star (s.mate f)) h (s.A₂ f h)

def testQ (f g : Ten DW) : Ten DW :=
  Q (kd 1) (kd s.sign) (kd s.k) g (s.mate f) +
    Q (kd 1) (kd s.sign) (kd s.k) f (s.mate g)

def testN (f g : Ten DW) : Conn DW :=
  N (kd 1) (kd s.sign) g (s.mate f) +
    N (kd 1) (kd s.sign) f (s.mate g)

private theorem src_pair (f g h : Ten DW) :
    pair (star g) (s.src f h) =
      2 * pair h (star (Q (kd 1) (kd s.sign) (kd s.k) g (s.mate f))) -
      2 * pair3 (s.n₂ f) (cOp (star (N (kd 1) (kd s.sign) g (s.mate f)))) +
      vdiv (kd 0) (s.testCurrent f g h) := by
  rw [star_Q (md_starRelated rfl).var (md_starRelated rfl).var (md_starRelated rfl).var,
    star_N (md_starRelated rfl).var (md_starRelated rfl).var]
  unfold src testCurrent
  exact transfer (a := kd (-s.sign)) (md_leibniz (k := -1) (l := 1) (m := 0) rfl).var
    (md_leibniz (add_neg_cancel s.k)).var (star g) (star (s.mate f)) h (s.A₂ f h) (s.n₂ f) rfl

theorem sign_same : same.sign = 1 := rfl
theorem sign_mixed : mixed.sign = -1 := rfl
theorem k_same : same.k = 2 := rfl
theorem k_mixed : mixed.k = 0 := rfl

attribute [local irreducible] md

theorem mixed_Q (f g : Ten DW) :
    star (Q (kd 1) (kd (-1)) (kd 0) f (star g)) =
      Q (kd 1) (kd (-1)) (kd 0) g (star f) := by
  rw [star_Q (kd_starRelated rfl) (kd_starRelated (neg_neg _)) (kd_starRelated (neg_zero)),
    star_star, Q_symm]

theorem mixed_N (f g : Ten DW) :
    star (N (kd 1) (kd (-1)) f (star g)) =
      N (kd 1) (kd (-1)) g (star f) := by
  rw [star_N (kd_starRelated rfl) (kd_starRelated (neg_neg _)), star_star, N_symm]

theorem mixed_n₂ (f : Ten DW) : star (mixed.n₂ f) = mixed.n₂ f := by
  rw [n₂, star_smul, star_trivial, N₂, mate, sign_mixed, mixed_N]

/-- Transfer the interaction to second-order expressions. Any additive functional
invariant under conjugation can be applied; e.g. real part of variation, paired
with a spatial cutoff. -/
theorem transfer_test (T : DW →ₗ[ℝ] ℝ) (ht : ∀ x, T (star x) = T x)
    (f g h : Ten DW) (hh : s = mixed → star h = h) :
    T (pair (star g) (s.src f h)) =
      T (pair h (star (s.testQ f g))) -
      T (pair3 (s.n₂ f) (cOp (star (s.testN f g)))) +
      T (vdiv (kd 0) (s.testCurrent f g h)) := by
  have hQ :
      T (pair h (star (Q (kd 1) (kd s.sign) (kd s.k) g (s.mate f)))) =
      T (pair h (star (Q (kd 1) (kd s.sign) (kd s.k) f (s.mate g)))) := by
    cases s with
    | same => simp only [sign_same, mate]; rw [Q_symm]
    | mixed =>
      simp only [sign_mixed, k_mixed, mate]
      rw [← ht, star_pair, hh rfl, star_star, mixed_Q]
  have hN :
      T (pair3 (s.n₂ f) (cOp (star (N (kd 1) (kd s.sign) g (s.mate f))))) =
      T (pair3 (s.n₂ f) (cOp (star (N (kd 1) (kd s.sign) f (s.mate g))))) := by
    cases s with
    | same => simp only [sign_same, mate]; rw [N_symm]
    | mixed =>
      simp only [sign_mixed, mate, cOp]
      rw [← ht, star_pair3, mixed_n₂, star_lin, star_star, mixed_N]
  rw [src_pair]
  simp only [testQ, testN, star_add, lin_add, pair_add_right, pair3_add_right,
    two_mul, map_add, map_sub, hQ, hN]

end Channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc
