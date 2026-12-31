module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame.DiracProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Chiral calculation

Algebra for the Weyl-Cartan projection argument. We work in the right
frame, notation of `Dirac` and `Flux`. Here is the motivation and how
the calculation will be used.

* A skew pair projects to `sel χ b` in each chirality `χ`.
  We project curvature tensors on the **first** pair.
* The forms of the argument have values in skew pairs. For a
  three-form, we encode its projected components:
  `s` on `1,2,3` and the columns of `r` on `0,(fstC i).succ,(sndC i).succ`.
* For the source three-form of `WCart.current`, these are `curS` and
  `curR`. The right hand side `b` of the chiral equation is
  `(χ sym(r), χ s)`; see `rhs`. With Bianchi on the source we will
  have Cotton tensor symmetries `Hook` of the input to `rhs`, which
  lets us recover r as `-χ • fullR χ b`. See `Hook.rhs_R`.
* The exterior derivative on the forms uses a correction `twist` on
  the skew-pair values. This includes terms involving a vector `x`
  (spatial components of `dz/z`). `sel_twist`: for each chirality
  this takes the form of a connection `shift` acting on the projected
  values.
* The term contributing to `s`, `r` from the left hand side of the
  chiral equation comes from this exterior derivative on the Weyl tensor.
  To see what we calculate, write `c` for the chiral Weyl field. On
  `0,i.succ` the projected two-form gives column `i` of `c`; on
  `(fstC i).succ,(sndC i).succ`, column `i` of `χ • c`. Thus in
  taking exterior derivative

  * for `s` take the divergence of `χ • c` (contract second slot) using
    shifted derivatives;
  * for `r` take time derivative of `χ • c` minus curl of `c` (second
    slot) using shifted derivatives.

  `dirac_s`, `dirac_r` identify these as `χ • D.2` and `χ • fullR χ D`
  for `D` the `dirac` of `c`. Note the vector `x` drops out. Thus the
  chiral equation `D = b` will correspond to cancellation with the
  source three-form.
* `compat_shift`: corresponding calculation for the exterior derivative
  of a three-form, leading to the compatibility equation.
* Boundary calculations: `Hook.flux_match` for matching the normal symbol
  of `compat`; `reflects_chiral` for matching the unknowns. Also
  `border_pack` for orthogonal covariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped TensorLinear TensorRing.Gen

open Matrix
open Collar (M4 V4 put block)
open Hyp (η4)

variable {E : Type} [Field E]

/-! ## Projection of spacetime pairs -/

def el (b : M4 E) : V3 E := fun i => b 0 i.succ

def mag (b : M4 E) : V3 E := fun i => b (fstC i).succ (sndC i).succ

/-- Chiral components. -/
def sel (χ : E) (b : M4 E) : V3 E := el b - χ • mag b

variable {χ : E} {b : M4 E}

theorem sel_add (b c : M4 E) : sel χ (b+c) = sel χ b + sel χ c := by
  ext; simp [sel, el, mag]; ring

theorem sel_smul (r : E) (b : M4 E) : sel χ (r • b) = r • sel χ b := by
  ext; simp [sel, el, mag]; ring

theorem pair_skew (hb : bᵀ = -b) (a d) : b a d = -b d a :=
  congrFun (congrFun hb d) a

variable [CharZero E]

theorem mag_pair (hb : bᵀ = -b) (i : Fin 3) :
    mag b i =
      (∑ j, ∑ k, eps E i j k * b j.succ k.succ) / 2 := by
  rw [mag, eps_sum]
  tensor_ring! [pair_skew hb]

theorem sp_mag (hb : bᵀ = -b) (i j : Fin 3) :
    b i.succ j.succ = ∑ k, eps E k i j * mag b k :=
  skew_space (fun i j => b i.succ j.succ) (fun _ _ => pair_skew hb ..) i j

theorem sel_zero (hb : bᵀ = -b) (hχ : χ ^ 2 = -1)
    (h : sel χ b = 0) (g : sel (-χ) b = 0) : b = 0 := by
  have e : el b = 0 := by tensor_linear unfolding [sel] [h, g]
  have m : mag b = 0 := by
    calc
      _ = -χ • (χ • mag b) := by tensor_linear [hχ]
      _ = 0 := by tensor_linear unfolding [sel] [h => [1], e]
  ext
  apply pair_ext b (0 : M4 E) (pair_skew hb) (by simp) (congrFun e) (congrFun m)

/-- Weyl tensor fixing last pair. -/
def leaf (W : R4 E) (a b : Fin 4) : M4 E := of fun c d => W c d a b

omit [CharZero E] in
theorem sel_leaf_t (W : R4 E) (j : Fin 3) :
    sel χ (leaf W 0 j.succ) = (chiral χ W).col j := rfl

theorem sel_leaf_s {W : R4 E} (hW : IsW W) (hχ : χ ^ 2 = -1) (j : Fin 3) :
    sel χ (leaf W (fstC j).succ (sndC j).succ) = χ • (chiral χ W).col j := by
  change (crossBlock W).col j - χ • (spaceBlock W).col j = _
  have w := whole_of_isW hW
  obtain ⟨-, m, s⟩ := w.characterize.mp hW
  rw [s, w.cross_eq, m.1]
  tensor_linear unfolding [chiral] [hχ]

/-! ## Change of connection -/

/-- Infinitesimal boost/rotation acting on a spacetime pair. -/
def spinPair (A b : M4 E) : M4 E := A * b + b * Aᵀ

theorem spinPair_skew (A : M4 E) (h : bᵀ = -b) :
    (spinPair A b)ᵀ = -spinPair A b := by
  tensor_linear unfolding [spinPair] [h]

/-- Cross product matrix, `y ↦ x × y`. -/
def ax (x : V3 E) : M3 E :=
  of fun i k => ∑ j, eps E i j k * x j

def boost (x : V3 E) : M4 E := block 0 x x 0
def rotation (r : M3 E) : M4 E := block 0 0 0 r

theorem sum4 {G : Type} [AddCommMonoid G] (f : Fin 4 → G) :
    ∑ a, f a = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

theorem el_boost (h : bᵀ = -b) (x : V3 E) :
    el (spinPair (boost x) b) = -(ax x *ᵥ mag b) := by
  have z : b 0 0 = 0 := by tensor_linear [h]
  ext i
  simp [el, spinPair, boost, mul_apply, sum4, Collar.put_succ, Collar.block_succ, z]
  tensor_linear unfolding [ax] [sp_mag h, eps_rot E, eps_skew E]

theorem mag_boost (h : bᵀ = -b) (x : V3 E) :
    mag (spinPair (boost x) b) = ax x *ᵥ el b := by
  have r (j : Fin 3) := pair_skew h j.succ 0
  ext i
  rw [mag_pair (spinPair_skew _ h)]
  simp [spinPair, boost, mul_apply, sum4, Collar.put_succ, Collar.block_succ]
  tensor_linear unfolding [ax, el] [r, eps_skew E]

theorem sel_boost (h : bᵀ = -b) (x : V3 E) (hχ : χ ^ 2 = -1) :
    sel χ (spinPair (boost x) b) = ((-χ) • ax x) *ᵥ sel χ b := by
  tensor_linear unfolding [sel] [el_boost h x, mag_boost h x, hχ]

theorem sel_rotation (h : bᵀ = -b) {r : M3 E} (hr : rᵀ = -r) :
    sel χ (spinPair (rotation r) b) = r *ᵥ sel χ b := by
  have e : el (spinPair (rotation r) b) = r *ᵥ el b := by
    ext i
    simp [el, spinPair, rotation, mul_apply, sum4, Collar.put_succ, Collar.block_succ]
    tensor_linear unfolding [el]
  have m : mag (spinPair (rotation r) b) = r *ᵥ mag b := by
    ext i
    rw [mag_pair (spinPair_skew _ h)]
    simp [spinPair, rotation, mul_apply, sum4, Collar.put_succ, Collar.block_succ]
    tensor_linear [sp_mag h, eps_rot E, eps_eps E, hr]
  tensor_linear unfolding [sel] [e, m]

/-- Matrix on the first spacetime slot used for `twist`. -/
def twistOne (x : V3 E) (a : Fin 4) : M4 E :=
  -(conn a)ᵀ + of (fun b d =>
    put 0 x b * (if a = d then 1 else 0) - η4 a b * put 0 x d)

/-- Correction term when switching between connections on pairs. -/
def twist (x : V3 E) (a : Fin 4) (b : M4 E) : M4 E :=
  put 0 x a • b + spinPair (twistOne x a) b

/-- Spatial part of `twistOne`. -/
def shiftR (x : V3 E) (i : Fin 3) : M3 E :=
  -xGen i + of (fun j k =>
    x j * (if i = k then 1 else 0) - (if i = j then 1 else 0) * x k)

/-- Correction term on chiral components. -/
def shift (χ : E) (x : V3 E) : Fin 4 → M3 E :=
  Fin.cases ((-χ) • ax x) (fun i => x i • 1 + shiftR x i)

omit [CharZero E] in
theorem twist_boost (x : V3 E) : twistOne x 0 = boost x := by
  ext a d
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp [twistOne, boost, η4, conn, Collar.block_succ, Collar.put_succ,
      Ne.symm (Fin.succ_ne_zero _)]

theorem twist_rotation (x : V3 E) (i : Fin 3) :
    twistOne x i.succ = rotation (shiftR x i) := by
  ext a d
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp [twistOne, rotation, η4, diagonal_apply, conn, Collar.block_succ,
      Collar.put_succ, shiftR]
  tensor_linear [x_skew (E := E)]

theorem sel_twist (h : bᵀ = -b) (hχ : χ ^ 2 = -1) (x : V3 E) (a : Fin 4) :
    sel χ (twist x a b) = shift χ x a *ᵥ sel χ b := by
  cases a using Fin.cases with
  | zero =>
    rw [twist, twist_boost, Collar.put_zero, zero_smul, zero_add, sel_boost h x hχ,
      shift, Fin.cases_zero]
  | succ i =>
    have hr : (shiftR x i)ᵀ = -shiftR x i := by
      tensor_linear unfolding [shiftR] [x_skew (E := E)]
    rw [twist, twist_rotation, sel_add, sel_smul, sel_rotation h hr, shift, Fin.cases_succ,
      Collar.put_succ, add_mulVec, smul_mulVec, one_mulVec]

/-! ## Shifted exterior derivative -/

def rCore (χ : E) (m : M3 E) (v : V3 E) : M3 E :=
  m + (χ / 2) • ax v

/-- Un-symmetrize the matrix part of `RHS`. -/
def fullR (χ : E) (b : RHS E) : M3 E := rCore χ b.1 b.2

omit [CharZero E] in
theorem fullR_ext {b c : RHS E} (h : b.2 = c.2) (hr : fullR χ b = fullR χ c) : b = c := by
  rw [fullR, fullR, rCore, rCore, h] at hr
  exact Prod.ext (add_right_cancel hr) h

theorem curlM_skew (d : Fin 3 → M3 E) (hd : ∀ i, Stf (d i)) :
    curlM d - (curlM d)ᵀ = -ax (div d) := by
  have h : ∀ k, ∑ i, ∑ j, eps E k i j * curlM d i j = div d k := by
    tensor_linear unfolding [curlM, div] [eps_rot E, eps_eps E,
      fun i => (hd i).1, fun i => stf_tr (hd i)]
  tensor_linear unfolding [ax] [h => [1], eps_rot E, eps_eps E]

variable {c : M3 E}

theorem shift_s (x : V3 E) (hc : Stf c) :
    ∑ k : Fin 3, shift χ x k.succ *ᵥ c.col k = 0 := by
  simp only [shift, Fin.cases_succ]
  tensor_linear unfolding [shiftR] [x_eq E, eps_rot E, eps_skew E, hc.1, stf_tr hc]

theorem shift_r (x : V3 E) (hc : Stf c) (hχ : χ ^ 2 = -1) (j) :
    shift χ x 0 *ᵥ (χ • c.col j) -
      (∑ k : Fin 3, ∑ l, eps E j k l • (shift χ x k.succ *ᵥ c.col l)) =
    -c.col j := by
  simp only [shift, Fin.cases_zero, Fin.cases_succ]
  have h (k) : Stf (x k • c) := by simp [Stf, hc.1, hc.2]
  tensor_linear unfolding [ax, shiftR, curlM, div] [x_eq E,
      hχ, curlM_skew (fun k => x k • c) h, eps_rot E, eps_skew E, eps_eps E, hc.1, stf_tr hc]

variable {dc : Fin 4 → M3 E}

theorem dirac_s (x : V3 E) (hc : Stf c) (hd : ∀ a, Stf (dc a)) :
    (∑ k : Fin 3, (χ • (dc k.succ).col k + shift χ x k.succ *ᵥ (χ • c.col k))) =
    χ • (dirac χ c dc).2 := by
  simp only [dirac]
  tensor_linear unfolding [div]
    [shift_s (χ := χ) x hc, fun k : Fin 3 => (hd k.succ).1]

theorem dirac_r (x : V3 E) (hc : Stf c) (hd : ∀ a, Stf (dc a)) (hχ : χ ^ 2 = -1) (j) :
    χ • (dc 0).col j + shift χ x 0 *ᵥ (χ • c.col j) -
      (∑ k : Fin 3, ∑ l, eps E j k l •
        ((dc k.succ).col l + shift χ x k.succ *ᵥ c.col l)) -
      (2 : E) • c.col j =
    χ • (fullR χ (dirac χ c dc)).col j := by
  rw [dirac, symcurl_covM hc, curlM_covM hc]
  simp only [fullR]
  tensor_linear unfolding [rCore, symPart, curlM]
    [shift_r x hc hχ, hχ, hc.1, curlM_skew (dc ∘ Fin.succ) (fun i => hd _),
      fun k : Fin 3 => (hd k.succ).1]

theorem shift_b {b : RHS E} (x : V3 E) (hb : Stf b.1) :
    shift χ x 0 *ᵥ b.2 -
      ∑ k : Fin 3, shift χ x k.succ *ᵥ (fullR χ b).col k =
    χ • b.2 := by
  calc
    _ = shift χ x 0 *ᵥ b.2 -
        (χ / 2) • ∑ k : Fin 3, shift χ x k.succ *ᵥ (ax b.2).col k := by
      tensor_linear unfolding [fullR, rCore] [shift_s (χ := χ) x hb]
    _ = _ := by
      simp only [shift, Fin.cases_zero, Fin.cases_succ]
      tensor_linear unfolding [ax, shiftR] [x_eq E, eps_rot E, eps_skew E, eps_eps E]

theorem curl_bare (v : V3 E) (dv : Fin 3 → V3 E) :
    ∀ i, curl v dv i = (∑ k, ∑ l, eps E i k l * dv k l) + 2 * v i := by
  intro; rw [curl, eps_sum]

theorem compat_shift {b : RHS E} {db : Fin 4 → RHS E}
    (x : V3 E) (hb : Stf b.1) (hd : ∀ a, (db a).1ᵀ = (db a).1) :
    (db 0).2 + shift χ x 0 *ᵥ b.2 -
      (∑ k : Fin 3, ((fullR χ (db k.succ)).col k +
        shift χ x k.succ *ᵥ (fullR χ b).col k)) =
    -compat χ b db := by
  calc
    _ = (db 0).2 - (∑ k : Fin 3, (fullR χ (db k.succ)).col k) + χ • b.2 := by
      tensor_linear [shift_b (χ := χ) x hb]
    _ = _ := by
      tensor_linear unfolding [fullR, rCore, ax, compat, div]
        [curl_bare b.2 (fun k => (db k.succ).2), fun k : Fin 3 => hd k.succ, eps_skew E]

theorem compatSym_r {b : RHS E} (n : V3 E) (hb : b.1ᵀ = b.1) :
    compatSym χ n b = fullR χ b *ᵥ n := by
  simp only [compatSym, compat, Fin.cases_succ, Fin.cases_zero, Prod.smul_fst, Prod.smul_snd,
    Prod.snd_zero]
  tensor_linear unfolding [fullR, rCore, ax, div]
    [curl_bare 0 (fun i => n i • b.2), hb, eps_skew E]

/-! ## Current of a Cotton-type tensor -/

/-- Cotton tensor symmetries. -/
structure Hook (L : Fin 4 → M4 E) : Prop where
  skew (a) : (L a)ᵀ = -L a
  cyclic (a b c : Fin 4) : L a b c + L b c a + L c a b = 0
  trace (c : Fin 4) : ∑ a, ∑ b, η4 a b * L a b c = 0

def wedge (a : V4 E) (b : M4 E) (p q r : Fin 4) : E :=
  a p * b q r + a q * b r p + a r * b p q

omit [CharZero E] in
theorem wedge_s (a : V4 E) (b : M4 E) :
    wedge a b 1 2 3 = ∑ i : Fin 3, a i.succ * mag b i := by
  rw [Fin.sum_univ_three]; rfl

theorem wedge_r (a : V4 E) (hb : bᵀ = -b) (i : Fin 3) :
    wedge a b 0 (fstC i).succ (sndC i).succ =
    a 0 * mag b i - ∑ j : Fin 3, ∑ k, eps E i j k * (a j.succ * el b k) := by
  rw [wedge, eps_sum, pair_skew hb _ 0]
  tensor_linear unfolding [el, mag]

/-- The three-form of `current`, from a Cotton-type tensor. -/
def cur (L : Fin 4 → M4 E) (p q r : Fin 4) : M4 E :=
  of fun a b => wedge (η4 b) (L a) p q r - wedge (η4 a) (L b) p q r

def curS (χ : E) (L : Fin 4 → M4 E) : V3 E :=
  sel χ (cur L 1 2 3)

def curR (χ : E) (L : Fin 4 → M4 E) : M3 E :=
  of fun i j => sel χ (cur L 0 (fstC j).succ (sndC j).succ) i

def rhs (χ : E) (L : Fin 4 → M4 E) : RHS E :=
  ((χ / 2) • (curR χ L + (curR χ L)ᵀ), χ • curS χ L)

theorem cur_skew (L : Fin 4 → M4 E) (p q r) :
    (cur L p q r)ᵀ = -cur L p q r := by
  tensor_linear unfolding [cur]

namespace Hook

variable {L : Fin 4 → M4 E}

omit [CharZero E] in
theorem mag_trace (h : Hook L) : ∑ i : Fin 3, mag (L i.succ) i = 0 := by
  rw [Fin.sum_univ_three]
  exact h.cyclic 1 2 3

theorem mag_t (h : Hook L) (i) :
    mag (L 0) i = ∑ j : Fin 3, ∑ k, eps E i j k * el (L j.succ) k := by
  rw [eps_sum]
  have c := h.cyclic 0 (fstC i).succ (sndC i).succ
  rw [pair_skew (h.skew _) _ 0] at c
  tensor_linear unfolding [mag, el] [c]

omit [CharZero E] in
theorem trace_split (h : Hook L) (a) :
    -L 0 0 a + ∑ i : Fin 3, L i.succ i.succ a = 0 := by
  have t := h.trace a
  simp [η4, diagonal_apply] at t
  simpa [sum4, Collar.put_succ] using t

theorem el_trace (h : Hook L) : ∑ i : Fin 3, el (L i.succ) i = 0 := by
  tensor_linear unfolding [el] [h.trace_split 0 => [1], h.skew 0,
    fun i : Fin 3 => pair_skew (h.skew i.succ) 0 i.succ]

theorem el_t (h : Hook L) (i) :
    el (L 0) i = -∑ j : Fin 3, ∑ k, eps E i j k * mag (L j.succ) k := by
  tensor_linear unfolding [el] [h.trace_split i.succ, fun j : Fin 3 => sp_mag (h.skew j.succ),
    eps_skew E, eps_rot E]

theorem curS_eq (h : Hook L) (χ : E) :
    curS χ L = mag (L 0) + χ • el (L 0) := by
  have e : el (cur L 1 2 3) = mag (L 0) := by
    ext i
    simp [el, cur, wedge_s, η4, diagonal_apply, Collar.put_succ,
      Ne.symm (Fin.succ_ne_zero _)]
  have m : mag (cur L 1 2 3) = -el (L 0) := by
    ext i
    rw [mag_pair (cur_skew ..)]
    simp [cur, wedge_s, η4, diagonal_apply, Collar.put_succ]
    tensor_linear [h.el_t, eps_skew E]
  tensor_linear unfolding [curS, sel] [e, m]

theorem curR_eq (h : Hook L) (χ : E) (j : Fin 3) :
    (curR χ L).col j = mag (L j.succ) + χ • el (L j.succ) := by
  have e : el (cur L 0 (fstC j).succ (sndC j).succ) = mag (L j.succ) := by
    ext i
    rw [el]
    simp [cur, wedge_r _ (h.skew _), η4, diagonal_apply, Collar.put_succ,
      Ne.symm (Fin.succ_ne_zero _)]
    tensor_linear [h.el_t, eps_rot E, eps_eps E]
  have m : mag (cur L 0 (fstC j).succ (sndC j).succ) = -el (L j.succ) := by
    ext i
    rw [mag_pair (cur_skew ..)]
    simp [cur, wedge_r _ (h.skew _), η4, diagonal_apply, Collar.put_succ]
    tensor_linear [eps_rot E, eps_eps E, h.el_trace]
  tensor_linear unfolding [curR, sel] [e, m]

theorem rhs_stf (h : Hook L) (χ : E) : Stf (rhs χ L).1 := by
  simp only [rhs]
  constructor
  · tensor_linear
  · simp only [Matrix.trace, diag_apply]
    tensor_linear [h.curR_eq χ, h.mag_trace, h.el_trace]

theorem curR_skew (h : Hook L) (hχ : χ ^ 2 = -1) :
    curR χ L - (curR χ L)ᵀ = χ • ax (curS χ L) := by
  tensor_linear unfolding [ax] [h.curR_eq χ, h.curS_eq χ, h.el_t, h.mag_t,
    eps_rot E, eps_eps E, hχ]

theorem rhs_R (h : Hook L) (hχ : χ ^ 2 = -1) :
    curR χ L = (-χ) • fullR χ (rhs χ L) := by
  simp only [rhs, fullR]
  tensor_linear unfolding [rCore, ax] [h.curR_skew hχ, hχ]

end Hook

/-! ## Reflection and normal symbol -/

variable {n : V3 E}

theorem refM_t (n : V3 E) : (refM n)ᵀ = refM n := by
  tensor_linear unfolding [refM]

theorem refM_orth (hn : n ⬝ᵥ n = 1) : (refM n)ᵀ * refM n = 1 := by
  tensor_linear unfolding [refM] [hn]

theorem refM_n (hn : n ⬝ᵥ n = 1) : (refM n) *ᵥ n = -n := by
  tensor_linear unfolding [refM] [hn]

theorem refM_det (hn : n ⬝ᵥ n = 1) : (refM n).det = -1 := by
  rw [refM, det_fin_three]
  simp [one_apply]
  rw [dotProduct, Fin.sum_univ_three] at hn
  tensor_linear [hn]

theorem ax_pull {O : M3 E} (hO : Oᵀ * O = 1) (x : V3 E) :
    ax (Oᵀ *ᵥ x) = O.det • pullC O (ax x) := by
  rw [pullC]
  suffices e : ax (Oᵀ *ᵥ x) * Oᵀ = O.det • (Oᵀ * ax x) by
    have t := congrArg (· * O) e
    rwa [Matrix.smul_mul, mul_assoc, hO, mul_one] at t
  tensor_linear unfolding [ax] [eps_orth hO]

theorem fullR_refM (hn : n ⬝ᵥ n = 1) (b : RHS E) :
    fullR χ (pullB (refM n) b) = pullC (refM n) (fullR (-χ) b) := by
  simp only [pullB, fullR]
  tensor_linear unfolding [rCore, pullC] [ax_pull (refM_orth hn) b.2, refM_det hn]

theorem compatSym_refM (hn : n ⬝ᵥ n = 1) {b : RHS E} (hb : Stf b.1) :
    compatSym χ n (pullB (refM n) b) =
    -(refM n *ᵥ fullR (-χ) b *ᵥ n) := by
  rw [compatSym_r n (b := pullB _ _) (stf_pull (refM_orth hn) hb).1,
    fullR_refM hn]
  tensor_linear unfolding [pullC] [refM_n hn, refM_t n]

def skewWall (n : V3 E) (A : V4 E) : M4 E :=
  of fun p q => put 0 n p * A q - put 0 n q * A p

theorem wall_refM (hn : n ⬝ᵥ n = 1) (A : V4 E) :
    refM n *ᵥ mag (skewWall n A) = mag (skewWall n A) ∧
    refM n *ᵥ el (skewWall n A) = -el (skewWall n A) := by
  have e : el (skewWall n A) = -(A 0 • n) := by
    ext; simp [el, skewWall, Collar.put_succ, mul_comm]
  have k : (skewWall n A)ᵀ = -skewWall n A := by tensor_linear unfolding [skewWall]
  have m i := mag_pair k i
  have z : n ⬝ᵥ mag (skewWall n A) = 0 := by
    simp only [dotProduct, m]
    simp only [skewWall, of_apply, Collar.put_succ]
    tensor_ring [eps_skew E, eps_rot E]
  constructor
  · tensor_linear unfolding [refM] [z]
  · tensor_linear [e, refM_n hn]

theorem Hook.flux_match {L : Fin 4 → M4 E} (h : Hook L)
    (hn : n ⬝ᵥ n = 1) (hχ : χ ^ 2 = -1) (A : V4 E)
    (hw : ∑ i : Fin 3, n i • L i.succ = skewWall n A) :
    FluxMatch χ n (rhs χ L) (rhs (-χ) L) := by
  have r (y : E) : curR y L *ᵥ n = mag (skewWall n A) + y • el (skewWall n A) := by
    rw [← hw]
    tensor_linear unfolding [el, mag] [h.curR_eq y]
  have mirror : curR χ L *ᵥ n = refM n *ᵥ curR (-χ) L *ᵥ n := by
    obtain ⟨m, e⟩ := wall_refM hn A
    tensor_linear [r χ, r (-χ), m, e]
  rw [h.rhs_R hχ, h.rhs_R (χ := -χ) (by rwa [neg_sq])] at mirror
  have ne : χ ≠ 0 := by
    intro he; simp [he] at hχ
  rw [FluxMatch, compatSym_r n (h.rhs_stf χ).1, compatSym_refM hn (h.rhs_stf (-χ))]
  apply smul_right_injective _ ne
  tensor_linear [mirror]

/-! ## Reflection on Weyl tensors -/

variable {O : M3 E}

theorem el_border (O : M3 E) (b : M4 E) :
    el ((Collar.border O)ᵀ * b * Collar.border O) = Oᵀ *ᵥ el b := by
  ext
  simp [el, mul_apply, sum4, Collar.border, Collar.block_succ, Collar.put_succ]
  tensor_linear unfolding [el]

theorem mag_border (hO : Oᵀ * O = 1) (hb : bᵀ = -b) :
    mag ((Collar.border O)ᵀ * b * Collar.border O) = O.det • (Oᵀ *ᵥ mag b) := by
  ext i
  rw [mag_pair (by tensor_linear [hb])]
  simp [mul_apply, sum4, Collar.border, Collar.block_succ, Collar.put_succ]
  tensor_linear [mag_pair hb, eps_orth hO]

private def half (A : M4 E) (W : R4 E) : R4 E := fun a b c d =>
  (Aᵀ * leaf W a b * A) c d

variable {W : R4 E}

private theorem half_bi (A : M4 E) (h : Bi W) : Bi (half A W) where
  skew₁ := by tensor_linear unfolding [half, leaf] [h.skew₂]
  skew₂ := by tensor_linear unfolding [half, leaf] [h.skew₁]

private theorem half_half (A : M4 E) (W : R4 E) :
    half A (half A W) = pull A W := by
  tensor_linear unfolding [half, leaf, pull]

private theorem half_blocks (hO : Oᵀ * O = 1) (h : Bi W) :
    let R := half (Collar.border O) W
    electric R = (electric W)ᵀ * O ∧
    crossBlock R = O.det • ((magnetic W)ᵀ * O) ∧
    magnetic R = (crossBlock W)ᵀ * O ∧
    spaceBlock R = O.det • ((spaceBlock W)ᵀ * O) := by
  have e a b := el_border O (leaf W a b)
  have m a b := mag_border (b := leaf W a b) hO (by ext; exact h.skew₁ ..)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · exact (congrFun (e 0 i.succ) j).trans (by tensor_linear unfolding [electric, el, leaf])
  · exact (congrFun (m 0 i.succ) j).trans (by tensor_linear unfolding [magnetic, mag, leaf])
  · exact (congrFun (e ..) j).trans (by tensor_linear unfolding [crossBlock, el, leaf])
  · exact (congrFun (m ..) j).trans (by tensor_linear unfolding [spaceBlock, mag, leaf])

theorem border_pack (hO : Oᵀ * O = 1) (e b : M3 E) :
    pull (Collar.border O) (pack e b) = pack (pullC O e) (O.det • pullC O b) := by
  have g := bi_pack e b
  have k := half_bi (Collar.border O) g
  obtain ⟨e1, c1, m1, s1⟩ := half_blocks hO g
  obtain ⟨e2, c2, m2, s2⟩ := half_blocks hO k
  rw [← half_half]
  apply (half_bi _ k).ext (bi_pack ..)
  · rw [e2, e1, electric_pack, electric_pack]; tensor_linear unfolding [pullC]
  · rw [c2, m1, crossPack, crossPack]; tensor_linear unfolding [pullC]
  · rw [m2, c1, magnetic_pack, magnetic_pack]; tensor_linear unfolding [pullC]
  · rw [s2, s1, spacePack, spacePack]; tensor_linear unfolding [pullC] [det_det hO]

theorem border_isW (hO : Oᵀ * O = 1) (hw : IsW W) :
    IsW (pull (Collar.border O) W) := by
  obtain ⟨e, m, k⟩ := decompose hw
  rw [← k, border_pack hO]
  apply pack_ok (stf_pull hO e)
  have h := stf_pull hO m
  simp [Stf, h.1, h.2]

theorem reflects_blocks (hn : n ⬝ᵥ n = 1) (hw : IsW W) :
    Reflects n W ↔
    pullC (refM n) (electric W) = electric W ∧
    -(pullC (refM n) (magnetic W)) = magnetic W := by
  rw [Reflects, ← (decompose hw).2.2, border_pack (refM_orth hn),
    electric_pack, magnetic_pack, refM_det hn, neg_one_smul]
  refine ⟨fun e => ?_, fun ⟨x, y⟩ => congrArg₂ pack x y⟩
  exact ⟨by simpa using congrArg electric e, by simpa using congrArg magnetic e⟩

theorem reflects_chiral (hχ : χ ^ 2 = -1) (hn : n ⬝ᵥ n = 1) (hw : IsW W) :
    Reflects n W ↔ Match n (chiral χ W) (chiral (-χ) W) := by
  rw [reflects_blocks hn hw, Match]
  constructor
  · rintro ⟨e, m⟩
    tensor_linear unfolding [pullC, chiral] [e, m]
  · intro g
    have h : pullC (refM n) (chiral χ W) = chiral (-χ) W := by
      rw [g]
      tensor_linear unfolding [pullC] [refM_orth hn, refM_t n]
    constructor
    · tensor_linear unfolding [chiral, pullC] [g, h]
    · have ne : χ ≠ 0 := by intro he; simp [he] at hχ
      apply smul_right_injective _ ne
      tensor_linear unfolding [chiral, pullC] [g => [1], h => [1]]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame
