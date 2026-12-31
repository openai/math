module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport

/-!
# Tensor and Hilbert–Schmidt estimates

Weighted ℓ² of a product splits iteratively
(`Ball.rows`, `Ball.of_rows`). Operators on one slot are bounded on tensors
(`Bd.onFst` etc.). For Hilbert–Schmidt (HS) bounds of
`T : Op I J` with weights `u v`, use

```
Ball (v.prod u⁻¹) (vecOp T) a
```

(combine with `Maps u v T` to ensure the operator is meaningful). Also
transpose, intertwining, and big-O bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Filter
open scoped Topology ComplexConjugate

section
variable {I J K L : Type} {u : Wt I} {v : Wt J} {w : Wt K} {z : Wt L}
variable {T : Op I J} {S : Op K L} {x : Arr I} {y : Arr J} {p : Arr (I × J)} {a b : ℝ}

/-! ## Weights -/

/-- External product. -/
abbrev Wt.prod (u : Wt I) (v : Wt J) : Wt (I × J) :=
  u.pull Prod.fst * v.pull Prod.snd

theorem Wt.prod_apply (u : Wt I) (v : Wt J) (p) :
    (u.prod v) p = u p.1 * v p.2 := rfl

theorem Wt.prod_one (u : Wt I) : u.prod (1 : Wt J) = u.fiber :=
  Wt.ext' fun _ => mul_one _

theorem Wt.one_prod (v : Wt J) : (1 : Wt I).prod v = v.pull Prod.snd :=
  Wt.ext' fun _ => one_mul _

@[simp] theorem Wt.one_prod_one : (1 : Wt I).prod (1 : Wt J) = 1 :=
  Wt.prod_one 1

theorem Wt.pull_prod_swap (u : Wt I) (v : Wt J) :
    (u.prod v).pull Prod.swap = v.prod u :=
  Wt.ext' fun _ => mul_comm ..

theorem Wt.inv_prod (u : Wt I) (v : Wt J) :
    (u.prod v)⁻¹ = u⁻¹.prod v⁻¹ :=
  Wt.ext' fun _ => mul_inv ..

theorem Ball.swap (hp : Ball (u.prod v) p a) :
    Ball (v.prod u) (fun i => p i.swap) a := by
  rw [← Wt.pull_prod_swap]
  exact hp.reindex Prod.swap_injective

theorem Ball.swap_one (hp : Ball 1 p a) :
    Ball 1 (fun i : J × I => p i.swap) a :=
  hp.reindex Prod.swap_injective

theorem Fits.swap (hp : Fits (u.prod v) p) :
    Fits (v.prod u) (fun i => p i.swap) :=
  hp.self.swap.fits

theorem Ball.row (hp : Ball (u.prod v) p a) (i) :
    Ball v (fun j => p (i,j)) ((u i)⁻¹ * a) := by
  have h := hp.reindex (f := Prod.mk i) (fun _ _ => congrArg Prod.snd)
  refine h.wmono_mul (inv_nonneg.mpr (u.nonneg i)) fun j => ?_
  exact (inv_mul_cancel_left₀ (u.ne_zero i) (v j)).symm.le

theorem Ball.row_one (hp : Ball 1 p a) (i) :
    Ball 1 (fun j => p (i,j)) a :=
  hp.reindex (f := Prod.mk i) (fun _ _ => congrArg Prod.snd)

theorem Fits.row (hp : Fits (u.prod v) p) (i) :
    Fits v (fun j => p (i,j)) :=
  (hp.self.row i).fits

theorem Ball.col (hp : Ball (u.prod v) p a) (j) :
    Ball u (fun i => p (i,j)) ((v j)⁻¹ * a) :=
  hp.swap.row j

theorem Ball.col_one (hp : Ball 1 p a) (j) :
    Ball 1 (fun i => p (i,j)) a :=
  hp.swap_one.row_one j

theorem Fits.col (hp : Fits (u.prod v) p) (j) :
    Fits u (fun i => p (i,j)) :=
  hp.swap.row j

private theorem row_energy (u : Wt I) {i}
    (hp : Fits v (fun j => p (i,j))) :
    HasSum (fun j => ((u.prod v) (i,j) * ‖p (i,j)‖) ^ 2)
      ((u i * wnorm v (fun j => p (i,j))) ^ 2) := by
  simpa only [Wt.prod_apply, mul_assoc, mul_pow (u i)] using hp.energy.mul_left (u i ^ 2)

theorem energy_rows_iff (hp : ∀ i, Fits v (fun j => p (i,j))) :
    HasSum (fun k => ((u.prod v) k * ‖p k‖) ^ 2) a ↔
      HasSum (fun i => (u i * wnorm v (fun j => p (i,j))) ^ 2) a := by
  have h (i) := row_energy u (hp i)
  refine ⟨fun hx => hx.prod_fiberwise h, fun hx => ?_⟩
  have hs : Summable fun k => ((u.prod v) k * ‖p k‖) ^ 2 :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (h i).summable, hx.summable.congr fun i => (h i).tsum_eq.symm⟩
  rw [hx.unique (hs.hasSum.prod_fiberwise h)]
  exact hs.hasSum

theorem Fits.energy_rows (hp : Fits (u.prod v) p) :
    HasSum (fun i => (u i * wnorm v (fun j => p (i,j))) ^ 2) (wnorm (u.prod v) p ^ 2) :=
  (energy_rows_iff hp.row).mp hp.energy

theorem Ball.rows (hp : Ball (u.prod v) p a) :
    Ball u (fun i => ↑(wnorm v (fun j => p (i,j)))) a := by
  refine .of_energy ?_ hp.nonneg
    (pow_le_pow_left₀ (wnorm_nonneg ..) hp.wnorm_le _)
  simpa [abs_of_nonneg (wnorm_nonneg ..)] using hp.fits.energy_rows

theorem Ball.of_rows {r : I → ℝ}
    (hp : ∀ i, Ball v (fun j => p (i,j)) (r i))
    (hr : Ball u (fun i => ↑(r i)) a) :
    Ball (u.prod v) p a := by
  have hu : Ball u (fun i => ↑(wnorm v (fun j => p (i,j)))) a :=
    hr.of_le fun i => by
      simpa [abs_of_nonneg (wnorm_nonneg ..), abs_of_nonneg (hp i).nonneg] using
        (hp i).wnorm_le
  refine .of_energy ?_ hu.nonneg
    (pow_le_pow_left₀ (wnorm_nonneg ..) hu.wnorm_le _)
  apply (energy_rows_iff fun i => (hp i).fits).mpr
  simpa [abs_of_nonneg (wnorm_nonneg ..)] using hu.fits.energy

theorem Ball.cols (hp : Ball (u.prod v) p a) :
    Ball v (fun j => ↑(wnorm u (fun i => p (i,j)))) a :=
  hp.swap.rows

theorem Ball.of_cols {r : J → ℝ}
    (hp : ∀ j, Ball u (fun i => p (i,j)) (r j))
    (hr : Ball v (fun j => ↑(r j)) a) :
    Ball (u.prod v) p a :=
  (Ball.of_rows (p := fun k : J × I => p k.swap) hp hr).swap

theorem Fits.pair_rows {q : Arr (I × J)}
    (hp : Fits (u.prod v)⁻¹ p) (hq : Fits (u.prod v) q) :
    HasSum (fun i => pair (fun j => p (i,j)) (fun j => q (i,j))) (pair p q) := by
  refine (hp.hasSum_pair hq).prod_fiberwise fun i => ?_
  rw [Wt.inv_prod] at hp
  exact (hp.row i).hasSum_pair (hq.row i)

/-! ## Outer products -/

theorem Ball.outer (hx : Ball u x a) (hy : Ball v y b) :
    Ball (u.prod v) (outer x y) (a * b) := by
  refine .of_rows (r := fun i => ‖x i‖ * b) (fun i => hy.smul (x i)) ?_
  rw [mul_comm]
  refine hx.dom_mul hy.nonneg fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hy.nonneg)]
  rw [← mul_assoc, mul_comm _ b]

theorem Fits.outer (hx : Fits u x) (hy : Fits v y) :
    Fits (u.prod v) (outer x y) :=
  (hx.self.outer hy.self).fits

theorem Ball.outer_one (hx : Ball 1 x a) (hy : Ball 1 y b) :
    Ball 1 (Micro.outer x y) (a * b) := by
  simpa only [Wt.one_prod_one] using hx.outer hy

theorem Fits.outer_one (hx : Fits 1 x) (hy : Fits 1 y) :
    Fits 1 (Micro.outer x y) :=
  (hx.self.outer_one hy.self).fits

theorem Fits.wnorm_outer (hx : Fits u x) (hy : Fits v y) :
    wnorm (u.prod v) (Micro.outer x y) = wnorm u x * wnorm v y := by
  symm
  apply (sq_eq_sq₀ (mul_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..)) (wnorm_nonneg ..)).mp
  rw [mul_pow]
  apply hx.energy.mul_eq hy.energy
  refine (hx.outer hy).energy.congr_fun fun (i,j) => ?_
  rw [← mul_pow, Wt.prod_apply, outer_apply, norm_mul, mul_mul_mul_comm]

theorem Fits.pair_outer {x' : Arr I} {y' : Arr J}
    (hx : Fits u⁻¹ x) (hy : Fits v⁻¹ y) (hx' : Fits u x') (hy' : Fits v y') :
    pair (Micro.outer x y) (Micro.outer x' y') = pair x x' * pair y y' := by
  symm
  apply (hx.hasSum_pair hx').mul_eq (hy.hasSum_pair hy')
  have h : Fits (u.prod v)⁻¹ (Micro.outer x y) := Wt.inv_prod .. ▸ hx.outer hy
  refine (h.hasSum_pair (hx'.outer hy')).congr_fun fun (i,j) => ?_
  rw [outer_apply, outer_apply, map_mul, mul_mul_mul_comm]

/-! ## Acting on tensor factors -/

theorem Bd.onSnd (h : Bd u v T a) (w : Wt K) :
    Bd (w.prod u) (w.prod v) (onSnd K T) a := by
  refine .of_unit_ball fun x hx => Ball.of_rows (fun k => h.ap (hx.fits.row k).self) ?_
  have hr := hx.rows.rsmul a
  simpa [Pi.smul_def, Complex.real_smul, abs_of_nonneg h.nonneg] using hr

theorem Bd.onFst (h : Bd u v T a) (w : Wt K) :
    Bd (u.prod w) (v.prod w) (onFst K T) a :=
  .of_unit_ball fun _ hx => ((h.onSnd w).ap_one hx.swap).swap

theorem Bd.crossOp (h : Bd u v T a) (g : Bd w z S b) :
    Bd (u.prod w) (v.prod z) (crossOp T S) (a * b) := by
  rw [crossOp_eq]
  exact (h.onFst z).comp (g.onSnd u)

theorem Maps.onSnd (h : Maps u v T) (w : Wt K) :
    Maps (w.prod u) (w.prod v) (onSnd K T) :=
  (h.self.onSnd w).maps

theorem Maps.onFst (h : Maps u v T) (w : Wt K) :
    Maps (u.prod w) (v.prod w) (onFst K T) :=
  (h.self.onFst w).maps

theorem Maps.crossOp (h : Maps u v T) (g : Maps w z S) :
    Maps (u.prod w) (v.prod z) (crossOp T S) :=
  (h.self.crossOp g.self).maps

theorem Bd.onSnd_one (h : Bd 1 1 T a) (K : Type) :
    Bd 1 1 (Micro.onSnd K T) a := by
  simpa only [Wt.one_prod_one] using h.onSnd (1 : Wt K)

theorem Bd.onFst_one (h : Bd 1 1 T a) (K : Type) :
    Bd 1 1 (Micro.onFst K T) a := by
  simpa only [Wt.one_prod_one] using h.onFst (1 : Wt K)

theorem Bd.crossOp_one (h : Bd 1 1 T a) (g : Bd 1 1 S b) :
    Bd 1 1 (Micro.crossOp T S) (a * b) := by
  simpa only [Wt.one_prod_one] using h.crossOp g

theorem Maps.onSnd_one (h : Maps 1 1 T) (K : Type) :
    Maps 1 1 (Micro.onSnd K T) :=
  (h.self.onSnd_one K).maps

theorem Maps.onFst_one (h : Maps 1 1 T) (K : Type) :
    Maps 1 1 (Micro.onFst K T) :=
  (h.self.onFst_one K).maps

theorem Maps.crossOp_one (h : Maps 1 1 T) (g : Maps 1 1 S) :
    Maps 1 1 (Micro.crossOp T S) :=
  (h.self.crossOp_one g.self).maps

theorem mat_crossOp_alt (T : Op I J) (S : Op K L) (k i) :
    mat (crossOp T S) k i = mat (onSnd J S ∘ₗ onFst K T) k i := by
  rw [mat_crossOp]
  rcases i with ⟨i,k'⟩
  unfold mat
  rw [LinearMap.comp_apply, ← outer_unit_unit, onFst_outer, onSnd_outer]
  rfl

/-- The actions commute on tensors of finite norm. -/
theorem Maps.crossOp_alt (h : Maps u v T) (g : Maps w z S) {x : Arr (I × K)}
    (hx : Fits (u.prod w) x) :
    Micro.crossOp T S x = Micro.onSnd J S (Micro.onFst K T x) :=
  (h.crossOp g).eq_of_mat ((g.onSnd v).comp (h.onFst w)).byRows (mat_crossOp_alt T S) hx

theorem Maps.onFst_onSnd (h : Maps u v T) (g : Maps w z S) {x : Arr (I × K)}
    (hx : Fits (u.prod w) x) :
    Micro.onFst L T (Micro.onSnd I S x) = Micro.onSnd J S (Micro.onFst K T x) := by
  simpa only [crossOp_eq, LinearMap.comp_apply] using h.crossOp_alt g hx

theorem Maps.onFst_onSnd_one (h : Maps 1 1 T) (g : Maps 1 1 S) {x : Arr (I × K)}
    (hx : Fits 1 x) :
    Micro.onFst L T (Micro.onSnd I S x) = Micro.onSnd J S (Micro.onFst K T x) :=
  h.onFst_onSnd g (by simpa only [Wt.one_prod_one])

theorem mat_crossOp_comp {I' K' : Type} (T : Op I J) (S : Op K L)
    (T' : Op I' I) (S' : Op K' K) (p q) :
    mat (crossOp (T ∘ₗ T') (S ∘ₗ S')) p q = mat (crossOp T S ∘ₗ crossOp T' S') p q := by
  rcases q with ⟨i,k⟩
  rw [mat, mat, LinearMap.comp_apply, ← outer_unit_unit, crossOp_outer,
    crossOp_outer, crossOp_outer]
  rfl

theorem TestBd.onSnd (h : TestBd u v T a) (w : Wt K) :
    TestBd (w.prod u) (w.prod v) (onSnd K T) a :=
  (h.liftK.onSnd w).test.congr fun _ _ => by rw [mat_onSnd, mat_onSnd, mat_liftK]

theorem TestBd.onFst (h : TestBd u v T a) (w : Wt K) :
    TestBd (u.prod w) (v.prod w) (onFst K T) a :=
  (h.liftK.onFst w).test.congr fun _ _ => by rw [mat_onFst, mat_onFst, mat_liftK]

theorem TestBd.crossOp (h : TestBd u v T a) (g : TestBd w z S b) :
    TestBd (u.prod w) (v.prod z) (crossOp T S) (a * b) :=
  (h.liftK.crossOp g.liftK).test.congr fun _ _ => by
    rw [mat_crossOp, mat_crossOp, mat_liftK, mat_liftK]

/-! ## Transpose -/

theorem transp_apply (T : Op I J) (y : Arr J) (i) :
    transp T y i = hsum (fun j => mat T j i * y j) := by
  rw [transp_eq, liftK, liftWith_apply]

theorem transp_apply_pair (T : Op I J) (y : Arr J) (i) :
    transp T y i = pair (star (T (unit i))) y := by
  rw [transp_apply, pair_def]
  change _ = hsum (fun j => conj (conj (mat T j i)) * y j)
  simp

theorem transp_eq_star_adj (T : Op I J) (y : Arr J) :
    transp T y = star (adj T (star y)) := by
  funext i
  rw [transp_apply, Pi.star_apply, adj_apply, pair_def]
  change _ = conj (hsum (fun j => conj (mat T j i) * conj (y j)))
  rw [conj_hsum]
  simp

theorem adj_eq_star_transp (T : Op I J) (y : Arr J) :
    adj T y = star (transp T (star y)) := by
  rw [transp_eq_star_adj, star_star, star_star]

theorem transp_transp (T : Op I J) :
    transp (transp T) = liftK (mat T) := by
  rw [transp_eq]
  simp only [mat_transp]

theorem adj_transp (T : Op I J) :
    adj (transp T) = transp (adj T) := by
  rw [adj, transp_eq (adj T)]
  simp only [mat_transp, mat_adj]

theorem TestBd.transp (h : TestBd u v T a) : Bd v⁻¹ u⁻¹ (transp T) a :=
  .of_unit_ball fun _ hy => by
    rw [transp_eq_star_adj]
    exact (h.adj.ap_one hy.star).star

theorem Bd.transp (h : Bd u v T a) : Bd v⁻¹ u⁻¹ (transp T) a :=
  h.test.transp

theorem Maps.transp (h : Maps u v T) : Maps v⁻¹ u⁻¹ (transp T) :=
  h.self.transp.maps

theorem Bd.transp_one (h : Bd 1 1 T a) : Bd 1 1 (Micro.transp T) a := by
  simpa only [inv_one] using h.transp

theorem Maps.transp_one (h : Maps 1 1 T) : Maps 1 1 (Micro.transp T) :=
  h.self.transp_one.maps

theorem testBd_transp_iff :
    TestBd v⁻¹ u⁻¹ (transp T) a ↔ TestBd u v T a :=
  ⟨fun h => bd_liftK_mat_iff.mp (by simpa only [transp_transp, inv_inv] using h.transp),
    fun h => h.transp.test⟩

theorem bd_transp_iff :
    Bd v⁻¹ u⁻¹ (transp T) a ↔ TestBd u v T a :=
  ⟨fun h => testBd_transp_iff.mp h.test, TestBd.transp⟩

theorem Maps.transp_transp (h : Maps u v T) (hx : Fits u x) :
    Micro.transp (Micro.transp T) x = T x := by
  rw [Micro.transp_transp]
  exact h.liftK_mat hx

theorem Maps.pair_star_transp (h : Maps u v T) (hx : Fits u x) (hy : Fits v⁻¹ y) :
    pair (star (Micro.transp T y)) x = pair (star y) (T x) := by
  rw [transp_eq_star_adj, star_star]
  exact h.pair_adj_left hx hy.star

theorem Maps.vecOp_comp_cols {S : Op J K} (h : Maps v w S)
    (g : ∀ i, Fits v (T (unit i))) :
    vecOp (S ∘ₗ T) = Micro.onSnd K (Micro.transp T) (vecOp S) := by
  funext ⟨k,i⟩
  rw [vecOp_apply, onSnd_apply, transp_apply]
  symm
  exact hsum_eq_of_hasSum <| (h.hasSum_comp g k i).congr_fun fun _ => mul_comm ..

theorem Maps.vecOp_comp {S : Op J K} (h : Maps v w S) (g : Maps u v T) :
    vecOp (S ∘ₗ T) = Micro.onSnd K (Micro.transp T) (vecOp S) :=
  h.vecOp_comp_cols (fun i => g.ap (ball_unit u i).fits)

theorem Maps.mat_transp_comp {S : Op J K} (h : Maps v w S)
    (g : Maps u v T) (i k) :
    mat (Micro.transp (S ∘ₗ T)) i k =
      mat (Micro.transp T ∘ₗ Micro.transp S) i k := by
  rw [mat_transp, h.mat_comp g, g.transp.mat_comp h.transp]
  exact tsum_congr fun j => by rw [mat_transp, mat_transp, mul_comm]

theorem Maps.transp_comp {S : Op J K} (h : Maps v w S) (g : Maps u v T)
    {z : Arr K} (hz : Fits w⁻¹ z) :
    Micro.transp (S ∘ₗ T) z = Micro.transp T (Micro.transp S z) :=
  (h.comp g).transp.eq_of_mat (g.transp.comp h.transp).byRows (h.mat_transp_comp g) hz

theorem TestBd.mat_row (h : TestBd u v T a) (j) :
    Ball u⁻¹ (mat T j) (a * (v j)⁻¹) := by
  have e : mat T j = Micro.transp T (unit j) :=
    funext fun i => (mat_transp ..).symm
  rw [e]
  exact h.transp.ap (ball_unit v⁻¹ j)

theorem Maps.mat_row (h : Maps u v T) (j) :
    Fits u⁻¹ (mat T j) :=
  (h.self.test.mat_row j).fits

theorem Maps.vecOp_comp_transp {S : Op I K} (h : Maps u w S)
    (g : Maps u⁻¹ v T) :
    vecOp (S ∘ₗ Micro.transp T) = Micro.onSnd K T (vecOp S) := by
  rw [h.vecOp_comp (show Maps v⁻¹ u (Micro.transp T) by simpa only [inv_inv] using g.transp)]
  exact funext fun (k,i) => congrFun (g.transp_transp (h.mat_row k)) i

theorem Maps.vecOp_comp_transp_one {S : Op I K} (h : Maps 1 1 S)
    (g : Maps 1 1 T) :
    vecOp (S ∘ₗ Micro.transp T) = Micro.onSnd K T (vecOp S) :=
  h.vecOp_comp_transp (v := 1) (by simpa only [inv_one])

/-! ## Hilbert–Schmidt -/

/-- An HS bound implies the operator bound on finite sequences. -/
theorem Ball.testBd (h : Ball (v.prod u⁻¹) (vecOp T) a) :
    TestBd u v T a := by
  refine fun x fx hx => h.rows.of_le fun j => ?_
  have hp : T x j = pair (Star.star (mat T j)) x := by
    rw [fx.apply_eq_sum, fx.pair_eq_sum_right]
    simp
  have hr : Fits u⁻¹ (mat T j) := h.fits.row j
  rw [hp, Complex.norm_real, Real.norm_eq_abs]
  exact (hr.self.star.pair_le hx).trans ((mul_one _).trans_le (le_abs_self _))

theorem Ball.testBd_one (h : Ball 1 (vecOp T) a) : TestBd 1 1 T a :=
  Ball.testBd (by simpa)

theorem Ball.bd (h : Ball (v.prod u⁻¹) (vecOp T) a) (g : ByRows u T) :
    Bd u v T a :=
  h.testBd.bd g

theorem Ball.bd_one (h : Ball 1 (vecOp T) a) (g : ByRows 1 T) :
    Bd 1 1 T a :=
  h.testBd_one.bd g

theorem vecOp_transp (T : Op I J) :
    vecOp (transp T) = fun p => vecOp T p.swap :=
  funext fun _ => mat_transp ..

theorem vecOp_adj (T : Op I J) :
    vecOp (adj T) = star (fun p => vecOp T p.swap) :=
  funext fun _ => mat_adj ..

theorem Ball.vec_transp (h : Ball (v.prod u) (vecOp T) a) :
    Ball (u.prod v) (vecOp (transp T)) a := by
  rw [vecOp_transp]
  exact h.swap

theorem Ball.vec_transp_one (h : Ball 1 (vecOp T) a) :
    Ball 1 (vecOp (transp T)) a := by
  rw [vecOp_transp]
  exact h.swap_one

theorem Ball.vec_adj (h : Ball (v.prod u) (vecOp T) a) :
    Ball (u.prod v) (vecOp (adj T)) a := by
  rw [vecOp_adj]
  exact h.swap.star

theorem Ball.vec_adj_one (h : Ball 1 (vecOp T) a) :
    Ball 1 (vecOp (adj T)) a := by
  rw [vecOp_adj]
  exact h.swap_one.star

/-- Operator × HS. -/
theorem Bd.vec_comp {S : Op J K} (h : Bd v w S a) (g : Ball (v.prod u) (vecOp T) b) :
    Ball (w.prod u) (vecOp (S ∘ₗ T)) (a * b) :=
  (h.onFst u).ap g

theorem Bd.vec_comp_one {S : Op J K} (h : Bd 1 1 S a) (g : Ball 1 (vecOp T) b) :
    Ball 1 (vecOp (S ∘ₗ T)) (a * b) :=
  (h.onFst_one I).ap g

/-- HS × operator. -/
theorem Ball.vec_comp {S : Op J K} (h : Ball (w.prod v⁻¹) (vecOp S) a)
    (g : Bd u v T b) (hs : Maps v w S) :
    Ball (w.prod u⁻¹) (vecOp (S ∘ₗ T)) (a * b) := by
  rw [hs.vecOp_comp g.maps, mul_comm]
  exact (g.transp.onSnd w).ap h

theorem Ball.vec_comp_one {S : Op J K} (h : Ball 1 (vecOp S) a)
    (g : Bd 1 1 T b) (hs : Maps 1 1 S) :
    Ball 1 (vecOp (S ∘ₗ T)) (a * b) := by
  rw [hs.vecOp_comp g.maps, mul_comm]
  exact (g.transp_one.onSnd_one K).ap h

theorem vecOp_liftK (m : J → I → ℂ) :
    vecOp (liftK m) = fun p => m p.1 p.2 :=
  funext fun _ => mat_liftK ..

theorem bd_liftK_of_hs {m : J → I → ℂ}
    (h : Ball (v.prod u⁻¹) (fun p => m p.1 p.2) a) :
    Bd u v (liftK m) a :=
  Ball.bd (by rwa [vecOp_liftK]) (byRows_liftK _)

theorem bd_liftK_of_hs_one {m : J → I → ℂ}
    (h : Ball 1 (fun p : J × I => m p.1 p.2) a) :
    Bd 1 1 (liftK m) a :=
  Ball.bd_one (by rwa [vecOp_liftK]) (byRows_liftK _)

theorem vecOp_crossOp (T : Op I J) (S : Op K L) :
    vecOp (crossOp T S) =
      reindexOp (Equiv.prodProdProdComm J L I K) (outer (vecOp T) (vecOp S)) :=
  funext fun _ => mat_crossOp ..

theorem Ball.vec_crossOp (h : Ball (v.prod u) (vecOp T) a) (g : Ball (z.prod w) (vecOp S) b) :
    Ball ((v.prod z).prod (u.prod w)) (vecOp (crossOp T S)) (a * b) := by
  let e := Equiv.prodProdProdComm J L I K
  have hw : (v.prod z).prod (u.prod w) = ((v.prod u).prod (z.prod w)).pull e :=
    Wt.ext' fun _ => mul_mul_mul_comm ..
  rw [hw, vecOp_crossOp]
  exact (h.outer g).reindex e.injective

theorem Ball.vec_crossOp_one (h : Ball 1 (vecOp T) a) (g : Ball 1 (vecOp S) b) :
    Ball 1 (vecOp (crossOp T S)) (a * b) := by
  rw [vecOp_crossOp]
  exact (h.outer_one g).reindex (Equiv.prodProdProdComm ..).injective

/-! ## Support -/

variable {s : Set I} {t : Set J} {r : Set K} {q : Set L}

theorem Supported.outer (hx : Supported s x) (hy : Supported t y) :
    Supported (s ×ˢ t) (outer x y) := by
  rintro ⟨i,j⟩ h
  by_cases hi : i ∈ s
  · rw [outer_apply, hy j (fun hj => h ⟨hi, hj⟩), mul_zero]
  · rw [outer_apply, hx i hi, zero_mul]

theorem FinSupp.outer (hx : FinSupp x) (hy : FinSupp y) : FinSupp (outer x y) := by
  obtain ⟨_, hs, hx⟩ := hx.exists_supported
  obtain ⟨_, ht, hy⟩ := hy.exists_supported
  exact (hx.outer hy).finSupp (hs.prod ht)

theorem Box.vecOp (h : Box s t T) :
    Supported (t ×ˢ s) (vecOp T) := by
  rintro ⟨j,i⟩ hn
  by_cases hj : j ∈ t
  · exact h.inp.mat_eq_zero j (fun hi => hn ⟨hj, hi⟩)
  · exact h.out.mat_eq_zero hj i

theorem Boxed.vecOp (h : Boxed T) : FinSupp (vecOp T) :=
  let ⟨_, _, hs, ht, h⟩ := h
  h.vecOp.finSupp (ht.prod hs)

theorem Supported.onFst {x : Arr (I × K)}
    (hx : Supported (s ×ˢ r) x) (h : OutSupp t T) :
    Supported (t ×ˢ r) (onFst K T x) := by
  rintro ⟨j,k⟩ hn
  by_cases hk : k ∈ r
  · exact h.write _ j fun hj => hn ⟨hj, hk⟩
  · have : (fun i => x (i,k)) = 0 := funext fun i => hx (i,k) fun hp => hk hp.2
    change T (fun i => x (i,k)) j = _
    rw [this, map_zero, Pi.zero_apply]

theorem Supported.onSnd {x : Arr (K × I)}
    (hx : Supported (r ×ˢ s) x) (h : OutSupp t T) :
    Supported (r ×ˢ t) (onSnd K T x) := by
  rintro ⟨k,j⟩ hn
  by_cases hk : k ∈ r
  · exact h.write _ j fun hj => hn ⟨hk, hj⟩
  · have : (fun i => x (k,i)) = 0 := funext fun i => hx (k,i) fun hp => hk hp.1
    change T (fun i => x (k,i)) j = _
    rw [this, map_zero, Pi.zero_apply]

theorem OutSupp.crossOp (h : OutSupp t T) (g : OutSupp q S) :
    OutSupp (t ×ˢ q) (crossOp T S) := by
  rw [crossOp_eq]
  exact .of_write fun _ => ((supported_univ.mono (by simp) :
    Supported (Set.univ ×ˢ Set.univ) _).onSnd g).onFst h

theorem InSupp.crossOp (h : InSupp s T) (g : InSupp r S) :
    InSupp (s ×ˢ r) (crossOp T S) := by
  rw [crossOp_eq]
  refine .of_read fun x y he => funext fun (j,l) => ?_
  have hi (i) (hi : i ∈ s) :
      S (fun k => x (i,k)) l = S (fun k => y (i,k)) l :=
    congrFun (g.read (fun ⦃k⦄ hk => he (show (i,k) ∈ _ from ⟨hi, hk⟩))) l
  exact congrFun (h.read (fun ⦃i⦄ => hi i)) j

theorem Box.crossOp (h : Box s t T) (g : Box r q S) :
    Box (s ×ˢ r) (t ×ˢ q) (crossOp T S) :=
  ⟨h.inp.crossOp g.inp, h.out.crossOp g.out⟩

theorem Boxed.crossOp (h : Boxed T) (g : Boxed S) : Boxed (crossOp T S) :=
  let ⟨_, _, hs, ht, h⟩ := h
  let ⟨_, _, hr, hq, g⟩ := g
  (h.crossOp g).boxed (hs.prod hr) (ht.prod hq)

theorem crossOp_id (T : Op I J) :
    crossOp T (LinearMap.id : Op K K) = onFst K T := by
  rw [crossOp_eq, onSnd_id, LinearMap.comp_id]

theorem id_crossOp (T : Op I J) :
    crossOp (LinearMap.id : Op K K) T = onSnd K T := by
  rw [crossOp_eq, onFst_id, LinearMap.id_comp]

theorem OutSupp.transp (h : OutSupp t T) : InSupp t (transp T) := by
  refine .of_read fun x y he => ?_
  rw [transp_eq_star_adj, transp_eq_star_adj]
  exact congrArg star (h.adjoint.read fun _ hi => congrArg star (he hi))

theorem InSupp.transp (h : InSupp s T) : OutSupp s (transp T) := by
  refine .of_write fun _ i hi => ?_
  rw [transp_eq_star_adj, Pi.star_apply, h.adjoint.write _ i hi, star_zero]

theorem Box.transp (h : Box s t T) : Box t s (transp T) :=
  ⟨h.out.transp, h.inp.transp⟩

theorem Boxed.transp (h : Boxed T) : Boxed (transp T) :=
  let ⟨_, _, hs, ht, h⟩ := h
  h.transp.boxed ht hs

theorem InSupp.transp_transp (h : InSupp s T) (hs : s.Finite) :
    Micro.transp (Micro.transp T) = T := by
  rw [Micro.transp_transp, ← Micro.adj_adj, h.adj_adj hs]

theorem Boxed.transp_transp (h : Boxed T) :
    Micro.transp (Micro.transp T) = T := by
  rw [Micro.transp_transp, ← Micro.adj_adj, h.adj_adj]

theorem transp_comp_of_inSupp (h : InSupp s T) (hs : s.Finite) (U : Op K I) :
    transp (T ∘ₗ U) = transp U ∘ₗ transp T := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, transp_eq_star_adj, transp_eq_star_adj, transp_eq_star_adj,
    adj_comp_of_inSupp h hs, LinearMap.comp_apply, star_star]

theorem transp_comp_of_outSupp (h : OutSupp t T) (ht : t.Finite) (U : Op J K) :
    transp (U ∘ₗ T) = transp T ∘ₗ transp U := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, transp_eq_star_adj, transp_eq_star_adj, transp_eq_star_adj,
    adj_comp_of_outSupp h ht, LinearMap.comp_apply, star_star]

theorem Boxed.transp_comp (h : Boxed T) (U : Op J K) :
    Micro.transp (U ∘ₗ T) = Micro.transp T ∘ₗ Micro.transp U :=
  let ⟨_, _, _, ht, h⟩ := h
  transp_comp_of_outSupp h.out ht U

theorem Boxed.comp_transp (h : Boxed T) (U : Op K I) :
    Micro.transp (T ∘ₗ U) = Micro.transp U ∘ₗ Micro.transp T :=
  let ⟨_, _, hs, _, h⟩ := h
  transp_comp_of_inSupp h.inp hs U

private theorem slot_interchange (h : InSupp s T) (hs : s.Finite) (S : Op K L)
    (x : I → K → ℂ) (j l) :
    T (fun i => S (x i) l) j = S (fun k => T (fun i => x i k) j) l := by
  let := hs.fintype
  have he : (fun k => T (fun i => x i k) j) = ∑ i : s, mat T j i • x i :=
    funext fun k => by rw [Finset.sum_apply]; exact h.apply_eq_sum _ j
  rw [he, map_sum, Finset.sum_apply, h.apply_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; rfl

theorem onFst_onSnd_left (h : InSupp s T) (hs : s.Finite) (S : Op K L) :
    onFst L T ∘ₗ onSnd I S = onSnd J S ∘ₗ onFst K T :=
  LinearMap.ext fun x => funext fun (j,l) =>
    slot_interchange h hs S (fun i k => x (i,k)) j l

theorem onFst_onSnd_right (T : Op I J) (g : InSupp r S) (hr : r.Finite) :
    onFst L T ∘ₗ onSnd I S = onSnd J S ∘ₗ onFst K T :=
  LinearMap.ext fun x => funext fun (j,l) =>
    (slot_interchange g hr T (fun k i => x (i,k)) l j).symm

theorem vecOp_comp_of_transp {U : Op J K}
    (h : transp (U ∘ₗ T) = transp T ∘ₗ transp U) :
    vecOp (U ∘ₗ T) = onSnd K (transp T) (vecOp U) := by
  funext ⟨k,i⟩
  rw [vecOp_apply, ← mat_transp, h, mat, LinearMap.comp_apply]
  have e : transp U (unit k) = mat U k := funext fun _ => mat_transp ..
  rw [e]
  rfl

theorem vecOp_comp_of_inSupp (h : InSupp s T) (hs : s.Finite) (U : Op K I) :
    vecOp (T ∘ₗ U) = onSnd J (transp U) (vecOp T) :=
  vecOp_comp_of_transp (transp_comp_of_inSupp h hs U)

theorem vecOp_comp_of_outSupp (h : OutSupp t T) (ht : t.Finite) (U : Op J K) :
    vecOp (U ∘ₗ T) = onSnd K (transp T) (vecOp U) :=
  vecOp_comp_of_transp (transp_comp_of_outSupp h ht U)

theorem InSupp.vecOp_comp_transp (h : InSupp s T) (hs : s.Finite) (U : Op I K) :
    vecOp (U ∘ₗ Micro.transp T) = onSnd K T (vecOp U) := by
  rw [vecOp_comp_of_outSupp h.transp hs, h.transp_transp hs]

theorem InSupp.byRows_all (h : InSupp s T) (hs : s.Finite) (u : Wt I) :
    ByRows u T := by
  rw [← h.adj_adj hs]
  exact byRows_adj _

theorem Boxed.byRows_all (h : Boxed T) (u : Wt I) : ByRows u T :=
  let ⟨_, _, hs, _, h⟩ := h
  h.inp.byRows_all hs u

theorem Boxed.maps_all (h : Boxed T) (u : Wt I) (v : Wt J) : Maps u v T :=
  ((h.vecOp.fits _).self.bd (h.byRows_all _)).maps

/-! ## HS cost via projections -/

theorem ball_vec_diagOp {z : Wt I} :
    Ball (u.prod z) (vecOp (diagOp x)) a ↔ Ball (u * z) x a := by
  have hi : Function.Injective (fun i : I => (i,i)) := fun _ _ => congrArg Prod.fst
  have e : reindexOp (fun i => (i,i)) (vecOp (diagOp x)) = x :=
    funext fun i => by simp [reindexOp_apply, vecOp_apply, mat_diagOp]
  constructor
  · intro h
    exact e ▸ (show Ball (u * z) _ a from h.reindex hi)
  · intro h
    refine Ball.of_reindex hi ?_ ?_
    · rw [e]; exact h
    rintro ⟨i,j⟩ hn
    have : i ≠ j := by rintro rfl; exact hn ⟨_, rfl⟩
    simp [vecOp_apply, mat_diagOp, this]

theorem ball_vec_id {z : Wt I} :
    Ball (u.prod z) (vecOp LinearMap.id) a ↔ Ball (u * z) 1 a := by
  have he : diagOp (1 : Arr I) = LinearMap.id :=
    LinearMap.ext fun _ => funext fun _ => one_mul _
  rw [← he, ball_vec_diagOp]

theorem ball_vec_projOp (hs : s.Finite) (u : Wt I) :
    Ball (u.prod u⁻¹) (vecOp (projOp s)) (√s.ncard) := by
  rw [projOp, ball_vec_diagOp, mul_inv_cancel]
  refine Ball.sqrt_energy ?_
  have hc := fin_energy (s := hs.toFinset) (x := s.indicator (fun _ => (1 : ℂ)))
    (fun i hi => Set.indicator_of_notMem (by simpa using hi) _) 1
  have he :
      ∑ i ∈ hs.toFinset, ((1 : Wt I) i * ‖s.indicator (fun _ => (1 : ℂ)) i‖) ^ 2 =
      ∑ _i ∈ hs.toFinset, (1 : ℝ) :=
    Finset.sum_congr rfl fun i hi => by simp [hs.mem_toFinset.mp hi]
  rw [he, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card s hs] at hc
  exact hc

theorem Bd.vec_in (h : Bd u v T a) (g : InSupp s T) (hs : s.Finite) :
    Ball (v.prod u⁻¹) (vecOp T) (a * √s.ncard) := by
  have hg := h.vec_comp (ball_vec_projOp hs u)
  rwa [g] at hg

theorem Bd.vec_out (h : Bd u v T a) (g : OutSupp t T) (ht : t.Finite) :
    Ball (v.prod u⁻¹) (vecOp T) (a * √t.ncard) := by
  rw [mul_comm]
  have hg := (ball_vec_projOp ht v).vec_comp h (bd_projOp ..).maps
  rwa [g] at hg

theorem Bd.vec_in_one (h : Bd 1 1 T a) (g : InSupp s T) (hs : s.Finite) :
    Ball 1 (vecOp T) (a * √s.ncard) := by
  simpa using h.vec_in g hs

theorem Bd.vec_out_one (h : Bd 1 1 T a) (g : OutSupp t T) (ht : t.Finite) :
    Ball 1 (vecOp T) (a * √t.ncard) := by
  simpa using h.vec_out g ht

end

/-! ## Nonstandard estimates -/

open Ultra

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}
variable {I J K L : Hy Type}
variable {u : Family (Wt I)} {v : Family (Wt J)} {w : Family (Wt K)} {z : Family (Wt L)}
variable {x : Family (Arr I)} {y : Family (Arr J)} {p : Family (Arr (I × J))}
variable {T : Family (Op I J)} {S : Family (Op K L)} {U : Family (Op J K)}
variable {A B : Hy ℝ}

theorem RBall.swap (h : RBall R (u.prod v) p A) :
    RBall R (v.prod u) (fun i => p i.swap) A :=
  GBound.map h (.of_forall (fun _ => Ball.swap))

theorem RBall.swap_one (h : RBall R 1 p A) :
    RBall R 1 (fun i : J × I => p i.swap) A :=
  GBound.map h (.of_forall (fun _ => Ball.swap_one))

theorem RBall.rows (h : RBall R (u.prod v) p A) :
    RBall R u (fun i => ↑(wnorm v (fun j => p (i,j)))) A :=
  GBound.map h (.of_forall (fun _ => Ball.rows))

theorem RBall.cols (h : RBall R (u.prod v) p A) :
    RBall R v (fun j => ↑(wnorm u (fun i => p (i,j)))) A :=
  GBound.map h (.of_forall (fun _ => Ball.cols))

theorem RBd.onFst (h : RBd R u v T A) (w : Family (Wt K)) :
    RBd R (u.prod w) (v.prod w) (onFst K T) A :=
  GBound.map h (.of_forall (fun _ h => Bd.onFst h w))

theorem RBd.onSnd (h : RBd R u v T A) (w : Family (Wt K)) :
    RBd R (w.prod u) (w.prod v) (onSnd K T) A :=
  GBound.map h (.of_forall (fun _ h => Bd.onSnd h w))

theorem RBd.onFst_one (h : RBd R 1 1 T A) (K : Hy Type) :
    RBd R 1 1 (Micro.onFst K T) A :=
  GBound.map h (.of_forall (fun _ h => Bd.onFst_one h K))

theorem RBd.onSnd_one (h : RBd R 1 1 T A) (K : Hy Type) :
    RBd R 1 1 (Micro.onSnd K T) A :=
  GBound.map h (.of_forall (fun _ h => Bd.onSnd_one h K))

theorem RBd.transp (h : RBd R u v T A) :
    RBd R v⁻¹ u⁻¹ (transp T) A :=
  GBound.map h (.of_forall (fun _ => Bd.transp))

theorem RBd.transp_one (h : RBd R 1 1 T A) :
    RBd R 1 1 (Micro.transp T) A :=
  GBound.map h (.of_forall (fun _ => Bd.transp_one))

theorem RBall.bd (h : RBall R (v.prod u⁻¹) (vecOp T) A) (g : Ev (ByRows u T)) :
    RBd R u v T A :=
  GBound.map h (g.mono fun g _ h => Ball.bd h g)

theorem RBall.bd_one (h : RBall R 1 (vecOp T) A) (g : Ev (ByRows 1 T)) :
    RBd R 1 1 T A :=
  GBound.map h (g.mono fun g _ h => Ball.bd_one h g)

theorem rBd_liftK_of_hs {m : Family (J → I → ℂ)}
    (h : RBall R (v.prod u⁻¹) (fun p => m p.1 p.2) A) :
    RBd R u v (liftK m) A :=
  GBound.map h (.of_forall (fun _ => bd_liftK_of_hs))

theorem rBd_liftK_of_hs_one {m : Family (J → I → ℂ)}
    (h : RBall R 1 (fun p : J × I => m p.1 p.2) A) :
    RBd R 1 1 (liftK m) A :=
  GBound.map h (.of_forall (fun _ => bd_liftK_of_hs_one))

theorem rBall_vec_diagOp {z : Family (Wt I)} :
    RBall R (u.prod z) (vecOp (diagOp x)) A ↔ RBall R (u * z) x A :=
  ⟨fun h => GBound.map h (.of_forall (fun _ => ball_vec_diagOp.mp)),
    fun h => GBound.map h (.of_forall (fun _ => ball_vec_diagOp.mpr))⟩

theorem rBall_vec_id {z : Family (Wt I)} :
    RBall R (u.prod z) (vecOp LinearMap.id) A ↔ RBall R (u * z) 1 A :=
  ⟨fun h => GBound.map h (.of_forall (fun _ => ball_vec_id.mp)),
    fun h => GBound.map h (.of_forall (fun _ => ball_vec_id.mpr))⟩

theorem RBall.vec_transp (h : RBall R (v.prod u) (vecOp T) A) :
    RBall R (u.prod v) (vecOp (transp T)) A :=
  GBound.map h (.of_forall (fun _ => Ball.vec_transp))

theorem RBall.vec_transp_one (h : RBall R 1 (vecOp T) A) :
    RBall R 1 (vecOp (transp T)) A :=
  GBound.map h (.of_forall (fun _ => Ball.vec_transp_one))

theorem RBall.vec_adj (h : RBall R (v.prod u) (vecOp T) A) :
    RBall R (u.prod v) (vecOp (adj T)) A :=
  GBound.map h (.of_forall (fun _ => Ball.vec_adj))

theorem RBall.vec_adj_one (h : RBall R 1 (vecOp T) A) :
    RBall R 1 (vecOp (adj T)) A :=
  GBound.map h (.of_forall (fun _ => Ball.vec_adj_one))

variable [rel : GRel R b]
include rel

section
variable {X Y Z : Hy Type} {f : Family X} {g : Family Y} {h : Family Z}
variable {p : Family (Gauge X)} {q : Family (Gauge Y)} {r : Family (Gauge Z)}

private theorem tensorLeft (hf : GBound R p f A) (hg : GBound b.Bound q g B)
    (e : Ev (∀ a d, p f a → q g d → r h (a * d))) :
    GBound R r h (A * B) :=
  let ⟨a, hf, ha⟩ := hf
  let ⟨d, hg, hd⟩ := hg
  ⟨a * d, filter_all _i => (¡e) _ _ ¡hf ¡hg, GRel.mul_left ha hd⟩

private theorem tensorRight (hf : GBound b.Bound p f A) (hg : GBound R q g B)
    (e : Ev (∀ a d, p f a → q g d → r h (a * d))) :
    GBound R r h (A * B) :=
  let ⟨a, hf, ha⟩ := hf
  let ⟨d, hg, hd⟩ := hg
  ⟨a * d, filter_all _i => (¡e) _ _ ¡hf ¡hg, GRel.mul_right ha hd⟩

end

theorem RBall.outer (h : RBall R u x A) (g : OBall b v y B) :
    RBall R (u.prod v) (Micro.outer x y) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Ball.outer))

theorem RBall.outer_right (h : OBall b u x A) (g : RBall R v y B) :
    RBall R (u.prod v) (Micro.outer x y) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Ball.outer))

theorem RBall.outer_one (h : RBall R 1 x A) (g : OBall b 1 y B) :
    RBall R 1 (Micro.outer x y) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Ball.outer_one))

theorem RBall.outer_one_right (h : OBall b 1 x A) (g : RBall R 1 y B) :
    RBall R 1 (Micro.outer x y) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Ball.outer_one))

theorem RBd.crossOp (h : RBd R u v T A) (g : OBd b w z S B) :
    RBd R (u.prod w) (v.prod z) (Micro.crossOp T S) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Bd.crossOp))

theorem RBd.crossOp_right (h : OBd b u v T A) (g : RBd R w z S B) :
    RBd R (u.prod w) (v.prod z) (Micro.crossOp T S) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Bd.crossOp))

theorem RBd.crossOp_one (h : RBd R 1 1 T A) (g : OBd b 1 1 S B) :
    RBd R 1 1 (Micro.crossOp T S) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Bd.crossOp_one))

theorem RBd.crossOp_one_right (h : OBd b 1 1 T A) (g : RBd R 1 1 S B) :
    RBd R 1 1 (Micro.crossOp T S) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Bd.crossOp_one))

theorem RBall.vec_crossOp (h : RBall R (v.prod u) (vecOp T) A)
    (g : OBall b (z.prod w) (vecOp S) B) :
    RBall R ((v.prod z).prod (u.prod w)) (vecOp (crossOp T S)) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Ball.vec_crossOp))

theorem RBall.vec_crossOp_right (h : OBall b (v.prod u) (vecOp T) A)
    (g : RBall R (z.prod w) (vecOp S) B) :
    RBall R ((v.prod z).prod (u.prod w)) (vecOp (crossOp T S)) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Ball.vec_crossOp))

theorem RBall.vec_crossOp_one (h : RBall R 1 (vecOp T) A) (g : OBall b 1 (vecOp S) B) :
    RBall R 1 (vecOp (crossOp T S)) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Ball.vec_crossOp_one))

theorem RBall.vec_crossOp_one_right (h : OBall b 1 (vecOp T) A) (g : RBall R 1 (vecOp S) B) :
    RBall R 1 (vecOp (crossOp T S)) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Ball.vec_crossOp_one))

theorem RBd.vec_comp (h : RBd R v w U A) (g : OBall b (v.prod u) (vecOp T) B) :
    RBall R (w.prod u) (vecOp (U ∘ₗ T)) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Bd.vec_comp))

theorem RBd.vec_comp_right (h : OBd b v w U A) (g : RBall R (v.prod u) (vecOp T) B) :
    RBall R (w.prod u) (vecOp (U ∘ₗ T)) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Bd.vec_comp))

theorem RBd.vec_comp_one (h : RBd R 1 1 U A) (g : OBall b 1 (vecOp T) B) :
    RBall R 1 (vecOp (U ∘ₗ T)) (A * B) :=
  tensorLeft h g (.of_forall (fun _ _ => Bd.vec_comp_one))

theorem RBd.vec_comp_one_right (h : OBd b 1 1 U A) (g : RBall R 1 (vecOp T) B) :
    RBall R 1 (vecOp (U ∘ₗ T)) (A * B) :=
  tensorRight h g (.of_forall (fun _ _ => Bd.vec_comp_one))

theorem RBall.vec_comp (h : RBall R (w.prod v⁻¹) (vecOp U) A) (g : OBd b u v T B)
    (hu : Ev (Maps v w U)) :
    RBall R (w.prod u⁻¹) (vecOp (U ∘ₗ T)) (A * B) :=
  tensorLeft h g (hu.mono fun hu _ _ h g => Ball.vec_comp h g hu)

theorem RBall.vec_comp_right (h : OBall b (w.prod v⁻¹) (vecOp U) A) (g : RBd R u v T B)
    (hu : Ev (Maps v w U)) :
    RBall R (w.prod u⁻¹) (vecOp (U ∘ₗ T)) (A * B) :=
  tensorRight h g (hu.mono fun hu _ _ h g => Ball.vec_comp h g hu)

theorem RBall.vec_comp_one (h : RBall R 1 (vecOp U) A) (g : OBd b 1 1 T B)
    (hu : Ev (Maps 1 1 U)) :
    RBall R 1 (vecOp (U ∘ₗ T)) (A * B) :=
  tensorLeft h g (hu.mono fun hu _ _ h g => Ball.vec_comp_one h g hu)

theorem RBall.vec_comp_one_right (h : OBall b 1 (vecOp U) A) (g : RBd R 1 1 T B)
    (hu : Ev (Maps 1 1 U)) :
    RBall R 1 (vecOp (U ∘ₗ T)) (A * B) :=
  tensorRight h g (hu.mono fun hu _ _ h g => Ball.vec_comp_one h g hu)

theorem RBd.vec_in {s : Family (Set I)} (h : RBd R u v T A)
    (g : Ev (InSupp s T)) (hs : Ev s.Finite) :
    RBall R (v.prod u⁻¹) (vecOp T) (A * √s.ncard) :=
  let ⟨a, h, ha⟩ := h
  ⟨a * √s.ncard, filter_all _i => Bd.vec_in ¡h ¡g ¡hs, GRel.mul_left ha (.refl _)⟩

theorem RBd.vec_out {s : Family (Set J)} (h : RBd R u v T A)
    (g : Ev (OutSupp s T)) (hs : Ev s.Finite) :
    RBall R (v.prod u⁻¹) (vecOp T) (A * √s.ncard) :=
  let ⟨a, h, ha⟩ := h
  ⟨a * √s.ncard, filter_all _i => Bd.vec_out ¡h ¡g ¡hs, GRel.mul_left ha (.refl _)⟩

theorem RBd.vec_in_one {s : Family (Set I)} (h : RBd R 1 1 T A)
    (g : Ev (InSupp s T)) (hs : Ev s.Finite) :
    RBall R 1 (vecOp T) (A * √s.ncard) :=
  let ⟨a, h, ha⟩ := h
  ⟨a * √s.ncard, filter_all _i => Bd.vec_in_one ¡h ¡g ¡hs, GRel.mul_left ha (.refl _)⟩

theorem RBd.vec_out_one {s : Family (Set J)} (h : RBd R 1 1 T A)
    (g : Ev (OutSupp s T)) (hs : Ev s.Finite) :
    RBall R 1 (vecOp T) (A * √s.ncard) :=
  let ⟨a, h, ha⟩ := h
  ⟨a * √s.ncard, filter_all _i => Bd.vec_out_one ¡h ¡g ¡hs, GRel.mul_left ha (.refl _)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
