module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operators between weighted spaces

* `TestBd`: the bound on finite inputs ⇒ dual bound on `adj`.
* `ByRows`: agrees with matrix multiplication on an input space
  whenever the row sum converges. Then `TestBd` ⇒ `Bd`.
  Applies to the canonical lifts (`Produces`), or improved estimates
  when we already know continuity to some weaker output weight.
* `Maps` implies the matrix formula, weak continuity on bounded balls,
  the adjoint pairing formula, etc.
* Compactness/limits of operators.
* Weak (coordinatewise) integration.
* Schur estimates; also with arbitrary blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

variable {I J K L : Type} {w : Wt I} {z : Wt J} {v : Wt K}
  {T S : Op I J} {U : Op J K} {x : Arr I} {y : Arr J} {c d r s : ℝ}
  {α : Type*} {l : Filter α}

/-! ## Testing the bound -/

/-- Bounds on finitely supported inputs (so depends only on
the matrix of the operator). -/
def TestBd (w : Wt I) (z : Wt J) (T : Op I J) (c : ℝ) : Prop :=
  ∀ x, FinSupp x → Ball w x 1 → Ball z (T x) c

theorem Bd.test (hT : Bd w z T c) : TestBd w z T c :=
  fun _ _ hx => hT.ap_one hx

theorem TestBd.of_pair
    (h : ∀ x y, FinSupp x → FinSupp y → Ball w x 1 → Ball z⁻¹ y 1 →
      ‖pair y (T x)‖ ≤ c) :
    TestBd w z T c :=
  fun x hx ux => .of_dual fun y hy => h x y hx hy ux

theorem TestBd.of_pair_re
    (h : ∀ x y, FinSupp x → FinSupp y → Ball w x 1 → Ball z⁻¹ y 1 →
      (pair y (T x)).re ≤ c) :
    TestBd w z T c :=
  fun x hx ux => .of_dual_re fun y hy => h x y hx hy ux

theorem TestBd.pair_le (hT : TestBd w z T c)
    (hx : FinSupp x) (ux : Ball w x 1) (uy : Ball z⁻¹ y 1) :
    ‖pair y (T x)‖ ≤ c :=
  (uy.pair_le (hT _ hx ux)).trans_eq (one_mul c)

theorem TestBd.ap (hT : TestBd w z T c)
    (hx : FinSupp x) (ux : Ball w x r) :
    Ball z (T x) (c * r) := by
  have h := (hT _ (hx.rsmul _) ux.normalize).rsmul r
  rwa [← T.map_smul_of_tower, ux.denormalize, abs_of_nonneg ux.nonneg, mul_comm] at h

theorem TestBd.nonneg (hT : TestBd w z T c) : 0 ≤ c :=
  (hT _ .zero (.zero_of_nonneg zero_le_one)).nonneg

theorem TestBd.mat_le (hT : TestBd w z T c) (j i) : z j * ‖mat T j i‖ ≤ c * w i :=
  (hT.ap (.unit i) (ball_unit w i)).coord j

theorem TestBd.mono (hT : TestBd w z T c) (h : c ≤ d) : TestBd w z T d :=
  fun x hx ux => (hT x hx ux).mono h

theorem TestBd.congr (hT : TestBd w z T c) (h : ∀ j i, mat T j i = mat S j i) :
    TestBd w z S c :=
  fun x hx ux => by rw [← hx.apply_eq h]; exact hT x hx ux

theorem TestBd.add (hT : TestBd w z T c) (hS : TestBd w z S d) :
    TestBd w z (T+S) (c+d) :=
  fun x hx ux => (hT x hx ux).add (hS x hx ux)

theorem TestBd.smul (hT : TestBd w z T c) (a : ℂ) :
    TestBd w z (a • T) (‖a‖ * c) :=
  fun _ hx ux => (hT _ hx ux).smul a

theorem TestBd.wmono (hT : TestBd w z T c) {w' z'} (hw : w ≤ w') (hz : z' ≤ z) :
    TestBd w' z' T c :=
  fun _ hx ux => (hT _ hx (ux.wmono hw)).wmono hz

theorem Bd.comp_test (hU : Bd z v U d) (hT : TestBd w z T c) :
    TestBd w v (U ∘ₗ T) (d * c) :=
  fun _ hx ux => hU.ap (hT _ hx ux)

theorem TestBd.comp (hU : TestBd z v U d) (hT : TestBd w z T c)
    (hf : ∀ i, FinSupp (T (unit i))) :
    TestBd w v (U ∘ₗ T) (d * c) :=
  fun _ hx ux => hU.ap (hx.map hf) (hT _ hx ux)

theorem TestBd.adj (hT : TestBd w z T c) :
    Bd z⁻¹ w⁻¹ (adj T) c :=
  .of_unit_ball fun y uy => .of_dual_inv fun x hx ux => by
    rw [← conj_pair, hx.pair_adj, conj_pair]
    exact hT.pair_le hx ux uy

theorem Bd.adj (hT : Bd w z T c) : Bd z⁻¹ w⁻¹ (adj T) c :=
  hT.test.adj

theorem Maps.adj (hT : Maps w z T) : Maps z⁻¹ w⁻¹ (adj T) :=
  hT.self.adj.maps

theorem TestBd.liftK (hT : TestBd w z T c) :
    Bd w z (liftK (mat T)) c := by
  simpa only [adj_adj, inv_inv] using hT.adj.adj

theorem bd_liftK_mat_iff :
    Bd w z (liftK (mat T)) c ↔ TestBd w z T c :=
  ⟨fun h => h.test.congr (mat_liftK _), TestBd.liftK⟩

theorem testBd_adj_iff :
    TestBd z⁻¹ w⁻¹ (adj T) c ↔ TestBd w z T c :=
  ⟨fun h => bd_liftK_mat_iff.mp (by simpa only [adj_adj, inv_inv] using h.adj),
    fun h => h.adj.test⟩

theorem bd_adj_iff :
    Bd z⁻¹ w⁻¹ (adj T) c ↔ TestBd w z T c :=
  ⟨fun h => testBd_adj_iff.mp h.test, TestBd.adj⟩

/-! ## Matrix formula and improved estimates -/

/-- `Produces` on the space at `w`. -/
def ByRows (w : Wt I) (T : Op I J) : Prop :=
  ∀ ⦃x⦄, Fits w x → ∀ j {a}, HasSum (fun i => mat T j i * x i) a → T x j = a

theorem Produces.byRows {M} (h : Produces T M) : ByRows w T :=
  fun _ _ j _ => h.self j _ _

theorem byRows_liftK (M : J → I → ℂ) : ByRows w (liftK M) :=
  (produces_liftK M).byRows

theorem byRows_adj (S : Op J I) : ByRows w (adj S) :=
  byRows_liftK _

theorem ByRows.wmono (h : ByRows w T) {w'} (hw : w ≤ w') :
    ByRows w' T :=
  fun _ hx => h (hx.wmono hw)

theorem hasSum_mat_iff (j) {a} :
    HasSum (fun i => mat T j i * x i) a ↔
    Tendsto (fun t : Finset I => T (projOp t x) j) atTop (𝓝 a) := by
  simp_rw [apply_proj_sum]
  rfl

theorem ByRows.of_tendsto
    (h : ∀ x, Fits w x → Tendsto (fun t : Finset I => T (projOp t x)) atTop (𝓝 (T x))) :
    ByRows w T :=
  fun x hx j _ ha => tendsto_nhds_unique (tendsto_pi_nhds.mp (h x hx) j)
    ((hasSum_mat_iff j).mp ha)

theorem Maps.hasSum (hT : Maps w z T) (hx : Fits w x) (j) :
    HasSum (fun i => mat T j i * x i) (T x j) :=
  (hasSum_mat_iff j).mpr <| tendsto_pi_nhds.mp (hx.tendsto_proj.map hT).tendsto j

theorem Maps.byRows (hT : Maps w z T) : ByRows w T :=
  fun _ hx j _ ha => (hT.hasSum hx j).unique ha

theorem Maps.eq_of_mat (hT : Maps w z T) (hS : ByRows w S)
    (h : ∀ j i, mat T j i = mat S j i) (hx : Fits w x) :
    T x = S x :=
  funext fun j => (hS hx j (by simpa only [h] using hT.hasSum hx j)).symm

theorem Bd.congr_mat (hT : Bd w z T c) (hS : ByRows w S)
    (h : ∀ j i, mat T j i = mat S j i) :
    Bd w z S c :=
  hT.congr fun _ => hT.maps.eq_of_mat hS h

/-- The finite test suffices. -/
theorem TestBd.bd (h : TestBd w z T c) (hT : ByRows w T) : Bd w z T c :=
  h.liftK.congr_mat hT (mat_liftK _)

theorem ByRows.bd_iff (hT : ByRows w T) : Bd w z T c ↔ TestBd w z T c :=
  ⟨Bd.test, fun h => h.bd hT⟩

theorem Bd.of_test (hT : ByRows w T) (h : TestBd w z T c) : Bd w z T c :=
  h.bd hT

theorem Bd.of_pair (hT : ByRows w T)
    (h : ∀ x y, FinSupp x → FinSupp y → Ball w x 1 → Ball z⁻¹ y 1 →
      ‖pair y (T x)‖ ≤ c) :
    Bd w z T c :=
  .of_test hT (.of_pair h)

theorem ByRows.bd_adj_iff (hT : ByRows w T) :
    Bd z⁻¹ w⁻¹ (adj T) c ↔ Bd w z T c :=
  Micro.bd_adj_iff.trans hT.bd_iff.symm

theorem Maps.hasSum_comp (hU : Maps z v U)
    (h : ∀ i, Fits z (T (unit i))) (k i) :
    HasSum (fun j => mat U k j * mat T j i) (mat (U ∘ₗ T) k i) :=
  hU.hasSum (h i) k

theorem Maps.mat_comp (hU : Maps z v U) (hT : Maps w z T) (k i) :
    mat (U ∘ₗ T) k i = ∑' j, mat U k j * mat T j i :=
  (hU.hasSum_comp (fun i => hT.ap (ball_unit w i).fits) k i).tsum_eq.symm

theorem Maps.liftK_mat (hT : Maps w z T) (hx : Fits w x) :
    liftK (mat T) x = T x :=
  (hT.eq_of_mat (byRows_liftK _) (fun j i => (mat_liftK _ j i).symm) hx).symm

theorem Maps.adj_adj (hT : Maps w z T) (hx : Fits w x) :
    Micro.adj (Micro.adj T) x = T x := by
  rw [Micro.adj_adj]
  exact hT.liftK_mat hx

theorem Maps.pair_adj_left (hT : Maps w z T) (hx : Fits w x) (hy : Fits z⁻¹ y) :
    pair (Micro.adj T y) x = pair y (T x) := by
  have hx' := hx.tendsto_proj
  have hy' := hx'.map hT
  obtain ⟨_, hb⟩ := hx'.bound hx
  obtain ⟨_, hb'⟩ := hy'.bound (hT.ap hx)
  refine tendsto_nhds_unique ((hT.adj.ap hy).tendsto_pair hx'.tendsto hb)
    ((hy.tendsto_pair hy'.tendsto hb').congr fun t => ?_)
  rw [← conj_pair, ← (FinSupp.proj_finset t x).pair_adj, conj_pair]

theorem Maps.pair_adj (hT : Maps w z T) (hx : Fits w x) (hy : Fits z⁻¹ y) :
    pair x (Micro.adj T y) = pair (T x) y := by
  rw [← conj_pair, hT.pair_adj_left hx hy, conj_pair]

theorem Maps.apply_eq (hT : Maps w z T) (hx : Fits w x) (j) :
    T x j = pair (Micro.adj T (unit j)) x := by
  rw [hT.pair_adj_left hx (ball_unit _ j).fits, pair_unit_left]

theorem Maps.adj_comp_of_columns (hU : Maps z v U)
    (h : ∀ i, Fits z (T (unit i))) {u : Arr K} (hu : Fits v⁻¹ u) :
    Micro.adj (U ∘ₗ T) u = Micro.adj T (Micro.adj U u) :=
  funext fun i => by rw [adj_apply, adj_apply, hU.pair_adj (h i) hu]; rfl

theorem Maps.adj_comp (hU : Maps z v U) (hT : Maps w z T)
    {u : Arr K} (hu : Fits v⁻¹ u) :
    Micro.adj (U ∘ₗ T) u = Micro.adj T (Micro.adj U u) :=
  hU.adj_comp_of_columns (fun i => hT.ap (ball_unit w i).fits) hu

/-! ## Passing weights through -/

theorem bd_weightOp_comp_iff {z' : Wt J} :
    Bd w z (weightOp z' ∘ₗ T) c ↔ Bd w (z*z') T c :=
  ⟨fun h => .of_unit_ball fun _ hx => ball_weightOp_iff.mp (h.ap_one hx),
   fun h => .of_unit_ball fun _ hx => ball_weightOp_iff.mpr (h.ap_one hx)⟩

theorem bd_comp_weightOp_iff {w' : Wt I} :
    Bd w z (T ∘ₗ weightOp w') c ↔ Bd (w / w') z T c := by
  constructor
  · intro h
    refine .of_unit_ball fun x hx => ?_
    rw [← weightOp_cancel_inv_left w' x]
    exact h.ap_one <| ball_weightOp_iff.mpr (by rwa [← div_eq_mul_inv])
  · intro h
    exact .of_unit_ball fun _ hx => h.ap_one <| ball_weightOp_iff.mpr (by rwa [div_mul_cancel])

theorem testBd_weightOp_comp_iff {z' : Wt J} :
    TestBd w z (weightOp z' ∘ₗ T) c ↔ TestBd w (z*z') T c :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ball_weightOp_iff

theorem testBd_comp_weightOp_iff {w' : Wt I} :
    TestBd w z (T ∘ₗ weightOp w') c ↔ TestBd (w / w') z T c := by
  constructor
  · intro h x hx ux
    rw [← weightOp_cancel_inv_left w' x]
    exact h _ (hx.weight _) <| ball_weightOp_iff.mpr (by rwa [← div_eq_mul_inv])
  · intro h _ hx ux
    exact h _ (hx.weight _) <| ball_weightOp_iff.mpr (by rwa [div_mul_cancel])

/-- Conjugate by the weights, to act on plain ℓ². -/
def normalizeOp (w : Wt I) (z : Wt J) (T : Op I J) : Op I J :=
  weightOp z ∘ₗ T ∘ₗ weightOp w⁻¹

theorem mat_normalizeOp (w : Wt I) (z : Wt J) (T : Op I J) (j i) :
    mat (normalizeOp w z T) j i = (z j : ℂ) * mat T j i / w i := by
  simp [normalizeOp, weightOp, mat_diagOp_comp, mat_comp_diagOp, div_eq_mul_inv, mul_assoc]

theorem norm_mat_normalizeOp (w : Wt I) (z : Wt J) (T : Op I J) (j i) :
    ‖mat (normalizeOp w z T) j i‖ = z j * ‖mat T j i‖ / w i := by
  simp [mat_normalizeOp, abs_of_pos (z.pos j), abs_of_pos (w.pos i)]

theorem bd_normalizeOp_iff :
    Bd 1 1 (normalizeOp w z T) c ↔ Bd w z T c := by
  simp [normalizeOp, bd_weightOp_comp_iff, bd_comp_weightOp_iff]

theorem testBd_normalizeOp_iff :
    TestBd 1 1 (normalizeOp w z T) c ↔ TestBd w z T c := by
  simp [normalizeOp, testBd_weightOp_comp_iff, testBd_comp_weightOp_iff]

/-- Adjoint relative to the weighted Hilbert structures. -/
def wadj (w : Wt I) (z : Wt J) (T : Op I J) : Op J I :=
  weightOp (w * w)⁻¹ ∘ₗ adj T ∘ₗ weightOp (z * z)

theorem bd_wadj_iff :
    Bd z w (wadj w z T) c ↔ TestBd w z T c := by
  rw [wadj, bd_weightOp_comp_iff, bd_comp_weightOp_iff,
    show w * (w*w)⁻¹ = w⁻¹ by group, show z / (z*z) = z⁻¹ by rw [div_eq_mul_inv]; group, bd_adj_iff]

theorem Bd.wadj (hT : Bd w z T c) : Bd z w (wadj w z T) c :=
  bd_wadj_iff.mpr hT.test

theorem Maps.wadj (hT : Maps w z T) : Maps z w (wadj w z T) :=
  hT.self.wadj.maps

theorem Maps.wpair_wadj_left (hT : Maps w z T) (hx : Fits w x) (hy : Fits z y) :
    wpair w (Micro.wadj w z T y) x = wpair z y (T x) := by
  rw [wpair_eq, wpair_eq, Micro.wadj, LinearMap.comp_apply, weightOp_cancel_inv_left]
  exact hT.pair_adj_left hx hy.self.dualWeight.fits

theorem Maps.wpair_wadj (hT : Maps w z T) (hx : Fits w x) (hy : Fits z y) :
    wpair w x (Micro.wadj w z T y) = wpair z (T x) y := by
  rw [← conj_wpair, hT.wpair_wadj_left hx hy, conj_wpair]

/-- TT* trick via finite tests. -/
theorem TestBd.of_wadj_comp (hc : 0 ≤ c)
    (hf : ∀ i, Fits z (T (unit i)))
    (h : TestBd w w (Micro.wadj w z T ∘ₗ T) (c^2)) :
    TestBd w z T c := by
  intro x hx ux
  have hy : Fits z (T x) := by
    rw [← hx.sum_unit, map_sum]
    exact Fits.sum (fun i _ => by rw [map_smul]; exact (hf i).smul _)
  rw [hy.ball_iff_wpair]
  have hp : wpair w (wadj w z T (T x)) x = wpair z (T x) (T x) := by
    rw [wpair_eq, wpair_eq, wadj, LinearMap.comp_apply, weightOp_cancel_inv_left,
      LinearMap.comp_apply, ← conj_pair, hx.pair_adj, conj_pair]
  rw [← hp]
  exact ⟨hc, (Complex.re_le_norm _).trans (((h x hx ux).wpair_le ux).trans_eq (mul_one _))⟩

theorem Bd.of_wadj_comp (hT : Maps w z T) (hc : 0 ≤ c)
    (h : TestBd w w (Micro.wadj w z T ∘ₗ T) (c^2)) :
    Bd w z T c :=
  .of_test hT.byRows (.of_wadj_comp hc (fun i => hT.ap (ball_unit w i).fits) h)

/-! ## Weak operator convergence -/

section
variable {A : α → Op I J}

theorem FinSupp.tendsto_apply (hx : FinSupp x)
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i))) :
    Tendsto (fun a => A a x) l (𝓝 (T x)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp_rw [hx.apply_eq_sum]
  exact tendsto_finsetSum _ fun i _ => (h j i).mul_const _

theorem TestBd.of_tendsto₂ [l.NeBot] {ρ : α → ℝ}
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)))
    (hρ : Tendsto ρ l (𝓝 c)) (hb : ∀ᶠ a in l, TestBd w z (A a) (ρ a)) :
    TestBd w z T c :=
  fun x hx ux => .of_tendsto₂ (hx.tendsto_apply h) hρ (hb.mono fun _ h => h x hx ux)

theorem TestBd.of_tendsto [l.NeBot]
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)))
    (hb : ∀ᶠ a in l, TestBd w z (A a) c) :
    TestBd w z T c :=
  .of_tendsto₂ h tendsto_const_nhds hb

theorem Bd.of_tendsto₂ [l.NeBot] {ρ : α → ℝ} (hT : ByRows w T)
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)))
    (hρ : Tendsto ρ l (𝓝 c)) (hb : ∀ᶠ a in l, Bd w z (A a) (ρ a)) :
    Bd w z T c :=
  .of_test hT (.of_tendsto₂ h hρ (hb.mono fun _ h => h.test))

theorem Bd.of_tendsto [l.NeBot] (hT : ByRows w T)
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)))
    (hb : ∀ᶠ a in l, Bd w z (A a) c) :
    Bd w z T c :=
  .of_tendsto₂ hT h tendsto_const_nhds hb

theorem isClosed_mat (w : Wt I) (z : Wt J) (c : ℝ) :
    IsClosed {M | Bd w z (liftK M) c} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hb h =>
    Bd.of_tendsto (byRows_liftK _) (A := fun M => liftK M)
      (fun j i => by
        simpa only [mat_liftK, id] using
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_id'.mpr h) j) i)
      (le_principal_iff.mp hb)

theorem isCompact_mat (w : Wt I) (z : Wt J) (c : ℝ) :
    IsCompact {M | Bd w z (liftK M) c} :=
  (isCompact_pi_infinite fun j => isCompact_pi_infinite fun i =>
    isCompact_closedBall (0 : ℂ) (c * w i / z j)).of_isClosed_subset
      (isClosed_mat w z c)
      (fun _ (h : Bd _ _ _ _) j i => by
        simpa using (le_div_iff₀' (z.pos j)).mpr (h.mat_le j i))

theorem tendsto_mat_adj
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i))) (i j) :
    Tendsto (fun a => mat (adj (A a)) i j) l (𝓝 (mat (adj T) i j)) := by
  simpa using (h j i).star

variable {f : α → Arr I}

theorem tendsto_apply_of_adj
    (hb : ∀ᶠ a in l, Bd w z (A a) c) (hT : ByRows w T)
    (h : ∀ j, WTendsto w⁻¹ (fun a => adj (A a) (unit j)) l (adj T (unit j)))
    (hf : Tendsto f l (𝓝 x)) (hu : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => A a (f a)) l (𝓝 (T x)) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  have h' (j i) : Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)) := by
    have ha := tendsto_pi_nhds.mp (h j).tendsto i
    change Tendsto (fun a => mat (adj (A a)) i j) l (𝓝 (mat (adj T) i j)) at ha
    simpa using ha.star
  have ht := (Bd.of_tendsto hT h' hb).maps
  refine tendsto_pi_nhds.mpr fun j => ?_
  rw [ht.apply_eq (Ball.of_tendsto hf hu).fits]
  refine ((h j).pair_weak (ht.adj.ap (ball_unit _ j).fits) hf hu).congr' ?_
  filter_upwards [hb, hu] with a ha hu
  exact (ha.maps.apply_eq hu.fits j).symm

theorem Maps.tendsto (hT : Maps w z T) (h : Tendsto f l (𝓝 x))
    (hb : ∀ᶠ i in l, Ball w (f i) r) :
    Tendsto (fun i => T (f i)) l (𝓝 (T x)) :=
  tendsto_apply_of_adj (Eventually.of_forall fun _ => hT.self) hT.byRows (fun _ => .const) h hb

theorem Maps.continuousOn (hT : Maps w z T) (r : ℝ) :
    ContinuousOn T {x | Ball w x r} :=
  fun _ _ => hT.tendsto (r := r) (tendsto_id'.mpr nhdsWithin_le_nhds) self_mem_nhdsWithin

theorem WTendsto.pair_weak' (hf : WTendsto w f l x) (hx : Fits w x)
    {g : α → Arr I} {y : Arr I} (hg : Tendsto g l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w⁻¹ (g a) r) :
    Tendsto (fun a => pair (g a) (f a)) l (𝓝 (pair y x)) := by
  rw [← inv_inv w] at hf hx
  simpa using (hf.pair_weak hx hg hb).star

/-- Strong input, weak operator convergence. -/
theorem tendsto_apply_entries
    (hb : ∀ᶠ a in l, Bd w z (A a) c) (hT : ByRows w T)
    (h : ∀ j i, Tendsto (fun a => mat (A a) j i) l (𝓝 (mat T j i)))
    (hf : WTendsto w f l x) (hx : Fits w x) :
    Tendsto (fun a => A a (f a)) l (𝓝 (T x)) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  have ht := (Bd.of_tendsto hT h hb).maps
  obtain ⟨_, hu⟩ := hf.bound hx
  refine tendsto_pi_nhds.mpr fun j => ?_
  rw [ht.apply_eq hx]
  refine (hf.pair_weak' hx ((FinSupp.unit j).tendsto_apply (tendsto_mat_adj h))
    (hb.mono fun _ ha => ha.adj.ap (ball_unit _ j))).congr' ?_
  filter_upwards [hb, hu] with a ha hu
  exact (ha.maps.apply_eq hu.fits j).symm

/-! ### Strong operator convergence -/

theorem WTendsto.const_smul (a : ℂ) (hf : WTendsto w f l x) :
    WTendsto w (fun i => a • f i) l (a • x) :=
  hf.map ((Maps.id (w := w)).smul a)

theorem WTendsto.finsetSum {ι : Type*} {t : Finset ι}
    {f : ι → α → Arr I} {x : ι → Arr I} (h : ∀ i ∈ t, WTendsto w (f i) l (x i)) :
    WTendsto w (fun a => ∑ i ∈ t, f i a) l (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WTendsto.const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem FinSupp.wtendsto_apply (hx : FinSupp x)
    (h : ∀ i, WTendsto z (fun a => A a (Micro.unit i)) l (T (Micro.unit i))) :
    WTendsto z (fun a => A a x) l (T x) := by
  rw [← hx.sum_unit]
  simp only [map_sum, map_smul]
  exact .finsetSum fun i _ => (h i).const_smul _

private theorem small_delta (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, d * δ ≤ ε :=
  ⟨ε / (|d|+1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm d]
    exact mul_le_mul_of_nonneg_left ((le_abs_self d).trans (le_add_of_nonneg_right zero_le_one)) hε.le⟩

theorem WTendsto.map_var (hf : WTendsto w f l x)
    (hb : ∀ᶠ a in l, Bd w z (A a) c)
    (h : WTendsto z (fun a => A a x) l y) :
    WTendsto z (fun a => A a (f a)) l y := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := small_delta c (half_pos hε)
  filter_upwards [hf _ hδ, hb, h _ (half_pos hε)] with a hf hb h
  simpa only [map_sub, sub_add_sub_cancel, add_halves] using ((hb.ap hf).mono he).add h

theorem wtendsto_apply_columns
    (hb : ∀ᶠ a in l, Bd w z (A a) c) (hT : ByRows w T)
    (h : ∀ i, WTendsto z (fun a => A a (unit i)) l (T (unit i)))
    (hf : WTendsto w f l x) (hx : Fits w x) :
    WTendsto z (fun a => A a (f a)) l (T x) := by
  refine hf.map_var hb fun ε hε => ?_
  obtain rfl | hl := l.eq_or_neBot
  · exact eventually_bot
  have ht : Bd w z T c :=
    .of_tendsto hT (fun j i => tendsto_pi_nhds.mp (h i).tendsto j) hb
  obtain ⟨δ, hδ, he⟩ := small_delta (c+c) (half_pos hε)
  obtain ⟨t, hu⟩ := hx.tail hδ
  filter_upwards [hb, (FinSupp.proj_finset t x).wtendsto_apply h _ (half_pos hε)] with a ha hv
  change Ball z ((A a - T) x) ε
  rw [← projOp_add_compl t x, map_add]
  exact (hv.add (((ha.sub ht).ap hu).mono he)).mono (add_halves ε).le

end

/-! ### Completeness -/

def matGauge (w : Wt I) (z : Wt J) : Gauge (J → I → ℂ) :=
  (opGauge w z).pull liftK

theorem matGauge_valid (w : Wt I) (z : Wt J) : (matGauge w z).Valid :=
  (opGauge_valid w z).pull (map_add liftK) (fun _ _ => liftK.map_smul_of_tower ..)

theorem matGauge_separated (w : Wt I) (z : Wt J) : (matGauge w z).Separated := by
  intro M h
  change Bd w z (liftK M) 0 at h
  funext j i
  exact norm_le_zero_iff.mp (by simpa using (le_div_iff₀' (z.pos j)).mpr (h.mat_le j i))

theorem matGauge_complete (w : Wt I) (z : Wt J) : (matGauge w z).Complete :=
  (matGauge_valid w z).complete_of_compact (isCompact_mat w z)

theorem opGauge_complete (w : Wt I) (z : Wt J) : (opGauge w z).Complete := by
  intro f hf hc
  change ∀ n, Maps w z (f n) at hf
  change ∀ ε > 0, ∃ n, ∀ i ≥ n, ∀ j ≥ n, Bd w z (f i - f j) ε at hc
  obtain ⟨M, hM, h⟩ := matGauge_complete w z (fun n => mat (f n))
    (fun n => ⟨_, (hf n).self.test.liftK⟩)
    (fun ε hε => (hc ε hε).imp fun _ h i hi j hj =>
      (h i hi j hj).test.liftK)
  refine ⟨liftK M, hM, fun ε hε => ?_⟩
  filter_upwards [h ε hε] with n hn
  change Bd w z (liftK (mat (f n) - M)) ε at hn
  rw [map_sub] at hn
  exact hn.congr fun _ hx => congrArg (· - _) ((hf n).liftK_mat hx)

/-! ## Integration -/

open MeasureTheory

theorem Fits.exists_seq (hx : Fits w x) :
    ∃ f : ℕ → Arr I, (∀ n, FinSupp (f n)) ∧ WTendsto w f atTop x ∧
      ∀ n r, Ball w x r → Ball w (f n) r := by
  obtain ⟨δ, _, hδ, h⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t ht using fun n => (hx.tendsto_proj _ (hδ n)).exists
  exact ⟨_, fun n => .proj_finset (t n) x,
    .of_ball h (Eventually.of_forall ht), fun _ _ hx => hx.proj _⟩

section
variable [MeasurableSpace α] {μ : Measure α} {b : α → ℝ}

private theorem integral_limit {F : ℕ → α → ℂ} {c : ℕ → ℂ} {f : α → ℂ} {a : ℂ}
    (h : ∀ n, Integrable (F n) μ ∧ (∫ x, F n x ∂μ) = c n)
    (ha : Tendsto c atTop (𝓝 a))
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : Integrable b μ)
    (hd : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = a := by
  have hm (n) := (h n).1.aestronglyMeasurable
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hf) ?_,
    tendsto_nhds_unique ((tendsto_integral_of_dominated_convergence _ hm hb hd hf).congr
      fun n => (h n).2) ha⟩
  filter_upwards [hf, ae_all_iff.mpr hd] with x hx hd
  exact le_of_tendsto' hx.norm hd

variable {f : α → Arr I}

theorem FinSupp.integrable_pair (hx : FinSupp x)
    (hf : ∀ i, Integrable (fun a => f a i) μ) :
    Integrable (fun a => pair x (f a)) μ := by
  simp_rw [hx.pair_eq_sum_left]
  exact integrable_finsetSum _ fun i _ => (hf i).const_mul _

theorem FinSupp.integral_pair (hx : FinSupp x)
    (hf : ∀ i, Integrable (fun a => f a i) μ) :
    (∫ a, pair x (f a) ∂μ) = pair x (fun i => ∫ a, f a i ∂μ) := by
  simp_rw [hx.pair_eq_sum_left]
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  simp_rw [integral_const_mul]

theorem ball_integral
    (hf : ∀ i, Integrable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) :
    Ball w (fun i => ∫ a, f a i ∂μ) (∫ a, b a ∂μ) :=
  .of_dual fun _ hx ux => by
    rw [← hx.integral_pair hf]
    exact norm_integral_le_of_norm_le hb (h.mono fun _ ha => (ux.pair_le ha).trans_eq (one_mul _))

theorem integrable_of_ball
    (hf : ∀ i, AEStronglyMeasurable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) (i) :
    Integrable (fun a => f a i) μ :=
  (hb.div_const (w i)).mono' (hf i) (h.mono fun _ ha => ha.coord_le i)

theorem ball_integral_meas
    (hf : ∀ i, AEStronglyMeasurable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) :
    Ball w (fun i => ∫ a, f a i ∂μ) (∫ a, b a ∂μ) :=
  ball_integral (integrable_of_ball hf hb h) hb h

/-- Even without measurability: coordinates that don't exist are set to zero. -/
theorem ball_integral_any
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) :
    Ball w (fun i => ∫ a, f a i ∂μ) (∫ a, b a ∂μ) := by
  let t := {i | Integrable (fun a => f a i) μ}
  have h' (i) : Integrable (fun a => projOp t (f a) i) μ ∧
      (∫ a, projOp t (f a) i ∂μ) = ∫ a, f a i ∂μ := by
    by_cases hi : i ∈ t
    · simp_rw [projOp_mem _ hi]
      exact ⟨hi, trivial⟩
    · simp_rw [projOp_notMem _ hi]
      rw [integral_zero, integral_undef hi]
      exact ⟨integrable_zero .., rfl⟩
  rw [← funext fun i => (h' i).2]
  exact ball_integral (fun i => (h' i).1) hb (h.mono fun _ ha => ha.proj t)

theorem Fits.integral_pair (hx : Fits w⁻¹ x)
    (hf : ∀ i, Integrable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) :
    Integrable (fun a => pair x (f a)) μ ∧
      (∫ a, pair x (f a) ∂μ) = pair x (fun i => ∫ a, f a i ∂μ) := by
  obtain ⟨g, hg, hu, hb'⟩ := hx.exists_seq
  have ht {y : Arr I} (hy : Fits w y) := hu.pair_weak hx tendsto_const_nhds
    (Eventually.of_forall fun _ => hy.self)
  exact integral_limit
    (fun n => ⟨(hg n).integrable_pair hf, (hg n).integral_pair hf⟩)
    (ht (ball_integral hf hb h).fits)
    (h.mono fun _ ha => ht ha.fits)
    (hb.const_mul _)
    (fun n => h.mono fun _ ha => (hb' n _ hx.self).pair_le ha)

theorem Maps.integral_coord (hT : Maps w z T)
    (hf : ∀ i, Integrable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) (j) :
    Integrable (fun a => T (f a) j) μ ∧
      (∫ a, T (f a) j ∂μ) = T (fun i => ∫ a, f a i ∂μ) j := by
  have he := h.mono fun _ ha => (hT.apply_eq ha.fits j).symm
  rw [← integral_congr_ae he, hT.apply_eq (ball_integral hf hb h).fits]
  obtain ⟨hi, hp⟩ := (hT.adj.ap (ball_unit _ j).fits).integral_pair hf hb h
  exact ⟨hi.congr he, hp⟩

theorem Maps.apply_integral (hT : Maps w z T)
    (hf : ∀ i, Integrable (fun a => f a i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Ball w (f a) (b a)) :
    T (fun i => ∫ a, f a i ∂μ) = (fun j => ∫ a, T (f a) j ∂μ) :=
  funext fun j => (hT.integral_coord hf hb h j).2.symm

variable {A : α → Op I J}

theorem FinSupp.integral_apply (hx : FinSupp x)
    (hf : ∀ j i, Integrable (fun a => mat (A a) j i) μ)
    (ht : ∀ j i, mat T j i = ∫ a, mat (A a) j i ∂μ) (j) :
    Integrable (fun a => A a x j) μ ∧ (∫ a, A a x j ∂μ) = T x j := by
  simp_rw [hx.apply_eq_sum]
  have h (i) := (hf j i).mul_const (x i)
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact ⟨integrable_finsetSum _ (fun i _ => h i), Finset.sum_congr rfl
    (fun i _ => by rw [ht, integral_mul_const])⟩

theorem TestBd.of_integral
    (hf : ∀ j i, Integrable (fun a => mat (A a) j i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, TestBd w z (A a) (b a))
    (ht : ∀ j i, mat T j i = ∫ a, mat (A a) j i ∂μ) :
    TestBd w z T (∫ a, b a ∂μ) := by
  intro x hx ux
  rw [← funext fun j => (hx.integral_apply hf ht j).2]
  exact ball_integral_any hb (h.mono fun _ ha => ha x hx ux)

/-- Operator integral, using canonical lift of the integrated matrix. -/
def opIntegral (μ : Measure α) (A : α → Op I J) : Op I J :=
  liftK fun j i => ∫ a, mat (A a) j i ∂μ

theorem mat_opIntegral (μ : Measure α) (A : α → Op I J) (j i) :
    mat (opIntegral μ A) j i = ∫ a, mat (A a) j i ∂μ :=
  mat_liftK _ j i

theorem bd_opIntegral
    (hf : ∀ j i, Integrable (fun a => mat (A a) j i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Bd w z (A a) (b a)) :
    Bd w z (opIntegral μ A) (∫ a, b a ∂μ) :=
  .of_test (byRows_liftK _) (.of_integral hf hb (h.mono fun _ ha => ha.test) (mat_opIntegral μ A))

theorem integral_apply_op
    (hf : ∀ j i, Integrable (fun a => mat (A a) j i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Bd w z (A a) (b a))
    (hx : Fits w x) (j) :
    Integrable (fun a => A a x j) μ ∧ (∫ a, A a x j ∂μ) = opIntegral μ A x j := by
  obtain ⟨g, hg, hu, hb'⟩ := hx.exists_seq
  have ht {S} (hS : Maps w z S) := tendsto_pi_nhds.mp (hu.map hS).tendsto j
  exact integral_limit
    (fun n => (hg n).integral_apply hf (mat_opIntegral μ A) j)
    (ht (bd_opIntegral hf hb h).maps)
    (h.mono fun _ ha => ht ha.maps)
    ((hb.mul_const _).div_const _)
    (fun n => h.mono fun _ ha => (ha.ap (hb' n _ hx.self)).coord_le j)

theorem opIntegral_apply
    (hf : ∀ j i, Integrable (fun a => mat (A a) j i) μ)
    (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Bd w z (A a) (b a))
    (hx : Fits w x) (j) :
    opIntegral μ A x j = ∫ a, A a x j ∂μ :=
  (integral_apply_op hf hb h hx j).2.symm

end

/-! ## Schur bounds -/

/-- `m` is a nonnegative matrix with ℓ² operator norm ≤ `c`.
Test against nonnegative vectors on finite sets. -/
structure Schur (m : J → I → ℝ) (c : ℝ) : Prop where
  pos (j i) : 0 ≤ m j i
  bound (p : Finset I) (q : Finset J) (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (ux : ∑ i ∈ p, (x i)^2 ≤ 1) (uy : ∑ j ∈ q, (y j)^2 ≤ 1) :
    ∑ j ∈ q, ∑ i ∈ p, m j i * (x i * y j) ≤ c

variable {m n : J → I → ℝ}

namespace Schur

theorem nonneg (h : Schur m c) : 0 ≤ c := by
  simpa using h.bound ∅ ∅ (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
    (fun _ => le_rfl) (by simp) (by simp)

theorem le (h : Schur m c) (j i) : m j i ≤ c := by
  simpa using h.bound {i} {j} (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by simp) (by simp)

theorem mono (h : Schur m c) (hc : c ≤ d) : Schur m d :=
  ⟨h.pos, fun p q x y hx hy ux uy => (h.bound p q x y hx hy ux uy).trans hc⟩

theorem of_le (h : Schur m c) (hn : ∀ j i, 0 ≤ n j i) (hm : ∀ j i, n j i ≤ m j i) :
    Schur n c :=
  ⟨hn, fun p q x y hx hy ux uy =>
    le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hm j i) (mul_nonneg (hx i) (hy j)))
      (h.bound p q x y hx hy ux uy)⟩

theorem add (h : Schur m c) (g : Schur n d) : Schur (fun j i => m j i + n j i) (c+d) :=
  ⟨fun j i => add_nonneg (h.pos j i) (g.pos j i), fun p q x y hx hy ux uy => by
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact add_le_add (h.bound p q x y hx hy ux uy) (g.bound p q x y hx hy ux uy)⟩

theorem mul (h : Schur m c) (hd : 0 ≤ d) : Schur (fun j i => d * m j i) (d*c) :=
  ⟨fun j i => mul_nonneg hd (h.pos j i), fun p q x y hx hy ux uy => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.bound p q x y hx hy ux uy) hd⟩

theorem flip (h : Schur m c) : Schur (fun i j => m j i) c :=
  ⟨fun i j => h.pos j i, fun p q x y hx hy ux uy => by
    rw [Finset.sum_comm]
    simpa only [mul_comm] using h.bound q p y x hy hx uy ux⟩

private theorem cs {p : Finset I} {q : Finset J}
    {a b : J → I → ℝ} (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    (h : ∀ j i, (m j i)^2 ≤ a j i * b j i)
    (hr : ∑ j ∈ q, ∑ i ∈ p, a j i ≤ r) (hs : ∑ j ∈ q, ∑ i ∈ p, b j i ≤ s) :
    ∑ j ∈ q, ∑ i ∈ p, m j i ≤ √r * √s := by
  calc
    _ ≤ ∑ j ∈ q, ∑ i ∈ p, √(a j i) * √(b j i) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        rw [← Real.sqrt_mul (ha j i)]
        exact Real.le_sqrt_of_sq_le (h j i)
    _ ≤ √(∑ j ∈ q, ∑ i ∈ p, a j i) * √(∑ j ∈ q, ∑ i ∈ p, b j i) := by
      simpa only [Finset.sum_product] using Real.sum_sqrt_mul_sqrt_le (q ×ˢ p)
        (fun ji => ha ji.1 ji.2) (fun ji => hb ji.1 ji.2)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hs)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem mass {p : Finset I} {q : Finset J} {y : J → ℝ}
    (hr : 0 ≤ r) (hm : ∀ j, ∑ i ∈ p, m j i ≤ r) (hy : ∑ j ∈ q, (y j)^2 ≤ 1) :
    ∑ j ∈ q, ∑ i ∈ p, m j i * (y j)^2 ≤ r := by
  simp_rw [← Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _)).trans
    (by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hr hy)

theorem of_factor (hm : ∀ j i, 0 ≤ m j i)
    {a b : J → I → ℝ} (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    (h : ∀ j i, (m j i)^2 ≤ a j i * b j i)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrow : ∀ j p, ∑ i ∈ p, a j i ≤ r)
    (hcol : ∀ i q, ∑ j ∈ q, b j i ≤ s) :
    Schur m (√r * √s) := by
  refine ⟨hm, fun p q x y _ _ ux uy =>
    cs (fun j i => mul_nonneg (ha j i) (sq_nonneg (y j)))
      (fun j i => mul_nonneg (hb j i) (sq_nonneg (x i)))
      ?_ (mass hr (fun j => hrow j p) uy) ?_⟩
  · intro j i
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (h j i) (sq_nonneg _)).trans_eq (by ring)
  · rw [Finset.sum_comm]
    exact mass (m := fun i j => b j i) hs (fun i => hcol i q) ux

theorem of_row_col_sqrt (hm : ∀ j i, 0 ≤ m j i) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrow : ∀ j p, ∑ i ∈ p, m j i ≤ r)
    (hcol : ∀ i q, ∑ j ∈ q, m j i ≤ s) :
    Schur m (√r * √s) :=
  of_factor hm hm hm (fun _ _ => (sq _).le) hr hs hrow hcol

theorem of_row_col (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (hrow : ∀ j p, ∑ i ∈ p, m j i ≤ c)
    (hcol : ∀ i q, ∑ j ∈ q, m j i ≤ c) :
    Schur m c := by
  simpa only [Real.mul_self_sqrt hc] using of_row_col_sqrt hm hc hc hrow hcol

theorem of_weighted (hm : ∀ j i, 0 ≤ m j i) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (w : Wt I) (z : Wt J)
    (hrow : ∀ j p, ∑ i ∈ p, m j i * w i ≤ r * z j)
    (hcol : ∀ i q, ∑ j ∈ q, m j i * z j ≤ s * w i) :
    Schur m (√r * √s) := by
  refine of_factor hm
    (fun j i => div_nonneg (mul_nonneg (hm j i) (w.nonneg i)) (z.nonneg j))
    (fun j i => div_nonneg (mul_nonneg (hm j i) (z.nonneg j)) (w.nonneg i))
    ?_ hr hs ?_ ?_
  · intro j i
    have := w.pos i
    have := z.pos j
    exact le_of_eq (by field_simp)
  · intro j p
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (z.pos j)).mpr (hrow j p)
  · intro i q
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (w.pos i)).mpr (hcol i q)

theorem of_sq (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (h : ∀ q p, ∑ j ∈ q, ∑ i ∈ p, (m j i)^2 ≤ c^2) :
    Schur m c := by
  refine ⟨hm, fun p q x y _ _ ux uy => ?_⟩
  have h1 : ∑ j ∈ q, ∑ i ∈ p, (x i * y j)^2 ≤ 1 := by
    simp_rw [mul_pow]
    exact mass (m := fun _ i => (x i)^2) zero_le_one (fun _ => ux) uy
  exact (cs (fun j i => sq_nonneg (m j i)) (fun j i => sq_nonneg (x i * y j))
    (fun _ _ => (mul_pow ..).le) (h q p) h1).trans_eq (by rw [Real.sqrt_sq hc, Real.sqrt_one, mul_one])

theorem of_latin {f : J → I → K} (hrow : ∀ j, Function.Injective (f j))
    (hcol : ∀ i, Function.Injective (fun j => f j i))
    {a : K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : ∀ p, ∑ k ∈ p, a k ≤ c) :
    Schur (fun j i => a (f j i)) c := by
  classical
  refine of_row_col (fun _ _ => ha _) (by simpa using h ∅) ?_ ?_
  · intro j p
    simpa only [Finset.sum_image (hrow j).injOn] using h (p.image (f j))
  · intro i q
    simpa only [Finset.sum_image (hcol i).injOn] using h (q.image (fun j => f j i))

theorem sub [AddGroup I] {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ p, ∑ i ∈ p, a i ≤ c) :
    Schur (fun j i => a (j-i)) c :=
  of_latin (f := (· - ·)) (fun _ => sub_right_injective) (fun _ => sub_left_injective) ha h

/-- Sparse bipartite relation. -/
theorem sparse {R : J → I → Prop} [∀ j i, Decidable (R j i)] (hc : 0 ≤ c)
    (hrow : ∀ j p, (∀ i ∈ p, R j i) → ((p : Finset I).card : ℝ) ≤ c)
    (hcol : ∀ i q, (∀ j ∈ q, R j i) → ((q : Finset J).card : ℝ) ≤ c) :
    Schur (fun j i => if R j i then 1 else 0) c := by
  refine of_row_col (fun _ _ => by split <;> simp) hc ?_ ?_
  · intro j p
    simpa [← Finset.sum_filter] using hrow j (p.filter (R j))
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  · intro i q
    simpa [← Finset.sum_filter] using hcol i (q.filter (fun j => R j i))
      (fun _ hj => (Finset.mem_filter.mp hj).2)

theorem geometric (hr : 0 ≤ r) (h : r < 1)
    {f : I → ℤ} {g : J → ℤ} (hf : Function.Injective f) (hg : Function.Injective g) :
    Schur (fun j i => r ^ (g j - f i).natAbs) (2 * (1-r)⁻¹) := by
  let a : ℤ → ℝ := fun k => r ^ k.natAbs
  have ha (k) : 0 ≤ a k := pow_nonneg hr _
  have he := hasSum_geometric_of_lt_one hr h
  have hs : HasSum a ((1-r)⁻¹ + (1-r)⁻¹ - a 0) :=
    .of_nat_of_neg (by simpa [a] using he) (by simpa [a] using he)
  refine of_latin (f := fun j i => g j - f i)
    (fun _ _ _ e => hf (sub_right_injective e))
    (fun _ _ _ e => hg (sub_left_injective e)) ha fun p => ?_
  rw [two_mul]
  exact (sum_le_hasSum p (fun _ _ => ha _) hs).trans (sub_le_self _ (ha 0))

end Schur

/-! ### Matrix Schur -/

theorem TestBd.of_schur_one (h : Schur m c) (hT : ∀ j i, ‖mat T j i‖ ≤ m j i) :
    TestBd 1 1 T c := by
  apply TestBd.of_pair
  intro x y hx hy ux uy
  rw [inv_one] at uy
  rw [hy.pair_eq_sum_left]
  simp_rw [hx.apply_eq_sum, Finset.mul_sum]
  have h' := h.bound hx.finset hy.finset (fun i => ‖x i‖) (fun j => ‖y j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by simpa using ux.bound hx.finset) (by simpa using uy.bound hy.finset)
  refine le_trans (norm_sum_le_of_le _ (fun j _ => norm_sum_le_of_le _ (fun i _ => ?_))) h'
  rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hT j i) (by positivity)

theorem TestBd.of_schur (h : Schur m c)
    (hT : ∀ j i, z j * ‖mat T j i‖ ≤ m j i * w i) :
    TestBd w z T c :=
  testBd_normalizeOp_iff.mp (.of_schur_one h fun j i => by
    rw [norm_mat_normalizeOp, div_le_iff₀ (w.pos i)]
    exact hT j i)

theorem Bd.of_schur (ht : ByRows w T) (h : Schur m c)
    (hT : ∀ j i, z j * ‖mat T j i‖ ≤ m j i * w i) :
    Bd w z T c :=
  .of_test ht (.of_schur h hT)

theorem Schur.bd (h : Schur m c) :
    Bd 1 1 (liftK fun j i => ↑(m j i)) c :=
  .of_test (byRows_liftK _) (.of_schur_one h fun j i => by simp [abs_of_nonneg (h.pos j i)])

theorem ball_real_proj {p : Finset I} {a : I → ℝ} (hr : 0 ≤ r)
    (h : ∑ i ∈ p, (a i)^2 ≤ r^2) :
    Ball 1 (projOp p (fun i => ↑(a i))) r :=
  .of_energy (proj_energy ..) hr (by simpa using h)

theorem TestBd.schur (h : TestBd 1 1 T c)
    (hm : ∀ j i, 0 ≤ m j i) (ht : ∀ j i, m j i ≤ (mat T j i).re) :
    Schur m c := by
  refine ⟨hm, fun p q x y hx hy ux uy => ?_⟩
  rw [← one_pow 2] at ux uy
  have hp := h.pair_le (.proj_finset p _) (ball_real_proj zero_le_one ux)
    (by rw [inv_one]; exact ball_real_proj zero_le_one uy)
  rw [pair_projOp, pair_projOp_sum] at hp
  simp_rw [apply_proj_sum, Complex.conj_ofReal, mul_comm (↑(y _) : ℂ), Finset.sum_mul] at hp
  refine le_trans ?_ ((Complex.re_le_norm _).trans hp)
  simp_rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero, mul_assoc]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (ht j i) (mul_nonneg (hx i) (hy j))

theorem schur_iff (hm : ∀ j i, 0 ≤ m j i) :
    Schur m c ↔ Bd 1 1 (liftK fun j i => ↑(m j i)) c :=
  ⟨Schur.bd, fun h => h.test.schur hm (by simp)⟩

namespace Schur

theorem hasSum_row (h : Schur m c) {a : I → ℝ} (ha : Fits 1 (fun i => ↑(a i))) (j) :
    HasSum (fun i => m j i * a i) ((liftK (fun j i => ↑(m j i)) (fun i => ↑(a i)) j).re) := by
  simpa using Complex.hasSum_re (h.bd.maps.hasSum ha j)

theorem summable_row (h : Schur m c) {a : I → ℝ} (ha : Fits 1 (fun i => ↑(a i))) (j) :
    Summable (fun i => m j i * a i) :=
  (h.hasSum_row ha j).summable

theorem ap (h : Schur m c) {a : I → ℝ} (ha : Ball 1 (fun i => ↑(a i)) r) :
    Ball 1 (fun j => ↑(∑' i, m j i * a i)) (c * r) :=
  (h.bd.ap ha).of_le fun j => by
    rw [(h.hasSum_row ha.fits j).tsum_eq, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _

theorem hasSum_comp {m' : K → J → ℝ} (h' : Schur m' d) (h : Schur m c) (k i) :
    HasSum (fun j => m' k j * m j i)
      (mat (liftK (fun k j => ↑(m' k j)) ∘ₗ liftK (fun j i => ↑(m j i))) k i).re := by
  simpa using Complex.hasSum_re (h'.bd.maps.hasSum_comp
    (fun i => h.bd.maps.ap (ball_unit _ i).fits) k i)

theorem summable_comp {m' : K → J → ℝ} (h' : Schur m' d) (h : Schur m c) (k i) :
    Summable (fun j => m' k j * m j i) :=
  (h'.hasSum_comp h k i).summable

theorem comp {m' : K → J → ℝ} (h' : Schur m' d) (h : Schur m c) :
    Schur (fun k i => ∑' j, m' k j * m j i) (d * c) :=
  (h'.bd.comp h.bd).test.schur
    (fun k i => tsum_nonneg fun j => mul_nonneg (h'.pos k j) (h.pos j i))
    (fun k i => (h'.hasSum_comp h k i).tsum_eq.le)

theorem reindex (h : Schur m c)
    {f : K → I} {g : L → J} (hf : Function.Injective f) (hg : Function.Injective g) :
    Schur (fun l k => m (g l) (f k)) c := by
  have hx : Bd 1 1 (adj (reindexOp f)) 1 := bd_adj_reindex 1 hf
  have hy : Bd 1 1 (reindexOp g) 1 := bd_reindex 1 hg
  have ht := hy.comp (h.bd.comp hx)
  rw [one_mul, mul_one] at ht
  exact ht.test.schur (fun _ _ => h.pos ..) fun l k => by
    rw [mat, LinearMap.comp_apply, LinearMap.comp_apply, adj_reindex_unit,
      reindexOp_apply, ← mat, mat_liftK, Complex.ofReal_re]

end Schur

/-! ## Block Schur estimates -/

def tile (p : I → K) (q : J → L) (T : Op I J) (l : L) (k : K) : Op I J :=
  partOp q l ∘ₗ T ∘ₗ partOp p k

section
variable {p : I → K} {q : J → L} {m : L → K → ℝ}

theorem Bd.tile (h : Bd w z T c) (p : I → K) (q : J → L) (l k) :
    Bd w z (tile p q T l k) c :=
  .of_unit_ball fun _ hx => (h.ap_one (hx.part p k)).part q l

theorem TestBd.tile (h : TestBd w z T c) (p : I → K) (q : J → L) (l k) :
    TestBd w z (tile p q T l k) c :=
  fun _ hx ux => (h _ (hx.part p k) (ux.part p k)).part q l

theorem mat_tile (p : I → K) (q : J → L) (T : Op I J)
    [DecidableEq K] [DecidableEq L] (l k j i) :
    mat (tile p q T l k) j i = if q j = l ∧ p i = k then mat T j i else 0 := by
  simp [tile, partOp, projOp, mat_diagOp_comp, mat_comp_diagOp, Set.indicator_apply,
    ite_mul, mul_ite, ite_and]
  split_ifs <;> rfl

theorem testBd_tile_zero {l k} (h : ∀ j i, q j = l → p i = k → mat T j i = 0) :
    TestBd w z (tile p q T l k) 0 := by
  classical
  refine Bd.zero.test.congr (fun j i => ?_)
  rw [mat_zero, mat_tile]
  split
  · rename_i hi; exact (h j i hi.1 hi.2).symm
  · rfl

theorem part_idem (p : I → K) (k : K) (x : Arr I) :
    partOp p k (partOp p k x) = partOp p k x :=
  projOp_idem ..

theorem testBd_tile (l k)
    (h : ∀ x y, FinSupp x → FinSupp y → Ball w x 1 → Ball z⁻¹ y 1 →
      partOp p k x = x → partOp q l y = y → ‖pair y (T x)‖ ≤ c) :
    TestBd w z (tile p q T l k) c :=
  .of_pair fun x y hx hy ux uy => by
    rw [tile, LinearMap.comp_apply, partOp, ← pair_projOp]
    exact h _ _ (hx.part p k) (hy.part q l) (ux.part p k) (uy.part q l)
      (part_idem p k x) (part_idem q l y)

theorem ByRows.tile (h : ByRows w T) (p : I → K) (q : J → L) (l k) :
    ByRows w (tile p q T l k) := by
  classical
  intro x hx j a ha
  simp_rw [mat_tile] at ha
  rw [Micro.tile, LinearMap.comp_apply, LinearMap.comp_apply, partOp]
  by_cases hj : q j = l
  · rw [projOp_mem _ (show j ∈ {j | q j = l} from hj)]
    exact h (hx.part p k) j (by
      simpa [partOp, projOp_apply, hj, ite_mul, mul_ite] using ha)
  · rw [projOp_notMem _ (show j ∉ {j | q j = l} from hj)]
    exact hasSum_zero.unique (by simpa [hj] using ha)

theorem TestBd.of_parts (h : Schur m c)
    (ht : ∀ l k, TestBd w z (Micro.tile p q T l k) (m l k)) :
    TestBd w z T c := by
  intro x hx ux
  have ha := ux.parts p
  have hb := h.ap ha
  rw [mul_one] at hb
  refine .of_parts (p := q) (fun l => ?_) hb
  have hg (k) : Ball z (partOp q l (T (partOp p k x)))
      (m l k * wnorm w (partOp p k x)) := by
    simpa only [Micro.tile, LinearMap.comp_apply, part_idem] using
      (ht l k).ap (hx.part p k) (ux.part p k).fits.self
  have he : partOp q l (T x) =
      ∑ k ∈ (hx.finite_parts p).toFinset, partOp q l (T (partOp p k x)) := by
    rw [← map_sum, ← map_sum, hx.sum_part]
  rw [he]
  exact (Ball.sum fun k _ => hg k).mono
    ((h.summable_row ha.fits l).sum_le_tsum _ fun k _ => (hg k).nonneg)

theorem Bd.of_parts (hT : ByRows w T) (h : Schur m c)
    (ht : ∀ l k, TestBd w z (Micro.tile p q T l k) (m l k)) :
    Bd w z T c :=
  .of_test hT (.of_parts h ht)

/-- Output block norms are dominated by applying the matrix to
the input block norms. -/
theorem ball_part_apply (hT : ByRows w T) (h : Schur m c)
    (ht : ∀ l k, TestBd w z (tile p q T l k) (m l k))
    (hx : Fits w x) (l) :
    Ball z (partOp q l (T x)) (∑' k, m l k * wnorm w (partOp p k x)) := by
  have hU := ((bd_projOp z {j | q j = l}).comp (Bd.of_parts hT h ht)).maps
  refine .of_tendsto₂ ((hx.tendsto_parts p).map hU).tendsto
    (h.summable_row (hx.self.parts p).fits l).hasSum ?_
  refine Eventually.of_forall fun s => ?_
  rw [map_sum]
  exact Ball.sum fun k _ => by
    simpa only [tile, LinearMap.comp_apply, projOp_idem, partOp] using
      ((ht l k).bd (hT.tile p q l k)).ap (hx.part p k).self

theorem adj_tile (p : I → K) (q : J → L) (T : Op I J) (l k) :
    adj (tile p q T l k) = tile q p (adj T) k l := by
  ext y i
  simp only [adj_apply, tile, LinearMap.comp_apply, partOp]
  rw [pair_projOp]
  classical
  by_cases hi : p i = k
  · rw [projOp_mem _ (show i ∈ {i | p i = k} from hi), adj_apply, projOp, diagOp_unit]
    simp [hi]
  · rw [projOp_notMem _ (show i ∉ {i | p i = k} from hi), projOp, diagOp_unit]
    simp [hi]

theorem testBd_comp_tile {E R : Type} {v : Wt E} {u : E → R} {U : Op J E}
    {n : R → L → ℝ} (hm : Schur m c) (hn : Schur n d)
    (ht : ∀ l k, TestBd w z (tile p q T l k) (m l k))
    (hU : ByRows z U)
    (hu : ∀ r l, TestBd z v (tile q u U r l) (n r l)) (r k) :
    TestBd w v (tile p u (U ∘ₗ T) r k) (∑' l, n r l * m l k) := by
  intro x hx ux
  have hy := TestBd.of_parts hm ht _ (hx.part p k) (ux.part p k)
  exact (ball_part_apply hU hn hu hy.fits r).mono <|
    (hn.summable_row (hy.parts q).fits r).tsum_le_tsum
      (fun l => mul_le_mul_of_nonneg_left (ht l k x hx ux).wnorm_le (hn.pos r l))
      (hn.summable_comp hm r k)

/-- Blockwise comparison, e.g. to commute moderate weights through sparse matrices. -/
theorem TestBd.of_tile_congr {l k}
    (ht : TestBd w z T c)
    (h : ∀ j i, q j = l → p i = k → mat T j i = mat S j i) :
    TestBd w z (Micro.tile p q S l k) c := by
  classical
  refine (ht.tile p q l k).congr (fun j i => ?_)
  rw [mat_tile, mat_tile]
  split
  · rename_i hi; exact h _ _ hi.1 hi.2
  · rfl

theorem TestBd.tile_wmono {l k} {w' : Wt I} {z' : Wt J}
    (ht : TestBd w z (Micro.tile p q T l k) c)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : ∀ i, p i = k → w i ≤ r * w' i)
    (hz : ∀ j, q j = l → z' j ≤ s * z j) :
    TestBd w' z' (Micro.tile p q T l k) (s * (c * r)) := by
  have ha : Bd w' w (partOp p k) r := bd_diagOp hr fun i => by
    by_cases h : p i = k
    · simpa [h] using hw i h
    · simpa [h] using mul_nonneg hr (w'.nonneg i)
  have hb : Bd z z' (partOp q l) s := bd_diagOp hs fun j => by
    by_cases h : q j = l
    · simpa [h] using hz j h
    · simpa [h] using mul_nonneg hs (z.nonneg j)
  intro x hx ux
  simpa only [Micro.tile, LinearMap.comp_apply, part_idem] using
    hb.ap (ht.ap (hx.part p k) (ha.ap_one ux))

end

/-! ## Exact weight change along support -/

private theorem layer_sum {p : Finset I} {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Integrable (fun t => ∑ i ∈ p, if t ∈ Set.Ioc 0 (a i) then b i else 0) volume ∧
    (∫ t, ∑ i ∈ p, if t ∈ Set.Ioc 0 (a i) then b i else 0) = ∑ i ∈ p, a i * b i := by
  have h (i) : Integrable ((Set.Ioc 0 (a i)).indicator (fun _ => b i)) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have he (t i) : (if t ∈ Set.Ioc 0 (a i) then b i else 0) =
      (Set.Ioc 0 (a i)).indicator (fun _ => b i) t := by rw [Set.indicator_apply]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => h i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_congr rfl fun i _ => by
    simp [integral_indicator measurableSet_Ioc, ha i]

private theorem layer_le {p : Finset I} {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    {q : Finset J} {d e : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    (h : ∀ t, (∑ i ∈ p, if t ∈ Set.Ioc 0 (a i) then b i else 0) ≤
      ∑ j ∈ q, if t ∈ Set.Ioc 0 (d j) then e j else 0) :
    ∑ i ∈ p, a i * b i ≤ ∑ j ∈ q, d j * e j := by
  rw [← (layer_sum ha).2, ← (layer_sum hd).2]
  exact integral_mono (layer_sum ha).1 (layer_sum hd).1 h

private theorem TestBd.level (hT : TestBd w z T c) (hx : FinSupp x)
    (P : I → Prop) (Q : J → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ j i, mat T j i ≠ 0 → Q j → P i) (q : Finset J) :
    (∑ j ∈ q, if Q j then (z j * ‖T x j‖)^2 else 0) ≤
      ∑ i ∈ hx.finset, if P i then (c * (w i * ‖x i‖))^2 else 0 := by
  let p := hx.finset.filter P
  let y := projOp p x
  have hy : FinSupp y := .proj_finset p x
  have hb := (hT.ap hy (hy.fits w).self).bound (q.filter Q)
  have he (j) (hj : Q j) : T x j = T y j := by
    rw [hx.apply_eq_sum, show y = projOp p x from rfl, apply_proj_sum]
    refine (Finset.sum_subset (Finset.filter_subset P _) (fun i hi hi' => ?_)).symm
    have hm : mat T j i = 0 :=
      not_ne_iff.mp fun hm => hi' (Finset.mem_filter.mpr ⟨hi, h j i hm hj⟩)
    rw [hm, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine le_trans (Finset.sum_congr rfl ?_).le (hb.trans_eq ?_)
  · intro j hj; rw [he j (Finset.mem_filter.mp hj).2]
  · simp only [mul_pow c, y, wnorm_proj_sq, Finset.mul_sum, p]

theorem TestBd.change (hT : TestBd w z T c) {w' : Wt I} {z' : Wt J} (hd : 0 ≤ d)
    (h : ∀ j i, mat T j i ≠ 0 → z' j / z j ≤ d * (w' i / w i)) :
    TestBd w' z' T (c * d) := by
  intro x hx ux
  refine ⟨mul_nonneg hT.nonneg hd, fun q => ?_⟩
  calc
    _ = ∑ j ∈ q, (z' j / z j)^2 * (z j * ‖T x j‖)^2 :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ (z.ne_zero j)]
    _ ≤ ∑ i ∈ hx.finset, (d * (w' i / w i))^2 * (c * (w i * ‖x i‖))^2 := by
      refine layer_le (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun t =>
        hT.level hx _ _ ?_ q
      intro j i hm ht
      exact ⟨ht.1, ht.2.trans (pow_le_pow_left₀
        (div_nonneg (z'.nonneg j) (z.nonneg j)) (h j i hm) 2)⟩
    _ = (c * d)^2 * ∑ i ∈ hx.finset, (w' i * ‖x i‖)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        have := w.pos i
        rw [← mul_pow, ← mul_pow]
        field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (by simpa using ux.bound hx.finset)

theorem TestBd.shift (hT : TestBd w z T c) {w' : Wt I} {z' : Wt J} (hd : 0 ≤ d)
    (h : ∀ j i, mat T j i ≠ 0 → z' j ≤ d * w' i) :
    TestBd (w*w') (z*z') T (c*d) :=
  hT.change hd fun j i hm => by simpa [z.ne_zero, w.ne_zero] using h j i hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
