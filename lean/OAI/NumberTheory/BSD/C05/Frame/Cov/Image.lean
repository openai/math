module
public import OAI.NumberTheory.BSD.C05.Frame.Stage
public import OAI.NumberTheory.BSD.C05.Frame.Cov.Lens
public import OAI.NumberTheory.BSD.C05.Frame.Cov.Scalar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

open OAI.NumberTheory.BSD.Paints
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

-- Local kernel-cost shortcut for `frAv` on swatches: use the Seminormed
-- instance via Normed. Same normed space, definitionally.
@[reducible] local instance (priority := high) OAI.NumberTheory.BSD.GFrame.Cov.normedCache (P : Paint) :
    @NormedSpace ℝ P.Swatch _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

namespace OAI.NumberTheory.BSD.GFrame.Bench
open Filter Topology HeckeWeil.AR Paints Cov
open scoped RealInnerProductSpace Studio.Fast

variable (B : Bench) (s : B.State) {m : ℕ}

def gv (b : Bool) (z : Pair B.ι) : s.Z := s.g (B.test b z)

theorem gv_quad (b) : Quad (B.gv s b) :=
  (B.quad_test b).map s.g.toLinearMap

/-- Same-block lens. -/
abbrev lens (b : Bool) : Lens B.ι where
  U := s.Z
  V := EuclideanSpace ℝ B.Lane
  g := B.gv s b
  c z := wEuclidean B.w (B.c z)
  qg := B.gv_quad s b
  qc := B.quad_c.map _
  left x := by simp [c]
  right x := by simp [c]

theorem av_gv (b) :
    av (base _) (B.gv s b) = s.g (B.trace b) :=
  B.av_g_test s b

theorem lens_norm (b z) :
    ‖(B.lens s b).c z‖ = wnorm B.w (B.c z) :=
  norm_wEuclidean B.w_nonneg _

/-- The left-half pure test. -/
def pane := leftAv (B.test true)

theorem lens_inertia :
    (B.lens s true).inertia = ‖s.g B.pane‖ ^ 2 :=
  congrArg (fun v => ‖v‖ ^ 2) (av_lm _ s.g.toLinearMap (fun x => B.test true (x,0)))

theorem pane_nonneg : 0 ≤ B.pane :=
  B.P.nonneg_av _ (fun _ => B.test_nonneg _ _)

theorem pane_le : B.pane ≤ B.K := by
  rw [K]
  apply le_trans _ (le_add_of_nonneg_left (B.trace_nonneg false))
  rw [trace, base_split (B.quad_test true)]
  exact le_add_of_nonneg_right (B.P.nonneg_av _ (fun _ => B.test_nonneg _ _))

/-- Covariance observable, across any two blocks. -/
def echo (b b' : Bool) (z t : Pair B.ι) :=
  ⟪B.gv s b z, B.gv s b' t⟫ - wdot B.w (B.c z) (B.c t)

theorem echo_same (b z t) :
    B.echo s b b z t = (B.lens s b).H z t :=
  congrArg (_ - ·) (inner_wEuclidean B.w_nonneg _ _).symm

theorem echo_run (b) (F : Frame _ m) (x y) :
    B.echo s b b (run F x) (run F y) = (B.lens s b).read F x y :=
  B.echo_same ..

theorem echo_symm (b b' z t) :
    B.echo s b b' z t = B.echo s b' b t z := by
  unfold echo; rw [real_inner_comm, wdot_comm]

theorem echo_quad (b b' z) :
    Quad (B.echo s b b' z) :=
  ((B.gv_quad s b').map (innerₛₗ ℝ _)).sub
    (B.quad_c.map (wdotBilin B.w _))

/-- The scale of error for the null-cone approximations. -/
def discrepancy (b : Bool) (z : Pair B.ι) :=
  s.delta (B.test b z) (B.pc s (B.c z))

section
variable [Palette]

theorem discrepancy_smul (b z) (a : ℝ) :
    B.discrepancy s b (a • z) = a ^ 2 * B.discrepancy s b z := by
  rw [discrepancy, (B.quad_test _).map_smul, B.quad_c.map_smul,
    B.pc_smul s (sq_nonneg _)]
  exact s.delta_smul (sq_nonneg _) (B.test_nonneg _ _) _

theorem slow_discrepancy (b) : Slow (B.discrepancy s b) := by
  unfold discrepancy; fun_prop

theorem neg_echo (b b' z t) :
    |(B.echo s b b' z t)⁻| ≤
      B.discrepancy s b z * size (s.G (B.test b' t)) +
      wnorm B.w (B.errR b' t) * wnorm B.w (B.c z) := by
  let u := wEuclidean B.w
  have h : ⟪u (B.r b' t), u (B.c z)⟫ ≤ s.D (B.pc s (B.c z)) (B.test b' t) := by
    rw [inner_wEuclidean B.w_nonneg]
    exact B.lower_pc ..
  have := s.neg_bound (B.test_nonneg b z) (B.test_nonneg _ _) (B.ok_pc ..)
    _ (u (B.c t)) _ h
  rw [inner_wEuclidean B.w_nonneg, ← map_sub, norm_wEuclidean B.w_nonneg,
    norm_wEuclidean B.w_nonneg] at this
  exact this

theorem echo_defect (b b' z t) :
    |B.echo s b b' z t - B.defect s (B.c z) (B.c t)| ≤
      B.discrepancy s b z * ‖B.gv s b' t‖ +
      B.discrepancy s b' t * wnorm B.w (B.c z) := by
  rw [echo, defect, sub_sub_sub_cancel_right, ← B.size_pc s]
  exact s.pair_mark_close (B.test_nonneg _ _) (B.test_nonneg _ _) _ _

end

/-! ### Euler identities -/

private lemma cp_four (z t) :
    B.c (z+t) - B.c (z-t) = (4:ℝ) • B.cp z t := by
  simp only [c, cp, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, map_add,
    map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module

private lemma k_same (b) : B.k b b = B.κ b := ite_eq_left rfl

private lemma k_diff {b b'} (h : b ≠ b') : B.k b b' = 0 := ite_eq_right h

theorem norm_cp (z t) :
    wnorm B.w (B.cp z t) ≤ wnorm B.w (B.c (z+t)) + wnorm B.w (B.c (z-t)) := by
  have h := wnorm_sub_le B.w_nonneg (B.c (z+t)) (B.c (z-t))
  rw [cp_four, wnorm_smul B.w_nonneg] at h
  norm_num at h
  linarith [wnorm_nonneg B.w (B.cp z t)]

theorem abs_e (b z t) :
    |B.e (B.test b z) (B.test b t)| ≤
      |B.errE b b z t| +
        (wnorm B.w (B.c z) * wnorm B.w (B.c t) + wnorm B.w (B.cp z t)^2) := by
  unfold errE
  have aux (x y z : ℝ) (h : |y| ≤ z) : |x| ≤ |x-y| + z := by
    simpa using (abs_add_le (x-y) y).trans (add_le_add le_rfl h)
  apply aux
  apply (abs_sub _ _).trans
  apply add_le_add (abs_wdot_le B.w_nonneg ..)
  rw [B.k_same, abs_of_nonneg (mul_nonneg (B.κ_pos _).le (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (B.κ_le b)

private def bonus (b) (z t) :=
  s.g (B.P.mix (B.block b) (B.Z b z) (B.Z b t))

private lemma bonus_four (b z t) :
    B.gv s b (z+t) - B.gv s b (z-t) = (4:ℝ) • B.bonus s b z t := by
  unfold gv test bonus
  rw [map_add, map_sub, ← map_sub, ← map_smul]
  congr 1
  rw [B.P.probe_add, B.P.probe_sub]
  module

private theorem mixed_eq (b) (F : Frame _ m) (x y) :
    mixedRead ((B.lens s b).read F) x y =
      ‖B.bonus s b (run F x) (run F y)‖^2 - wnorm B.w (B.cp (run F x) (run F y))^2 := by
  rw [← norm_wEuclidean B.w_nonneg]
  refine Lens.mixed _ F x y _ _ (B.bonus_four ..) ?_
  exact (map_sub _ _ _).symm.trans
    ((congrArg (wEuclidean B.w) (B.cp_four _ _)).trans (map_smul ..))

/-- The bonus combines with the mixed charge norm precisely at coefficient k. -/
theorem b_eq (b b') (F : Frame _ m) (x y) :
    s.b (B.test b (run F x)) (B.test b' (run F y)) =
      B.errE b b' (run F x) (run F y) +
      B.k b b' * mixedRead ((B.lens s b).read F) x y +
      wdot B.w (B.c (run F x)) (B.c (run F y)) := by
  rw [errE, mixed_eq]
  unfold test bonus
  by_cases h : b = b'
  · subst b'
    rw [s.b_same, B.k_same, κ]
    ring
  · rw [s.b_diff (B.block_injective.ne h), B.k_diff h]
    ring

theorem centered_bound (F : Frame _ m) (R δ α) (hδ : 0 ≤ δ) (b)
    (close : ∀ x y, Allowed b x → Allowed b y → ‖x‖ ≤ 2 * R → ‖y‖ ≤ 2 * R →
      |B.echo s b b (run F x) (run F y) - gram α x y| ≤ δ)
    (x y) (hx : Allowed b x) (hy : Allowed b y) (xR : ‖x‖ ≤ R) (yR : ‖y‖ ≤ R) :
    |s.b (B.test b (run F x)) (B.test b (run F y)) -
        ⟪B.gv s b (run F x), B.gv s b (run F y)⟫| ≤
      |B.errE b b (run F x) (run F y)| + 2 * δ := by
  simp only [echo_run] at close
  have h := mixed_cancel R δ α (B.κ b) hδ (by rintro rfl; exact B.true_one) close x y hx hy xR yR
  rw [B.b_eq, B.k_same, add_sub_right_comm, add_sub_assoc, add_assoc,
    show ∀ a d e : ℝ, a - d + e = a - (d-e) by intros; ring]
  rw [← B.echo_run] at h
  refine (abs_add_le _ _).trans (add_le_add le_rfl (h.trans ?_))
  apply mul_le_mul_of_nonneg_right _ hδ
  rw [abs_of_pos (B.κ_pos b)]
  linarith [B.κ_le b]

private lemma av_biform {ι U : Type} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {x y : Param m} (h : Across x y) (b : Biform U)
    {q r : Pair ι → U} (hq : Quad q) (hr : Quad r) :
    av (cols _ m) (fun F => b (q (run F x)) (r (run F y))) =
      b (frAv x q) (frAv y r) :=
  av_across h (LinearMap.mk₂ ℝ b (by simp) (by simp) (by simp) (by simp)) hq hr

/-- Averaging with a pure first parameter wipes out the charge term. -/
theorem b_pane (i : Fin m) (b y) (hy : Across (col i 1 0) y) :
    s.b B.pane (frAv y (B.test b)) =
      av (cols _ m) (fun F => B.errE true b (run F (col i 1 0)) (run F y)) +
      B.k true b * av (cols _ m) (fun F => mixedRead ((B.lens s true).read F) (col i 1 0) y) := by
  rw [pane, ← frAv_left (B.quad_test _) i]
  rw [← av_biform hy s.b (B.quad_test _) (B.quad_test _)]
  rw [← av_const_mul, ← av_add]
  congr 1
  ext F
  have hc : B.c (run F (col i 1 0)) = 0 := by simp [run_col, c]
  exact (B.b_eq s true b F _ _).trans (by rw [hc, wdot_zero_left, add_zero])

open MeasureTheory ProbabilityTheory in
theorem av_gain_pair [Palette] (i : Fin m) :
    av (cols _ m) (fun F =>
      B.defect s (B.c (run F (col i 1 1))) (B.c (run F (col i 1 (-1))))) =
      B.gain s := by
  have hc (z : Pair B.ι) : B.c (z.1, -z.2) = -B.c z := by simp [c]
  simp only [run_col, one_smul, neg_one_smul, Prod.mk.eta, hc]
  exact av_comp (measurePreserving_eval (fun _ => base _) i)
    (fun z => B.defect s (B.c z) (-B.c z)) (by fun_prop)

@[fun_prop] lemma slow_echo {E : Type*} [PseudoMetricSpace E] (b b')
    {z t : E → Pair B.ι} (hz : Slow z) (ht : Slow t) :
    Slow (fun x => B.echo s b b' (z x) (t x)) := by
  unfold echo gv
  fun_prop

variable [Palette]

lemma defect_on_diag (v) : B.defect s v v = 0 := by
  rw [defect, pair_self, B.size_pc, wnorm_sq B.w_nonneg, sub_self]

lemma gain_jump {t} (r : Travel s t) :
    B.gain t ≤ B.gain s + 2 * (√(B.residue s) * √B.energy) := by
  let a (z) := s.res (B.pc s (B.c z))
  let c (z) := wnorm B.w (B.c z)
  have ha : Slow a := by unfold a; fun_prop
  have hc : Slow c := by unfold c; fun_prop
  suffices B.gain t ≤ B.gain s + 2 * av (base _) (fun z => a z * c z) by
    exact this.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (av_mul_le ha hc) (by norm_num)))
  unfold gain
  rw [← av_const_mul, ← av_add]
  refine av_mono fun z => ?_
  rw [defect, defect, sub_add_eq_add_sub, sub_le_sub_iff_right]
  have h := pair_jump s r (B.pc s (B.c z)) (B.pc s (-B.c z))
  rwa [move_pc, move_pc, size_pc, wnorm_neg] at h

lemma discrepancy_rms (b) :
    av (base _) (fun z => B.discrepancy s b z ^ 2) ≤
      2 * (av (base _) (fun z => dist (s.G (B.test b z)) (B.pc s (B.c z)) ^ 2) +
        B.residue s) := by
  have := B.slow_discrepancy s b
  rw [residue, ← av_add, ← av_const_mul]
  refine av_mono fun z => ?_
  apply show ∀ x y : ℝ, (x+y)^2 ≤ 2 * (x^2 + y^2) from
    fun x y => by nlinarith [sq_nonneg (x-y)]

end OAI.NumberTheory.BSD.GFrame.Bench

/-! ## Focus from a zero-residual sequence -/

namespace OAI.NumberTheory.BSD.GFrame.Cov
open Filter Topology HeckeWeil.AR Paints World
open scoped RealInnerProductSpace Studio.Fast

variable (B : ℕ → Bench) (s : ∀ n, (B n).State) (α : ℝ)

/-- Saturation estimates used below (provided for any `Steady` sequence
when we apply these results). -/
structure Sat : Prop where
  trace (b) : Tendsto (fun n => size ((s n).G ((B n).trace b))) atTop (𝓝 0)
  close (b) : Tendsto (fun n => av (base _) (fun z =>
    dist ((s n).G ((B n).test b z)) ((B n).pc (s n) ((B n).c z)) ^ 2)) atTop (𝓝 0)

structure Mount : Prop extends Flat B s, Sat B s where
  bright : Tendsto (fun n => (B n).gain (s n)) atTop (𝓝 (4*α))

structure Mirror : Prop extends Mount B s α where
  inertia : Tendsto (fun n => ‖(s n).g (B n).pane‖ ^ 2) atTop (𝓝 (α/2))

variable {B s α} {m : ℕ}

local notation:max "W" u:arg => scope (fun n => Bench.ι (B n)) m u
local notation "l_" n:arg => Bench.lens (B n) (s n) true
local notation:max "cn_" n:arg z:arg => wnorm (Bench.w (B n)) (Bench.c (B n) z)
local notation:max "σ" n:arg b:arg z:arg =>
  size (Studio.State.G (s n) (Bench.test (B n) b z))

namespace Mount
variable (h : Mount B s α) (u : Tail)
include h

lemma tiny_errE (b b') (x y : Param m) :
    (W u).Tiny (fun n F => |(B n).errE b b' (run F x) (run F y)|) :=
  tiny_of_nonneg (fun _ => Slow.integrable (by fun_prop)) (fun _ _ => abs_nonneg _)
    ((h.approx.errE b b' m x y).mono_left u.late)

lemma tiny_errR (b) (x : Param m) :
    (W u).Tiny2 (fun n F => wnorm (B n).w ((B n).errR b (run F x))) :=
  tiny_of_nonneg (fun _ => Slow.integrable (by fun_prop)) (fun _ _ => sq_nonneg _)
    ((h.approx.errR b m x).mono_left u.late)

private lemma fair_lens (x : Param m) :
    (W u).Fair2 (fun n F => ‖(l_ n).c (run F x)‖) := by
  obtain ⟨C,hC⟩ := h.energy
  refine Lens.fair (C := C) ?_ u x
  simp -proj only [Bench.lens_norm]
  exact hC

private lemma fair_c (x : Param m) :
    (W u).Fair2 (fun n F => cn_ n (run F x)) := by
  simpa -proj only [Bench.lens_norm] using h.fair_lens u x

private lemma fair_polar (x y : Param m) :
    (W u).Fair2 (fun n F => wnorm (B n).w ((B n).cp (run F x) (run F y))) := by
  refine ((h.fair_c u (x+y)).add2 (h.fair_c u (x-y))).of_le2 fun n F => ?_
  rw [abs_of_nonneg (wnorm_nonneg ..), map_add, map_sub]
  exact (B n).norm_cp ..

private lemma fair_e (b) (x y : Param m) :
    (W u).Fair (fun n F =>
      |(B n).e ((B n).test b (run F x)) ((B n).test b (run F y))|) := by
  refine ((h.tiny_errE u b b x y).fair.add
    (((h.fair_c u x).mul (h.fair_c u y)).add (h.fair_polar u x y))).of_le fun n F => ?_
  rw [abs_abs]
  exact (B n).abs_e ..

variable [Palette]

private lemma tiny_d (b) {x : Param m} (hx : J x x = 0) :
    (W u).Tiny2 (fun n F => (B n).discrepancy (s n) b (run F x)) := by
  refine nullTiny2 _ (fun _ => Bench.discrepancy_smul _ _ _) (fun _ => Bench.slow_discrepancy ..)
    ?_ u hx
  refine squeeze_zero (fun n => av_nonneg (fun z => sq_nonneg _) ((Bench.slow_discrepancy ..).pow _))
    (fun n => Bench.discrepancy_rms ..) ?_
  simpa only [add_zero, mul_zero] using! (((h.close b).add h.residue).const_mul 2)

lemma tiny_res (b) {x : Param m} (hx : J x x = 0) :
    (W u).Tiny (fun n F => (s n).res ((s n).G ((B n).test b (run F x)))) := by
  refine (h.tiny_d u b hx).lower.of_le fun n _ => ?_
  rw [abs_of_nonneg ((s n).res_nonneg _)]
  exact (s n).res_le_delta ..

private lemma fair_null (b) {x : Param m} (hx : J x x = 0) :
    (W u).Fair2 (fun n F => σ n b (run F x)) := by
  refine ((h.tiny_d u b hx).fair.add2 (h.fair_c u x)).of_le2 fun n _ => ?_
  rw [abs_of_nonneg (size_nonneg _), ← (B n).size_pc (s n)]
  exact (s n).size_le_delta ..

private lemma fair_sigma (b) (x : Param m) :
    (W u).Fair2 (fun n F => σ n b (run F x)) := by
  have hn c := h.fair_null u b (nullSplit_null c x)
  refine (((hn false).add (hn true)).const_mul 8 |>.add
    ((h.fair_e u b x (nullSplit false x - nullSplit true x)).const_mul 2)).of_le fun n F => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact split_bound (s n) (((B n).quad_test b).comp (run F))
    (fun _ => (B n).test_nonneg _ _) _ _ x (nullSplit_add x)

private lemma fair_g (b) (x : Param m) :
    (W u).Fair2 (fun n F => ‖(B n).gv (s n) b (run F x)‖) :=
  (h.fair_sigma u b x).of_le2 fun n _ =>
    (abs_of_nonneg (norm_nonneg _)).trans_le ((s n).norm_g_le ((B n).test_nonneg _ _))

private lemma tiny_neg {x : Param m} (hx : J x x = 0) (y) :
    (W u).Tiny (fun n F => ((l_ n).read F x y)⁻) := by
  refine (((h.tiny_d u true hx).mul (h.fair_sigma u true y)).add
    ((h.tiny_errR u true y).mul (h.fair_c u x))).of_le fun n F => ?_
  rw [← Bench.echo_run]
  exact (B n).neg_echo ..

private lemma tiny_defect {x y : Param m} (hx : J x x = 0) (hy : J y y = 0) :
    (W u).Tiny (fun n F => (l_ n).read F x y -
      (B n).defect (s n) ((B n).c (run F x)) ((B n).c (run F y))) := by
  refine (((h.tiny_d u true hx).mul (h.fair_g u true y)).add
    ((h.tiny_d u true hy).mul (h.fair_c u x))).of_le fun n F => ?_
  rw [← Bench.echo_run]
  exact (B n).echo_defect ..

private lemma brilliance (i : Fin m) :
    Tendsto (fun n => (l_ n).brilliance) u.filter (𝓝 (4 * α)) := by
  have z : Tendsto (fun n => (l_ n).brilliance - (B n).gain (s n)) u.filter (𝓝 0) := by
    have t := (h.tiny_defect u (x := col i 1 1) (y := col i 1 (-1))
      (by norm_num [J_col]) (by norm_num [J_col])).tendsto_zero fun _ =>
        ((Lens.slow ..).sub (by fun_prop)).integrable
    refine t.congr fun n => ?_
    exact (av_sub ..).trans (congrArg₂ _ (Lens.av_same ..) (Bench.av_gain_pair ..))
  simpa using! z.add (h.bright.mono_left u.late)

private lemma focus (hm : 2 ≤ m) :
    Focus (fun n => l_ n) α m u where
  dim := hm
  c := h.fair_lens u
  g := h.fair_g u true
  strength := h.brilliance u ⟨0, show 0 < m by omega⟩
  null x hx := by simpa only [Bench.defect_on_diag, sub_zero] using h.tiny_defect u hx hx
  neg _ y hx := h.tiny_neg u hx y
  center := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ((h.trace true).mono_left u.late)
    change ‖av _ ((B n).gv (s n) true)‖ ≤ _
    rw [Bench.av_gv]
    exact (s n).norm_g_le ((B n).trace_nonneg _)

private lemma tiny_switch {b : Bool} {x : Param m} (hx : Allowed b x) :
    (W u).Tiny2 (fun n F => ‖(B n).gv (s n) b (run F x) - (B n).gv (s n) true (run F x)‖) := by
  cases b
  · have h0 := hx.null hx
    refine ((h.tiny_d u false h0).add2 (h.tiny_d u true h0)).of_le2 fun n F => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (s n).agree_g ((B n).test_nonneg _ _) ((B n).test_nonneg _ _) _
  · exact (h.tiny_errR u true x).mono fun n F => by simp; exact sq_nonneg _

private lemma tiny_switch_echo {b b' : Bool} {x y : Param m}
    (hx : Allowed b x) (hy : Allowed b' y) :
    (W u).Tiny (fun n F => (B n).echo (s n) b b' (run F x) (run F y) -
      (l_ n).read F x y) := by
  refine (((h.tiny_switch u hx).mul (h.fair_g u b' y)).add
    ((h.tiny_switch u hy).mul (h.fair_g u true x))).of_le fun n F => ?_
  rw [← Bench.echo_run, Bench.echo, Bench.echo, sub_sub_sub_cancel_right]
  exact (s n).pair_g_sub ..

/-! ## Pure test calculation -/

private lemma pane_limit (hm : 2 ≤ m) (i : Fin m) (b y) (hy : Across (col i 1 0) y) :
    Tendsto (fun n => (s n).b (B n).pane (frAv y ((B n).test b)))
      atTop (𝓝 (if b then α/2 * J y y else 0)) := by
  apply viaTail
  intro u
  have err := (h.tiny_errE u true b (col i 1 0) y)
  have err' : (W u).Tiny (fun n F => (B n).errE true b
      (run F (col i 1 0)) (run F y)) :=
    err.of_le fun _ _ => le_rfl
  have t := err'.tendsto_zero fun n => Slow.integrable (by fun_prop)
  simp_rw [fun n => (B n).b_pane (s n) i b y hy]
  cases b
  · simpa only [Bench.k, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero] using! t
  · simpa [Bench.k, Bench.κ_true, J_col] using! t.add ((h.focus u hm).mix hy)

private lemma diag : Tendsto (fun n => (s n).b (B n).pane (B n).pane) atTop (𝓝 (α/2)) := by
  have t := h.pane_limit le_rfl 0 true (col 1 1 0) (across_col (by decide))
  simp only [J_col, zero_mul, sub_zero, mul_one, ↓reduceIte] at t
  exact t.congr fun n => congrArg _ (frAv_left ((B n).quad_test _) _)

private lemma orth : Tendsto (fun n => (s n).b (B n).pane (B n).K) atTop (𝓝 0) := by
  have tr (b) : Tendsto (fun n => (s n).b (B n).pane ((B n).trace b)) atTop (𝓝 0) := by
    have t := h.pane_limit le_rfl 0 b (col 1 1 1) (across_col (by decide))
    simp only [J_col, sub_self, mul_zero, ite_self] at t
    exact t.congr fun n => congrArg _ (frAv_unit ((B n).quad_test _) _)
  simp only [Bench.K, Biform.add_right]
  simpa only [add_zero] using! (tr false).add (tr true)

/-- A final refinement makes the inertia asymptotically half the first
shape coefficient. Saturation needed again on this refinement. -/
private lemma refine [Refinery] (hsat : ∀ t, Steady B t → Sat B t) :
    ∃ t, Mirror B t α := by
  obtain ⟨t, r, ht, ht'⟩ := refine_pure s (fun n => (B n).pane) (fun n => (B n).K)
    (fun _ => Bench.pane_nonneg _) (fun _ => Bench.pane_le _) h.diag h.orth h.slope
  have gain (n) := (B n).gain_mono (r n)
  have st : Steady B t := ⟨h.params, h.approx, h.energy, ht⟩
  refine ⟨t, { toSteady := st
               gain := h.gain.imp fun _ hd => ⟨hd.1, hd.2.mono fun n hn => hn.trans (gain n)⟩
               residue := squeeze_zero (fun _ => Bench.residue_nonneg ..)
                   (fun n => (B n).residue_mono (r n)) h.residue
               moment := h.moment
               toSat := hsat _ st
               inertia := ht'
               bright := ?_ }⟩
  obtain ⟨C,hC⟩ := h.energy
  have lim := h.bright.add ((h.residue.sqrt.mul_const √C).const_mul 2)
  rw [Real.sqrt_zero, zero_mul, mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.bright lim (.of_forall gain) ?_
  filter_upwards [hC] with n hn
  apply ((B n).gain_jump _ (r n)).trans
  gcongr

end Mount

variable [Palette]

private lemma gain_subseq (h : Flat B s) :
    ∃ α > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (B (φ n)).gain (s (φ n))) atTop (𝓝 (4*α)) := by
  obtain ⟨C,hC⟩ := h.energy
  obtain ⟨d,hd,hd'⟩ := h.gain
  have ev : ∀ᶠ n in atTop, (B n).gain (s n) ∈ Set.Icc d (2*C) := by
    filter_upwards [hC, hd'] with n hn hn'
    exact ⟨hn', ((B n).gain_le _).trans (by gcongr)⟩
  obtain ⟨a,ha,φ,hφ,t⟩ := isCompact_Icc.tendsto_subseq' ev.frequently
  refine ⟨a/4, div_pos (hd.trans_le ha.1) (by norm_num), φ,hφ, ?_⟩
  rwa [show 4*(a/4) = a by ring]

theorem obtain_mirror [ZeroResidual] [Refinery] (hsat : ∀ D t, Steady D t → Sat D t)
    (h : Inputs B) :
    ∃ α > 0, ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ A : ∀ i, Setup (B (n i)).ι,
      ∃ s, Mirror (fun i => (B (n i)).pull (A i).change) s α := by
  obtain ⟨n,hn,A,s,hs⟩ := ZeroResidual.obtain_flat B h
  obtain ⟨α,hα,φ,hφ,t⟩ := gain_subseq hs
  refine ⟨α,hα,n ∘ φ, hn.comp hφ, fun i => A (φ i), ?_⟩
  have sub := hs.comp hφ.tendsto_atTop
  exact Mount.refine ⟨sub, hsat _ _ sub.toSteady, t⟩ (hsat _)

/-- Sharp covariance on all allowed pairs. The coefficient was obtained
before the frame size was fixed. -/
lemma Mirror.sharp (h : Mirror B s α) (u : Tail) (hm : 2 ≤ m)
    {b b' : Bool} {x y : Param m} (hx : Allowed b x) (hy : Allowed b' y) :
    (W u).Tiny (fun n F => (B n).echo (s n) b b' (run F x) (run F y) - gram α x y) := by
  have hi : Tendsto (fun n => (l_ n).inertia) u.filter (𝓝 (α/2)) := by
    simp only [Bench.lens_inertia]
    exact h.inertia.mono_left u.late
  simpa only [sub_add_sub_cancel] using
    (h.tiny_switch_echo u hx hy).add ((h.focus u hm).sharp hi x y)

end OAI.NumberTheory.BSD.GFrame.Cov
