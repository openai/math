module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Room
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneMoment
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Graded
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Quadratic

/-!
# Arena assembly and frame extraction
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Frames
open scoped RealInnerProductSpace

universe u

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

open Gauss Filter Topology

namespace Data
variable (A : Data.{u})

private def q (i : Bool) : QuadraticMap ℝ (Param A.r) (Form A.v) :=
  (LinearMap.BilinMap.toQuadraticMap (Form.xy A.v (A.idx i))).comp (A.vec i)

private theorem q_apply (i z) : A.q i z = A.test i z := rfl

private theorem associated_q (i z u) :
    (A.q i).associated z u = Form.xy A.v (A.idx i) (A.vec i z) (A.vec i u) := by
  rw [q, QuadraticMap.associated, QuadraticMap.associated_comp,
    QuadraticMap.associated_left_inverse _ (Form.xy_comm _)]
  rfl

private theorem avg_q_aux {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
    (Q : QuadraticMap ℝ (Param m) V) :
    avg (gauss _) (fun z ↦ Q z) =
      (∑ j, Q (Pi.single j 1, 0)) + ∑ j, Q (0, Pi.single j 1) := by
  rw [gauss_quad_prod]
  exact congrArg₂ (· + ·) (gauss_quad_pi (Q.comp (.inl ..)))
    (gauss_quad_pi (Q.comp (.inr ..)))

private theorem avg_q (i) :
    avg (gauss _) (fun z ↦ A.q i z) = A.Kr i :=
  avg_q_aux (A.q i)

private theorem avg_test_nonneg (i) {m} (L : Param m →ₗ[ℝ] Param A.r) :
    0 ≤ avg (gauss _) (fun z ↦ A.test i (L z)) := by
  change 0 ≤ avg _ (fun z ↦ ((A.q i).comp L) z)
  rw [avg_q_aux]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ A.test_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ A.test_nonneg _ _)

private def probe (i : Bool) (z : Param A.r) : Probe A.v := ⟨A.idx i, A.vec i z⟩

private theorem probe_k {A : Data} (h : A.Valid) (i j z u) :
    (A.probe i z).k (A.probe j u) = kij A.κ i j := by
  rw [kij]
  split
  · subst j
    exact Probe.mk_k ..
  · rename_i ne
    simp [Probe.k, probe, h.idx_inj.ne ne]

private theorem probe_xy (i z u) :
    (A.probe i z).xy (A.probe i u) = (A.q i).associated z u := by
  rw [associated_q]
  exact Probe.mk_xy ..

private theorem bonus_test (G : Grade A) (i j z u) :
    A.d.chainBonus G.c (A.test i z) (A.test j u) =
      kij A.κ i j * ‖G.g ((A.q i).associated z u)‖ ^ 2 := by
  change A.d.chainBonus G.c (A.probe i z).sq (A.probe j u).sq = _
  rw [Deg.chainBonus_sq, probe_k G.valid]
  by_cases h : i = j
  · subst j
    rw [probe_xy, G.g_apply, Weighted.norm_pack_sq G.nonneg]
  · simp [kij, h]

end Data

namespace Data
variable (A : Data.{u}) (κ : Bool → ℝ) (ε : ℝ)
variable [Transport.{u}]

private def bilin {B : Energy.Blocks} {v : Dims B} (e : Euler v) :
    Form v →ₗ[ℝ] Form v →ₗ[ℝ] ℝ where
  toFun X := (e X).toLinearMap
  map_add' X Y := by rw [map_add]; rfl
  map_smul' t X := by rw [map_smul]; rfl

private def arena : Arena.{u, max 1 u, 0} κ where
  r := A.r
  T := Form A.v
  good := fun X ↦ 0 ≤ X
  test := A.q
  e := bilin A.e
  U := A.lane.U
  env := fun z ↦ |ε| * A.lane.fee z
  cxy := A.lane.cxy
  moment := A.lane.moment
  Grade := Grade A
  room := fun G ↦ G.room
  d := fun G ↦ G.degree
  g := fun G ↦ G.g
  p := fun G ↦ G.play
  b := fun G ↦ bilin (A.e + A.d.chainBonus G.c)
  opt := fun G ↦ G.best

local notation "D" => A.arena κ ε

private def move (G H : Grade A) (r : G.c.Refine H.c) : (D).Move G H where
  tr := G.tr H r
  inc := G.inc H r
  norm_tr := G.norm_tr H r
  dot_tr := G.dot_tr H r
  tr_embed := G.tr_embed H r
  tr_p := G.tr_play H r
  d_tr := G.degree_tr H r

section
variable [Attainment.{u}]

private theorem continuous_best (G : Grade A) (i) :
    Continuous (fun z ↦ G.best (A.test i z) 0 0 0) := by
  have h : Continuous (fun z ↦ (G.d.test (A.test i z)).opt) :=
    (G.good.toEI.continuous_opt_sq (A.idx i)).comp
      (A.vec i).continuous_of_finiteDimensional
  change Continuous (fun z ↦ (G.best (A.test i z) 0 0 0 : G.Flags))
  exact continuous_induced_rng.2 (h.congr fun z ↦ (G.best_zero (A.test_nonneg _ _)).symm)

private theorem sharp [Sharp.{u}] (G : Grade A) (i) {m}
    (L : Param m →ₗ[ℝ] Param A.r) :
    let μ := gauss (Param m)
    let X := fun z ↦ A.test i (L z)
    let T := avg μ X
    A.κ i / 2 * avg μ (fun z ↦ ‖G.best (X z) 0 0 0‖ ^ 2) + A.e T T ≤
      (1 + A.κ i / 2) *
        avg μ (fun z ↦ G.room.dot (G.best T 0 0 0) (G.best (X z) 0 0 0)) := by
  intro μ X T
  change A.κ i / 2 * avg μ (fun z ↦ size (G.best (X z) 0 0 0).1 ^ 2) + A.e T T ≤
    _ * avg μ (fun z ↦ pair (G.best T 0 0 0).1 (G.best (X z) 0 0 0).1)
  simp_rw [G.best_zero (show 0 ≤ T from A.avg_test_nonneg i L), X,
    G.best_zero (A.test_nonneg _ _)]
  exact Sharp.bound G.good (A.idx i) ((A.vec i).comp L)

variable [GradedEI.{u}]

private theorem bonus (G : Grade A) {X Y} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    A.e X Y + A.d.chainBonus G.c X Y ≤ G.degree (G.best X 0 0 0) Y := by
  rw [G.degree_apply, G.best_zero hX]
  have hb : (A.d.grade G.c).HasBonus A.e (A.d.chainBonus G.c) :=
    G.valid.good.toEBase.grade_bonus G.usable.reg G.good
  exact hb.test hX hY

private theorem arena_valid [Zoom.{u}] [Sharp.{u}] (h : A.Valid) :
    (A.arena A.κ ε).Valid where
  k_pos i := A.B.pos _
  good_zero := le_rfl
  good_add := add_nonneg
  good_smul := smul_nonneg
  good_test := A.test_nonneg
  d_scale G := Grade.degree_scale G
  d_shift G := Grade.degree_shift G
  norm_p G := Grade.norm_play G
  dist_p G := Grade.dist_play G
  d_p G i z u := Grade.le_degree_play G u i z
  score_opt G := Grade.score_best G
  support G := Grade.support G
  bonus G := A.bonus G
  b_test G i j z u := congrArg (A.e (A.test i z) (A.test j u) + ·)
    (A.bonus_test G i j z u)
  cont_probe G := A.continuous_best G
  sharp G := A.sharp G
  refine G _ hX a b c _ hε := by
    obtain ⟨H,r,z,hz⟩ := Grade.refine G hX a b c hε
    exact ⟨H, A.move A.κ ε G H r, z, hz⟩
  env_nonneg z := mul_nonneg (abs_nonneg ε) (h.lane.fee_nonneg z)
  env_scale := by
    intro a b _ _ x y
    change |ε| * _ ≤ _ * (|ε| * _)
    rw [mul_left_comm _ |ε|]
    exact mul_le_mul_of_nonneg_left (h.lane.fee_scale a b x y) (abs_nonneg _)
  cont_env := continuous_const.mul A.lane.continuous_fee
  moment_nonneg := h.lane.moment_nonneg
  cont_moment := A.lane.continuous_moment
  moment_smul j _ _ := A.lane.moment_smul j _

end

private theorem arena_cgram (h : A.Valid) (z u) :
    A.cgram z u = ⟪(D).c z, (D).c u⟫ :=
  (h.lane.inner_slope z u).symm

private theorem arena_gram (G : Grade A) (i j z u) :
    A.gram G.c i j z u =
      ⟪(D).g G ((D).test i z), (D).g G ((D).test j u)⟫ :=
  (G.gram i j z u).symm

private theorem arena_moment (h : A.Valid) (j z) :
    A.moment j z = (D).moment j ((D).c z) :=
  (h.lane.moment_pack j (A.lane.c z)).symm

private theorem arena_err (h : A.Valid) (hk : A.κ = κ) (i j z u) :
    A.eError i j z u = (D).err i j z u := by
  rw [eError, h.lane.model_eq, hk]
  rfl

private theorem arena_env (z u) :
    |ε| * A.lane.errorScale z u =
      (D).env (z.1,u.2) + (D).env (u.1,z.2) := by
  rw [A.lane.errorScale_eq, mul_add]
  rfl

private theorem arena_K : (D).K = A.K :=
  congrArg₂ (fun x y : Form A.v ↦ x + y) (A.avg_q _) (A.avg_q _)

private theorem arena_env_avg (h : A.Valid) :
    avg (gauss _) (D).env ∈ Set.Icc 0 (|ε| * (LaneData.scalar 4 + LaneData.scalar 4 + 1)) := by
  change avg (gauss (Param A.r)) (fun z ↦ |ε| * A.lane.fee z) ∈ _
  rw [avg_const_mul]
  exact ⟨mul_nonneg (abs_nonneg _) (avg_nonneg A.lane.pleasant_fee h.lane.fee_nonneg),
    mul_le_mul_of_nonneg_left h.lane.avg_fee (abs_nonneg _)⟩

variable [Attainment.{u}]

private theorem arena_K_size (G : Grade A) :
    ‖(D).G G (D).K‖ = size (G.d.test A.K).opt := by
  rw [A.arena_K]
  change size (G.best A.K 0 0 0).1 = _
  rw [G.best_zero A.K_nonneg]

private theorem arena_residual (G : Grade A) (i z) :
    A.residual G.c i z =
      dist ((D).G G ((D).test i z)) ((D).center G i z) := by
  change dist (G.d.test (A.test i z)).opt (A.center G.c i z) =
    dist (G.best (A.test i z) 0 0 0).1 (G.embed (G.g (A.test i z)))
  rw [G.best_zero (A.test_nonneg i z), G.center]

end Data

variable [Transport.{u}] [Attainment.{u}]
  {l : Ultrafilter ℕ} {κ : Bool → ℝ} {A : ℕ → Data.{u}}

private theorem to_arena [Gap.{u}] (h : Input l κ A) :
    ∃ (ε : ℕ → ℝ) (G : ∀ n, Grade (A n)),
      Frames.Input l (fun n ↦ (A n).arena κ (ε n)) G := by
  obtain ⟨G,δ,hδ,hgap,hslope⟩ := Gap.initial h
  obtain ⟨C,γ,ε,_,_,hε,hb⟩ := h.bounds
  refine ⟨ε, G, ⟨δ,hδ,hgap⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [Data.arena_K_size]
    exact hslope
  · refine ⟨LaneData.scalar 4 ^ 2, Eventually.of_forall fun n ↦ ?_⟩
    exact (h.valid n).lane.avg_slope_fourth
  · intro j
    exact ⟨_, Eventually.of_forall fun n ↦ (h.valid n).lane.avg_moment j⟩
  · let K := LaneData.scalar 4 + LaneData.scalar 4 + 1
    have ht : Tendsto (fun n ↦ |ε n| * K) l (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hε.abs.mul_const K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ ((A n).arena_env_avg κ _ (h.valid n)).1)
      (fun n ↦ ((A n).arena_env_avg κ _ (h.valid n)).2)
  · filter_upwards [hb] with n hn i j z u
    rw [← Data.arena_err _ _ _ (h.valid n) (funext (h.kappa n)), ← Data.arena_env,
      abs_of_nonneg hn.1]
    exact hn.2.e_error i j z u

private theorem of_arena (h : Input l κ A)
    {α M} {ε : ℕ → ℝ} {m : ℕ} {G : ∀ n, Grade (A n)} {W : ∀ n, Col (A n).r m}
    (out : Frames.Output l (fun n ↦ (A n).arena κ (ε n)) α M G W) :
    Output l κ A α M (fun n ↦ (G n).c) W where
  graded n := (G n).graded
  c_bound s := by
    obtain ⟨C,hC⟩ := out.c_bound s
    refine ⟨C^2, ?_⟩
    filter_upwards [hC] with n hn
    rw [(A n).arena_cgram κ (ε n) (h.valid n), real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  g_bound i s := by
    obtain ⟨C,hC⟩ := out.g_bound i s
    refine ⟨C^2, ?_⟩
    filter_upwards [hC] with n hn
    rw [(A n).arena_gram κ (ε n), real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  moment j k k' := by
    filter_upwards [out.moment j k k'] with n hn
    rw [(A n).arena_moment κ (ε n) (h.valid n)]
    exact hn
  err i j s t := by
    simp_rw [fun n ↦ (A n).arena_err κ (ε n) (h.valid n) (funext (h.kappa n))]
    exact out.err ..
  covariance i j s t := by
    simp_rw [fun n ↦ (A n).arena_gram κ (ε n),
      fun n ↦ (A n).arena_cgram κ (ε n) (h.valid n)]
    exact out.covariance ..
  residual i s := by
    simp_rw [fun n ↦ (A n).arena_residual κ (ε n)]
    exact out.residual ..
  energy i s := by
    simp_rw [← Grade.residual_sq, fun n ↦ (A n).arena_residual κ (ε n)]
    simpa using! (out.residual i s).pow 2

public theorem extraction [Gap.{u}] [GradedEI.{u}] [Zoom.{u}] [Sharp.{u}]
    (claim : Frames.Claim.{u, max 1 u, 0}) :
    Extraction.{u} where
  extract := by
    intro l κ A hl h
    obtain ⟨ε,G,hG⟩ := to_arena h
    have hv (n) : ((A n).arena κ (ε n)).Valid := by
      rw [← show (A n).κ = κ from funext (h.kappa n)]
      exact (A n).arena_valid _ (h.valid n)
    obtain ⟨α,M,hα,hframe⟩ := claim l hl _ hv G hG
    refine ⟨α,M,hα,fun m hm S hS ↦ ?_⟩
    obtain ⟨G',W,hW,hout⟩ := hframe m hm S hS
    exact ⟨_, W, hW, of_arena h hout⟩

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
