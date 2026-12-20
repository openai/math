module
public import OAI.NumberTheory.BSD.C10.Pair.OK
public import OAI.NumberTheory.BSD.C10.Pair.Fusion
public import OAI.NumberTheory.BSD.C10.Decouple.API
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Pair.Sample
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.C10.Project.Tangent

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open Filter Topology QHerm ShaFiniteness Stage
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

variable [DSL] [QueryAPI] [Decouple] {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
variable {I : Idx} {E : e.External}

omit [DSL] [QueryAPI] [Decouple] in
theorem ray {X : QHerm I} (D : QHerm I) : Tendsto (fun t : ℝ => X + t • D) (𝓝 0) (𝓝 X) := by
  simpa using (show Continuous (fun t : ℝ => X + t • D) by fun_prop).tendsto 0

variable (N : Noise) (t : Static e I E) (η : ℝ)

section
variable {S : QHerm I} (h : Room S)
include h

omit [QueryAPI] [Decouple] [e.Queryable] in
theorem rank_static_ray (D : QHerm I) :
    ∀ᶠ z : ℝ in 𝓝 0,
    (site.pow I).rank (cov S + z • D.cong (motion I)) (top t) = rank S (top t) := by
  filter_upwards [(ray D).eventually (isOpen_room.eventually_mem h)] with z hz
  rw [← cong_smul, ← cov_add]
  exact (rank_static t hz).trans (rank_static t h).symm

theorem zero (x : QCol I) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    f (top t) S x r s = 0 := by
  have hp := rank_static_ray t h (rankOne x)
  rw [cong_rankOne] at hp
  have hz := PConfig.h_zero_of_rank_const h.ok _ _ (hp.filter_mono nhdsWithin_le_nhds)
  rw [PConfig.h, neg_eq_zero] at hz
  refine le_antisymm ?_ ((h.w_ok x).capCost_nonneg _ hr hs)
  exact (((site.pow I).capFinite h.ok _ _).le_capSup (h.w_ok x) (add_nonneg hr hs)).trans hz.le

omit [QueryAPI] in
theorem bottom :
    ∃ q : QHerm I,
      (∀ x, q.eval x = (site.pow I).h (cov S) (motion I * x) (bot t η)) ∧
      ∀ D, 0 ≤ D → HasDerivWithinAt (fun z : ℝ => rank (S + z • D) (bot t η))
        ⟪q,D⟫ (Set.Ici 0) 0 := by
  let c := (site.pow I).cfg
  rw [show bot t η =
    top t ⊓ Formula.exitPull c.allFace (.perm e.a c.toPack η) ⊥ by
      unfold bot Formula.kernel Formula.exitPull
      congr 2
      exact Formula.ext fun _ => by ext i : 1; simp [extproj]]
  simp_rw [rank, cov_add, cong_smul]
  exact PConfig.kernel_h_deriv h.ok _ _ (fun {_} _ =>
    (rank_static_ray t h _).filter_mono nhdsWithin_le_nhds) _ _

theorem tangent : ∃ q, Tangent t η S q := by
  obtain ⟨q,hq,hd⟩ := bottom t η h
  refine ⟨-q, fun D hD => ?_, fun x => ?_⟩
  · rw [inner_neg_left]
    refine ((hd D hD).const_sub (rank S (top t))).congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
    filter_upwards [(rank_static_ray t h D).filter_mono nhdsWithin_le_nhds] with z hz
    rw [← hz, m, rank, cov_add, cong_smul]
  · rw [eval_neg, hq, PConfig.h, neg_neg]
    exact ((site.pow I).capFinite h.ok _ _).tendsto (h.w_ok x)

end

local instance : Balance e where
  zero := zero
  tan := tangent

theorem steady {Z : QHerm I} (h : Zone Z) : ∃ q, Steady N t η Z q := by
  choose Q hQ hd using fun θ => bottom t η (h θ)
  have hv := h.legal N
  obtain ⟨d,he,hd'⟩ := (stage N I).rho_tangent_of_deriv hv (V := bot t η) Q (by
    intro θ D hD
    simp_rw [varX, ← add_assoc]
    exact hd θ D hD)
  refine ⟨-d, fun x => ?_, fun x => ?_⟩
  · rw [eval_neg, ← inner_rankOne]
    refine ((hd' (rankOne_nonneg x)).const_sub ((base.pow I).rank (static I) t))
      |>.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
    filter_upwards [((ray (rankOne x)).eventually (zone_open.eventually_mem h)).filter_mono
      nhdsWithin_le_nhds] with z hz
    rw [M, rho_static N t hz]
  · have hm := (stage N I).mean_h hv (bot t η) x
    simp_rw [varX, pow_B] at hm
    simp_rw [eval_neg, he, hQ]
    erw [hm, neg_neg]
    exact ((stage N I).capFinite hv _ _).tendsto ((stage N I).W_ok hv x)

theorem slope_exists : ∃ Q, Slope N t η Q := by
  choose! Q hQ using fun Z h => steady N t η (Z := Z) h
  exact ⟨Q,slope hQ⟩

theorem good : GoodRank (M N t η) := by
  obtain ⟨Q,h⟩ := slope_exists N t η
  obtain ⟨cd,-,lip⟩ := h.sampled.smooth
  refine ⟨cd.contDiffAt (zone_open.mem_nhds zone_zero), fun x => ?_⟩
  have hl := lip x zone_zero
  rw [zone_open.nhdsWithin_eq zone_zero] at hl
  exact hl

theorem mixed (i j : I) :
    Mixed (M N t η) (rankOne (QCol.e i)) (rankOne (QCol.e j))
      (N.DD j i (fun θ => m t η (home θ + 0))) := by
  obtain ⟨Q,h⟩ := slope_exists N t η
  refine ⟨fun Z => N.DD j i (fun θ => m t η (home θ + Z)), ?_, rfl⟩
  filter_upwards [zone_open.eventually_mem zone_zero] with _ hz using h.sampled.mixed hz j i

theorem caps : (stage N I).Caps (M N t η) (bot t η) (top t) where
  le := bot_le_top ..
  rank := .of_forall fun _ => rfl
  top := (zone_open.eventually_mem zone_zero).mono fun _ hz =>
    (rho_static N t hz).trans (rho_static N t zone_zero).symm
  cap := by
    obtain ⟨Q,h⟩ := slope_exists N t η
    filter_upwards [zone_open.eventually_mem zone_zero] with z hz x
    rw [h.sampled.smooth.2.1 z hz, inner_rankOne]
    refine ⟨(h.steady _ hz).tends x, tendsto_const_nhds.congr' ?_, F_sat N t η hz⟩
    filter_upwards [eventually_ge_atTop 0] with r hr using (F_zero N t hz x hr hr).symm

public theorem from_fusion [Slot.Core e.C] [Slot.Core e.L] [NoiseExistence]
    (hf : Fusible e) {ε : ℝ} (hε : 0 < ε) : ∃ d : PairSeed e, d.OK ε := by
  obtain ⟨c⟩ := Calibration.exists_calibration (a := e.a) (by exact_mod_cast e.N.a_pos) hε
  obtain ⟨n,h⟩ := (sharp e.N c).exists
  obtain ⟨g⟩ := hf n
  obtain ⟨Q,hq⟩ := slope_exists c.noise g.weave c.η
  refine ⟨g.seed c.noise c.η_pos hq.score, {
    toCore := g.core h _
    good t := good c.noise t c.η
    mixed t i j := ⟨_,mixed c.noise t c.η i j⟩
    caps t := caps c.noise t c.η
    mean X := ?_
    nonneg := hq.score_nn h
    upper := hq.score_le h
    offdiag := hq.score_offdiag h
    accurate i j := ?_
    sat x hx r s hr hs := ?_
  }⟩
  · rw [Fusion.seed_pair]
    change fderiv ℝ (M c.noise g.weave c.η) 0 X = g.size c * ⟪hq.score,X⟫
    rw [hq.sampled.smooth.2.1 0 zone_zero, Slope.score, real_inner_smul_left,
      mul_inv_cancel_left₀ (g.size_pos h).ne']
  · rw [Fusion.seed_pair, contract_symm]
    exact ⟨_,mixed c.noise g.weave c.η i j, ((hq.close h).2 j i).trans
      (c.u_le.trans (half_lt_self hε).le)⟩
  · rw [Fusion.seed_pair]
    exact sub_le_iff_le_add'.mp (hq.fine_score h hx hr le_rfl hs)

end OAI.NumberTheory.BSD.C10.Pair
