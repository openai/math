module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochCold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Site
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieAtom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathTCook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Read

/-!
# Global cost of corrections

Here we prove `CastAPI` and `ScoreAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

open scoped Ultra.Auction

set_option autoImplicit false

/-!
## Casting stability

Reflection facts for input slots of the critical estimates.
-/

public section
noncomputable section
section
namespace Cast
open scoped FilterAll

open Ultra Micro RM Years Action
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Scene] {I J : Type}

private def trim [Period] (p : ℝ) (x : CField I) : CField I :=
  fun j => if p < |tau j.1.1| then x j else 0

private structure Good [Swap I] (T : COp I I) : Prop where
  row : T.RowFin
  maps : MMaps 1 1 T
  trim_ap [Period] (p : ℝ) (x) : trim p (T x) = T (trim p x)
  dag : T† = T
  cbar_ap (x) : cbar (T x) = T (cbar x)
  inv (x) : T (T x) = x
  deep : Deep T
  motif {k : ℕ} {x : Hy (CField I)} (hx : Motif k x) : Motif k (T x)
  bw {l p : Hy ℝ} {x : Hy (CField I)} (hx : Leak.Bw l p x) : Leak.Bw l p (T x)

private theorem Good.mb [Swap I] {T : COp I I} (h : Good T) : MBd 1 1 T 1 := by
  refine ⟨zero_le_one, fun {x r} hx => ?_⟩
  have hf := (h.maps.choose_spec.ap hx).fits
  rw [one_mul]
  refine hf.self.mono (le_trans ?_ hx.wnorm_le)
  apply le_of_sq_le_sq _ (wnorm_nonneg ..)
  have e : pair (T x) (T x) = pair x x := by
    rw [h.maps.law hx.fits (by simpa only [inv_one] using hf), h.dag, h.inv]
  rw [hf.pair_self, hx.fits.pair_self] at e
  exact (Complex.ofReal_injective e).le

variable [ConAPI] [RoughAPI] [Leak.BandAPI]

omit [Leak.BandAPI] in
theorem mirror_motif [Swap I] [Fintype I] [DecidableEq I] {d M}
    {R : Reflection → COp I I} (h : MirrorAction d M R)
    {k : ℕ} {x : Hy (CField I)} (hx : Motif k x) : Motif k (R .wall x) := by
  have hm := ((h.coef .wall).rough_matrixOp (i := .T)).mono_budget (Budget.base_le coarse)
  refine (hx.mirror.rough₁ hm).congr ?_
  filter_upwards [hm.shift.l2.maps, hx.conorm.l2] with _ h1 hx
  rw [h.factor, flipOp_wall]
  exact (MMaps.mul_ap h1 (mbd_mirrorOp (fun _ _ _ => rfl)).maps hx).symm

private theorem good_mirror [Swap I] [Fintype I] [DecidableEq I] {d M}
    {R : Reflection → COp I I} (h : MirrorAction d M R) : Good (R .wall) where
  row := h.rowFin _
  maps := (h.mbd _).maps
  trim_ap p x := by
    let a : CIdx × I → ℂ := fun j => if p < |tau j.1.1| then 1 else 0
    have tg : trim p = (MatOp.diag a : COp I I) := by
      funext y i; simp only [MatOp.diag_ap, trim, a, ite_mul, one_mul, zero_mul]
    have comm : MatOp.diag a ⊚ R .wall = R .wall ⊚ MatOp.diag a := by
      ext j i : 1
      rw [MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm]
      by_cases e : (R .wall).get j i = 0
      · rw [e, zero_mul, zero_mul]
      simp only [a, (h.support _ e).1]
    rw [tg, ← MatOp.diag_mul_ap, comm, (h.rowFin _).mul_ap]

  dag := h.dag _
  cbar_ap := h.cbar_ap _
  inv := h.inv _
  deep := h.deep _
  bw hx := hx.wall h
  motif hx := mirror_motif h hx

omit [ConAPI] [RoughAPI] [Leak.BandAPI] in
private theorem deep_mul [GalaxyAPI] [Fintype I] [Fintype J] {K : Type} [Fintype K]
    {U : COp I J} {V : COp J K}
    (hv : Deep V) (hu : Deep U) (gv : MMaps 1 1 V) (gu : MMaps 1 1 U) :
    Deep (V ⊚ U) :=
  hv.mul₀ hu ⟨_, .of_forall gv.choose_spec, .const _⟩ ⟨_, .of_forall gu.choose_spec, .const _⟩

variable [GalaxyAPI] [SplitAPI] [SplitDeepAPI]
attribute [local instance] Swap.sum

private theorem Good.plus [Swap I] [Swap J] [Fintype I] [Fintype J]
    {T : COp I I} {U : COp J J} (h : Good T) (g : Good U) :
    Good (sumDiag T U) := by
  have ml : MMaps 1 1 (@sumLeft I J) := (mbd_sumLeft 1).maps
  have mr : MMaps 1 1 (@sumRight I J) := (mbd_sumRight 1).maps
  have dl : MMaps 1 1 (@sumLeft I J)† := (mbd_sumLeft_dag 1).maps
  have dr : MMaps 1 1 (@sumRight I J)† := (mbd_sumRight_dag 1).maps
  have sl := smooth_sumLeft (I := I) (J := J)
  have sr := smooth_sumRight (I := I) (J := J)
  constructor
  · exact rowFin_sumDiag h.row g.row
  · rw [sumDiag, sumCol]
    exact (dl.mul (h.maps.mul ml)).add (dr.mul (g.maps.mul mr))

  · intro _ p x
    have l (x : CField (I ⊕ J)) : sumLeft (trim p x) = trim p (sumLeft x) := by
      funext j; simp only [trim, sumLeft_ap]
    have r (x : CField (I ⊕ J)) : sumRight (trim p x) = trim p (sumRight x) := by
      funext j; simp only [trim, sumRight_ap]
    apply sum_ext <;>
      simp only [l, r, sumDiag_ap h.row g.row, sumLeft_sumPair, sumRight_sumPair, h.trim_ap,
        g.trim_ap]
  · rw [dag_sumDiag, h.dag, g.dag]
  · intro x
    simp only [sumDiag_ap h.row g.row, cbar_sumPair, h.cbar_ap, g.cbar_ap, sumLeft_cbar,
      sumRight_cbar]
  · intro x
    simp only [sumDiag_ap h.row g.row, sumLeft_sumPair, sumRight_sumPair, h.inv, g.inv,
      sumPair_parts]
  · simp only [sumDiag, sumCol]
    exact (deep_mul (deep_sumLeft.dag₀ (.of_forall ml))
      (deep_mul h.deep deep_sumLeft h.maps ml) dl (h.maps.mul ml)).add
      (deep_mul (deep_sumRight.dag₀ (.of_forall mr))
        (deep_mul g.deep deep_sumRight g.maps mr) dr (g.maps.mul mr))
  · intro k x hx
    simp only [sumDiag_ap h.row g.row, sumPair]
    have le := Budget.base_le coarse
    exact ((h.motif (hx.rough₁ ((sl.tt le_rfl).mono_budget le))).rough₁
      ((sl.dag.tt le_rfl).mono_budget le)).add
      ((g.motif (hx.rough₁ ((sr.tt le_rfl).mono_budget le))).rough₁
        ((sr.dag.tt le_rfl).mono_budget le))

  · intro l p x hx
    simp only [sumDiag_ap h.row g.row, sumPair]
    have le := Budget.base_le faint
    exact ((h.bw (hx.rough₁ ((sl.tt le_rfl).mono_budget le))).rough₁
      ((sl.dag.tt le_rfl).mono_budget le)).add
      ((g.bw (hx.rough₁ ((sr.tt le_rfl).mono_budget le))).rough₁
        ((sr.dag.tt le_rfl).mono_budget le))

variable [MirrorOK]

private theorem ell : Good (reflectEll .wall) := by
  rw [reflectEll]
  exact (good_mirror MirrorOK.state).plus (good_mirror MirrorOK.state)

private theorem run : Good (reflectRun .wall) := by
  rw [reflectRun]
  exact (good_mirror MirrorOK.wave).plus ell

private theorem cbra_reflect {x y : RunField} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (reflectRun .wall x) y = cbra x (reflectRun .wall y) := by
  rw [cbra, cbra, run.cbar_ap, run.maps.law (hx.cbar .one) (by simpa only [inv_one] using hy),
    run.dag]

private theorem wall : Wall where
  deep := run.deep
  motif hx := run.motif hx
  mirror_motif hx := by
    unfold testMirror
    simpa only [one_mul] using (hx.add (run.motif hx)).smul (c := (2 : ℂ)⁻¹) (.const _)
  bw hx := run.bw hx
  mirror_bw hx := by
    unfold testMirror
    exact (hx.add (run.bw hx)).smul_const _
  reflect_mbd := run.mb
  reflect_inv := run.inv
  reflect_cbar := run.cbar_ap
  reflect_cbra := cbra_reflect
  mirror_cbra hx hy := by
    unfold testMirror cbra
    simp only [map_add, map_smulₛₗ, pair_smul_left, pair_add_left, pair_smul_right,
      pair_add_right, starRingEnd_self_apply]
    rw [← cbra, ← cbra, cbra_reflect hx hy, cbra, cbra]

omit [Request] [Design] [Scene] [ConAPI] [RoughAPI] [Leak.BandAPI] [GalaxyAPI]
  [SplitAPI] [SplitDeepAPI] [MirrorOK] in
private theorem parts [AlignedAPI] (x : RunField) :
    wavePart (reflectRun .wall x) = reflectWave .wall (wavePart x) ∧
    ellPart (reflectRun .wall x) = reflectEll .wall (ellPart x) := by
  rw [reflectRun_ap, wavePart, ellPart, sumLeft_sumPair, sumRight_sumPair]
  exact ⟨rfl,rfl⟩

variable [JointAPI] [AlignedAPI] {x : Hy RunField}

private theorem acceptable_ref (hx : Acceptable x) :
    Acceptable (reflectRun .wall x) where
  motif := run.motif hx.motif
  cone := by
    simp only [(parts _).1]
    exact filter_all _ => (¡hx.cone).reflect _
  tt := by
    simp only [(parts _).1]
    exact filter_all _ => (¡hx.tt).reflect _
  drawable := by
    have m := ((MirrorOK.wave.shift .wall .F).bound 1).maps
    simp only [add_zero] at m
    exact filter_all _ => (¡hx.drawable).of_parts (parts _).1 (parts _).2 ¡m ell.maps

variable [Kit] [GraphAPI] [BrightSky] {i : HPane}

private theorem player_ref (hx : Player i x) :
    Player i (reflectRun .wall x) where
  toAcceptable := acceptable_ref hx.toAcceptable
  around := by
    refine hx.around.op run.deep ⟨_, .of_forall run.mb, .rfl⟩ ?_
    exact ⟨_, filter_all _ => (¡hx.drawable).l2, hx.bound.mono (Budget.subpow_le_poly ..)⟩
  bound := by
    have h := DNorm_of_parts hx.drawable (.of_forall (parts _).1) (.of_forall (parts _).2)
      (steady_reflect .wall) ⟨_, .of_forall ell.mb, .rfl⟩
    simp only [one_mul] at h
    exact (h.mono (Budget.base_le _)).trans hx.bound

variable [Pace]

private theorem test_ref [Span] (hx : Tested i x) :
    Tested i (reflectRun .wall x) where
  toPlayer := player_ref hx.toPlayer
  through := by
    obtain ⟨p,hp,hq,r,hr,hr'⟩ := hx.through
    refine ⟨p,hp,hq,?_⟩
    change Moot (trim p (reflectRun .wall x))
    refine ⟨r, ?_, hr'⟩
    filter_upwards [hr] with _ hr
    rw [run.trim_ap]
    simpa only [one_mul] using! run.mb.ap hr

open Front.Epoch

-- Keep the common infrastructure assumptions through the final assembly.

set_option linter.unusedSectionVars false

variable {a : Hy ℂ}

private theorem scale (hx : Acceptable x) (ha : ‖a‖ ≲[coarse] 1) :
    Acceptable (a • x) where
  motif := by simpa only [one_mul] using hx.motif.smul ha
  cone := hx.cone.mono fun h => by rw [map_smul]; exact h.smul _
  tt := hx.tt.mono fun h => by rw [map_smul]; exact h.smul _
  drawable := hx.drawable.mono fun h => h.smul _

private theorem admissible : Admissible where
  zero := .trivial_zero
  add := acceptable_add
  neg := acceptable_neg
  sub := acceptable_sub
  congr := acceptable_congr
  smul hx _ ha := scale hx ha
  rsmul hx _ ha := acceptable_rsmul hx ha
  reflect := acceptable_ref
  mirror hx := by
    unfold testMirror
    exact scale (acceptable_add hx (acceptable_ref hx)) (.const _)

private theorem scale_player (hx : Player i x) (ha : ‖a‖ ≲[faint] 1) :
    Player i (a • x) where
  toAcceptable := scale hx.toAcceptable (ha.mono (Budget.subpow_le_poly ..))
  around := hx.around.smul (ha.mono (Budget.subpow_le_poly ..))
  bound := by simp only [DNorm_smul]; exact ha.mul_left hx.bound

private theorem join {y : Hy RunField} (hx : Player i x) (hy : Player i y) :
    Player i (x + y) :=
  ((Sized.of_player hx).add (.of_player hy)).player

private theorem players : Players where
  zero := .trivial_zero
  add := join
  neg hx := (Sized.of_player hx).neg.player
  sub hx hy := ((Sized.of_player hx).sub (.of_player hy)).player
  congr hx h := ((Sized.of_player hx).congr h).player
  smul hx _ ha := scale_player hx ha
  rsmul hx _ ha :=
    (((Sized.of_player hx).rsmul (ha.mono (Budget.subpow_le_poly ..))).mono
      (by simpa only [mul_one] using ha)).player
  reflect := player_ref
  mirror hx := by
    unfold testMirror
    exact scale_player (join hx (player_ref hx)) (.const _)

attribute [local instance] players

private theorem thin_scale [Span] (hx : Thin i x) (ha : ‖a‖ ≲[faint] 1) :
    Thin i (a • x) := by
  obtain ⟨p,e,q,h⟩ := hx
  refine ⟨p,e,q, ?_⟩
  have hb := RBall.smul h (ha.mono (Budget.subpow_le_poly ..))
  simp only [mul_one] at hb
  refine RBall.congr hb (.of_forall ?_)
  intro
  funext j
  simp only [Pi.smul_apply]
  split <;> simp

private theorem tests : Tests where
  zero := .trivial_zero
  add x y := ⟨x.toPlayer.add y.toPlayer, Thin.add x.through y.through⟩
  neg x := ⟨x.toPlayer.neg, Thin.neg x.through⟩
  sub x y := ⟨x.toPlayer.sub y.toPlayer, Thin.sub x.through y.through⟩
  congr x h := ⟨x.toPlayer.congr h, Thin.congr x.through h⟩
  smul x _ h := ⟨x.toPlayer.smul h, thin_scale x.through h⟩
  rsmul x _ h := ⟨x.toPlayer.rsmul h, Thin.rsmul x.through (h.mono (Budget.subpow_le_poly ..))⟩
  reflect := test_ref
  mirror x := by
    refine ⟨x.toPlayer.mirror, ?_⟩
    unfold testMirror
    exact thin_scale (Thin.add x.through (test_ref x).through) (.const _)

theorem castAPI : CastAPI := ⟨wall, admissible, players, tests⟩

end Cast
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Cast.castAPI

end
end

/-!
## Off-diagonal localization for correction tokens

Propagation estimate at cost of an arbitrary negative polynomial.
We may work with continuous kernels throughout since the corrections
only involve genuine dyads, not the overflow band. We track three
field norms, including the rescaled connection, through the final
projection.

`travel` : if the magnitude isn't negligible at x, the defining integrals
produce a chain of three more points where the kernels cost; by off-diagonal
decay we then have a distance estimate to a point of the tile, even with the
loss coming from the cap at aperture (1+kR)^(-1/3).

`glass` controls an additional reflection.

The first section also provides some helpers for physical-side estimates.
-/

noncomputable section

namespace Root
open scoped Extensions.Matrix

open Ultra Micro RM Years Action Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

public lemma sn {E : Type} [SeminormedAddCommGroup E] {x y : Hy E} {z : Hy ℝ} {b : Budget}
    (e : Ev (x = y)) (h : ‖y‖ ≺[b] z) : ‖x‖ ≺[b] z := by
  aprice [e.mono (congrArg norm),h]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma int_some {X : Type} [Nonempty X] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → E) :
    ∃ x, ‖∫ y, f y ∂μ‖ ≤ ‖f x‖ * (μ.real Set.univ + 1) := by
  by_contra! h
  let r := ‖∫ y, f y ∂μ‖ / (μ.real Set.univ + 1)
  have hm : 0 < μ.real Set.univ + 1 := by positivity
  have hx (x : X) : ‖f x‖ < r := (lt_div_iff₀ hm).mpr (h x)
  have hp : 0 < r := lt_of_le_of_lt (norm_nonneg _) (hx (Classical.arbitrary X))
  have hu := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun x => (hx x).le)
  have he : r * (μ.real Set.univ + 1) = ‖∫ y, f y ∂μ‖ := div_mul_cancel₀ _ hm.ne'
  linarith only [he,hp,hu]

variable [Request] [Design] [Scene] [Sparse]

public lemma period_cost : Yperiod ≲[faint] 1 := by
  have h : Ev (1 ≤ Yradius ∧ Yradius < M^(-1.01:ℝ) + 1) :=
    .of_forall ⟨one_le_Yradius, Nat.ceil_lt_add_one (Real.rpow_nonneg M_pos.le _)⟩
  unfold Yperiod
  price [h,Front.Epoch.M_faint]

omit [Scene] [Sparse] in
public lemma time_size [Moment] : timeVol.real Set.univ = Yperiod := by
  simp [Measure.real,timeVol,len_eq,Yperiod_pos.le]

public lemma vol_cost : cylVol.real Set.univ ≲[faint] 1 := by
  have he : Ev (cylVol.real Set.univ = Yperiod * area3.real Set.univ) := by
    unfold cylVol
    apply Ev.of_forall
    intro
    rw [← time_size]
    simp only [Measure.real]
    rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  price [he,period_cost]

public lemma int_small {f : Hy (ESU → E)} (h : ∀ x : Hy ESU, ‖f x‖ ≺[coarse] 1) :
    ‖∫ x, f x ∂cylVol‖ ≺[coarse] 1 := by
  obtain ⟨x,hx⟩ := ev_exists.mp (.of_forall (int_some cylVol f))
  price [h x,hx,vol_cost]

end

public lemma cont_hint [BaseAPI] [Period]
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ESU → ℂ} (h : Continuous (Function.uncurry f)) :
    Continuous fun x => hintegral cylVol (f x) := by
  let s : Set ESU := (Set.Icc 0 Period.len) ×ˢ Set.univ
  have he : cylVol.restrict s = cylVol := by
    apply Measure.restrict_eq_self_of_ae_mem
    have ht : ∀ᵐ t ∂timeVol, t ∈ Set.Ioc 0 Period.len := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with _ hx using ⟨⟨hx.1.le,hx.2⟩,trivial⟩
  have hc := continuous_parametric_integral_of_continuous (μ:=cylVol) h
    (show IsCompact s from isCompact_Icc.prod isCompact_univ)
  rw [he] at hc
  apply hc.congr
  intro x
  symm
  apply hintegral_eq
  rw [← memLp_one_iff_integrable]
  exact memLp_cylVol (h.comp (continuous_const.prodMk continuous_id))

section
variable {I J : Type} [Fintype I] [Fintype J]

public lemma dot_le (v w : Arr I) :
    ‖v ⬝ᵥ w‖ ≤ Fintype.card I * ‖v‖ * ‖w‖ := by
  refine le_trans (norm_sum_le_of_le _ (fun i _ => ?_))
    (show ∑ _i : I, ‖v‖ * ‖w‖ ≤ _ by simp [mul_assoc])
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..)
    (norm_nonneg _) (norm_nonneg _)

public lemma mv_le (A : Matrix J I ℂ) (v : Arr I) :
    ‖A *ᵥ v‖ ≤ Fintype.card I * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (dot_le (A i) v).trans ?_
  gcongr
  exact norm_le_pi_norm A i

end

section
variable [Request] [Design] [Scene]

private lemma huge {u : Hy ℝ} (hp : Ev (0 < u)) (hu : 1 ≺[faint] u) : Huge 0 u := by
  intro x hx
  obtain ⟨a,ha⟩ := std_zero_iff.mp hx
  aprice [ha,hp,hu]

public lemma rapid {x A u : Hy ℝ} (h : ∀ n : ℕ, x ≲ A / u^n)
    (hp : Ev (0 < u)) (hu : 1 ≺[faint] u) (ha : A ≲[coarse] 1) :
    x ≺[coarse] 1 := by
  by_contra hn
  have hm : Huge 0 m⁻¹ := huge (by price []) Front.Epoch.Rates.faint_gap
  have hA : A ≲[coarse] x := by aprice [ha,hn]
  obtain ⟨d,hd,hx⟩ := (huge hp hu).bound_poly_iff.mp
    (hA.mono ((hm.poly_le_iff_lt (huge hp hu)).mpr hu))
  obtain ⟨b,hb⟩ := std_zero_iff.mp hd
  obtain ⟨j,hj⟩ := exists_nat_gt b
  have hv : Ev (|A| ≤ u ^ b * |x|) := by
    filter_upwards [hb,hx] with _ e h; rwa [← e]
  aprice [hn,hv,h j,hj,hu,hp]

end

/-! ### Witness in the defining integral -/

section

variable [Period] [BaseAPI]
local notation "V₀" => cylVol.real Set.univ + 1

private lemma hint_some {f : ESU → ℂ} (hf : Continuous f) :
    ∃ x, ‖hintegral cylVol f‖ ≤ ‖f x‖ * (V₀) := by
  rw [hintegral_eq _ (memLp_one_iff_integrable.mp (memLp_cylVol hf))]
  exact int_some ..

local notation "σ" => Ix.State
local notation "n" => (Fintype.card σ : ℝ)

private lemma witness {K : TieTensor} (h : Continuous (fun a : ESU × ESU × ESU =>
    K a.1 a.2.1 a.2.2)) (hp : ∀ y z, Per (fun x => K x y z))
    {u v : StateFn} (hu : Continuous u) (hv : Continuous v) :
    CRep (coeff (tieAct K u v)) (tieAct K u v) ∧
      ∀ x, ∃ y z, ‖tieAct K u v x‖ ≤
        n * ‖u y‖ * (n * ‖K x y z‖ * ‖v z‖) * (V₀) * (V₀) := by
  let f (i : σ) (a : (ESU × ESU) × ESU) := u a.1.2 ⬝ᵥ (K a.1.1 a.1.2 a.2 i *ᵥ v a.2)
  let g (i : σ) (a : ESU × ESU) := hintegral cylVol (fun z => f i (a,z))
  have hf i : Continuous (f i) := by
    apply (hu.comp continuous_fst.snd).dotProduct
    apply Continuous.matrix_mulVec _ (hv.comp continuous_snd)
    exact (continuous_apply _).comp
      (h.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have hg i : Continuous (g i) := cont_hint (hf i)
  constructor
  · apply CRep.of_continuous
    · intro x
      have he : K (ESU.shift Period.len x) = K x :=
        funext fun y => funext fun z => hp y z x
      unfold tieAct
      rw [he]
    · refine continuous_pi fun i => ?_
      exact cont_hint (f := fun x y => g i (x,y)) (hg i)
  intro x
  have : Nonempty σ := ⟨Sum.inr (0,0,Sum.inl ())⟩
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖tieAct K u v x i‖)
    Finset.univ_nonempty
  have hi' : ‖tieAct K u v x‖ ≤ ‖tieAct K u v x i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _)
  obtain ⟨y,hy⟩ := hint_some (f := fun y => g i (x,y))
    ((hg i).comp (continuous_const.prodMk continuous_id))
  obtain ⟨z,hz⟩ := hint_some (f := fun z => f i ((x,y),z))
    ((hf i).comp (continuous_const.prodMk continuous_id))
  refine ⟨y,z, (hi'.trans hy).trans ?_⟩
  gcongr
  apply hz.trans
  gcongr
  apply (dot_le ..).trans
  gcongr
  apply (mv_le ..).trans
  gcongr
  exact norm_le_pi_norm _ _

end

/-! ### Crossing the distance -/

section
variable [Request] [Design] [Scene]

section
variable {I J : Type} [Fintype I] [Fintype J] {k : Hy ℝ} {X : Hy (COp I J)}

public lemma snap_point (h : Swift .cyl .base 1 k 0 X) (hk : k ≲[coarse] 1)
    (x y : Hy ESU) :
    ‖kernel .cyl X x y‖ ≲[coarse] 1 := by
  have h := h.bound x y
  simp only [pow_zero,div_one,Page.dim,one_mul] at h
  price [h,hk]

public lemma snap_tail (h : ∀ n, Swift .cyl .base 1 k n X)
    (hk : k ≲[coarse] 1) {x y : Hy ESU}
    (hf : 1 ≺[faint] k * cdist x y) (hp : Ev (0 ≤ k * cdist x y)) :
    ‖kernel .cyl X x y‖ ≺[coarse] 1 := by
  refine rapid (A := 1 * k^4) (u := 1 + k * cdist x y) ?_ ?_ ?_ ?_
  · exact fun n => Budget.bound_base.mp ((h n).bound x y)
  · aprice [hp]
  · aprice [hp,hf]
  · aprice [hk]
end

variable [Mosaic] [Stage] [TieSym] [TieKernelAPI] [LocalGeoAPI] [Span]
variable {s : Hy Tile} {p k : Hy ℝ} {I : Type} [Fintype I] {X : Hy (COp Ix.State I)}

private lemma reach (hs : Ev (1 ≤ k ∧ k ≤ p ∧ s ∈ tiles k)) (hg : Ev (s.Shape k))
    (hp : p ≲[coarse] 1) (h : ∀ n, Swift .cyl .base 1 k n X)
    {x : Hy ESU}
    (hx : Ev (0.000002 * s.R ≤ cdist x s.center))
    (hf : 1 ≺[faint] k * cdist x s.center) (w y z : Hy ESU) :
    ‖kernel .cyl X x w‖ * ‖tieKernel s k p w y z‖ ≺[coarse] 1 := by
  have he := kernel_est hs w y z 0
  simp only [pow_zero,div_one] at he
  have hk : k ≲[coarse] 1 := by aprice [hp,hs.left,hs.right.left]
  have d (a b : Hy ESU) : Ev (0 ≤ cdist a b) := .of_forall (cdist_nonneg ..)
  by_cases hw : 1 ≺[faint] k * cdist x w
  · aprice [snap_tail h hk hw (by aprice [hs.left,d x w]),he,hp,hk]

  have cw := snap_point (h 0) hk x w
  by_cases hh : Ev (tieKernel s k p w y z = 0)
  · have hn : Ev (‖tieKernel s k p w y z‖ = 0) := hh.mono (norm_eq_zero.mpr)
    aprice [hn]
  have g : Ev (cdist x s.center ≤ 2 * (cdist x w + cdist w y)) := by
    filter_upwards [hx,hg,kernel_exact hs,ev_not.mpr hh] with _ h1 h2 h3 h4
    have dn := (h3.support h4).1
    simp [Tile.weight] at dn
    linarith only [h2.supp _ dn.1.2,h1,cdist_triangle x w y,cdist_triangle x y s.center]

  have hr : Ev (0 < s.R) := hg.mono (·.pos)
  suffices ht : ‖tieKernel s k p w y z‖ ≺[coarse] 1 by aprice [cw,ht]
  apply rapid (kernel_est hs w y z)
  · unfold Tile.aperture
    aprice [hs.left,hs.right.left,d w y,d y z,hr]
  · unfold Tile.aperture
    aprice [hs.left,hs.right.left,d w y,d y z,d x w,hr,g,hf,hx,hw]
  · aprice [hp,hk]

variable [BaseAPI] [KernelAPI] [Sparse]

public structure Simple (u : Hy StateFn) : Prop where
  cont : Ev (Continuous u)
  point (x : Hy ESU) : ‖u x‖ ≲[coarse] 1

public lemma hop (hs : Ev (1 ≤ k ∧ k ≤ p ∧ s ∈ tiles k)) (hg : Ev (s.Shape k))
    (hp : p ≲[coarse] 1) (h : ∀ n, Swift .cyl .base 1 k n X)
    {x : Hy ESU} (hx : Ev (0.000002 * s.R ≤ cdist x s.center))
    (hf : 1 ≺[faint] k * cdist x s.center)
    {u v : Hy StateFn} (hu : Simple u) (hv : Simple v) :
    Ev (Fits 1 (coeff (tieKernelOp s k p v u))) ∧
    ‖toFn (X (coeff (tieKernelOp s k p v u))) x‖ ≺[coarse] 1 := by
  let f : Hy StateFn := tieKernelOp s k p v u
  have g := ((kernel_exact hs).and (hu.cont.and hv.cont)).mono fun z =>
    witness z.1.continuous z.1.per_x z.2.1 z.2.2
  have r : Ev (CRep (coeff f) f) := g.left
  refine ⟨r.mono (·.fits),?_⟩
  have e : Ev (toFn (X (coeff f)) x = ∫ w, kernel .cyl X x w *ᵥ f w ∂cylVol) := by
    filter_upwards [(h 0).reg,r] with _ reg hr
    exact reg.eval_rep hr x
  apply sn e
  apply int_small
  intro w
  obtain ⟨y,hy⟩ := ev_exists.mp (g.mono fun hh => hh.2 w)
  obtain ⟨z,hz⟩ := ev_exists.mp hy
  let T : Hy StateFn := tieAct (tieKernel s k p) u v
  have hmv := Ev.of_forall (mv_le (kernel .cyl X x w) (T w))
  change ‖kernel .cyl X x w *ᵥ T w‖ ≺[coarse] 1
  price [hmv, hz, hu.point y, hv.point z, vol_cost, reach hs hg hp h hx hf w y z]

end

/-! ### Inputs to the hop -/

section
variable [RawKit] [Period]

set_option backward.isDefEq.respectTransparency.types false in
public lemma conn_eq (v : StateField) (x : ESU) (i : Ix.a) :
    toFn (projectConn v) x i = realizePhase v x (.inl i) := by
  rw [realizePhase,toFn,toFn,Modes.fn_def,Modes.fn_def]
  have h : pr i (projectConn v) = pr (Sum.inl i) (projectPhase v) := by
    funext j
    change projectConn v (j,i) = projectPhase v (j,Sum.inl i)
    rw [MatOp.run_eq,MatOp.run_eq]
    rw [liftK,liftWith_apply,liftK,liftWith_apply]
    rfl
  rw [h]; rfl

public lemma conn_le (v : StateField) (x : ESU) :
    ‖toFn (projectConn v) x‖ ≤ ‖realizePhase v x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (conn_eq v x i).symm ▸ (norm_le_pi_norm (realizePhase v x) (.inl i))

public lemma mag_add {k : ℝ} (hp : 0 ≤ k) (v w : StateField) (x : ESU) :
    fieldMag k (v + w) x ≤ fieldMag k v x + fieldMag k w x := by
  simp only [fieldMag,realizePhase,map_add,Pi.add_apply]
  refine (add_le_add (add_le_add (norm_add_le ..) (norm_add_le ..))
    (mul_le_mul_of_nonneg_left (norm_add_le ..) hp)).trans ?_
  rw [mul_add]; exact le_of_eq (by ac_rfl)

public lemma mag_smul (k : ℝ) (c : ℂ) (v : StateField) (x : ESU) :
    fieldMag k (c • v) x = ‖c‖ * fieldMag k v x := by
  simp only [fieldMag,realizePhase,map_smul,Pi.smul_apply,norm_smul,mul_add]
  rw [mul_left_comm k]

public lemma mag_real (k c : ℝ) (v : StateField) (x : ESU) :
    fieldMag k (c • v) x = |c| * fieldMag k v x := by
  simpa using mag_smul k c v x

public lemma mag_zero (k : ℝ) (x : ESU) : fieldMag k 0 x = 0 := by
  simp [fieldMag,realizePhase]

public lemma pieces {k : ℝ} (hp : 0 ≤ k) (v : StateField) (x : ESU) :
    ‖toFn v x‖ ≤ fieldMag k v x ∧ ‖realizePhase v x‖ ≤ fieldMag k v x ∧
    k * ‖toFn (projectConn v) x‖ ≤ fieldMag k v x := by
  unfold fieldMag
  rw [add_assoc]
  exact ⟨le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_of_le (norm_nonneg _) (le_add_of_nonneg_right (by positivity)),
    le_add_of_nonneg_of_le (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))⟩

public lemma mag_nonneg {k : ℝ} (hp : 0 ≤ k) (v : StateField) (x : ESU) :
    0 ≤ fieldMag k v x := (norm_nonneg _).trans (pieces hp v x).1

end

section
variable [Request] [Design] [Scene]

public lemma shell_boost {R : Hy ℝ → Hy ℝ → Prop} [GRel R coarse] {k : Hy ℝ}
    (hk : k ≲[coarse] 1) {v : Hy StateField}
    (hs : Ev (∀ i, v i ≠ 0 → lam i.1 ≤ 16 * k))
    (hv : RBall R 1 v 1) : RBall R (full 3) v 1 := by
  refine hv.dom fun i => ?_
  have h : Ev (‖v i‖ = 0 ∨ (1 ≤ lam i.1 ∧ lam i.1 ≤ 16 * k)) := by
    filter_upwards [hs] with _ g
    exact (em (v i = 0)).imp norm_eq_zero.mpr fun h => ⟨one_le_lam _,g _ h⟩
  simp only [Wt.one_apply,full_apply]
  aprice [hk,h]

private lemma simple [BaseAPI] [CutAPI] {v : Hy StateField} (hv : OBall coarse 1 v 1)
    {p : Hy ℝ} (hp : Ev (1 ≤ p)) (hc : p ≲[coarse] 1) :
    Simple (toFn (cutT p v)) := by
  have ho : OBd coarse 1 1 (cutT p).run 1 := RBd.of_ball (hp.mono fun h => (cutT_laws h).mbd)
  have h : OBall coarse (full 3) (cutT p v) 1 := by
    apply shell_boost hc _ (ho.ap₁ hv)
    filter_upwards [hp] with _ h i hi
    obtain ⟨_,hj,-⟩ := exists_of_ap_ne hi
    exact (cutT_laws h).upper ((cutT_laws h).symm hj)
  refine ⟨h.fits.mono continuous_toFn,fun x => ?_⟩
  price [h.norm,h.fits.mono fun g => norm_toFn_le g x]

variable [RawKit]

public lemma mag_negl {k : Hy ℝ} (hk : k ≲[coarse] 1) {v : Hy StateField} {x : Hy ESU}
    (h : ‖toFn v x‖ ≺[coarse] 1) (h' : ‖realizePhase v x‖ ≺[coarse] 1) :
    fieldMag k v x ≺[coarse] 1 := by
  unfold fieldMag
  aprice [hk,h,h',Ev.of_forall (conn_le v x)]

section
variable [Span] [Stage] [KitSym] [TieSym] [Mosaic] [BaseAPI] [KernelAPI] [LocalGeoAPI]
  [Sparse] [TieKernelAPI] [CutAPI] [BandsAPI] [ExtractionBandsAPI]
variable {k p q : Hy ℝ} {s : Hy Tile} {x : Hy ESU} {u v : Hy StateField}

private lemma flight (hs : Ev (1 ≤ k ∧ k ≤ p ∧ s ∈ tiles k)) (hg : Ev (s.Shape k))
    (hp : p ≲[coarse] 1) (hq : Ev (1 ≤ q)) (hc : q ≲[coarse] 1)
    (hx : Ev (0.000002 * s.R ≤ cdist x s.center))
    (hf : 1 ≺[faint] k * cdist x s.center)
    (hu : OBall coarse 1 u 1) (hv : OBall coarse 1 v 1) :
    fieldMag k (tieRaw s k p q u v) x ≺[coarse] 1 := by
  have uk := simple hu (hs.mono fun h => h.1.trans h.2.1) hp
  have vk := simple hv hq hc
  have sel := BandsAPI.cut hs.left
  apply mag_negl (by aprice [hp,hs.left,hs.right.left])
  · exact (hop hs hg hp (fun n => (sel.snap n 1).swift) hx hf vk uk).2
  · refine sn ?_ (hop hs hg hp (fun n => (sel.phase.snap n 1).swift) hx hf vk uk).2
    filter_upwards [hs.left] with _ h
    rw [(cut_laws h).finite.mul_ap, realizePhase, tieRaw]

public lemma travel (hs : Ev (1 ≤ k ∧ s ∈ tiles k)) (hg : Ev (s.Shape k))
    (ht : Ev (s.Ties k p q))
    (hx : Ev (0.000002 * s.R ≤ cdist x s.center))
    (hf : 1 ≺[faint] k * cdist x s.center)
    (hu : OBall coarse 1 u 1) (hv : OBall coarse 1 v 1) :
    fieldMag k (tieBlock s k p q u v) x ≺[coarse] 1 := by
  obtain ⟨h1,h2⟩ : Ev (k ≤ p ∧ k ≤ q) ∧ p ≲[coarse] 1 ∧ q ≲[coarse] 1 := by
    unfold Tile.Ties at ht
    price [hs.left, ht.right, hg.mono (·.G_hi)]
  have hp : Ev (1 ≤ p ∧ 1 ≤ q) := by aprice [hs.left,h1]
  have f := flight (hs.left.and (h1.left.and hs.right)) hg h2.1 hp.right h2.2 hx hf hu hv
  have g := flight (hs.left.and (h1.right.and hs.right)) hg h2.2 hp.left h2.1 hx hf hv hu
  have h : Ev (0 ≤ fieldMag k (tieBlock s k p q u v) x ∧
      fieldMag k (tieBlock s k p q u v) x ≤ ‖(2:ℂ)⁻¹‖ *
        (fieldMag k (tieRaw s k p q u v) x + fieldMag k (tieRaw s k q p v u) x)) := by
    filter_upwards [hs.left,ht] with _ hk ht
    have kn := zero_le_one.trans hk
    refine ⟨mag_nonneg kn _ _,?_⟩
    rw [tieBlock,ite_eq_left ht,mag_smul]
    exact mul_le_mul_of_nonneg_left (mag_add kn _ _ _) (norm_nonneg _)
  aprice [h,f,g]

end

end

/-! ### Costs and pointwise reflection of the phase -/

private lemma glass_bound [BaseAPI] [HPeriod] {I : Type} [Fintype I] [DecidableEq I] [Swap I]
    {M R} {n} (g : MirrorAction (I:=I) n M R) :
    ∃ C : ℝ, Ev (∀ v : CField I, Fits 1 v → Continuous (toFn v) →
        ∀ x, ‖toFn (R .wall v) x‖ ≤ C * ‖toFn v (ESU.mirror x)‖) := by
  have h := (g.coef .wall).cm 0
  have c : Continuous (fun p : ESU => M .wall p.2) :=
    h.exists.choose_spec.continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (M .wall) from
      c.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)).continuousOn
  refine ⟨Fintype.card I * C, .of_forall ?_⟩
  intro _ v hv hc x
  have he := (g.rep .wall (CRep.to_fn hv)).toFn_eq
    (c.matrix_mulVec (hc.comp (ESU.cd_mirror (k := 0)).continuous))
  rw [he]
  apply (mv_le ..).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hC _ (Set.mem_univ _)) (by positivity)) (norm_nonneg _)

section
variable [RawKit]

public structure Glass [Period] (C : ℝ) : Prop where
  phase : MMaps 1 1 projectPhase
  conn : MMaps 1 1 projectConn
  reflect (v) (h : Fits 1 v) :
    projectPhase (reflectState .wall v) = reflectPhase .wall (projectPhase v)
  cont {v} (h : FinSupp v) (k) : Continuous (fieldMag k v)
  mirror {v} (h : FinSupp v) (k) (hp : 0 ≤ k) (x : ESU) :
    fieldMag k (reflectState .wall v) x ≤ C * fieldMag k v (ESU.mirror x)

variable [Request] [Design] [Scene] [ExtractionCost] [RoughAPI]

public lemma phase_three : OMB .base (full 3) (full 3) projectPhase 1 :=
  ExtractionCost.phase_smooth.shift.omb (s:=3) (t:=3) (by norm_num)

public lemma glass [MirrorOK] [RawBasic] [BaseAPI] : ∃ C : ℝ, 1 ≤ C ∧ Ev (Glass C) := by
  obtain ⟨a,ha⟩ := glass_bound MirrorOK.state
  obtain ⟨b,hb⟩ := glass_bound MirrorOK.phase
  obtain ⟨c,hc⟩ := glass_bound MirrorOK.conn
  refine ⟨max 1 (max a (max b c)),le_max_left ..,?_⟩
  have cn := (ExtractionCost.conn_smooth.order (show (-1:ℝ) ≤ 0 by norm_num)).shift
  filter_upwards [ha,hb,hc,ExtractionCost.phase_smooth.shift.l2.maps,cn.l2.maps,phase_three.maps,
    (cn.omb (s:=3) (t:=3) (by norm_num)).maps] with _ A B D P Q P' Q'
  have r := (MirrorOK.state.mbd .wall).maps
  have e v (h : Fits 1 v) :
      projectPhase (reflectState .wall v) = reflectPhase .wall (projectPhase v) := by
    rw [←P.mul_ap r h, RawBasic.phase_reflect,(MirrorOK.phase.mbd .wall).maps.mul_ap P h]
  refine ⟨P,Q,e,?_,?_⟩
  · intro v hv k
    exact ((continuous_toFn (hv.fits _)).norm.add
      (continuous_toFn (P'.ap (hv.fits _))).norm).add
        (continuous_const.mul (continuous_toFn (Q'.ap (hv.fits _))).norm)
  intro v hv k hk x
  unfold fieldMag realizePhase
  have h := hv.fits 1
  rw [e v h,←Q.mul_ap r h,RawBasic.conn_reflect,(MirrorOK.conn.mbd .wall).maps.mul_ap Q h]
  apply (add_le_add (add_le_add (A _ h (continuous_toFn (hv.fits _)) x)
    (B _ (P.ap h) (continuous_toFn (P'.ap (hv.fits _))) x))
    (mul_le_mul_of_nonneg_left (D _ (Q.ap h) (continuous_toFn (Q'.ap (hv.fits _))) x) hk)).trans
  rw [mul_add, mul_add, mul_left_comm k]
  gcongr <;> simp

end

/-! ### Reflection of a correction -/

@[expose] public def opp (e : Event) : Event := { e with flip := !e.flip }

public lemma opp_opp (e) : opp (opp e) = e := by simp [opp]
public lemma opp_north {e : Hy Event} (h : ¬ Ev (e.flip = false)) :
    Ev ((opp e).flip = false) := by
  filter_upwards [ev_not.mpr h] with _ hn
  simpa [opp] using hn

public lemma center_time (e : Event) : e.center.1 = e.tile.center.1 := by
  unfold Event.center Event.turn; split <;> rfl

public lemma opp_time (e : Event) : (opp e).center.1 = e.center.1 := by
  rw [center_time,center_time]; rfl

public lemma opp_turn (e : Event) (x : ESU) :
    (opp e).turn x = ESU.mirror (e.turn x) := by
  cases h : e.flip <;> simp [opp,Event.turn,h,ESU.mirror_mirror]

section

variable [Request] [Design]

public structure Fired [Moment] [Horizon] (e : Event) (p q : ℝ) : Prop where
  dyads : e.k ∈ dyads ∧ p ∈ dyads ∧ q ∈ dyads
  factor : e.tile.factor tT ≠ 0
  ties : e.tile.Ties e.k p q

variable [Moment] [Horizon] [KitPt] [StagePt] [TieSym] {e : Event} {p q : ℝ}

public lemma correction_zero (h : ¬ Fired e p q) (x y) :
    e.correction p q x y = 0 := by
  rw [Event.correction]; split
  next d =>
    rw [tieBlock_zero (or_iff_not_imp_right.mpr fun f t => h ⟨d,f,t⟩)]
    unfold Event.turnRaw
    split
    · exact map_zero _
    · rfl
  · rfl

private def turnOp (f : Event) : COp Ix.State Ix.State :=
  if f.flip then reflectState .wall else 1

public lemma correction_bilinear (f : Event) (p q) :
    IsBilinearMap ℂ (f.correction p q) := by
  have h := tieBlock_bilinear f.tile f.k p q
  have et x : f.turnRaw x = turnOp f x := by
    unfold Event.turnRaw turnOp; split
    · rfl
    · rw [MatOp.one_ap]
  constructor <;> intros <;> simp only [Event.correction,et] <;> split
  all_goals simp only [map_add,map_smul,h.add_left,h.add_right,h.smul_left,h.smul_right,
    add_zero,smul_zero]

variable [MirrorOK] [CutAPI]

public lemma correction_range (f : Event) (p q) (x y) :
    ∃ v, cut f.k v = f.correction p q x y := by
  rw [Event.correction]
  split
  next d =>
    obtain ⟨v,hv⟩ := tieBlock_range f.tile f.k p q (f.turnRaw (injectPair x))
      (f.turnRaw (injectPair y))
    rw [← hv,Event.turnRaw]
    split
    · use reflectState .wall v
      have h := cut_laws (dyads_size d.1).1
      rw [← h.rowFin.mul_ap,h.mirror,(MirrorOK.state.rowFin _).mul_ap]
    · exact ⟨v,rfl⟩
  · exact ⟨0,map_zero _⟩

variable [RawKit]

public lemma token_range (f : Event) (P p q) (x y) :
    ∃ v, cut f.k v = f.token P p q x y := by
  obtain ⟨v,h⟩ := correction_range f p q x y
  exact ⟨P⁻¹ • v,by rw [MatOp.ap_smul,h,Event.token]⟩

end

section

variable [Request] [Design] [Scene]

public lemma opp_play [Mosaic] [Pace] [Span] {i : HPane} {e : Hy Event}
    (h : Playing i e) : Playing i (opp e) :=
  ⟨h.band,h.tile,h.factor,by simp only [opp_time]; exact h.halo⟩

variable [MirrorOK] [Kit] [RunAPI] {x y : Hy RunField}

public lemma band_reflect [CutAPI] (hx : Conorm x) {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    Ev (band p (reflectRun .wall x) = reflectState .wall (band p x)) := by
  filter_upwards [hp,inject_reflect hx .wall] with _ h g
  rw [band,band,g,← (top_laws h).rowFin.mul_ap,(top_laws h).mirror,
    (MirrorOK.state.rowFin _).mul_ap]

variable [Span] [TieSym] [Stage]

set_option backward.isDefEq.respectTransparency.types false in
public lemma correction_reflect (hx : Conorm x) (hy : Conorm y) (e : Hy Event) (p q : Hy ℝ) :
    Ev ((opp e).correction p q (reflectRun .wall x) (reflectRun .wall y) =
      reflectState .wall (e.correction p q x y)) := by
  filter_upwards [inject_reflect hx .wall,inject_reflect hy .wall] with _ g h
  rw [Event.correction,Event.correction,g,h]
  simp only [opp,Event.turnRaw]
  split
  · by_cases t : e.flip = true <;> simp [t,MirrorOK.state.inv]
  · rw [map_zero]

public lemma token_reflect [RawKit] (hx : Conorm x) (hy : Conorm y)
    (e : Hy Event) (P p q : Hy ℝ) :
    Ev ((opp e).token P p q (reflectRun .wall x) (reflectRun .wall y) =
      reflectState .wall (e.token P p q x y)) := by
  filter_upwards [correction_reflect hx hy e p q] with _ h
  rw [Event.token,Event.token,h,MatOp.ap_smul]

end

end Root

end

/-!
## Global cost of a correction

This file assembles estimates on corrections valid also away from
the source patch, paying for them via core estimates or ray estimates
according to the tile geometry. We use decay away from the source,
both a high frequency gain and separation in time.

We provide `ScoreAPI`.
-/

public section
noncomputable section
section
namespace Root

open Ultra Micro RM Years Action Matrix MeasureTheory
open scoped Real FastInstances FastInstances.Normed

variable [Request] [Design] [Scene]

structure Wax (r : ℕ) (i : HPane) (v : Hy StateField) : Prop where
  motif : Motif r v
  around : Around v i

section
variable [GalaxyAPI]
variable {i : HPane} {u : Hy StateField} {r : ℕ}

lemma Wax.congr (h : Wax r i u) {v : Hy StateField} (g : Ev (u = v)) :
    Wax r i v := ⟨h.motif.congr g, h.around.congr g⟩

variable [RoughAPI]

lemma Wax.zero : Wax r i 0 := ⟨.zero, .zero⟩

lemma Wax.rsmul (h : Wax r i u) {c : Hy ℝ} (hc : c ≲[coarse] 1) :
    Wax r i (c • u) :=
  ⟨by simpa only [one_mul] using h.motif.rsmul hc, h.around.smul_real hc⟩

variable [BrightSky] [ConAPI]

lemma Wax.op (h : Wax r i u) {T : Hy (COp Ix.State Ix.State)}
    (hd : Deep T) (g : Rough .base 1 0 .T .T T) :
    Wax r i (T u) :=
  let g' := g.mono_budget (Budget.base_le coarse)
  ⟨h.motif.rough₁ g', h.around.op hd g'.shift.l2 h.motif.ball⟩

lemma Wax.reflect [MirrorOK] (h : Wax r i u) :
    Wax r i (reflectState .wall u) :=
  ⟨Cast.mirror_motif MirrorOK.state h.motif, h.around.op (MirrorOK.state.deep _)
    ⟨_, .of_forall (MirrorOK.state.mbd _), .rfl⟩ h.motif.ball⟩

lemma ready_inject [Kit] [RunAPI] {x : Hy RunField} (hx : Player i x) :
    Wax 7 i (injectPair x) := by
  have g := rough_injectPair.mono_budget (Budget.base_le coarse)
  constructor
  · simpa only [one_mul] using hx.motif.rough_order (n := 1) (k := 7) g (by norm_num)
  · apply hx.around.op_high (a:=.T) (r:=1) deep_injectPair _ hx.motif.temp
      (by norm_num) (by norm_num)
    simpa using g.shift.omb (s:=1) (t:=0) (by norm_num)

end

section
variable [GalaxyAPI] {t : Hy ℝ} {i : HPane} {x : Hy StateField}

lemma moot_of_halo (hx : Around x i)
    (g : ∀ j : HPane, FarArc (mark j) t → Moot (pane j x))
    (f : ¬ arc (mark i) t ≲ d ^ (-2 : ℝ)) : Moot x := by
  refine moot_of_agree_zero fun _ j _ => ?_
  simp only [sub_zero]
  by_cases e : Halo i j
  · apply g j
    refine ⟨2,by norm_num,?_⟩
    unfold Halo at e
    aprice [f,e,Ev.of_forall (arc_nonneg (mark i) t),
      Ev.of_forall (arc_triangle (mark i) (mark j) t)]
  exact hx j e
end

section
variable [GalaxyAPI] [RoughAPI] [BrightSky] [ConAPI] [MirrorOK]
variable {i : HPane} {v : Hy StateField} {r : ℕ}

lemma Wax.turn (h : Wax r i v) (e : Hy Event) :
    Wax r i (e.turnRaw v) := by
  by_cases n : Ev (e.flip = true)
  · exact h.reflect.congr (n.mono fun t => (ite_eq_left t).symm)
  exact h.congr ((ev_not.mpr n).mono fun t => (ite_eq_right t).symm)

end

omit [Request] [Design] [Scene] in
lemma face [MirrorOK] (e : Event) (x : StateField) :
    e.turnRaw (e.turnRaw x) = x := by
  unfold Event.turnRaw
  split
  · exact MirrorOK.state.inv _ _
  · rfl

lemma oriented_moot [MirrorOK] (e : Hy Event) {u : Hy StateField} (h : Moot (e.turnRaw u)) :
    Moot u := by
  obtain ⟨a,ha,sg⟩ := h
  refine ⟨a, ?_, sg⟩
  filter_upwards [ha] with _ ha
  rw [← face e u]
  unfold Event.turnRaw at *
  split
  · rename_i h; rw [ite_eq_left h] at ha
    simpa only [one_mul] using! (MirrorOK.state.mbd .wall).ap ha
  · rename_i h; rwa [ite_eq_right h] at ha

lemma dyad_band [UIdx] {p} (h : p ∈ dyads) : p ∈ allBands :=
  Finset.mem_insert_of_mem h

variable [Pace] [Span] [Mosaic]

structure Live (i : HPane) (e : Hy Event) (p q : Hy ℝ) : Prop where
  play : Playing i e
  fired : Ev (Fired e p q)

omit [Pace] in
lemma Live.paying [CutAPI] {i : HPane} {e : Hy Event} {p q : Hy ℝ} (h : Live i e p q) :
    Playing i e ∧ Ev (e.tile.Active e.k ∧ e.k ≤ e.tile.G) := by
  refine ⟨h.play,h.fired.mono ?_⟩
  intro _ g
  obtain ⟨a,h1,h2,-⟩ := g.ties
  exact ⟨a,by linarith only [h1,h2,min_le_left p q,le_max_left p q,(dyads_size g.dyads.1).1]⟩

structure Stamp (i : HPane) (e : Hy Event) (p q : Hy ℝ) (u : Hy StateField) : Prop where
  wax : Wax 7 i u
  far (j : HPane) (h : FarArc (mark j) e.center.1) : Moot (pane j (e.turnRaw u))
  quiet (h : ¬ Live i e p q) : Moot u

omit [Pace] [Span] in
lemma event_data {e : Hy Event} (h : Ev (e ∈ events)) :
    Ev (e.k ∈ dyads ∧ e.tile ∈ tiles e.k) :=
  h.mono fun v => (mem_events _).mp v

section

variable [Kit] [Stage] [TieSym] [MirrorOK] [RunAPI] [RoughAPI] [GalaxyAPI] [ConAPI]
  [BrightSky] [GoodSpan] [TieAtomAPI] [CutAPI]

lemma stamp {i : HPane} {x y : Hy RunField}
    (hx : Player i x) (hy : Player i y)
    {e : Hy Event} (he : Ev (e ∈ events)) (p q : Hy ℝ) :
    Stamp i e p q (e.correction p q x y) := by
  by_cases f : Ev (Fired e p q)
  case neg =>
    have z : Ev (0 = e.correction p q x y) :=
      (ev_not.mpr f).mono fun h => (correction_zero h ..).symm
    refine ⟨Wax.zero.congr z,fun j _ => RBall.zero.congr ?_,fun _ => RBall.zero.congr z⟩
    filter_upwards [z] with _ ez
    rw [← ez, Event.turnRaw]
    split
    · rw [map_zero,map_zero]
    · rw [map_zero]
  have d := event_data he
  have st : TieStamp e.tile.center.1 (tieBlock e.tile e.k p q) := by
    apply block_stamp
    filter_upwards [f,d] with _ a b
    exact ⟨(dyads_size b.1).1,(dyads_size a.dyads.2.1).1,(dyads_size a.dyads.2.2).1,b.2⟩
  have tx := (ready_inject hx).turn e
  have ty := (ready_inject hy).turn e
  let u : Hy StateField := tieBlock e.tile e.k p q (e.turnRaw (injectPair x)) (e.turnRaw (injectPair y))
  have vu : Wax 7 i u := ⟨st.motif tx.motif.ball ty.motif.ball _,
    st.around tx.motif.ball ty.motif.ball (.inl tx.around)⟩
  have g (j : HPane) (h : FarArc (mark j) e.center.1) : Moot (pane j u) := by
    simp only [center_time] at h
    exact st.far tx.motif.ball ty.motif.ball h
  have eq : Ev (e.turnRaw u = e.correction p q x y) := by
    filter_upwards [f] with _ a
    rw [Event.correction,ite_eq_left a.dyads]
  have eq' : Ev (u = e.turnRaw (e.correction p q x y)) := by
    filter_upwards [eq] with _ a
    rw [← a,face]
  refine ⟨(vu.turn e).congr eq,fun j h => (g j h).congr (eq'.mono (congrArg _)),fun h => ?_⟩
  apply oriented_moot e
  refine (moot_of_halo vu.around g ?_).congr eq'
  intro t
  exact h ⟨⟨d.left.mono dyad_band,d.right,f.mono Fired.factor,t⟩,f⟩

end

/-! ## Classification of sources -/

open scoped Years.TimePrice

structure CoreLine (i : HPane) (e : Hy Event) : Prop extends Central i e where
  near : ρ(e) * ceiling(i) ≲[faint] N ^ (Bcore + 0.75)
  high : N ^ dFlat ≲[faint] e.k * ρ(e)

structure RayLine (i : HPane) (e : Hy Event) : Prop extends Playing i e where
  casewise : e.k * ρ(e) ≲[faint] N ^ dFlat ∨
    (N ^ Bcore ≲[faint] ρ(e) * ceiling(i) ∧ e.k * ρ(e) ≲[faint] N ^ Cedge)

-- We use a common context of geometric and rate assumptions.

set_option linter.unusedSectionVars false

variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable {i : HPane} {e : Hy Event} {p q : Hy ℝ}

lemma classify (h : Playing i e) (a : Ev (e.tile.Active e.k)) :
    CoreLine i e ∨ RayLine i e := by
  by_cases low : e.k * ρ(e) ≲[faint] N ^ dFlat
  · exact .inr ⟨h,.inl low⟩
  have b := based h (by price [low])
  by_cases c : ρ(e) * ceiling(i) ≲[faint] N ^ (Bcore + 0.75)
  · exact .inl ⟨⟨b,by price [c]⟩,c,by aprice [low]⟩
  right
  refine ⟨h,.inr ?_⟩
  unfold Tile.Active at a
  price [c,h.gear,a,dims h]

lemma RayLine.fine (h : RayLine i e) : Ev (Diag.Fine e) := by
  unfold Diag.Fine
  price [dims h.toPlaying, h.gear, h.casewise]

lemma RayLine.read (h : RayLine i e) (a : Ev (p ∈ allBands ∧ q ∈ allBands)) :
    Diag.Readable i e p q := ⟨h.toPlaying, h.fine, a⟩

lemma Central.ticket (h : Central i e) (d : Ev (p ∈ dyads))
    (low : N ^ dFlat ≲[faint] p * ρ(e)) (high : p ≲[faint] ceiling(i)) :
    Core.Band (house i e) p := by
  have hp := d.mono fun t => (dyads_size t).1
  refine ⟨⟨hp,?_,high⟩,d⟩
  dsimp only [house]
  price [low,h.bound,hp,dims h.toPlaying]

lemma Live.ladder (h : Live i e p q) :
    Ev (e.k ≤ p ∧ e.k ≤ q) ∧ (p ≲ ceiling(i)) ∧ (q ≲ ceiling(i)) := by
  have g : Ev (e.tile.Ties e.k p q) := h.fired.mono Fired.ties
  unfold Tile.Ties at g
  price [g.right,dims h.play,h.play.gear]

variable [Kit] [Stage] [TieSym] [RawKit] [Front.RakeData]
variable {x y : Hy RunField}

local notation "τ(" i "," e ";" p "," q ";" x "," y ")" =>
  Event.token e ceiling(i) p q x y

lemma Central.token {f : Hy Event} (c : Central i e)
    (h : Live i f p q)
    (home : Core.Home (house i e) f)
    (low : N ^ dFlat ≲[faint] f.k * ρ(e))
    (hx : Tested i x) (hy : Tested i y) {gain : Prop}
    (g : gain → Lively i x ∨ Lively i y) :
    Core.Token i (house i e) f.k τ(i,f;p,q;x,y) true gain := by
  have d := h.fired.mono Fired.dyads
  have p0 := dims h.play
  exact .pair home
    (c.ticket d.left low (by aprice [p0,h.ladder]))
    (c.ticket d.right.left (by aprice [low,h.ladder,p0]) (by aprice [h.ladder]))
    (c.ticket d.right.right (by aprice [low,h.ladder,p0]) (by aprice [h.ladder]))
    hx hy g

lemma live_bound [Core.SessionAPI] [Diag.ReadAPI] (h : Live i e p q)
    (n : Ev (e.flip = false)) (hx : Tested i x) (hy : Tested i y) :
    TokenBound e.k τ(i,e;p,q;x,y) := by
  rcases classify h.play h.paying.2.left with c | r
  · have st := (Core.SessionAPI.estimates (c.valid n)).token
      (c.token h (c.own n) c.high hx hy False.elim)
    refine ⟨fun z => ?_, st.slice rfl⟩
    by_cases hz : Ev (z ∈ (house i e).zone)
    · exact (st.point hz).bound
    price [st.outside rfl (ev_not.mpr hz),dims h.play]
  refine Diag.ReadAPI.token (r.read ?_) hx hy
  exact h.fired.mono fun a => ⟨dyad_band a.dyads.2.1, dyad_band a.dyads.2.2⟩

variable [RoughAPI] [BaseAPI] [ExtractionCost] [MirrorOK]

lemma dyad_price (h : Ev (p ∈ dyads)) :
    Ev (1 ≤ p) ∧ (p ≐[coarse] 1) := by
  price [h.mono dyads_size]

private lemma low_point {I : Type} [Fintype I] {u : Hy (CField I)}
    (hu : RBall coarse.Little (full 3) u 1) (z : Hy ESU) :
    ‖toFn u z‖ ≺[coarse] 1 := by
  price [hu.norm,hu.fits.mono fun h => norm_toFn_le h z]

lemma faded (hp : Ev (p ∈ dyads)) {v : Hy StateField} (hv : Moot v)
    (h : Ev (∃ u, cut p u = v)) (z : Hy ESU) :
    fieldMag p v z ≺[coarse] 1 := by
  obtain ⟨hp,ph,_⟩ := dyad_price hp
  have hi : RBall coarse.Little (full 3) v 1 := by
    apply shell_boost ph _ hv
    filter_upwards [hp,h] with _ hs ⟨u,g⟩
    rw [← g]
    intro j hj
    obtain ⟨_,hi,_⟩ := exists_of_ap_ne hj
    exact (cut_laws hs).upper ((cut_laws hs).symm hi)
  refine mag_negl ph (low_point hi z) (low_point ?_ z)
  obtain ⟨a,ha,c⟩ := phase_three
  simpa only [one_mul] using RBd.ap_right (T:=projectPhase.run)
    ⟨a,ha,c.mono (Budget.base_le coarse)⟩ hi

variable [RawBasic]

lemma stiff (he : Ev (e ∈ events)) :
    Ev (FinSupp τ(i,e;p,q;x,y)) := by
  filter_upwards [(dyad_price (event_data he).left).1] with _ hk
  obtain ⟨v,hv⟩ := token_range e ceiling(i) p q x y
  rw [← hv]
  exact (cut_laws hk).finite.ap _

lemma clear_token (he : Ev (e ∈ events)) :
    Ev (Continuous (fieldMag e.k τ(i,e;p,q;x,y))) :=
  ((stiff he).and glass.choose_spec.2).mono fun a => a.2.cont a.1 _

open Front.Tcook

lemma slice_faded {f : Hy (S3 → ℝ)} (hf : Ev (Continuous f))
    (hx : ∀ q : Hy S3, f q ≺[coarse] 1) :
    lpNorm f 2 area3 ≺[coarse] 1 := by
  obtain ⟨q,hq⟩ := ev_exists.mp (.of_forall (int_some area3 fun y => ‖f y‖ ^ 2))
  have hq : Ev (0 ≤ lpNorm f 2 area3 ∧
      lpNorm f 2 area3 ^ 2 ≤ ‖f q‖ ^ 2 * (area3.real Set.univ + 1)) := by
    filter_upwards [hf,hq] with _ h g
    refine ⟨lpNorm_nonneg, ?_⟩
    rw [lp_two_sq h.aestronglyMeasurable]
    rw [Real.norm_of_nonneg (sq_nonneg _)] at g
    exact le_trans (le_abs_self _) g
  simp only [Real.norm_eq_abs] at hq
  price [hq,hx q]

variable [RunAPI] [GalaxyAPI] [ConAPI] [BrightSky] [TieAtomAPI]

lemma faded_token (he : Ev (e ∈ events)) (h : ¬ Live i e p q)
    (hx : Tested i x) (hy : Tested i y) (z : Hy ESU) :
    fieldMag e.k τ(i,e;p,q;x,y) z ≺[coarse] 1 := by
  unfold Event.token
  simp only [mag_real]
  have g := faded (event_data he).left ((stamp hx.toPlayer hy.toPlayer he p q).quiet h)
      (.of_forall (correction_range ..)) z
  price [ceiling_price i,g]

structure Dispatch (e : Hy Event) (u : Hy StateField) : Prop extends TokenBound e.k u where
  remote (z : Hy ESU)
      (hz : Ev (0.000002 * e.tile.R ≤ cdist z e.center))
      (hd : 1 ≺[faint] e.k * cdist z e.center) :
    fieldMag e.k u z ≺[coarse] 1

variable [KitSym] [KernelAPI] [TieKernelAPI] [BandsAPI] [ExtractionBandsAPI]
  [Core.SessionAPI] [Diag.ReadAPI]

lemma north (he : Ev (e ∈ events)) (n : Ev (e.flip = false))
    (p q : Hy ℝ) (hx : Tested i x) (hy : Tested i y) :
    Dispatch e τ(i,e;p,q;x,y) := by
  have hp := dyad_price (event_data he).left
  by_cases h : Live i e p q
  case neg =>
    have g := faded_token he h hx hy
    refine ⟨⟨fun z => ?_,fun t => ?_⟩, fun z _ _ => g z⟩
    · price [g z,hp]
    · have hc := clear_token (i:=i) (x:=x) (y:=y) (p:=p) (q:=q) he
      have b := slice_faded
        (f := fun w => fieldMag e.k τ(i,e;p,q;x,y) (t,w)) (hc.mono fun v =>
        v.comp ((continuous_const (y:=t)).prodMk continuous_id)) fun q => g (t,q)
      price [b,hp]
  refine ⟨live_bound h n hx hy,fun z hz hd => ?_⟩
  obtain ⟨_,_,s⟩ := h.play.site
  have eq : Ev (cdist z e.center = cdist z e.tile.center) :=
    (center n).mono (congrArg _)
  have hz' : Ev (0.000002 * e.tile.R ≤ cdist z e.tile.center) := by
    filter_upwards [hz,eq] with _ a b
    rwa [← b]
  have g := travel (hp.left.and h.play.tile) (s.mono (·.toShape))
    (h.fired.mono Fired.ties) hz' (by aprice [eq,hd])
    (ready_inject hx.toPlayer).motif.ball (ready_inject hy.toPlayer).motif.ball
  have give : Ev (fieldMag e.k τ(i,e;p,q;x,y) z =
      |ceiling(i)⁻¹| * fieldMag e.k
        (tieBlock e.tile e.k p q (injectPair x) (injectPair y)) z) := by
    filter_upwards [h.fired,n] with _ a b
    rw [Event.token, mag_real, Event.correction, ite_eq_left a.dyads]
    simp [Event.turnRaw,b]
  price [g,give,ceiling_price i]

variable [CastAPI]

set_option backward.isDefEq.respectTransparency.types false in
private lemma slice_mirror {f g : S3 → ℝ} (hg : Continuous g) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ C * g (S3.mirror x)) :
    lpNorm f 2 area3 ≤ C * lpNorm g 2 area3 := by
  have mem : MemLp g 2 area3 := memLp_area3 hg
  have m := mem.comp_measurePreserving S3.area_mp_mirror
  rw [← toReal_eLpNorm (f := g), ← eLpNorm_comp_measurePreserving mem.aestronglyMeasurable S3.area_mp_mirror,
    toReal_eLpNorm]
  apply lp_mono_mul hc m
  intro x
  rw [Real.norm_of_nonneg (h x).1]
  exact (h x).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

lemma opp_event (he : Ev (e ∈ events)) : Ev (opp e ∈ events) :=
  he.mono fun h => (mem_events _).mpr ((mem_events e).mp h)

lemma dispatch (he : Ev (e ∈ events)) (p q : Hy ℝ)
    (hx : Tested i x) (hy : Tested i y) :
    Dispatch e τ(i,e;p,q;x,y) := by
  by_cases n : Ev (e.flip = false)
  · exact north he n p q hx hy
  let a : Hy RunField := reflectRun .wall x
  let b : Hy RunField := reflectRun .wall y
  let u : Hy StateField := τ(i,(opp e);p,q;a,b)
  have hn := north (opp_event he) (opp_north n) p q hx.reflect hy.reflect
  have point (z : Hy ESU) : fieldMag e.k u z ≲[faint] e.k ^ 2 := hn.point z
  obtain ⟨C,hC,g⟩ := glass
  have rel := token_reflect hx.motif.conorm hy.motif.conorm e ceiling(i) p q
  have pr : Ev (∀ z, 0 ≤ fieldMag e.k τ(i,e;p,q;x,y) z ∧
      fieldMag e.k τ(i,e;p,q;x,y) z ≤ C * fieldMag e.k u (ESU.mirror z)) := by
    have hs : Ev (FinSupp u) := stiff (opp_event he)
    filter_upwards [g, hs, rel, (dyad_price (event_data he).left).1] with _ hg hs r h z
    have g' := hg.mirror hs _ (zero_le_one.trans h) z
    change u = _ at r
    nth_rw 1 [r] at g'
    rw [MirrorOK.state.inv] at g'
    exact ⟨mag_nonneg (zero_le_one.trans h) _ _,g'⟩
  refine ⟨⟨fun z => ?_,fun t => ?_⟩,fun z hz hd => ?_⟩
  · price [pr.mono fun t => t z, point (ESU.mirror z)]
  · have ex := (clear_token (opp_event he) (x:=a) (y:=b) (i:=i) (p:=p) (q:=q))
    have ch : Ev (lpNorm (fun w => fieldMag e.k τ(i,e;p,q;x,y) (t,w)) 2 area3 ≤
        C * lpNorm (fun w => fieldMag (opp e).k u (t,w)) 2 area3) := by
      filter_upwards [pr, ex] with _ r m
      exact slice_mirror (m.comp ((continuous_const (y:=t)).prodMk continuous_id))
        (zero_le_one.trans hC) fun w => r (t,w)
    have s : lpNorm (fun w => fieldMag (opp e).k u (t,w)) 2 area3 ≲[faint] √e.k := hn.slice t
    have hp : Ev (0 ≤ lpNorm (fun w => fieldMag e.k τ(i,e;p,q;x,y) (t,w)) 2 area3) :=
      .of_forall lpNorm_nonneg
    price [ch,s,hp]
  · have eq : Ev (cdist (ESU.mirror z) (opp e).center = cdist z e.center) := by
      filter_upwards [ev_not.mpr n] with _ a
      have b : e.flip = true := by simpa using a
      have g := turn_dist e z e.center
      rwa [Event.center,opp_turn, show (opp e).tile = e.tile from rfl,
          show ESU.mirror z = e.turn z by simp [Event.turn,b],
          show ESU.mirror (e.turn e.tile.center) = e.turn e.center by
            simp [Event.turn,b, Event.center]]
    have hz' : Ev (0.000002 * ρ(e) ≤ cdist (ESU.mirror z) (opp e).center) := by
      filter_upwards [eq,hz] with _ a h; rwa [a]
    have hd' : 1 ≺[faint] e.k * cdist (ESU.mirror z) (opp e).center := by aprice [hd,eq]
    have g : fieldMag e.k u (ESU.mirror z) ≺[coarse] 1 :=
      hn.remote (ESU.mirror z) hz' hd'
    price [pr.mono fun t => t z, g]

end Root
end

section
namespace Root

open Ultra Micro RM Years Action MeasureTheory Set Front.Tcook
open scoped Real

/-! ## The time integral -/

section
variable [Period]
open RM.Period

lemma arc_set (t R : ℝ) : MeasurableSet {s | arc s t ≤ R} := by
  have h : LipschitzWith 1 (arc · t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using (arc_sub_arc_le x y t).trans (arc_le ..)
  exact measurableSet_le h.continuous.measurable measurable_const

lemma arc_mass (t : ℝ) {R : ℝ} (h : 0 ≤ R) :
    timeVol.real {s | arc s t ≤ R} ≤ 8 * R := by
  let z := {s | arc s t ≤ R}
  have part (a b : ℝ) (w : b - a ≤ len / 2) :
      volume.real (z ∩ Ioc a b) ≤ 4 * R := by
    rcases (z ∩ Ioc a b).eq_empty_or_nonempty with hz | ⟨x,hx,x1,x2⟩
    · rw [hz,measureReal_empty]; positivity
    have s : z ∩ Ioc a b ⊆ Icc (x - 2 * R) (x + 2 * R) := by
      rintro y ⟨hy,y1,y2⟩
      have g := arc_triangle y t x
      rw [arc_comm t x,arc,fold_self (by rw [abs_lt]; constructor <;> linarith)] at g
      have d := abs_le.mp (g.trans (add_le_add hy hx))
      constructor <;> linarith only [d]
    refine le_trans (measureReal_mono s isCompact_Icc.measure_ne_top) ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  rw [timeVol,measureReal_restrict_apply (arc_set ..),
    ← Ioc_union_Ioc_eq_Ioc (show 0 ≤ len / 2 from (half_pos len_pos).le)
      (by linarith only [len_pos] : len / 2 ≤ len),inter_union_distrib_left]
  apply le_trans (measureReal_union_le ..)
  exact (add_le_add (part _ _ (by linarith)) (part _ _ (by linarith))).trans (by linarith)

end

lemma witness_bound {X : Type} [Nonempty X] [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {c : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hc : ∫ x, g x ∂μ < c) (p : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ g x) :
    ∃ x, g x * (∫ y, f y ∂μ) ≤ c * f x := by
  have hpos := (integral_nonneg q).trans_lt hc
  by_contra! h
  have hI := integral_mono (hf.const_mul c) (hg.mul_const _) fun x => (h x).le
  rw [integral_const_mul,integral_mul_const] at hI
  have hx := h (Classical.arbitrary X)
  have hfp : 0 < ∫ y, f y ∂μ := pos_of_mul_pos_right
    ((mul_nonneg hpos.le (p _)).trans_lt hx) (q _)
  exact (mul_lt_mul_of_pos_right hc hfp).not_ge hI

lemma cylinder_witness [Period] [BaseAPI] {f : ESU → ℝ} (hf : Continuous f)
    (t : ℝ) {R : ℝ} (h : 0 < R) :
    ∃ y, (R + (if arc y t ≤ R then 1 else 0)) * lpNorm f 2 cylVol ^ 2 ≤
      (9 + timeVol.real univ) * R * lpNorm (fun q => f (y,q)) 2 area3 ^ 2 := by
  classical
  let z := {y | arc y t ≤ R}
  let g : ℝ → ℝ := z.indicator fun _ => 1
  have hi := lp_sq_int (memLp_cylVol hf)
  have gi : Integrable g timeVol := (integrable_const 1).indicator (arc_set ..)
  have gp y : R ≤ R + g y := by
    unfold g indicator; split <;> simp
  have c : ∫ y, R + g y ∂timeVol < (9 + timeVol.real univ) * R := by
    unfold g z
    rw [integral_add (integrable_const _) gi, integral_indicator (arc_set ..),
      integral_const, setIntegral_const]
    simp only [smul_eq_mul]
    linarith only [h,arc_mass t h.le]
  obtain ⟨y,w⟩ := witness_bound hi.integral_prod_left ((integrable_const _).add gi) c
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun y => h.le.trans (gp y))
  refine ⟨y,?_⟩
  erw [lp_two_sq hf.aestronglyMeasurable,integral_prod _ hi,
    lp_two_sq (hf.comp ((continuous_const (y:=y)).prodMk continuous_id)).aestronglyMeasurable]
  simpa [g,indicator,z] using w

variable [Request] [Design] [Scene] [Pace] [Mosaic]
variable [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [TieSym] [RawKit] [KitSym] [Front.RakeData]
variable [RunAPI] [RoughAPI] [GalaxyAPI] [ConAPI] [BrightSky] [BaseAPI]
  [ExtractionCost] [MirrorOK] [RawBasic] [KernelAPI] [TieAtomAPI]
  [TieKernelAPI] [BandsAPI] [ExtractionBandsAPI] [CastAPI] [Core.SessionAPI] [Diag.ReadAPI]

theorem scoreAPI : ScoreAPI where
  score := by
    intro _ _ i x y hx hy e he p q
    have d := dispatch he p q hx hy
    have s := fun h => faded_token he h hx hy (p:=p) (q:=q)
    refine ⟨d.toTokenBound,?_,d.remote,fun h => s (fun l => h l.paying)⟩
    let f : Hy (ESU → ℝ) := fieldMag e.k (e.token ceiling(i) p q x y)
    change lpNorm f 2 cylVol ≲[faint] _
    have fc : Ev (Continuous f) := clear_token he
    obtain ⟨_,_,site⟩ := exists_site he
    have shape := site.mono fun a => And.intro a.pos (And.intro a.freq a.one)
    obtain ⟨t,w⟩ := ev_exists.mp ((fc.and shape).mono fun a =>
      cylinder_witness a.1 e.center.1 a.2.1)
    simp only [time_size] at w
    have b : lpNorm (fun q => f (t,q)) 2 area3 ≲[faint] √e.k := d.slice t
    by_cases h : Ev (arc t e.center.1 ≤ ρ(e) ∨ ρ(e) = 1)
    · have c : Ev (1 ≤ ρ(e) + (if arc t e.center.1 ≤ ρ(e) then 1 else 0)) := by
        filter_upwards [h,shape.left] with _ a r
        split
        · exact le_add_of_nonneg_left r.le
        · rename_i k; rw [a.resolve_left k,add_zero]
      price [w,b,c,period_cost,shape]
    have small (z : Hy S3) : f (t,z) ≺[coarse] 1 := by
      by_cases l : Live i e p q
      case neg => exact s l (t,z)
      have r : Ev (ρ(e) ≤ cdist (t,z) e.center) := by
        filter_upwards [ev_not.mpr h] with _ a
        exact le_trans (le_of_not_ge (fun z => a (.inl z))) (le_max_left _ _)
      apply d.remote (t,z)
      · price [r,shape]
      price [unit_or_enlarged l.play,h,r,shape]
    have small' := slice_faded (f:=fun z => f (t,z))
      (fc.mono fun u => u.comp ((continuous_const (y:=t)).prodMk continuous_id)) small
    have c : Ev (ρ(e) ≤ ρ(e) + (if arc t e.center.1 ≤ ρ(e) then 1 else 0)) :=
      .of_forall (by intro;split <;> simp)
    price [small',c,w,period_cost,shape]

end Root
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Root.scoreAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
