module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise.ScriGauss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Calibrated curves: realization

Apply the fiberwise scri calculation on the actual external
calibration cylinder for the perturbation regime of Blend.

In particular we verify the inputs to Gauss, including the needed
curvature algebra from negligible equation errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra ZoomCalc
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class Vessel where
  M : Model
  k : ℕ∞ω
  ρ : ℝ
  depth : Depth
  f : Hy Rig
  width : ℝ
  blend : Blend M k ρ depth f
  pad : M.Pad k ρ width
  coast : M.Coast k
  curve_api : CurveAPI
  gauge_api : Cartan.GaugeAPI

namespace Vessel
open SmoothBranching.Extensions Ultra.Extensions

abbrev ship [CoastAPI] [CurveAPI] [Cartan.GaugeAPI]
    {m n u z} {g : Hy Rig} {w} (b : Blend m n u z g) (p : m.Pad n u w) : Vessel :=
  ⟨m, n, u, z, g, w, b, p, CoastAPI.coast b.valid, inferInstance, inferInstance⟩

variable [Vessel]

/-! ### The arena and scale -/

scoped instance zoom : Zoom where
  eps := (max 2 depth.R)⁻¹
  pos := by intro; positivity
  tiny := by
    rintro ⟨C, hC, h⟩
    apply depth.gap.strict
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, depth.positive] with _ h pos
    rw [abs_one, mul_one, abs_of_pos pos]
    refine (le_max_right 2 _).trans ?_
    have hp : 0 < max 2 depth.R := by positivity
    rw [abs_inv, abs_of_pos hp, abs_one, ← div_eq_mul_inv] at h
    simpa using (le_div_iff₀ hp).mp h

theorem zoom_big [UIdx] : Zoom.big = max 2 depth.R := inv_inv _

theorem wide_eq : wide = depth.large := by
  apply Budget.ext
  intro y
  simp only [wide, Budget.poly, zoom_big, Depth.large, max_self, ← max_assoc]

theorem cheap_wide : depth.cheap ≤ wide := by
  suffices depth.cheap ≤ Budget.subpow 0 Zoom.big from this.trans (Budget.subpow_le_poly ..)
  refine (Zoom.huge.le_subpow_iff (Budget.poly_powers ..)).mpr ?_
  have h : depth.R ≲ Zoom.big := .of_le (depth.positive.mono fun e => e.le)
    (.of_forall (by intro; rw [zoom_big]; exact le_max_right ..))
  exact fun g => depth.gap ((Budget.of_bound _ h).trans g)

omit [Vessel] in
theorem near_shift {G : Type*} [NormedAddCommGroup G]
    {a : G} {x y : Hy G} (hx : Near (𝓝 a) x) (e : ‖y - x‖ ≺ 1) : Near (𝓝 a) y := by
  apply hx.trans_dist
  exact near_zero_iff.mpr (by simpa only [dist_eq_norm_sub, norm_sub_rev] using e)

scoped instance arena : Arena where
  ok := M.Arc width
  opened h e :=
    let ⟨p,hp,hn⟩ := Model.arc_iff.mp h
    Model.arc_iff.mpr ⟨p, hp, near_shift hn e⟩

omit [Vessel] in
theorem near_between {a b : ℝ} {x y z : Hy ℝ}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (hz : Ev (z ∈ Icc x y)) :
    ∃ c ∈ Icc a b, Near (𝓝 c) z := by
  obtain ⟨l,hl⟩ := exists_lt a
  obtain ⟨u,hu⟩ := exists_gt b
  have hz' : Ev (z ∈ Icc l u) := by
    filter_upwards [hx.ev (lt_mem_nhds hl), hy.ev (gt_mem_nhds hu), hz] with _ x y z
    exact ⟨x.le.trans z.1, z.2.trans y.le⟩
  obtain ⟨c,_,hn⟩ := isCompact_Icc.exists_near hz'
  exact ⟨c, ⟨hx.le hn (hz.mono fun e => e.1), hn.le hy (hz.mono fun e => e.2)⟩, hn⟩

scoped instance cylinder : Cylinder where
  ordinary c :=
    let ⟨p,hp,hn⟩ := Model.arc_iff.mp c.ok
    ⟨p, hn, hp.1⟩
  along c t ht := by
    obtain ⟨p,hp,hn⟩ := Model.arc_iff.mp c.ok
    obtain ⟨b,hb,bt⟩ := near_between ((hn.apply 0).min (.const 1))
      ((hn.apply 0).max (.const 1)) ht
    exact Model.arc_iff.mpr ⟨_, coast.arcs_seg pad.pos hp hb,
      (bt.prodMk (hn.map continuous_sp.continuousAt)).map (txCLE 3).continuous.continuousAt⟩

theorem full (h : M.quiet = true) : Full := by
  intro y a hn ha
  have p := coast.face_edge ha
  rw [(coast.edge_zero ha).mpr h] at p
  exact Model.arc_iff.mpr ⟨_, M.face_subset pad.pos p,
    ((Near.const 0).prodMk hn).map (txCLE 3).continuous.continuousAt⟩

/-! ### Fields and costs -/

abbrev lace : Hy Lace := f.cal M.sl

theorem curve (c : Spot) : CurveGood M k ρ depth f c.p :=
  @CurveAPI.curve curve_api _ _ _ _ _ _ _ blend pad c.ok

def site (c : Spot) : OpenPoint := lace.pos c.p

theorem room (c : Spot) : Ev (site c ∈ M.Room ρ) :=
  (curve c).mem.mono fun h => interior_subset h

theorem regular (c : Spot) : Ev (f.Regular k (site c)) :=
  (blend.regular _ (room c)).mono fun h => h.self_of_nhds

theorem low : ((11 : ℕ) : ℕ∞ω) ≤ k :=
  le_trans (by decide : ((11 : ℕ) : ℕ∞ω) ≤ 32) blend.low

theorem nonzero : k ≠ 0 :=
  (lt_of_lt_of_le (by decide : 0 < ((11 : ℕ) : ℕ∞ω)) low).ne'

theorem jet_affords {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Hy (V 4 → G)} {p : OpenPoint}
    (h : depth.Affords k g p) : JetAt wide 11 1 g p :=
  ⟨h.cd.mono fun h => h.of_le low, (h.bound 11 low).mono cheap_wide⟩

theorem jet_state (c : Spot) : JetAt wide 11 1 lace.state c.p :=
  jet_affords (curve c).cost

theorem jet_pos (c : Spot) : JetAt wide 11 1 lace.pos c.p := (jet_state c).fst

theorem jet_raw (c : Spot) : JetAt wide 11 1 f.raw (site c) :=
  jet_affords (blend.raw _ (room c))

theorem jet_I (c : Spot) : JetAt wide 11 1 f.I (site c) :=
  (jet_raw c).fst.map CEFE.Tcr.vecCL

theorem jet_A (c : Spot) : JetAt wide 11 1 f.A (site c) :=
  .pi fun i => ((jet_raw c).snd.fst.apply i).map CEFE.TAlg.matCL

scoped instance link : Link where
  conn := lace.A f
  jet c := by
    refine .pi fun i =>
      JetAt.sum (s := Finset.univ) (f := fun j p => pd i lace.pos p j • f.A (lace.pos p) j) ?_
    intro j _
    have h := (jet_pos c).comp_left ((jet_A c).apply j) (.const _)
    simpa only [mul_one] using (((jet_pos c).pd i).apply j).smul
      (h.of_le (.of_forall (by intro; decide))) (.const _)
  skew i c := (regular c).mono fun h => Cartan.skew_pullback h.good_A.sk i

/-! ### Near-reference nondegeneracy -/

noncomputable def anchor (c : Spot) := (Model.arc_iff.mp c.ok).choose

theorem anchor_mem (c : Spot) : anchor c ∈ M.Arcs width :=
  (Model.arc_iff.mp c.ok).choose_spec.1

theorem near_anchor (c : Spot) : Near (𝓝 (anchor c)) c.p :=
  (Model.arc_iff.mp c.ok).choose_spec.2

theorem margin (c : Spot) : M.Margin k (anchor c) := pad.margin (anchor_mem c)

theorem base (c : Spot) : M.f.Regular k (M.line.pos (anchor c)) :=
  (margin c).field.toRegular

theorem near_state (c : Spot) : Near (𝓝 (M.line.state (anchor c))) (lace.state c.p) :=
  near_shift ((near_anchor c).map (margin c).cd.continuousAt) (curve c).near

theorem near_site (c : Spot) : Near (𝓝 (M.line.pos (anchor c))) (site c) :=
  (near_state c).fst

theorem near_lam (c : Spot) : Near (𝓝 (M.line.lam (anchor c))) (lace.lam c.p) :=
  (near_state c).snd.fst

theorem near_I (c : Spot) : Near (𝓝 (M.line.I M.f (anchor c))) (lace.I f c.p) :=
  near_shift ((near_site c).map (base c).cd_I.continuousAt) (blend.near_I _ (room c))

theorem near_B (c : Spot) : Near (𝓝 (M.f.B (M.line.pos (anchor c)))) (f.B (site c)) :=
  near_shift ((near_site c).map (base c).cd_B.continuousAt) (blend.near_B _ (room c))

theorem near_disc (c : Spot) :
    ∃ d : ℝ, d ≠ 0 ∧ Near (𝓝 d) (lace.I f c.p ⬝ᵥ lace.I f c.p) :=
  ⟨_, dotProduct_self_eq_zero.not.mpr ((margin c).i_ne blend.valid.low_one),
    (near_I c).map (continuousAt_id.dotProduct continuousAt_id)⟩

theorem nz_of_near {a : K} {u : Hy ℝ} (h : Reads a u)
    {d : ℝ} (hn : Near (𝓝 d) u) (hd : d ≠ 0) : a ≠ 0 :=
  fun e => hd (hn.unique (near_zero_iff.mpr (Budget.StrictBound.strict (h.flat_iff.mpr e))))

/-! ### Fundamental fields -/

def pos := inkV lace.pos
def lam := ink lace.lam
def ray := lam • (χ : Vec 6)
def im := inkV (lace.I f)
def vel := inkV lace.vel
def guide := (im ⬝ᵥ im)⁻¹ • (τ *ᵥ im)

theorem rpos : RW 11 lace.pos pos := .ink_of jet_pos

theorem rlam : Realizes 11 lace.lam lam :=
  Allows.ink fun c => (jet_state c).snd.fst

theorem nz_lam (c : Spot) : lam c ≠ 0 :=
  nz_of_near (rlam.reads c) (near_lam c) (margin c).lam.ne'

theorem rray : RW 11 lace.ξ ray := RW.χ.smul rlam

theorem rim : RW 11 (lace.I f) im :=
  .ink_of fun c => (jet_pos c).comp_left (jet_I c) (.const _)

theorem rvel : RW 11 lace.vel vel := .ink_of fun c => (jet_state c).snd.snd

theorem nz_disc (c : Spot) : (im ⬝ᵥ im) c ≠ 0 :=
  let ⟨_, hd, hn⟩ := near_disc c
  nz_of_near ((rim.dot rim).reads c) hn hd

theorem rdisc :
    Realizes 11 (fun p => (lace.I f p ⬝ᵥ lace.I f p)⁻¹) ((im ⬝ᵥ im)⁻¹) where
  reads c := ((rim.dot rim).reads c).inv (nz_disc c)
  allows c :=
    let ⟨_, hd, hn⟩ := near_disc c
    ((rim.dot rim).allows c).comp_left (.of_near (contDiffAt_inv _ hd) hn) (.const _)

theorem rguide : RW 11
    (fun p => (lace.I f p ⬝ᵥ lace.I f p)⁻¹ • (Cartan.tau *ᵥ lace.I f p)) guide :=
  (RM.τ.mv rim).smul rdisc

theorem gi : ip guide im = 1 := by
  rw [guide, ip_comm, ip_smul_right, ip_τ]
  exact funext fun c => inv_mul_cancel₀ (nz_disc c)

theorem rproj (n : ℕ) (i j : Fin 3) :
    Realizes n (fun p => screen (sp p) i j) (proj i j) := by
  simp only [screen, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, proj, δ]
  split
  · exact Realizes.one.sub ((rθ n i).mul (rθ n j))
  · exact Realizes.zero.sub ((rθ n i).mul (rθ n j))

/-! ### Curve identities -/

theorem ray_split : ray = im + s • vel := by
  apply snap_ext
  intro c
  rw [← (rray.reads c).flat_norm_sub_iff ((rim.add (rvel.smul (rs 11))).reads c)]
  obtain ⟨ε, h, ht⟩ := (curve c).traces
  rw [← wide_eq] at h
  exact fun g => h (g.trans (.of_le (.of_forall (norm_nonneg _)) (ht.mono fun a => a.ξ)))

theorem dray : D 0 ray = vel :=
  (rray.D 0).eq rvel fun c => (curve c).traces.choose_spec.2.mono fun a => a.dξ

theorem vv : ip vel vel = 0 :=
  (rvel.ip rvel).eq (Realizes.zero (n := 0))
    fun c => (curve c).traces.choose_spec.2.mono fun a => a.null

theorem top_vel : vel 0 = 0 := by
  rw [← ip_χ vel]
  exact (RW.χ.ip rvel).eq (Realizes.zero (n := 0))
    fun c => (curve c).traces.choose_spec.2.mono fun a => a.orthogonal

theorem top_ray : ray 0 = 0 := by simp [ray, χ_eq]

theorem top_im : im 0 = 0 := by
  simpa only [ray_split, Pi.add_apply, Pi.smul_apply, top_vel, smul_zero, add_zero] using top_ray

theorem vx : ip vel ray = 0 := by
  rw [ip_comm, ray, ip_smul_left, ip_χ, top_vel, mul_zero]

theorem xx : ip ray ray = 0 := by
  change ip (lam • χ) ray = 0
  rw [ip_smul_left, ip_χ, top_ray, mul_zero]

theorem rE (i : Fin 3) : RW 10 (fun p => lace.E f p i) (D i.succ vel) := rvel.D _

omit [Vessel] in
theorem radial_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : V 4 → G} {p : V 4} (h : ∀ r, 0 < r → g (stretch r p) = g p) :
    fderiv ℝ g p (tx 0 (sp p)) = 0 := by
  by_cases hd : DifferentiableAt ℝ g p
  · have hg : HasFDerivAt g (fderiv ℝ g p) (stretch 1 p) := by
      simpa [stretch] using hd.hasFDerivAt
    have hs : HasDerivAt (fun r => stretch r p) (tx 0 (sp p)) 1 :=
      (hasDerivAt_const _ _).tx (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (sp p))
    exact (hg.comp_hasDerivAt 1 hs).unique
      ((hasDerivAt_const 1 (g p)).congr_of_eventuallyEq
        ((lt_mem_nhds zero_lt_one).mono fun r hr => h r hr))
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

omit [Vessel] in
open Cartan in
theorem radial_real (g : Rig) (l : Sleeve) (p : V 4) :
    ∑ i, sp p i • (g.cal l).E g p i = 0 := by
  let a := g.cal l
  let w := tx 0 (sp p)
  have ha : evalOne (a.A g p) w = 0 := by
    rw [Lace.A, evalOne_pullback, jacmat_mulVec,
      radial_deriv (fun r h => g.pos_stretch l h p), evalOne_zero]
  have hv := radial_deriv (fun r h => g.vel_stretch l h p)
  have h : evalOne (Cartan.D (a.A g) a.vel p) w = 0 := by
    calc
      _ = fderiv ℝ a.vel p w + evalOne (a.A g p) w *ᵥ a.vel p := by
        rw [fderiv_apply_eq_sum_pd, evalOne_mulVec]
        simp only [evalOne, Cartan.D, smul_add, Finset.sum_add_distrib]
      _ = 0 := by rw [ha, hv, Matrix.zero_mulVec, zero_add]
  unfold w at h
  rw [evalOne, Fin.sum_univ_succ, tx_zero, zero_smul, zero_add] at h
  exact h

theorem radial : ∑ i : Fin 3, x i • D i.succ vel = 0 :=
  (RW.sum fun i => (rE i).smul (rx 10 i)).eq (RW.zero (n := 0))
    (fun _ => .of_forall (radial_real ..))

theorem hits (c : Spot)
    (h : Ev (0 < c.p 0 ∧ |M.sl.ret (c.p 0) - M.sl.early| < ρ)) :
    Ev (M.sl.Hits f c.p) := by
  let := curve_api
  filter_upwards [CurveAPI.lit blend, c.nz, h] with _ lit hn ht
  exact (CurveAPI.hits (lit _ hn ht.1 ht.2) blend.low).self_of_nhds

theorem hits_start (c : Spot) : Ev (M.sl.Hits f (start c).p) :=
  hits (start c) (.of_forall (by
    intro
    change 0 < (1 : ℝ) ∧ |M.sl.ret 1 - M.sl.early| < ρ
    rw [Sleeve.ret_one, sub_self, abs_zero]
    exact ⟨zero_lt_one, blend.pos⟩))

theorem early (i j : Fin 3) (c : Spot) :
    ip (r • D i.succ vel) (r • D j.succ vel) (start c) = proj i j (start c) := by
  apply ((((rE i).smul (rr 10)).ip ((rE j).smul (rr 10))).reads (start c)).eq
    ((rproj 0 i j).reads (start c))
  filter_upwards [hits_start c, (start c).nz] with _ h hn
  rw [Cartan.pair_smul_left, Cartan.pair_smul_right, h.ee, ← mul_assoc, ← sq,
    mul_div_cancel₀ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hn))]

/-! ### Using the equation errors -/

def twoProj (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (i j : Fin 4) : CEFE.Two G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => u.get i j
    map_add' := by
      intro u v
      fin_cases i <;> fin_cases j
      all_goals first | rfl | exact (add_zero _).symm | exact neg_add _ _
    map_smul' := by
      intro t u
      fin_cases i <;> fin_cases j
      all_goals first | rfl | exact (smul_zero t).symm | exact (smul_neg t _).symm }

def err (c : Spot) : Hy CEFE.Res := CEFE.unsplitAt f.raw (site c) 0

theorem err_zero (c : Spot) : Flat ‖err c‖ := by
  have h := blend.defect _ (room c)
  rw [← wide_eq] at h
  exact fun g => h (g.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))))

theorem err_map (c : Spot) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : CEFE.Res →L[ℝ] G) : Flat ‖H (err c)‖ := by
  intro g
  refine err_zero c (g.trans (wide.of_bound (.of_at ‖H‖ ?_)))
  refine .of_forall ?_
  intro
  rw [abs_norm, abs_norm]
  exact H.le_opNorm _

theorem rdp (c : Spot) (i : Fin 4) :
    Reads (snap c (dv i pos)) (pd i lace.pos c.p) :=
  (rpos.dv i).reads c

theorem cd_pos (c : Spot) : Ev (ContDiffAt ℝ 2 lace.pos c.p) :=
  (jet_pos c).cd.mono fun h => h.of_le (by decide)

theorem error_I (c : Spot) (j : Fin 4) :
    Reads (0 : Tr K) (Cartan.D f.A f.I (site c) j) := by
  have h : Reads (0 : Tr K) (((err c).E j).vec) :=
    reads_zero_iff_flat_norm.mpr (err_map c
      (CEFE.Tcr.vecCL.comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ..))))
  exact h.congr ((regular c).mono fun g =>
    CEFE.E_vec (g.cd_raw.differentiableAt nonzero) 0 j)

theorem di (i : Fin 4) : D i im = 0 := by
  apply snap_ext
  intro c
  have h : Reads (0 : Tr K)
      (∑ j, pd i lace.pos c.p j • Cartan.D f.A f.I (site c) j) := by
    simpa only [smul_zero, Finset.sum_const_zero] using Reads.sum (s := Finset.univ)
      (fun j _ => ((rdp c i).apply j).smul (error_I c j))
  apply ((rim.D i).reads c).eq h
  filter_upwards [cd_pos c, regular c] with _ a b
  exact Cartan.D_pullback (A := f.A) (a.differentiableAt (by decide))
    (b.cd_I.differentiableAt nonzero) i

abbrev EndK (n : ℕ) := Matrix (Fin n) (Fin n) K

def slotR (c : Spot) (l t : Fin 4) : Hy CEFE.LorAlg :=
  (f.raw (site c)).r.get l t

def slotJ (c : Spot) (l t : Fin 4) : Hy (Mat 6 6) :=
  (CEFE.insertJ (f.raw (site c)).I (slotR c l t)).mat

theorem jet_r (c : Spot) :
    JetAt wide 11 1 (fun q => (f.raw q).r) (site c) := (jet_raw c).snd.snd

theorem jet_r_slot (c : Spot) (l t : Fin 4) :
    JetAt wide 11 1 (fun q => (f.raw q).r.get l t) (site c) :=
  (jet_r c).map (twoProj CEFE.LorAlg l t)

theorem jet_r_mat (c : Spot) (l t : Fin 4) :
    JetAt wide 11 1 (fun q => ((f.raw q).r.get l t).mat) (site c) :=
  (jet_r_slot c l t).map CEFE.LorAlg.matCL

theorem read_R (c : Spot) (l t : Fin 4) :
    ∃ a : EndK 4, Reads a (slotR c l t).mat :=
  Moderate.exists_norm_value (jet_r_mat c l t).val

theorem read_F (c : Spot) (l t : Fin 4) :
    ∃ a : EndK 6, Reads a (Cartan.F f.A (site c) l t) :=
  Moderate.exists_norm_value (jet_F (jet_A c) l t).val

theorem read_J (c : Spot) (l t : Fin 4) {a : EndK 6} (h : Reads a (Cartan.F f.A (site c) l t)) :
    Reads a (slotJ c l t) := by
  apply h.of_flat_norm
  refine (err_map c (CEFE.TAlg.matCL.comp ((twoProj _ l t).comp
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))))).congr ?_
  filter_upwards [regular c] with _ g
  rw [norm_sub_rev]
  exact congrArg _ (CEFE.F_mat (g.cd_raw.differentiableAt nonzero) 0 l t)

/-- Curvature lowers the filtration: kills χ, maps χ⊥ to χ. -/
structure Drops (a : EndK 6) : Prop where
  kill : a *ᵥ χ = 0
  lower (u : Tr K) (h : u 0 = 0) : a *ᵥ u = ((a *ᵥ u) 1) • χ

theorem drops_smul {a : EndK 6} (ha : Drops a) (x : K) : Drops (x • a) where
  kill := by rw [Matrix.smul_mulVec, ha.kill, smul_zero]
  lower u h := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_smul, ← ha.lower u h]

theorem drops_sum {ι : Type*} {s : Finset ι} {a : ι → EndK 6} (h : ∀ i, Drops (a i)) :
    Drops (∑ i ∈ s, a i) where
  kill := by rw [Matrix.sum_mulVec]; exact Finset.sum_eq_zero fun i _ => (h i).kill
  lower u e := by
    rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => (h i).lower u e)

theorem drops_of {a : EndK 6} (kill : a *ᵥ χ = 0)
    (first : ∀ j : Fin 4, a 0 j.succ.succ = 0)
    (mid : ∀ i j : Fin 4, a i.succ.succ j.succ.succ = 0) :
    Drops a := by
  refine ⟨kill, fun u e => ?_⟩
  have col (i : Fin 6) : a i 1 = 0 := by
    have h : a i ⬝ᵥ χ = 0 := congrFun kill i
    simpa [χ_eq] using h
  have zero (i : Fin 6) (h : ∀ j : Fin 4, a i j.succ.succ = 0) : (a *ᵥ u) i = 0 := by
    change ∑ j, a i j * u j = 0
    apply Finset.sum_eq_zero
    refine Fin.cases ?_ (Fin.cases ?_ ?_)
    · intro; rw [e, mul_zero]
    · intro; rw [show Fin.succ 0 = (1 : Fin 6) from rfl, col, zero_mul]
    · intro j _; rw [h, zero_mul]
  rw [χ_eq]
  change _ = _ • Pi.single (Fin.succ 0) 1
  refine funext (Fin.cases ?_ (Fin.cases ?_ ?_))
  · simp [zero 0 first]
  · simp
  · intro i
    simp only [Pi.smul_apply, Pi.single_apply, Fin.succ_inj, Fin.succ_ne_zero, ite_false,
      smul_zero]
    exact zero _ (mid i)

omit [Vessel] in
theorem insert_first (y : CEFE.Tcr) (b : CEFE.LorAlg) (i : Fin 4) :
    (CEFE.insertJ y b).mat 0 i.succ.succ = 0 := by
  fin_cases i <;> first | rfl | exact neg_zero

omit [Vessel] in
theorem insert_mid (y : CEFE.Tcr) (b : CEFE.LorAlg) (i j : Fin 4) :
    (CEFE.insertJ y b).mat i.succ.succ j.succ.succ = y.vec 0 * b.mat i j := by
  change (y.vec 0 • b).mat i j = _
  rw [CEFE.LorAlg.mat_smul]; rfl

theorem drops_J (c : Spot) (l t : Fin 4) {a : EndK 6} (h : Reads a (slotJ c l t)) :
    Drops a := by
  apply drops_of
  · exact (h.mulVec Reads.fiber_χ).eq Reads.zero (.of_forall (CEFE.insertJ_mulVec_X ..))
  · intro j
    exact (h.entry ..).eq Reads.zero (.of_forall (insert_first ..))
  · intro i j
    obtain ⟨b,hb⟩ := read_R c l t
    have hi := (rim 0).reads c
    rw [top_im, Pi.zero_apply] at hi
    rw [← zero_mul (b i j)]
    exact (h.entry ..).eq (hi.mul (hb.entry i j)) (.of_forall (insert_mid ..))

/-! ### Pulled curvature -/

theorem read_pulled (c : Spot) (m n : Fin 4) :
    Reads (snapM c (Ωform m n)) (∑ l, ∑ t,
      (pd m lace.pos c.p l * pd n lace.pos c.p t) • Cartan.F f.A (site c) l t) := by
  apply ((curvature_RM m n).reads c).congr
  let := gauge_api
  filter_upwards [regular c, cd_pos c] with _ h g
  exact Cartan.GaugeAPI.F_pullback (h.cd_A.differentiableAt nonzero) g m n

theorem read_field (c : Spot) (i : Fin 3) :
    Reads (snapM c (Ωform 0 i.succ)) (lace.field f c.p i) :=
  read_pulled c 0 i.succ

theorem drops_Ω (c : Spot) (m n : Fin 4) : Drops (snapM c (Ωform m n)) := by
  choose b hb using fun l t => read_F c l t
  have e : snapM c (Ωform m n) =
      ∑ l, ∑ t, ((snap c (dv m pos)) l * (snap c (dv n pos)) t) • b l t :=
    (read_pulled c m n).uniq (Reads.sum fun l _ => Reads.sum fun t _ =>
      (((rdp c m).apply l).mul ((rdp c n).apply t)).smul (hb l t))
  rw [e]
  exact drops_sum fun l => drops_sum fun t =>
    drops_smul (drops_J _ _ _ (read_J _ _ _ (hb l t))) _

theorem kill (m n : Fin 4) : Ωform m n *ᵥ ray = 0 := by
  apply snap_ext
  intro c
  rw [ray, snap_mv, snap_smul, snap_χ, Matrix.mulVec_smul, (drops_Ω c m n).kill, smul_zero,
    map_zero]

theorem lower (m n : Fin 4) (u : Vec 6) (h : ip u ray = 0) :
    ∃ a : R, Ωform m n *ᵥ u = a • ray := by
  rw [ip_comm, ray, ip_smul_left, ip_χ] at h
  refine ⟨fun c => (snapM c (Ωform m n) *ᵥ snap c u) 1 / lam c, snap_ext fun c => ?_⟩
  rw [ray, snap_mv, snap_smul, snap_smul, snap_χ, smul_smul, div_mul_cancel₀ _ (nz_lam c)]
  exact (drops_Ω c m n).lower _ ((mul_eq_zero.mp (congrFun h c)).resolve_left (nz_lam c))

scoped instance stage : Stage where
  I := im
  V₀ := vel
  ξ := ray
  w := guide
  liveI := rim.live.mono (by decide)
  liveV := rvel.live.mono (by decide)
  liveξ := rray.live.mono (by decide)
  livew := rguide.live.mono (by decide)
  xi := ray_split
  di := di
  dxi := dray
  vv := vv
  vx := vx
  xx := xx
  wi := gi
  kill := kill
  lower := lower
  radial := radial
  early := early

/-! ### Frame fields -/

open Dawn Stage

variable (i j : Fin 3)

theorem realizes_E : RW 9 (fun p => lace.E f p i) (E i) :=
  (rE i).mono (by decide)

theorem realizes_I : RW 9 (lace.I f) I := rim.mono (by decide)
theorem realizes_V : RW 9 lace.vel V₀ := rvel.mono (by decide)
theorem realizes_ξ : RW 9 lace.ξ ξ := rray.mono (by decide)

theorem realizes_J : RW 9 (fun p => lace.J f p i j) (J i j) := by
  rw [J_eq]
  exact ((((rE j).D i.succ).smul ((rr 9).pow 2)).add
    ((realizes_E j).smul (rx 9 i))).add ((realizes_E i).smul (rx 9 j))

theorem realizes_N : RW 9 (lace.N f) N := by
  unfold Lace.N
  simp only [one_div]
  exact (RW.sum fun i => realizes_J i i).smul Realizes.half.neg

theorem realizes_TF : RW 9 (fun p => lace.TF f p i j) (TF i j) :=
  (realizes_J i j).add (realizes_N.smul (rproj 9 i j))

def wire : RawV 6 := fun p =>
  (lace.I f p ⬝ᵥ lace.I f p)⁻¹ • (Cartan.tau *ᵥ lace.I f p)

def stray : RawV 6 := fun p =>
  wire p - Cartan.pair (wire p) (lace.vel p) • (lace.N f p - lace.vel p)
    - Cartan.pair (wire p) (lace.N f p) • lace.vel p
    - rad (sp p) ^ 2 • ∑ i, Cartan.pair (wire p) (lace.E f p i) • lace.E f p i

theorem realizes_w : RW 9 wire w := rguide.mono (by decide)

theorem realizes_z : RW 9 stray z := by
  rw [z_eq]
  exact ((realizes_w.sub ((realizes_N.sub realizes_V).smul
    (realizes_w.ip realizes_V))).sub (realizes_V.smul (realizes_w.ip realizes_N))).sub
      ((RW.sum fun i => (realizes_E i).smul (realizes_w.ip (realizes_E i))).smul ((rr 9).pow 2))

theorem realizes_L : RW 9 (lace.L f) L := by
  change RW 9 (fun p => stray p - (Cartan.pair (stray p) (stray p) / 2) • lace.I f p) L
  simp only [div_eq_inv_mul]
  exact realizes_z.sub (realizes_I.smul (Realizes.half.mul (realizes_z.ip realizes_z)))

theorem realizes_P : RM 9 (lace.P f) (Matrix.of P) :=
  fun i j => realizes_N.ip (realizes_TF i j)

theorem realizes_Q : RM 9 (lace.Q f) (Matrix.of Q) :=
  fun i j => realizes_L.ip (realizes_TF i j)

theorem matrix_d_read {H : RawM 3 3} {a : Fin 3 → Fin 3 → R}
    (h : RM 9 H (Matrix.of a)) (c : Spot) :
    Reads (d 0 (a i j) c) (pd 0 H c.p i j) := by
  have row (i) : RW 9 (fun p => H p i) (a i) := h i
  have jet : JetAt wide 9 1 (fun p i => H p i) c.p :=
    .pi fun i => (row i).jet c
  apply ((((row i).dv 0) j).reads c).congr
  filter_upwards [jet.cd] with _ h
  exact congrFun (pd_apply (h.differentiableAt (by decide)) i) j

/-! ### Tip soldering -/

theorem moderate_near {G : Type*} [NormedAddCommGroup G] {y : G} {a : Hy G}
    (h : Near (𝓝 y) a) : Moderate ‖a‖ :=
  let ⟨C,hC,b⟩ := h.bounded
  wide.of_bound ⟨C,hC,b.mono fun e => by simpa using e.le⟩

theorem solder_inv (c : Spot) :
    ∃ a : EndK 4, Reads a ((Cartan.coframe (f.B (site c)))⁻¹) :=
  Moderate.exists_norm_value (moderate_near ((near_B c).map
    ((Cartan.cd_coframe (k := 1) contDiffAt_id).continuousAt.matrix_inv
      (base c).det_coframe_B)))

theorem tip_Aχ {c : Spot} (hc : AtZero c) :
    d i.succ lam c • χ + lam c • (snapM c (Aform i.succ) *ᵥ χ) = 0 := by
  have h : snap c (Fiberwise.D i.succ (lam • (χ : Vec 6))) = 0 := by
    change snap c (Fiberwise.D i.succ ξ) = 0
    rw [Dawn.dξ, snap_smul, hc.s_zero, zero_smul]
  rwa [D_smul _ (rlam.live.mono (by decide)) LV.χ, D_def, dv_χ, zero_add, map_add,
      snap_smul, snap_smul, snap_mv, snap_χ] at h

theorem tip_mid {c : Spot} (hc : AtZero c) :
    mid (snapM c (Aform i.succ) *ᵥ χ) = 0 := by
  have h := congrArg mid (tip_Aχ i hc)
  rw [map_add, map_smul, midχ, smul_zero, zero_add, map_smul, map_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (nz_lam c)

theorem tip_dpos {c : Spot} (hc : AtZero c) : snap c (dv i.succ pos) = 0 := by
  obtain ⟨a, ha⟩ := solder_inv c
  rw [← Matrix.mulVec_zero a, ← tip_mid i hc]
  apply (rdp c i.succ).eq (ha.mulVec (reads_mid
    (((form_RM i.succ).reads c).mulVec Reads.fiber_χ)))
  filter_upwards [regular c] with _ h
  change _ = _ *ᵥ Cartan.middle
    (Cartan.evalOne (f.A (site c)) (pd i.succ lace.pos c.p) *ᵥ Cartan.X)
  rw [← Cartan.evalOne_e, ← Cartan.coframe_mulVec,
    ← h.coframe_B, inv_mulVec_mulVec₀ h.det_coframe_B]

theorem tip_flat {c : Spot} (hc : AtZero c) : snapM c (Aform i.succ) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → EndK 6, Reads a (f.A (site c)) :=
    Moderate.exists_norm_value (jet_A c).val
  have h := Reads.sum (s := Finset.univ)
    (fun j _ => ((rdp c i.succ).apply j).smul (ha.apply j))
  simpa only [tip_dpos _ hc, Pi.zero_apply, zero_smul, Finset.sum_const_zero] using
    ((form_RM i.succ).reads c).uniq h

theorem tip_dlam {c : Spot} (hc : AtZero c) : d i.succ lam c = 0 := by
  have h := tip_Aχ i hc
  rw [tip_flat _ hc, Matrix.zero_mulVec, smul_zero, add_zero, χ_eq] at h
  simpa using congrFun h 1

theorem apex (hf : Full) : Apex where
  full := hf
  flat _ hc i := tip_flat i hc
  vanish _ hc i j := by
    refine tip_P i j (f := lace.P f) (realizes_P.mono (by decide)) ?_ hf hc
    refine .of_forall ?_
    intro _ a b y hy
    have e := f.P_stretch M.sl (inv_pos.mpr (rad_pos_iff.mpr hy)) (tx 0 y)
    rw [stretch_tx] at e
    exact congrArg (fun A => A a b) e
  line c := ⟨_, nz_lam c, rfl⟩

theorem tip_pos (hf : Full) {c b : Spot} (hc : AtZero c) (hb : AtZero b) :
    snap c pos = snap b pos := funext fun j =>
  ((rpos j).live.mono (by decide)).singleTip hf
    (fun _ ht i => congrFun (tip_dpos i ht) j) hc hb

theorem tip_lam (hf : Full) {c b : Spot} (hc : AtZero c) (hb : AtZero b) :
    lam c = lam b :=
  (rlam.live.mono (by decide)).singleTip hf (fun _ ht i => tip_dlam i ht) hc hb

def sampleSpot (hf : Full) {y : V 3} (hy : y ≠ 0) : Spot :=
  ⟨_, hf (Near.const y) hy⟩

theorem sample_zero (hf : Full) {y : V 3} (hy : y ≠ 0) :
    AtZero (sampleSpot hf hy) := .of_forall rfl

theorem sample_reads (hf : Full) {y : V 3} (hy : y ≠ 0) (he : rad y = 1) :
    Reads (snap (sampleSpot hf hy) θ) y :=
  ((rθ 0).reads (sampleSpot hf hy)).congr (.of_forall (dir_eq he))

omit [Vessel] in
theorem axis_rad : rad (Pi.single i 1) = 1 := by simp [rad]

omit [Vessel] in
theorem axis_ne : (Pi.single i 1 : V 3) ≠ 0 :=
  rad_pos_iff.mp ((axis_rad i).symm ▸ zero_lt_one)

theorem axis_reads :
    Reads (Pi.single i 1 : Fin 3 → K) (fun [UIdx] => Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact Reads.oneK
  · exact Reads.zeroK

theorem read_lor (hf : Full) {c : Spot} (hc : AtZero c) :
    Reads (lor c) lace.alignment := by
  let plus (j : Fin 3) := sampleSpot hf (axis_ne j)
  let minus (j : Fin 3) := sampleSpot hf (neg_ne_zero.mpr (axis_ne j))
  have xp (j) : snap (plus j) θ = Pi.single j 1 :=
    (sample_reads hf _ (axis_rad j)).uniq (axis_reads j)
  have xm (j) : snap (minus j) θ = -Pi.single j 1 :=
    (sample_reads hf _ ((rad_neg _).trans (axis_rad j))).uniq (axis_reads j).neg
  intro a
  have eqn (j) := sample j (apex hf) hc (sample_zero hf _) (sample_zero hf _) (xp j) (xm j) a
  have read (b) := (reads_mid (realizes_V.reads b)).apply a
  have half : Reads ((1 : K)/2) (1/2) := by
    simpa only [map_div₀, map_one, map_ofNat] using Reads.real (1/2)
  refine Fin.cases ?_ ?_
  · rw [(eqn 0).1]
    exact half.neg.mul ((read (plus 0)).add (read (minus 0)))
  · intro j
    rw [(eqn j).2]
    exact half.mul ((read (plus j)).sub (read (minus j)))

/-! ### Matching to a transverse vector -/

theorem collar_limit (c : Spot)
    (h : Ev (|M.sl.ret (c.p 0) - M.sl.early| < width/2)) :
    ∃ q ∈ M.sl.Collar width, Near (𝓝 q) (M.sl.atScri c.p) := by
  obtain ⟨p, hp, hn⟩ := Model.arc_iff.mp c.ok
  obtain ⟨u, hu, un⟩ := near_between (Near.const (M.sl.early - width/2))
    (Near.const (M.sl.early + width/2)) (z := M.sl.ret (c.p 0))
    (h.mono fun e => by
      rcases abs_sub_le_iff.mp e.le with ⟨a,b⟩
      constructor <;> linarith only [a, b])
  refine ⟨plot u 0 (sp p), ⟨?_, ?_⟩, ?_⟩
  · rw [plot_zero, tx_zero, abs_sub_lt_iff]
    constructor <;> linarith only [hu.1, hu.2, pad.pos]
  · rw [zed_plot hp.1 (by norm_num), abs_zero]; exact pad.pos
  · unfold Sleeve.atScri
    simp only [plot_zero]
    exact (un.prodMk ((hn.map continuous_sp.continuousAt).map
      (contDiffAt_dir (k := 1) hp.1).continuousAt)).map (txCLE 3).continuous.continuousAt

theorem side_value (c : Spot)
    (h : Ev (|M.sl.ret (c.p 0) - M.sl.early| < width/2))
    (hh : Ev (M.sl.Hits f c.p)) :
    ∃ b : Tr K, Reads b (M.sl.side f c.p) := by
  obtain ⟨q,hq,qn⟩ := collar_limit c h
  have hr := (pad.sleeve hq).2.2.1
  have vn := ((Near.const (0:ℝ)).prodMk (qn.map continuous_sp.continuousAt)).map
    (txCLE 3).continuous.continuousAt
  obtain ⟨a,ha⟩ := (jet_A c).val |> Moderate.exists_norm_value (A := Fin 4 → EndK 6)
  obtain ⟨w,hw⟩ := (moderate_near ((qn.map
    (hr.cd_map.continuousAt_fderiv nonzero)).clm_apply vn)).exists_norm_value (A := Fin 4 → K)
  obtain ⟨t,ht⟩ := (moderate_near ((qn.map
    (hr.cd_factor.continuousAt_fderiv nonzero)).clm_apply vn)).exists_norm_value (A := K)
  obtain ⟨g,hg⟩ := (moderate_near
    (qn.map hr.cd_factor.continuousAt)).exists_norm_value (A := K)
  have al := (ha.congr (hh.mono fun e => congrArg f.A e.pos))
  exact ⟨_, (ht.smul Reads.fiber_χ).add (hg.smul ((Reads.sum (s := Finset.univ)
    (fun j _ => (hw.apply j).smul (al.apply j))).mulVec Reads.fiber_χ))⟩

theorem reads_two : Reads (2 : K) 2 := by
  simpa only [map_ofNat] using Reads.real 2

theorem match_side (c : Spot)
    (h : Ev (0 < c.p 0 ∧ |M.sl.ret (c.p 0) - M.sl.early| < width/2)) :
    Flat ‖lace.T f c.p - M.sl.side f c.p‖ := by
  have hh := hits c (h.mono fun e =>
    ⟨e.1, e.2.trans ((half_lt_self pad.pos).trans pad.lt)⟩)
  obtain ⟨b,hb⟩ := side_value c (h.mono fun e => e.2) hh
  have hx : ip b χ = 0 :=
    (hb.fiber_ip Reads.fiber_χ).eq Reads.zero (hh.mono fun e => e.side_X)
  have hx' : ip b (snap c ξ) = 0 := by
    rw [show ξ = ray from rfl, ray, snap_smul, snap_χ, ip_smul_right, hx, mul_zero]
  obtain ⟨nz, eq⟩ := recover_side c b
    ((hb.fiber_ip hb).eq Reads.zero (hh.mono fun e => e.side_self)) hx'
    ((hb.fiber_ip (realizes_I.reads c)).eq Reads.oneK (hh.mono fun e => e.side_I))
    (fun i => (hb.fiber_ip ((realizes_E i).reads c)).eq Reads.zero (hh.mono fun e => e.side_E i))
    (fun i j => (hb.fiber_ip ((realizes_J i j).reads c)).eq Reads.zero
      (hh.mono fun e => e.side_J i j))
  have st := (rs 0).reads c
  have coef := (reads_two.mul (st.pow 2)).inv
    (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))
  exact ((((realizes_L.reads c).add ((st.inv nz).smul
    ((realizes_V.reads c).sub (realizes_N.reads c)))).add
    (coef.smul (realizes_I.reads c))).flat_norm_sub_iff hb).mpr eq.symm

end Vessel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise
