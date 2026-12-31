module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lower
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Polaris
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeoAPI
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionLength
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.LengthOK
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.PhaseGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Global plan

Globalize the frozen-frame construction to the packed torus:

* `Desk` chooses a safe range, by ordinary compactness.
* Set up the coefficients. Check pointwise reading as vacuum
  in that range.
* Choose all the symbols in the plan (Fence construction).
  Check the spectral requirements at varying and base frame,
  the regularity, homogeneities and synchronization.

The wave interactions are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf
local notation "ii" => Complex.I

/-! ## Small uniform field aperture

The low-variable slot is a coherent embedding of a **leg** into a
trivial bundle. From any low argument, get a tentative new frame by
transposed decoding. For small arguments the needed inversions are
available uniformly on spacetime × unit frequency. Clip smoothly
outside this aperture for safe, stationary-tail coefficients.
-/

section

open Pack Polaris Classical

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

def unlower (x : V 3) (b : Low Y) : Leg :=
  coords.symm (((a.bundle Leg).embed x)ᵀ *ᵥ b)

/-- Updated frame from the lower arguments. -/
def update (t : ℝ) (x : V 3) (b : Low Y) :=
  a.mNew (tx t x) (unlower a x b)

lemma update_zero (t x) : update a t x 0 = a.m (tx t x) := by
  rw [update, unlower, Matrix.mulVec_zero, map_zero, a.mNew_zero]

lemma update_tail {t} (h : 2 < |t|) (x) :
    update a t x = update a 3 x :=
  funext fun _ => congrArg (· + _) (a.m_tail h x)

section
variable [PBun.EmbedAPI]

lemma update_lower (t x e) :
    update a t x (lower a x e) = a.mNew (tx t x) e := by
  rw [update, unlower, lower, Matrix.mulVec_mulVec,
    (PBun.embed_spec _).iso, Matrix.one_mulVec, coords.symm_apply_apply]

lemma update_per (t) : TPer (update a t) := by
  intro x k
  funext b
  simp only [update, Auxiliary.mNew, unlower, a.m_per t x k, (PBun.embed_spec _).per x k]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma update_cd {t : X → ℝ} {x : X → V 3} {b : X → Low Y}
    (dt : ContDiff ℝ ∞ t) (dx : ContDiff ℝ ∞ x) (db : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => update a (t z) (x z) (b z)) :=
  (a.m_cd.comp (dt.tx dx)).add
    ((show ContDiff ℝ ∞ legsMat by poly_fam).comp (coords.symm.contDiff.comp
      ((((PBun.embed_spec _).cd.comp dx).matrix_transpose).matrix_mulVec db)))

lemma lower_cd {x : X → V 3} {e : X → Leg}
    (dx : ContDiff ℝ ∞ x) (de : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun z => lower a (x z) (e z)) :=
  ((PBun.embed_spec _).cd.comp dx).matrix_mulVec (coords.contDiff.comp de)

lemma lower_per : TPer (lower a) := by
  intro x k
  funext e
  simp only [lower, (PBun.embed_spec _).per x k]

variable {i j : Disk Y} {x : V 3}

omit [PBun.EmbedAPI] in
lemma coord_leg (i j : Disk Y) (x) (e : Leg) :
    coords (rotate (a.rot i j x) e) = (a.bundle Leg).mat i j x *ᵥ coords e :=
  (mtx_coords (rotate _).isLinear _).symm

lemma lower_move (h : Overlap i j Rad.buffer x) (e) :
    lower a (move i j x) e = lower a x (rotate (a.rot i j x) e) := by
  rw [lower, (PBun.embed_spec _).cross h, lower, coord_leg, Matrix.mulVec_mulVec]

lemma unlower_move (h : Overlap i j Rad.buffer x) (b) :
    rotate (a.rot i j x) (unlower a (move i j x) b) = unlower a x b := by
  have h' : Overlap i j 0.9 x := h.mono Rad.buffer_ok
  apply coords.injective
  rw [coord_leg, unlower, coords.apply_symm_apply, (PBun.embed_spec _).cross h,
    Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    PBun.mat_orth _ h', Matrix.one_mul, unlower, coords.apply_symm_apply]

lemma update_coh (t b) : a.Coh Rad.buffer (fun x => update a t x b) := by
  intro i j x h
  dsimp only
  rw [update, update, Auxiliary.mNew, Auxiliary.mNew, map_add, rotate_legsMat, unlower_move a h,
    a.m_coh t (h.mono Rad.buffer.lt_one.le)]

end

lemma lin_lower (x) : IsLinearMap ℝ (lower a x) :=
  (((a.bundle Leg).embed x).mulVecLin.comp coords.toLinearEquiv.toLinearMap).isLinear

structure Desk where
  δ : ℝ
  pos : 0 < δ
  ok (t x b) (hb : ‖b‖ ≤ δ) (ξ : V 3) (hu : eucl ξ = 1) :
    TimeFrame (update a t x b) ∧
      (config (a.m (tx t x)) (update a t x b) ξ).Clear

open _root_.Set Metric in
lemma exists_desk [PBun.EmbedAPI] [FeedbackAPI] [MaxwellAPI] [LiftAPI] [PrimitivesAPI] :
    Nonempty (Desk a) := by
  let K : Set ((ℝ × V 3) × V 3) :=
    (Icc (-3) 3 ×ˢ Icc 0 (0 + 1)) ×ˢ {ξ | eucl ξ = 1}
  have ck : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod RF.compact_dir
  let m := fun z : ((ℝ × V 3) × V 3) × Low Y => a.m (tx z.1.1.1 z.1.1.2)
  let M := fun z : ((ℝ × V 3) × V 3) × Low Y => update a z.1.1.1 z.1.1.2 z.2
  let U := {z | TimeFrame (M z) ∧ (config (m z) (M z) z.1.2).Clear}
  have inc : K ×ˢ {0} ⊆ interior U := by
    rintro ⟨p, b⟩ ⟨hp, hb⟩
    obtain rfl : b = 0 := hb
    have eq : M (p, 0) = m (p, 0) := update_zero ..
    have ad : Adapt (m (p, 0)) := a.m_adapt _
    have params : Params m M (fun z => z.1.2) (p, 0) :=
      ⟨ad, eq.symm ▸ ad.toTimeFrame, ne_of_eucl_one hp.2,
       (a.m_cd.comp (contDiff_fst.fst.fst.tx contDiff_fst.fst.snd)).contDiffAt,
       (update_cd a contDiff_fst.fst.fst contDiff_fst.fst.snd contDiff_snd).contDiffAt,
       contDiffAt_fst.snd⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.Eventually.and
        (params.new.continuousAt.eventually (MaxwellAPI.open_timeFrame.eventually_mem params.frame))
        (params.smooth.clear (by rw [eq]; exact (Polaris.base ad hp.2).clear)))
  obtain ⟨s, r, _, hr, hs, h0, hsr⟩ :=
    generalized_tube_lemma ck isCompact_singleton isOpen_interior inc
  obtain ⟨δ, hδ, hrδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hr.mem_nhds (h0 rfl))
  refine ⟨⟨δ, hδ, fun t x b hb ξ hu => ?_⟩⟩
  obtain ⟨k, hk⟩ := exists_grid_Icc 0 x
  rw [← update_per a t x k, show a.m (tx t x) =
    a.m (tx t (x + grid k)) from (a.m_per t x k).symm]
  have good (u) (hx : u ∈ Icc (-3 : ℝ) 3) :
      (((u, x+grid k), ξ), b) ∈ U :=
    interior_subset (hsr ⟨hs ⟨⟨hx, hk⟩, hu⟩, hrδ (mem_closedBall_zero_iff.mpr hb)⟩)
  rcases le_or_gt |t| 3 with h|h
  · exact good t (abs_le.mp h)
  · have g : 2 < |t| := (by norm_num : (2:ℝ) < 3).trans h
    rw [update_tail a g, a.m_tail g]
    exact good 3 ⟨by norm_num, le_rfl⟩

namespace Desk
variable {a} (d : Desk a)

def tol := d.δ / 2

lemma tol_pos : 0 < d.tol := half_pos d.pos

def bump : ContDiffBump (0 : Low Y) :=
  ⟨d.tol, d.δ, d.tol_pos, half_lt_self d.pos⟩

/-- Globally smooth pinching for the lower argument. -/
def pin (b : Low Y) := d.bump b • b

lemma pin_cd : ContDiff ℝ ∞ d.pin := d.bump.contDiff.smul contDiff_id

lemma pin_here {b} (hb : ‖b‖ ≤ d.tol) : d.pin b = b := by
  rw [pin, d.bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hb), one_smul]

lemma pin_zero : d.pin 0 = 0 := smul_zero _

lemma pin_far {b} (hb : d.δ ≤ ‖b‖) : d.pin b = 0 := by
  rw [pin, d.bump.zero_of_le_dist (by rw [dist_zero_right]; exact hb), zero_smul]

lemma pin_le (b) : ‖d.pin b‖ ≤ d.δ := by
  rcases le_total d.δ ‖b‖ with h|h
  · rw [d.pin_far h, norm_zero]
    exact d.pos.le
  rw [pin, norm_smul, Real.norm_of_nonneg d.bump.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) d.bump.le_one).trans h

/-- Frame at which we evaluate all coefficients and symbols. -/
def M (t x b) := update a t x (d.pin b)

lemma frame (t x b) : TimeFrame (d.M t x b) :=
  (d.ok t x _ (d.pin_le b) (Pi.single 0 1) (by
    simp [eucl, Fin.sum_univ_succ])).1

lemma clear (t x b) {ξ : V 3} (hu : eucl ξ = 1) :
    (config (a.m (tx t x)) (d.M t x b) ξ).Clear :=
  (d.ok t x _ (d.pin_le b) _ hu).2

lemma M_zero (t x) : d.M t x 0 = a.m (tx t x) := by rw [M, d.pin_zero, update_zero]

lemma M_far {b} (hb : d.δ ≤ ‖b‖) (t x) :
    d.M t x b = a.m (tx t x) := by rw [M, d.pin_far hb, update_zero]

lemma M_tail {t} (ht : 2 < |t|) (x) : d.M t x = d.M 3 x :=
  funext fun _ => congrFun (update_tail a ht x) _

variable [PBun.EmbedAPI]

lemma M_here (t x e) (he : ‖lower a x e‖ ≤ d.tol) :
    d.M t x (lower a x e) = a.mNew (tx t x) e := by
  rw [M, d.pin_here he, update_lower]

lemma M_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : X → ℝ} {x : X → V 3} {b : X → Low Y}
    (dt : ContDiff ℝ ∞ t) (dx : ContDiff ℝ ∞ x) (db : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => d.M (t z) (x z) (b z)) :=
  update_cd a dt dx (d.pin_cd.comp db)

lemma M_per (t) : TPer (d.M t) :=
  fun x k => funext fun _ => congrFun (update_per a t x k) _

lemma M_coh (t b) : a.Coh Rad.buffer (fun x => d.M t x b) :=
  update_coh ..

end Desk

end

/-! ## Coefficients

The c₁ high column uses curvature response in the new frame. For its
low column we also need to apply that change in response to the
background curvature; here we use secant division in the (globally
trivialized) lower variables to account exactly for the frame
increment. All coefficients are frozen for large lower variable.
-/

section

open scoped Kronecker

/-! ### Two-input matrices

As for `Stat.Rf.F.mtx₂`, now in axis bases.
-/

section
variable {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

lemma real_mtx (f : E → G) : RealMatrix (mtx f) :=
  fun _ _ => Complex.conj_ofReal _

def mtx₂ (f : E → E → G) : Matrix (Idx G) (Idx E × Idx E) ℂ :=
  Matrix.of fun i j => mtx (f (unitV j.1)) i j.2

lemma real_mtx₂ (f : E → E → G) : RealMatrix (mtx₂ f) :=
  fun _ _ => Complex.conj_ofReal _

lemma mtx₂_enc {f : E → E → G} (h : IsBilinearMap ℝ f) (x y) :
    mtx₂ f *ᵥ outer (enc x) (enc y) = enc (f x y) := by
  have l : IsLinearMap ℝ (fun x => f x y) := (h.toLinearMap.flip y).isLinear
  rw [← mtx_enc l]
  funext i
  simp only [Matrix.mulVec, dotProduct, outer_apply, mtx₂, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have c : mtx (fun x => f x y) i j = enc (f (unitV j) y) i := rfl
  have r : IsLinearMap ℝ (f (unitV j)) := (h.toLinearMap _).isLinear
  rw [c, ← mtx_enc r, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, mul_comm (enc x _)]

lemma cd_mtx₂ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E → E → G} {z : X}
    (df : ∀ x y, ContDiffAt ℝ ∞ (fun t => f t x y) z) :
    ContDiffAt ℝ ∞ (fun t => mtx₂ (f t)) z :=
  contDiffAt_pi (Φ := fun t i (j : Idx E × Idx E) => enc (f t (unitV j.1) (unitV j.2)) i)
    |>.mpr fun i => contDiffAt_pi.mpr fun _ =>
      contDiffAt_pi.mp ((df _ _).continuousLinearMap_comp enc) i

lemma mtx₂_turn [Turns E] [Turns G] {R} {f g : E → E → G} (l : IsBilinearMap ℝ g)
    (h : ∀ x y, rotate R (f x y) = g (rotate R x) (rotate R y)) :
    mtx (rotate R) * mtx₂ f = mtx₂ g * (mtx (rotate R) ⊗ₖ mtx (rotate R)) := by
  refine Matrix.ext fun i j => ?_
  suffices e : mtx (rotate R) *ᵥ enc (f (unitV j.1) (unitV j.2)) =
      mtx₂ g *ᵥ outer (enc (rotate R (unitV j.1))) (enc (rotate R (unitV j.2))) from
    congrFun e i
  rw [mtx_enc (rotate _).isLinear, h, mtx₂_enc l]

end

namespace Desk
variable {Y : Mfd 3} [Pack Y] {a : Auxiliary Y} (d : Desk a)

/-- Equality test for checking periodicity and stationarity. -/
structure Same (t : ℝ) (x : V 3) (b : Low Y) (u : ℝ) (y : V 3) (c : Low Y) : Prop where
  old : a.m (tx t x) = a.m (tx u y)
  frames : d.M t x = d.M u y
  new : d.M t x b = d.M u y c
  curv : a.r (tx t x) = a.r (tx u y)
  low : lower a x = lower a y
  pin : d.pin b = d.pin c
  freq : a.ξ x = a.ξ y

section
variable [PBun.EmbedAPI] [GeoAPI]

lemma same_period (t x b k) : d.Same t (x + grid k) b t x b :=
  ⟨a.m_per t x k, d.M_per t x k, congrFun (d.M_per t x k) b, a.facts.r_per t x k,
    lower_per a x k, rfl, a.ξ_per x k⟩

omit [PBun.EmbedAPI] in
lemma same_tail {t u} (ht : 2 < |t|) (hu : 2 < |u|) (x b) : d.Same t x b u x b := by
  have f := (d.M_tail ht x).trans (d.M_tail hu x).symm
  exact ⟨(a.m_tail ht x).trans (a.m_tail hu x).symm, f, congrFun f b,
    (a.facts.r_tail ht x).trans (a.facts.r_tail hu x).symm, rfl, rfl, rfl⟩

omit [PBun.EmbedAPI] [GeoAPI] in
lemma same_far {b c} (hb : d.δ < ‖b‖) (hc : d.δ < ‖c‖) (t x) : d.Same t x b t x c :=
  ⟨rfl, rfl, (d.M_far hb.le t x).trans (d.M_far hc.le t x).symm, rfl, rfl,
    (d.pin_far hb.le).trans (d.pin_far hc.le).symm, rfl⟩

lemma macro_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V 3 → Low Y → E}
    (cd : ∀ z, ContDiffAt ℝ ∞ (fun z : (ℝ × V 3) × Low Y => f z.1.1 z.1.2 z.2) z)
    (same : ∀ {t x b u y c}, d.Same t x b u y c → f t x b = f u y c) :
    MacroParam f :=
  RF.macroParam_of_fixed (contDiff_iff_contDiffAt.mpr cd)
    (fun t x k => funext fun b => same (d.same_period t x b k))
    2 (fun _ _ ht hu x b => same (d.same_tail ht hu x b))
    d.δ (fun _ _ hb hc t x => same (d.same_far hb hc t x))

end

/-! ### Rows -/

def rem (t : ℝ) (x : V 3) (b : Low Y) : Out₀ :=
  hout (d.M t x b) (a.r (tx t x))

def sec (t : ℝ) (x : V 3) (b : Low Y) : Low Y →L[ℝ] Out₀ :=
  hadamard (d.rem t x) 0 (d.pin b)

def read₁ (t : ℝ) (x : V 3) (b : Low Y) (u : In₁) : Out₀ :=
  d.sec t x b (lower a x u.1) + hout (d.M t x b) u.2

def read₂ (t : ℝ) (x : V 3) (b : Low Y) (w w' : In₀) : Out₀ :=
  hout (d.M t x b) (sqSpin w.1 w'.1)

def c₀ : Coeff (layoutY Y) (Idx In₀) (Idx Out₁) :=
  fun t x b => mtx (tors (d.M t x b))

def c₁ : Coeff (layoutY Y) (Idx In₁) (Idx Out₀) :=
  fun t x b => mtx (d.read₁ t x b)

def c₂ : Coeff (layoutY Y) (Idx In₀ × Idx In₀) (Idx Out₀) :=
  fun t x b => mtx₂ (d.read₂ t x b)

lemma lin_read₁ (t x b) : IsLinearMap ℝ (d.read₁ t x b) where
  map_add u v := by
    simp only [read₁, Prod.fst_add, Prod.snd_add, (lin_lower ..).map_add,
      (lin_hout _).map_add, map_add]
    rw [add_add_add_comm]
  map_smul r u := by
    simp only [read₁, Prod.smul_fst, Prod.smul_snd, (lin_lower ..).map_smul,
      (lin_hout _).map_smul, map_smul, smul_add]

lemma bilin_read₂ (t x b) : IsBilinearMap ℝ (d.read₂ t x b) := by
  unfold read₂
  generalize d.M t x b = m
  poly_fam

lemma c₁_high (t x b) :
    d.c₁ t x b * inRight Leg (Two LorAlg) = mtx (hout (d.M t x b)) := by
  rw [c₁, inRight, mtx_mul (d.lin_read₁ ..)]
  simp only [read₁, lower_zero, map_zero, zero_add]

section
variable [PBun.EmbedAPI]

lemma c₀_aligned (t b) :
    Aligned Rad.buffer (a.bundle In₀) (a.bundle Out₁) (fun x => d.c₀ t x b) := by
  intro i j x h
  dsimp only
  rw [c₀, c₀, a.cmat_bundle, a.cmat_bundle]
  refine Along.of_real (lin_tors _) fun _ => ?_
  rw [(a.rot_overlap (h.mono Rad.buffer.lt_one.le)).rotate_tors]
  exact congrArg (fun m => tors m _) (d.M_coh t b h)

lemma c₂_aligned (t b) :
    Aligned Rad.buffer ((a.bundle In₀).tensor (a.bundle In₀)) (a.bundle Out₀)
      (fun x => d.c₂ t x b) := by
  intro i j x h
  dsimp only
  rw [c₂, c₂, a.cmat_bundle, PBun.tensor_cmat, a.cmat_bundle]
  have rt := a.rot_overlap (h.mono Rad.buffer.lt_one.le)
  refine mtx₂_turn (d.bilin_read₂ ..) fun _ _ => ?_
  rw [read₂, rt.rotate_hout, rt.rotate_sqSpin]
  exact congrArg (fun m => hout m _) (d.M_coh t b h)

variable [GeoAPI]

lemma good_c₀ : CoeffGood d.c₀ where
  toMacroParam := d.macro_param
    (fun _ => cd_mtx fun _ =>
      cd_tors (d.M_cd contDiff_fst.fst contDiff_fst.snd contDiff_snd).contDiffAt contDiffAt_const)
    (fun h => by rw [c₀, h.new, c₀])
  real := .of_forall fun _ _ _ => real_mtx _

variable [FeedbackAPI]

omit [GeoAPI] in
private lemma cd_hout_M {p : (ℝ × V 3) × Low Y}
    {r : (ℝ × V 3) × Low Y → Two LorAlg} (dr : ContDiffAt ℝ ∞ r p) :
    ContDiffAt ℝ ∞ (fun z => hout (d.M z.1.1 z.1.2 z.2) (r z)) p := by
  refine cd_hout ?_ ?_ dr
  · exact d.frame ..
  · exact (d.M_cd contDiff_fst.fst contDiff_fst.snd contDiff_snd).contDiffAt

lemma good_c₂ : CoeffGood d.c₂ where
  toMacroParam := d.macro_param
    (fun _ => cd_mtx₂ fun _ _ =>
      d.cd_hout_M contDiffAt_const)
    (fun h => by unfold c₂ read₂; rw [h.new])
  real := .of_forall fun _ _ _ => real_mtx₂ _

lemma rem_macro : MacroParam d.rem :=
  d.macro_param
    (fun _ => d.cd_hout_M
      (a.facts.r_cd.comp (contDiff_fst.fst.tx contDiff_fst.snd)).contDiffAt)
    (fun h => by simp only [rem, h.new, h.curv])

lemma rem_cd₁ (t x) : ContDiff ℝ 1 (d.rem t x) := by
  obtain ⟨_, h⟩ := d.rem_macro.slice_one.exists
  exact h t x

lemma sec_cd : ContDiff ℝ ∞ (fun z : (ℝ × V 3) × Low Y => d.sec z.1.1 z.1.2 z.2) := by
  rw [contDiff_infty]
  intro n
  obtain ⟨_, h⟩ := (d.rem_macro.hadamard.smooth n).exists
  have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have g := h.comp (contDiff_fst.prodMk ((d.pin_cd.of_le le).comp contDiff_snd))
  exact g

lemma good_c₁ : CoeffGood d.c₁ where
  toMacroParam := d.macro_param
    (fun _ => cd_mtx fun _ =>
      (d.sec_cd.clm_apply (lower_cd a contDiff_fst.snd contDiff_const)).contDiffAt.add
        (d.cd_hout_M contDiffAt_const))
    (fun h => by
      have rem_eq := funext fun b => congrArg₂ hout (congrFun h.frames b) h.curv
      unfold c₁ read₁ sec rem
      rw [rem_eq, h.pin, h.new, h.low])
  real := .of_forall fun _ _ _ => real_mtx _

omit [FeedbackAPI] in
lemma rem_coh (t b) : a.Coh Rad.buffer (fun x => d.rem t x b) := by
  intro i j x h
  have h' := h.mono Rad.buffer.lt_one.le
  dsimp only
  rw [rem, (a.rot_overlap h').rotate_hout]
  exact congrArg₂ hout (d.M_coh t b h) (a.facts.r_coh t h')

lemma sec_coh (t b l) : a.Coh Rad.buffer (fun x => d.sec t x b l) := by
  intro i j x h
  let L := (rotate (E := Out₀) (a.rot i j x)).toContinuousLinearMap
  have eq : (fun z => L (d.rem t (Pack.move i j x) z)) = d.rem t x :=
    funext fun z => d.rem_coh t z h
  have e := hadamard_map (d.rem_cd₁ t (Pack.move i j x)) L 0 (d.pin b)
  rw [eq] at e
  exact DFunLike.congr_fun e.symm l

lemma c₁_aligned (t b) :
    Aligned Rad.buffer (a.bundle In₁) (a.bundle Out₀) (fun x => d.c₁ t x b) := by
  intro i j x h
  dsimp only
  rw [c₁, c₁, a.cmat_bundle, a.cmat_bundle]
  have rt := a.rot_overlap (h.mono Rad.buffer.lt_one.le)
  refine Along.of_real (d.lin_read₁ ..) fun u => ?_
  rw [read₁, map_add, lower_move a h, rt.rotate_hout]
  exact congrArg₂ (· + ·) (d.sec_coh t b _ h)
    (congrArg (fun m => hout m (rotate _ u.2)) (d.M_coh t b h))

/-- Secant pays for the new-frame change on the background curvature. -/
lemma sec_here (t x b) (hb : ‖b‖ ≤ d.tol) :
    d.sec t x b b = d.rem t x b - source a t x := by
  rw [sec, d.pin_here hb, hadamard_apply (d.rem_cd₁ ..)]
  simp only [rem, d.M_zero, source]

lemma reconstruct (t x) (w : In₀) (u : In₁) (h : ‖lower a x u.1‖ ≤ d.tol) :
    enc (source a t x)
      + (d.c₁ t x (lower a x u.1) *ᵥ enc u
         + d.c₂ t x (lower a x u.1) *ᵥ outer (enc w) (enc w)) =
    enc (hout (a.mNew (tx t x) u.1)
      (a.r (tx t x) + u.2 + sqSpin w.1 w.1)) := by
  simp only [c₁, c₂, mtx_enc (d.lin_read₁ ..), mtx₂_enc (d.bilin_read₂ ..), ← map_add,
    read₁, read₂, d.sec_here _ _ _ h, rem, d.M_here _ _ _ h]
  rw [← add_assoc, ← add_assoc, add_sub_cancel, ← (lin_hout _).map_add, ← (lin_hout _).map_add]

end
end Desk

end

/-! ## Global spectral schedule

Everything in the fence is evaluated on the unit sphere of the
**auxiliary** spatial metric; in the dissipation factor we compensate
for a reference weight using coordinate spatial frequency. Both are
uniformly elliptic.
-/

section

open Polaris Classical
open SmoothBranching.Stat.Rf.F (phi)

variable {Y : Mfd 3} [Pack Y]

section
variable (a : Auxiliary Y)

def direction (z : PS 3) := (a.length z)⁻¹ • a.ξ z.1 z.2

def factor (z : PS 3) := Real.sqrt (a.length z / eucl z.2)

variable {z : PS 3} (hz : z.2 ≠ 0)
include hz

lemma length_pos : 0 < a.length z := eucl_pos (a.ξ_ne _ hz)

lemma unit_direction : eucl (direction a z) = 1 := by
  rw [direction, eucl_smul, abs_of_pos (inv_pos.mpr (length_pos a hz))]
  exact inv_mul_cancel₀ (length_pos a hz).ne'

lemma direction_ne : direction a z ≠ 0 :=
  ne_of_eucl_one (unit_direction a hz)

lemma length_direction : a.length z • direction a z = a.ξ z.1 z.2 :=
  smul_inv_smul₀ (length_pos a hz).ne' _

lemma factor_eq : eucl z.2 * (factor a z * factor a z) = a.length z := by
  have p := eucl_pos hz
  rw [factor, Real.mul_self_sqrt (div_pos (length_pos a hz) p).le,
    mul_div_cancel₀ _ p.ne']

end

namespace Desk

variable {a : Auxiliary Y} (d : Desk a)

def cfg (t b) (z : PS 3) :=
  config (a.m (tx t z.1)) (d.M t z.1 b) (direction a z)

/-- All coefficients and symbols. -/
def plan : Plan Y where
  c₀ := d.c₀
  c₁ := d.c₁
  c₂ := d.c₂
  R t b z := (d.cfg t b z).R
  Rinv t b z := (d.cfg t b z).inv
  D t b z := factor a z • (d.cfg t b z).loss
  phase σ t b z := a.length z * (d.cfg t b z).phase σ
  wave σ t b z := right (a.m (tx t z.1)) (d.M t z.1 b) (direction a z) σ
  damp j t z := damp (a.m (tx t z.1)) (direction a z) j
  rate := F.Fence.rate

abbrev model (o : Ops Y) := Reduction.base a d.plan o

lemma reads [PBun.EmbedAPI] [GeoAPI] [FeedbackAPI] : Reads a d.plan d.tol where
  torsion t x e he := by rw [← d.M_here t x e he]; rfl
  curvature := d.reconstruct

lemma generator (o t b) (z : PS 3) :
    (d.model o).G t b z = gen (a.m (tx t z.1)) (d.M t z.1 b) (a.ξ z.1 z.2) := by
  let m := a.m (tx t z.1)
  let ξ := a.ξ z.1 z.2
  change topV₁ m ξ * d.c₀ t z.1 b * topU₀ m ξ + topV₀ m ξ * d.c₁ t z.1 b * topU₁ m ξ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, topU₁, ← Matrix.mul_assoc (d.c₁ t z.1 b), d.c₁_high]
  rfl

section
variable (o : Ops Y) (t : ℝ) {z : PS 3} (hz : z.2 ≠ 0)
include hz

lemma cfg_clear (b) : (d.cfg t b z).Clear :=
  d.clear t _ b (unit_direction a hz)

lemma generator_scaled [PrimitivesAPI] (b) :
    (d.model o).G t b z = a.length z • (d.cfg t b z).G := by
  rw [generator, ← length_direction a hz,
    gen_scale (a.m_adapt _) (direction_ne a hz) (length_pos a hz)]
  rfl

lemma phase (σ b) :
    d.plan.phase σ t b z = phi (d.M t z.1 b) σ (a.ξ z.1 z.2) := by
  rw [← length_direction a hz, F.phi_scale _ _ _ (length_pos a hz).le]
  rfl

lemma phase_zero (σ) : d.plan.phase σ t 0 z = a.phase σ t z := by
  rw [d.phase t hz, d.M_zero, a.phase_eq]

variable [FeedbackAPI] [MaxwellAPI] [LiftAPI]

lemma cfg_base : (d.cfg t 0 z).Base := by
  rw [cfg, d.M_zero]
  exact Polaris.base (a.m_adapt _) (unit_direction a hz)

lemma wave_base (σ) :
    d.plan.wave σ t 0 z = pw (a.m (tx t z.1)) (direction a z) σ := by
  dsimp only [plan]
  rw [d.M_zero, right_eq (a.m_adapt _) (unit_direction a hz)]

lemma wave_zero (σ) :
    d.plan.wave σ t 0 z = a.lift σ t z * a.listen σ t z := by
  rw [d.wave_base t hz, direction, pw_scale _ _ (inv_pos.mpr (length_pos a hz))]
  rfl

lemma proj (i) :
    (d.model o).proj i t z = (d.cfg t 0 z).proj i := by
  rcases i with σ|j
  · exact d.wave_base t hz σ
  · rfl

variable [PrimitivesAPI]

lemma diagonal : Diagonal (d.model o) t z where
  total := by
    simp only [d.proj o t hz]
    have e := (d.cfg_base t hz).total
    let dec : DecidableEq I := inferInstance
    intro h
    rw [Subsingleton.elim h dec]
    exact e
  idem i := by rw [d.proj o t hz]; exact (d.cfg_base t hz).idem i
  orth hij := by rw [d.proj o t hz, d.proj o t hz]; exact (d.cfg_base t hz).orth hij
  G_proj i := by
    have he : (d.model o).eig i t z = a.length z * (d.cfg t 0 z).eig i := by
      rcases i with σ|j
      · change ii * ↑(a.length z * (d.cfg t 0 z).phase σ) = _
        rw [Complex.ofReal_mul, mul_left_comm]
        rfl
      · exact mul_comm _ _
    rw [d.proj o t hz, d.generator_scaled o t hz, Matrix.smul_mul,
      (d.cfg_base t hz).diag, he, mul_smul, Complex.coe_smul]

lemma perturbed (b) : Perturbed (d.model o) t b z where
  left_inv := by
    have e := (d.cfg_clear t hz b).left_inv
    let dec : DecidableEq I := inferInstance
    intro h
    rw [Subsingleton.elim h dec]
    exact e
  dissip := by
    let f := d.cfg t b z
    have w : f.Works := Polaris.works (a.m_adapt _) (unit_direction a hz) (d.frame ..)
    rw [d.generator_scaled o t hz]
    change (f.Rᴴ * f.R) * (a.length z • f.G) + (a.length z • f.G)ᴴ * (f.Rᴴ * f.R) =
      -(eucl z.2 • ((factor a z • f.loss)ᴴ * (factor a z • f.loss)))
    rw [Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      ← smul_add, w.dissipation (d.cfg_clear t hz b), smul_neg,
      Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul (factor a z), smul_smul, factor_eq a hz]
  wave σ := by
    have h : (d.cfg t b z).G * (d.model o).wave σ t b z =
        (ii * (d.cfg t b z).phase σ) • (d.model o).wave σ t b z :=
      gen_right (a.m_adapt _) (unit_direction a hz) (d.frame ..) σ
    rw [d.generator_scaled o t hz, Matrix.smul_mul, h,
      show (d.model o).phase σ t b z = _ * (d.cfg t b z).phase σ from rfl,
      Complex.ofReal_mul, mul_left_comm ii, mul_smul (↑(a.length z) : ℂ), Complex.coe_smul]

end

/-! ### Homogeneous estimates -/

variable [PBun.EmbedAPI]

abbrev Query (Y : Mfd 3) [Pack Y] := (ℝ × Low Y) × PS 3

section
variable [GeoAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read a function of old frame, updated frame, normalized auxiliary
direction, factor, and length. -/
def reader (f : Mat 4 4 → Mat 4 4 → V 3 → ℝ → ℝ → E)
    (t : ℝ) (b : Low Y) (z : PS 3) : E :=
  f (a.m (tx t z.1)) (d.M t z.1 b) (direction a z) (factor a z) (a.length z)

lemma reader_hom (f : Mat 4 4 → Mat 4 4 → V 3 → ℝ → ℝ → E) {k : ℝ}
    (h : ∀ m M v p l, ∀ r : ℝ, f m M v p (r * l) = r ^ k • f m M v p l)
    (cd : ∀ x : Query Y, x.2.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun y : Query Y => d.reader f y.1.1 y.1.2 y.2) x) :
    HomGood₂ k (d.reader f) := by
  have same {t x b u y c} (g : d.Same t x b u y c) η :
      d.reader f t b (x, η) = d.reader f u c (y, η) := by
    simp only [reader, factor, direction, Auxiliary.length, g.old, g.new, g.freq]
  refine RF.homGood₂_of_fixed cd (fun _ _ _ _ _ _ => same (d.same_period ..) _) ?_
    2 (fun _ _ ht hu _ _ _ => same (d.same_tail ht hu _ _) _)
    d.δ (fun _ _ hb hc _ _ _ => same (d.same_far hb hc _ _) _)
  intro t b x ξ _ r hr
  simp only [reader, direction, factor, Auxiliary.length, a.ξ_smul, eucl_smul,
    abs_of_pos hr, mul_div_mul_left _ _ hr.ne', mul_inv_rev, mul_smul,
    inv_smul_smul₀ hr.ne']
  exact h ..

lemma reader_zero (f : Mat 4 4 → Mat 4 4 → V 3 → ℝ → E)
    (cd : ∀ x : Query Y, x.2.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun y : Query Y => f (a.m (tx y.1.1 y.2.1)) (d.M y.1.1 y.2.1 y.1.2)
        (direction a y.2) (factor a y.2)) x) :
    HomGood₂ 0 (fun t b z => f (a.m (tx t z.1)) (d.M t z.1 b) (direction a z) (factor a z)) :=
  d.reader_hom (fun m M v p _ => f m M v p) (by intros; simp) cd

end

section
variable (x : Query Y) (hx : x.2.2 ≠ 0)
include hx

omit [PBun.EmbedAPI] in
lemma cd_length : ContDiffAt ℝ ∞ (fun y : Query Y => a.length y.2) x := by
  exact (cd_eucl (a.ξ_ne x.2.1 hx)).comp x
    (f := fun y : Query Y => a.ξ y.2.1 y.2.2)
    (a.ξ_cd.comp contDiff_snd).contDiffAt

omit [PBun.EmbedAPI] in
lemma cd_factor : ContDiffAt ℝ ∞ (fun y : Query Y => factor a y.2) x := by
  have p := eucl_pos hx
  exact ((cd_length (a := a) x hx).div
    ((cd_eucl hx).comp x (f := fun y : Query Y => y.2.2) contDiffAt_snd.snd) p.ne').sqrt
    (div_pos (length_pos a hx) p).ne'

lemma params :
    Params (fun y : Query Y => a.m (tx y.1.1 y.2.1)) (fun y => d.M y.1.1 y.2.1 y.1.2)
      (fun y => direction a y.2) x :=
  ⟨a.m_adapt _, d.frame .., direction_ne a hx,
    (a.m_cd.comp (contDiff_fst.fst.tx contDiff_snd.fst)).contDiffAt,
    (d.M_cd contDiff_fst.fst contDiff_snd.fst contDiff_fst.snd).contDiffAt,
    ((cd_length (a := a) x hx).inv (length_pos a hx).ne').smul (a.ξ_cd.comp contDiff_snd).contDiffAt⟩

end

section
variable [GeoAPI]

lemma phase_hom (σ) : HomGood₂ 1 (d.plan.phase σ) := by
  dsimp only [plan, cfg]
  exact d.reader_hom (fun _ M v _ l => l * phi M σ v)
    (fun _ _ _ _ _ _ => by simp [mul_assoc])
    (fun x hx => (cd_length (a := a) x hx).mul ((d.params x hx).cd_phi σ))

variable [FeedbackAPI] [PrimitivesAPI]

lemma wave_hom (σ) : HomGood₂ 0 (d.plan.wave σ) := by
  dsimp only [plan, cfg]
  exact d.reader_zero (fun m M v _ => right m M v σ)
    (fun x hx => (d.params x hx).cd_right σ)

lemma damp_hom (j) : HomGood 0 (d.plan.damp j) := by
  dsimp only [plan, cfg]
  exact (d.reader_zero (fun m _ v _ => damp m v j)
    (fun x hx => (d.params x hx).cd_damp j)).freeze 0

lemma R_hom : HomGood₂ 0 d.plan.R := by
  dsimp only [plan, cfg]
  exact d.reader_zero (fun m M v _ => (config m M v).R)
    (fun x hx => (d.params x hx).smooth.R (d.clear _ _ _ (unit_direction a hx)))

lemma Rinv_hom : HomGood₂ 0 d.plan.Rinv := by
  dsimp only [plan, cfg]
  exact d.reader_zero (fun m M v _ => (config m M v).inv)
    (fun x hx => (d.params x hx).smooth.inv (d.clear _ _ _ (unit_direction a hx)))

lemma D_hom : HomGood₂ 0 d.plan.D := by
  dsimp only [plan, cfg]
  exact d.reader_zero (fun m M v p => p • (config m M v).loss)
    (fun x hx => (cd_factor (a := a) x hx).smul
      ((d.params x hx).smooth.loss (d.clear _ _ _ (unit_direction a hx))))

end

/-! ### Synchronization -/

open Pack

omit [PBun.EmbedAPI] in
lemma direction_move {i j} {z : PS 3} (h : Overlap i j 1 z.1) :
    rotate (a.rot i j z.1) (direction a (jumpP i j z)) = direction a z := by
  rw [direction, direction, map_smul, a.ξ_overlap h, a.length_jump h]

lemma phase_sync (σ t b) (i j : Disk Y) (z : PS 3)
    (h : Overlap i j Rad.buffer z.1) (hz : z.2 ≠ 0) :
    d.plan.phase σ t b (jumpP i j z) = d.plan.phase σ t b z := by
  have h₁ := h.mono Rad.buffer.lt_one.le
  rw [d.phase t (jumpP_ne i j hz), d.phase t hz,
    ← (a.rot_overlap h₁).phi_rotate (d.frame ..), a.ξ_overlap h₁, jumpP_fst,
    d.M_coh t b h]

variable [FeedbackAPI] [PrimitivesAPI]

lemma wave_sync (σ t b) :
    Synced Rad.buffer (a.bundle State) (a.bundle State) (d.plan.wave σ t b) := by
  intro i j z h hz
  have h₁ := h.mono Rad.buffer.lt_one.le
  have e := along_right (a.rot_overlap h₁) (a.m_adapt (tx t (jumpP i j z).1))
    (direction_ne a (jumpP_ne i j hz)) (d.frame t (jumpP i j z).1 b) σ
  rw [direction_move h₁, jumpP_fst, a.m_coh t h₁, d.M_coh t b h] at e
  exact e

omit [PBun.EmbedAPI] in
lemma damp_sync (k t) :
    Synced Rad.buffer (a.bundle State) (a.bundle State) (d.plan.damp k t) := by
  intro i j z h hz
  have h₁ := h.mono Rad.buffer.lt_one.le
  have e := along_damp (a.rot_overlap h₁) (a.m_adapt (tx t (jumpP i j z).1))
    (direction_ne a (jumpP_ne i j hz)) k
  rw [direction_move h₁, jumpP_fst, a.m_coh t h₁] at e
  exact e

end Desk

end

/-! ## Dispersion and spectral hypotheses

In coordinate frequencies at zero low argument the speed is the
usual positive square root, with shift, on each branch.
Uniform lower bounds (for it and the other length) follow also from
the fixed-symbol estimates on their reciprocals.
-/

section

open SmoothBranching.Ultra SmoothBranching.Stat

private lemma elliptic (p : ℝ → PS 3 → ℝ)
    (pos : ∀ t (z : PS 3), z.2 ≠ 0 → 0 < p t z)
    (cd : ∀ z : ℝ × PS 3, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ (fun z => p z.1 z.2) z)
    (per : ∀ t ξ, ξ ≠ 0 → TPer (fun x => p t (x, ξ)))
    (hom : ∀ t x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → p t (x, r • ξ) = r * p t (x, ξ))
    (far : ∀ t u, 2 < |t| → 2 < |u| → p t = p u)
    (t : Hy ℝ) (x ξ : Hy (V 3)) :
    eucl ξ ≲[sharp] p t (x, ξ) := by
  have g : HomGood (-1) (fun t z => (p t z)⁻¹) :=
    RF.homGood_of_fixed (fun z hz => (cd z hz).inv (pos _ _ hz).ne')
      (fun t ξ h x k => congrArg Inv.inv (per t ξ h x k))
      (fun t x ξ h r hr => by rw [hom t x ξ h r hr, mul_inv, Real.rpow_neg_one, smul_eq_mul])
      2 (fun _ _ ht hu _ _ => by rw [far _ _ ht hu])
  by_cases h0 : Ev (ξ = 0)
  · have h : Ev (eucl ξ = 0) := h0.mono fun hh => by rw [hh]; simp [eucl]
    exact .trans (.of_ev_eq h) .zero
  have hn := ev_not.mpr h0
  have hp : Ev (0 < (p t (x, ξ))⁻¹) := hn.mono fun h => inv_pos.mpr (pos _ _ h)
  have q : (p t (x, ξ))⁻¹ ≲[sharp] (eucl ξ)⁻¹ := by
    have e : Ev ((p t (x, ξ))⁻¹ = ‖(p t (x, ξ))⁻¹‖) :=
      hp.mono fun h => (Real.norm_of_nonneg h.le).symm
    refine .trans (.of_ev_eq e) ?_
    simpa only [Real.rpow_neg_one] using g.val t x ξ hn
  simpa only [inv_inv] using q.inv_rev (hp.mono (·.ne'))

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

lemma good_length : LengthGood a.length := by
  have e := a.lengthOK
  have cd (z : ℝ × PS 3) (hz : z.2.2 ≠ 0) :=
    (e.smooth z.2 hz).comp z contDiffAt_snd
  exact {
    hom := e.good
    nonneg := .of_forall fun _ => eucl_nonneg _
    elliptic z := elliptic (fun _ => a.length) (fun _ => e.pos) cd
      (fun _ => e.per) (fun _ => e.hom) (by intros; rfl) 0 z.1 z.2
  }

private lemma macro_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Mat 4 4 → E) (cd : ∀ m, TimeFrame m → ContDiffAt ℝ ∞ f m) :
    Macro (fun t x => f (a.e (tx t x))) := by
  refine RF.macro_of_fixed (contDiff_iff_contDiffAt.mpr fun z => ?_)
    (fun t x k => congrArg f (a.e_per t x k))
    2 (fun _ _ ht hu x => congrArg f ((a.e_tail ht x).trans (a.e_tail hu x).symm))
  exact (cd _ (a.adapt _).toTimeFrame).comp z
    (a.e_cd.comp (contDiff_fst.tx contDiff_snd)).contDiffAt

namespace Desk
variable {a} (d : Desk a) (o : Ops Y)

private lemma dispersion :
    Dispersion (d.model o) (fun t x => F.drift (a.e (tx t x)))
      (fun t x => F.speedForm (a.e (tx t x))) where
  shift := macro_frame a _ (fun _ => F.cd_drift contDiffAt_id)
  form := macro_frame a _ (fun _ => F.cd_speedForm contDiffAt_id)
  symmetric := .of_forall fun _ _ => F.speedForm_symm (a.adapt _).toTimeFrame
  phase := .of_forall fun σ t _ _ h => (d.phase_zero t h σ).trans
    (F.phi_sqrt (a.adapt _).toTimeFrame h σ)
  elliptic t x ξ := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_eucl _)))
      (elliptic (fun t z => Real.sqrt (bil (F.speedForm (a.e (tx t z.1))) z.2 z.2))
        (fun _ _ h => Real.sqrt_pos.mpr (F.speedForm_pos (a.adapt _).toTimeFrame h))
        ?_ ?_ ?_ ?_ t x ξ)
    · intro z h
      have g := F.cd_speedForm (z := z)
        (a.e_cd.comp (contDiff_fst.tx contDiff_snd.fst)).contDiffAt
        (a.adapt _).toTimeFrame
      refine ContDiffAt.sqrt ?_ (F.speedForm_pos (a.adapt _).toTimeFrame h).ne'
      simp only [bil, Matrix.mulVec, dotProduct]
      exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp contDiffAt_snd.snd i).mul
        (ContDiffAt.sum fun j _ => (contDiffAt_matrix.mp g i j).mul
          (contDiffAt_pi.mp contDiffAt_snd.snd j))
    · intro t ξ _ x k
      simp only [a.e_per t x k]
    · intro t x ξ _ r hr
      simp only [bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
    · intro t u ht hu
      simp only [a.e_tail ht, a.e_tail hu]

lemma modes [PBun.EmbedAPI] [GeoAPI] [FeedbackAPI] [LiftAPI] [MaxwellAPI]
    [PrimitivesAPI] : Modes (d.model o) where
  phase := d.phase_hom
  wave := d.wave_hom
  damp := d.damp_hom
  rate j := by
    have hp := F.Fence.rate_pos j
    refine ⟨.of_forall hp, ?_⟩
    change F.Fence.rate j ≐[sharp] 1
    have h : 1 ≤ F.Fence.rate j := by
      change 1 ≤ if j then (2:ℝ) else 1
      split <;> norm_num
    exact ⟨.const _, .of_le (.of_forall zero_le_one) (.of_forall h)⟩
  diagonal := .of_forall fun t _ hz => d.diagonal o t hz
  dispersion := ⟨_, _, d.dispersion o⟩
  length := good_length a

end Desk

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
