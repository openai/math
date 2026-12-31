module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# At the late end

Put t=1/u near the vertex end of the cylinder. In this coordinate the
parallel-transport equations can be solved regularly, up to and through
zero, **with parameters**.

The key is to move the point and its scale by a nonsingular ODE in the
compact chart: `Dₜ(t ξ) = ξ - u L` (which is itself parallel). The
middle slots determine the velocity of the point, the bottom slot that
of `t * scale`. To know the solution continues up to 0, we use
straightening along each generator individually.

Consequences used later:
* smooth continuation of the news itself;
* smooth continuation of the map matching frames, even if the news
  doesn't match.
These continuations are on the cylinder with time variable t; in
particular values at t=0 can still depend on angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Coord Cartan NP NP.G Stage
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Late
open SmoothBranching.Extensions

variable {w : CapWing} {R : ℝ} {z : V 4} {n : V 3} {t : ℝ} {S : Stage}

/-! ## Parallel transport along generators has limits -/

structure Transport (w : CapWing) (R : ℝ) (n : V 3) where
  P : ℝ → Mat 6 6
  top : Mat 6 6
  limit : Tendsto P atTop (𝓝 top)
  first : P 1 = 1
  slope (u) : HasDerivAt P (P u * axisL w R (tx u n)) u

lemma transport [GeometryAPI] (h : Reading w R) (hn : rad n = 1) :
    Nonempty (Transport w R n) := by
  obtain ⟨s⟩ := h.straight
  let T := s.tick n
  have pt u := s.boundary h.toPlate (nz hn) u
  have time u : T u ∈ Ioo 0 topTime := ⟨s.tick_pos h.toPlate (nz hn) u, (pt u).2⟩
  let line a := (a / T 1) • s.point n 1
  let J := Ico 0 topTime
  have ray u : line (T u) = s.point n u := (s.ray h.toPlate (nz hn) u 1).symm
  have face a (ha : a ∈ J) : line a ∈ NP.scri := by
    refine scri_scale (pt 1) (div_nonneg ha.1 (time 1).1.le) ?_
    exact lt_of_eq_of_lt (div_mul_cancel₀ _ (time 1).1.ne') ha.2
  let γ := s.Y ∘ line
  have cd a (ha : a ∈ J) : ContDiffAt ℝ ∞ γ a :=
    (s.cdY' (s.of_face (face a ha))).comp a
      ((contDiffAt_id.div_const _).smul contDiffAt_const)
  let b a := evalOne (pot w (γ a)) (deriv γ a)
  have cb : ContinuousOn b J := fun a ha =>
    (cd_evalOne ((h.clear (s.Y_face (face a ha))).reg.cd.comp a (cd a ha))
      (((cd a ha).fderiv_right le_rfl).clm_apply (contDiffAt_const (c := 1)))).continuousAt.continuousWithinAt
  let L : Mat 6 6 →L[ℝ] Mat 6 6 →L[ℝ] Mat 6 6 := matrixMulB.flip
  obtain ⟨P, e, slope⟩ := exists_homogeneous_ode isPreconnected_Ico
    (L.continuous.comp_continuousOn cb) (Ioo_subset_Ico_self (time 1)) 1
  have val u : γ (T u) = cut w R (tx u n) := by
    simp only [γ, Function.comp_apply, ray, cut_tx]
    exact s.Y_point h.toPlate (nz hn) u
  have h0 : 0 ∈ J := ⟨le_rfl, lt_trans (time 1).1 (time 1).2⟩
  refine ⟨P ∘ T, P 0, (slope 0 h0).continuousWithinAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨s.tends_tick h.toPlate (nz hn),
      .of_forall fun u => Ioo_subset_Ico_self (time u)⟩), e, fun u => ?_⟩
  have hu := Ioo_subset_Ico_self (time u)
  have dt := (s.tick_d h.toPlate (nz hn) u).hasDerivAt
  have dp : HasDerivAt P (P (T u) * b (T u)) (T u) :=
    (slope _ hu).hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds (time u)) Ioo_subset_Ico_self)
  have q : deriv T u • deriv γ (T u) = pd 0 (cut w R) (tx u n) := by
    refine ((d (cd _ hu)).hasDerivAt.scomp u dt).unique ?_
    exact (hasDerivAt_tx_left (d (h.cd_cut (sp_ne (nz hn) u)))).congr_of_eventuallyEq
      (.of_forall val)
  rw [axisL, alongL, ← val, ← q, evalOne_smul, mul_smul_comm]
  exact dp.scomp u dt

/-- Two more parallel columns besides L and E. -/
def anchor (w : CapWing) (R : ℝ) (z : V 4) :=
  (stars w R).ξ z - z 0 • (stars w R).L z

def hook (w : CapWing) (R : ℝ) (z : V 4) :=
  (stars w R).Y z + (2⁻¹ : ℝ) • z 0 • (stars w R).L z

lemma anchor_var {w : S.Ix → CapWing} (h : Story S w R) (hz : sp z ≠ 0) :
    S.Varies (fun i => anchor (w i) R) z :=
  (h.reg_ξ hz).sub ((Varies.id.app 0).smul (h.reg_L hz))

lemma hook_var {w : S.Ix → CapWing} (h : Story S w R) (hz : sp z ≠ 0) :
    S.Varies (fun i => hook (w i) R) z :=
  (h.reg_Y hz).add (.smul .const ((Varies.id.app 0).smul (h.reg_L hz)))

namespace Transport

variable (r : Transport w R n) (h : Reading w R) (hn : rad n = 1)
include h hn

lemma d_adj (u) :
    HasDerivAt (fun t => adj (r.P t)) (-(axisL w R (tx u n) * adj (r.P u))) u := by
  have hs : skew (axisL w R (tx u n)) :=
    skew_evalOne _ (h.table (tx_mem_cyl.mpr hn)).regular.good.1 _
  rw [← neg_mul, ← hs.adj_eq, ← adj_mul]
  have c := hasDerivAt_const u tau
  simpa only [adj, zero_mul, zero_add, mul_zero, add_zero] using
    (c.matrix_mul (r.slope u).matrix_transpose).matrix_mul c

lemma dual (u) : adj (r.P u) * r.P u = 1 := by
  rw [mul_eq_one_comm]
  refine (constancy (f := fun t => r.P t * adj (r.P t)) (fun t => ?_) u 1).trans ?_
  · have g := (r.slope t).matrix_mul (r.d_adj h hn t)
    rwa [mul_neg, mul_assoc, add_neg_cancel] at g
  · rw [r.first, adj_one, one_mul]

lemma record (u) {f : V 4 → V 6}
    (hf : ∀ y ∈ cyl, DifferentiableAt ℝ f y ∧ pd 0 f y + axisL w R y *ᵥ f y = 0) :
    adj (r.P u) *ᵥ f (tx 1 n) = f (tx u n) := by
  have d (t) : HasDerivAt (fun t => r.P t *ᵥ f (tx t n)) 0 t := by
    obtain ⟨hd, e⟩ := hf (tx t n) (tx_mem_cyl.mpr hn)
    have g := (r.slope t).matrix_mulVec (hasDerivAt_tx_left hd)
    rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      add_comm (_ *ᵥ _), e, Matrix.mulVec_zero] at g
  have g := constancy d 1 u
  rw [r.first, Matrix.one_mulVec] at g
  rw [g, Matrix.mulVec_mulVec, r.dual h hn, Matrix.one_mulVec]

lemma record_anchor (u) : adj (r.P u) *ᵥ anchor w R (tx 1 n) = anchor w R (tx u n) := by
  apply r.record h hn
  intro y hy
  refine ⟨d (anchor_var h.fixed (nz hy)).cd, ?_⟩
  have s := h.table hy
  have hl := d s.smooth.cdL
  have dx : DifferentiableAt ℝ (fun z : V 4 => z 0) y := differentiableAt_apply _ _
  unfold anchor axisL
  rw [pd_fun_sub (d s.smooth.cdξ) (dx.fun_smul hl), pd_fun_smul dx hl, pd_proj,
    eq_sub_of_add_eq s.rows.lL, eq_sub_of_add_eq s.rows.lξ, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  simp
  abel

lemma record_hook (u) : adj (r.P u) *ᵥ hook w R (tx 1 n) = hook w R (tx u n) := by
  apply r.record h hn
  intro y hy
  refine ⟨d (hook_var h.fixed (nz hy)).cd, ?_⟩
  have s := h.table hy
  have hl := d s.smooth.cdL
  have dx : DifferentiableAt ℝ (fun z : V 4 => z 0) y := differentiableAt_apply _ _
  unfold hook axisL
  rw [pd_fun_add (d s.smooth.cdY) ((differentiableAt_const (2⁻¹ : ℝ)).fun_smul (dx.fun_smul hl)),
    pd_fun_const_smul, pd_fun_smul dx hl, pd_proj, eq_sub_of_add_eq s.rows.lL,
    eq_sub_of_add_eq s.rows.lY, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp [smul_add]
  abel

lemma record_E (u i) :
    adj (r.P u) *ᵥ (stars w R).E i (tx 1 n) = (stars w R).E i (tx u n) :=
  r.record h hn u fun _ hy => ⟨d ((h.table hy).smooth.cdE i), (h.table hy).rows.lE i⟩

end Transport

/-! ## Nonsingular ODE -/

abbrev State := V 4 × ℝ × Mat 6 6

def launch (w : CapWing) (R : ℝ) (n : V 3) : State :=
  (cut w R (tx 1 n), scale w R (tx 1 n), 1)

def motion (w : CapWing) (R : ℝ) (n : V 3) (z : ℝ × State) : State :=
  let k := adj z.2.2.2 *ᵥ anchor w R (tx 1 n)
  let A := pot w z.2.1
  let v := z.2.2.1⁻¹ • ((coframe A)⁻¹ *ᵥ middle k)
  (v, k 1, z.2.2.2 * evalOne A v)

def path (w : CapWing) (R : ℝ) (n : V 3) (t : ℝ) : State :=
  (odeC (motion w R n)).flow 1 (launch w R n) t

def state (w : CapWing) (R : ℝ) (z : V 4) :=
  path w R (sp z) (z 0)

def Safe (w : CapWing) (R : ℝ) (x : State) := x.1 ∈ w.face R ∧ 0 < x.2.1

variable {x : State}

lemma motion_var [GeometryAPI] {w : S.Ix → CapWing} (h : Story S w R)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N : S.Ix → B → V 3} {b} (hn : S.Varies N b) (hne : N S.o b ≠ 0)
    (hx : Safe (w S.o) R x) (t) :
    S.Varies (fun j (z : B × ℝ × State) => motion (w j) R (N j z.1) z.2) (b, t, x) := by
  have i := Varies.id (S := S) (x := (b, t, x))
  have a := i.snd.snd.fst.andThen (h.reg_pot hx.1)
  have p := i.snd.snd.snd.snd
  have k := (p.post (cd_adj contDiffAt_id)).mv
    (((Varies.const (c := (1 : ℝ))).pack (i.fst.andThen hn)).andThen
      (anchor_var h (sp_ne hne 1)))
  have v := (i.snd.snd.snd.fst.inv hx.2.ne').smul
    (((a.post (cd_coframe contDiffAt_id)).mi
      (h.clear hx.1).reg.good.det_coframe).mv (k.post (cd_middle contDiffAt_id)))
  exact v.pair ((k.app 1).pair (p.mm (a.slotOne v)))

lemma domain [GeometryAPI] (h : Plate w R) (hn : n ≠ 0) (t) (hx : Safe w R x) :
    (t, x) ∈ (odeC (motion w R n)).domain :=
  (((Varies.const (c := n)).pair .id).andThen (motion_var h.fixed .id hn hx t)).cd.of_le
    (show 1 ≤ ∞ by decide)

lemma anchor_slots (h : Reading w R) (hz : z ∈ cyl) :
    middle (anchor w R z) =
      (-(z 0 * scale w R z)) •
        (coframe (pot w (cut w R z)) *ᵥ pd 0 (cut w R) z) ∧
    anchor w R z 1 = scale w R z - z 0 * pd 0 (scale w R) z := by
  rw [anchor, (h.table hz).adapted.ξ, (h.table hz).adapted.L, coframe_mulVec]
  have e : e (pot w (cut w R z)) = frameMid _ :=
    (h.clear (h.map_cut (nz hz))).frame.canon_e
  constructor
  · simp [middle_sub, middle_add, middle_smul, middle_X, smul_smul]
  · simp [e, evalOne, Finset.sum_apply, frameMid, ofMiddle_one, X_one]

namespace Transport

variable (r : Transport w R n)

def trial (t : ℝ) : State :=
  (cut w R (tx t⁻¹ n), t * scale w R (tx t⁻¹ n), r.P t⁻¹)

lemma start : r.trial 1 = launch w R n := by simp only [trial, inv_one, one_mul, r.first]; rfl

variable (h : Reading w R) (hn : rad n = 1)
include h hn

lemma safe (ht : 0 < t) : Safe w R (r.trial t) :=
  ⟨h.map_cut (sp_ne (nz hn) _), mul_pos ht (h.pos_scale (sp_ne (nz hn) _))⟩

lemma speed (ht : 0 < t) :
    HasDerivAt r.trial (motion w R n (t, r.trial t)) t := by
  let z := tx t⁻¹ n
  have hz : z ∈ cyl := tx_mem_cyl.mpr hn
  have ne := nz hz
  have det := (h.table hz).regular.good.det_coframe
  have di : HasDerivAt Inv.inv (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
  have dz := (hasDerivAt_tx_left (d (h.cd_cut ne))).scomp t di
  have dc := (hasDerivAt_id' t).mul ((hasDerivAt_tx_left (d (h.cd_scale ne))).scomp t di)
  have dP := (r.slope _).scomp t di
  obtain ⟨m, b⟩ := anchor_slots h hz
  have coeff : (t * scale w R z)⁻¹ * -(z 0 * scale w R z) = -(t ^ 2)⁻¹ := by
    rw [show z 0 = t⁻¹ from rfl]
    field_simp [(h.pos_scale ne).ne']
  simp only [motion, trial, r.record_anchor h hn]
  rw [m, b, Matrix.mulVec_smul, inv_mulVec_mulVec₀ det, smul_smul, coeff,
    evalOne_smul, mul_smul_comm]
  have c : t * -(t ^ 2)⁻¹ = -z 0 := by
    rw [show z 0 = t⁻¹ from rfl]; field_simp
  rw [one_mul, smul_eq_mul, ← mul_assoc, c, neg_mul, ← sub_eq_add_neg] at dc
  exact dz.prodMk (dc.prodMk dP)

variable [GeometryAPI]

lemma tends :
    ∃ c : ℝ, 0 < c ∧ Tendsto r.trial (𝓝[>] 0) (𝓝 (w.v, c, r.top)) := by
  obtain ⟨s⟩ := h.straight
  obtain ⟨c, hc, e⟩ := h.tip
  have pt : Tendsto (fun t => cut w R (tx t⁻¹ n)) (𝓝[>] 0) (𝓝 w.v) := by
    simp only [cut_tx]
    exact (s.tends_cut h.toPlate (nz hn)).comp tendsto_inv_nhdsGT_zero
  have pp := r.limit.comp tendsto_inv_nhdsGT_zero
  refine ⟨c, hc, pt.prodMk_nhds (Tendsto.prodMk_nhds ?_ pp)⟩
  have lit := tendsto_pi_nhds.mp
    ((h.clear (vertex h.toAlbum)).lit.continuousAt.tendsto.comp pt) 1
  rw [e, Pi.smul_apply, X_one, smul_eq_mul, mul_one] at lit
  have pa := (cd_adj (k := ∞) contDiffAt_id).continuousAt.tendsto.comp pp
  have pk := tendsto_pi_nhds.mp (pa.matrix_mulVec
    (tendsto_const_nhds (x := anchor w R (tx 1 n)))) 1
  have g := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul pk).add lit
  rw [zero_mul, zero_add] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hz : tx t⁻¹ n ∈ cyl := tx_mem_cyl.mpr hn
  simp only [Function.comp_apply, id_eq, r.record_anchor h hn]
  rw [anchor, (h.table hz).adapted.ξ, h.ray hz, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, X_one, tx_zero, smul_eq_mul, mul_one, smul_eq_mul, mul_sub,
    ← mul_assoc t t⁻¹, mul_inv_cancel₀ (mem_Ioi.mp ht).ne', one_mul, sub_add_cancel]

lemma positive (ht : 0 < t) :
    (odeC (motion w R n)).Lives 1 (launch w R n) t ∧ path w R n t = r.trial t := by
  have sol : (odeC (motion w R n)).Sol r.trial (Ioi 0) := fun _ hi =>
    ⟨domain h.toPlate (nz hn) _ (r.safe h hn hi), (r.speed h hn hi).hasDerivWithinAt⟩
  rw [path, ← r.start]
  exact ⟨(odeC_good _).lives_of_sol isPreconnected_Ioi sol (mem_Ioi.mpr zero_lt_one) ht,
    (odeC_good _).eq_of_sol isPreconnected_Ioi sol (mem_Ioi.mpr zero_lt_one) ht⟩

lemma finish :
    (odeC (motion w R n)).Lives 1 (launch w R n) 0 ∧
      ∃ c : ℝ, 0 < c ∧ path w R n 0 = (w.v, c, r.top) := by
  obtain ⟨c, hc, tic⟩ := r.tends h hn
  let x : State := (w.v, c, r.top)
  have g := odeC_good (motion w R n)
  have nb := g.isOpen_flowSet.mem_nhds (x := (0, x, 0))
    (g.lives_refl (x := x) (domain h.toPlate (nz hn) _ ⟨vertex h.toAlbum, hc⟩))
  obtain ⟨t, live, ht⟩ := (((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
    (tic.prodMk_nhds tendsto_const_nhds)).eventually nb |>.and self_mem_nhdsWithin).exists
  obtain ⟨l, eq⟩ := r.positive h hn ht
  have end_ := g.lives_trans l (show (odeC (motion w R n)).Lives t (path w R n t) 0 by
    rw [eq]; exact live)
  have c0 := (g.continuousOn (g.sol_flow 1 (launch w R n))).continuousAt
    ((g.isOpen_life _ _).mem_nhds end_)
  exact ⟨end_, c, hc, tendsto_nhds_unique (c0.continuousWithinAt (s := Ioi 0))
    (tic.congr' (eventually_mem_nhdsWithin.mono fun _ hu => (r.positive h hn hu).2.symm))⟩

end Transport

section
variable [GeometryAPI]

lemma path_valid (h : Reading w R) (hn : rad n = 1) (ht : 0 ≤ t) :
    (odeC (motion w R n)).Lives 1 (launch w R n) t ∧ Safe w R (path w R n t) := by
  obtain ⟨r⟩ := transport h hn
  rcases ht.eq_or_lt with e | lt
  · subst t
    obtain ⟨l, c, hc, d⟩ := r.finish h hn
    rw [d]
    exact ⟨l, vertex h.toAlbum, hc⟩
  · obtain ⟨l, d⟩ := r.positive h hn lt
    rw [d]
    exact ⟨l, r.safe h hn lt⟩

lemma state_var {w : S.Ix → CapWing} (h : Story S w R) (k : Reading (w S.o) R)
    (hz : z ∈ cyl) (ht : 0 ≤ z 0) :
    S.Varies (fun i => state (w i) R) z := by
  have space := (Varies.id (S := S) (x := z)).space
  have tx := (Varies.const (c := (1 : ℝ))).pack space
  have ne := sp_ne (nz hz) 1
  have l : S.Varies (fun i y => (1, launch (w i) R (sp y), y 0) : S.Ix → V 4 → ℝ × State × ℝ) z :=
    .pair .const (.pair ((tx.andThen (h.reg_cut ne)).pair (.pair (tx.andThen (h.reg_scale ne)) .const))
      (.app .id 0))
  refine (l.solve (v := fun i y => motion (w i) R (sp y)) (path_valid k hz ht).1 ?_).1
  intro t hu
  exact motion_var h space (nz hz) (path_valid k hz ((le_min zero_le_one ht).trans hu.1)).2 t

end

/-! ## Calculus on the reciprocal cylinder -/

def one (z : V 4) := tx 1 (sp z)
def flip (z : V 4) := tx (z 0)⁻¹ (sp z)

lemma flip_mem (hz : z ∈ cyl) : flip z ∈ cyl := tx_mem_cyl.mpr hz

lemma flip_cd (ht : 0 < z 0) : ContDiffAt ℝ ∞ flip z :=
  (Varies.pack ((Varies.id (S := trivialStage)).app 0 |>.inv ht.ne')
    (Varies.id.space)).cd

lemma one_var : S.Varies (fun _ => one) z :=
  .pack .const (Varies.id.space)

lemma one_ne (hz : z ∈ cyl) : sp (one z) ≠ 0 := sp_ne (nz hz) _

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma da_slice (hz : z ∈ cyl) {f : V 4 → F} (hf : DifferentiableAt ℝ f z) (i) :
    da i f z = pd i (f ∘ fun n => tx (z 0) (dir n)) (sp z) := by
  have d := differentiableAt_dir (nz hz)
  have e : pd i dir (sp z) = (fun j => q z j i) :=
    congrArg (fun M => M.col i) (jac_screen hz)
  rw [pd_comp _ ((differentiableAt_const _).tx d), dir_eq hz, tx_sp,
    pd_tx (differentiableAt_const _) d, pd_const, e]
  · rfl
  · rwa [dir_eq hz, tx_sp]

lemma da_sync {f g : V 4 → F} {y : V 4} (hz : z ∈ cyl) (hn : sp y = sp z)
    (df : ContDiffAt ℝ ∞ f z) (dg : ContDiffAt ℝ ∞ g y)
    (e : ∀ n, rad n = 1 → f (tx (z 0) n) = g (tx (y 0) n)) (i) :
    da i f z = da i g y := by
  have hy : y ∈ cyl := mem_cyl.mpr (by rw [hn]; exact hz)
  rw [da_slice hz (d df), da_slice hy (d dg), hn]
  apply Filter.EventuallyEq.pd_eq
  exact (eventually_ne_nhds (nz hz)).mono fun _ h => e _ (rad_dir h)

lemma da_flip {f g : V 4 → F} (hz : z ∈ cyl) (ht : 0 < z 0)
    (df : ContDiffAt ℝ ∞ f z) (dg : ContDiffAt ℝ ∞ g (flip z))
    (e : ∀ y ∈ cyl, 0 < y 0 → f y = g (flip y)) (i) :
    da i f z = da i g (flip z) := by
  apply da_sync hz (by rw [flip, sp_tx]) df dg
  intro n hn
  rw [e _ (tx_mem_cyl.mpr hn) ht, flip, tx_zero, sp_tx]
  rfl

end

def crest := {z ∈ cyl | z 0 = 0}
def lit := {z ∈ cyl | 0 ≤ z 0}

lemma crest_lit : crest ⊆ lit := fun _ h => ⟨h.1, h.2.ge⟩

lemma pass {P : V 4 → Prop} (hz : z ∈ lit)
    (e : ∀ y ∈ cyl, 0 < y 0 → P y) : ∃ᶠ y in 𝓝 z, P y := by
  have h : Tendsto (fun t => tx t (sp z)) (𝓝[>] (z 0)) (𝓝 z) := by
    simpa only [tx_sp] using
      ((continuous_id'.tx (continuous_const (y := sp z))).tendsto (z 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi _))
  exact h.frequently (eventually_mem_nhdsWithin.frequently.mono fun _ ht =>
    e _ (tx_mem_cyl.mpr hz.1) (hz.2.trans_lt ht))

/-! ## Continued news -/

variable (w R)

def point (z) := (state w R z).1
def bank (z) := (state w R z).2.2

def staff (z) := adj (bank w R z) *ᵥ hook w R (one z)
def fork (i) (z) := adj (bank w R z) *ᵥ (stars w R).E i (one z)
def edge (z) := alongE (pot w) (point w R) z

/-- Hook paired with the angular derivative of E reads out news. -/
def report (z : V 4) : Mat 3 3 := Matrix.of fun i j =>
  q z i j + 2 * pair (staff w R z)
    (da i (fork w R j) z + edge w R z i *ᵥ fork w R j z)

variable {w R} [GeometryAPI]

lemma point_face (h : Reading w R) (hz : z ∈ lit) :
    point w R z ∈ w.face R :=
  (path_valid h hz.1 hz.2).2.1

structure Series (S : Stage) (w : S.Ix → CapWing) (R : ℝ) : Prop extends Story S w R where
  reader : Reading (w S.o) R

omit [GeometryAPI] in
lemma freeze (S : Stage) (h : Reading w R) : Series S (fun _ => w) R := ⟨.static S h.toPlate, h⟩

namespace Series

variable {w : S.Ix → CapWing} (h : Series S w R)
include h

lemma reg_point (hz : z ∈ lit) : S.Varies (fun i => point (w i) R) z :=
  (state_var h.toStory h.reader hz.1 hz.2).fst

lemma reg_bank (hz : z ∈ lit) : S.Varies (fun i => bank (w i) R) z :=
  (state_var h.toStory h.reader hz.1 hz.2).snd.snd

lemma reg_staff (hz : z ∈ lit) : S.Varies (fun i => staff (w i) R) z :=
  ((h.reg_bank hz).post (cd_adj contDiffAt_id)).mv
    (one_var.andThen (hook_var h.toStory (one_ne hz.1)))

lemma reg_fork (hz : z ∈ lit) (j) : S.Varies (fun i => fork (w i) R j) z :=
  ((h.reg_bank hz).post (cd_adj contDiffAt_id)).mv
    (one_var.andThen (h.reg_E (one_ne hz.1) j))

lemma reg_edge (hz : z ∈ lit) (j) : S.Varies (fun i y => edge (w i) R y j) z :=
  ((h.reg_point hz).andThen (h.reg_pot (point_face h.reader hz))).slotOne
    ((h.reg_point hz).ang j)

lemma reg_report (hz : z ∈ lit) : S.Varies (fun i => report (w i) R) z :=
  .mat fun i j => (Varies.sphere.elem i j).add
    (.mul .const ((h.reg_staff hz).duo
      (((h.reg_fork hz j).ang i).add ((h.reg_edge hz i).mv (h.reg_fork hz j)))))

end Series

lemma point_tip (h : Reading w R) (hz : z ∈ crest) : point w R z = w.v := by
  obtain ⟨r⟩ := transport h hz.1
  obtain ⟨_, c, _, e⟩ := r.finish h hz.1
  rw [point, state, hz.2, e]

lemma point_pos (h : Reading w R) (hz : z ∈ cyl) (ht : 0 < z 0) :
    point w R z = cut w R (flip z) := by
  obtain ⟨r⟩ := transport h hz
  rw [point, state, (r.positive h hz ht).2]
  rfl

lemma bank_eq (h : Reading w R) (r : Transport w R (sp z)) (hz : z ∈ cyl) (ht : 0 < z 0) :
    bank w R z = r.P (z 0)⁻¹ := by
  rw [bank, state, (r.positive h hz ht).2]
  rfl

lemma fork_pos (h : Reading w R) (hz : z ∈ cyl) (ht : 0 < z 0) (i) :
    fork w R i z = (stars w R).E i (flip z) := by
  obtain ⟨r⟩ := transport h hz
  rw [fork, bank_eq h r hz ht, one, r.record_E h hz]
  rfl

lemma edge_pos (h : Reading w R) (hz : z ∈ cyl) (ht : 0 < z 0) (i) :
    edge w R z i = axisE w R (flip z) i := by
  rw [edge, alongE, point_pos h hz ht,
    da_flip hz ht ((freeze trivialStage h).reg_point ⟨hz, ht.le⟩).cd
      (h.table (flip_mem hz)).cdZ (fun _ => point_pos h)]
  rfl

lemma edge_tip (h : Reading w R) (hz : z ∈ crest) (i) : edge w R z i = 0 := by
  have c := ((freeze trivialStage h).reg_point (crest_lit hz)).cd
  rw [edge, alongE, da_sync hz.1 rfl c (contDiffAt_const (c := w.v))
    (fun n hn => point_tip h ⟨tx_mem_cyl.mpr hn, hz.2⟩),
    da, fderiv_const_apply, zero_apply, evalOne_zero]

lemma report_eq (h : Reading w R) (hz : z ∈ cyl) (ht : 0 < z 0) :
    report w R z = recount w R (flip z) := by
  obtain ⟨r⟩ := transport h hz
  have a : staff w R z = hook w R (flip z) := by
    rw [staff, bank_eq h r hz ht, one, r.record_hook h hz]; rfl
  have u := h.table (flip_mem hz)
  have b := u.basis
  ext i j
  rw [report, Matrix.of_apply, a, edge_pos h hz ht, fork_pos h hz ht,
    da_flip hz ht ((freeze trivialStage h).reg_fork ⟨hz, ht.le⟩ j).cd
      (u.smooth.cdE j) (fun _ hy hp => fork_pos h hy hp j),
    axisE, u.rows.eE, hook]
  have q' : q (flip z) = q z := by rw [q, flip, sp_tx]; rfl
  simp only [pair_add_left, pair_smul_left, pair_sub_right, pair_neg_right,
    pair_smul_right, b.YE, b.LE, b.YL, b.LL, b.YY]
  rw [Cartan.pair_comm, b.YL, Cartan.pair_comm, b.ξY, Cartan.pair_comm, b.ξL,
    screenP, Matrix.of_apply, frequency, Matrix.smul_apply, smul_eq_mul, q']
  ring

/-! ## Continued frame match -/

def target (w v : CapWing) (R : ℝ) (z) :=
  adj (bank v R z) * lens w v R (one z) * bank w R z

variable {v : CapWing}

lemma target_var {w v : S.Ix → CapWing} (h : Series S w R) (k : Series S v R) (hz : z ∈ lit) :
    S.Varies (fun i => target (w i) (v i) R) z :=
  (((k.reg_bank hz).post (cd_adj contDiffAt_id)).mm
    (one_var.andThen (reg_lens h.toStory k.toStory (one_ne hz.1)))).mm (h.reg_bank hz)

lemma target_cd (h : Reading w R) (k : Reading v R) (hz : z ∈ lit) :
    ContDiffAt ℝ ∞ (target w v R) z :=
  (target_var (freeze trivialStage h) (freeze trivialStage k) hz).cd

variable [GAPI]

omit [GeometryAPI] in
lemma matching (h : Reading w R) (k : Reading v R)
    (r : Transport w R n) (s : Transport v R n) (hn : rad n = 1) (u) :
    adj (s.P u) * lens w v R (tx 1 n) * r.P u = lens w v R (tx u n) := by
  let f t := s.P t * lens w v R (tx t n) * adj (r.P t)
  have d (t) : HasDerivAt f 0 t := by
    have a := h.optics k ((tx_mem_cyl (t := t)).mpr hn)
    have g := ((s.slope t).matrix_mul
      (hasDerivAt_tx_left (Report.d a.cd))).matrix_mul (r.d_adj h hn t)
    rw [eq_sub_of_add_eq a.turn, mul_sub, mul_assoc, add_sub_cancel, mul_neg] at g
    simpa only [← mul_assoc, add_neg_cancel] using g
  have e := constancy d 1 u
  simp only [f, s.first, r.first, adj_one, one_mul, mul_one] at e
  rw [e, mul_assoc, mul_assoc _ (adj _), r.dual h hn, mul_one, ← mul_assoc, s.dual k hn, one_mul]

lemma target_pos (h : Reading w R) (k : Reading v R) (hz : z ∈ cyl) (ht : 0 < z 0) :
    target w v R z = lens w v R (flip z) := by
  obtain ⟨r⟩ := transport h hz
  obtain ⟨s⟩ := transport k hz
  rw [target, bank_eq k s hz ht, bank_eq h r hz ht]
  exact matching h k r s hz _

lemma target_self (h : Reading w R) (hz : z ∈ lit) : target w w R z = 1 :=
  tendsto_nhds_unique_of_frequently_eq (target_cd h h hz).continuousAt tendsto_const_nhds
    (pass hz fun _ hy ht => (target_pos h h hy ht).trans (h.flat (flip_mem hy)))

lemma target_lamp (h : Reading w R) (k : Reading v R) (hz : z ∈ lit) :
    target w v R z *ᵥ lamp w (point w R z) = lamp v (point v R z) := by
  have c {w : CapWing} (h : Reading w R) :=
    (h.clear (point_face h hz)).lit.comp z ((freeze trivialStage h).reg_point hz).cd
  refine tendsto_nhds_unique_of_frequently_eq
    ((target_cd h k hz).matrix_mulVec (c h)).continuousAt (c k).continuousAt
    (pass hz fun y hy ht => ?_)
  have hm := flip_mem hy
  simp only [Function.comp_apply, point_pos h hy ht, point_pos k hy ht, target_pos h k hy ht]
  rw [← h.ray hm, ← k.ray hm]
  exact (h.optics k hm).maps.L

lemma target_gauge (h : Reading w R) (k : Reading v R) (hz : z ∈ crest) :
    IsGauge (target w v R z) := by
  have hl := crest_lit hz
  have c := target_cd h k hl
  constructor
  · refine (isOrtho_iff_adj (h := target w v R z)).mpr ?_
    refine tendsto_nhds_unique_of_frequently_eq ((cd_adj c).matrix_mul c).continuousAt
      tendsto_const_nhds (pass hl fun y hy ht => ?_)
    rw [target_pos h k hy ht]
    exact isOrtho_iff_adj.mp (h.optics k (flip_mem hy)).gauge.ortho
  · obtain ⟨a, ha, ea⟩ := h.tip
    obtain ⟨b, _, eb⟩ := k.tip
    have e := target_lamp h k hl
    rw [point_tip h hz, point_tip k hz, ea, eb, Matrix.mulVec_smul] at e
    exact ⟨a⁻¹ * b, by rw [mul_smul, ← e, inv_smul_smul₀ ha.ne']⟩

lemma target_limit (h : Reading w R) (k : Reading v R) (hn : rad n = 1) :
    Tendsto (fun u => lens w v R (tx u n)) atTop
      (𝓝 (target w v R (tx 0 n))) := by
  have hz : tx 0 n ∈ lit := ⟨tx_mem_cyl.mpr hn, le_refl _⟩
  have c := (target_cd h k hz).continuousAt.tendsto.comp
    (((continuous_id'.tx continuous_const).tendsto 0).comp tendsto_inv_atTop_zero)
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hp : 0 < tx u⁻¹ n 0 := inv_pos.mpr hu
  simp only [Function.comp_apply, target_pos h k (tx_mem_cyl.mpr hn) hp, flip,
    tx_zero, sp_tx, inv_inv]

end Late

/-! ## Application: exact matching under radial transport

From the tip one can try to transport the other space's coordinates and
gauge along each straight ray. Along the boundary, we verify a compatibility
condition: if launched with exactly the late lens for that angle then this
transport agrees wherever defined with `(cut, lens)` at finite marks.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def warp (f : ℝ × E → E) (a : ℝ → ℝ) (q : ℝ × E) := deriv a q.1 • f (a q.1, q.2)

variable {f : ℝ × E → E} {a : ℝ → ℝ}

omit [CompleteSpace E] in
lemma warp_cd {t x}
    (ha : ContDiffAt ℝ 2 a t) (hf : ContDiffAt ℝ 1 f (a t, x)) :
    ContDiffAt ℝ 1 (warp f a) (t, x) := by
  have g : ContDiffAt ℝ 1 (deriv a) t :=
    (ha.fderiv_right (show 1 + 1 ≤ 2 by decide)).clm_apply (contDiffAt_const (c := 1))
  exact (g.comp _ contDiffAt_fst).smul (hf.comp (t, x)
    (((ha.of_le (show 1 ≤ 2 by decide)).comp _ contDiffAt_fst).prodMk contDiffAt_snd))

lemma flow_sol {s : ℝ} {x : E} {I : Set ℝ}
    (ha : ∀ t ∈ I, ContDiffAt ℝ 2 a t)
    (hl : MapsTo a I ((odeC f).life s x)) :
    (odeC (warp f a)).Sol ((odeC f).flow s x ∘ a) I := by
  intro t ht
  have g := odeC_good f
  obtain ⟨m, d⟩ := g.sol_flow s x (a t) (hl ht)
  exact ⟨warp_cd (ha _ ht) m,
    d.scomp t ((ha _ ht).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt hl⟩

lemma late_value {z : ℝ → E} (anti : Antitone a) (ha : ∀ u, ContDiffAt ℝ 2 a u)
    (lim : Tendsto a atTop (𝓝 0)) {x} (limz : Tendsto z atTop (𝓝 x))
    (cd : ∀ u, ContDiffAt ℝ 1 f (a u, z u))
    (dz : ∀ u, HasDerivAt z (deriv a u • f (a u, z u)) u)
    (t) (lx : (odeC f).Lives 0 x (a t)) :
    (odeC f).flow 0 x (a t) = z t := by
  have g := odeC_good f
  have n := g.isOpen_flowSet.mem_nhds
    (show (0, x, a t) ∈ (odeC f).flowSet from lx)
  have d := lim.prodMk_nhds (limz.prodMk_nhds (tendsto_const_nhds (x := a t)))
  refine tendsto_nhds_unique_of_eventuallyEq
    ((g.continuousOn_flowMap.continuousAt n).tendsto.comp d) tendsto_const_nhds ?_
  filter_upwards [d.eventually n, eventually_ge_atTop t] with u hl hu
  have m : MapsTo a (Icc t u) ((odeC f).life (a u) (z u)) := fun _ hv =>
    g.uIcc_life (show (odeC f).Lives (a u) (z u) (a t) from hl)
      (Icc_subset_uIcc ⟨anti hv.2, anti hv.1⟩)
  exact (odeC_good _).unique isPreconnected_Icc
    (flow_sol (fun r _ => ha r) m)
    (δ := z) (fun r _ => ⟨warp_cd (ha _) (cd _), (dz r).hasDerivWithinAt⟩)
    (right_mem_Icc.mpr hu) (Evolution.flow_self ..) (left_mem_Icc.mpr hu)

end

abbrev Pairing := V 4 × Mat 6 6

def thread (w : CapWing) (B : Conn) (x : V 4) (z : ℝ × Pairing) : Pairing :=
  cartanField (pot w z.2.1) (evalOne (B (z.1 • x)) x) z.2.2

lemma field_scale (a : Fiber) (c : ℝ) (B H) :
    cartanField a (c • B) H = c • cartanField a B H := by
  have v : cartanVel a (c • B) H = c • cartanVel a B H := by
    simp only [cartanVel, mul_smul_comm, smul_mul_assoc, Matrix.smul_mulVec, middle_smul,
      Matrix.mulVec_smul]
  simp only [cartanField, v, evalOne_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]; rfl

lemma thread_cd {w : CapWing} {B x} {z : ℝ × Pairing}
    (ha : Regular (pot w) 1 z.2.1)
    (hb : ContDiffAt ℝ 1 B (z.1 • x)) :
    ContDiffAt ℝ 1 (thread w B x) z :=
  cd_cartanField (ha.cd.comp z contDiffAt_snd.fst) ha.good.det_coframe
    (cd_evalOne (hb.comp z (contDiffAt_fst.smul contDiffAt_const)) contDiffAt_const)
    contDiffAt_snd.snd

namespace Sheet
variable {w v : CapWing} {R : ℝ}

def model (s : Sheet v R) := Cartan.pullback (pot v) s.Y

variable (s : Sheet v R) [GeometryAPI]

lemma model_regular {x} (hx : x ∈ s.range) (g : Clear v (s.Y x)) :
    Regular s.model ∞ x :=
  g.reg.pullback (s.cdY' hx) (s.detY hx)

variable {n : V 3}

omit [GeometryAPI] in
lemma marking_slope [GaugeAPI] [GAPI] (h : Reading w R) (k : Reading v R)
    (hn : rad n = 1) (t) :
    HasDerivAt (fun u => (cut w R (tx u n), lens w v R (tx u n)))
      (cartanField (pot w (cut w R (tx t n))) (axisL v R (tx t n)) (lens w v R (tx t n))) t := by
  have neat u : tx u n ∈ cyl := tx_mem_cyl.mpr hn
  have a := h.optics k (neat t)
  have dl := hasDerivAt_tx_left (d a.cd)
  rw [eq_sub_of_add_eq a.turn, axisL, alongL] at dl
  have hz := h.table (neat t)
  have hb : skew (axisL v R (tx t n)) :=
    skew_evalOne _ (k.table (neat t)).regular.good.1 _
  have vel := eq_cartanVel (mem_univ t) uniqueDiffWithinAt_univ
    hz.regular.good hb (.of_forall fun u => (h.optics k (neat u)).gauge)
    dl.hasDerivWithinAt
  rw [cartanField, ← vel]
  exact (hasDerivAt_tx_left (d hz.cdZ)).prodMk dl

lemma align [GaugeAPI] [GAPI] (h : Reading w R) (k : Reading v R)
    (hn : rad n = 1) (u)
    (hl : (odeC (thread w s.model (s.point n u))).Lives 0
      (w.v, Late.target w v R (tx 0 n)) 1) :
    (odeC (thread w s.model (s.point n u))).flow 0
      (w.v, Late.target w v R (tx 0 n)) 1 =
      (cut w R (tx u n), lens w v R (tx u n)) := by
  let x := s.point n u
  let a t := s.tick n t / s.tick n u
  have neat t : tx t n ∈ cyl := tx_mem_cyl.mpr hn
  have ne := nz hn
  have pos := s.tick_pos k.toPlate ne u
  have cd t : ContDiffAt ℝ 2 a t := by
    have c : ContDiffAt ℝ ∞ (s.point n) t :=
      (s.cdZ (k.maps t ne).1.1).comp (f := fun t => (fullCap v R).cut t n) t
        ((k.cd_cut₂ t ne).comp (f := fun t => (t, n)) t (contDiffAt_id.prodMk contDiffAt_const))
    exact (((contDiffAt_pi.mp c) 0).of_le (by decide)).div_const _
  have path t : a t • x ∈ NP.scri := by
    rw [← show s.point n t = a t • x from s.ray k.toPlate ne t u]
    exact s.boundary k.toPlate ne t
  have posY t : s.Y (a t • x) = cut v R (tx t n) := by
    rw [← show s.point n t = a t • x from s.ray k.toPlate ne t u,
      s.Y_point k.toPlate ne t, cut_tx]
  have scale t : axisL v R (tx t n) = deriv a t • evalOne (s.model (a t • x)) x := by
    have d1 := ((cd t).differentiableAt (by decide)).hasDerivAt.smul_const x
    have d2 := d (s.cdY' (s.of_face (path t)))
    have e := (d2.hasFDerivAt.comp_hasDerivAt t d1).unique
      ((hasDerivAt_tx_left (d (k.table (neat t)).cdZ)).congr_of_eventuallyEq
        (.of_forall posY))
    rw [model, evalOne_pullback, posY, axisL, alongL, ← e, map_smul, evalOne_smul, jacmat_mulVec]
  let q t := (cut w R (tx t n), lens w v R (tx t n))
  have limz : Tendsto q atTop (𝓝 (w.v, Late.target w v R (tx 0 n))) := by
    obtain ⟨s'⟩ := h.straight
    exact ((s'.tends_cut h.toPlate ne).congr' (.of_forall fun t => (cut_tx ..).symm)).prodMk_nhds
      (Late.target_limit h k hn)
  have lim : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_div] using (s.tends_tick k.toPlate ne).div_const (s.tick n u)
  rw [← show a u = 1 from div_self pos.ne'] at hl ⊢
  refine late_value (f := thread w s.model x) (fun i j hij =>
    div_le_div_of_nonneg_right ((s.tick_anti k.toPlate ne).antitone hij) pos.le)
    cd lim limz (fun t => ?_) (fun t => ?_) u hl
  · exact thread_cd ((h.table (neat t)).regular.of_le (by decide))
      ((s.model_regular (s.of_face (path t))
        (k.clear (s.Y_face (path t)))).cd.of_le (by decide))
  · change HasDerivAt q (deriv a t • cartanField _ (evalOne (s.model (a t • x)) x) _) t
    rw [← field_scale, ← scale]
    exact marking_slope h k hn t

end Sheet

/-! ## Compactification with parameters -/

lemma recount_dir {w : CapWing} {R} (h : Plate w R) (u) {n} (hn : n ≠ 0) :
    recount w R (tx u (dir n)) = recount w R (tx u n) := by
  have g {n} (hn : n ≠ 0) :=
    hasDerivAt_tx_left (d (h.fixed.reg_surface (sp_ne hn u)).cd)
  refine (g (nz (rad_dir hn))).unique
    ((g hn).congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp only [surface, Function.comp_apply, unitize, tx_zero, sp_tx, dir_eq (rad_dir hn)]

theorem compactify [ADS.Box.NewsAPI] [Static.API] [SecondAPI]
    [CurvatureAPI] [GeometryAPI] [GAPI]
    {X : Type} [TopologicalSpace X] {r} {a : Car X} (h : a.Ready r) (b) :
    Compactifies (fun x => (a.full b x).news) := by
  have k x := read (actual h b x)
  refine ⟨fun x => Late.report (a.cap b x) a.R ∘ unitize, ?_, ?_⟩
  · intro x z ht hz
    exact (Late.report_eq (k x) (unit_mem hz) ht).trans (by
      rw [Late.flip, unitize, tx_zero, sp_tx, recount_dir (k x).toPlate _ hz]
      exact ((k x).news_eq (sp_ne hz _)).symm)
  · intro x z ht hz
    exact ((Varies.unit hz).andThen
      ((Late.Series.mk (narrative h b x) (k x)).reg_report
        ⟨unit_mem hz, ht.ge⟩)).slice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
