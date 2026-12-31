module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.GreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Geometry of the vertex

Predicates on metric and other disk fields (`Wild`: symmetry, smoothness
and some order of vanishing at the wall; `Good`: also periodic).
Basic corner calculus and wall conditions. Shifts, inversion,
conjugation.

Also the compact operators at AdS and their effect on such fields.
And infinitesimal motions: action through weighted Lie derivative.
In particular:

* Commuting with L, M, N.
* Action on open legs. Uses the fact that our notion of normal leg
  is invariant enough: we don't require e.g. exact radial gauge.
* Corresponding action on the corner. Writing the field as the
  defining function cubed times a smooth field, the latter transforms
  in a simple way; restrict to the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open RSec hiding Free
open Filter MeasureTheory Ext Cal
open WAction hiding N
open Ext.EE.Spot
open Collar (z)
open FG hiding wall
open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise

variable [Collar.Theory] [WAction.Theory] [FG.Theory]

variable {m n : ℕ} {h k : TDisk} {x : V 4}

theorem zin (a : 0 < z x) : x ∈ tube := defZ_nonneg.mp a.le

theorem zin0 (a : z x = 0) : x ∈ tube := defZ_nonneg.mp a.ge

theorem wall_in (p : cyl) : cylMap p ∈ tube := zin0 (defZ_cylMap p)

theorem side_tube (x : V 4) : ∀ᶠ y in side x, y ∈ tube :=
  side_pos.mono fun _ => zin

theorem wall_unit (p : cyl) : p.2.1 ⬝ᵥ p.2.1 = 1 := p.2.2

theorem zNice (x : V 4) : nice z x := Collar.nice_z x

theorem mu_eq : volB = baseVol ℂ := by funext x; simp [baseVol, volB]

theorem muVol (x : V 4) : IsVolumeAt baseB volB x := by
  rw [mu_eq]; exact FG.Theory.volume_base x

structure Wild (n : ℕ) (h : TDisk) : Prop where
  sym (x : V 4) : x ∈ tube → SymAt h x
  order (x : V 4) : x ∈ tube → OrderM n h x

def Loop {E : Type} (f : V 4 → E) :=
  Set.EqOn (shiftT (2*π) f) f tube

structure Good (n : ℕ) (h : TDisk) : Prop extends Wild n h where
  loop : Loop h

namespace Wild

theorem nice (a : Wild n h) (x : V 4) (hx : x ∈ tube) : niceM h x := (a.sym x hx).nice

theorem of_sym (hs : ∀ x ∈ tube, SymAt h x) : Wild 0 h :=
  ⟨hs, fun x hx => .of_nice (hs x hx).nice⟩

theorem mono (a : Wild n h) (he : m ≤ n) : Wild m h :=
  ⟨a.sym, fun x hx => (a.order x hx).mono he⟩

theorem add (a : Wild n h) (b : Wild n k) : Wild n (h+k) :=
  ⟨fun x e => (a.sym x e).add (b.sym x e), fun x e => (a.order x e).add (b.order x e)⟩

theorem sub (a : Wild n h) (b : Wild n k) : Wild n (h-k) :=
  ⟨fun x e => (a.sym x e).sub (b.sym x e), fun x e => (a.order x e).sub (b.order x e)⟩

theorem weight (a : Wild n h) {c : V 4 → ℂ} (b : ∀ x ∈ tube, Cal.nice c x) :
    Wild n (fun x => c x • h x) :=
  ⟨fun x e => (a.sym x e).smul (b x e),
    fun x e => by simpa using (a.order x e).smul (.of_nice (b x e))⟩

end Wild

namespace Good

theorem mono (a : Good n h) (he : m ≤ n) : Good m h :=
  ⟨a.toWild.mono he, a.loop⟩

theorem local_disk (a : Good n h) : TLocal h :=
  ⟨fun x hx => (niceM_real.mp (a.nice x hx)).contDiffAt, fun x hx => (a.sym x hx).isSymm, a.loop⟩

theorem add (a : Good n h) (b : Good n k) : Good n (h+k) :=
  ⟨a.toWild.add b.toWild, fun _ e => congrArg₂ (·+·) (a.loop e) (b.loop e)⟩

theorem sub (a : Good n h) (b : Good n k) : Good n (h-k) :=
  ⟨a.toWild.sub b.toWild, fun _ e => congrArg₂ (·-·) (a.loop e) (b.loop e)⟩

theorem smul (a : Good n h) (c : ℂ) : Good n (c • h) :=
  ⟨a.weight fun _ _ => nice_const c, fun _ e => congrArg (c • ·) (a.loop e)⟩

end Good

theorem mild (a : Gentle h) : Good 0 h :=
  ⟨.of_sym fun x e => ⟨a.nice x e, a.symm_near x e⟩, a.per⟩

theorem mild_of_normal (a : Normal h) : Gentle h :=
  ⟨a.toTLocal, a.nice, a.symm_near, fun p => (a.quiet p).soft, a.tf⟩

def Leading (h : TDisk) :=
  ∀ p : cyl, LeadTF baseB h (cylMap p)

def wpt (t : ℝ) (w : V 3) (e : w ⬝ᵥ w = 1) : cyl := (t, ⟨w,e⟩)

theorem ld (a : Normal h) : Leading h := fun p =>
  Here.leadTF (t := p.1) (w := p.2.1)
    (.of_forall fun t w e => a.quiet (wpt t w e))
    (.of_forall fun t w e => a.tf (wpt t w e)) side_base
    (.of_forall fun _ _ _ => radial_base) (a.nice _ (wall_in p))

theorem good (a : Normal h) : Good 3 h := by
  have b := mild (mild_of_normal a)
  refine ⟨⟨b.sym, fun x e => ?_⟩, a.per⟩
  by_cases q : z x = 0
  · obtain ⟨p, rfl⟩ := mem_range_cylMap.mpr q
    exact (ld a p).order
  · exact .of_ne q (b.nice x e) _

theorem Good.gentle (a : Good n h)
    (b : ∀ p : cyl, Soft h p.1 p.2.1)
    (c : ∀ p : cyl, CubicTF baseB h p.1 p.2.1) : Gentle h :=
  ⟨a.local_disk, a.nice, fun x e => (a.sym x e).2, b, c⟩

theorem Good.normal (a : Good n h)
    (b : ∀ p : cyl, Quiet h p.1 p.2.1)
    (c : ∀ p : cyl, CubicTF baseB h p.1 p.2.1) : Normal h :=
  ⟨a.local_disk, a.nice, fun x e => (a.sym x e).2, b, c⟩

theorem Good.normal_of_ld (a : Good n h) (e : Leading h) : Normal h :=
  a.normal (fun p => ((e p).quiet (wall_unit p) side_base radial_base).1)
    (fun p => ((e p).quiet (wall_unit p) side_base radial_base).2)

theorem gentle_add (a : Gentle h) (b : Gentle k) : Gentle (h+k) :=
  ((mild a).add (mild b)).gentle
    (fun p => (a.soft p).add (b.soft p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))
    (fun p => (a.tf p).add (b.tf p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))

theorem gentle_sub (a : Gentle h) (b : Gentle k) : Gentle (h-k) :=
  ((mild a).sub (mild b)).gentle
    (fun p => (a.soft p).sub (b.soft p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))
    (fun p => (a.tf p).sub (b.tf p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))

theorem normal_add (a : Normal h) (b : Normal k) : Normal (h+k) :=
  ((good a).add (good b)).normal
    (fun p => (a.quiet p).add (b.quiet p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))
    (fun p => (a.tf p).add (b.tf p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p)))

theorem normal_smul (a : Normal h) (c : ℂ) : Normal (c • h) :=
  ((good a).smul c).normal (fun p => (a.quiet p).smul (a.nice _ (wall_in p)) c)
    (fun p => (a.tf p).smul (a.nice _ (wall_in p)) c)

theorem wall_zero (a : Normal h) : wall h = 0 :=
  funext fun p => (a.quiet p).wall

theorem wall_base (p) : wall baseB p = edge p := by
  unfold wall FG.wall
  rw [gamma_tg, pack_base zero_abs (wall_unit p), tg_border]
  simp [edge, Collar.tang, Collar.co, sub_eq_add_neg, add_comm]

theorem edge_symm (p) : (edge p).IsSymm := by
  rw [← wall_base]
  exact side_base.wall (wall_unit p)

theorem edge_sq (p) : edge p * edge p = 1 := by
  let n := Collar.nn p.2.1
  have : n*n = n := by simp [n, Collar.nn, Matrix.vecMulVec_mul_vecMulVec, wall_unit]
  have e : (1-n-n)*(1-n-n) = 1 := by
    simp only [sub_mul, mul_sub, this, mul_one, one_mul]
    abel
  have d : edge p = (algebraMap ℝ ℂ).mapMatrix (1-n-n) := rfl
  rw [d]
  rw [← map_mul, e, map_one]

theorem edge_inv (p) : (edge p)⁻¹ = edge p := Matrix.inv_eq_left_inv (edge_sq p)

theorem tr_pair {a : CM 3} (s : a.IsSymm) (b) :
    (a * b).trace = EE.pair a b := by
  conv_lhs => rw [← s.eq]
  simp [Matrix.trace, Matrix.mul_apply, EE.pair]
  rw [Finset.sum_comm]

theorem cm_pos : Cm cyl ∞ (fun p => (p.1, p.2.1)) := by
  have h := (cd_cylMap (k := ∞)).cm
  exact h.postcomp ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk contDiff_sp)

theorem cm_coef (a : Gentle h) (n : ℕ) :
    Cm cyl ∞ (fun p => coef n h p.1 p.2.1) :=
  fun p => (cm_pos p).postcomp
    (niceJointM_real.mp (nice_coef (a.nice _ (wall_in p)) n)).contDiffAt
theorem corner_cont (a : Gentle h) : Continuous (corner h) :=
  (cm_coef a 3).continuous

theorem wall_cont (a : Gentle h) : Continuous (wall h) := by
  simpa only [coef_zero] using! (cm_coef a 0).continuous

theorem corner_add (a : Gentle h) (b : Gentle k) : corner (h+k) = corner h + corner k :=
  funext fun p => coef_add (a.nice _ (wall_in p)) (b.nice _ (wall_in p)) 3

theorem corner_sub (a : Gentle h) (b : Gentle k) : corner (h-k) = corner h - corner k :=
  funext fun p => coef_sub (a.nice _ (wall_in p)) (b.nice _ (wall_in p)) 3

theorem corner_smul (a : Gentle h) (c : ℂ) : corner (c • h) = c • corner h :=
  funext fun p => coef_smul (a.nice _ (wall_in p)) c 3

theorem corner_symm (a : Gentle h) (p) : (corner h p).IsSymm :=
  (SymSide.of_sym ((mild a).sym _ (wall_in p))).coef (wall_unit p) 3

theorem corner_tf (a : Gentle h) (p) : (edge p * corner h p).trace = 0 := by
  have e : EE.pair (wall baseB p)⁻¹ (corner h p) = 0 := a.tf p
  rw [wall_base, edge_inv] at e
  exact (tr_pair (edge_symm p) _).trans e

theorem corner_congr (a : Wild n h) (b : Wild m k) (e : Set.EqOn h k tube) :
    corner h = corner k :=
  funext fun p => coef_side (wall_unit p) (a.nice _ (wall_in p)) (b.nice _ (wall_in p))
    ((side_tube _).mono fun _ a => e a) 3

/-! ## Exact gauges -/

theorem of_global (a : TGood h) : Good 0 h :=
  ⟨.of_sym fun _ _ => ⟨niceM_real.mpr (.of_contDiff a.smooth), Eventually.of_forall a.symm⟩,
    a.toLocal.per⟩

theorem radial (a : TGood h) (b : RSec.Radial h) (p : cyl) : RadialVar3 h p.1 p.2.1 := by
  have u := wall_unit p
  apply radialVar3_side u ((of_global a).nice _ (wall_in p))
  have cn := Collar.nice_radius (show p.2.1 ≠ 0 by intro e; simp [e] at u)
  have cs : ContinuousAt (fun x : V 4 => Collar.radius (sp x)) (cylMap p) :=
    cn.smoothNear.continuousAt.comp (f := sp) (x := cylMap p) continuous_sp.continuousAt
  filter_upwards [side_tube _, (cs.eventually (lt_mem_nhds
    (show 9/10 < Collar.radius p.2.1 by rw [Collar.radius_unit u]; norm_num))).filter_mono
      side_le] with x e f
  exact b x e f

theorem gentle_of_clean (a : TGood h) (b : RSec.Radial h) (c : RSec.Clean h) : Gentle h :=
  (of_global a).gentle
    (fun p => (radial a b p).soft (c _ _ (wall_unit p)).one)
    (fun p => by
      have e := (c p.1 _ (wall_unit p)).tf
      rw [coef_base_odd (wall_unit p) (by decide)] at e
      simpa [CubicTF, EE.pair] using e)

theorem exact_normal (a : Exact h) : Normal h := by
  have g := of_global a.toTGood
  refine g.normal (fun p => ?_) (gentle_of_clean a.toTGood a.radial a.clean).tf
  have u := wall_unit p
  exact ((cleanVar_quiet u nice_base (side_base.wall_ne u (radial3_base u))
    (.of_sym (g.sym _ (wall_in p))) (radial a.toTGood a.radial p)
    (.of_forall fun t w e => congrFun a.fixed (wpt t w e))).mp (a.clean _ _ u)).1

/-! ## Shift and inversion -/

def later (s : ℝ) (x : V 4) : V 4 := tx (x 0 + s) (sp x)

theorem later_add (s) (x) : later s x = x + tx s 0 := congrFun (shiftT_eq s id) x

def J4 : Mat 4 4 := Collar.border (-1)
def rev (x : V 4) := J4 *ᵥ x

def signed := J4.map Complex.ofReal

theorem z_later (s x) : z (later s x) = z x := rfl

theorem later_in (s) (e : x ∈ tube) : later s x ∈ tube := e

theorem rev_tx (t v) : rev (tx t v) = tx t (-v) := by
  change Collar.block 1 0 0 (-1) *ᵥ Collar.put t v = Collar.put t (-v)
  rw [Collar.block_mulVec]; simp [Matrix.neg_mulVec]

theorem sp_rev (x) : sp (rev x) = -sp x := by
  conv_lhs => rw [← tx_sp x, rev_tx]
  rfl

theorem factor_rev (x) : Collar.factor (sp (rev x)) = Collar.factor (sp x) := by
  simp [sp_rev, Collar.factor]

theorem z_rev (x) : z (rev x) = z x :=
  congrArg (· - 1) (factor_rev x)

theorem rev_in (e : x ∈ tube) : rev x ∈ tube :=
  defZ_nonneg.mp ((defZ_nonneg.mpr e).trans_eq (z_rev x).symm)

theorem rev_later (s x) : rev (later s x) = later s (rev x) := by
  rw [← tx_sp x, rev_tx]
  unfold later
  rw [rev_tx]; rfl

theorem sq_J : J4 * J4 = 1 := by
  simp [J4, Collar.border_mul, Collar.border_one]

theorem tr_J : J4ᵀ = J4 := by simp [J4, Collar.border_transpose]

theorem sq_signed : signed * signed = 1 := by
  let c := (algebraMap ℝ ℂ).mapMatrix (m := Fin 4)
  change c J4 * c J4 = _
  rw [← map_mul, sq_J, map_one]

theorem tr_signed : signedᵀ = signed :=
  congrArg (·.map Complex.ofReal) tr_J

theorem invert_eq (h : TDisk) (x) :
    invert h x = signed * h (rev x) * signed :=
  show signedᵀ * h (rev x) * signed = _ from by rw [tr_signed]

theorem wind_rev (x) : Dia.wind x = later π (rev x) := by
  rw [← rev_later, later, rev_tx]; rfl

theorem later_later (s t x) : later t (later s x) = later (s+t) x := by
  simp [later, add_assoc]

theorem shift_eval {E : Type} (s) (f : V 4 → E) (x) : shiftT s f x = f (later s x) := rfl

theorem shift_shift {E : Type} (s t) (f : V 4 → E) :
    shiftT s (shiftT t f) = shiftT (s+t) f := by
  funext x; rw [shift_eval, shift_eval, later_later]; rfl

theorem shift_invert (s h) : shiftT s (invert h) = invert (shiftT s h) := by
  funext x; simp [shift_eval, invert_eq, rev_later]

theorem dag_invert (h) : dag (invert h) = invert (dag h) := by
  funext x
  rw [invert_eq]
  ext
  simp [dag, invert_eq, signed, Matrix.mul_apply]

theorem invert_add (h k) : invert (h+k) = invert h + invert k := by
  funext x; simp [invert_eq, mul_add, add_mul]

theorem invert_smul (c : ℂ) (h) : invert (c • h) = c • invert h := by
  funext x; simp [invert_eq]

/-! ## Pullbacks -/

theorem later_nice (s x) : niceV (later s) x := by
  rw [show later s = (· + tx s 0) from funext (later_add s)]
  exact niceV_real.mpr (.of_contDiff (contDiff_id.add contDiff_const))

theorem rev_nice (x) : niceV rev x := by
  unfold rev
  exact (niceM.const J4).mulVec (g := fun y => y) (fun i => nice_proj i)

theorem jac_later (s x) : Jac (later s) x = 1 := by
  ext i j
  simp [Jac, later_add]
  rw [D_add (nice_proj i) (nice_const _), D_proj, D_const]
  simp [Matrix.one_apply, eq_comm]

theorem jac_rev (x) : Jac rev x = J4 := by
  ext i j
  simp [Jac, rev, Matrix.mulVec, dotProduct]
  rw [D_sum (fun k => (nice_const (J4 i k)).mul (nice_proj k))]
  simp [D_const_mul _ (nice_proj _), D_proj]

theorem det_rev (x) : (Jac rev x).det ≠ 0 := by
  rw [jac_rev]
  have := congrArg Matrix.det sq_J
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem jac_rev' (x) : WAction.jac ℂ rev x = signed := by
  rw [WAction.jac, jac_rev]; rfl

theorem pull_rev (h : TDisk) :
    WAction.pull rev (fun _ => 1) h = invert h := by
  funext x
  rw [WAction.pull, jac_rev']
  rw [one_pow, one_smul]; rfl

theorem jac_later' (s x) : WAction.jac ℂ (later s) x = 1 := by
  rw [WAction.jac, jac_later]
  exact map_one (algebraMap ℝ ℂ).mapMatrix

theorem pull_later (s) (h : TDisk) :
    WAction.pull (later s) (fun _ => 1) h = shiftT s h := by
  funext x; simp [WAction.pull, jac_later', shift_eval]

theorem shift_base (s) : shiftT s baseB = baseB := rfl

theorem j_diag :
    J4 = Matrix.diagonal (fun i => if i = 0 then 1 else -1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [J4, Collar.border, Collar.block, Collar.put_succ, Matrix.diagonal_apply,
      Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  split <;> simp

theorem invert_base : invert baseB = baseB := by
  funext x
  rw [invert_eq]
  let c := (algebraMap ℝ ℂ).mapMatrix (m := Fin 4)
  change c J4 * c (Collar.g (rev x)) * c J4 = c (Collar.g x)
  rw [← map_mul, ← map_mul]
  congr 1
  rw [j_diag]
  unfold Collar.g
  have e : Collar.factor (Collar.tail (rev x)) = Collar.factor (Collar.tail x) :=
    factor_rev x
  rw [e, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr
  funext i; split <;> simp

theorem Wild.shift (a : Wild n h) (s) : Wild 0 (shiftT s h) := by
  rw [← pull_later]
  exact .of_sym fun x e =>
    (a.sym _ (later_in s e)).pull (later_nice s x) (nice_const _)

theorem Wild.inversion (a : Wild n h) : Wild 0 (invert h) := by
  rw [← pull_rev]
  exact .of_sym fun x e =>
    (a.sym _ (rev_in e)).pull (rev_nice _) (nice_const _)

theorem Loop.shift {E : Type} {h : V 4 → E} (a : Loop h) (s) : Loop (shiftT s h) := by
  rw [Loop, shift_shift, add_comm, ← shift_shift]
  exact fun _ e => a (later_in s e)

theorem Loop.inversion (a : Loop h) : Loop (invert h) := by
  rw [Loop, shift_invert]
  intro x e; rw [invert_eq, invert_eq, a (rev_in e)]

theorem lead_at (a : Normal h) (e : z x = 0) : LeadTF baseB h x := by
  obtain ⟨p,rfl⟩ := mem_range_cylMap.mpr e
  exact ld a p

theorem normal_shift (s) (a : Normal h) : Normal (shiftT s h) := by
  have g := good a
  apply Good.normal_of_ld ⟨g.shift s, g.loop.shift s⟩
  intro p
  let x := cylMap p
  have e := FG.Theory.lead_pull (later_nice s x) (by simp [jac_later])
    (nice_const 1) one_ne_zero (.of_forall fun y => by simp [z_later])
    side_base (lead_at a ((z_later s x).trans (defZ_cylMap p)))
  rw [pull_later, pull_later, shift_base] at e
  exact e

theorem normal_invert (a : Normal h) : Normal (invert h) := by
  have g := good a
  apply Good.normal_of_ld ⟨g.inversion, g.loop.inversion⟩
  intro p
  let x := cylMap p
  have e := FG.Theory.lead_pull (rev_nice x) (det_rev x)
    (nice_const 1) one_ne_zero (.of_forall fun y => by simp [z_rev])
    side_base (lead_at a ((z_rev x).trans (defZ_cylMap p)))
  rw [pull_rev, pull_rev, invert_base] at e
  exact e

/-! ## Corner transformations -/

theorem corner_shift (s) (h) : corner (shiftT s h) = wallShift s (corner h) := rfl

theorem rev_pt (y t w) : rev (Collar.pt y t w) = Collar.pt y t (-w) := by
  change rev (tx _ _) = tx t (_ • -w)
  rw [rev_tx, smul_neg]

theorem j_frame (y w) : J4 * Collar.frame y w = Collar.frame y (-w) * J4 := by
  simp [J4, Collar.frame, Collar.border, Collar.block_mul, Matrix.neg_mulVec,
    Matrix.vecMul_neg, Collar.proj, Collar.nn]
  rw [← smul_neg (Collar.rad y), neg_sub]

theorem pack_invert (h y t w) :
    pack (invert h) y t w = signed * pack h y t (-w) * signed := by
  have r : signed * (Collar.frame y w).map (algebraMap ℝ ℂ) =
      (Collar.frame y (-w)).map (algebraMap ℝ ℂ) * signed := by
    simpa only [map_mul] using! congrArg (algebraMap ℝ ℂ).mapMatrix (j_frame y w)
  have s := congrArg Matrix.transpose r
  rw [Matrix.transpose_mul, Matrix.transpose_mul, tr_signed] at s
  simp only [pack, invert_eq, rev_pt, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
  simp only [Matrix.mul_assoc, r]

theorem gamma_invert (h y t w) : gamma (invert h) y t w = gamma h y t (-w) := by
  have s : signed = Matrix.diagonal (fun i => if i = 0 then 1 else -1) := by
    ext i j; simp [signed, j_diag, Matrix.diagonal_apply, apply_ite Complex.ofReal]
  ext
  simp [gamma, pack_invert, s]

theorem coef_invert (h n t w) : coef n (invert h) t w = coef n h t (-w) := by
  simp [coef, gamma_invert]

theorem corner_invert (h t w) : corner (invert h) (t,w) = corner h (t,-w) :=
  coef_invert ..

theorem corner_wind (h p) :
    corner h (Dia.wallWind p) = corner (invert (shiftT π h)) p :=
  (corner_invert (shiftT π h) p.1 p.2).symm

theorem wall_deck (e : PEven h) (p) :
    wall h (Dia.wallWind p) = wall h p := by
  calc
    _ = wall (invert (shiftT π h)) p := (gamma_invert (shiftT π h) 0 p.1 p.2.1).symm
    _ = _ := by
      unfold wall FG.wall gamma
      simp only [pack, pt_zero]
      rw [show Collar.put p.1 p.2.1 = cylMap p from rfl, e (wall_in p)]

theorem corner_deck (a : Gentle h) (e : PEven h) (p) :
    corner h (Dia.wallWind p) = corner h p := by
  have b := (mild a).toWild
  rw [corner_wind, corner_congr (b.shift π).inversion b e]

theorem corner_odd (a : Gentle h) (e : POdd h) (p) :
    corner h (Dia.wallWind p) = -corner h p := by
  have b := mild a
  rw [corner_wind, corner_congr (b.shift π).inversion (b.smul (-1)).toWild
    (by rw [neg_one_smul]; exact e), corner_smul a, neg_one_smul]
  rfl

/-! ## Conjugation -/

theorem dag_add (h k) : dag (h+k) = dag h + dag k := by ext; simp [dag]

theorem dag_neg (h) : dag (-h) = -dag h := by ext; simp [dag]

theorem star_of_sym (a : (h x).IsSymm) : (star h) x = dag h x := by
  ext i j; exact congrArg star (a.apply i j)

theorem Wild.conj (a : Wild n h) : Wild 0 (dag h) :=
  .of_sym fun x e => ⟨scalarMap_conj.niceM_map (a.nice x e),
    (a.sym x e).2.mono fun _ b => b.map _⟩

theorem corner_dag (a : Wild n h) (p) : corner (dag h) p = (corner h p).map star :=
  scalarMap_conj.coef_map (a.nice _ (wall_in p)) 3

theorem dag_base : dag baseB = baseB := by ext; simp [dag, baseB, base]

theorem conj_vol : (starRingEnd ℂ) ∘ volB = volB := by ext; simp [volB]

theorem normal_dag (a : Normal h) : Normal (dag h) := by
  have g : Good 0 (dag h) := ⟨(good a).conj,
    fun _ e => congrArg (·.map star) (a.per e)⟩
  apply g.normal
  · exact fun p => (scalarMap_conj.quiet_map (a.nice _ (wall_in p))).mpr (a.quiet p)
  · rw [← dag_base]
    exact fun p => (scalarMap_conj.cubicTF_map _ (a.nice _ (wall_in p))).mpr (a.tf p)

/-! ## Deck transform -/

def deck (h : TDisk) := invert (shiftT π h)

theorem deck_eq (h x) : deck h x = signed * h (Dia.wind x) * signed := by
  rw [deck, invert_eq, shift_eval, wind_rev]

theorem odd_add (e : POdd h) (f : POdd k) : POdd (h+k) := by
  intro x a
  change invert (shiftT π h + shiftT π k) x = -(h x + k x)
  rw [invert_add, Pi.add_apply, e a, f a]
  simp [add_comm]

theorem odd_smul (e : POdd h) (c : ℂ) : POdd (c • h) := by
  intro x a
  change invert (c • shiftT π h) x = -(c • h x)
  rw [invert_smul, Pi.smul_apply, e a, Pi.neg_apply, smul_neg]

theorem odd_shift (e : POdd h) (s) : POdd (shiftT s h) := by
  rw [POdd, shift_shift, add_comm, ← shift_shift, ← shift_invert]
  exact fun _ a => e (later_in s a)

theorem odd_invert (e : POdd h) : POdd (invert h) := by
  rw [POdd, shift_invert]
  intro x a
  rw [invert_eq, e (rev_in a), Pi.neg_apply, Pi.neg_apply, invert_eq, mul_neg, neg_mul]

theorem odd_dag (e : POdd h) : POdd (dag h) := by
  intro x a
  change invert (dag _) _ = _
  rw [← dag_invert, ← dag_neg]
  exact congrArg (·.map star) (e a)

variable {p : ℕ} {g : TDisk}

theorem regular (x) : Regular z baseB x :=
  WAction.Theory.regular (by decide) (zNice x) metric_base

theorem inside (a : 0 < z x) : Interior z baseB x :=
  WAction.Theory.interior (by decide) (zNice x) metric_base a.ne'

theorem ward (a : 0 < z x) : WardLaws z volB baseB x := (inside a).ward (muVol x)

/-! ## Shift -/

theorem D_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s i) (f : V 4 → E) : D i (shiftT s f) = shiftT s (D i f) := by
  funext x; rw [shiftT_eq, shiftT_eq]
  simp [D_real, fderiv_comp_add_right]

theorem dm_shift (s) (h : TDisk) : dm (shiftT s h) = shiftT s (dm h) := by
  ext x i j k
  exact congrFun (D_shift s i (fun x => h x j k)) x

theorem ddm_shift (s) (h : TDisk) : ddm (shiftT s h) = shiftT s (ddm h) := by
  unfold ddm
  rw [dm_shift]
  funext x i j; exact congrFun (congrFun (dm_shift s (fun x => dm h x j)) x) i

theorem dz_later (s x) : dz ℂ z (later s x) = dz ℂ z x := by
  ext i
  exact congrFun (D_shift s i (fun x => Complex.ofReal (z x))).symm x

theorem ddz_later (s x) : ddz ℂ z (later s x) = ddz ℂ z x := by
  ext i j
  let f : V 4 → ℂ := fun x => Complex.ofReal (z x)
  have e := D_shift s i (D j f)
  rw [← D_shift s j f] at e
  exact congrFun e.symm x

theorem wjet_shift (s) (h : TDisk) (x) :
    wjet z (shiftT s h) x = wjet z h (later s x) := by
  unfold wjet jet
  rw [dm_shift, ddm_shift, z_later, dz_later, ddz_later]
  rfl

theorem data_later (s x) : data z volB baseB (later s x) = data z volB baseB x := by
  unfold data; rw [← wjet_shift]; rfl

theorem L_shift (s h) : L (shiftT s h) = shiftT s (L h) := by
  funext x
  rw [shift_eval]; unfold L dS dT; rw [wjet_shift, data_later]

theorem M_shift (s h k) : M (shiftT s h) (shiftT s k) = shiftT s (M h k) := by
  funext x
  rw [shift_eval]; unfold M d2S d2T; rw [wjet_shift, wjet_shift, data_later]

theorem N_shift (s h k g) : N (shiftT s h) (shiftT s k) (shiftT s g) = shiftT s (N h k g) := by
  funext x
  rw [shift_eval]; unfold N d3S d3T; rw [wjet_shift, wjet_shift, wjet_shift, data_later]

theorem near_inside (a : 0 < z x) : ∀ᶠ y in hood x, 0 < z y :=
  (zNice x).eventually_pos a

set_option backward.isDefEq.respectTransparency.types false in
theorem Wild.wjet (a : Wild m h) (b : Wild n k) (e : Set.EqOn h k tube)
    (hx : x ∈ tube) : WAction.wjet z h x = WAction.wjet z k x := by
  have f : WAction.wjet z h =ᶠ[side x] WAction.wjet z k :=
    side_pos.mono fun y hy => (wjet_slot z y).congr (a.nice _ (zin hy))
      ((near_inside hy).mono fun _ h => e (zin h))
  have u := nice_wjet (zNice _) (a.nice x hx)
  have v := nice_wjet (zNice _) (b.nice x hx)
  have d := defZ_nonneg.mpr hx
  refine Prod.ext (e hx) (Prod.ext
    (funext fun i => side_eqM (u.2 i) (v.2 i) d ?_)
    (funext fun i => funext fun j => side_eqM (u.3 i j) (v.3 i j) d ?_)) <;>
    filter_upwards [f] with y hy <;> simp [Raw.stackJet, Raw.stackM, hy]

theorem Good.wjet_loop (a : Good n h) (hx : x ∈ tube) :
    WAction.wjet z h (later (2*π) x) = WAction.wjet z h x := by
  rw [← wjet_shift]
  exact (a.shift _).wjet a.toWild a.loop hx

/-! ## Operators -/

theorem L_slot (x) : Slot x (fun h => L h x) := dS_slot ..

theorem M_slot (k x) : Slot x (fun h => M h k x) := d2S_slot1 ..

theorem N_slot (k g x) : Slot x (fun h => N h k g x) := d3S_slot1 ..

theorem M_swap (h k) : M h k = M k h := d2T_comm ..

theorem N_swap (h k g) : N h k g = N k h g := d3T_comm12 ..

theorem N_last (h k g) : N h k g = N h g k := d3T_comm23 ..

theorem N_cycle (h k g) : N h k g = N k g h := by rw [N_swap, N_last]

theorem L_zero : L 0 = 0 := funext fun x => (L_slot x).zero

theorem wild_mk (a : ∀ x ∈ tube, OrderM n h x)
    (b : ∀ x ∈ tube, ∀ᶠ y in hood x, (h y).IsSymm) : Wild n h :=
  ⟨fun x e => ⟨(a x e).nice, b x e⟩, a⟩

theorem Wild.lin (a : Wild m h) : Wild m (L h) := by
  apply wild_mk
  · exact fun x e => graded_dT .den nice_base det_base_ne (muVol _).nice
      (a.order x e)
  · intro x e
    filter_upwards [(a.sym x e).eventually] with y
    exact (regular y).symm_dT .den volB

theorem Wild.mix (a : Wild m h) (b : Wild n k) : Wild (m+n) (M h k) := by
  apply wild_mk
  · exact fun x e => graded_d2T .den nice_base det_base_ne (muVol _).nice
      (a.order x e) (b.order x e)
  · intro x e
    filter_upwards [(a.sym x e).eventually, (b.sym x e).eventually] with y
    exact (regular y).symm_d2T .den volB

theorem Wild.cub (a : Wild m h) (b : Wild n k) (c : Wild p g) : Wild (m+n+p) (N h k g) := by
  apply wild_mk
  · exact fun x e => graded_d3T .den nice_base det_base_ne (muVol _).nice
      (a.order x e) (b.order x e) (c.order x e)
  · intro x e
    filter_upwards [(a.sym x e).eventually, (b.sym x e).eventually, (c.sym x e).eventually] with y
    exact (regular y).symm_d3T .den volB

theorem Good.lin (a : Good m h) : Good m (L h) :=
  ⟨Wild.lin a.toWild, by
    intro x e
    rw [shift_eval]
    unfold L dS dT
    rw [data_later, a.wjet_loop e]⟩

theorem Good.mix (a : Good m h) (b : Good n k) : Good (m+n) (M h k) :=
  ⟨Wild.mix a.toWild b.toWild, by
    intro x e
    rw [shift_eval]
    unfold M d2S d2T
    rw [data_later, a.wjet_loop e, b.wjet_loop e]⟩

theorem Good.cub (a : Good m h) (b : Good n k) (c : Good p g) : Good (m+n+p) (N h k g) :=
  ⟨Wild.cub a.toWild b.toWild c.toWild, by
    intro x e
    rw [shift_eval]
    unfold N d3S d3T
    rw [data_later, a.wjet_loop e, b.wjet_loop e, c.wjet_loop e]⟩

theorem Wild.eq (a : Wild n h) (b : Wild m k) (e : ∀ x, 0 < z x → h x = k x) :
    Set.EqOn h k tube :=
  fun _ s => side_eqM (a.nice _ s) (b.nice _ s) (defZ_nonneg.mpr s) (side_pos.mono e)

theorem Wild.zero_on (a : Wild n h) (e : ∀ x, 0 < z x → h x = 0) :
    Set.EqOn h 0 tube :=
  fun _ s => side_eqM (a.nice _ s) (niceM.const 0) (defZ_nonneg.mpr s) (side_pos.mono e)

theorem lin_congr (a : Wild n h) (e : Set.EqOn h k tube) (hx : 0 < z x) :
    L h x = L k x :=
  (L_slot x).congr (a.nice _ (zin hx)) ((near_inside hx).mono fun _ hy => e (zin hy))

theorem cov_rev (e : 0 < z x) :
    Covariant rev (fun _ => 1) z z baseB x volB volB 1 := by
  refine WAction.Theory.covariant (by decide) (rev_nice _) (det_rev _)
    (nice_const 1) one_ne_zero (zNice _) (by rw [z_rev]; exact e.ne')
    (.of_forall fun _ => by simp [z_rev]) metric_base _ _ _ ?_
  have f : volB (rev x) = volB x :=
    congrArg (fun r : ℝ => (r : ℂ)^3) (factor_rev x)
  simp [f]

theorem pull_rev_T (h : TDisk) :
    pullT rev (fun _ => 1) .den 1 h = invert h := by
  funext x
  rw [pullT, jac_rev', Matrix.inv_eq_left_inv sq_signed, tr_signed, invert_eq]
  simp

theorem L_invert (a : Wild m h) (e : 0 < z x) :
    L (invert h) x = invert (L h) x := by
  have y := rev_in (zin e)
  have u := (cov_rev e).dT_pull .den (a.sym _ y)
  simp only [pull_rev, invert_base, pull_rev_T] at u
  exact u

theorem M_invert (a : Wild m h) (b : Wild n k) (e : 0 < z x) :
    M (invert h) (invert k) x = invert (M h k) x := by
  have y := rev_in (zin e)
  have u := (cov_rev e).d2T_pull .den (a.sym _ y) (b.sym _ y)
  simp only [pull_rev, invert_base, pull_rev_T] at u
  exact u

theorem N_invert (a : Wild m h) (b : Wild n k) (c : Wild p g) (e : 0 < z x) :
    N (invert h) (invert k) (invert g) x = invert (N h k g) x := by
  have y := rev_in (zin e)
  have u := (cov_rev e).d3T_pull .den (a.sym _ y) (b.sym _ y) (c.sym _ y)
  simp only [pull_rev, invert_base, pull_rev_T] at u
  exact u

theorem L_dag (a : Wild m h) (e : x ∈ tube) :
    L (dag h) x = dag (L h) x := by
  unfold L
  conv_lhs => rw [← conj_vol, ← dag_base]
  exact scalarMap_conj.dT_map .den volB (zNice _) nice_base
    (a.nice _ e)

theorem M_dag (a : Wild m h) (b : Wild n k) (e : x ∈ tube) :
    M (dag h) (dag k) x = dag (M h k) x := by
  unfold M
  conv_lhs => rw [← conj_vol, ← dag_base]
  exact scalarMap_conj.d2T_map .den volB (zNice _) nice_base
    (a.nice _ e) (b.nice _ e)

theorem N_dag (a : Wild m h) (b : Wild n k) (c : Wild p g) (e : x ∈ tube) :
    N (dag h) (dag k) (dag g) x = dag (N h k g) x := by
  unfold N
  conv_lhs => rw [← conj_vol, ← dag_base]
  exact scalarMap_conj.d3T_map .den volB (zNice _) nice_base
    (a.nice _ e) (b.nice _ e) (c.nice _ e)

/-! ## Free legs -/

theorem hom_add (a : Homogeneous h) (b : Homogeneous k) : Homogeneous (h+k) :=
  ⟨normal_add a.1 b.1, fun x e => by
    rw [(L_slot _).add (a.1.nice _ (zin e)) (b.1.nice _ (zin e)), a.2 x e, b.2 x e, add_zero]⟩

theorem hom_smul (c : ℂ) (a : Homogeneous h) : Homogeneous (c • h) :=
  ⟨normal_smul a.1 c, fun x e => by
    rw [(L_slot _).smul _ (a.1.nice _ (zin e)), a.2 x e, smul_zero]⟩

theorem hom_dag (a : Homogeneous h) : Homogeneous (dag h) :=
  ⟨normal_dag a.1, fun x e => by
    rw [L_dag (good a.1).toWild (zin e)]
    ext; simp [dag, a.2 x e]⟩

theorem hom_shift (s) (a : Homogeneous h) : Homogeneous (shiftT s h) :=
  ⟨normal_shift s a.1, fun x e => by
    rw [L_shift, shift_eval]; exact a.2 _ e⟩

theorem hom_invert (a : Homogeneous h) : Homogeneous (invert h) :=
  ⟨normal_invert a.1, fun x e => by
    rw [L_invert (good a.1).toWild e, invert_eq,
      a.2 _ (e.trans_eq (z_rev x).symm), mul_zero, zero_mul]⟩

theorem as_open (a : Homogeneous h) (b : POdd h) : OpenLeg h := ⟨a.1, b, a.2⟩

theorem open_add (a : OpenLeg h) (b : OpenLeg k) : OpenLeg (h+k) :=
  as_open (hom_add a.homogeneous b.homogeneous) (odd_add a.odd b.odd)

theorem open_smul (c : ℂ) (a : OpenLeg h) : OpenLeg (c • h) :=
  as_open (hom_smul c a.homogeneous) (odd_smul a.odd c)

theorem open_shift (s) (a : OpenLeg h) : OpenLeg (shiftT s h) :=
  as_open (hom_shift s a.homogeneous) (odd_shift a.odd s)

theorem open_invert (a : OpenLeg h) : OpenLeg (invert h) :=
  as_open (hom_invert a.homogeneous) (odd_invert a.odd)

theorem open_dag (a : OpenLeg h) : OpenLeg (dag h) :=
  as_open (hom_dag a.homogeneous) (odd_dag a.odd)

/-! ## Obstruction as Ricci coefficient -/

abbrev cv (x : V 4) := Raw.convertOut .den (data z volB baseB x)

theorem base_metric (x) : EE.IsMetric (baseB x) :=
  metric_base.isMetric

theorem cv_zero (x A) : cv x A = 0 ↔ A = 0 := by
  have v : volB x ≠ 0 := mu_eq ▸ baseVol_ne x
  have f : Function.Injective (cv x) :=
    (sound_data z volB (base_metric x)).injective_convertOut (by decide)
      (fun _ => isUnit_iff_ne_zero.mpr v)
  conv_rhs => rw [← f.eq_iff]
  rw [show cv x 0 = 0 from Raw.convertOut_zero ..]

theorem cv_add (x a b) : cv x (a+b) = cv x a + cv x b := by
  unfold cv Raw.convertOut
  simp only [EE.rev, EE.raise]
  rw [EE.pair_add, mul_add, add_smul, add_sub_add_comm, mul_add, add_mul, smul_add]

theorem L_cv (e : (h x).IsSymm) : L h x = cv x (dN z baseB h x) :=
  convert_dT .den z volB (by decide) (base_metric x) e (FG.Theory.N_base _)

theorem L_eq_zero (e : (h x).IsSymm) : L h x = 0 ↔ dN z baseB h x = 0 := by
  rw [L_cv e, cv_zero]

theorem L_free (a : Homogeneous h) : Set.EqOn (L h) 0 tube :=
  (good a.1).lin.zero_on a.2

theorem vac1 (a : Homogeneous h) : Set.EqOn (dN z baseB h) 0 tube :=
  fun _ e => (L_eq_zero (a.1.symm _ e)).mp (L_free a e)

theorem G (a : OpenLeg h) : Good 3 h := good a.toNormal

theorem Gp (c : PairLeg h k g) : Good 3 g := good c.toNormal

theorem pair2 (a : OpenLeg h) (b : OpenLeg k) (c : PairLeg h k g) :
    Set.EqOn (p2S z volB baseB h k g) 0 tube :=
  ((((G a).mix (G b)).mono (by decide : 3 ≤ _)).add (Gp c).lin).zero_on
    (fun _ e => (add_comm ..).trans (c.eqn _ e))

theorem vac2' (a : OpenLeg h) (b : OpenLeg k) (c : PairLeg h k g) :
    Set.EqOn (p2N z baseB h k g) 0 tube := by
  intro x e
  apply (cv_zero x _).mp
  exact (convert_p2T _ _ _ (by decide) (base_metric x)
    (a.symm _ e) (b.symm _ e) (c.symm _ e) (FG.Theory.N_base x)
    (vac1 a.homogeneous e) (vac1 b.homogeneous e)).symm.trans (pair2 a b c e)

theorem obstruction_eq (h k g A B C) :
    obstruction h k g A B C = p3S z volB baseB h k g C B A := by
  change (_ + _ + _ + _) = N h k g + M h C + M k B + M g A
  rw [M_swap A, M_swap B, M_swap C]
  abel

theorem ric_swap (h k) : d2N z baseB h k = d2N z baseB k h := d2T_comm ..

theorem vac3 (a : OpenLeg h) (b : OpenLeg k) (c : OpenLeg g)
    {A B C u} (ha : PairLeg h k A) (hb : PairLeg h g B) (hc : PairLeg k g C)
    (e : x ∈ tube) (hu : (u x).IsSymm)
    (he : L u x + obstruction h k g A B C x = 0) :
    dN z baseB u x + d3N z baseB h k g x +
      d2N z baseB A g x + d2N z baseB B k x + d2N z baseB C h x = 0 := by
  have s : p3S z volB baseB h k g C B A x = cv x (p3N z baseB h k g C B A x) :=
    convert_p3T _ _ _ (by decide) (base_metric x)
      (a.symm _ e) (b.symm _ e) (c.symm _ e) (hc.symm _ e) (hb.symm _ e)
      (ha.symm _ e) (FG.Theory.N_base _)
      (vac1 a.homogeneous e) (vac1 b.homogeneous e) (vac1 c.homogeneous e)
      (vac2' a b ha e) (vac2' a c hb e) (vac2' b c hc e)
  rw [L_cv hu, obstruction_eq, s, ← cv_add, cv_zero] at he
  rw [ric_swap A, ric_swap B, ric_swap C, ← he]
  unfold p3N p3T d3N d2N
  abel

/-! ## Motions -/

abbrev Vu := V 4 → V 4
abbrev Ru := V 4 → ℝ
abbrev Xc (X : Vu) : V 4 → Fin 4 → ℂ := fun x => Complex.ofReal ∘ X x
abbrev rc (r : Ru) : V 4 → ℂ := Complex.ofReal ∘ r

def denV (X : Vu) (r : Ru) := wLie .den (Xc X) (rc r)

namespace Act
open scoped TensorRing.Gen

variable {X : Vu} {r : Ru} (mtn : Motion X r)
include mtn

theorem xn (x) : niceV X x :=
  niceV_real.mpr (.of_contDiff mtn.smooth_X)

theorem Xn (x) : niceV (Xc X) x :=
  fun i => nice_map (xn mtn x i)

theorem rn (x) : nice (rc r) x :=
  nice_map (nice_real.mpr (.of_contDiff mtn.smooth_r))

theorem rate (x) : Xc X x ⬝ᵥ dz ℂ z x = z x • rc r x := by
  have e : fderiv ℝ z x (X x) = r x * z x := mtn.rate x
  rw [fderiv_eq_sum_D] at e
  unfold Xc dz dotProduct
  simp only [D_map (zNice x)]
  simpa [smul_eq_mul, rc, Complex.real_smul, mul_comm] using congrArg Complex.ofReal e

omit mtn

theorem entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → Matrix (Fin 4) (Fin 4) E} (df : DifferentiableAt ℝ f x)
    (v : V 4) (i j) :
    fderiv ℝ (fun y => f y i j) x v = fderiv ℝ f x v i j := by
  let ev : Matrix (Fin 4) (Fin 4) E →L[ℝ] E :=
    (show (Fin 4 → E) →L[ℝ] E from ContinuousLinearMap.proj j).comp
      (show (Fin 4 → Fin 4 → E) →L[ℝ] _ from ContinuousLinearMap.proj i)
  change fderiv ℝ (ev ∘ f) x v = _
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp x df.hasFDerivAt).fderiv v

include mtn

theorem formula (df : DifferentiableAt ℝ h x) :
    lieCov (Xc X) h x =
      let A := (jacmat X x).map Complex.ofReal
      fderiv ℝ h x (X x) + Aᵀ * h x + h x * A := by
  rw [← Jac_real (xn mtn x)]
  ext i j
  simp only [Matrix.add_apply]
  rw [← entry df, fderiv_eq_sum_D]
  simp [lieCov, EE.lieCov, Jac, dv, dm, Xc, Matrix.mul_apply]
  have d (a b) : D a (fun y => (X y b : ℂ)) x = Complex.ofReal (D a (fun y => X y b) x) :=
    D_map (xn mtn x b) a
  simp only [d, mul_comm, Finset.sum_add_distrib]

theorem vac_bg (x) : wLie .ric X r bg x = 0 := by
  rw [wLie, sub_eq_zero, ← mtn.conformal, ← Jac_real (xn mtn x)]
  ext i j
  simp only [Matrix.add_apply]
  rw [← entry ((contDiff_bg ∞).differentiable (by simp) x), fderiv_eq_sum_D]
  simp [lieCov, EE.lieCov, Jac, dv, dm, Matrix.mul_apply, mul_comm, Finset.sum_add_distrib]

theorem vac_base : vary X r baseB = 0 := by
  funext x
  have n : niceM bg x := niceM_real.mpr (.of_contDiff (contDiff_bg _))
  have v := (scalarMap_algebraMap ℝ ℂ).wLie_map .ric n (xn mtn x) r
  rw [vac_bg mtn] at v
  exact v.trans (by ext; simp)

theorem laws (e : 0 < z x) :
    MotionLaws z volB baseB x (Xc X) (rc r) :=
  (inside e).motion (muVol _) (Xn mtn _) (rn mtn _) (.of_forall (rate mtn))

theorem commuteL (a : Wild n h) (e : 0 < z x) :
    denV X r (L h) x = L (vary X r h) x := by
  have q := (laws mtn e).lie_dT .den (a.sym x (zin e))
  change _ = M (vary X r baseB) h x + _ at q
  rw [vac_base mtn, (M_slot h x).zero, zero_add] at q
  exact q

theorem commuteM (a : Wild m h) (b : Wild n k) (e : 0 < z x) :
    denV X r (M h k) x = M (vary X r h) k x + M h (vary X r k) x := by
  have q := (laws mtn e).lie_d2T .den (a.sym x (zin e)) (b.sym x (zin e))
  change _ = N (vary X r baseB) h k x + _ + _ at q
  rw [vac_base mtn, (N_slot h k x).zero, zero_add] at q
  exact q

theorem commuteN (a : Wild m h) (b : Wild n k) (c : Wild p g) (e : 0 < z x) :
    denV X r (N h k g) x = N (vary X r h) k g x +
      N h (vary X r k) g x + N h k (vary X r g) x :=
  (laws mtn e).lie_d3T .den (a.sym x (zin e)) (b.sym x (zin e)) (c.sym x (zin e))
    (EventuallyEq.of_eq (vac_base mtn))

theorem wild_vary (a : Wild n h) : Wild 0 (vary X r h) :=
  .of_sym fun x e => (a.sym x e).wLie _ (Xn mtn x) (rn mtn x)

theorem ld_vary (a : Wild n h) (b : Leading h) : Leading (vary X r h) :=
  fun p => FG.Theory.lead_lie (defZ_cylMap p) side_base (.of_sym (a.sym _ (wall_in p))) (b p)
    (Xn mtn _) (rn mtn _) (.of_forall (rate mtn))
    (.of_forall fun x _ => congrFun (vac_base mtn) x)

omit mtn

theorem slot (o : Kind) (X r x) : Slot x (fun h => wLie o (Xc X) (rc r) h x) where
  congr a e := by
    cases o <;> simp only [wLie, lieCov, lieDen, dm_congr a e, hood_self e]
  add {h k} a b := by
    have d : dm (h+k) x = dm h x + dm k x := dm_add a b
    cases o <;> simp only [wLie, lieCov, lieDen, d] <;>
      ext <;> simp [EE.lieCov, EE.lieDen] <;> tensor_ring over ℚ
  smul c {h} a := by
    have d : dm (c • h) x = c • dm h x := dm_const_smul c a
    cases o <;> simp only [wLie, lieCov, lieDen, d] <;>
      ext <;> simp [EE.lieCov, EE.lieDen] <;> tensor_ring over ℚ

theorem slotV (X r x) : Slot x (fun h => vary X r h x) := slot ..

theorem slotD (X r x) : Slot x (fun h => denV X r h x) := slot ..

theorem wind_square (x) : Dia.wind (Dia.wind x) = later (2*π) x := by
  simp [later, Dia.wind, two_mul, add_assoc]

include mtn

theorem X_loop : shiftT (2*π) (Xc X) = Xc X := by
  funext x
  rw [shift_eval, ← wind_square]
  unfold Xc
  rw [mtn.wind_X, mtn.wind_X, Matrix.mulVec_mulVec, show Dia.windJac = J4 from rfl,
    sq_J, Matrix.one_mulVec]

theorem r_loop : shiftT (2*π) (rc r) = rc r := by
  funext x
  rw [shift_eval, ← wind_square]
  simp [rc, mtn.wind_r]

theorem dv_loop (x) : dv (Xc X) (later (2*π) x) = dv (Xc X) x := by
  conv_rhs => rw [← X_loop mtn]
  funext i j
  exact congrFun (D_shift _ i (fun x => Xc X x j)).symm x

theorem shift_vary (h) : shiftT (2*π) (vary X r h) = vary X r (shiftT (2*π) h) := by
  funext x
  change wLie .ric (Xc X) (rc r) h (later _ x) = wLie .ric (Xc X) (rc r) _ _
  simp only [wLie, lieCov]
  rw [dv_loop mtn, ← shift_eval (2*π) (Xc X), ← shift_eval (2*π) (rc r),
    X_loop mtn, r_loop mtn, dm_shift]
  rfl

theorem good_vary (a : Good n h) : Good 0 (vary X r h) := by
  refine ⟨wild_vary mtn a.toWild, ?_⟩
  rw [Loop, shift_vary mtn]
  refine (wild_vary mtn (a.shift _)).eq (wild_vary mtn a.toWild) (fun x e => ?_)
  exact ((slotV _ _ _).congr (a.nice _ (zin e))
    ((near_inside e).mono fun _ hy => (a.loop (zin hy)).symm)).symm

theorem normal_vary (a : Normal h) : Normal (vary X r h) :=
  (good_vary mtn (good a)).normal_of_ld (ld_vary mtn (good a).toWild (ld a))

theorem hom_vary (a : Homogeneous h) : Homogeneous (vary X r h) := by
  have g := good a.1
  refine ⟨normal_vary mtn a.1, fun x e => ?_⟩
  rw [← commuteL mtn g.toWild e]
  exact ((slotD _ _ _).congr (g.lin.nice _ (zin e))
    ((near_inside e).mono fun _ hy => L_free a (zin hy))).trans (slotD _ _ _).zero

omit mtn

theorem wind_in (e : x ∈ tube) : Dia.wind x ∈ tube := by
  rw [wind_rev]; exact later_in _ (rev_in e)

theorem wind_nice (x) : niceV Dia.wind x := by
  rw [show Dia.wind = later π ∘ rev from funext wind_rev]
  exact (later_nice π (rev x)).comp (rev_nice x)

theorem wind_diff (x) : DifferentiableAt ℝ Dia.wind x :=
  (niceV_real.mp (wind_nice x)).differentiableAt

theorem wind_jac (x) : jacmat Dia.wind x = J4 := by
  rw [show Dia.wind = later π ∘ rev from funext wind_rev,
    jacmat_comp (niceV_real.mp (later_nice _ _)).differentiableAt
      (niceV_real.mp (rev_nice _)).differentiableAt,
    ← Jac_real (later_nice _ _), ← Jac_real (rev_nice _), jac_later, jac_rev, one_mul]

def castDeck : CM 4 →L[ℝ] CM 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => signed * m * signed
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }

theorem as_deck (h) : deck h = castDeck ∘ h ∘ Dia.wind :=
  funext (deck_eq h)

include mtn

theorem wind_X (x) : fderiv ℝ Dia.wind x (X x) = X (Dia.wind x) := by
  rw [← jacmat_mulVec, wind_jac, mtn.wind_X]; rfl

theorem wind_jacX (x) :
    (jacmat X (Dia.wind x)).map Complex.ofReal * signed =
      signed * (jacmat X x).map Complex.ofReal := by
  have d (x) := (niceV_real.mp (xn mtn x)).differentiableAt
  have e := jacmat_comp (d _) (wind_diff x)
  rw [wind_jac, show X ∘ Dia.wind = rev ∘ X from funext mtn.wind_X,
    jacmat_comp (niceV_real.mp (rev_nice _)).differentiableAt (d _),
    ← Jac_real (rev_nice _), jac_rev] at e
  simpa only [map_mul] using! congrArg (algebraMap ℝ ℂ).mapMatrix e.symm

theorem vary_deck (a : Wild n h) (e : x ∈ tube) :
    deck (vary X r h) x = vary X r (deck h) x := by
  have d := (niceM_real.mp (a.nice _ (wind_in e))).differentiableAt
  have dd := castDeck.hasFDerivAt.comp x
    (d.hasFDerivAt.comp x (wind_diff x).hasFDerivAt)
  rw [← as_deck] at dd
  have der : fderiv ℝ (deck h) x (X x) =
      signed * (fderiv ℝ h (Dia.wind x) (X (Dia.wind x))) * signed := by
    rw [← wind_X mtn x]
    exact DFunLike.congr_fun dd.fderiv (X x)
  have j := wind_jacX mtn x
  have t := congrArg Matrix.transpose j
  rw [Matrix.transpose_mul, Matrix.transpose_mul, tr_signed] at t
  rw [deck_eq]
  change signed * wLie .ric (Xc X) (rc r) h _ * signed =
    wLie .ric (Xc X) (rc r) _ _
  rw [wLie, formula mtn d, wLie, formula mtn dd.differentiableAt]
  simp [der, deck_eq, rc, mtn.wind_r, sub_mul, mul_sub, add_mul, mul_add]
  simp only [← Matrix.mul_assoc, t]
  simp only [Matrix.mul_assoc, j]

theorem open_vary (a : OpenLeg h) : OpenLeg (vary X r h) := by
  apply as_open (hom_vary mtn a.homogeneous)
  intro x e
  have g := (G a).toWild
  change deck (vary X r h) x = _
  rw [vary_deck mtn g e]
  have d : Wild 0 (deck h) := (g.shift π).inversion
  apply side_eqM ((wild_vary mtn d).nice x e) ((wild_vary mtn g).nice x e).neg
    (defZ_nonneg.mpr e)
  refine side_pos.mono fun y hy => ?_
  exact ((slotV _ _ _).congr (d.nice y (zin hy))
    ((near_inside hy).mono fun _ f => a.odd (zin f))).trans
      ((slotV _ _ _).neg (g.nice y (zin hy)))

theorem vary_dag (a : Wild n h) : Set.EqOn (vary X r (dag h)) (dag (vary X r h)) tube := by
  intro x e
  have d := scalarMap_conj.wLie_map .ric (a.nice x e) (Xn mtn x) (rc r)
  rw [show (fun y i => (starRingEnd ℂ) (Xc X y i)) = Xc X by ext; simp [Xc],
    show (fun y => (starRingEnd ℂ) (rc r y)) = rc r by ext; simp [rc]] at d
  exact d

/-! ### Corner evolution -/

omit mtn

theorem shows_eq (p A B) :
    Shows p A B ↔ A = lay 0 p.2.1 B := by
  have e : Shows p A B ↔ box 0 p.2.1 A = Collar.block 0 0 0 B := by
    simp [Shows, box, co_zero]
  rw [e, ← box_lay zero_abs (wall_unit p)]
  exact (box_injective zero_abs (wall_unit p)).eq_iff

theorem show_normal (a : Normal h) (p) :
    Shows p (stripM 3 h (cylMap p)) (corner h p) :=
  (shows_eq ..).mpr ((a.quiet p).strip_lay (wall_unit p)
    (.of_sym ((good a).sym _ (wall_in p))))

include mtn

theorem vary_factor (e : niceM g x) :
    vary X r (fun y => z y ^ 3 • g y) x = z x ^ 3 • varyEdge X r g x := by
  have a := (zNice x).smoothNear.differentiableAt
  have b := (niceM_real.mp e).differentiableAt
  have f : fderiv ℝ (fun y => z y ^ 3) x (X x) =
      3 * r x * z x ^ 3 := by
    rw [fderiv_fun_pow 3 a]
    have d : fderiv ℝ z x (X x) = r x * z x := mtn.rate x
    simp [d]; ring
  change wLie .ric (Xc X) (rc r) _ x =
    z x ^ 3 • (lieCov (Xc X) g x + rc r x • g x)
  let u : V 4 → ℝ := fun y => z y ^ 3
  have u' : DifferentiableAt ℝ u x := a.pow 3
  have du : DifferentiableAt ℝ (fun y => z y ^ 3 • g y) x := u'.smul b
  have dt : fderiv ℝ (fun y => z y ^ 3 • g y) x (X x) =
      z x ^ 3 • fderiv ℝ g x (X x) + (3 * r x * z x ^ 3) • g x := by
    rw [← f]
    exact DFunLike.congr_fun (u'.hasFDerivAt.smul b.hasFDerivAt).fderiv (X x)
  rw [wLie, formula mtn du, formula mtn b]
  simp only [dt, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [rc, Complex.real_smul]
  ring

theorem nice_edge (e : niceM g x) : niceM (varyEdge X r g) x := by
  have w := nice_wLie .ric (Xn mtn x) (nice_const 0) e
  have c : niceM (lieCov (Xc X) g) x := by
    convert w using 1
    ext
    simp [wLie]
  exact c.add (e.smul (rn mtn x))

theorem show_vary (a : Normal h) (p) :
    Shows p (varyEdge X r (stripM 3 h) (cylMap p)) (corner (vary X r h) p) := by
  have q := (good a).order _ (wall_in p)
  have f : stripM 3 (vary X r h) (cylMap p) = varyEdge X r (stripM 3 h) (cylMap p) := by
    apply stripM_factor (nice_edge mtn q.strip)
    filter_upwards [q.eventually] with y u
    exact ((slotV _ _ y).congr u.nice u.eqn).trans (vary_factor mtn u.strip)
  rw [← f]
  exact show_normal (normal_vary mtn a) p

theorem curve (p : cyl) :
    ∃ f : ℝ → cyl, f 0 = p ∧ Tendsto f (𝓝 0) (𝓝 p) ∧
      HasDerivAt (cylMap ∘ f) (X (cylMap p)) 0 := by
  let x := cylMap p
  let v := sp (X x)
  let w := p.2.1
  have e : z x = 0 := defZ_cylMap p
  have d : fderiv ℝ z x (X x) = r x * z x := mtn.rate x
  rw [e, mul_zero, fderiv_eq_sum_D] at d
  rw [Fin.sum_univ_succ] at d
  simp [D_wall e, smul_eq_mul, Collar.put_succ] at d
  have t : v ⬝ᵥ w = 0 := d
  have u : w ⬝ᵥ w = 1 := wall_unit p
  let k := v ⬝ᵥ v
  have k0 : 0 ≤ k := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  let a := fun s : ℝ => (Real.sqrt (1+s^2*k))⁻¹
  let b := fun s : ℝ => a s • (w + s • v)
  have bn (s) : b s ⬝ᵥ b s = 1 := by
    simp [b, dotProduct_add, add_dotProduct, u, t, dotProduct_comm w v,
      smul_dotProduct, dotProduct_smul]
    calc
      _ = (a s)^2 * (1+s^2*k) := by dsimp [k]; ring
      _ = 1 := by
        dsimp [a]
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact inv_mul_cancel₀ (by positivity)
  let c : ℝ → ℝ := fun s : ℝ => p.1 + s * X x 0
  have a' : HasDerivAt a 0 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const k).const_add 1 |>.sqrt (by simp)
      |>.inv (by simp))
  have b' : HasDerivAt b v 0 := by
    simpa [a] using! a'.smul (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w)
  have c' : HasDerivAt c (X x 0) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (X x 0)).const_add (p.1 : ℝ))
  let f : ℝ → cyl := fun s => wpt (c s) (b s) (bn _)
  have fz : f 0 = p :=
    Prod.ext (show c 0 = p.1 by simp [c]) (Subtype.ext (show b 0 = w by simp [a,b]))
  refine ⟨f, fz, ?_, ?_⟩
  · rw [← fz]
    exact c'.continuousAt.tendsto.prodMk_nhds (tendsto_subtype_rng.mpr b'.continuousAt)
  · apply hasDerivAt_pi.mpr
    intro i
    cases i using Fin.cases
    · exact c'
    · exact hasDerivAt_pi.mp b' _

theorem corner_vary (a : Normal h) {p : cyl} (dg : DifferentiableAt ℝ g (cylMap p))
    (e : ∀ᶠ q in 𝓝 p, Shows q (g (cylMap q)) (corner h q)) :
    Shows p (varyEdge X r g (cylMap p)) (corner (vary X r h) p) := by
  let j := stripM 3 h
  have dj := (niceM_real.mp ((good a).order _ (wall_in p)).strip).differentiableAt
  have w : g ∘ cylMap =ᶠ[𝓝 p] j ∘ cylMap := e.mono fun q u =>
    ((shows_eq ..).mp u).trans ((shows_eq ..).mp (show_normal a q)).symm
  have v : g (cylMap p) = j (cylMap p) := w.eq_of_nhds
  have dv : fderiv ℝ g (cylMap p) (X (cylMap p)) =
      fderiv ℝ j (cylMap p) (X (cylMap p)) := by
    obtain ⟨f,z,t,d⟩ := curve mtn p
    rw [← z] at dg dj d ⊢
    exact (dg.hasFDerivAt.comp_hasDerivAt 0 d).unique
      ((dj.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq (t.eventually w))
  have u : varyEdge X r g (cylMap p) = varyEdge X r j (cylMap p) := by
    unfold varyEdge
    rw [formula mtn dg, formula mtn dj, v, dv]
  rw [u]
  exact show_vary mtn a p

theorem corner_vary_dag (a : Normal h) (p) :
    corner (vary X r (dag h)) p = (corner (vary X r h) p).map star := by
  have w := (good a).toWild
  rw [corner_congr (wild_vary mtn w.conj) (wild_vary mtn w).conj (vary_dag mtn w)]
  exact corner_dag (wild_vary mtn w) p

omit mtn

def Tm : Vu := fun _ => Pi.single 0 1

theorem d_later (x) : HasDerivAt (fun s => later s x) (Tm x) 0 := by
  rw [hasDerivAt_pi]
  intro i
  cases i using Fin.cases
  · simpa only [Tm, Pi.single_eq_same] using! ((hasDerivAt_id' (0:ℝ)).const_add (x 0))
  · rename_i i
    simpa only [Tm, Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using!
      hasDerivAt_const (0:ℝ) (sp x i)

theorem later_zero (x) : later 0 x = x := by simp [later]

theorem fixed_T {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
    (d : DifferentiableAt ℝ f x) (e : ∀ s, f (later s x) = f x) :
    fderiv ℝ f x (Tm x) = 0 := by
  rw [← later_zero x] at d
  have h := d.hasFDerivAt.comp_hasDerivAt 0 (d_later x)
  rw [show f ∘ _ = (fun _ : ℝ => f x) from funext e, later_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem jac_tm (x) : jacmat Tm x = 0 := by
  unfold Tm
  rw [← Jac_real (niceV.const _)]
  ext; simp [Jac, D_const]

theorem motion_time : Motion Tm 0 where
  smooth_X := contDiff_const
  smooth_r := contDiff_const
  wind_X _ := by
    change Pi.single _ _ = J4 *ᵥ Pi.single _ _
    rw [j_diag]; ext; simp
  wind_r _ := rfl
  rate x := by
    simp only [Pi.zero_apply, zero_mul]
    exact fixed_T (zNice x).smoothNear.differentiableAt (fun _ => rfl)
  conformal x := by
    rw [jac_tm]
    simp only [Pi.zero_apply, Matrix.transpose_zero, zero_mul, mul_zero, add_zero, zero_smul]
    exact fixed_T ((contDiff_bg ∞).differentiable (by simp) x) (fun _ => rfl)

theorem vary_time (h) : vary Tm 0 h = fun x => dm h x 0 := by
  ext x i j
  simp [vary, wLie, lieCov, EE.lieCov, Tm, dv, D_const, Pi.single_apply,
    apply_ite Complex.ofReal]

theorem open_dt (a : OpenLeg h) : OpenLeg (fun x => dm h x 0) :=
  vary_time h ▸ (open_vary motion_time a)

def see (w : V 3) : CM 4 →L[ℝ] CM 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => tg (box 0 w m)
      map_add' := by intros; ext; simp [tg, box, mul_add, add_mul, co_zero]
      map_smul' := by intros; ext; simp [tg, box, co_zero] }

theorem see_shows {p A B} (h : Shows p A B) : see p.2.1 A = B := by
  change tg (box 0 p.2.1 A) = _
  rw [(shows_eq ..).mp h, box_lay zero_abs (wall_unit p), tg_block]

theorem corner_dt (a : Normal h) (p : cyl) :
    HasDerivAt (fun t => corner h (t,p.2))
      (corner (fun x => dm h x 0) p) p.1 := by
  let j := stripM 3 h
  let x := cylMap p
  let f : ℝ → V 4 := fun t => cylMap (t,p.2)
  have dj := (niceM_real.mp ((good a).order _ (wall_in p)).strip).differentiableAt
  have df : HasDerivAt f (Tm x) p.1 := by
    rw [hasDerivAt_pi]
    intro i
    cases i using Fin.cases
    · simpa only [Tm, Pi.single_eq_same] using! hasDerivAt_id' (p.1 : ℝ)
    · rename_i i
      simpa only [Tm, Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using!
        hasDerivAt_const (p.1 : ℝ) (p.2.1 i)
  have c := see_shows (show_vary motion_time a p)
  have g : varyEdge Tm 0 j x = fderiv ℝ j x (Tm x) := by
    change lieCov (Xc Tm) j x + rc 0 x • j x = _
    rw [formula motion_time dj, jac_tm]; simp [rc]; rfl
  rw [← vary_time, ← c, g, show (fun t => _) = see p.2.1 ∘ j ∘ f from
    funext fun t => (see_shows (show_normal a (t,p.2))).symm]
  exact (see _).hasFDerivAt.comp_hasDerivAt _ (dj.hasFDerivAt.comp_hasDerivAt _ df)

end Act

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green
