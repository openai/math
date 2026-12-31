module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OAI.MathematicalPhysics.NewtonianGravity

@[expose] public section
noncomputable section

namespace Two.Frm

open Filter Pair
open scoped Topology ContDiff FrameCache

scoped infixl:70 " ⊚ " => after

/-! ## Group algebra -/

variable (g h k : Frm)

/-- The neutral element. -/
def neutral : Frm := (0, 1)

/-- Group inverse (on good frames). -/
def undo (g : Frm) : Frm := (-(adj g.2.1) g.1, FrmLin.adj g.2)

theorem after_fst : (g ⊚ h).1 = g.1 + g.2.1 h.1 := rfl

theorem after_snd : (g ⊚ h).2 = g.2 * h.2 := rfl

theorem after_action (x : Center 3) :
    (g ⊚ h).action x = g.action (h.action x) := by
  change (g.1 + g.2.1 h.1 + g.2.1 (h.2.1 x.1), _) = (g.1 + g.2.1 (h.1 + h.2.1 x.1), _)
  rw [map_add, add_assoc]
  rfl

theorem after_assoc : g ⊚ h ⊚ k = g ⊚ (h ⊚ k) := by
  refine Prod.ext ?_ (mul_assoc ..)
  rw [after_fst, after_fst, after_fst, after_fst, map_add, add_assoc]
  rfl

@[simp] theorem neutral_after : neutral ⊚ g = g :=
  Prod.ext (zero_add _) (one_mul _)

@[simp] theorem after_neutral : g ⊚ neutral = g := by
  refine Prod.ext ?_ (mul_one _)
  change g.1 + g.2.1 0 = g.1
  rw [map_zero, add_zero]

theorem good_neutral : neutral.Good := FrmLin.good_one

section
variable {g h}

theorem Good.lin (hg : g.Good) : g.2.Good := hg

theorem Good.after (hg : g.Good) (hh : h.Good) : (g ⊚ h).Good :=
  hg.lin.mul hh.lin

theorem Good.undo (hg : g.Good) : g.undo.Good :=
  hg.lin.adj

theorem Good.undo_after (hg : g.Good) : g.undo ⊚ g = neutral :=
  Prod.ext (neg_add_cancel _) hg.lin.adj_mul

theorem Good.after_undo (hg : g.Good) : g ⊚ g.undo = neutral := by
  refine Prod.ext ?_ hg.lin.mul_adj
  change g.1 + g.2.1 (-(adj g.2.1) g.1) = 0
  rw [map_neg, ← mul_apply_pair, mul_adj_cancel hg.1]
  exact add_neg_cancel _

theorem Good.undo_eq (hg : g.Good) (heq : h ⊚ g = neutral) : g.undo = h := by
  rw [← neutral_after g.undo, ← heq, after_assoc, hg.after_undo, after_neutral]

end

/-! ## The linear part of left multiplication -/

open ContinuousLinearMap

/-- Linear part of left multiplication. -/
def carry (g : Frm) : Frm →L[ℝ] Frm :=
  g.2.1.prodMap (mul ℝ FrmLin g.2)

theorem carry_apply : carry g h = (g.2.1 h.1, g.2 * h.2) := rfl

theorem carry_neutral : carry neutral g = g := Prod.ext rfl (one_mul _)

theorem carry_after : carry (g ⊚ h) k = carry g (carry h k) :=
  Prod.ext rfl (mul_assoc g.2 h.2 k.2)

theorem carry_right : carry g h ⊚ k = carry g (h ⊚ k) :=
  Prod.ext (map_add g.2.1 h.1 (h.2.1 k.1)).symm (mul_assoc ..)

theorem Good.undo_carry {g : Frm} (hg : g.Good) :
    carry g.undo (carry g h) = h := by
  rw [← carry_after, hg.undo_after, carry_neutral]

theorem Good.carry_undo {g : Frm} (hg : g.Good) :
    carry g (carry g.undo h) = h := by
  rw [← carry_after, hg.after_undo, carry_neutral]

theorem Good.carry_invertible {g : Frm} (hg : g.Good) :
    (carry g).IsInvertible :=
  .of_inverse (ContinuousLinearMap.ext hg.carry_undo) (ContinuousLinearMap.ext hg.undo_carry)

theorem after_split : g ⊚ h = (g.1, 0) + carry g h :=
  Prod.ext rfl (zero_add _).symm

/-- Right multiplication is linear. -/
def append (h : Frm) : Frm →L[ℝ] Frm :=
  let p := fst ℝ Pair FrmLin
  let q := snd ℝ Pair FrmLin
  (p + (apply ℝ Pair h.1).comp ((fst ..).comp q)).prod (((mul ℝ FrmLin).flip h.2).comp q)

/-- Adjoint action by the inverse: how body velocities are affected upon appending. -/
def conjug (g : Frm) : Frm →L[ℝ] Frm :=
  (carry g.undo).comp (append g)

theorem conjug_apply : conjug g h = carry g.undo (h ⊚ g) := rfl

theorem conjug_snd : (conjug g h).2 = FrmLin.adj g.2 * (h.2 * g.2) := rfl

theorem conjug_neutral : conjug neutral g = g := by
  rw [conjug_apply, after_neutral, good_neutral.undo_eq (after_neutral neutral), carry_neutral]

/-! ## Continuity and smoothness -/

section
variable {n : ℕ∞ω}

theorem smooth_after : ContDiff ℝ n (fun p : Frm × Frm => p.1 ⊚ p.2) := by
  have a : ContDiff ℝ n (Prod.fst : Frm × Frm → Frm) := contDiff_fst
  have b : ContDiff ℝ n (Prod.snd : Frm × Frm → Frm) := contDiff_snd
  have c := ((mul ℝ FrmLin).contDiff.comp a.snd).clm_apply b.snd
  exact ((a.fst.add (a.snd.fst.clm_apply b.fst)).prodMk c :)

theorem smooth_action : ContDiff ℝ n (fun p : Frm × Center 3 => p.1.action p.2) := by
  have a : ContDiff ℝ n (Prod.fst : Frm × Center 3 → Frm) := contDiff_fst
  have b : ContDiff ℝ n (Prod.snd : Frm × Center 3 → _) := contDiff_snd
  exact ((a.fst.add (a.snd.fst.clm_apply b.fst)).prodMk (a.snd.snd.clm_apply b.snd) :)

theorem smooth_undo : ContDiff ℝ n undo :=
  ((adj.contDiff.comp contDiff_snd.fst).clm_apply contDiff_fst).neg.prodMk
    (FrmLin.adj.contDiff.comp contDiff_snd)
end

theorem continuous_undo : Continuous undo := (smooth_undo (n := 0)).continuous

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Filter.Tendsto.frmAfter {E : Type*} {l :
    Filter E} {g h : E → Frm}
    {p q : Frm} (gp : Tendsto g l (𝓝 p)) (hq : Tendsto h l (𝓝 q)) :
    Tendsto (fun x => g x ⊚ h x) l (𝓝 (p ⊚ q)) :=
  (((smooth_after (n := 0)).continuous.tendsto (p, q)).comp (gp.prodMk_nhds hq) :)

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Continuous.frmAfter {E : Type*}
    [TopologicalSpace E] {g h : E → Frm}
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun x => g x ⊚ h x) :=
  (smooth_after (n := 0)).continuous.comp (hg.prodMk hh)

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.frmAfter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n} {g h : E → Frm} {x : E} (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun y => g y ⊚ h y) x :=
  smooth_after.contDiffAt.comp x (hg.prodMk hh)

theorem continuous_conjug : Continuous (fun g => conjug g h) := by
  have c : Continuous (fun g => h ⊚ g) := Continuous.frmAfter continuous_const continuous_id
  exact ((continuous_undo.snd.fst.clm_apply c.fst).prodMk (continuous_undo.snd.mul c.snd) :)

theorem hasFDeriv_after : HasFDerivAt (g ⊚ ·) (carry g) h := by
  simp_rw [after_split]
  exact (carry g).hasFDerivAt.const_add _

theorem hasFDeriv_action (x : Center 3) :
    HasFDerivAt g.action (FrmLin.full g.2) x := by
  have eq : g.action = (fun y => (g.1, 0) + FrmLin.full g.2 y) :=
    funext fun y => Prod.ext rfl (zero_add _).symm
  rw [eq]
  exact (FrmLin.full g.2).hasFDerivAt.const_add _

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.HasDerivAt.frmAfter {g h : ℝ → Frm} {v w :
    Frm} {t : ℝ}
    (hg : HasDerivAt g v t) (hh : HasDerivAt h w t) :
    HasDerivAt (fun x => g x ⊚ h x) (v ⊚ h t + carry (g t) w) t := by
  have g₁ := (fst ..).hasFDerivAt.comp_hasDerivAt t hg
  have g₂ := (snd ..).hasFDerivAt.comp_hasDerivAt t hg
  have h₁ := (fst ..).hasFDerivAt.comp_hasDerivAt t hh
  have h₂ := (snd ..).hasFDerivAt.comp_hasDerivAt t hh
  rw [carry_apply, after, Prod.mk_add_mk, add_assoc]
  have g₂₁ := (fst ℝ End End).hasFDerivAt.comp_hasDerivAt t g₂
  have m := ((mul ℝ FrmLin).hasFDerivAt.comp_hasDerivAt t g₂).clm_apply h₂
  exact ((g₁.add (g₂₁.clm_apply h₁)).prodMk m :)

/-! ## Body velocities -/

/-- Body velocity of a curve at zero, i.e. derivative written as an infinitesimal motion
on the right. We use at good frames. -/
def Drift (g : ℝ → Frm) (v : Frm) : Prop :=
  HasDerivAt g (carry (g 0) v) 0

section
variable {g h : ℝ → Frm} {v w : Frm}

theorem Drift.after (vg : Drift g v) (wh : Drift h w) (hh : (h 0).Good) :
    Drift (fun t => g t ⊚ h t) (conjug (h 0) v + w) := by
  rw [Drift, map_add, carry_after, carry_after, conjug_apply, hh.carry_undo, ← carry_right]
  exact HasDerivAt.frmAfter vg wh

theorem Drift.const_after (vg : Drift g v) (h : Frm) :
    Drift (fun t => h ⊚ g t) v := by
  rw [Drift, carry_after]
  exact (hasFDeriv_after h (g 0)).comp_hasDerivAt 0 vg

theorem drift_exists (hg : (g 0).Good) (gd : DifferentiableAt ℝ g 0) :
    ∃ v, Drift g v := by
  refine ⟨carry (g 0).undo (deriv g 0), ?_⟩
  rw [Drift, hg.carry_undo]
  exact gd.hasDerivAt

theorem Drift.congr (vg : Drift g v) (eq : h =ᶠ[𝓝 0] g) :
    Drift h v := by
  rw [Drift, eq.self_of_nhds]
  exact HasDerivAt.congr_of_eventuallyEq vg eq

theorem Drift.snd (vg : Drift g v) :
    HasDerivAt (fun t => (g t).2) ((g 0).2 * v.2) 0 :=
  ((ContinuousLinearMap.snd ℝ Pair FrmLin).hasFDerivAt.comp_hasDerivAt 0 vg :)

/-- Body velocities have traceless linear parts. (Only needed here on the east block.) -/
theorem Drift.trace (vg : Drift g v) (good : ∀ᶠ t in 𝓝 0, (g t).Good) :
    tr v.2.1 = 0 := by
  have hv : HasDerivAt (fun t => (g t).2.1.det)
      (tr (adj (g 0).2.1 * ((g 0).2.1 * v.2.1))) 0 :=
    ((hasFDerivAt_det _).comp_hasDerivAt 0 ((fst ℝ End End).hasFDerivAt.comp_hasDerivAt 0 vg.snd) :)
  rw [← mul_assoc, adj_mul_cancel good.self_of_nhds.1, one_mul] at hv
  exact hv.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    (good.mono fun _ h => h.1))

end

/-! ## Fixed centers -/

/-- Planar center action. -/
def planar (g : Frm) (x : Pair) : Pair :=
  g.1 + g.2.1 x

theorem action_planar (x : Pair) : g.action (x, 0) = (g.planar x, 0) :=
  Prod.ext rfl (map_zero _)

theorem hasFDeriv_planar (x : Pair) :
    HasFDerivAt g.planar g.2.1 x :=
  g.2.1.hasFDerivAt.const_add _

theorem det_one_sub {A : End} (h : A.det = 1) :
    (1 - A).det = 2 - tr A := by
  rw [sub_eq_add_neg, det_add, adj_one, one_mul, map_neg, det_neg, det_one, h]
  ring

theorem Good.invertible_one_sub {g : Frm} (hg : g.Good) (ht : tr g.2.1 ≠ 2) :
    (1 - g.2.1).IsInvertible := by
  rw [Pair.isInvertible_iff, det_one_sub hg.1]
  exact sub_ne_zero.mpr (Ne.symm ht)

/-- The limiting (planar) fixed point exists in the nonparabolic case. -/
theorem Good.fixed {g : Frm} (hg : g.Good) (ht : tr g.2.1 ≠ 2) :
    ∃ x, g.planar x = x := by
  obtain ⟨x, hx⟩ := (hg.invertible_one_sub ht).surjective g.1
  exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩

end Two.Frm

namespace Two.Density

open Frm Pair Filter
open scoped FrameCache ContDiff Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A locally unique fixed point with smooth convergence. -/
structure Fixed (p : P) (x : Pair) (F : ℕ → P × Pair → Pair)
    (c : ℕ → P → Pair) (d : P → Pair) : Prop where
  conv : CConv ∞ atTop p c d
  center : d p = x
  fixed : ∀ᶠ z in atTop ×ˢ 𝓝 p, F z.1 (z.2, c z.1 z.2) = c z.1 z.2
  unique : ∀ᶠ z in atTop ×ˢ 𝓝 (p, x), F z.1 z.2 = z.2.2 → z.2.2 = c z.1 z.2.1

variable {p : P} {x : Pair} {F : ℕ → P × Pair → Pair}

theorem continuation [FiniteDimensional ℝ P]
    {g : Frm} (hg : g.Good) (ht : tr g.2.1 ≠ 2) (hx : g.planar x = x)
    {f : P × Pair → Pair} (h : CConv ∞ atTop (p, x) F f)
    (eq : ∀ᶠ y in 𝓝 x, f (p, y) = g.planar y) :
    ∃ c d, Fixed p x F c d ∧ ∀ᶠ a in 𝓝 p, f (a, d a) = d a := by
  have zero : x - f (p, x) = 0 := by rw [eq.self_of_nhds, hx, sub_self]
  have inv : (fderiv ℝ (fun y => y - f (p, y)) x).IsInvertible := by
    have d : HasFDerivAt (fun y => y - f (p, y)) (1 - g.2.1) x :=
      (hasFDerivAt_id x).sub ((g.hasFDeriv_planar x).congr_of_eventuallyEq eq)
    rw [d.fderiv]
    exact hg.invertible_one_sub ht
  have a := (cConv_id.snd.sub h).implicit (by simp) zero inv
  refine ⟨_, _, ⟨a.conv, a.center, a.solves.mono ?_, a.unique.mono ?_⟩, a.limit.mono ?_⟩
  · exact fun _ e => (sub_eq_zero.mp e).symm
  · exact fun _ u e => u (sub_eq_zero.mpr e.symm)
  · exact fun _ e => (sub_eq_zero.mp e).symm

theorem Fixed.tendsto {c d} (h : Fixed p x F c d) :
    Tendsto (fun z => c z.1 z.2) (atTop ×ˢ 𝓝 p) (𝓝 x) :=
  h.center ▸ h.conv.tendsto

end Two.Density

end

end

end OAI.MathematicalPhysics.NewtonianGravity
