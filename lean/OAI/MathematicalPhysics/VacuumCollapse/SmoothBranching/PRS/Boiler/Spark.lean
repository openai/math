module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CanyonBack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Estimated waves as algebraic expressions

To estimate coefficients we use the ordinary quadratic (or affine)
structure at fixed settings: powers falling on high jet components
can cost powers of the frequency scale, but there must be no wildly
non-polynomial dependence. Here we include dependence on gauge and
stress. (PRS III.F–G.)

* `Spark.send` -- finite-dimensional expression for the three chamber
  wave coefficient lists. It takes two groups of arguments; one is
  to stay bounded at the standard level, the other can be wild. The
  expression is at most quadratic in the wild group (taking wild parameters
  to be target and stress increments).
* Via this expression, derive `PlateAPI`: regularity and cost at any
  station, including in a gust. A unified calculation with *pairs* of
  stations also makes available continuity of coefficients up to negligible
  errors. Here is the key step (`cost_send`). Freely fix a constant scale
  factor to make *both* sets of inputs standard-bounded at a given point,
  and use the quadratic identity as a functional identity to control
  arbitrarily many derivatives.
* Separately we control low differences even under concentration assumptions --
  see the section "Low coefficients in a gust".
* Also the chamber projection, and estimates on the divergence-form
  comparison waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Spark
open Matrix
local notation "U" => Ten ℝ
local notation "Dir" => (Ix → U)

def Pulse (q : Param) : Prop := ∃ b t, q = pulse b t

lemma Pulse.zero : Pulse 0 := ⟨0, 0, rfl⟩
lemma Pulse.smul {q} (h : Pulse q) (r : ℝ) : Pulse (r • q) := by
  obtain ⟨b, t, rfl⟩ := h
  exact ⟨_, _, pulse_smul ..⟩

abbrev Calm := Param × U
abbrev Wild := Dir × Hess U × Param
abbrev Load := LC SymIx ℝ × LC Ix ℝ × LC Ix ℝ

/-- Full coefficient lists with calm settings, metric value; then wild derivatives
and parameter increment. The latter will be a pulse. -/
def send (z : Calm × Wild) : Load :=
  (form.lin (z.1.1 + z.2.2.2, (z.1.2, z.2.1), z.2.2.1),
   cw (z.1.1 + z.2.2.2, z.1.2, z.2.1),
   xw (z.1.1 + z.2.2.2, z.1.2, z.2.1))

-- The product of the two blocks needs a larger instance.

set_option synthInstance.maxSize 1024 in
lemma send_cd {z} (h : Reduced.Good z.1.2) : ContDiffAt ℝ ∞ send z := by
  have h₁ : ContDiffAt ℝ ∞ (fun y : Calm × Wild => y.1.1 + y.2.2.2) z :=
    contDiffAt_fst.fst.add contDiffAt_snd.snd.snd
  have h₂ : ContDiffAt ℝ ∞ (fun y : Calm × Wild => (y.1.2, y.2.1)) z :=
    contDiffAt_fst.snd.prodMk contDiffAt_snd.fst
  exact (ContDiffAt.comp z (lin_cd (by exact h))
    (h₁.prodMk (h₂.prodMk contDiffAt_snd.snd.fst))).prodMk
    ((cw_cd (h₁.prodMk h₂) h).prodMk (xw_cd (h₁.prodMk h₂) h))

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E}

def Quad (f : ℝ → E) : Prop :=
  ∀ r : ℝ, f r =
    (1 - r ^ 2) • f 0 + (r * (r + 1) / 2) • f 1 + (r * (r - 1) / 2) • f (-1)

private lemma of_quad (x y z : E) (h : ∀ r : ℝ, f r = x + r • y + (r ^ 2) • z) :
    Quad f := by
  intro r
  rw [h r, h 0, h 1, h (-1)]
  module

private lemma of_line (x y : E) (h : ∀ r : ℝ, f r = x + r • y) : Quad f :=
  of_quad x y 0 fun r => by rw [smul_zero, add_zero, h]

lemma Quad.prod {g : ℝ → F} (h : Quad f) (h' : Quad g) :
    Quad (fun r => (f r, g r)) :=
  fun r => Prod.ext (h r) (h' r)

private lemma quad_varies (v : ℝ → E) (u : ℝ → ℝ → E)
    (hd : ∀ r, Varies (u r) (v r) (f r))
    (hp : ∀ᶠ t in 𝓝 0, Quad (fun r => u r t)) : Quad f := by
  intro r
  exact ((hd r).congr (hp.mono fun _ ht => ht r)).unique
    ((((hd _).const_smul _).add ((hd _).const_smul _)).add ((hd _).const_smul _))

end

section
variable [ReducedAPI] (p : Param) {u : U}

private lemma quad_resid (hu : Reduced.Good u) (d e : Dir) (m n : Hess U)
    {q : Param} (hq : Pulse q) :
    Quad fun r => form.resid (p + r • q, (u, r • d + e), r • m + n) := by
  obtain ⟨b, t, rfl⟩ := hq
  let x := form.rhs (p, u, 0) + low (p, u) e + quad u e e - boxJet (psym u) n
  let y := low (p, u) d + quad u d e + quad u e d - boxJet (psym u) m +
    (normE u)⁻¹ *ᵥ (Reduced.B (p, u) b - t)
  refine of_quad x y (quad u d d) fun r => ?_
  rw [pulse_smul, resid_pulse (by exact hu), map_smul, ← smul_sub, mulVec_smul]
  simp only [Form.resid, form_a]
  rw [rhs_quad]
  simp only [x, y, ← boxJetL_apply, map_add, map_smul, _root_.add_apply,
    _root_.smul_apply]
  module

private lemma quad_lin (hu : Reduced.Good u) (d : Dir) (m : Hess U) {q : Param} (hq : Pulse q) :
    Quad fun r => form.lin (p + r • q, (u, r • d), r • m) := by
  intro r
  refine lc_ext ?_ fun j => ?_
  · simp only [LC.a, Form.lin, form_a, Prod.fst_add, Prod.smul_fst]
    module
  simp only [LC.add_resid, LC.smul_resid]
  let z (a : ℝ) : Param × Jet2 U := (p + a • q, (u, a • d), a • m)
  suffices Quad (fun a => (form.lin (z a)).resid j) from this r
  refine quad_varies (fun a => form.resid (z a)) (fun a t =>
    form.resid (p + a • q, (u + t • j.1.1, a • d + t • j.1.2), a • m + t • j.2)) ?_ ?_
  · intro a
    rw [lin_resid (by exact hu)]
    exact ((Varies.const _).prodMk
      (((Varies.line ..).prodMk (Varies.line ..)).prodMk (Varies.line ..))).map
      (resid_diff (by exact hu))
  · filter_upwards [(Varies.line u j.1.1).tendsto.eventually (isOpen_good.eventually_mem hu)]
      with t ht
    exact quad_resid p ht _ _ _ _ hq

private lemma quad_cw (hu : Reduced.Good u) (d : Dir) {q : Param} (hq : Pulse q) :
    Quad fun r => cw (p + r • q, u, r • d) := by
  obtain ⟨b, t, rfl⟩ := hq
  apply of_line (cw (p, u, 0)) (fderiv ℝ (fun y => cw (p, u, y)) 0 d)
  intro r
  rw [pulse_smul, cw_pulse (by exact hu), ← map_smul]
  exact cw_affine hu p _

private lemma quad_xw (hu : Reduced.Good u) (d : Dir) {q : Param} (hq : Pulse q) :
    Quad fun r => xw (p + r • q, u, r • d) := by
  obtain ⟨b, t, rfl⟩ := hq
  let z (r : ℝ) := xw (p + r • pulse b t, u, r • d)
  let l := fderiv ℝ (fun y => xw (p, u, y)) 0
  intro r
  refine lc_ext ?_ fun j => ?_
  · change psym u = _ • psym u + _ • psym u + _ • psym u
    module
  simp only [LC.add_resid, LC.smul_resid]
  suffices Quad (fun a => (z a).resid j) from this r
  refine of_line (-(boxJet (psym u) j.2 + (xw (p, u, 0)).lower j.1))
    (psym u *ᵥ (∑ i, j.1.1 i • b.2 i) - (l d).lower j.1) fun a => ?_
  have e : xw (p, u, a • d) = xw (p, u, 0) + l (a • d) := xw_affine hu p _
  unfold z
  have e' : (∑ i, j.1.1 i • (a • b).2 i) = a • (∑ i, j.1.1 i • b.2 i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm (j.1.1 i) a (b.2 i)
  rewrite [LC.resid, xw_a, pulse_smul, xw_pulse (by exact hu), e, map_smul, LC.add_lower,
    LC.smul_lower, e', mulVec_smul, smul_sub]
  exact shuffle _ _ _ _
where
  shuffle (w x y z : V 4) : -(w + (x + y - z)) = -(w + x) + (z - y) := by abel

lemma xw_stress {j : Jet1 U} (hu : Reduced.Good j.1) (t : U) :
    xw (p + pulse 0 t, j) = xw (p, j) := by
  refine lc_ext (by rw [xw_a, xw_a]) fun v => ?_
  simp [LC.resid, xw_a, xw_pulse hu]

lemma quad_send {z : Calm} (hu : Reduced.Good z.2) {w : Wild} (hq : Pulse w.2.2) :
    Quad (fun r => send (z, r • w)) :=
  (quad_lin z.1 hu w.1 w.2.1 hq).prod
    ((quad_cw z.1 hu w.1 hq).prod (quad_xw z.1 hu w.1 hq))

lemma linB_pulse (hu : Reduced.Good u) (d : Dir) {q : Param} (hq : Pulse q) :
    form.linB (p + q, u, d) = form.linB (p, u, d) := by
  obtain ⟨b, t, rfl⟩ := hq
  funext i
  refine ext_mulVec fun k => ?_
  rewrite [Form.linB_mulVec, Form.linB_mulVec]
  refine congrArg Neg.neg ?_
  let e : Dir := Pi.single i k
  let y := (normE u)⁻¹ *ᵥ (Reduced.B (p, u) b - t)
  have v (p' : Param) :=
    ((Varies.const p').prodMk ((Varies.const u).prodMk (Varies.line d e))).map
      ((form_smoothAt (w := (p', u)) hu).2 d |>.differentiableAt (by decide))
  exact (v _).unique ((((v p).add (Varies.const y)).change_deriv (add_zero _)).congr
    (.of_forall fun _ => (rhs_pulse (by exact hu) p b t).symm))

end

end Spark

local notation "lvl" => Budget.level 1
local notation "X4" => V 4
local notation "Block" => Matrix SymIx SymIx ℝ
local notation "Slant" => (Ix → Block)

section High
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compared costs through all ordinary orders. -/
def Tray (B : Budget) (x : Hy X4) (f g : Hy (X4 → E)) : Prop :=
  ∀ k : ℕ, ∃ A : Hy ℝ, A ≺[B] 1 ∧ PairAt B k A f g x x

variable {B : Budget} {x : Hy X4} {f g : Hy (X4 → E)}

namespace Tray

lemma mk (hg : AllJetAt B 1 g x)
    (hd : ∀ k : ℕ, Ev (ContDiffAt ℝ k (f-g) x) ∧ jnorm k (f-g) x ≺[B] 1) :
    Tray B x f g := fun k =>
  ⟨_, (hd k).2, PairAt.of_right (hg k) (hd k).2.bound ⟨(hd k).1, .refl _⟩⟩

lemma left (h : Tray B x f g) : AllJetAt B 1 f x :=
  fun k => (h k).choose_spec.2.left

lemma right (h : Tray B x f g) : AllJetAt B 1 g x :=
  fun k => (h k).choose_spec.2.right

lemma diff (h : Tray B x f g) (k : ℕ) : jnorm k (f-g) x ≺[B] 1 := by
  obtain ⟨_, hA, ha⟩ := h k
  exact fun hn => hA (hn.trans ha.sub_jet.bound)

lemma refl (hf : AllJetAt B 1 f x) : Tray B x f f :=
  fun k => ⟨0, fun hn => ev_not.mp (hn.nz (.of_forall one_ne_zero)) (.of_forall rfl),
    .refl (hf k)⟩

lemma congr {f' g' : Hy (X4 → E)} (h : Tray B x f g)
    (hl : Ev (f' =ᶠ[𝓝 x] f)) (hr : Ev (g' =ᶠ[𝓝 x] g)) :
    Tray B x f' g' := by
  intro k
  obtain ⟨_, ha, hp⟩ := h k
  exact ⟨_, ha, hp.congr hl hr⟩

private lemma matchPair {f' g' : Hy (X4 → F)} (h : Tray B x f g) (h' : Tray B x f' g') (k : ℕ) :
    ∃ A : Hy ℝ, A ≺[B] 1 ∧ PairAt B k A f g x x ∧ PairAt B k A f' g' x x := by
  obtain ⟨a, ha, hp⟩ := h k
  obtain ⟨b, hb, hq⟩ := h' k
  rcases B.total a b with hab | hba
  · exact ⟨_, hb, hp.mono hab, hq⟩
  · exact ⟨_, ha, hp, hq.mono hba⟩

lemma prod {f' g' : Hy (X4 → F)} (h : Tray B x f g) (h' : Tray B x f' g') :
    Tray B x (fun y => (f y, f' y)) (fun y => (g y, g' y)) := by
  intro k
  obtain ⟨_, ha, hp, hq⟩ := matchPair h h' k
  exact ⟨_, ha, hp.prodMk hq⟩

lemma fst {f g : Hy (X4 → E × F)} (h : Tray B x f g) :
    Tray B x (fun y => (f y).1) (fun y => (g y).1) := by
  intro k
  obtain ⟨_, ha, hp⟩ := h k
  exact ⟨_, ha, hp.fst⟩

lemma snd {f g : Hy (X4 → E × F)} (h : Tray B x f g) :
    Tray B x (fun y => (f y).2) (fun y => (g y).2) := by
  intro k
  obtain ⟨_, ha, hp⟩ := h k
  exact ⟨_, ha, hp.snd⟩

lemma smul {a b : Hy (X4 → ℝ)} (h : Tray B x a b) (h' : Tray B x f g) :
    Tray B x (fun y => a y • f y) (fun y => b y • g y) := by
  intro k
  obtain ⟨_, ha, hp, hq⟩ := matchPair h h' k
  exact ⟨_, ha, hp.smul hq⟩

lemma add {a b : Hy (X4 → E)} (h : Tray B x a b) (h' : Tray B x f g) :
    Tray B x (fun y => a y + f y) (fun y => b y + g y) := by
  intro k
  obtain ⟨_, ha, hp, hq⟩ := matchPair h h' k
  exact ⟨_, ha, hp.add hq⟩

lemma sub {a b : Hy (X4 → E)} (h : Tray B x a b) (h' : Tray B x f g) :
    Tray B x (fun y => a y - f y) (fun y => b y - g y) := by
  intro k
  obtain ⟨_, ha, hp, hq⟩ := matchPair h h' k
  exact ⟨_, ha, hp.sub hq⟩

protected lemma grad (h : Tray B x f g) : Tray B x (grad f) (grad g) := by
  intro k
  obtain ⟨_, ha, hp⟩ := h (k+1)
  exact ⟨_, ha, .pi fun i => hp.pd i⟩

protected lemma hess (h : Tray B x f g) : Tray B x (hess f) (hess g) := by
  intro k
  obtain ⟨_, ha, hp⟩ := h (k+2)
  exact ⟨_, ha, .pi fun i => .pi fun j => (hp.pd j).pd i⟩

lemma post (h : Tray B x f g) (hl : lvl ≤ B) {z : Hy E}
    (hz : NearStd 1 z (g x)) {p : E → F} (hp : Ev (ContDiffAt ℝ ∞ p z)) :
    Tray B x (fun y => p (f y)) (fun y => p (g y)) := by
  intro k
  obtain ⟨_, ha, hq⟩ := h k
  refine ⟨_, ha, hq.comp_left (.of_segment ?_ hq.val)⟩
  intro y hy
  have hw : NearStd 1 z y := by
    refine hz.of_close fun hn => ha ((hn.mono hl).trans (.trans ?_ hq.val))
    refine .of_le (.of_forall dist_nonneg) (hy.mono fun hi => ?_)
    refine (convex_closedBall (g x) _).segment_subset ?_ ?_ hi
    · exact (dist_eq_norm ..).le
    · exact Metric.mem_closedBall_self (norm_nonneg _)
  exact (hw.nearJet (.const _) (.const p)
    (hp.mono fun hi => hi.of_le (WithTop.coe_le_coe.mpr le_top))).jet.mono_budget hl

lemma scale (h : Tray B x f g) {a : Hy ℝ} (ha : a ≲[B] 1) :
    Tray B x (fun y => a • f y) (fun y => a • g y) :=
  (refl (fun _ => .const ha.abs)).smul h

open Spark

set_option synthInstance.maxSize 1024 in
lemma cost_send [ReducedAPI] {c c' : Hy (X4 → Calm)} {w w' : Hy (X4 → Wild)}
    {z : Hy Calm} (hl : lvl ≤ B)
    (hc : Tray B x c c') (hw : Tray B x w w')
    (hz : NearStd 1 z (c' x)) (hg : Ev (Reduced.Good z.2))
    (h : Ev (∀ y, Reduced.Good (c y).2 ∧ Pulse (w y).2.2))
    (h' : Ev (∀ y, Reduced.Good (c' y).2 ∧ Pulse (w' y).2.2)) :
    Tray B x (fun y => send (c y, w y)) (fun y => send (c' y, w' y)) := by
  let t : Hy ℝ := 1 + ‖w' x‖
  have ht : t ≲[B] 1 := (Budget.Bound.const 1).add (hw.right 0).val
  have hi : t⁻¹ ≲[B] 1 :=
    .of_le (.of_forall (by intro; unfold t; positivity))
      (.of_forall (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))))
  have ht0 : Ev (t ≠ 0) := .of_forall (by intro; unfold t; positivity)
  have hj : ‖t⁻¹ • w' x‖ ≲[lvl] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro
    have ht' : 0 < t := by unfold t; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht'), inv_mul_le_iff₀ ht', mul_one]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨a, ha⟩ := NearStd.of_bounded hj
  have row (r : ℝ) :
      Tray B x (fun y => send (c y, r • (t⁻¹ • w y))) (fun y => send (c' y, r • (t⁻¹ • w' y))) :=
    (hc.prod ((hw.scale hi).scale (.const _))).post hl
      (hz.prod (ha.map_const (continuous_id.const_smul r))) (hg.mono fun hh => send_cd hh)
  have h₁ : 1 - t ^ 2 ≲[B] 1 := by
    simp only [sq]
    exact (Budget.Bound.const 1).sub (ht.mul_left ht)
  have h₂ : t * (t+1) / 2 ≲[B] 1 := by
    simp only [div_eq_mul_inv]
    exact (ht.mul_left (ht.add (.const _))).mul_left (.const _)
  have h₃ : t * (t-1) / 2 ≲[B] 1 := by
    simp only [div_eq_mul_inv]
    exact (ht.mul_left (ht.sub (.const _))).mul_left (.const _)
  refine ((((row 0).scale h₁).add ((row 1).scale h₂)).add ((row (-1)).scale h₃)).congr ?_ ?_
  · filter_upwards [h, ht0] with _ hh hn
    refine .of_forall fun y => ?_
    have e := quad_send (hh y).1 (w := t⁻¹ • w y) ((hh y).2.smul _) t
    simpa only [smul_inv_smul₀ hn] using e
  · filter_upwards [h', ht0] with _ hh hn
    refine .of_forall fun y => ?_
    have e := quad_send (hh y).1 (w := t⁻¹ • w' y) ((hh y).2.smul _) t
    simpa only [smul_inv_smul₀ hn] using e

end Tray

open PDE
variable {r R : ℝ}

lemma Apron.tray (m : Apron r R)
    {a b : Hy (X4 → ℝ → E)} (c : E)
    (ha : Ev (∀ y, a y 0 = c)) (hb : Ev (∀ y, b y 0 = c))
    (h : ∀ y : Hy X4, Ev (rad (sp y) ≤ R) → Tray B y (m.raw a) (m.raw b)) :
    Tray B x (m.extend a) (m.extend b) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (show Ev (∃ n, reduce4 x = x + latt4 n) from
    .of_forall (exists_reduce4 x))
  let y : Hy X4 := latt4 n + x
  have H : Tray B y (m.raw a) (m.raw b) := by
    rcases ev_or.mp (show Ev (rad (sp y) ≤ R ∨ R ≤ rad (sp y)) from
        .of_forall (le_total ..)) with hy|hy
    · exact h y hy
    · refine (Tray.refl (f := fun _ => c) (fun _ => .const (.const _))).congr ?_ ?_
      · exact filter_all _ => (m.raw_outer _ ¡hy).trans (Eventually.of_forall ¡ha)
      · exact filter_all _ => (m.raw_outer _ ¡hy).trans (Eventually.of_forall ¡hb)
  intro k
  obtain ⟨_, ht, hp⟩ := H k
  refine ⟨_, ht, (PairAt.comp_add_left (latt4 n) (latt4 n) hp).congr ?_ ?_⟩
  · exact filter_all _ => (m.shifted ¡ha ¡hn).mono fun z hz => by
      simpa only [add_comm z] using hz
  · exact filter_all _ => (m.shifted ¡hb ¡hn).mono fun z hz => by
      simpa only [add_comm z] using hz

lemma Apron.jet_mask (m : Apron r R) (hx : Ev (rad (sp x) ≤ R)) :
    AllJetAt B 1 (fun y => m.mask (sp y)) x := by
  let z : Hy X4 := tx 0 (sp x)
  let v : Hy X4 := z - x
  have hz : Ev (v + x ∈ Metric.closedBall 0 R) := by
    filter_upwards [hx] with _ hi
    simp [v, z, norm_tx]
    exact (norm_le_rad _).trans hi
  intro k
  have h : JetAt B k 1 (fun y => m.mask (sp y)) (v + x) :=
    .of_compact (isCompact_closedBall ..) (fun _ _ =>
      m.smooth_mask.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hz
  simpa only [sp_add, v, sp_sub, z, sp_tx, sub_self, zero_add] using JetAt.comp_add_left v h

open Spark House.Desk
open Render (grav)

section Spool

def spool (b : Bool) (d a : VField) (w : Fabric) :=
  screen.extend fun y t => t • outParam b d a w y

lemma pulse_param {b : Bool} {d a a' : VField} (w w' : Fabric) {y : X4}
    (h : DifferentiableAt ℝ (outS b d a) y)
    (h' : DifferentiableAt ℝ (outS b d a') y) :
    Pulse (outParam b d a w y - outParam b d a' w' y) := by
  let p := outParam b d a w y
  let p' := outParam b d a' w' y
  have e₁ : p.1.1.2 = p'.1.1.2 := rfl
  have e₂ (i) : (p.1.2 i).2 = (p'.1.2 i).2 := by
    change (pd i (outS b d a) y).2 = (pd i (outS b d a') y).2
    rw [← pd_snd h, ← pd_snd h']
    rfl
  refine ⟨((p - p').1.1.1, fun i => ((p - p').1.2 i).1), (p - p').2.2.1, ?_⟩
  exact Prod.ext
    (Prod.ext (Prod.ext rfl (sub_eq_zero.mpr e₁))
      (funext fun i => Prod.ext rfl (sub_eq_zero.mpr (e₂ i))))
    (Prod.ext (sub_self _) (Prod.ext rfl (sub_self _)))

lemma pulse_spool {b : Bool} {d a a' : VField} (w w' : Fabric) (y : X4)
    (h : ∀ x, rad (sp x) ≤ 0.139 → DifferentiableAt ℝ (outS b d a) x)
    (h' : ∀ x, rad (sp x) ≤ 0.139 → DifferentiableAt ℝ (outS b d a') x) :
    Pulse (spool b d a w y - spool b d a' w' y) := by
  simp only [spool, Apron.extend, periodize4, Apron.raw, ← smul_sub]
  rcases le_total (rad (sp (reduce4 y))) (0.139) with hi | hi
  · exact (pulse_param w w' (h _ hi) (h' _ hi)).smul _
  · rw [(screen.outer hi).self_of_nhds, zero_smul]
    exact .zero

lemma tray_spool (hr : FrameReport) (hl : lvl ≤ B)
    {d d' a a' : Hy VField} {w w' : Hy Fabric}
    (hd : CdAll B d') (hd' : CdTiny B (d - d'))
    (ha : CdAll B a') (ha' : CdTiny B (a - a'))
    (hw : CdAll B w') (hw' : CdTiny B (w - w')) (b : Bool) :
    Tray B x (spool b d a w) (spool b d' a' w') :=
  screen.tray 0 (.of_forall fun _ => zero_smul ..) (.of_forall fun _ => zero_smul ..)
    fun _ hy => (Tray.refl (screen.jet_mask hy)).smul
      (Tray.mk (hr.param hl hd ha hw b hy) (hr.param_tiny hl hd hd' ha ha' hw' b hy))

lemma cdZero : CdAll (E := E) B 0 := fun k => (Tiny.cdn k).zero

lemma cdRefl (f : Hy (X4 → E)) : CdTiny B (f - f) := by
  simp only [sub_self]
  exact fun k => (Tiny.cdn k).zero

lemma tray_calm (hr : FrameReport) (hl : lvl ≤ B)
    {d d' : Hy VField} (hd : CdAll B d') (hd' : CdTiny B (d - d')) (b : Bool) :
    Tray B x (spool b d 0 0) (spool b d' 0 0) :=
  tray_spool hr hl hd hd' cdZero (cdRefl _) cdZero (cdRefl _) b

lemma diff_outS (hr : FrameReport) (hl : lvl ≤ B)
    {d a : Hy VField} (hd : CdAll B d) (ha : CdAll B a) (b : Bool) :
    Ev (∀ y, rad (sp y) ≤ 0.139 → DifferentiableAt ℝ (outS b d a) y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  exact (hr.param hl hd ha cdZero b hy 1).cd.mono fun h => h.fst.fst.differentiableAt (by simp)

end Spool

variable {D : Desk} {G H : Hy Fabric} {d d' : Hy VField}

lemma tray_param (hr : D.Report) (hf : D.Fade B G H)
    (hd : CdAll B d') (hd' : CdTiny B (d - d')) (b : Bool) :
    Tray B x (torParam b G d) (torParam b H d') := by
  refine tray_spool hr.toFrameReport hf.right.level hd hd'
    (fun k => (Tiny.cdn k).neg (hf.right.gau hd k)) ?_ hf.right.grav hf.grav b
  exact fun k => ((Tiny.cdn k).neg (hf.gau hd hd' k)).congr
    (.of_forall (neg_sub' ..))

lemma pulse_cal (hr : D.Report) (hf : D.Film B G)
    (hd : CdAll B d) (b : Bool) :
    Ev (∀ y, Pulse (torParam b G d y - spool b d 0 0 y)) := by
  have ha : CdAll B (-gau d G) := fun k => (Tiny.cdn k).neg (hf.gau hd k)
  filter_upwards [diff_outS hr.toFrameReport hf.level hd ha b,
    diff_outS hr.toFrameReport hf.level hd cdZero b] with _ h h'
  exact fun y => pulse_spool _ _ y h h'

lemma tray_u (hr : D.Report) (hf : D.Fade B G H) (b : Bool) :
    Tray B x (torU b G) (torU b H) := by
  refine screen.tray _ (.of_forall fun _ => Tone.shrink_zero _)
    (.of_forall fun _ => Tone.shrink_zero _) fun y hy => ?_
  obtain ⟨z, hv⟩ := hr.view hy
  obtain ⟨t, ht⟩ := NearStd.of_bounded (screen.jet_mask (B := lvl) hy 0).val
  exact ((Tray.refl (screen.jet_mask hy)).prod
    (Tray.mk (hf.right.outU b hy) (hf.outU b hy))).post hf.right.level
      (ht.prod (hf.right.U hv b)) (.of_forall Tone.shrink_contDiff.contDiffAt)

lemma near_u (hr : D.Report) (hg : D.Warm G) (b : Bool) (y : Hy X4) :
    ∃ u : Hy (Ten ℝ), NearStd 1 u (torU b G y) ∧ Ev (Reduced.Good u) := by
  rcases ev_or.mp (show Ev (rad (sp (reduce4 y)) ≤ 0.139 ∨ _) from
      .of_forall (le_total ..)) with hy|hy
  · obtain ⟨z, hv⟩ := hr.view hy
    obtain ⟨t, ht⟩ := NearStd.of_bounded (screen.jet_mask (B := lvl) hy 0).val
    refine ⟨_, (ht.prod (hg.U hv b)).map_const Tone.shrink_contDiff.continuous, ?_⟩
    exact filter_all _ => Tone.shrink_good _ (good_encode ((¡hr.rawOK.slice_raw) b _ ¡hv.hz))
  · refine ⟨_, (NearStd.const _).congr ?_, .of_forall (good_encode (sliced_eta 4))⟩
    filter_upwards [hy] with _ hi
    simp only [torU, Apron.extend, periodize4, Apron.raw,
      (screen.outer hi).self_of_nhds, Tone.shrink_zero]

lemma good_u {g : Fabric} (hs : outSlice g) (b : Bool) (y : X4) :
    Reduced.Good (torU b g y) := by
  rcases le_total (rad (sp (reduce4 y))) 0.139 with hy|hy
  · exact Tone.shrink_good _ (good_encode (hs b _ hy))
  · simp only [torU, Apron.extend, periodize4, Apron.raw,
      (screen.outer hy).self_of_nhds,
      Tone.shrink_zero]
    exact good_encode (sliced_eta 4)

structure Trays (B : Budget) (b : Bool) (G : Hy Fabric) (d : Hy VField)
    (H : Hy Fabric) (d' : Hy VField) (x : Hy X4) : Prop where
  u : Tray B x (torU b G) (torU b H)
  a : Tray B x (aof b G) (aof b H)
  p : Tray B x (Pof b G d) (Pof b H d')
  c : Tray B x (Cof b G d) (Cof b H d')
  xw : Tray B x (Xof b G d) (Xof b H d')

lemma trays [ReducedAPI] (hr : D.Report) (hf : D.Fade B G H)
    (hd : CdAll lvl d) (hd' : CdAll lvl d') (ht : CdTiny B (d - d')) (b : Bool) (x : Hy X4) :
    Trays B b G d H d' x := by
  have hl := hf.right.level
  have h₁ : CdAll B d := fun k => (hd k).mono hl
  have h₂ : CdAll B d' := fun k => (hd' k).mono hl
  have hu := tray_u (x := x) hr hf b
  have he := tray_calm (x := x) hr.toFrameReport hl h₂ ht b
  have hv := hu.grad.prod (hu.hess.prod ((tray_param hr hf h₂ ht b).sub he))
  obtain ⟨u, hn, hg⟩ := near_u hr hf.right.toWarm b x
  obtain ⟨p, hp⟩ := NearStd.of_bounded ((tray_calm (x := x) hr.toFrameReport le_rfl hd'
    (cdRefl _) b).right 0).val
  have h := Tray.cost_send hl (he.prod hu) hv (hp.prod hn) hg
    (filter_all _ => fun y => ⟨good_u ¡hf.left.slice b y, (¡(pulse_cal hr hf.left h₁ b)) y⟩)
    (filter_all _ => fun y => ⟨good_u ¡hf.right.slice b y, (¡(pulse_cal hr hf.right h₂ b)) y⟩)
  simp only [send, add_sub_cancel] at h
  exact ⟨hu, h.fst.fst, h.fst, h.snd.fst, h.snd.snd⟩

lemma Clear.lower {p : ℕ} {k m : ℕ∞ω} {f : X4 → E} (h : Clear k p f) (hm : m ≤ k) :
    Clear m p f :=
  { h with cd := h.cd.of_le hm }

lemma Clear.class_curry {p k : ℕ} {f : X4 → E} (h : Clear k p f) :
    (Ground.curry f).Class k univ := by
  intro t _ y
  rw [Ground.uncurry_curry]
  exact h.cd.contDiffAt

variable {p : Hy ℕ}

lemma bill (hc : ∀ k : ℕ, Ev (Clear k p f))
    (hf : ∀ x : Hy X4, AllJetAt B 1 f x) : Bill B p f where
  clear := hc
  class' k := (hc k).mono Clear.class_curry
  jets k x := (hf x k).bound
  iso k := .iso_univ_of_jet fun x => by
    simpa only [Ground.uncurry_curry] using hf x k

lemma Bill.jet (h : Bill B p f) (x : Hy X4) : AllJetAt B 1 f x :=
  fun k => ⟨(h.clear k).mono fun hi => hi.cd.contDiffAt, h.jets k x⟩

lemma fraction (h : ∀ x : Hy X4, Tray B x f g) : Fraction B (f - g) where
  jets k x := (h x).diff k
  iso k := .iso_of_jet_rel (.of_forall Ground.Span.univ) fun x _ => by
    simp only [Ground.uncurry_curry]
    exact ⟨(((h x).left k).sub ((h x).right k)).cd, .inr ((h x).diff k)⟩

section
variable [PanAPI]

omit [PanAPI] in
lemma surfaceOf (hr : D.RawOK) (hw : D.Warm G) (he : Ev (Echo D.p G)) :
    Ev (Surface D.p G) :=
  filter_all _ => ⟨¡hr.two_le_p, ¡he, ¡hw.good, ¡hw.slice⟩

lemma panOf (hr : D.RawOK) (hw : D.Warm G) (he : Ev (Echo D.p G)) (he' : Ev (Echo D.p d))
    {k : ℕ∞ω} (hk : k ≤ ∞) (hc : Ev (IsCd (k+2) G)) (hc' : Ev (IsCd (k+2) d))
    (b : Bool) : Ev (Pan k D.p b G d) :=
  filter_all _ => PanAPI.pan b hk ⟨¡(surfaceOf hr hw he), ¡he', ¡hc, ¡hc'⟩

lemma basePan (hr : D.Report) (b : Bool) : Ev (Pan ∞ D.p b D.base D.d) :=
  panOf hr.rawOK hr.base.toWarm hr.rawOK.echo_base hr.rawOK.echo_d le_rfl
    hr.rawOK.cd_base hr.rawOK.cd_d b

lemma plate [ReducedAPI] (hr : D.Report) (hg : D.Film B G)
    (hd : CdAll lvl d) (he : Ev (Echo D.p G)) (he' : Ev (Echo D.p d)) :
    Plate B D.p G d := by
  have ht := trays hr (hr.fade hg (cdRefl _)) hd hd (cdRefl _)
  have hp (b : Bool) (k : ℕ) : Ev (Pan k D.p b G d) :=
    panOf hr.rawOK hg.toWarm he he' (WithTop.coe_le_coe.mpr le_top)
      (by simpa using (hg.cost (k+2)).tiny_isCd)
      (by simpa using (hd (k+2)).tiny_isCd) b
  exact {
    pan := hp
    u b := bill (fun k => (hp b k).mono fun h => h.u.lower le_self_add)
      (fun y => (ht b y).u.left)
    a b := bill (fun k => (hp b k).mono fun h => h.a.lower le_self_add)
      (fun y => (ht b y).a.left)
    pde b := bill (fun k => (hp b k).mono Pan.pde) (fun y => (ht b y).p.left)
    c b := bill (fun k => (hp b k).mono Pan.c) (fun y => (ht b y).c.left)
    x b := bill (fun k => (hp b k).mono Pan.x) (fun y => (ht b y).xw.left)
  }

end

lemma fit [ReducedAPI] (hr : D.Report) (hf : D.Fade B G H)
    (hd : CdAll lvl d) (hd' : CdAll lvl d') (ht : CdTiny B (d - d')) :
    Fit B G d H d' := by
  have h := trays hr hf hd hd' ht
  exact {
    u b := fraction fun y => (h b y).u
    a b := fraction fun y => (h b y).a
    pde b := fraction fun y => (h b y).p
    c b := fraction fun y => (h b y).c
    x b := fraction fun y => (h b y).xw
  }

/-! ## Differential and divergence-form conversions -/

namespace Clear

variable {p : ℕ} {k m : ℕ∞ω} {f : X4 → E} {g : X4 → F}

lemma lattice (h : Clear k p f) (n : Freq) : Function.Periodic f (latt4 n) :=
  fun _ => PerOn.add_latt4 (I := univ) h.per trivial _

lemma clock (h : Clear k p f) : Function.Periodic f (tx (shift p) 0) := by
  suffices ∀ t x, f (tx t x + tx (shift p) 0) = f (tx t x) by
    exact fun x => by simpa using this (x 0) (sp x)
  intro t x
  rw [← tx_add, add_zero]
  exact congrFun (h.time t) x

lemma make (hc : ContDiff ℝ k f)
    (hl : ∀ n : Freq, Function.Periodic f (latt4 n))
    (ht : Function.Periodic f (tx (shift p) 0)) : Clear k p f where
  cd := hc
  per t _ x n := by simpa [latt4, ← tx_add] using! hl n (tx t x)
  time t := funext fun x => by simpa [← tx_add] using! ht (tx t x)

lemma prod (h : Clear k p f) (h' : Clear k p g) :
    Clear k p (fun y => (f y, g y)) :=
  make (h.cd.prodMk h'.cd) (fun n x => Prod.ext (h.lattice n x) (h'.lattice n x))
    (fun x => Prod.ext (h.clock x) (h'.clock x))

lemma map (h : Clear k p f) (L : E →L[ℝ] F) :
    Clear k p (fun y => L (f y)) :=
  make (L.contDiff.comp h.cd)
    (fun n x => congrArg L (h.lattice n x)) (fun x => congrArg L (h.clock x))

protected lemma grad (h : Clear k p f) (hm : m + 1 ≤ k) : Clear m p (grad f) :=
  make (contDiff_iff_contDiffAt.mpr fun _ => (j1_cd h.cd.contDiffAt hm).snd)
    (fun n => period (h.lattice n)) (period h.clock)
where
  period {v} (hp : Function.Periodic f v) : Function.Periodic (grad f) v := by
    intro y
    have e : fderiv ℝ f (y + v) = fderiv ℝ f y := by
      rw [← fderiv_comp_add_right, show (fun x => f (x+v)) = f from funext hp]
    exact funext fun _ => DFunLike.congr_fun e _

lemma sub {g : X4 → E} (h : Clear k p f) (h' : Clear k p g) :
    Clear k p (f - g) :=
  (h.prod h').map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

end Clear

namespace Bill

lemma prod {g : Hy (X4 → F)} (h : Bill B p f) (h' : Bill B p g) :
    Bill B p (fun y => (f y, g y)) :=
  bill (fun k => filter_all _ => (¡(h.clear k)).prod ¡(h'.clear k))
    (fun x => (h.jet x).prodMk (h'.jet x))

lemma map (h : Bill B p f) (L : E →L[ℝ] F) : Bill B p (fun y => L (f y)) :=
  bill (fun k => (h.clear k).mono fun hi => hi.map L) (fun x => (h.jet x).map L)

lemma sub (h : Bill B p f) (h' : Bill B p g) : Bill B p (f - g) :=
  (h.prod h').map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

protected lemma grad (h : Bill B p f) : Bill B p (grad f) :=
  bill (fun k => (h.clear (k+1)).mono fun hi => hi.grad (by simp))
    (fun x => (Tray.refl (h.jet x)).grad.left)

lemma mono (h : Bill B p f) {B' : Budget} (he : B ≤ B') : Bill B' p f :=
  bill h.clear fun x k => (h.jet x k).mono_budget he

end Bill

/-- The gradient contribution when converting divergence form. -/
def bend : (Ix → Mat 4 4) →L[ℝ] Slant :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d i => (∑ j, d j j i) • (1 : Block)
    map_add' := by
      intro d d'
      funext i
      simp only [Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib, add_smul]
    map_smul' := by
      intro r d
      funext i
      simp only [Pi.smul_apply, Matrix.smul_apply, ← Finset.mul_sum, smul_eq_mul,
        mul_smul, RingHom.id_apply]
  }

def slant : LC SymIx ℝ →L[ℝ] Slant :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

lemma bend_divA (A : X4 → Mat 4 4) (y : X4) :
    bend (grad A y) = fun i => (divA (Ground.curry A)).uncurry y i • (1 : Block) := by
  rw [Ground.uncurry]
  unfold divA
  rw [Ground.uncurry_curry]
  simp
  rfl

lemma drift_eq (b : Bool) (g : Fabric) (d : VField) :
    (drift b g d).uncurry =
      (fun y => slant (Pof b g d y)) - (fun y => bend (grad (aof b g) y)) := by
  funext y
  rw [Pi.sub_apply, bend_divA]
  change (Ground.curry (fun y => slant (Pof b g d y))).uncurry y - _ = _
  rw [Ground.uncurry_curry]
  rfl

lemma Pan.drift_clear {p : ℕ} {b : Bool} {g : Fabric} {d : VField} (h : Pan ∞ p b g d) :
    Clear ∞ p (drift b g d).uncurry := by
  rw [drift_eq]
  exact (h.pde.map slant).sub ((h.a.grad le_rfl).map bend)

lemma Plate.drift_bill (h : Plate B p G d) (b : Bool) :
    Bill B p (drift b G d).uncurry := by
  simp only [drift_eq]
  exact ((h.pde b).map slant).sub ((h.a b).grad.map bend)

theorem plateProvider [PanAPI] [WeatherAPI] [ReducedAPI] : PlateAPI where
  pantry {D} ht := by
    have hr := ht.report
    have hb := plate hr hr.base hr.d ht.echo_base ht.echo_d
    exact {
      raw := plate hr hr.raw hr.dRaw ht.echo_raw ht.echo_dRaw
      exact := plate hr hr.exact hr.d ht.echo_exact ht.echo_d
      base := hb
      exact_near := fit hr hr.fade_exact hr.d hr.dRaw hr.d_near
      base_near := fit hr hr.fade_base hr.d hr.dRaw hr.d_near
      pan := basePan hr
      drift_clear b := (basePan hr b).mono Pan.drift_clear
      drift_bill := hb.drift_bill
      gust _ hg := plate hr (hr.gust hg) hr.d hg.echo ht.echo_d
      fit _ _ hh hn := fit hr (hr.fade (hr.gust hh) hn) hr.d hr.d (cdRefl _)
    }

end High

/-!
## Low coefficients in a gust

The high-order comparison needs high closeness through *all* jets
of two gusts. Here we only have C⁰ closeness and scaled-gradient
closeness to the smooth background:

* `Swift` controls changing fields in that regime.
* The principal matrix is smooth in `torU`; we compare gradients
  using `Swift`.
* Affine structure in the gradient handles the first-order coefficient `Pof.b`
  and both auxiliary equations. Indeed the only wild directions in the
  calibration parameters are pulse directions. For the constraint wave and
  `Pof.b` they drop out entirely. For the gauge-vector equation we use
  the additional `Dew` hypothesis.
* Combining with the high-order comparison of base to raw gives
  `Rifting` and `Across`.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

structure Hush (B : Budget) (a a₀ : Hy E) : Prop where
  ref : ‖a₀‖ ≲[lvl] 1
  small : ‖a - a₀‖ ≺[B] 1

namespace Hush

variable {B : Budget} {a a₀ : Hy E}

lemma refl (h : ‖a‖ ≲[lvl] 1) : Hush B a a :=
  ⟨h, by simp only [sub_self]; vgrow []⟩

lemma prod {b b₀ : Hy F} (h : Hush B a a₀) (h' : Hush B b b₀) :
    Hush B (a, b) (a₀, b₀) := by
  constructor
  · vgrow [h.ref, h'.ref]
  · simp only [Prod.mk_sub_mk]
    vgrow [h.small, h'.small]

lemma congr {a' b : Hy E} (h : Hush B a a₀) (e : Ev (a = a')) (e₀ : Ev (a₀ = b)) :
    Hush B a' b := by
  constructor
  · vgrow [h.ref, e₀]
  · have ee : Ev (a - a₀ = a' - b) := filter_all _ => congrArg₂ (· - ·) ¡e ¡e₀
    vgrow [h.small, ee]

lemma fst {p p₀ : Hy (E × F)} (h : Hush B p p₀) : Hush B p.1 p₀.1 := by
  constructor
  · vgrow [h.ref]
  · change ‖(p-p₀).1‖ ≺[B] 1
    vgrow [h.small]

lemma snd {p p₀ : Hy (E × F)} (h : Hush B p p₀) : Hush B p.2 p₀.2 := by
  constructor
  · vgrow [h.ref]
  · change ‖(p-p₀).2‖ ≺[B] 1
    vgrow [h.small]

lemma const (b : E) : Hush B b b := refl (.const _)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma post (h : Hush B a a₀) (hl : lvl ≤ B)
    {z : Hy E} (hz : NearStd 1 z a₀) {q : E → F} (hq : Ev (ContDiffAt ℝ ∞ q z)) :
    Hush B (q a) (q a₀) := by
  refine ⟨(hz.map (.const q) (hq.mono fun hi => hi.continuousAt)).bound_norm, ?_⟩
  have ht : Tray B 0 (fun _ => a) (fun _ => a₀) := by
    intro k
    exact ⟨_, h.small, .of_right (.const (h.ref.mono hl)) h.small.bound (.const (.refl _))⟩
  obtain ⟨_, ht', hp⟩ := ht.post hl hz hq 0
  exact fun hn => ht' (hn.trans hp.val)

lemma map [FiniteDimensional ℝ E] (h : Hush B a a₀) (hl : lvl ≤ B)
    {q : E → F} (hq : ContDiff ℝ ∞ q) :
    Hush B (q a) (q a₀) := by
  obtain ⟨_, hz⟩ := NearStd.of_bounded h.ref
  exact h.post hl hz (.of_forall hq.contDiffAt)

lemma weight {s : Hy ℝ} (h : Hush B (s • a) (s • a₀)) :
    s * ‖a - a₀‖ ≺[B] 1 := by
  have he := h.small
  simp only [← smul_sub, norm_smul] at he
  vgrow [he]

end Hush

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma j1_est {k : ℕ} (hk : 1 ≤ k) {f g : X4 → E} {x : X4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖j1 f x - j1 g x‖ ≤ jnorm k (f - g) x := by
  refine max_le (norm_le_jnorm k (f - g) x)
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i => ?_)
  apply le_trans _ (fderiv_le_jnorm hk)
  rw [fderiv_sub hf hg]
  simpa [Pi.norm_single] using! (fderiv ℝ f x - fderiv ℝ g x).le_opNorm (Pi.single i 1)

/-- Weighted comparison of first jets. -/
structure Swift (B : Budget) (s : Hy ℝ) (x : Hy X4) (f g : Hy (X4 → E)) : Prop where
  diff : Ev (DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x)
  val : Hush B (f x) (g x)
  grad : Hush B (s • grad f x) (s • grad g x)

namespace Swift
variable {B : Budget} {s : Hy ℝ} {x : Hy X4} {f g : Hy (X4 → E)}

lemma weighted (h : Swift B s x f g) : s * ‖SmoothBranching.grad f x - SmoothBranching.grad g x‖ ≺[B] 1 :=
  h.grad.weight

lemma mk' (hs : s ≲[lvl] 1) (hg : AllJetAt lvl 1 g x)
    (hd : Ev (DifferentiableAt ℝ f x))
    (hv : ‖f x - g x‖ ≺[B] 1)
    (hw : s * ‖SmoothBranching.grad f x - SmoothBranching.grad g x‖ ≺[B] 1) :
    Swift B s x f g := by
  have hq := (Tray.refl hg).grad.left 0
  refine ⟨ev_and.mpr ⟨hd, (hg 1).cd.mono fun hi => hi.differentiableAt (by simp)⟩,
    ⟨(hg 0).val, hv⟩, ⟨?_, ?_⟩⟩
  · vgrow [hs, hq.val]
  · simp only [← smul_sub]
    vgrow [hw]

lemma refl (hs : s ≲[lvl] 1) (hf : AllJetAt lvl 1 f x) :
    Swift B s x f f :=
  mk' hs hf ((hf 1).cd.mono fun hi => hi.differentiableAt (by simp))
    (by simp only [sub_self]; vgrow []) (by simp only [sub_self]; vgrow [])

lemma congr {f' g' : Hy (X4 → E)} (h : Swift B s x f g)
    (l : Ev (f =ᶠ[𝓝 x] f')) (r : Ev (g =ᶠ[𝓝 x] g')) : Swift B s x f' g' where
  diff := filter_all _ => ⟨(¡l).differentiableAt_iff.mp (¡h.diff).1,
    (¡r).differentiableAt_iff.mp (¡h.diff).2⟩
  val := h.val.congr (l.mono EventuallyEq.eq_of_nhds) (r.mono EventuallyEq.eq_of_nhds)
  grad := h.grad.congr (l.mono fun hi => congrArg _ (grad_congr hi))
    (r.mono fun hi => congrArg _ (grad_congr hi))

variable [FiniteDimensional ℝ E]

lemma prod [FiniteDimensional ℝ F] {f' g' : Hy (X4 → F)}
    (h : Swift B s x f g) (h' : Swift B s x f' g') (hl : lvl ≤ B) :
    Swift B s x (fun y => (f y, f' y)) (fun y => (g y, g' y)) := by
  have hp : ContDiff ℝ ∞ (fun z : (Ix → E) × (Ix → F) => fun i => (z.1 i, z.2 i)) :=
    contDiff_pi.mpr fun i => (contDiff_pi.mp contDiff_fst i).prodMk
      (contDiff_pi.mp contDiff_snd i)
  have hg (p : X4 → E) (q : X4 → F) (t : ℝ) (y : X4)
      (hp : DifferentiableAt ℝ p y) (hq : DifferentiableAt ℝ q y) :
      (fun i => ((t • SmoothBranching.grad p y) i, (t • SmoothBranching.grad q y) i)) =
      t • SmoothBranching.grad (fun z => (p z, q z)) y := by
    funext i
    have he := DFunLike.congr_fun ((hp.hasFDerivAt.prodMk hq.hasFDerivAt).fderiv) (Pi.single i 1)
    exact congrArg (t • ·) he.symm
  exact ⟨filter_all _ => ⟨(¡h.diff).1.prodMk (¡h'.diff).1, (¡h.diff).2.prodMk (¡h'.diff).2⟩,
    h.val.prod h'.val, ((h.grad.prod h'.grad).map hl hp).congr
      (filter_all _ => hg f _ _ _ (¡h.diff).1 (¡h'.diff).1)
      (filter_all _ => hg g _ _ _ (¡h.diff).2 (¡h'.diff).2)⟩

lemma post (h : Swift B s x f g) (hl : lvl ≤ B)
    {z : Hy E} (hz : NearStd 1 z (g x)) {q : E → F} (hq : Ev (ContDiffAt ℝ ∞ q z)) :
    Swift B s x (q ∘ f) (q ∘ g) := by
  let m (p : E × (Ix → E)) := fun i => fderiv ℝ q p.1 (p.2 i)
  obtain ⟨w, hw⟩ := NearStd.of_bounded h.grad.ref
  have hm : Ev (ContDiffAt ℝ ∞ m (z, w)) :=
    hq.mono fun hi => contDiffAt_pi.mpr fun i =>
      ((hi.fderiv_right le_rfl).comp (z, w) (f := Prod.fst) contDiffAt_fst).clm_apply
        (contDiffAt_pi.mp contDiffAt_snd i)
  have d (a : Hy E) (ha : NearStd 1 z a) : Ev (DifferentiableAt ℝ q a) :=
    ha.ev (.const _) (hq.mono fun hi =>
      ((hi.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide)).mono
        fun _ hj => hj.differentiableAt one_ne_zero)
  have d₁ := d (f x) (hz.of_close (by vgrow [hl, h.val.small]))
  have d₂ := d (g x) hz
  refine ⟨filter_all _ => ⟨(¡d₁).comp x (¡h.diff).1, (¡d₂).comp x (¡h.diff).2⟩,
    h.val.post hl hz hq, ((h.val.prod h.grad).post hl (hz.prod hw) hm).congr ?_ ?_⟩
  · exact filter_all _ => funext fun _ => by
      simp [m, SmoothBranching.grad, pd_comp ¡d₁ (¡h.diff).1]
  · exact filter_all _ => funext fun _ => by
      simp [m, SmoothBranching.grad, pd_comp ¡d₂ (¡h.diff).2]

lemma map (h : Swift B s x f g) (hl : lvl ≤ B)
    {q : E → F} (hq : ContDiff ℝ ∞ q) :
    Swift B s x (fun y => q (f y)) (fun y => q (g y)) := by
  obtain ⟨_, hz⟩ := NearStd.of_bounded h.val.ref
  exact h.post hl hz (.of_forall hq.contDiffAt)

end Swift

namespace Swift
variable {B : Budget} {s t : Hy ℝ} {x : Hy X4} {f g : Hy (X4 → E)}

lemma shift (v : Hy X4) (h : Swift B s (x + v) f g) (e : Ev (s = t)) :
    Swift B t x (fun y => f (y + v)) (fun y => g (y + v)) where
  diff := h.diff.mono fun hi =>
    ⟨hi.1.comp x (differentiableAt_id.add_const _), hi.2.comp x (differentiableAt_id.add_const _)⟩
  val := h.val
  grad := by
    apply h.grad.congr <;>
      exact e.mono fun hi => funext fun _ => by simp [hi, SmoothBranching.grad, pd, fderiv_comp_add_right]

end Swift

variable {D : Desk} {R : Bool → Hy (X4 → ℝ)}
open PDE House.Desk

lemma Apron.swift {r R₁} (m : Apron r R₁) {B : Budget} {b : Bool}
    (hr : D.WeightOK R)
    {a d : Hy (X4 → ℝ → E)} (c : E)
    (ha : Ev (∀ y, a y 0 = c)) (hd : Ev (∀ y, d y 0 = c))
    (h : ∀ y : Hy X4, Ev (rad (sp y) ≤ R₁) → Swift B (R b y) y (m.raw a) (m.raw d))
    (x : Hy X4) :
    Swift B (R b x) x (m.extend a) (m.extend d) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (show Ev (∃ n, reduce4 x = x + latt4 n) from
    .of_forall (exists_reduce4 x))
  let y : Hy X4 := x + latt4 n
  have k : Swift B (R b y) y (m.raw a) (m.raw d) := by
    rcases ev_or.mp (show Ev (rad (sp y) ≤ R₁ ∨ _) from .of_forall (le_total ..)) with hy|hy
    · exact h y hy
    · refine (Swift.refl (f := fun _ => c) (hr.bound b _) (fun _ => .const (.const _))).congr ?_ ?_
      · exact filter_all _ => ((m.raw_outer _ ¡hy).trans (Eventually.of_forall ¡ha)).symm
      · exact filter_all _ => ((m.raw_outer _ ¡hy).trans (Eventually.of_forall ¡hd)).symm
  exact (Swift.shift _ k ((hr.weight b).mono fun hi =>
    PerOn.add_latt4 (I := univ) hi.per trivial _)).congr
    (filter_all _ => (m.shifted ¡ha ¡hn).symm)
    (filter_all _ => (m.shifted ¡hd ¡hn).symm)

open Spark

/-- First-order coefficient operation. -/
structure Mild (p : Param × Jet1 (Ten ℝ) → E) : Prop where
  cd {z} : Reduced.Good z.2.1 → ContDiffAt ℝ ∞ p z
  affine {u} (h : Reduced.Good u) (a : Param) : IsAffine (fun d => p (a, u, d))

lemma Mild.scale {p : Param × Jet1 (Ten ℝ) → E} (m : Mild p)
    {u} (h : Reduced.Good u) (a : Param) (s : ℝ) (d) :
    p (a, u, s • d) + (s-1) • p (a, u, 0) = s • p (a, u, d) := by
  rw [show p (a, u, d) = _ from m.affine h a d,
    show p (a, u, s • d) = _ from m.affine h a (s • d)]
  simp only [map_smul]
  module

lemma Mild.hush {p : Param × Jet1 (Ten ℝ) → E} (m : Mild p)
    {B : Budget} (hl : lvl ≤ B) {s : Hy ℝ} (hs : s ≲[lvl] 1)
    {a a₀ : Hy Param} {u u₀ z : Hy (Ten ℝ)} {d d₀ : Hy (Ix → Ten ℝ)}
    (ha : Hush B a a₀) (hu : Hush B u u₀) (hd : Hush B (s • d) (s • d₀))
    (hz : NearStd 1 z u₀) (hg : Ev (Reduced.Good z)) :
    Hush B (s • p (a, u, d)) (s • p (a₀, u₀, d₀)) := by
  obtain ⟨_, ht⟩ := NearStd.of_bounded (x := s) (k := 1) (by vgrow [hs])
  obtain ⟨_, hb⟩ := NearStd.of_bounded ha.ref
  obtain ⟨_, hw⟩ := NearStd.of_bounded hd.ref
  let q (y : ℝ × Param × Jet1 (Ten ℝ)) :=
    p y.2 + (y.1 - 1) • p (y.2.1, y.2.2.1, 0)
  have cd (y) (hy : Reduced.Good y.2.2.1) : ContDiffAt ℝ ∞ q y :=
    ((m.cd hy).comp y contDiffAt_snd).add
      ((contDiffAt_fst.sub contDiffAt_const).smul (ContDiffAt.comp y (m.cd (by exact hy))
        (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk contDiffAt_const))))
  refine (((Hush.refl ht.bound_norm).prod (ha.prod (hu.prod hd))).post hl
    (ht.prod (hb.prod (hz.prod hw))) (hg.mono fun hi => cd _ hi)).congr ?_ ?_
  · have hy : NearStd 1 z u := hz.of_close (by vgrow [hl, hu.small])
    exact (hy.ev (.const _) (hg.mono isOpen_good.eventually_mem)).mono fun hi => m.scale hi a s d
  · exact (hz.ev (.const _) (hg.mono isOpen_good.eventually_mem)).mono fun hi => m.scale hi a₀ s d₀

lemma mild_c [ReducedAPI] : Mild cw :=
  ⟨fun h => cw_cd contDiffAt_id h, fun h => cw_affine h⟩

lemma mild_x [ReducedAPI] : Mild xw :=
  ⟨fun h => xw_cd contDiffAt_id h, fun h => xw_affine h⟩

lemma mild_p [ReducedAPI] : Mild form.linB :=
  ⟨fun h => Form.smoothAt.linB (form_smoothAt h), fun h a => linB_affine a h⟩

/-! ## Raw to current comparison -/

variable {G : Hy Fabric}

abbrev saving (D : Desk) := Budget.subpow 0 D.K
abbrev cost (D : Desk) := Budget.poly 0 D.K

/-- Collate the ordinary and the low-regularity inputs. -/
structure Shell (D : Desk) (R : Bool → Hy (X4 → ℝ)) (G : Hy Fabric) : Prop where
  report : D.Report
  pantry : Pantry D
  weight : D.WeightOK R
  low : D.GustLow G R
  eye (b : Bool) : Ev (∀ y, rad (sp y) ≤ 0.139 →
    DifferentiableAt ℝ (outU b G) y ∧
    DifferentiableAt ℝ (outS b D.d (-gau D.d G)) y)

namespace Shell

variable (h : Shell D R G)
include h

lemma rawOK : D.RawOK := h.report.rawOK

lemma weaker : Budget.subpow 1 D.K ≤ saving D :=
  h.rawOK.huge.subpow_anti (by decide)

lemma save : lvl ≤ saving D := by
  refine le_trans ?_ h.weaker
  rintro x ⟨c, hc, hx⟩
  ugrow [hx, hc.subpow_ok D.K]

lemma grow : lvl ≤ cost D :=
  h.save.trans (Budget.subpow_le_poly ..)

lemma warm : D.Warm G := h.report.warm_gust h.low

variable (b : Bool)

lemma u (x : Hy X4) :
    Swift (saving D) (R b x) x (torU b G) (torU b D.base) := by
  refine screen.swift h.weight _ (.of_forall fun _ => Tone.shrink_zero _)
    (.of_forall fun _ => Tone.shrink_zero _) (fun y hy => ?_) x
  have hw := h.weight.bound b y
  refine ((Swift.refl hw (screen.jet_mask hy)).prod ?_ h.save).map h.save Tone.shrink_contDiff
  refine Swift.mk' hw (h.report.base.outU b hy)
    (filter_all _ => ((¡(h.eye b)) _ ¡hy).1) (h.report.close h.low b hy) ?_
  change R b y * ‖(j1 (outU b G) y - j1 (outU b D.base) y).2‖ ≺[saving D] 1
  vgrow [h.report.weight h.weight.cover h.low b hy]

lemma a (x : Hy X4) :
    Swift (saving D) (R b x) x (aof b G) (aof b D.base) := by
  obtain ⟨_, hz, hg⟩ := near_u h.report h.report.base.toWarm b x
  exact (h.u b x).post h.save hz (hg.mono (psym_cd contDiffAt_id))

open Render (grav)

lemma gau_cd : CdAll lvl (-gau D.d D.base) :=
  fun k => (Tiny.cdn k).neg (h.report.base.gau h.report.d k)

lemma param_ref (x : Hy X4) : ‖torParam b D.base D.d x‖ ≲[lvl] 1 :=
  ((tray_param h.report (h.report.fade h.report.base (cdRefl _))
    h.report.d (cdRefl _) b).left 0).val

lemma param_pulse (x : Hy X4) :
    Ev (Pulse (torParam b G D.d x - torParam b D.base D.d x)) := by
  have hp := diff_outS h.report.toFrameReport le_rfl h.report.d h.gau_cd b
  filter_upwards [h.eye b, hp] with _ he hp
  exact pulse_spool _ _ _ (fun _ hy => (he _ hy).2) hp

lemma damp_param (hd : D.Dew G) (x : Hy X4) :
    Hush (saving D) (spool b D.d (-gau D.d G) (grav D.base) x)
      (torParam b D.base D.d x) := by
  refine ⟨h.param_ref b x, ?_⟩
  let y : Hy X4 := reduce4 x
  let t : Hy ℝ := screen.mask (sp y)
  let a : Hy VField := -gau D.d G
  let a₀ : Hy VField := -gau D.d D.base
  change ‖t • outParam b D.d a (grav D.base) y - t • outParam b D.d a₀ (grav D.base) y‖ ≺[_] 1
  simp only [← smul_sub]
  have hv := Tiny.cdn (E := V 4) (n := 4) 1
  rcases ev_or.mp (show Ev (rad (sp y) ≤ 0.139 ∨ _) from .of_forall (le_total ..)) with hy|hy
  · have ht := (screen.jet_mask (B := saving D) hy 0).val
    have ha : a - a₀ ≺₀g[saving D, cdGauge 1] 1 :=
      (hv.neg hd).congr (.of_forall (neg_sub' ..))
    have hd₀ : Ev (IsCd 1 D.d) := by simpa using (h.report.d 1).tiny_isCd
    have ha₀ : Ev (IsCd 1 a₀) := by simpa using (h.gau_cd 1).tiny_isCd
    vgrow [ht, h.report.param_close (d' := D.d) (w := grav D.base) h.save hd₀ ha₀
      (by simp only [sub_self]; exact hv.zero) ha b hy]
  · have ht : Ev (t = 0) := hy.mono fun hi => (screen.outer hi).self_of_nhds
    vgrow [ht]

variable [ReducedAPI]

omit [ReducedAPI] in
lemma apply {p : Param × Jet1 (Ten ℝ) → E} (m : Mild p)
    (x : Hy X4) {a : Hy Param} (ha : Hush (saving D) a (torParam b D.base D.d x))
    (he : Ev (Reduced.Good (torU b G x) →
      p (torParam b G D.d x, j1 (torU b G) x) = p (a, j1 (torU b G) x))) :
    Hush (saving D) (R b x • p (torParam b G D.d x, j1 (torU b G) x))
      (R b x • p (torParam b D.base D.d x, j1 (torU b D.base) x)) := by
  obtain ⟨_, hz, hg⟩ := near_u h.report h.report.base.toWarm b x
  exact (m.hush h.save (h.weight.bound b x) ha (h.u b x).val (h.u b x).grad hz hg).congr
    (filter_all _ => congrArg (R b x • ·) ((¡he) (good_u ¡h.warm.slice b _)).symm)
    (.of_forall rfl)

lemma p_lower (x : Hy X4) :
    Hush (saving D) (R b x • (Pof b G D.d x).b) (R b x • (Pof b D.base D.d x).b) := by
  refine h.apply b mild_p x (Hush.refl (h.param_ref b x)) ((h.param_pulse b x).mono ?_)
  intro _ hp hg
  simpa only [add_sub_cancel] using! linB_pulse (torParam b D.base D.d x) hg (j1 (torU b G) x).2 hp

lemma c_lower (x : Hy X4) :
    Hush (saving D) (R b x • Cof b G D.d x) (R b x • Cof b D.base D.d x) := by
  refine h.apply b mild_c x (Hush.refl (h.param_ref b x)) ((h.param_pulse b x).mono ?_)
  rintro _ ⟨a, t, e⟩ hg
  rewrite [show torParam b G D.d x = torParam b D.base D.d x + pulse a t by
    rw [← e, add_sub_cancel]]
  exact cw_pulse (by exact hg) _ _ _

omit h in
lemma spool_x (b : Bool) (d a : VField) (w v : Fabric) (x : X4) (j : Jet1 (Ten ℝ))
    (hg : Reduced.Good j.1) :
    xw (spool b d a w x, j) = xw (spool b d a v x, j) := by
  have aux (p q : Param) (h₁ : p.1 = q.1) (h₂ : p.2.1 = q.2.1) (h₃ : p.2.2.2 = q.2.2.2) :
      xw (p, j) = xw (q, j) := by
    have e : p - q = pulse 0 (p.2.2.1 - q.2.2.1) :=
      Prod.ext (sub_eq_zero.mpr h₁) (Prod.ext (sub_eq_zero.mpr h₂)
        (Prod.ext rfl (sub_eq_zero.mpr h₃)))
    rewrite [show p = q + pulse 0 (p.2.2.1 - q.2.2.1) by rw [← e, add_sub_cancel]]
    exact xw_stress q hg _
  exact aux _ _ rfl rfl rfl

lemma x_lower (hd : D.Dew G) (x : Hy X4) :
    Hush (saving D) (R b x • Xof b G D.d x) (R b x • Xof b D.base D.d x) := by
  exact h.apply b mild_x x (h.damp_param b hd x)
    (.of_forall fun hg => spool_x b D.d (-gau D.d G) _ _ x (j1 _ _) hg)

end Shell

lemma rift {I : Type} [Fintype I]
    {n : ℕ} {K : Hy ℝ} {R : Hy (X4 → ℝ)}
    {L₀ L : Hy (X4 → LC I ℝ)}
    (ha : Steeply n K R (fun y => (L₀ y).a) (fun y => (L y).a))
    (hb : Slips n K R (fun y => (L₀ y).b) (fun y => (L y).b)) :
    Rifting n K R (Ground.curry L₀) (Ground.curry L) where
  a := by unfold canyonA; simpa only [Ground.uncurry_curry] using ha
  b := by unfold canyonB; simpa only [Ground.uncurry_curry] using hb

lemma cross {I : Type} [Fintype I]
    {n : ℕ} {K : Hy ℝ} {R : Hy (X4 → ℝ)}
    {L₀ L : Hy (X4 → LC I ℝ)}
    (ha : Steeply n K R (fun y => (L₀ y).a) (fun y => (L y).a))
    (hb : Slips n K R (fun y => (L₀ y).b) (fun y => (L y).b))
    (hc : Slips n K R (fun y => (L₀ y).c) (fun y => (L y).c)) :
    Across n K R (Ground.curry L₀) (Ground.curry L) where
  toRifting := rift ha hb
  c := by unfold canyonC; simpa only [Ground.uncurry_curry] using hc

lemma Tray.hush {x : Hy X4} {f g : Hy (X4 → E)} (h : Tray lvl x f g) :
    Hush lvl (f x) (g x) := by
  obtain ⟨_, ha, hp⟩ := h 0
  exact ⟨hp.right.val, fun hn => ha (hn.trans hp.val)⟩

namespace Shell
variable (h : Shell D R G) (b : Bool)
include h

lemma slip {f₀ f g : Hy (X4 → E)}
    (href : ∀ x : Hy X4, Hush lvl (g x) (f₀ x))
    (hs : ∀ x : Hy X4, Hush (saving D) (R b x • f x) (R b x • g x)) :
    Slips 1 D.K (R b) f₀ f :=
  ⟨g, fun x => ⟨(href x).small, fun hn => (hs x).weight (hn.mono h.weaker)⟩⟩

variable [ReducedAPI]

lemma near (x : Hy X4) : Trays lvl b D.base D.d D.raw D.dRaw x :=
  trays h.report h.report.fade_base h.report.d h.report.dRaw h.report.d_near b x

lemma steep {a : Hy (X4 → Mat 4 4)}
    (ha : ∀ x : Hy X4, Swift (saving D) (R b x) x a (aof b D.base)) :
    Steeply 1 D.K (R b) (aof b D.raw) a where
  grad := h.slip b (fun x => (h.near b x).a.grad.hush) fun x => (ha x).grad
  frames := by
    obtain ⟨B, δ, hB, hδ, hr⟩ := h.weight.reach b
    refine ⟨aof b D.base, B, δ, hB, hδ, ?_, fun x => ?_⟩
    · filter_upwards [hr, h.pantry.pan b] with _ hr hp
      exact ⟨hr, hp.a.cd.of_le (by decide), hp.good⟩
    · have t := (h.near b x).a
      exact ⟨(t.prod t.grad).hush.small, fun hn => (ha x).val.small (hn.mono h.weaker)⟩

lemma slip_p :
    Slips 1 D.K (R b) (fun x => (Pof b D.raw D.dRaw x).b) (fun x => (Pof b G D.d x).b) :=
  h.slip b (g := fun x => (Pof b D.base D.d x).b)
      (fun x => (h.near b x).p.hush.snd.fst) (h.p_lower b)

lemma p_rift : Rifting 1 D.K (R b)
    (Ground.curry (Pof b D.raw D.dRaw)) (Ground.curry (Pof b G D.d)) :=
  rift (h.steep b (h.a b)) (h.slip_p b)

lemma c_cross : Across 1 D.K (R b)
    (Ground.curry (Cof b D.raw D.dRaw)) (Ground.curry (Cof b G D.d)) :=
  cross (h.steep b (h.a b))
    (h.slip b (g := fun x => (Cof b D.base D.d x).b)
      (fun x => (h.near b x).c.hush.snd.fst) fun x => (h.c_lower b x).snd.fst)
    (h.slip b (g := fun x => (Cof b D.base D.d x).c)
      (fun x => (h.near b x).c.hush.snd.snd) fun x => (h.c_lower b x).snd.snd)

lemma x_cross (hd : D.Dew G) : Across 1 D.K (R b)
    (Ground.curry (Xof b D.raw D.dRaw)) (Ground.curry (Xof b G D.d)) :=
  cross (h.steep b (h.a b))
    (h.slip b (g := fun x => (Xof b D.base D.d x).b)
      (fun x => (h.near b x).xw.hush.snd.fst) fun x => (h.x_lower b hd x).snd.fst)
    (h.slip b (g := fun x => (Xof b D.base D.d x).c)
      (fun x => (h.near b x).xw.hush.snd.snd) fun x => (h.x_lower b hd x).snd.snd)

end Shell

/-! ## Expansion from a chamber -/

local notation "MatField" => (X4 → Mat 4 4)

def Tips (D : Desk) (b : Bool) (R : Hy (X4 → ℝ)) (A : Hy MatField) : Prop :=
  ∀ x : Hy X4, Swift (saving D) (R x) x A (aof b D.base)

/-- Principal matrices with full regularity. -/
structure Elm (D : Desk) (b : Bool) (R : Hy (X4 → ℝ)) (A : Hy MatField) : Prop where
  bill : Bill (cost D) D.p A
  good : Ev (∀ x, GoodA (A x))
  tips : Tips D b R A

namespace Shell
variable (h : Shell D R G) {b : Bool} {A : Hy MatField}
include h

lemma actual (hg : D.Gust G R) (b : Bool) : Elm D b (R b) (aof b G) :=
  let plate := h.pantry.gust h.weight hg
  ⟨plate.a b, (plate.pan b 0).mono Pan.good, h.a b⟩

lemma good (ht : Tips D b (R b) A)
    (hs : Ev (∀ x, (A x).IsSymm ∧ A x 0 0 = -1)) : Ev (∀ x, GoodA (A x)) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨u, hu, hg⟩ := near_u h.report h.report.base.toWarm b x
  have hn : NearStd 1 (psym u) (aof b D.base x) := hu.map (.const _)
    (hg.mono fun hh => (psym_cd (n := 0) contDiffAt_id hh).continuousAt)
  have hm : NearStd 1 (psym u) (A x) := hn.of_close (by vgrow [h.save, (ht x).val.small])
  have he := hm.ev (.const _) (hg.mono fun hh => hh.goodA.1.eventually_symm)
  exact filter_all _ => ⟨(¡he) ((¡hs) x).1, ((¡hs) x).2⟩

lemma expand_tips (ha : Patch D b (R b) A) :
    Tips D b (R b) (expand D.base b A) := by
  intro x
  have hc := (h.pantry.base.a b).jet
  have href (y : Hy X4) := Swift.refl (B := saving D) (h.weight.bound b y) (hc y)
  have w : Swift (saving D) (R b x) x
      (pad.extend fun y t => t • (A y - aof b D.base y))
      (pad.extend fun y t => t • (aof b D.base y - aof b D.base y)) := by
    refine pad.swift (b := b) h.weight (0 : Mat 4 4) ?_ ?_ (fun y hy => ?_) x
    · exact .of_forall fun _ => zero_smul ℝ _
    · exact .of_forall fun _ => zero_smul ℝ _
    have hw := h.weight.bound b y
    have s : Swift (saving D) (R b y) y A (aof b D.base) := Swift.mk' hw (hc y)
      (filter_all _ => ((¡ha.clear) _ ¡hy).2.1.differentiableAt (by decide))
      (ha.close y hy) (ha.weighted y hy)
    exact ((Swift.refl hw (pad.jet_mask hy)).prod (s.prod (href y) h.save) h.save).map
      h.save (contDiff_fst.smul (contDiff_snd.fst.sub contDiff_snd.snd))
  refine (((href x).prod w h.save).map h.save (contDiff_fst.add contDiff_snd)).congr
    (.of_forall (.refl ..)) (.of_forall (Eventually.of_forall ?_))
  intro y
  simp [Apron.extend, periodize4, Apron.raw]

lemma expand_clear (ha : Patch D b (R b) A) :
    Ev (Clear ∞ D.p (expand D.base b A)) := by
  filter_upwards [ha.clear, h.pantry.pan b] with _ hi hp
  unfold expand
  apply Clear.make
  · refine hp.a.cd.add (pad.cd (fun _ => zero_smul ℝ _) (fun y hy => ?_))
    exact pad.smooth_mask.contDiffAt.smul ((hi _ hy.le).2.1.sub hp.a.cd.contDiffAt)
  · intro n
    exact (hp.a.lattice n).add (fun _ => (pad.per _).add_latt4 trivial n)
  · refine hp.a.clock.add (pad.periodic (fun _ => zero_smul ℝ _) fun y hy => ?_)
    funext t
    unfold Desk.P at hi
    rw [hp.a.clock y, (hi _ hy.le).2.2]

lemma expand_bill (ha : Patch D b (R b) A) :
    Bill (cost D) D.p (expand D.base b A) := by
  have hc := ((h.pantry.base.a b).mono h.grow).jet
  refine bill (fun k => (h.expand_clear ha).mono fun hi =>
    hi.lower (WithTop.coe_le_coe.mpr le_top)) fun x => (hc x).add ?_
  suffices let f : Hy MatField := pad.extend fun y t => t • (A y - aof b D.base y)
          Tray (cost D) x f f from this.left
  refine pad.tray 0 (.of_forall fun _ => zero_smul ℝ _) (.of_forall fun _ => zero_smul ℝ _)
    (fun y hy => (Tray.refl (pad.jet_mask hy)).smul (Tray.refl (AllJetAt.sub ?_ (hc y))))
  exact fun k => ⟨filter_all _ => ((¡ha.clear) _ ¡hy).2.1.of_le
    (WithTop.coe_le_coe.mpr le_top), ha.jets k y hy⟩

lemma expanded (ha : Patch D b (R b) A) :
    Elm D b (R b) (expand D.base b A) := by
  have ht := h.expand_tips ha
  refine ⟨h.expand_bill ha, h.good ht ?_, ht⟩
  filter_upwards [ha.clear, h.pantry.pan b] with _ hi hp x
  have hg := hp.good x
  simp only [expand, Pi.add_apply, Apron.extend, periodize4, Apron.raw]
  rcases le_total (rad (sp (reduce4 x))) 0.137 with hy|hy
  · have h₀ := hp.good (reduce4 x)
    have h₁ := (hi _ hy).1
    exact ⟨hg.1.isSymm.add ((h₁.1.isSymm.sub h₀.1.isSymm).smul _),
      by simp [hg.2, h₀.2, h₁.2]⟩
  · rw [(pad.outer hy).self_of_nhds, zero_smul, add_zero]
    exact ⟨hg.1.isSymm, hg.2⟩

end Shell

/-! ## Comparison waves (divergence lead terms) -/

lemma Tray.map {B : Budget} {x : Hy X4} {f g : Hy (X4 → E)}
    (h : Tray B x f g) (L : E →L[ℝ] F) : Tray B x (fun y => L (f y)) (fun y => L (g y)) := by
  intro k
  obtain ⟨_, ha, hp⟩ := h k
  exact ⟨_, ha, hp.map L⟩

lemma slip_map {n : ℕ} {K : Hy ℝ} {R : Hy (X4 → ℝ)} {f g : Hy (X4 → E)}
    (h : Slips n K R f g) (L : E →L[ℝ] F) :
    Slips n K R (fun y => L (f y)) (fun y => L (g y)) :=
  h.dom fun _ => by simp only [← map_sub]; vgrow []

def blend : Slant × (Ix → Mat 4 4) →L[ℝ] Slant :=
  ContinuousLinearMap.fst ℝ _ _ + bend.comp (ContinuousLinearMap.snd ℝ _ _)

lemma div_b (q : DivLC SymIx) (x : X4) :
    blend (q.b.uncurry x, grad q.a.uncurry x) = canyonB q.lc x := by
  change q.b.uncurry x + bend (grad q.a.uncurry x) = _
  rw [bend_divA, Ground.curry_uncurry]
  rfl

lemma div_across {n : ℕ} {K : Hy ℝ} {R : Hy (X4 → ℝ)} {q₀ q : Hy (DivLC SymIx)}
    (ha : Steeply n K R q₀.a.uncurry q.a.uncurry)
    (hb : Slips n K R q₀.b.uncurry q.b.uncurry)
    (hc : Slips n K R q₀.c.uncurry q.c.uncurry) :
    Across n K R q₀.lc q.lc where
  a := ha
  c := hc
  b := by
    have d := hb.prod ha.grad
    have e := slip_map d blend
    exact Slips.congr e (.of_forall (funext (div_b q₀))) (.of_forall (funext (div_b q)))

def recoil : Slant →L[ℝ] Slant :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => revSign i • -(v i).transpose
    map_add' := by
      intro a b
      funext i
      simp only [Pi.add_apply, Matrix.transpose_add, neg_add, smul_add]
    map_smul' := by
      intro t a
      funext i
      simp only [Pi.smul_apply, Matrix.transpose_smul, ← smul_neg, RingHom.id_apply]
      exact smul_comm _ _ _
  }

def trail : (Ix → Slant) →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (-∑ i, v i i).transpose
    map_add' := by intro a b; simp only [Pi.add_apply, Finset.sum_add_distrib,
      neg_add, Matrix.transpose_add]
    map_smul' := by intro t a; simp only [Pi.smul_apply, ← Finset.smul_sum,
      ← smul_neg, Matrix.transpose_smul, RingHom.id_apply]
  }

section
variable (b : Bool) (g : Fabric) (d : VField) (A : MatField)

lemma back_a :
    (q b g d A).back.a.uncurry = flipA ∘ A ∘ rev0 := rfl

lemma back_b :
    (q b g d A).back.b.uncurry = recoil ∘ (drift b g d).uncurry ∘ rev0 := by
  funext x
  simp only [Function.comp_apply, Ground.uncurry, rev0, tx_zero, sp_tx]
  rfl

lemma back_c :
    (q b g d A).back.c.uncurry = trail ∘ grad (drift b g d).uncurry ∘ rev0 := by
  funext x
  change ((0 : Block) - _).transpose = _
  rw [zero_sub]
  rfl

lemma lc_q :
    (q b g d A).lc.uncurry =
      fun x => (A x, blend ((drift b g d).uncurry x, grad A x), 0) := by
  have e : (q b g d A).a.uncurry = A := Ground.uncurry_curry A
  funext x
  refine Prod.ext (congrFun e x) (Prod.ext ?_ rfl)
  have h := div_b (q b g d A) x
  rw [e] at h
  exact h.symm

end

def qRef (b : Bool) (g : Fabric) (d : VField) : DivLC SymIx :=
  q b g d (aof b g)

lemma ref_a (b : Bool) (g : Fabric) (d : VField) :
    canyonA (qRef b g d).lc = aof b g := Ground.uncurry_curry (aof b g)

lemma ref_b (b : Bool) (g : Fabric) (d : VField) :
    canyonB (qRef b g d).lc = fun x => (Pof b g d x).b := by
  funext x
  unfold canyonB qRef
  rewrite [lc_q, drift_eq]
  exact sub_add_cancel _ _

namespace Shell
variable [ReducedAPI] (h : Shell D R G) (b : Bool)
include h

lemma near_drift (x : Hy X4) :
    Tray lvl x (drift b D.base D.d).uncurry (drift b D.raw D.dRaw).uncurry := by
  simp only [drift_eq]
  have ht := h.near b x
  exact (ht.p.map slant).sub (ht.a.grad.map bend)

lemma slip_drift :
    Slips 1 D.K (R b) (drift b D.raw D.dRaw).uncurry (drift b D.base D.d).uncurry :=
  .of_close fun x => (h.near_drift b x).hush.small

variable {A : Hy MatField}

lemma q_cross (ht : Tips D b (R b) A) :
    Across 1 D.K (R b) (qRef b D.raw D.dRaw).lc (q b D.base D.d A).lc := by
  refine div_across ?_ (h.slip_drift b) (.of_close (fun x => ?_))
  · simpa only [qRef, q, Ground.uncurry_curry] using h.steep b ht
  · exact (Hush.const _).small

lemma q_back (ht : Tips D b (R b) A) :
    Across 1 D.K (R b ∘ revT 0) (qRef b D.raw D.dRaw).back.lc (q b D.base D.d A).back.lc := by
  simp only [← rev0_eq, qRef]
  apply div_across
  · simp only [back_a]
    exact (h.steep b ht).rev
  · simp only [back_b]
    exact slip_map ((h.slip_drift b).comp rev0) recoil
  · have hs : Slips 1 D.K (R b) (grad (drift b D.raw D.dRaw).uncurry)
        (grad (drift b D.base D.d).uncurry) :=
      .of_close fun x => (h.near_drift b x).grad.hush.small
    simp only [back_c]
    exact slip_map (hs.comp rev0) trail

end Shell

lemma Clear.zero (k : ℕ∞ω) (p : ℕ) : Clear (E := E) k p (fun _ => 0) :=
  ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ => rfl⟩

lemma Bill.zero (B : Budget) (p : Hy ℕ) : Bill (E := E) B p (fun _ => 0) :=
  bill (fun _ => .of_forall (.zero ..)) fun _ _ => .zero

lemma bill_q {B : Budget} {p : Hy ℕ} {b : Bool} {g : Hy Fabric} {d : Hy VField} {A : Hy MatField}
    (hb : Bill B p (drift b g d).uncurry) (ha : Bill B p A) :
    Bill B p (q b g d A).lc.uncurry := by
  simp only [lc_q]
  exact ha.prod (((hb.prod ha.grad).map blend).prod (.zero ..))

lemma smooth_q {p : ℕ} {b : Bool} {g : Fabric} {d : VField} {A : MatField}
    (hb : Clear ∞ p (drift b g d).uncurry) (ha : Clear ∞ p A) :
    Clear ∞ p (q b g d A).lc.uncurry := by
  rewrite [lc_q]
  exact ha.prod (((hb.prod (ha.grad le_rfl)).map blend).prod (.zero ..))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.plateProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
