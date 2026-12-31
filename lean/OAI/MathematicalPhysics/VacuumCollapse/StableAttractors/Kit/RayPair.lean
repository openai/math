module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Residue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Ray estimates and paired differencing for placement

Compare two rays with nearby input state and times. By preservation of
the extended canonical one-form and Lipschitz bounds we obtain quadratic
accuracy for the momentum pairing of spacetime displacements, even in
the long tail (`Reg.contact`). Also tangential approximation along a
ray (`Reg.advance`). All in a gauge (primarily ordinary for finite runs,
subpower along live tails). `Sharp` here abstracts the inversion
estimate we'll use with the short sky chart from Second.

We work with global regular geometries, null rays with signed flight
time, nondegenerate launches (not necessarily unit frequency); endpoint
at target time, not target elapsed time. Euclidean spatial frequency;
spacetime velocity with time component one. Costs bounded in the gauge:
e.g. in `Reg.land_lip`, if the inputs (events, spatial momenta and
targets) differ at most at scale r, so do endpoint events.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

open scoped Accelerate FastAdditive
set_option autoImplicit false

open Extensions
open scoped VDom
open Ray Set _root_.Filter Topology

section
variable (G : X 4 → Mat 4) (x : X 4) (p : X 3) (t : ℝ)

/-- Direction flow. Input need not be normalized. -/
def run : Phase 3 := dflow G (x 0) t (X.tail x, p)
/-- Endpoint event. -/
def land : X 4 := X.cons t (run G x p t).1
/-- Endpoint direction (unit spatial covector). -/
def bearing : X 3 := (run G x p t).2
/-- Endpoint frequency, not frequency factor. -/
def charge : ℝ := freq (flow G 0 (x 0) t (X.tail x, p))
/-- Dress the spatial momentum: full spacetime covector at launch. -/
def coat : X 4 := cov (G x) 0 p
/-- Spacetime velocity at launch. -/
def tangent : X 4 := X.cons 1 (speed (G x) 0 p)
/-- Endpoint momentum (including frequency). -/
def burden : X 4 :=
  charge G x p t • coat G (land G x p t) (bearing G x p t)

end

/-- Spatial momentum bounded above/below (nonzero standard part). -/
def Shell {n : ℕ} (p : ℋ (X n)) : Prop := ∃ p₀, Cv p p₀ ∧ p₀ ≠ 0

/-- Unit frequency. -/
abbrev Aim {n : ℕ} (p : ℋ (X n)) : Prop := Ev (len p = 1)

/-- Global regularity with ordinary bounds. -/
def Reg (G : ℋ (X 4 → Mat 4)) : Prop := ∃ C : ℝ, Ev (Regular G C)

/-- Time spans with affordable flow distortion. -/
def Span (P : Gauge) (s t : ℋ ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → P.Dom (Real.exp (C * |t - s|)) 1

variable {P : Gauge} {a b r : ℋ ℝ}

/-! ## Tools -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {y z : ℋ E} {u v : E}

omit [NormedSpace ℝ E] in
theorem split_limits (h : Cv y u) (g : Cv z v) (e : u ≠ v) :
    (1 : ℋ ℝ) ≲ₒ ‖z - y‖ := by
  by_contra hh
  exact e (tendsto_nhds_unique (cv_offset h (G := ordinary) hh) g)

omit [NormedSpace ℝ E] in
theorem cv_lo (h : Cv y u) (e : u ≠ 0) :
    (1 : ℋ ℝ) ≲ₒ ‖y‖ := by
  by_contra hh
  exact e (tendsto_nhds_unique h (cv_zero_iff.mpr hh))

theorem post_lip {f : E → F} (h : Cv y u) (g : Cv z v)
    (hy : ContDiffAt ℝ 1 f u) (hz : ContinuousAt f v) :
    f z - f y ≲ₒ ‖z - y‖ := by
  by_cases e : u = v
  · subst v
    obtain ⟨C, S, hS, hL⟩ := hy.exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    evt [h.ev hS, g.ev hS] with h g
    rw [abs_norm]
    exact hL.norm_sub_le g h
  · exact ((g.post hz).dom.sub (h.post hy.continuousAt).dom).trans (split_limits h g e)

end

theorem smul_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : ℋ E} (hb : P.Dom b 1) (hv : P.Dom v 1)
    (da : P.Dom (b - a) r) (dv : P.Dom (w - v) r) :
    P.Dom (b • w - a • v) r := by
  have l := (hb.smul dv).congr_right (Ev.all (one_mul _))
  have r := (da.smul hv).congr_right (Ev.all (mul_one _))
  simpa only [smul_sub, sub_smul, sub_add_sub_cancel] using l.add r

section
variable {n : ℕ} {p q : ℋ (X n)}

theorem len_dom (h : P.Dom p r) : P.Dom (len p) r := by
  vdom [h, Ev.all (len_le p), Ev.all (len_nonneg p)]

theorem dot_dom (h : P.Dom p a) (g : P.Dom q b) : P.Dom (p ⬝ᵥ q) (a * b) := by
  vdom [len_dom h, len_dom g, Ev.all (abs_dot_le p q)]

theorem Shell.ne (h : Shell p) : Ev (p ≠ 0) := by
  obtain ⟨_, h, hn⟩ := h
  exact h.eventually_ne hn

theorem Shell.bound (h : Shell p) : p ≲ₒ 1 := by
  obtain ⟨_, h, _⟩ := h
  exact h.dom

theorem Shell.lo (h : Shell p) : (1 : ℋ ℝ) ≲ₒ len p := by
  obtain ⟨_, h, hn⟩ := h
  vdom [cv_lo h hn, Ev.all (norm_le_len p)]

theorem Shell.near (h : Shell p) (d : q - p ≺ₒ 1) : Shell q := by
  obtain ⟨_, h, hn⟩ := h
  exact ⟨_, cv_offset h d, hn⟩

theorem Aim.shell (h : Aim p) : Shell p := by
  have hd : p ≲ₒ 1 := by vdom [show Ev (len p = 1) from h, Ev.all (norm_le_len p)]
  obtain ⟨p₀, hp⟩ := hd.exists_cv
  have hone := tendsto_nhds_unique (hp.post continuous_len.continuousAt)
    (cv_const.congr_ev (h.mono fun h => h.symm))
  exact ⟨_, hp, len_ne_zero.mp (hone.symm ▸ one_ne_zero)⟩

end

section
variable {n : ℕ} {m m' v : ℋ (X n)}

theorem dot_strict (hm : P.Dom m 1) (hv : Strict P v r) :
    Strict P (m ⬝ᵥ v) r := by
  vdom [dot_dom hm (Gauge.Dom.self_norm (x := v)), hv]

theorem dot_stable (dm : Strict P (m' - m) 1) (hv : P.Dom v 1)
    (lo : P.Dom (1 : ℋ ℝ) (m ⬝ᵥ v)) :
    P.Dom (1 : ℋ ℝ) (m' ⬝ᵥ v) := by
  have d : Strict P (m' ⬝ᵥ v - m ⬝ᵥ v) 1 := by
    refine (dot_strict hv dm).congr ?_
    evt []
    rw [dotProduct_comm, sub_dotProduct]
  vdom [d, lo]

/-- If a vector has vanishing pairing to leading order but is
parallel to something transverse, its coefficient is small. -/
theorem kill_coeff {w : ℋ (X n)} (hm : P.Dom m 1)
    (zero : Strict P (m ⬝ᵥ w) r)
    (along : Strict P (w - a • v) r)
    (lo : P.Dom (1 : ℋ ℝ) (m ⬝ᵥ v)) :
    Strict P a r := by
  have h : Strict P (a * (m ⬝ᵥ v)) r := by
    simpa only [dotProduct_sub, sub_sub_cancel, dotProduct_smul, smul_eq_mul]
      using zero.sub (dot_strict hm along)
  vdom [h, lo]

end

/-! ## Normalization -/

section

def face {n : ℕ} (p : X n) := (len p)⁻¹ • p

variable {n : ℕ} {v w : ℋ (X n)}

theorem face_eq {p : X n} (hp : len p = 1) : face p = p := by
  simp [face, hp]

theorem len_face {p : X n} (hp : p ≠ 0) : len (face p) = 1 := by
  rw [face, len_smul, abs_inv, abs_len, inv_mul_cancel₀ (len_ne_zero.mpr hp)]

theorem len_smul_face (p : X n) : len p • face p = p := by
  by_cases hp : p = 0
  · simp [hp]
  · exact smul_inv_smul₀ (len_ne_zero.mpr hp) _

theorem Shell.face (hv : Shell v) : Aim (face v) :=
  hv.ne.mono fun h => len_face h

theorem face_lip (hv : Shell v) (hw : Shell w) :
    face w - face v ≲ₒ ‖w - v‖ := by
  have reg (p : X n) (h : p ≠ 0) : ContDiffAt ℝ 1 face p :=
    ((contDiffAt_len h).inv (len_ne_zero.mpr h)).smul contDiffAt_id
  obtain ⟨_, h, hn⟩ := hv
  obtain ⟨_, g, gn⟩ := hw
  exact post_lip h g (reg _ hn) (reg _ gn).continuousAt

theorem of_face (hv : Shell v) (hw : Shell w) (d : P.Dom (face w - face v) r)
    (m : P.Dom (len w - len v) r) :
    P.Dom (w - v) r := by
  simpa only [len_smul_face] using smul_lip (len_dom hw.bound).of_ordinary
    hv.face.shell.bound.of_ordinary m d

end

/-! ## Paying for long spans -/

variable {s t u t' : ℋ ℝ}

theorem Span.short (h : t - s ≲ₒ 1) : Span P s t := by
  obtain ⟨d, h⟩ := h.exists_cv
  intro C _
  have he : Cv _ (Real.exp (C * |d|)) := (h.abs.const_mul C).rexp
  exact he.dom.of_ordinary

theorem Span.symm (h : Span P s t) : Span P t s := by
  simpa only [Span, abs_sub_comm] using h

theorem Span.trans (h : Span P s t) (g : Span P t u) : Span P s u := by
  intro C pos
  have e : Ev (Real.exp (C * |u - s|) ≤ Real.exp (C * |u - t|) * Real.exp (C * |t - s|)) := by
    evt []
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le u t s) pos.le
  vdom [h C pos, g C pos, e, Ev.all (Real.exp_pos (C * |u - s|))]

theorem Span.bound (h : Span P s t) : P.Dom (t - s) 1 := by
  vdom [h 1 one_pos, Ev.all (Real.add_one_le_exp (1 * |t - s|))]

theorem Span.can_pay (h : Span P s t) (g : a ≲ₒ (t - s)) :
    P.Dom (Real.exp a) 1 := by
  obtain ⟨C, hc⟩ := g
  refine (h (max C 1) (one_pos.trans_le (le_max_right _ _))).mono_left ?_
  evt [hc]
  simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  exact ((le_abs_self _).trans hc).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-! ## Hamiltonian bounds -/

namespace Reg

variable {G : ℋ (X 4 → Mat 4)} (hg : Reg G)
  {x x' : ℋ (X 4)} {p q p' : ℋ (X 3)}

include hg

theorem sizes :
    ∃ C : ℝ, Ev (∀ x, Temporal (G x) ∧ temporalSize (G x) ≤ C) := by
  obtain ⟨C, h⟩ := hg
  refine ⟨C, ?_⟩
  evt [h]
  intro x
  refine ⟨(h x).1.temporal, le_trans ?_ (h x).2⟩
  unfold size
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_ <;>
    exact @ContinuousLinearMap.opNorm_nonneg ..

theorem compact (x : ℋ (X 4)) : ∃ g, Cv (G x) g ∧ Temporal g := by
  obtain ⟨C, h⟩ := hg.sizes
  obtain ⟨g, hg, hc⟩ := exists_cv_mem (isCompact_temporal 3 C) (h.mono fun h => h x)
  exact ⟨_, hc, hg.1⟩

private theorem data (x : ℋ (X 4)) (hp : Shell p) :
    ∃ z, Cv (G x, (0 : ℝ), p) z ∧
      ContDiffAt ℝ 1 (fun q => cov q.1 q.2.1 q.2.2) z ∧
      ContDiffAt ℝ 1 (fun q => speed q.1 q.2.1 q.2.2) z := by
  obtain ⟨_, hc, ht⟩ := hg.compact x
  obtain ⟨_, hp, hn⟩ := hp
  have hr := (radicand_zero_pos ht).mpr hn
  exact ⟨_, hc.prodMk_nhds (cv_const.prodMk_nhds hp),
    (cov_reg ht hr).of_le (by simp), (speed_reg ht hr).of_le (by simp)⟩

theorem coat_bound (x : ℋ (X 4)) (hp : Shell p) : coat G x p ≲ₒ 1 := by
  obtain ⟨_, h, hc, _⟩ := hg.data x hp
  exact (h.post hc.continuousAt).dom

theorem tangent_bound (x : ℋ (X 4)) (hp : Shell p) : tangent G x p ≲ₒ 1 := by
  obtain ⟨_, h, _, hs⟩ := hg.data x hp
  exact cons_dom Gauge.Dom.refl (h.post hs.continuousAt).dom

private theorem data_dom (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) :
    P.Dom ‖(G x', (0 : ℝ), p') - (G x, (0 : ℝ), p)‖ r :=
  (prod_dom ((lip_of_regular hg x' x).trans dx.norm)
    (prod_dom (show P.Dom ((0 : ℝ) - 0) r by vdom) dp)).norm

theorem coat_lip (hp : Shell p) (hp' : Shell p')
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) :
    P.Dom (coat G x' p' - coat G x p) r := by
  obtain ⟨_, h, hc, _⟩ := hg.data x hp
  obtain ⟨_, h', hc', _⟩ := hg.data x' hp'
  exact (post_lip h h' hc hc'.continuousAt).of_ordinary.trans (hg.data_dom dx dp)

theorem tangent_lip (hp : Shell p) (hp' : Shell p')
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) :
    P.Dom (tangent G x' p' - tangent G x p) r := by
  obtain ⟨_, h, _, hs⟩ := hg.data x hp
  obtain ⟨_, h', _, hs'⟩ := hg.data x' hp'
  unfold tangent
  simp only [← X.cons_sub]
  exact cons_dom (by vdom)
    ((post_lip h h' hs hs'.continuousAt).of_ordinary.trans (hg.data_dom dx dp))

theorem null (x : ℋ (X 4)) (hp : Shell p) :
    Ev (coat G x p ⬝ᵥ tangent G x p = 0) := by
  obtain ⟨_, h⟩ := hg.sizes
  evt [h, hp.ne] with h hp
  have ht := (h x).1
  unfold coat cov tangent
  rw [X.dot_cons, dot_speed ht ((radicand_zero_pos ht).mpr hp)]
  ring

/-- If the directions are separated (unit scale in the gauge),
one's null covector sees the other's velocity, at that scale. -/
theorem transverse (x : ℋ (X 4)) (hp : Aim p) (hq : Aim q)
    (sep : P.Dom (1 : ℋ ℝ) ‖p - q‖) :
    P.Dom (1 : ℋ ℝ) (coat G x p ⬝ᵥ tangent G x q) := by
  obtain ⟨M, h⟩ := hg.sizes
  have adm : P.Adm (G x) :=
    ⟨h.mono fun h => (h x).1, .of_temporalSize_le (h.mono fun h => (h x).2)⟩
  have g := (adm.angle_gap (hp.and hq)).2
  simp only [dist_eq_norm, sq] at g
  exact ((sep.mul_real sep).congr (Ev.all (one_mul _))).trans g

/-! ## Exact runs -/

theorem flows (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Ev (Flows G 0 (x 0) t (X.tail x, p)) := by
  obtain ⟨_, h⟩ := hg
  evt [h, hp.ne] with h hp
  exact h.flows _ _ hp

theorem aim (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Aim (bearing G x p t) :=
  (hg.flows x hp t).mono fun h => h.freq_dflow

theorem charge_pos (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Ev (0 < charge G x p t) :=
  (hg.flows x hp t).mono fun h => h.freq_pos

theorem continue_run (x : ℋ (X 4)) (hp : Shell p) (s t : ℋ ℝ) :
    Ev (run G (land G x p s) (bearing G x p s) t = run G x p t) := by
  evt [hg.flows x hp s, hg.flows x hp t] with hs ht
  unfold bearing run land
  simp only [X.cons_zero, X.tail_cons]
  exact hs.dflow_change ht

theorem continue_land (x : ℋ (X 4)) (hp : Shell p) (s t : ℋ ℝ) :
    Ev (land G (land G x p s) (bearing G x p s) t = land G x p t) :=
  (hg.continue_run x hp s t).mono fun h => congrArg (fun z : Phase 3 => X.cons t z.1) h

theorem continue_bearing (x : ℋ (X 4)) (hp : Shell p) (s t : ℋ ℝ) :
    Ev (bearing G (land G x p s) (bearing G x p s) t = bearing G x p t) :=
  (hg.continue_run x hp s t).mono fun h => congrArg Prod.snd h

end Reg

section
variable (G : X 4 → Mat 4) (x : X 4) (p : X 3) (t : ℝ)

@[simp] theorem tangent_time : tangent G x p 0 = 1 := X.cons_zero ..
@[simp] theorem land_time : land G x p t 0 = t := X.cons_zero ..
@[simp] theorem land_tail : X.tail (land G x p t) = (run G x p t).1 := X.tail_cons ..

@[simp] theorem land_self : land G x p (x 0) = x := by
  simp [land, run, dflow_self, Ray.dir, dil]

theorem bearing_self : bearing G x p (x 0) = (len p)⁻¹ • p := by
  rw [bearing, run, dflow_self]
  rfl

end

variable {G : ℋ (X 4 → Mat 4)}
  {x x' : ℋ (X 4)} {p q p' : ℋ (X 3)}

theorem Aim.initial (h : Aim p) (G : ℋ (X 4 → Mat 4)) (x : ℋ (X 4)) :
    Ev (bearing G x p (x 0) = p) :=
  h.mono fun h => (bearing_self ..).trans (face_eq h)

theorem Reg.run_face (hg : Reg G) (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Ev (run G x (face p) t = run G x p t) :=
  (hg.flows x hp t).mono fun h => h.dflow_dir

theorem Reg.land_face (hg : Reg G) (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Ev (land G x (face p) t = land G x p t) := by
  evt [hg.run_face x hp t] with h
  unfold land
  rw [h]

/-! ## Flow estimates

Use the coarse scan language (only basic ray estimates here,
no broken paths). `Node.mk x p` at launch; `Scan.flow` produces our
land/bearing/charge as its pt/dir/freq. Gap is the distance on
spacetime × direction × log-frequency. Pay for a paired flight
just to t (`Scan.flow_lip`); also shift along one ray. -/

namespace Reg
open scoped Dominance

open Scan

private theorem pt_gap {v w : ℋ Node} (h : P.Dom (v.gap w) r) : P.Dom (v.pt - w.pt) r :=
  h.mono_left (Ev.all ((dist_eq_norm ..).symm.le.trans
    (Node.dist_pt_le_gap.trans (le_abs_self _))))

private theorem dir_gap {v w : ℋ Node} (h : P.Dom (v.gap w) r) : P.Dom (v.dir - w.dir) r :=
  h.mono_left (Ev.all ((dist_eq_norm ..).symm.le.trans
    (Node.dist_dir_le_gap.trans (le_abs_self _))))

private theorem ok (x : ℋ (X 4)) (hp : Shell p) : Ev (Node.mk x p).ok :=
  hp.ne.mono fun h => Node.ok_iff.mpr h

private theorem launch (hp : Shell p) (hp' : Shell p')
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) :
    P.Dom ((Node.mk x p).gap (Node.mk x' p')) r := by
  have h : Ev (‖(Node.mk x p).gap (Node.mk x' p')‖ ≤
      ‖x' - x‖ + 10 * ((len p')⁻¹ + (len p)⁻¹) * ‖p' - p‖) := by
    evt [ok x hp, ok x' hp'] with h g
    rw [Real.norm_of_nonneg Node.gap_nonneg, Node.gap_comm]
    simpa only [Node.pt_mk, dist_eq_norm] using! Node.gap_bound g h
  dominance only [h, dx, dp, hp.lo, hp'.lo]

variable (hg : Reg G)
include hg

private theorem along_near (x : ℋ (X 4)) (hp : Shell p) (t t' : ℋ ℝ) :
    (Scan.flow G t' (Node.mk x p)).gap (Scan.flow G t (Node.mk x p)) ≲ₒ (t' - t) := by
  obtain ⟨C, g⟩ := hg
  obtain ⟨B, _, f⟩ := flow_bound C
  refine ⟨B, ?_⟩
  evt [g, ok x hp] with g h
  rw [Real.norm_of_nonneg Node.gap_nonneg, Node.gap_comm]
  rw [← flow_flow g h (u := t) (t := t')]
  exact f g (flow_ok g h) t'

theorem land_along (x : ℋ (X 4)) (hp : Shell p) (t t' : ℋ ℝ) :
    land G x p t' - land G x p t ≲ₒ (t' - t) :=
  -- Here and below, `... : _` to infer node projections before
  -- matching goal (performance).
  (pt_gap (hg.along_near x hp t t') : _)

theorem bearing_along (x : ℋ (X 4)) (hp : Shell p) (t t' : ℋ ℝ) :
    bearing G x p t' - bearing G x p t ≲ₒ (t' - t) :=
  (dir_gap (hg.along_near x hp t t') : _)

section
variable (hp : Shell p) (hp' : Shell p') (span : Span P (x 0) t)
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) (dt : P.Dom (t' - t) r)
include hp hp' span dx dp dt

private theorem both_near :
    P.Dom ((Scan.flow G t' (Node.mk x' p')).gap (Scan.flow G t (Node.mk x p))) r := by
  have shift := (hg.along_near x' hp' t t').of_ordinary.trans dt
  obtain ⟨C, g⟩ := hg
  obtain ⟨B, pos, f⟩ := flow_lip C
  have cost : P.Dom (B * Real.exp (B * |t - x 0|) * (Node.mk x p).gap (Node.mk x' p')) r := by
    dominance only [span B pos, launch hp hp' dx dp]
  refine (shift.add cost).mono_left ?_
  evt [g, ok x hp, ok x' hp'] with g h h'
  rw [Real.norm_of_nonneg Node.gap_nonneg]
  refine (Node.gap_triangle ..).trans ((add_le_add le_rfl ?_).trans (le_abs_self _))
  rw [Node.gap_comm]
  exact f g h h' t

theorem bearing_lip : P.Dom (bearing G x' p' t' - bearing G x p t) r :=
  (dir_gap (hg.both_near hp hp' span dx dp dt) : _)

theorem land_lip : P.Dom (land G x' p' t' - land G x p t) r :=
  (pt_gap (hg.both_near hp hp' span dx dp dt) : _)

end

/-! Frequency: since we pay exponential distortion, control not
just log-frequency but also absolute frequency; Lipschitz for the
latter if both flights are affordable. -/

omit hg in
private theorem compare_pos (span : Span P s t)
    (ha : Ev (0 < a)) (hb : Ev (0 < b))
    (d : Real.log a - Real.log b ≲ₒ (t - s)) : P.Dom a b := by
  refine (((span.can_pay d).mul_right b).congr_right (Ev.all (one_mul _))).congr ?_
  evt [ha, hb]
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb, div_mul_cancel₀ _ hb.ne']

private theorem cost (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Real.log (charge G x p t) - Real.log (len p) ≲ₒ (t - x 0) := by
  refine (hg.along_near x hp (x 0) t).mono_left ?_
  evt []
  rw [show Scan.flow G (x 0) (Node.mk x p) = _ from flow_refl (x := Node.mk x p)]
  change |(Scan.flow G t (Node.mk x p)).lf - (Node.mk x p).lf| ≤ _
  exact Node.abs_lf_le_gap.trans (le_abs_self _)

theorem charge_bound (hp : Shell p) (span : Span P (x 0) t) :
    P.Dom (charge G x p t) 1 :=
  (compare_pos span (hg.charge_pos x hp t) (hp.ne.mono fun h => len_pos.mpr h)
    (hg.cost x hp t)).trans (len_dom hp.bound).of_ordinary

theorem charge_lo (hp : Shell p) (span : Span P (x 0) t) :
    P.Dom (1 : ℋ ℝ) (charge G x p t) :=
  hp.lo.of_ordinary.trans (compare_pos span (hp.ne.mono fun h => len_pos.mpr h)
    (hg.charge_pos x hp t) (by vdom [hg.cost x hp t]))

omit hg in
private theorem freq_gap {v w : ℋ Node} (hv : Ev v.ok) (hw : Ev w.ok)
    (dv : P.Dom v.freq 1) (dw : P.Dom w.freq 1)
    (d : P.Dom (v.gap w) r) : P.Dom (v.freq - w.freq) r := by
  have h : Ev (‖v.freq - w.freq‖ ≤ 2 * (10 * (v.freq + w.freq) * v.gap w)) := by
    evt [hv, hw]
    exact (Node.freq_dist_bound ..).trans
      (mul_le_mul_of_nonneg_left (Node.mom_bound hv hw) (by norm_num))
  dominance only [h, d, dv, dw]

theorem charge_lip (hp : Shell p) (hp' : Shell p') (span : Span P (x 0) t)
    (span' : Span P (x' 0) t')
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) (dt : P.Dom (t' - t) r) :
    P.Dom (charge G x' p' t' - charge G x p t) r :=
  freq_gap (v := Scan.flow G t' (Node.mk x' p')) (w := Scan.flow G t (Node.mk x p))
    (hg.charge_pos x' hp' t') (hg.charge_pos x hp t)
    (hg.charge_bound hp' span') (hg.charge_bound hp span)
    (hg.both_near hp hp' span dx dp dt)

end Reg

/-! ## Endpoint covector -/

theorem Reg.burden_bound (hg : Reg G) (hp : Shell p) (span : Span P (x 0) t) :
    P.Dom (burden G x p t) 1 := by
  unfold burden
  vdom [hg.charge_bound hp span, hg.coat_bound (land G x p t) (hg.aim x hp t).shell]

theorem Reg.burden_lip (hg : Reg G) (hp : Shell p) (hp' : Shell p')
    (span : Span P (x 0) t) (span' : Span P (x' 0) t')
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) (dt : P.Dom (t' - t) r) :
    P.Dom (burden G x' p' t' - burden G x p t) r := by
  have hs := (hg.aim x hp t).shell
  have d := hg.coat_lip hs (hg.aim x' hp' t').shell
    (hg.land_lip hp hp' span dx dp dt) (hg.bearing_lip hp hp' span dx dp dt)
  exact smul_lip (hg.charge_bound hp' span') (hg.coat_bound _ hs).of_ordinary
    (hg.charge_lip hp hp' span span' dx dp dt) d

theorem Reg.burden_null (hg : Reg G) (x : ℋ (X 4)) (hp : Shell p) (t : ℋ ℝ) :
    Ev (burden G x p t ⬝ᵥ tangent G (land G x p t) (bearing G x p t) = 0) := by
  evt [hg.null (land G x p t) (hg.aim x hp t).shell] with h
  rw [burden, smul_dotProduct, h, smul_zero]

theorem Reg.burden_lo (hg : Reg G) (hp : Shell p) (span : Span P (x 0) t)
    {v : ℋ (X 4)}
    (lo : P.Dom (1 : ℋ ℝ) (coat G (land G x p t) (bearing G x p t) ⬝ᵥ v)) :
    P.Dom (1 : ℋ ℝ) (burden G x p t ⬝ᵥ v) := by
  simp only [burden, smul_dotProduct]
  exact ((hg.charge_lo hp span).mul_real lo).congr (Ev.all (one_mul _))

/-! ## Strict and residue forms -/

section
variable {A B C D : Type*}
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  [NormedAddCommGroup C] [NormedAddCommGroup D]
  {i : ℋ A} {j : ℋ B} {k : ℋ C} {l : ℋ D}

theorem strict2 (hi : Strict P i r) (hj : Strict P j r)
    (f : ∀ {s}, P.Dom i s → P.Dom j s → P.Dom l s) : Strict P l r :=
  (hi.norm.add hj.norm).smaller (f (by vdom) (by vdom))

theorem strict3 (hi : Strict P i r) (hj : Strict P j r) (hk : Strict P k r)
    (f : ∀ {s}, P.Dom i s → P.Dom j s → P.Dom k s → P.Dom l s) : Strict P l r :=
  ((hi.norm.add hj.norm).add hk.norm).smaller (f (by vdom) (by vdom) (by vdom))

end

namespace Reg
section
variable (hg : Reg G) (hp : Shell p) (hp' : Shell p')
    (dx : Strict P (x' - x) r) (dp : Strict P (p' - p) r)

include hg hp hp' dx dp

theorem coat_strict : Strict P (coat G x' p' - coat G x p) r :=
  strict2 dx dp (hg.coat_lip hp hp')

theorem tangent_strict : Strict P (tangent G x' p' - tangent G x p) r :=
  strict2 dx dp (hg.tangent_lip hp hp')

end

section
variable (hg : Reg G) (hp : Shell p) (hp' : Shell p') (span : Span P (x 0) t)
    (dx : Strict P (x' - x) r) (dp : Strict P (p' - p) r) (dt : Strict P (t' - t) r)

include hg hp hp' span dx dp dt

theorem land_strict : Strict P (land G x' p' t' - land G x p t) r :=
  strict3 dx dp dt (hg.land_lip hp hp' span)

theorem bearing_strict : Strict P (bearing G x' p' t' - bearing G x p t) r :=
  strict3 dx dp dt (hg.bearing_lip hp hp' span)

end

section
variable (hg : Reg G) (hp : Shell p) (span : Span Ep.K.g (x 0) t)
    (dx : x =ₚ x') (dp : p =ₚ p') (dt : t =ₚ t')

include hg hp span dx dp dt

theorem land_close : land G x p t =ₚ land G x' p' t' :=
  upTo_iff.mpr (hg.land_strict hp (hp.near dp.symm.tiny.ord) span
    dx.symm.tiny dp.symm.tiny dt.symm.tiny).flip

theorem bearing_close : bearing G x p t =ₚ bearing G x' p' t' :=
  upTo_iff.mpr (hg.bearing_strict hp (hp.near dp.symm.tiny.ord) span
    dx.symm.tiny dp.symm.tiny dt.symm.tiny).flip

end
end Reg

/-! ## Sky inversion -/

/-- Inverse-Lipschitz sky map (and forward estimates) in a gauge,
for rays from x to target time t. -/
structure Sharp (G : ℋ (X 4 → Mat 4)) (P : Gauge) (x : ℋ (X 4)) (t : ℋ ℝ) : Prop where
  reg : Reg G
  span : Span P (x 0) t
  sky {p q : ℋ (X 3)} : Aim p → Aim q → P.Dom (q - p) ‖land G x q t - land G x p t‖

namespace Sharp

theorem widen (h : Sharp G ordinary x t) : Sharp G P x t where
  reg := h.reg
  span _ hp := (h.span _ hp).of_ordinary
  sky hp hq := (h.sky hp hq).of_ordinary

/-- Recover launch direction from endpoints, even moving one of the
launch events and its target time. -/
theorem recover (h : Sharp G P x t) (hp : Aim p) (hq : Aim q)
    (dx : P.Dom (x' - x) r)
    (dy : P.Dom (land G x' q t' - land G x p t) r) :
    P.Dom (q - p) r := by
  have dt : P.Dom (t' - t) r := by
    simpa only [Pi.sub_apply, land_time] using proj_dom dy 0
  have d := h.reg.land_lip hq.shell hq.shell h.span dx (by vdom) dt
  exact (h.sky hp hq).trans ((dy.sub d).congr (Ev.all (sub_sub_sub_cancel_left ..))).norm

theorem strict (h : Sharp G P x t) (hp : Aim p) (hq : Aim q)
    (dx : Strict P (x' - x) r)
    (dy : Strict P (land G x' q t' - land G x p t) r) :
    Strict P (q - p) r :=
  strict2 dx dy (h.recover hp hq)

theorem close (h : Sharp G Ep.K.g x t) (hp : Aim p) (hq : Aim q) (dx : x =ₚ x')
    (dy : land G x p t =ₚ land G x' q t') : p =ₚ q :=
  upTo_iff.mpr (h.strict hp hq dx.symm.tiny dy.symm.tiny).flip

theorem recover_len (h : Sharp G P x t) (hp : Shell p) (hq : Shell q)
    (dx : P.Dom (x' - x) r)
    (dy : P.Dom (land G x' q t' - land G x p t) r)
    (d : P.Dom (len q - len p) r) :
    P.Dom (q - p) r := by
  refine of_face hp hq (h.recover hp.face hq.face (t' := t') dx ?_) d
  vdom [dy, h.reg.land_face x hp t, h.reg.land_face x' hq t']

theorem strict_len (h : Sharp G P x t) (hp : Shell p) (hq : Shell q)
    (dx : Strict P (x' - x) r)
    (dy : Strict P (land G x' q t' - land G x p t) r)
    (d : Strict P (len q - len p) r) :
    Strict P (q - p) r :=
  strict3 dx dy d (h.recover_len hp hq)

end Sharp

/-! ## One-variable calculus in a gauge

We can use uniform gauge bounds in internal mean-value estimates:
underspill supplies a uniform internal loss. -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Endpoint difference estimate from derivative estimates. -/
theorem deriv_dom (f : ℋ (ℝ → E)) {v : ℋ E} (h : ∀ u : ℋ ℝ, u ≲ₒ 1 →
    ∃ d : ℋ E, Ev (HasDerivAt f d u) ∧ P.Dom (d - v) r) :
    P.Dom (f 1 - f 0 - v) r := by
  obtain ⟨c, hc, bound⟩ := Gauge.Dom.underspill (G := P) (p := fun c =>
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (deriv f u) u ∧ ‖deriv f u - v‖ ≤ |c| * |r|) (by
      intro b hb _
      refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
      obtain ⟨_, g, d⟩ := h u (exists_cv_mem isCompact_Icc hu).choose_spec.2.dom
      evt [g, d.factor_big hb] with g d
      rw [g.deriv]
      exact ⟨g, d⟩)
  apply hc.norm.apply
  evt [bound]
  simpa only [Pi.sub_apply, one_smul, zero_smul, add_zero, sub_self, sub_zero,
    ← sub_sub, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun u hu => ((bound.2 u hu).1.sub (hasDerivAt_affine (f 0) v u)).hasDerivWithinAt)
      (fun u hu => (bound.2 u (Ico_subset_Icc_self hu)).2)

/-- Derivative estimate from secant estimates. -/
theorem secant_deriv {f : ℋ (ℝ → E)} {d : ℋ E} (hd : Ev (HasDerivAt f d u))
    (h : ∀ v : ℋ ℝ, v - u ≲ₒ 1 → P.Dom (f v - f u) ((v - u) * r)) :
    P.Dom d r := by
  obtain ⟨c, hc, hD⟩ := Gauge.Dom.uniform (p := fun v => ‖v - u‖ ≤ 1)
    (x := fun v => f v - f u) (a := fun v => (v - u) * r)
    (fun v hv => h v (by vdom [hv]))
  apply hc.apply
  evt [hd, hD]
  rw [← hd.deriv]
  refine norm_deriv_le_of_lip' (mul_nonneg (zero_le_one.trans hD.1) (abs_nonneg _)) ?_
  filter_upwards [Metric.closedBall_mem_nhds u one_pos] with v hv
  rw [mul_assoc, mul_comm |r|, Real.norm_eq_abs, ← abs_mul]
  exact hD.2 v hv

end

/-! ## Segment interpolation -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def interp (x y : E) (u : ℝ) := x + u • (y - x)

@[simp] theorem interp_zero (x y : E) : interp x y 0 = x := by simp [interp]
@[simp] theorem interp_one (x y : E) : interp x y 1 = y := by simp [interp]
theorem interp_deriv (x y : E) (u : ℝ) :
    HasDerivAt (interp x y) (y - x) u :=
  hasDerivAt_affine ..

variable {v w : ℋ E}

theorem interp_diff (d : P.Dom (w - v) r) (a b : ℋ ℝ) :
    P.Dom (interp v w b - interp v w a) ((b - a) * r) := by
  simp only [interp, add_sub_add_left_eq_sub, ← sub_smul]
  exact Gauge.Dom.refl.smul d

theorem interp_dom (d : P.Dom (w - v) r) (hu : u ≲ₒ 1) :
    P.Dom (interp v w u - v) r := by
  simp only [interp, add_sub_cancel_left]
  exact (hu.of_ordinary.smul d).congr_right (Ev.all (one_mul _))

end

/-! ## Tangent approximation along a ray -/

theorem land_deriv {G : X 4 → Mat 4} {x : X 4} {p : X 3} {t : ℝ}
    (h : Flows G 0 (x 0) t (X.tail x, p)) :
    HasDerivAt (land G x p)
      (tangent G (land G x p t) (bearing G x p t)) t := by
  have d := (hasDerivAt_id' t).xcons h.deriv_dflow.fst_val
  simp only [drhs, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero, h.dgood.rhs_fst] at d
  exact d

/-- Tangent approximation with quadratic error along a ray; even
if tracing far into the past/future to get to time t. -/
theorem Reg.advance (hg : Reg G) (x : ℋ (X 4)) (hp : Shell p) (t t' : ℋ ℝ) :
    land G x p t' - land G x p t -
      (t' - t) • tangent G (land G x p t) (bearing G x p t) ≲ₒ ((t' - t) * (t' - t)) := by
  let f : ℋ (ℝ → X 4) := fun u => land G x p (interp t t' u)
  let v : ℋ (ℝ → X 4) := fun s => tangent G (land G x p s) (bearing G x p s)
  suffices (f 1 - f 0) - (t' - t) • v t ≲ₒ ((t' - t) * (t' - t)) by
    simpa only [f, interp_zero, interp_one] using this
  refine deriv_dom f (fun u hu => ⟨(t' - t) • v (interp t t' u), ?_, ?_⟩)
  · evt [hg.flows x hp (interp t t' u)] with h
    exact (land_deriv h).scomp u (interp_deriv t t' u)
  · simp only [← smul_sub]
    exact Gauge.Dom.refl.smul
      ((hg.tangent_lip (hg.aim x hp t).shell (hg.aim x hp _).shell
          (hg.land_along x hp t _) (hg.bearing_along x hp t _)).trans
        (interp_dom Gauge.Dom.refl hu))

/-! ## Contact by secants -/

private theorem theta_eq (G : X 4 → Mat 4) (t : ℝ) (z : Phase 3)
    (dt : ℝ) (dz : Phase 3) :
    theta G 0 t z (dt, dz) = coat G (X.cons t z.1) z.2 ⬝ᵥ X.cons dt dz.1 := by
  simp only [theta, taut, H, event, Pi.zero_apply, coat, cov, X.dot_cons]
  ring

private theorem contact_deriv {G : X 4 → Mat 4}
    {x : ℝ → X 4} {p : ℝ → X 3} {t : ℝ → ℝ}
    {dx : X 4} {dp : X 3} {dt u : ℝ}
    (h : Flows G 0 (x u 0) (t u) (X.tail (x u), p u))
    (hx : HasDerivAt x dx u) (hp : HasDerivAt p dp u) (ht : HasDerivAt t dt u) :
    ∃ d, HasDerivAt (fun v => land G (x v) (p v) (t v)) d u ∧
      burden G (x u) (p u) (t u) ⬝ᵥ d = coat G (x u) (p u) ⬝ᵥ dx := by
  -- Inside out (`: _`) for performance.
  have df := (hasDerivAt_pi.mp hx 0).prodMk (ht.prodMk (hx.xtail.prodMk hp : _) : _)
  have dr := (h.dreg.differentiableAt (by simp)).along_path df rfl
  refine ⟨_, ht.xcons dr.fst_val, ?_⟩
  have e := h.ext_dcontact (dx 0) dt (X.tail dx, dp)
  simp only [theta_eq, X.cons_tail] at e
  rw [burden, smul_dotProduct]
  exact e

private theorem deriv_dot {n : ℕ} {f : ℝ → X n} {d : X n} {u : ℝ}
    (v : X n) (h : HasDerivAt f d u) :
    HasDerivAt (fun x => v ⬝ᵥ f x) (v ⬝ᵥ d) u := by
  simpa only [zero_dotProduct, zero_add] using (hasDerivAt_const u v).dotProd h

/-- Pairing estimate. If launch events, spatial momenta and target
times differ at most at a small scale r, then up to r², pairing of
momentum with spacetime displacement agrees at both ends.

Proof: interpolate; freeze momenta for scalar MVT estimate; apply
exact infinitesimal contact (`contact_deriv`) along the interpolation
and bound cost of freezing by products of two first-order bounds.
Only need Lipschitz estimates on flow, not Hessian bounds. -/
theorem Reg.contact (hg : Reg G) (hp : Shell p) (span : Span P (x 0) t)
    (small : Strict P r 1)
    (dx : P.Dom (x' - x) r) (dp : P.Dom (p' - p) r) (dt : P.Dom (t' - t) r) :
    P.Dom (burden G x p t ⬝ᵥ (land G x' p' t' - land G x p t)
      - coat G x p ⬝ᵥ (x' - x)) (r * r) := by
  let endpoint : ℋ (ℝ → X 4) :=
    fun u => land G (interp x x' u) (interp p p' u) (interp t t' u)
  let f : ℋ (ℝ → ℝ) := fun u => burden G x p t ⬝ᵥ endpoint u
  suffices P.Dom (f 1 - f 0 - coat G x p ⬝ᵥ (x' - x)) (r * r) by
    simpa only [f, endpoint, interp_one, interp_zero, dotProduct_sub] using this
  apply deriv_dom
  intro u hu
  have xp := interp_dom dx hu
  have pp := interp_dom dp hu
  have tp := interp_dom dt hu
  have sh := hp.near (small.smaller pp).ord
  have sp : Span P ((interp x x' u) 0) (interp t t' u) :=
    ((Span.short ((small.smaller (proj_dom xp 0)).ord.bound)).symm.trans span).trans
      (Span.short (small.smaller tp).ord.bound)
  have ray := hg.flows (interp x x' u) sh (interp t t' u)
  obtain ⟨d, der⟩ := Ev.exists_iff.mp (ray.mono fun h =>
    contact_deriv h (interp_deriv ..) (interp_deriv ..) (interp_deriv ..))
  have de : Ev (HasDerivAt endpoint d u) := der.mono fun h => h.1
  have first : P.Dom d r := by
    refine secant_deriv de ?_
    intro v hv
    have sv := hp.near (small.smaller (interp_dom dp (show v ≲ₒ 1 by vdom [hu, hv]))).ord
    exact hg.land_lip sh sv sp (interp_diff dx u v) (interp_diff dp u v)
      (interp_diff dt u v)
  refine ⟨burden G x p t ⬝ᵥ d, de.mono (fun hd => deriv_dot _ hd), ?_⟩
  have l := dot_dom (hg.coat_lip hp sh xp pp) dx
  have g := dot_dom (hg.burden_lip hp sh span sp xp pp tp) first
  refine (l.sub g).congr ?_
  evt [der]
  rw [sub_dotProduct, sub_dotProduct, der.2, sub_sub_sub_cancel_left]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
