module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIOpticsArrivalChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Limits

/-!
# Barriers and causal stability
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Scri cone algebra
-/

section
namespace Cone

variable {c : Cyl} {k M : ℕ} {z v : V 4}

section

variable (g : c.Good k M) (hz : z ∈ c.dom) (hx : x z = 0)
include g hz

lemma pair (v : V 4) :
    bil (c.g z) (Scri.normal c.g z) v = fderiv ℝ x z v :=
  ((g.sliced hz).bil_raise_left (grad x z) v).trans (grad_dot ..)

include hx

lemma normal_null :
    bil (c.g z) (Scri.normal c.g z) (Scri.normal c.g z) = 0 :=
  (pair g hz _).trans (g.null _ hz hx)

lemma normal_causal : c.lor.causal z (Scri.normal c.g z) :=
  (g.sliced hz).causal_iff.mpr ⟨(normal_null g hz hx).le, (g.forward _ hz hx).le⟩

lemma normal_ne : Scri.normal c.g z ≠ 0 :=
  fun e => (g.forward _ hz hx).ne' (congrFun e 0)

end

public theorem provider : Cyl.ScriConeAPI where
  wav_scri {c _ _ z} g hz hx := by
    constructor
    · rw [bil_neg_neg]
      exact (grad_dot _ _ _).trans (g.null _ hz hx)
    · rw [Matrix.mulVec_neg]
      exact neg_neg_of_pos (g.forward _ hz hx)
  gen_causal g hz hx :=
    Cone.causal.smul (normal_causal g hz hx) (inv_pos.mpr (g.forward _ hz hx)).le
  gen_null g hz hx := by
    rw [Cyl.gen, Scri.gen, bil_smul_left, bil_smul_right, normal_null g hz hx, mul_zero, mul_zero]
  dx_nonpos g hz hx hv := by
    rw [← pair g hz]
    exact (g.sliced hz).good.bil_causal (normal_causal g hz hx) hv
  dx_neg g hz hx hv := by
    rw [← pair g hz]
    exact (g.sliced hz).good.bil_causal_time (normal_causal g hz hx) hv (normal_ne g hz hx)
  dx_tangent g hz hx hv he := by
    rw [← pair g hz] at he
    obtain ⟨r, _, rfl⟩ := (g.sliced hz).good.eq_smul
      (normal_causal g hz hx) (normal_ne g hz hx) hv he
    rw [Cyl.gen, Scri.gen, Pi.smul_apply, smul_eq_mul, smul_smul,
      mul_inv_cancel_right₀ (g.forward _ hz hx).ne']

end Cone
end

/-!
## Wall barriers and causal convexity

The scri wall is a strict barrier for timelike paths; push-up on the ambient
C¹ open region gives the corresponding weak barrier for causal paths.
The inner wall is a strict barrier even for causal paths. This lets us work
freely with ambient chronological trips when their endpoints are in the
closed cylinder.
-/

section
namespace Barrier

variable {c : Cyl} {k M : ℕ} {P Q z : V 4}

lemma regular_ambient (c : Cyl) : c.lor.Regular 1 c.ambient := by
  refine Lor.regular_ofSlice (fun _ hz => hz.2.self_of_nhds) ?_
    (fun _ hz => hz.1.contDiffWithinAt)
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  exact (hz.1.eventually (by decide)).and (eventually_eventually_nhds.mpr hz.2)

lemma temporal_ambient (c : Cyl) :
    c.lor.TemporalOn (fun y : V 4 => y 0) c.ambient :=
  Lor.temporalOn_ofSlice (fun _ hz => hz.2.self_of_nhds)

variable (g : c.Good k M)
include g

lemma goodOn : c.lor.GoodOn c.dom :=
  (regular_ambient c).toGoodOn.mono g.sub_ambient

lemma temporal : c.lor.TemporalOn (fun y : V 4 => y 0) c.dom :=
  (temporal_ambient c).mono g.sub_ambient

lemma causal_time (h : c.Causal P Q) : P 0 ≤ Q 0 := h.temporal_le (temporal g)

variable [Lor.PathTheory]

lemma causal_of_chron (h : c.Chron P Q) : c.Causal P Q := h.causal (goodOn g)

lemma causal_time_lt (h : c.Causal P Q) : P ≠ Q → P 0 < Q 0 :=
  h.temporal_lt (goodOn g) (temporal g)

lemma chron_time (h : c.Chron P Q) : P 0 < Q 0 := h.temporal_lt (goodOn g) (temporal g)

/-! ### Ambient trips; spacelike wall barrier -/

omit g in
lemma chron_inc (h : c.lor.Chron univ P Q) : P 0 < Q 0 :=
  h.of_chords (fun (y z : V 4) => y 0 < z 0) (fun a => lt_trans a)
    (fun z _ _ hv => Lor.holdsAlong_lt (hasFDerivAt_apply 0 z) hv.2)

lemma chron_after (h : c.lor.Chron univ P Q) (hp : P 0 ∈ c.times) :
    c.lor.Chron {z : V 4 | z 0 ∈ c.times} P Q :=
  h.restrict_diamond hp (g.up (chron_inc h).le hp)
    (fun _ l _ => g.up (chron_inc l).le hp)

/-- Nontrivial ambient trip, either causal (in ambient) or chronological
(no domain restriction needed, useful for stability). -/
def Trip (c : Cyl) (P Q : V 4) : Prop :=
  (c.lor.Causal c.ambient P Q ∧ P ≠ Q) ∨ c.lor.Chron univ P Q

omit g in
lemma Trip.inc (h : Trip c P Q) : P 0 < Q 0 :=
  h.elim (fun a => a.1.temporal_lt (regular_ambient c).toGoodOn (temporal_ambient c) a.2)
    (fun b => chron_inc b)

lemma Trip.wall {f : V 4 → ℝ} (h : Trip c P Q) (hp : P 0 ∈ c.times)
    (hf : Continuous f) (zero : ∀ z, f z = 0 → x z = c.w)
    (test : ∀ z ∈ c.dom, x z = c.w → ∀ v, c.lor.causal z v → v ≠ 0 → 0 < fderiv ℝ f z v) :
    0 ≤ f P → 0 < f Q := by
  have m (z : V 4) (hz : z 0 ∈ c.times) (e : f z = 0) : z ∈ c.dom :=
    ⟨hz, by rw [zero z e]; exact ⟨g.w_pos.le, le_rfl⟩⟩
  rcases h with ⟨cau, ne⟩ | chr
  · have r : c.lor.Causal {z ∈ c.ambient | z 0 ∈ c.times} P Q :=
      cau.restrict_diamond fun _ l _ =>
        ⟨l.right_mem, g.up (l.temporal_le (temporal_ambient c)) hp⟩
    exact r.strict_barrier ((regular_ambient c).toGoodOn.mono (fun _ hz => hz.1)) ne hf.continuousOn
      (fun z hz e => test z (m z hz.2 e) (zero z e))
  · refine (chron_after g chr hp).strict_barrier hf.continuousOn (fun z hz e v hv => ?_)
    have j := m z hz e
    exact test z j (zero z e) v ((g.sliced j).good.causal_of_time hv)
      (fun n => hv.2.ne' (congrFun n 0))

lemma Trip.outflow (h : Trip c P Q) (o : c.Outflow) (hp : P 0 ∈ c.times) (hq : Q ∈ c.dom) :
    x P < c.w := by
  by_contra! n
  apply hq.2.2.not_gt
  refine sub_pos.mp (h.wall g hp (f := fun z => x z - c.w)
    (continuous_x.sub continuous_const)
    (fun _ => sub_eq_zero.mp) ?_ (sub_nonneg.mpr n))
  intro z hz e v hv ne
  rw [fderiv_sub_const, ← grad_dot]
  exact o z hz e v hv ne

lemma Trip.inflow (h : Trip c P Q) (i : c.Inflow) (hp : P ∈ c.dom) : x Q < c.w := by
  refine sub_pos.mp (h.wall g hp.1 (f := fun z => c.w - x z)
    (continuous_const.sub continuous_x)
    (fun _ e => (sub_eq_zero.mp e).symm) ?_ (sub_nonneg.mpr hp.2.2))
  intro z hz e v hv ne
  rw [fderiv_const_sub, neg_apply, ← grad_dot, ← neg_dotProduct]
  exact i z hz e v hv ne

omit [Lor.PathTheory] in
lemma trip (h : c.Causal P Q) (n : P ≠ Q) : Trip c P Q := .inl ⟨h.mono g.sub_ambient, n⟩

lemma causal_out (o : c.Outflow) (h : c.Causal P Q) (n : P ≠ Q) : x P < c.w :=
  (trip g h n).outflow g o h.left_mem.1 h.right_mem

lemma causal_in (i : c.Inflow) (h : c.Causal P Q) (n : P ≠ Q) : x Q < c.w :=
  (trip g h n).inflow g i h.left_mem

lemma wall_lt (hp : P ∈ c.dom) (hq : Q ∈ c.dom)
    (l : Trip c P z) (r : Trip c z Q) : x z < c.w := by
  rcases g.wall with o | i
  · exact r.outflow g o (g.up l.inc.le hp.1) hq
  · exact l.inflow g i hp

/-! ### Null wall barrier -/

variable [Cyl.ScriConeAPI]

lemma chron_scri (h : c.lor.Chron univ P Q) (hp : P 0 ∈ c.times) (hq : 0 ≤ x Q) : 0 < x P := by
  by_contra! n
  apply hq.not_gt
  refine neg_pos.mp ((chron_after g h hp).strict_barrier continuous_x.neg.continuousOn ?_
    (neg_nonneg.mpr n))
  intro z hz e v hv
  have hzero : x z = 0 := neg_eq_zero.mp e
  rw [fderiv_neg, neg_apply]
  exact neg_pos.mpr (g.dx_neg (g.mem_dom hz hzero) hzero hv)

lemma chron_positive (h : c.Chron P Q) : 0 < x P :=
  chron_scri g (h.mono (subset_univ _)) h.left_mem.1 h.right_mem.2.1

lemma chron_univ (hp : P ∈ c.dom) (hq : Q ∈ c.dom) :
    c.lor.Chron univ P Q ↔ c.Chron P Q := by
  refine ⟨fun h => h.restrict_diamond hp hq ?_, fun h => h.mono (subset_univ _)⟩
  intro z l r
  have ht := g.up (chron_inc l).le hp.1
  exact ⟨ht, (chron_scri g r ht hq.2.1).le, (wall_lt g hp hq (.inr l) (.inr r)).le⟩

lemma chron_ambient (hp : P ∈ c.dom) (hq : Q ∈ c.dom) :
    c.lor.Chron c.ambient P Q ↔ c.Chron P Q :=
  ⟨fun h => (chron_univ g hp hq).mp (h.mono (subset_univ _)), fun h => h.mono g.sub_ambient⟩

lemma chron_open (h : c.Chron P Q) :
    ∀ᶠ y in 𝓝[c.dom ×ˢ c.dom] (P, Q), c.Chron y.1 y.2 := by
  have a := regular_ambient c
  filter_upwards [self_mem_nhdsWithin,
    ((h.mono g.sub_ambient).eventually a.toGoodOn a.isOpen).filter_mono nhdsWithin_le_nhds]
    with y m e using (chron_ambient g m.1 m.2).mp e

lemma chron_restrict (h : c.Chron P Q) (hq : 0 < x Q) :
    c.lor.Chron {y ∈ c.dom | 0 < x y} P Q :=
  h.restrict_diamond ⟨h.left_mem, chron_positive g h⟩ ⟨h.right_mem, hq⟩
    (fun _ _ r => ⟨r.left_mem, chron_positive g r⟩)

lemma chron_inner (h : c.Chron P Q) (hp : x P ∈ Ioo 0 c.w) (hq : x Q ∈ Ioo 0 c.w) :
    c.lor.Chron {y ∈ c.dom | x y ∈ Ioo 0 c.w} P Q :=
  h.restrict_diamond ⟨h.left_mem, hp⟩ ⟨h.right_mem, hq⟩ (fun _ l r =>
    ⟨r.left_mem, chron_positive g r, wall_lt g h.left_mem h.right_mem
      (.inr (l.mono (subset_univ _))) (.inr (r.mono (subset_univ _)))⟩)

variable [Lor.PushAPI]

lemma pushUp : c.lor.PushUp c.dom where
  left l r := (chron_ambient g l.left_mem r.right_mem).mp
    ((regular_ambient c).pushUp.left (l.mono g.sub_ambient) (r.mono g.sub_ambient))
  right l r := (chron_ambient g l.left_mem r.right_mem).mp
    ((regular_ambient c).pushUp.right (l.mono g.sub_ambient) (r.mono g.sub_ambient))

/-! ### Causal restrictions -/

lemma start_positive (h : c.Causal P Q) (hq : 0 < x Q) : 0 < x P := by
  have a := regular_ambient c
  have r := h.mono g.sub_ambient
  have f := (a.frequent_chron (a.isOpen.mem_nhds r.right_mem)).1
  obtain ⟨_, t, m⟩ := (f.and_eventually ((continuous_x.tendsto Q).eventually
    (le_mem_nhds hq))).exists
  exact chron_scri g ((a.pushUp.right r t).mono (subset_univ _)) h.left_mem.1 m

lemma causal_scri (h : c.Causal P Q) (hp : x P = 0) : x Q = 0 :=
  h.right_mem.2.1.eq_of_not_lt' (fun lt => (start_positive g h lt).ne' hp)

lemma causal_positive (h : c.Causal P Q) (hq : 0 < x Q) :
    c.lor.Causal {y ∈ c.dom | 0 < x y} P Q :=
  h.restrict_diamond fun _ _ r => ⟨r.left_mem, start_positive g r hq⟩

lemma causal_inner (h : c.Causal P Q) (hp : x P ∈ Ioo 0 c.w) (hq : x Q ∈ Ioo 0 c.w) :
    c.lor.Causal {y ∈ c.dom | x y ∈ Ioo 0 c.w} P Q := by
  refine h.restrict_diamond (fun z l r => ⟨r.left_mem, start_positive g r hq.1, ?_⟩)
  obtain rfl | n := eq_or_ne P z
  · exact hp.2
  obtain rfl | m := eq_or_ne z Q
  · exact hq.2
  exact wall_lt g h.left_mem h.right_mem (trip g l n) (trip g r m)

lemma causal_convex (hp : P ∈ c.dom) (hq : Q ∈ c.dom)
    (l : c.lor.Causal c.ambient P z) (r : c.lor.Causal c.ambient z Q) : z ∈ c.dom := by
  obtain rfl | n := eq_or_ne P z
  · exact hp
  obtain rfl | m := eq_or_ne z Q
  · exact hq
  have a := regular_ambient c
  have ht := g.interior_mem hp.1 (l.temporal_lt a.toGoodOn (temporal_ambient c) n)
  refine ⟨interior_subset ht, ?_, (wall_lt g hp hq (.inl ⟨l, n⟩) (.inl ⟨r, m⟩)).le⟩
  by_contra! neg
  have e : ∀ᶠ y in 𝓝 z, y 0 ∈ c.times ∧ x y < 0 :=
    ((continuous_apply _).tendsto z |>.eventually (mem_interior_iff_mem_nhds.mp ht)).and
      ((continuous_x.tendsto z).eventually (gt_mem_nhds neg))
  have f := (a.frequent_chron (a.isOpen.mem_nhds r.left_mem)).2
  obtain ⟨_, t, mt, u⟩ := (f.and_eventually e).exists
  exact u.not_gt (chron_scri g ((a.pushUp.left t r).mono (subset_univ _)) mt hq.2.1)

lemma causal_ambient (hp : P ∈ c.dom) (hq : Q ∈ c.dom) :
    c.lor.Causal c.ambient P Q ↔ c.Causal P Q :=
  ⟨fun h => h.restrict_diamond (fun _ => causal_convex g hp hq),
    fun h => h.mono g.sub_ambient⟩

omit g

public theorem provider : Cyl.BarrierAPI where
  regular_ambient := regular_ambient
  temporal_ambient := temporal_ambient
  goodOn h := goodOn h
  temporal h := temporal h
  causal_time h := causal_time h
  causal_time_lt h := causal_time_lt h
  chron_time h := chron_time h
  causal_convex h := causal_convex h
  causal_ambient h := causal_ambient h
  chron_univ h := chron_univ h
  chron_ambient h := chron_ambient h
  pushUp h := pushUp h
  chron_open h := chron_open h
  chron_positive h := chron_positive h
  causal_scri h := causal_scri h
  causal_out h := causal_out h
  causal_in h := causal_in h
  causal_positive h := causal_positive h
  chron_restrict h := chron_restrict h
  causal_inner h := causal_inner h
  chron_inner h := chron_inner h
  causal_of_chron h := causal_of_chron h

end Barrier
end

/-!
## Causality along scri
-/

section
namespace Generator

variable {c : Cyl} {k M : ℕ} {s t t' : ℝ} {n : V 3} {P Q z v : V 4}

lemma label_d (g : c.Good k M) (hs : s ∈ c.times) (hz : z ∈ c.dom) :
    DifferentiableAt ℝ (c.label s) z :=
  (g.label_c hs hz).differentiableAt (by
    have p : 0 < k := lt_of_lt_of_le (by decide) g.order
    exact_mod_cast p.ne')

lemma label_zero (g : c.Good k M) (hs : s ∈ c.times) (hz : z ∈ c.dom) (hx : x z = 0) :
    fderiv ℝ (c.label s) z (c.gen z) = 0 := by
  let γ t := c.face s t (c.label s z)
  have hn := g.rad_label (s := s) hz
  have e : γ (z 0) = z := g.face_label hs hz hx
  have d : HasDerivAt γ (c.gen (γ (z 0))) (z 0) :=
    g.air.hasDerivAt_toFace hs hz.1 (Scri.ne_of_unit hn)
  rw [e] at d
  have l : HasDerivAt (c.label s ∘ γ) (fderiv ℝ (c.label s) z (c.gen z)) (z 0) :=
    (label_d g hs hz).hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
  refine (uniqueDiffWithinAt_Ici _).eq_deriv _ l.hasDerivWithinAt ?_
  refine (hasDerivWithinAt_const _ _ (c.label s z)).congr ?_ (congrArg (c.label s) e)
  exact fun _ ht => g.label_face hs (g.up ht hz.1) hn

variable [Cyl.ScriConeAPI] [Lor.PathTheory]

lemma causal_face (g : c.Good k M) (hs : s ∈ c.times) (hn : rad n = 1) (ht : t ∈ c.times)
    (l : t ≤ t') : c.Causal (c.face s t n) (c.face s t' n) := by
  let γ t := c.face s t n
  have d (u) (hu : u ∈ Icc t t') : HasDerivAt γ (c.gen (γ u)) u :=
    g.air.hasDerivAt_toFace hs (g.up hu.1 ht) (Scri.ne_of_unit hn)
  have m : MapsTo γ (Icc t t') c.dom := fun _ hu => g.face_mem (g.up hu.1 ht) hn
  refine Lor.Causal.of_deriv l (fun _ hu => (d _ hu).differentiableAt) m ?_
  intro u hu
  rw [(d u hu).deriv]
  exact g.gen_causal (m hu) (c.x_face _ _ hn)

variable [Cyl.BarrierAPI]

lemma inc (g : c.Good k M) (h : c.Causal P Q) (hx : x P = 0) (hs : s ∈ c.times)
    (ne : P ≠ Q) (L : V 3 →L[ℝ] ℝ) :
    P 0 + L (c.label s P) < Q 0 + L (c.label s Q) := by
  have r : c.lor.Causal {z ∈ c.dom | x z = 0} P Q :=
    h.restrict_diamond fun _ l _ => ⟨l.right_mem, g.causal_scri l hx⟩
  let f (z : V 4) := z 0 + L (c.label s z)
  refine r.of_chords (g.goodOn.mono (fun _ hz => hz.1)) ne (fun y z => f y < f z)
    (fun a => lt_trans a) ?_
  intro z hz v hv vn
  rcases (g.dx_nonpos hz.1 hz.2 hv).lt_or_eq with lt | eq
  · -- Chords along v can't stay in the face.
    have nx := (differentiableAt_x (g.depth_lt hz.1)).hasFDerivAt.neg
    refine (Lor.holdsAlong_lt nx (neg_pos.mpr lt)).mono_dom hz ?_
    intro y hy p hp ij
    exact False.elim (ij.ne (congrArg Neg.neg (hy.2.trans hp.2.symm)))
  · refine Lor.holdsAlong_lt ((hasFDerivAt_apply 0 z).add
      (L.hasFDerivAt.comp z (label_d g hs hz.1).hasFDerivAt)) ?_
    have zero : fderiv ℝ (c.label s) z v = 0 := by
      rw [g.dx_tangent hz.1 hz.2 hv eq, map_smul, label_zero g hs hz.1 hz.2, smul_zero]
    change 0 < v 0 + L (fderiv ℝ (c.label s) z v)
    rw [zero, map_zero, add_zero]
    exact (g.sliced hz.1).causal_pos hv vn

lemma causal_label (g : c.Good k M) (h : c.Causal P Q) (hx : x P = 0) (hs : s ∈ c.times) :
    c.label s Q = c.label s P := by
  obtain rfl | n := eq_or_ne P Q
  · rfl
  funext i
  by_contra d
  let a := (P 0 - Q 0) / (c.label s Q i - c.label s P i)
  have e : a * (c.label s Q i - c.label s P i) = P 0 - Q 0 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr d)
  rw [mul_sub] at e
  have l : P 0 + a * c.label s P i < Q 0 + a * c.label s Q i :=
    inc g h hx hs n (a • ContinuousLinearMap.proj i)
  linarith only [l, e]

public theorem provider : Cyl.GeneratorAPI where
  causal_face := causal_face
  causal_label := causal_label

end Generator
end

/-!
## Chronological stability

A short segment whose endpoints are in the cylinder and whose direction
is close to a given timelike vector stays timelike under perturbation. Here
convexity of the *outer* ball is convenient: it means we never sample
points with negative depth, where no metric convergence is assumed.
For this argument we work with chronology in the whole ambient space;
the barriers let us restrict after the fact.
-/

section
namespace ChronStable

def ball := {z | 0 ≤ x z}

lemma convex_ball' : Convex ℝ ball := by
  intro p hp q hq a b ha hb s
  change 0 ≤ 2 - rad (sp _)
  rw [sp_add, sp_smul, sp_smul, sub_nonneg]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) ha)
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hb)).trans_eq ?_
  rw [← add_mul, s, one_mul]

variable {c : Cyl} {k M : ℕ} {P Q z v : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
  {Ps Qs : ι → V 4}

lemma time_ev (h : Cyl.Tends k M l cs c) (hz : z ∈ c.dom) (hv : c.lor.time z v) :
    ∀ᶠ a in l ×ˢ (𝓝[ball] z ×ˢ 𝓝 v), (cs a.1).lor.time a.2.1 a.2.2 := by
  let L := l ×ˢ (𝓝[ball] z ×ˢ 𝓝 v)
  have tz : Tendsto (fun a => a.2.1) L (𝓝[ball] z) := tendsto_snd.fst
  have tv : Tendsto (fun a => a.2.2) L (𝓝 v) := tendsto_snd.snd
  have tg := (h.reindex tendsto_fst).metric_limit hz (tz.mono_right nhdsWithin_le_nhds)
    (tz.eventually self_mem_nhdsWithin)
  exact ((tg.bil tv tv).eventually (gt_mem_nhds hv.1)).and
    ((((continuous_apply _).tendsto v).comp tv).eventually (lt_mem_nhds hv.2))

variable [Lor.PathTheory]

lemma displacement (h : Cyl.Tends k M l cs c) (hz : z ∈ c.dom) (hv : c.lor.time z v) :
    ∃ B ∈ 𝓝[ball] z, ∃ D ∈ 𝓝 v, ∀ᶠ i in l,
      ∀ p ∈ B, ∀ q ∈ B, ∀ r : ℝ, 0 < r → r • (q - p) ∈ D → (cs i).lor.Chron univ p q := by
  obtain ⟨I, hi, _, hs, s⟩ := mem_prod_iff.mp (time_ev h hz hv)
  obtain ⟨_, ha, D, hd, u⟩ := mem_prod_iff.mp hs
  obtain ⟨ε, e, m⟩ := Metric.mem_nhdsWithin_iff.mp ha
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z e))
    self_mem_nhdsWithin, D, hd, ?_⟩
  filter_upwards [hi] with i hi
  intro p hp q hq r hr d
  refine Lor.Chron.of_segment (subset_univ _) (fun y hy => ?_)
  have b := ((convex_ball z ε).inter convex_ball').segment_subset hp hq hy
  have t : (cs i).lor.time y (r • (q - p)) := s (a := (i, y, _)) ⟨hi, u ⟨m b, d⟩⟩
  constructor
  · have t' := t.1
    rw [bil_smul_left, bil_smul_right] at t'
    by_contra! n
    exact t'.not_ge (mul_nonneg hr.le (mul_nonneg hr.le n))
  · exact (mul_pos_iff_of_pos_left hr).mp t.2

lemma chron_ball (h : Cyl.Tends k M l cs c) (r : c.Chron P Q)
    (tp : Tendsto Ps l (𝓝[ball] P)) (tq : Tendsto Qs l (𝓝[ball] Q)) :
    ∀ᶠ i in l, (cs i).lor.Chron univ (Ps i) (Qs i) := by
  let R p q := q ∈ ball ∧ ∀ ps qs : ι → V 4, Tendsto ps l (𝓝[ball] p) →
    Tendsto qs l (𝓝[ball] q) → ∀ᶠ i in l, (cs i).lor.Chron univ (ps i) (qs i)
  refine (r.of_chords R ?_ ?_).2 Ps Qs tp tq
  · intro p q z a b
    refine ⟨b.1, fun ps zs lp lz => ?_⟩
    have t : Tendsto (fun _ => q) l (𝓝[ball] q) :=
      tendsto_const_nhdsWithin a.1
    filter_upwards [a.2 _ _ lp t, b.2 _ _ t lz] with _ h₁ h₂ using h₁.trans h₂
  intro z hz v hv
  obtain ⟨B, hb, D, hd, step⟩ := displacement h hz hv
  have good {p q : V 4} (hp : B ∈ 𝓝[ball] p) (hq : B ∈ 𝓝[ball] q) (mq : q ∈ ball)
      {r : ℝ} (hr : 0 < r) (d : r • (q - p) ∈ interior D) : R p q := by
    refine ⟨mq, fun ps qs lp lq => ?_⟩
    have td := ((lq.mono_right nhdsWithin_le_nhds).sub
      (lp.mono_right nhdsWithin_le_nhds)).const_smul r
    filter_upwards [step, lp hp, lq hq, td (mem_interior_iff_mem_nhds.mp d)]
      with i s m n k using s _ m _ n _ hr k
  refine ⟨interior D, interior_mem_nhds.mpr hd, ?_⟩
  have sub : c.dom ⊆ ball := fun _ hz => hz.2.1
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_mono z sub (eventually_eventually_nhdsWithin.mpr hb)] with y hy ny
  intro r d
  exact ⟨fun hr => good hb ny (sub hy) hr d,
    fun hr => good ny hb (sub hz) (neg_pos.mpr hr)
      (by rw [neg_smul, ← smul_neg, neg_sub]; exact d)⟩

variable [Cyl.BarrierAPI]

lemma chron (h : Cyl.Tends k M l cs c) (r : c.Chron P Q)
    (tp : Tendsto Ps l (𝓝 P)) (tq : Tendsto Qs l (𝓝 Q))
    (hi : ∀ᶠ i in l, Ps i ∈ (cs i).dom ∧ Qs i ∈ (cs i).dom) :
    ∀ᶠ i in l, (cs i).Chron (Ps i) (Qs i) := by
  have ev := chron_ball h r
    (tendsto_nhdsWithin_iff.mpr ⟨tp, hi.mono fun _ m => m.1.2.1⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨tq, hi.mono fun _ m => m.2.2.1⟩)
  filter_upwards [hi, h.eventually, ev] with _ m g a using (g.chron_univ m.1 m.2).mp a

lemma chronFuture {S : Set (V 4)} {Ss : ι → Set (V 4)} (h : Cyl.Tends k M l cs c)
    (s : Cyl.SourceTends l cs c Ss S) (r : Q ∈ c.chronFuture S) (tq : Tendsto Qs l (𝓝 Q))
    (hi : ∀ᶠ i in l, Qs i ∈ (cs i).dom) :
    ∀ᶠ i in l, Qs i ∈ (cs i).chronFuture (Ss i) := by
  obtain ⟨P, hp, r⟩ := r
  obtain ⟨Ps, tp, m⟩ := s.lower _ hp
  have e : ∀ᶠ i in l, Ps i ∈ (cs i).dom := by
    filter_upwards [s.eventually, m] with _ g u using g.sub u
  filter_upwards [chron h r tp tq (e.and hi), m] with _ r m using ⟨_, m, r⟩

/-! ### Escape to nearby scri point -/

omit [Lor.PathTheory] [Cyl.BarrierAPI] in
lemma exit_time (hx : x P = 0) (d : fderiv ℝ x P v < 0)
    (tp : Tendsto Ps l (𝓝 P)) (hp : ∀ᶠ i in l, 0 ≤ x (Ps i)) :
    ∃ t : ι → ℝ, Tendsto t l (𝓝 0) ∧ ∀ᶠ i in l, 0 ≤ t i ∧ x (Ps i + t i • v) = 0 := by
  have dx := (differentiableAt_x (by rw [hx]; norm_num)).hasFDerivAt.neg
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), x (P + a • v) < 0 := by
    obtain ⟨D, hd, step⟩ := Lor.holdsAlong_lt (U := univ) dx (v := v) (neg_pos.mpr d)
    rw [nhdsWithin_univ] at step
    have t : Tendsto (fun a : ℝ => P + a • v) (𝓝[>] 0) (𝓝 P) := by
      have i : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds (x := P) |>.add
        (i.smul (tendsto_const_nhds (x := v)))
    filter_upwards [t.eventually step, self_mem_nhdsWithin] with a s ha
    rw [← hx, ← neg_lt_neg_iff]
    refine (s a⁻¹ ?_).1 (inv_pos.mpr ha)
    change a⁻¹ • (P + a • v - P) ∈ D
    rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt ha)]
    exact mem_of_mem_nhds hd
  let f i (b : ℝ) := x (Ps i + b • v)
  let S i := {b | 0 ≤ b ∧ f i b = 0}
  let t i := sInf (S i)
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ i in l, t i ∈ S i ∧ t i < b := by
    obtain ⟨a, neg, ha⟩ := (ev.and (Ioo_mem_nhdsGT hb)).exists
    filter_upwards [hp, ((continuous_x.tendsto _).comp (tp.add tendsto_const_nhds)).eventually
      (gt_mem_nhds neg)] with i hi n
    have n : f i a < 0 := n
    have c : Continuous (f i) :=
      continuous_x.comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨e, he, eq⟩ := intermediate_value_Icc' ha.1.le c.continuousOn
      ⟨n.le, by simpa [f] using hi⟩
    have m : e ∈ S i := ⟨he.1, eq⟩
    have bd : BddBelow (S i) := ⟨0, fun _ h => h.1⟩
    have cl : IsClosed (S i) := isClosed_Ici.inter (isClosed_eq c continuous_const)
    exact ⟨cl.csInf_mem ⟨_, m⟩ bd, ((csInf_le bd m).trans he.2).trans_lt ha.2⟩
  have mem := (small zero_lt_one).mono fun _ m => m.1
  exact ⟨t, tendsto_order.2 ⟨fun _ h => mem.mono fun _ m => h.trans_le m.1,
    fun _ h => (small h).mono fun _ m => m.2⟩, mem⟩

variable [Cyl.ScriConeAPI]

lemma escape_scri (h : Cyl.Tends k M l cs c) (hp : P ∈ c.dom) (hx : x P = 0)
    (tp : Tendsto Ps l (𝓝 P)) (mp : ∀ᶠ i in l, Ps i ∈ (cs i).dom) :
    ∃ qs, Tendsto qs l (𝓝 P) ∧ ∀ᶠ i in l,
      x (qs i) = 0 ∧ (cs i).Causal (Ps i) (qs i) ∧
      (0 < x (Ps i) → (cs i).Chron (Ps i) (qs i)) := by
  obtain ⟨v, hv⟩ := (h.limit.sliced hp).good.exists_time
  obtain ⟨B, hb, D, hd, step⟩ := displacement h hp hv
  have pb := mp.mono fun _ m => m.2.1
  obtain ⟨t, tt, e⟩ := exit_time hx (h.limit.dx_neg hp hx hv) tp pb
  let qs i := Ps i + t i • v
  have tq : Tendsto qs l (𝓝 P) := by
    simpa using tp.add (tt.smul (tendsto_const_nhds (x := v)))
  refine ⟨qs, tq, ?_⟩
  have qb : ∀ᶠ i in l, qs i ∈ ball := e.mono fun _ m => m.2.ge
  filter_upwards [h.eventually, mp, e, step, tendsto_nhdsWithin_iff.mpr ⟨tp, pb⟩ hb,
    tendsto_nhdsWithin_iff.mpr ⟨tq, qb⟩ hb] with i g m e s p q
  refine ⟨e.2, ?_⟩
  rcases e.1.eq_or_lt with eq | lt
  · have z : qs i = Ps i := by simp [qs, ← eq]
    have xp : x (Ps i) = 0 := z ▸ show x (qs i) = 0 from e.2
    rw [z]
    exact ⟨.refl m, fun l => (l.ne' xp).elim⟩
  have mq : qs i ∈ (cs i).dom :=
    g.mem_dom (g.up (le_add_of_nonneg_right (mul_pos lt hv.2).le) m.1) e.2
  have r : (cs i).Chron (Ps i) (qs i) := by
    refine (g.chron_univ m mq).mp (s _ p _ q _ (inv_pos.mpr lt) ?_)
    rw [show qs i - Ps i = t i • v from add_sub_cancel_left .., inv_smul_smul₀ lt.ne']
    exact mem_of_mem_nhds hd
  exact ⟨g.causal_of_chron r, fun _ => r⟩

public theorem provider : Cyl.ChronStableAPI where
  chron := chron
  chronFuture := chronFuture
  escape_scri := escape_scri

end ChronStable
end

/-!
## Causal compactness

On a compact slab the temporal function can be perturbed by a small
multiple of any coordinate, and both temporal tests remain valid under
metric convergence. Thus causal paths reparametrized by time are
equi-Lipschitz here. We pass to the continuous limit along an ultrafilter.
-/

namespace CausalStable

open scoped NNReal

variable {c : Cyl} {k M : ℕ} {P Q z : V 4} {a b : ℝ}
  {ι : Type} {l : Filter ι} {u : Ultrafilter ι} {cs : ι → Cyl} {Ps Qs zs : ι → V 4}
  {as bs : ι → ℝ}

lemma cone_limit (h : Cyl.Tends k M l cs c) (hz : z ∈ c.dom)
    (tz : Tendsto zs l (𝓝 z)) (mz : ∀ᶠ i in l, zs i ∈ (cs i).dom) :
    c.lor.ConeLimit l (fun i => (cs i).lor) zs z := by
  have s := h.limit.sliced hz
  have t := h.metric_limit hz tz (mz.mono fun _ m => m.2.1)
  refine Lor.coneLimit_flat.mpr ⟨s.good, tz, t.cone_ofSlice s ?_⟩
  filter_upwards [mz, h.eventually] with _ m g using (g.sliced m).isSymm

def slab (c : Cyl) (a b : ℝ) := {z ∈ c.dom | z 0 ∈ Icc a b}

structure Trip (c : Cyl) (P Q : V 4) (p : ℝ → V 4) : Prop where
  cau : c.lor.CausalOn p univ
  mem : ∀ t, p t ∈ slab c (P 0) (Q 0)
  lip : LipschitzWith 1 (fun t => p t 0)
  left : p (P 0) = P
  right : p (Q 0) = Q

variable [Cyl.BarrierAPI]

lemma trip [Lor.LimitAPI] (g : c.Good k M) (r : c.Causal P Q) : ∃ p, Trip c P Q p := by
  have l := g.causal_time r
  let a := P 0
  let b := Q 0
  let φ t := (projIcc a b l t).val
  have lip : LipschitzWith 1 φ := LipschitzWith.projIcc l
  obtain ⟨q, h, m, e, e'⟩ := r
  have sub : Icc a b ⊆ (fun t => q t 0) '' Icc 0 1 := by
    unfold a b
    rw [← e, ← e']
    exact intermediate_value_Icc zero_le_one ((continuous_apply _).comp_continuousOn h.continuousOn)
  obtain ⟨p, dp, ep⟩ := g.temporal.reparam g.goodOn h ordConnected_Icc m
  have pt t : p (φ t) ∈ c.dom ∧ p (φ t) 0 = φ t := by
    obtain ⟨w, hw, ew⟩ := sub (show φ t ∈ Icc a b from (projIcc a b l t).2)
    rw [← ew, ep w hw]
    exact ⟨m hw, rfl⟩
  refine ⟨p ∘ φ, dp.reparam (fun t _ => sub (projIcc a b l t).2)
    lip.continuous.continuousOn (fun _ _ _ _ h => monotone_projIcc l h),
    fun t => ⟨(pt t).1, by rw [Function.comp_apply, (pt t).2]; exact (projIcc a b l t).2⟩,
    ?_, ?_, ?_⟩
  · have eq : (fun t => (p ∘ φ) t 0) = φ := funext fun t => (pt t).2
    rw [eq]; exact lip
  · have ea : φ a = a := congrArg Subtype.val (projIcc_of_mem l (left_mem_Icc.mpr l))
    change p (φ a) = P
    rw [ea]
    exact (congrArg (fun y : V 4 => p (y 0)) e.symm).trans ((ep _ (by simp)).trans e)
  · have eb : φ b = b := congrArg Subtype.val (projIcc_of_mem l (right_mem_Icc.mpr l))
    change p (φ b) = Q
    rw [eb]
    exact (congrArg (fun y : V 4 => p (y 0)) e'.symm).trans ((ep _ (by simp)).trans e')

def test (j : Fin 4) (ε : ℝ) (z : V 4) := z 0 + ε * z j

def Tests (c : Cyl) (a b ε : ℝ) :=
  ∀ j, c.lor.TemporalOn (test j ε) (slab c a b)

omit [Cyl.BarrierAPI] in
lemma Trip.bound {p : ℝ → V 4} (r : Trip c P Q p) {ε : ℝ} (e : 0 < ε)
    (pos : Tests c (P 0) (Q 0) ε) (neg : Tests c (P 0) (Q 0) (-ε)) :
    LipschitzWith ⟨ε⁻¹, by positivity⟩ p := by
  apply LipschitzWith.of_dist_le_mul
  suffices ∀ s t : ℝ, s ≤ t → dist (p s) (p t) ≤ ε⁻¹ * dist s t from fun s t =>
    (le_total s t).elim (this s t) fun l => by rw [dist_comm, dist_comm s]; exact this t s l
  intro s t l
  have cau := r.cau.causal_of_le (fun t _ => r.mem t) l (subset_univ _)
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  rw [le_inv_mul_iff₀ e, Real.dist_eq, ← abs_of_pos e, ← abs_mul]
  have dt := r.lip.dist_le_mul t s
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at dt
  refine le_trans ?_ ((le_abs_self _).trans dt)
  have pl := cau.temporal_le (pos j)
  have nl := cau.temporal_le (neg j)
  unfold test at pl nl
  rw [abs_le]
  constructor <;> linarith only [pl, nl]

variable [Lor.PathTheory]

lemma get_tests (g : c.Good k M) (a b : ℝ) :
    ∃ ε > 0, Tests c a b ε ∧ Tests c a b (-ε) := by
  have sub : slab c a b ⊆ c.dom := fun _ m => m.1
  have ev : ∀ᶠ ε in 𝓝 0, Tests c a b ε :=
    eventually_all.mpr fun j => (g.temporal.mono sub).perturb (g.goodOn.mono sub)
      (g.isCompact_dom isCompact_Icc) (f := fun z : V 4 => z j)
      (fun _ _ => (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_apply ..))
  have neg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    ((ev.and (neg.eventually ev)).filter_mono nhdsWithin_le_nhds)).exists

omit [Cyl.BarrierAPI] in
lemma transfer (h : Cyl.Tends k M u cs c)
    (ta : Tendsto as u (𝓝 a)) (tb : Tendsto bs u (𝓝 b)) (ha : a ∈ c.times)
    {ε : ℝ} (r : Tests c a b ε) : ∀ᶠ i in u, Tests (cs i) (as i) (bs i) ε := by
  refine eventually_all.mpr fun j => ev_all fun zs => Ultrafilter.eventually_imp.mpr fun m => ?_
  have d := m.mono fun _ hi => hi.1
  obtain ⟨z, hz, mt, t⟩ := h.slab ta tb ha d (m.mono fun _ hi => hi.2)
  exact (r j z ⟨hz, mt⟩).eventually_limit (cone_limit h hz t d)

variable [Lor.LimitAPI]

lemma causal_ultra (h : Cyl.Tends k M u cs c) (hp : P 0 ∈ c.times)
    (tp : Tendsto Ps u (𝓝 P)) (tq : Tendsto Qs u (𝓝 Q))
    (r : ∀ᶠ i in u, (cs i).Causal (Ps i) (Qs i)) :
    c.Causal P Q := by
  have ta := ((continuous_apply 0).tendsto P).comp tp
  have tb := ((continuous_apply 0).tendsto Q).comp tq
  have l : P 0 ≤ Q 0 := by
    refine le_of_tendsto_of_tendsto ta tb ?_
    filter_upwards [h.eventually, r] with _ g r using g.causal_time r
  obtain ⟨ps, t⟩ := ev_choose ((h.eventually.and r).mono fun _ a => trip a.1 a.2)
  obtain ⟨ε, e, pos, neg⟩ := get_tests h.limit (P 0) (Q 0)
  have lip : ∀ᶠ i in u, LipschitzWith ⟨ε⁻¹, by positivity⟩ (ps i) := by
    filter_upwards [t, transfer h ta tb hp pos, transfer h ta tb hp neg]
      with _ a b c using a.bound e b c
  choose p m _ lim using (fun s => h.slab ta tb hp
    (t.mono fun _ r => (r.mem s).1) (t.mono fun _ r => (r.mem s).2))
  have cp := (lip_limit lip lim).continuous
  have cau : c.lor.CausalOn p univ := by
    refine Lor.causalOn_limit h.limit.goodOn (fun s _ => m s) cp.continuousOn
      (t.mono fun _ r => r.cau) (fun _ _ => .of_forall fun _ => trivial) ?_
    intro s _
    rw [nhdsWithin_univ]
    exact cone_limit (h.reindex tendsto_fst) (m s)
      (lip_eval (fs := fun z : ι × ℝ => ps z.1) (tendsto_fst.eventually lip)
        ((lim s).comp tendsto_fst) tendsto_snd)
      ((tendsto_fst.eventually t).mono fun z r => (r.mem z.2).1)
  have left : p (P 0) = P := tendsto_nhds_unique
    ((lip_eval lip (lim _) ta).congr' (t.mono fun _ r => r.left)) tp
  have right : p (Q 0) = Q := tendsto_nhds_unique
    ((lip_eval lip (lim _) tb).congr' (t.mono fun _ r => r.right)) tq
  rw [← left, ← right]
  exact cau.causal_of_le (fun s _ => m s) l (subset_univ _)

lemma causal [l.NeBot] (h : Cyl.Tends k M l cs c) (hp : P 0 ∈ c.times)
    (tp : Tendsto Ps l (𝓝 P)) (tq : Tendsto Qs l (𝓝 Q))
    (r : ∀ᶠ i in l, (cs i).Causal (Ps i) (Qs i)) :
    c.Causal P Q :=
  have finer := Ultrafilter.of_le l
  causal_ultra (h.filter_mono finer) hp (tp.mono_left finer) (tq.mono_left finer)
    (r.filter_mono finer)

variable {S : Set (V 4)} {Ss : ι → Set (V 4)}

omit [Lor.PathTheory] [Lor.LimitAPI] [Cyl.BarrierAPI] in
lemma ultra (s : Cyl.SourceTends u cs c Ss S) (m : ∀ᶠ i in u, Ps i ∈ Ss i) :
    ∃ y ∈ S, Tendsto Ps u (𝓝 y) :=
  compact_upper s.limit.compact fun O o sub => by
    filter_upwards [m, s.upper O o sub] with _ a b using b a

lemma future [l.NeBot] (h : Cyl.Tends k M l cs c) (s : Cyl.SourceTends l cs c Ss S)
    (tq : Tendsto Qs l (𝓝 Q)) (r : ∀ᶠ i in l, Qs i ∈ (cs i).future (Ss i)) :
    Q ∈ c.future S := by
  obtain ⟨Ps, m⟩ := ev_choose r
  have f := Ultrafilter.of_le l
  obtain ⟨P, hp, tp⟩ := ultra (s.filter_mono f) ((m.filter_mono f).mono fun _ a => a.1)
  exact ⟨P, hp, causal_ultra (h.filter_mono f) (s.limit.sub hp).1 tp (tq.mono_left f)
    ((m.filter_mono f).mono fun _ a => a.2)⟩

lemma isClosed_causal (g : c.Good k M) : IsClosed {p : V 4 × V 4 | c.Causal p.1 p.2} := by
  refine isClosed_iff_ultrafilter.mpr fun p u t r => ?_
  change ∀ᶠ y : V 4 × V 4 in u, c.Causal y.1 y.2 at r
  have tp := (continuous_fst.tendsto p).mono_left t
  have hp := g.isClosed_dom.mem_of_tendsto tp (r.mono fun _ a => a.left_mem)
  exact causal_ultra (.const g) hp.1 tp ((continuous_snd.tendsto p).mono_left t) r

lemma isClosed_future (g : c.Good k M) (s : IsCompact S) : IsClosed (c.future S) := by
  refine isClosed_iff_ultrafilter.mpr fun Q u t r => ?_
  change ∀ᶠ y in u, y ∈ c.future S at r
  obtain ⟨Ps, m⟩ := ev_choose r
  obtain ⟨P, hp, tp⟩ := compact_lim s (m.mono fun _ a => a.1)
  exact ⟨P, hp, (isClosed_causal g).mem_of_tendsto
    (tp.prodMk_nhds (tendsto_id.mono_left t)) (m.mono fun _ a => a.2)⟩

public theorem provider : Cyl.CausalStableAPI where
  causal := causal
  isClosed_causal := isClosed_causal
  ultra := ultra
  future := future
  isClosed_future := isClosed_future

end CausalStable

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival
