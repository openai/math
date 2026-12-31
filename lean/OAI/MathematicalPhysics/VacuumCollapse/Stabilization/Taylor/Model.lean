module

import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegLocalBoot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Second-order feedback response

* The feedback environment: differentiating through channels.
* Common model for wave and constraint: local map of environment and jets.
* Rules for the model: linearity, regularity, periodicity, support.
* Estimates for the model: box and Iso estimates on slabs.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

section Env

/-!
## The actuated environment: second-order rules

Raw channel sensing is linear, so we only need its additivity.
Local-C sensing is nonlinear and must be differentiated on
the sensor regions.
-/

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

open Filter Topology

variable {K : Set G} {T : Set ℝ} {s : Scene} {u u' v v' w w' : U} {D : Doctrine}

def Regular (K : Set G) (D : Doctrine) : Prop :=
  ∀ p j, j.1 ∈ K → ContDiffAt ℝ ∞ D.C (p, j)

theorem Same.j2 (h : Same T u u') (ht : Span T) : EqOn u.j2 u'.j2 T :=
  h.cd.j2_congr h.cd' ht h.eqOn

theorem Same.j1 (h : Same T u u') (ht : Span T) : EqOn u.j1 u'.j1 T :=
  (h.cd.of_le (by decide)).j1_congr (h.cd'.of_le (by decide)) ht h.eqOn

theorem Same.region (h : Same T u u') (ht : Span T) :
    EqOn u.j1.uncurry u'.j1.uncurry (s.region T) :=
  fun _ hz => congrFun (h.j1 ht hz.2) _

theorem d2env_send : D.d2env s u v w = s.csend (D.d2localC s u v w) := rfl

theorem csend_congr (hs : Shape 1 s) (ht : Listens s.setup.span T)
    {c d : Ground X} (hc : EqOn c d T) :
    EqOn (s.csend c) (s.csend d) T := by
  rw [← Scene.act_collect_right, ← Scene.act_collect_right]
  exact hs.act_congr ht fun n hn =>
    s.collect_congr (fun _ _ => rfl) fun _ hz =>
      congrFun (hc (s.probe_subset hn hz).2) _

theorem d2env_congr (D : Doctrine) (hs : Shape 1 s) (ht : Wiring.Time s.setup.span T)
    (hu : Same T u u') (hv : Same T v v') (hw : Same T w w') :
    EqOn (D.d2env s u v w) (D.d2env s u' v' w') T := by
  refine csend_congr hs ht.listens fun t h => ?_
  funext x
  simp only [Doctrine.d2localC, hu.j1 ht.len h, hv.j1 ht.len h, hw.j1 ht.len h]

theorem d2env_shift (D : Doctrine) {P} (h : s.Periodic P) (u v w) (m : ℤ) (t : ℝ) :
    D.d2env s u v w (t + m*P) =
    D.d2env s (fun r => u (r+m*P)) (fun r => v (r+m*P)) (fun r => w (r+m*P)) t := by
  simp only [d2env_send, ← Scene.act_collect_right]
  refine h.act_shift m (fun n => ?_) t
  rw [h.collect_shift]
  congr 3
  funext t x
  simp only [Doctrine.d2localC, (h.envBase.int_mul m) t, j1_shift]

theorem csend_add (hs : Shape 1 s) (ht : Listens s.setup.span T)
    {c d : Ground X} (hc : ContNear (s.region T) c) (hd : ContNear (s.region T) d) :
    EqOn (s.csend (c+d)) (s.csend c + s.csend d) T := by
  simp only [← Scene.act_collect_right, ← Scene.act_add]
  refine hs.act_congr ht fun n hn => ?_
  have hz : ContNear (s.probe n) (0 : U) := fun _ _ => continuousAt_const
  simpa only [add_zero, Signals.at_add] using hs.smooth.collect_add hz hz
    (fun _ h => hc _ (s.probe_subset hn h)) (fun _ h => hd _ (s.probe_subset hn h))

theorem d2env_smul (a : ℝ) :
    D.d2env s u v (a • w) = a • D.d2env s u v w := by
  simp only [d2env_send, ← Scene.csend_smul]
  congr 1
  funext t x
  simp only [Doctrine.d2localC, j1_smul, Pi.smul_apply]
  rw [← map_smul, Prod.smul_mk a (0 : Param), smul_zero]

namespace Based

variable (h : Based K T s u) (hD : Regular K D)
include h hD

theorem listen : D.ListenOK s u (s.region T) where
  one := s.oneNear (h.cd.of_le (by decide))
  cd z hz := (hD _ _ (h.good _ hz.2 _)).of_le (by simp)

theorem denv_add (hv : v.Class 2 T) (hv' : v'.Class 2 T) :
    EqOn (D.denv s u (v+v')) (D.denv s u v + D.denv s u v') T :=
  ((h.listen hD).feed h.shape.smooth).denv_add h.shape h.time.listens
    (s.oneNear (hv.of_le (by decide))) (s.oneNear (hv'.of_le (by decide)))

theorem line_env (hv : v.Class 2 T) {t} (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => D.env s (u + a • v) t x) (D.denv s u v t x) 0 :=
  (h.listen hD).env h.shape h.time.listens (s.oneNear (hv.of_le (by decide))) ht x

theorem d2env_symm :
    EqOn (D.d2env s u v w) (D.d2env s u w v) T := by
  refine csend_congr h.shape h.time.listens fun t ht => ?_
  funext x
  exact (hD _ _ (h.good t ht x)).isSymmSndFDerivAt (by simp) _ _

theorem path_localC (hv : v.Class 2 T) (hw : w.Class 2 T)
    (z) (hz : z ∈ s.region T) :
    PathNear (fun a => D.dlocalC s (u + a • v) w)
      (fun a => D.d2localC s (u + a • v) v w) 0 z := by
  have hj := ((h.listen hD).line (s.oneNear (hv.of_le (by decide)))).j1 z hz
  let p (q : ℝ × V 4) := (s.envBase.uncurry q.2, (u + q.1 • v).j1.uncurry q.2)
  have hp : ∀ᶠ q in 𝓝 (0, z), ContinuousAt p q := by
    filter_upwards [hj] with q hq
    exact ((h.shape.smooth.envBase (k := 0)).cd.continuous.comp
      continuous_snd).continuousAt.prodMk hq.1
  have hd : ContDiffAt ℝ 1 (fderiv ℝ D.C) (p (0, z)) := by
    simp only [p, zero_smul, add_zero]
    exact (hD _ _ (h.good _ hz.2 _)).fderiv_right (by decide)
  have hwz : ContDiffAt ℝ 1 w.j1.uncurry z := by
    simpa using (hw.j1 (k := 1) _ hz.2 (sp z))
  filter_upwards [hj, hp, hp.self_of_nhds.eventually (hd.eventually (by simp)),
    (continuous_snd.continuousAt (x := ((0 : ℝ), z))).eventually
      (hwz.eventually (by simp))] with q hq hp hd hw
  have hc := (continuousAt_const (y := (0 : Param))).prodMk
    (hw.continuousAt.comp continuous_snd.continuousAt)
  refine ⟨(hd.continuousAt.comp hp).clm_apply hc,
    (((hd.continuousAt_fderiv one_ne_zero).comp hp).clm_apply
      (continuousAt_const.prodMk hq.2.1)).clm_apply hc, ?_⟩
  have hdq : HasDerivAt (fun a => p (a, q.2)) (0, v.j1.uncurry q.2) q.1 :=
    (hasDerivAt_const _ (s.envBase.uncurry q.2)).prodMk hq.2.2
  have ht := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hdq
  simpa only [map_zero, add_zero] using!
    ht.clm_apply (hasDerivAt_const _ ((0 : Param), w.j1.uncurry q.2))

theorem cont_localC (hv : v.Class 2 T) (hw : w.Class 2 T) :
    ContNear (s.region T) (D.d2localC s u v w) := by
  intro z hz
  simpa only [Function.comp_def, zero_smul, add_zero] using
    (mem_of_mem_nhds (h.path_localC hD hv hw z hz)).2.1.comp
      ((continuousAt_const (y := (0 : ℝ))).prodMk continuousAt_id)

theorem d2env_add (hv : v.Class 2 T) (hw : w.Class 2 T) (hw' : w'.Class 2 T) :
    EqOn (D.d2env s u v (w+w')) (D.d2env s u v w + D.d2env s u v w') T := by
  have hi := csend_add h.shape h.time.listens (h.cont_localC hD hv hw) (h.cont_localC hD hv hw')
  refine EqOn.trans (csend_congr h.shape h.time.listens (fun t ht => ?_)) hi
  funext x
  have he := (hw.of_le (by decide)).j1_add (hw'.of_le (by decide)) ht
  simp only [Pi.add_apply, Doctrine.d2localC, he]
  rw [← map_add, Prod.mk_add_mk (0 : Param), add_zero]

theorem line_denv (hv : v.Class 2 T) (hw : w.Class 2 T) {t} (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => D.denv s (u+a • v) w t x) (D.d2env s u v w t x) 0 := by
  simp only [Doctrine.denv_send, d2env_send, Pi.add_apply, ← Scene.act_collect_right]
  apply HasDerivAt.const_add
  rcases lt_or_ge (s.setup.span/2) (t - slabNo s.setup.span t * s.setup.span) with hl | hl
  · have e := s.probe_subset (h.time.listens t ht hl)
    have hz (z : V 4) : PathNear (fun _ => (0 : U)) (fun _ => 0) 0 z :=
      Eventually.of_forall fun _ => ⟨continuousAt_const, continuousAt_const,
        hasDerivAt_const _ _⟩
    simpa only [zero_smul, add_zero] using
      (h.shape.smooth.hasSlope_collect (fun z _ => hz z)
        (fun z h' => h.path_localC hD hv hw z (e h'))).act x
  · have hf : t ∈ first s.setup.span (slabNo s.setup.span t) :=
      ⟨slabNo_le h.shape.span_pos t, by rw [add_comm]; exact sub_le_iff_le_add.mp hl⟩
    simp only [(h.shape.act_off _ hf).eq_of_nhds]
    exact hasDerivAt_const _ _

end Based

end Env

section Model

/-!
## Generic response to the environment and local jets

Both the wave residual and the constraint are of this form. We
include a jet projection to first order (for the constraint) or
the identity (for the wave), so that definitions of variations
are *definitionally* the `Doctrine` ones in both cases.
-/

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

open SmoothBranching.WJ Stabilization.Branching.WJ

variable {J E : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Model (J E : Type) [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Doctrine
  proj : Jet2 G →L[ℝ] J
  f : Param × J → E

namespace Model

variable (M : Model J E)

structure Smooth (K : Set G) : Prop where
  regular : Regular K M.D
  cd : ∀ p j, j.1.1 ∈ K → ContDiffAt ℝ ∞ M.f (p, M.proj j)

variable (s : Scene) (u v w : U)

def state : Ground (Param × J) :=
  fun t x => (M.D.env s u t x, M.proj (u.j2 t x))

def first : Ground (Param × J) :=
  fun t x => (M.D.denv s u v t x, M.proj (v.j2 t x))

def second : Ground (Param × J) :=
  fun t x => (M.D.d2env s u v w t x, 0)

def eval : Ground E :=
  fun t x => M.f (M.state s u t x)

def d : Ground E :=
  fun t x => fderiv ℝ M.f (M.state s u t x) (M.first s u v t x)

def d2 : Ground E :=
  fun t x => fderiv ℝ (fderiv ℝ M.f) (M.state s u t x)
      (M.first s u v t x) (M.first s u w t x) +
    fderiv ℝ M.f (M.state s u t x) (M.second s u v w t x)

def wave (D : Doctrine) : Model (Jet2 G) G :=
  ⟨D, .id ℝ _, D.form.resid⟩

def gauge (D : Doctrine) : Model (Jet1 G) X :=
  ⟨D, .fst ℝ _ _, D.C⟩

variable {M s u v w} {K : Set G} {T : Set ℝ} {t : ℝ}

/-! ### AtBase -/

namespace Smooth

variable (h : M.Smooth K) (b : Based K T s u)
include h b

theorem cd_state (ht : t ∈ T) (x) :
    ContDiffAt ℝ ∞ M.f (M.state s u t x) :=
  h.cd _ _ (b.good t ht x)

theorem line_state (hv : v.Class 2 T) (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => M.state s (u + a • v) t x) (M.first s u v t x) 0 := by
  unfold state first
  refine (b.line_env h.regular hv ht x).prodMk ?_
  simp only [b.cd.j2_add (hv.smul _) ht, j2_smul, Pi.add_apply, Pi.smul_apply,
    map_add, map_smul]
  apply HasDerivAt.const_add
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (M.proj (v.j2 t x))

theorem line_first (hv : v.Class 2 T) (hw : w.Class 2 T) (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => M.first s (u+a • v) w t x) (M.second s u v w t x) 0 :=
  (b.line_denv h.regular hv hw ht x).prodMk (hasDerivAt_const _ _)

theorem line (hv : v.Class 2 T) (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => M.eval s (u+a • v) t x) (M.d s u v t x) 0 := by
  have hc : HasFDerivAt M.f (fderiv ℝ M.f (M.state s u t x))
      (M.state s (u+(0 : ℝ) • v) t x) := by
    rw [zero_smul, add_zero]
    exact ((h.cd_state b ht x).differentiableAt (by simp)).hasFDerivAt
  exact hc.comp_hasDerivAt _ (h.line_state b hv ht x)

theorem line2 (hv : v.Class 2 T) (hw : w.Class 2 T) (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => M.d s (u+a • v) w t x) (M.d2 s u v w t x) 0 := by
  have hc : HasFDerivAt (fderiv ℝ M.f) (fderiv ℝ (fderiv ℝ M.f) (M.state s u t x))
      (M.state s (u+(0 : ℝ) • v) t x) := by
    rw [zero_smul, add_zero]
    exact (((h.cd_state b ht x).fderiv_right (by decide)).differentiableAt
      one_ne_zero).hasFDerivAt
  simpa only [Function.comp_def, zero_smul, add_zero] using!
    (hc.comp_hasDerivAt _ (h.line_state b hv ht x)).clm_apply (h.line_first b hv hw ht x)

theorem first_add (hv : v.Class 2 T) (hw : w.Class 2 T) (ht : t ∈ T) (x) :
    M.first s u (v+w) t x = M.first s u v t x + M.first s u w t x := by
  simp only [first, b.denv_add h.regular hv hw ht, hv.j2_add hw ht,
    Pi.add_apply, map_add]
  rfl

theorem second_add (hv : v.Class 2 T) (hw : w.Class 2 T)
    {w' : U} (hw' : w'.Class 2 T) (ht : t ∈ T) (x) :
    M.second s u v (w+w') t x = M.second s u v w t x + M.second s u v w' t x := by
  simp only [second, b.d2env_add h.regular hv hw hw' ht, Pi.add_apply,
    Prod.mk_add_mk, add_zero]

end Smooth

theorem first_smul (M : Model J E) (a : ℝ) (t x) :
    M.first s u (a • v) t x = a • M.first s u v t x := by
  simp only [first, Doctrine.denv_smul, Ground.j2_smul, Pi.smul_apply, map_smul]
  rfl

theorem second_smul (M : Model J E) (a : ℝ) (t x) :
    M.second s u v (a • w) t x = a • M.second s u v w t x := by
  simp only [second, d2env_smul, Pi.smul_apply, Prod.smul_mk, smul_zero]

theorem Smooth.atBase (h : M.Smooth K) (b : Based K T s u) :
    AtBase T u (M.eval s) (M.d s) (M.d2 s) where
  line hv := h.line b hv
  line2 hv hw := h.line2 b hv hw
  d_add hv hw t ht := by
    funext x
    simp only [d, Pi.add_apply, h.first_add b hv hw ht, map_add]
  d_smul hv a t ht := by
    funext x
    simp only [d, Pi.smul_apply, first_smul, map_smul]
  d2_swap {v w} hv hw t ht := by
    funext x
    unfold d2 second
    rw [b.d2env_symm h.regular (v := v) (w := w) ht]
    exact congrArg (· + _) ((h.cd_state b ht x).isSymmSndFDerivAt (by simp) _ _)
  d2_add_right hv hw hw' t ht := by
    funext x
    simp only [d2, Pi.add_apply, h.first_add b hw hw' ht, h.second_add b hv hw hw' ht,
      map_add]
    exact add_add_add_comm ..
  d2_smul_right hv hw a t ht := by
    funext x
    simp only [d2, Pi.smul_apply, first_smul, second_smul, map_smul, smul_add]

end Model

end Model

section Rules

/-!
## Regularity, support and periodicity of the variations
-/

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

namespace Model

open SmoothBranching.WJ Stabilization.Branching.WJ

variable {J E : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (M : Model J E) {K : Set G} {s : Scene} {u v w : U} {T : Set ℝ} {k : ℕ}

theorem class_state (hs : Shape (k+1 : ℕ∞) s) (hu : u.Class (k+2) T) :
    (M.state s u).Class k T :=
  fun t ht x => ((hs.env M.D u).class t ht x).prodMk
    (M.proj.contDiff.contDiffAt.comp _ (hu.j2 t ht x))

theorem class_first (hs : Shape (k+1 : ℕ∞) s) (hv : v.Class (k+2) T) :
    (M.first s u v).Class k T :=
  fun t ht x => ((hs.denvξ M.D u v 0).class t ht x).prodMk
    (M.proj.contDiff.contDiffAt.comp _ (hv.j2 t ht x))

theorem class_second (hs : Shape (k+1 : ℕ∞) s) :
    (M.second s u v w).Class k T :=
  fun t ht x => ((hs.act (M.D.d2signals s u v w)).class t ht x).prodMk contDiffAt_const

theorem Smooth.class_d_f {M : Model J E} (h : M.Smooth K) (b : Based K T s u)
    (hs : Shape (k+1 : ℕ∞) s) (hu : u.Class (k+2) T) :
    Class (fun t x => fderiv ℝ M.f (M.state s u t x)) k T :=
  (M.class_state hs hu).comp fun _ ht x => (h.cd_state b ht x).fderiv_right
      (by rw [← Nat.cast_add_one]; exact_mod_cast (le_top : (↑(k+1) : ℕ∞) ≤ ⊤))

theorem Smooth.class_d2_f {M : Model J E} (h : M.Smooth K) (b : Based K T s u)
    (hs : Shape (k+1 : ℕ∞) s) (hu : u.Class (k+2) T) :
    Class (fun t x => fderiv ℝ (fderiv ℝ M.f) (M.state s u t x)) k T :=
  (M.class_state hs hu).comp fun _ ht x =>
    ((h.cd_state b ht x).fderiv_right (m := ∞) (by simp)).fderiv_right
      (by rw [← Nat.cast_add_one]; exact_mod_cast (le_top : (↑(k+1) : ℕ∞) ≤ ⊤))

theorem per_state (b : Based K T s u) (hp : u.Per T) : (M.state s u).Per T :=
  fun t ht i x => Prod.ext ((b.shape.env (k := 0) M.D u).per t i x)
    (congrArg M.proj (hp.j2 b.cd b.time.len t ht i x))

theorem per_first (b : Based K T s u) (hv : v.Class 2 T) (hp : v.Per T) :
    (M.first s u v).Per T :=
  fun t ht i x => Prod.ext ((b.shape.denvξ (k := 0) M.D u v 0).per t i x)
    (congrArg M.proj (hp.j2 hv b.time.len t ht i x))

theorem per_second (b : Based K T s u) : (M.second s u v w).Per T :=
  fun t _ i x => Prod.ext ((b.shape.act (k := 0) _).per t i x) rfl

theorem congr_state (hs : Shape 1 s) (ht : Wiring.Time s.setup.span T) {u'}
    (hu : Same T u u') :
    EqOn (M.state s u) (M.state s u') T :=
  fun _ h => funext fun _ => Prod.ext
    (congrFun (hs.env_congr ht.listens M.D (hu.region ht.len) h) _)
    (congrArg M.proj (congrFun (hu.j2 ht.len h) _))

theorem congr_first (hs : Shape 1 s) (ht : Wiring.Time s.setup.span T) {u' v'}
    (hu : Same T u u') (hv : Same T v v') :
    EqOn (M.first s u v) (M.first s u' v') T :=
  fun _ h => funext fun _ => Prod.ext
    (congrFun (hs.denvξ_congr ht.listens M.D (hu.region ht.len) (hv.region ht.len)
      (fun _ _ => rfl) h) _)
    (congrArg M.proj (congrFun (hv.j2 ht.len h) _))

theorem first_off {t x} (h : Off s t x) (hv : v.j2 t x = 0) :
    M.first s u v t x = 0 :=
  Prod.ext (h _) ((congrArg M.proj hv).trans (map_zero M.proj))

theorem second_off {t x} (h : Off s t x) : M.second s u v w t x = 0 :=
  Prod.ext (h _) rfl

theorem Smooth.rules {M : Model J E} (h : M.Smooth K) : Rules K M.eval M.d M.d2 where
  atBase := h.atBase
  class0 b k hs hu := (M.class_state hs hu).comp fun _ ht x =>
    (h.cd_state b ht x).of_le (by exact_mod_cast (le_top : (↑k : ℕ∞) ≤ ⊤))
  class1 b k hs hu _ hv t ht x :=
    (h.class_d_f b hs hu t ht x).clm_apply (M.class_first hs hv t ht x)
  class2 b k hs hu _ _ hv hw t ht x :=
    (((h.class_d2_f b hs hu t ht x).clm_apply
      (M.class_first hs hv t ht x)).clm_apply (M.class_first hs hw t ht x)).add
      ((h.class_d_f b hs hu t ht x).clm_apply (M.class_second hs t ht x))
  per b hu t ht i x := congrArg M.f (M.per_state b hu t ht i x)
  per1 b hu _ hv hp t ht i x := by
    rw [d, d, M.per_state b hu t ht i x, M.per_first b hv hp t ht i x]
  per2 b hu _ _ hv hw hp hp' t ht i x := by
    rw [d2, d2, M.per_state b hu t ht i x, M.per_first b hv hp t ht i x,
      M.per_first b hw hp' t ht i x, M.per_second b t ht i x]
  shift2 hp u v w m t := by
    funext x
    simp only [d2, state, first, second, hp.env_shift, hp.denv_shift, d2env_shift _ hp, j2_shift]
  congr hs ht _ _ hu t ht' :=
    funext fun x => congrArg M.f (congrFun (M.congr_state hs ht hu ht') x)
  congr1 hs ht _ _ _ _ hu hv t ht' := by
    funext x
    rw [d, d, M.congr_state hs ht hu ht', M.congr_first hs ht hu hv ht']
  congr2 hs ht _ _ _ _ _ _ hu hv hw t ht' := by
    funext x
    simp only [d2, M.congr_state hs ht hu ht', M.congr_first hs ht hu hv ht',
      M.congr_first hs ht hu hw ht', second, d2env_congr _ hs ht hu hv hw ht']
  off ho _ _ he := by simp only [eval, state, Doctrine.env, Pi.add_apply, ho _, he]
  off1 ho _ _ he := by rw [d, M.first_off ho he, map_zero]
  off2 ho _ _ _ he := by
    rw [d2, M.second_off ho, map_zero, add_zero]
    rcases he with hv|hw
    · rw [M.first_off ho hv, map_zero]
      rfl
    · rw [M.first_off ho hw, map_zero]

end Model

end Rules

section Box

/-!
## Cubical estimates for second-order variations

Assembly of the wiring estimates (delayed interactions), jet
extraction, and the local finite-dimensional chain rule.
-/

open SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Branching.Ha.Wiring
open Stabilization.Branching.EAlg.Reduced (Param)

variable {k : ℕ} {T : Hy (Set ℝ)} {b : Hy Box}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Local operations on boxes -/

abbrev BoxSize (k : ℕ) (T : Hy (Set ℝ)) (b : Hy Box) (u : HC (Ground E)) (a : Hy ℝ) : Prop :=
  u ≲g[(Iso k T).box b] a

variable {a c : Hy ℝ}

namespace BoxSize

variable {u v w : HC (Ground E)}

theorem inr (hu : BoxSize k T b u a) :
    BoxSize k T b (fun t x => ((0 : F), u t x)) a :=
  GBound.box_iso_prod (Iso_evValid.box b).zero hu

theorem apply {L : HC (Ground (E →L[ℝ] F))}
    (hL : BoxSize k T b L a) (hu : BoxSize k T b u c) (hd : Std 0 b.dim) :
    BoxSize k T b (fun t x => (L t x) (u t x)) (a*c) :=
  let ⟨d, h⟩ := std_zero_iff.mp hd
  hL.box_iso_bilin hu (ContinuousLinearMap.id ℝ _)
    ((Budget.PowClosed.const d).of_le (h.mono fun e => e.le)) .right

variable [FiniteDimensional ℝ E] {f : E → F}

theorem comp (hu : BoxSize k T b u 1) (hd : Std 0 b.dim) (hf : ContDiff ℝ ∞ f) :
    BoxSize k T b (fun t x => f (u t x)) 1 := by
  have hs : SafeValues b {z | z 0 ∈ T} u :=
    fun _ ha _ hz => Budget.bound_base.mp (gbound_ofNorm_iff.mp ((box_value hu hz).vertex ha))
  obtain ⟨K, hK, hv⟩ := hs.compact
  obtain ⟨d, hd⟩ := std_zero_iff.mp hd
  refine hu.box_iso_comp (hd.mono fun e => e.le) hK ?_ (fun _ _ =>
    (hf.of_le (WithTop.coe_le_coe.mpr (show ((d+k : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt)
  exact hv.mono fun h _ hi t ht x => by simpa using h hi (tx t x) (by simpa)

theorem first (hu : BoxSize k T b u 1) (hv : BoxSize k T b v a)
    (hd : Std 0 b.dim) (hf : ContDiff ℝ ∞ f) :
    BoxSize k T b (fun t x => fderiv ℝ f (u t x) (v t x)) a := by
  simpa using (hu.comp hd (hf.fderiv_right le_rfl)).apply hv hd

theorem second (hu : BoxSize k T b u 1) (hv : BoxSize k T b v a) (hw : BoxSize k T b w c)
    (hd : Std 0 b.dim) (hf : ContDiff ℝ ∞ f) :
    BoxSize k T b (fun t x => fderiv ℝ (fderiv ℝ f) (u t x) (v t x) (w t x)) (a*c) :=
  (hu.first hv hd (hf.fderiv_right le_rfl)).apply hw hd

end BoxSize

variable {u v w : HC U} {D : Doctrine} {base : Hy Setup} {s : HC Scene}

namespace BoxInput

theorem jet (hu : BoxInput k T b u a) (ht : Ev (Span T)) :
    BoxSize k T b u.j2 a :=
  hu.iso.box_iso_j2 hu.cd ht

theorem jet1 (hu : BoxInput k T b u a) (ht : Ev (Span T)) :
    BoxSize k T b u.j1 a :=
  (hu.jet ht).box_iso_clm (.fst ℝ _ _)

theorem touch (hu : BoxInput k T b u a) (ht : Ev (Span T)) :
    Touch .base b {z | z 0 ∈ T} u a where
  cd := hu.cd.mono fun h _ hi z hz => ((h hi).of_le (by decide)).at hz
  jet _ hz := box_value (hu.jet1 ht) hz

end BoxInput

/-! ### Wiring -/

structure BoxSetting (k : ℕ) (T : Hy (Set ℝ)) (b : Hy Box)
    (base : Hy Setup) (s : HC Scene) (D : Doctrine) : Prop where
  mix : Mix .base b k base s
  time : Ev (Time base.span T)
  smooth : ContDiff ℝ ∞ D.C

namespace BoxSetting

variable [Wiring.API] (p : BoxSetting k T b base s D)
    (hu : BoxInput k T b u 1) (hv : BoxInput k T b v a) (hw : BoxInput k T b w c)
include p

omit [Wiring.API] in
theorem len : Ev (Span T) := p.time.mono fun h => h.len

include hu

theorem ready : CReady D b T s {z | z 0 ∈ T} u :=
  CReady.of_smooth p.smooth .full p.mix.envBase_safe (hu.touch p.len).j1.safeValues

theorem env : BoxSize k T b (D.env s u) 1 :=
  p.mix.env (p.ready hu) (hu.touch p.len) p.time

include hv

theorem denv : BoxSize k T b (D.denv s u v) a :=
  p.mix.denv (p.ready hu) (hu.touch p.len) (hv.touch p.len) p.time

include hw

theorem localC : BoxSize k T b (D.d2localC s u v w) (a*c) := by
  have he : BoxSize k T b s.envBase 1 :=
    p.mix.bounds.envBase.map (.of_forall fun _ h f hf =>
      Iso_mono (h f hf) (subset_univ _))
  exact BoxSize.second (f := D.C) (he.box_iso_prod (hu.jet1 p.len))
    (hv.jet1 p.len).inr
    (hw.jet1 p.len).inr p.mix.dim p.smooth

theorem contact : Contact .base b {z | z 0 ∈ T} (D.d2localC s u v w) (a*c) where
  cont := by
    filter_upwards [p.mix.shape, hu.cd, hv.cd, hw.cd] with i hs hu hv hw
    intro _ hi z hz
    have he := (hs hi).smooth.envBase.cd.continuous.continuousAt (x := z)
    have h := ((p.smooth.fderiv_right (show ∞ + 1 ≤ ∞ from le_rfl)).fderiv_right
      (show ∞ + 1 ≤ ∞ from le_rfl)).continuous
    exact (((h.continuousAt).comp (he.prodMk (((hu hi).j1 (k := 1)).at hz).continuousAt)).clm_apply
      (continuousAt_const.prodMk (((hv hi).j1 (k := 1)).at hz).continuousAt)).clm_apply
      (continuousAt_const.prodMk (((hw hi).j1 (k := 1)).at hz).continuousAt)
  value _ hz := box_value (p.localC hu hv hw) hz

theorem d2signals :
    D.d2signals s u v w ≲g[(level base.span T).box b] a*c := by
  have hc := p.mix.bounds.collect .full Contact.zero (p.contact hu hv hw)
  exact level_box_iff.mpr ⟨(slotsOn_ev.box b).zero, (level_box_iff.mp hc).2.1,
    (slotsOn_ev.box b).zero, (seqOn_ev.box b).zero⟩

theorem d2env : BoxSize k T b (D.d2env s u v w) (a*c) :=
  p.mix.bounds.act p.time (p.d2signals hu hv hw)

end BoxSetting

/-! ### Full operator -/

namespace Model

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {M : Model J E}
variable [Wiring.API] (p : BoxSetting k T b base s M.D)
include p

theorem state_box (hu : BoxInput k T b u 1) : BoxSize k T b (M.state s u) 1 :=
  (p.env hu).box_iso_prod ((hu.jet p.len).box_iso_clm M.proj)

theorem first_box (hu : BoxInput k T b u 1) (hv : BoxInput k T b v a) :
    BoxSize k T b (M.first s u v) a :=
  (p.denv hu hv).box_iso_prod ((hv.jet p.len).box_iso_clm M.proj)

theorem second_box (hu : BoxInput k T b u 1) (hv : BoxInput k T b v a)
    (hw : BoxInput k T b w c) :
    BoxSize k T b (M.second s u v w) (a*c) :=
  (p.d2env hu hv hw).box_iso_prod (Iso_evValid.box b).zero

theorem box [FiniteDimensional ℝ J] (hf : ContDiff ℝ ∞ M.f) :
    BoxBounds k T b s M.eval M.d M.d2 where
  value hu := (state_box p hu).comp p.mix.dim hf
  first hu hv := (state_box p hu).first (first_box p hu hv) p.mix.dim hf
  second hu hv hw := (Iso_evValid.box b).add
    ((state_box p hu).second (first_box p hu hv) (first_box p hu hw) p.mix.dim hf)
    ((state_box p hu).first (second_box p hu hv hw) p.mix.dim hf)

end Model

end Box

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor
