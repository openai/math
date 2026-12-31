module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQCharBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyLimit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Addressing incoming jets and constructing regularized solutions

Picard schemes suffice for equations using angular differences instead
of derivatives. This file prepares the iteration/compactness argument.
Included are some rules for
recovering incoming traces of transverse derivatives via the equations.

* `Edge` is the choice of planar derivative and hence incoming
  edge. `Edge.trace`: bounds for jets at this edge by
  data jets and bounds for transverse derivatives of previous jets;
  these previous jets count one fewer planar derivative.
  Uses `dom_linear_diff`, a commutator estimate for jets and pullback
  by a linear map. This also handles the angular shifts later.
* `Edge.forward` integrates from the edge.
* `Iteration`, `Scheme`: Picard on a compact convex characteristic
  region × compact convex auxiliary domain (quaternions, amplitude
  parameter). Sources depend on the field at finitely many auxiliary
  shifts staying in this domain. Use bounded sources, so iterates
  stay bounded. `Guard`: allow each derivative to cost
  `exp(L × (time+1))`. With L infinite, jets respect that upper
  bound by the differential inequality (and incoming trace estimate):
  the weight is so large that at the edge a loss of one order absorbs
  bounded factors; during propagation its derivative absorbs such
  factors. Thus by transfer some real L suffices too. A similar
  proof on values gives geometric decay of adjacent differences.
  Get the solution by compactness on the box.
* `Trial.Solution` is for angular-difference approximation.
  `Make` builds the homotopy family of candidate solutions (with
  cutoff, so the equation holds only when the bounds are good).
* `Trial.top`: any improvement of the low norm under bootstrap
  gives a solution to the approximation at full amplitude.
* `Active` will carry the hypotheses for energy estimates.
  `Fits` describes the sets of jets on which we use a particular
  estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance

open Set Filter
open scoped Topology

/-! ## Incoming traces -/

inductive Edge | first | second

abbrev Letters (ι : Type) := (Unit ⊕ Unit) ⊕ ι

def planar {ι : Type} : Letters ι → ℕ
  | .inl _ => 1
  | .inr _ => 0

def planes {ι : Type} (w : List (Letters ι)) := (w.map planar).sum

lemma planes_append {ι : Type} (w u : List (Letters ι)) :
    planes (w++u) = planes w + planes u := by simp [planes]

lemma planes_snoc {ι : Type} (w : List (Letters ι)) (i) :
    planes (w ++ [i]) = planes w + planar i := by simp [planes]

namespace Edge

variable {G ι : Type}

def idx : Edge → Letters ι
  | first => .inl (.inl ())
  | second => .inl (.inr ())

lemma planar_idx (e : Edge) : planar (ι := ι) e.idx = 1 := by cases e <;> rfl

def here : Edge → Plane → ℝ
  | first, z => z.1
  | second, z => z.2

def there : Edge → Plane → ℝ
  | first, z => z.2
  | second, z => z.1

def start (e : Edge) (D : Zone) (z : Plane) := D.start (e.there z)

def set : Edge → (Plane × G) → ℝ → Plane × G
  | first, x, t => ((t, x.1.2), x.2)
  | second, x, t => ((x.1.1, t), x.2)

def project (e : Edge) (D : Zone) (x : Plane × G) : Plane × G :=
  e.set x (e.start D x.1)

@[simp] lemma set_here (e : Edge) (x : Plane × G) : e.set x (e.here x.1) = x := by cases e <;> rfl

@[simp] lemma set_set (e : Edge) (x : Plane × G) (s t) :
    e.set (e.set x s) t = e.set x t := by cases e <;> rfl

variable {D : Zone} {z : Plane} {x : Plane × G}

@[simp] lemma here_set (e : Edge) (x : Plane × G) (t) :
    e.here (e.set x t).1 = t := by cases e <;> rfl

@[simp] lemma snd_set (e : Edge) (x : Plane × G) (t) :
    (e.set x t).2 = x.2 := by cases e <;> rfl

@[simp] lemma start_set (e : Edge) (x : Plane × G) (t) :
    e.start D (e.set x t).1 = e.start D x.1 := by cases e <;> rfl

@[simp] lemma project_set (e : Edge) (x : Plane × G) (t) :
    e.project D (e.set x t) = e.project D x := by simp [project]

lemma here_project (e : Edge) (x : Plane × G) :
    e.here (e.project D x).1 = e.start D (e.project D x).1 := by simp [project]

lemma project_self (e : Edge) (hx : e.here x.1 = e.start D x.1) :
    e.project D x = x := by simp [project, ← hx]

lemma start_le (e : Edge) (hz : z ∈ D.set) : e.start D z ≤ e.here z := by
  cases e
  · exact hz.1.1
  · exact hz.2.1

lemma set_mem (e : Edge) (hx : x.1 ∈ D.set)
    {t} (ht : t ∈ Icc (e.start D x.1) (e.here x.1)) :
    (e.set x t).1 ∈ D.set := by
  cases e
  · exact Zone.slice_q.mpr ⟨Zone.q_range hx, ht.1, ht.2.trans hx.1.2⟩
  · exact Zone.slice_p.mpr ⟨Zone.p_range hx, ht.1, ht.2.trans hx.2.2⟩

lemma project_mem (e : Edge) (hx : x.1 ∈ D.set) :
    (e.project D x).1 ∈ D.set :=
  e.set_mem hx (left_mem_Icc.mpr (e.start_le hx))

def len (e : Edge) (D : Zone) (z : Plane) := e.here z - e.start D z

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes G ι]

@[fun_prop] lemma smooth_here (e : Edge) {k} : ContDiff ℝ k e.here := by
  cases e <;> unfold here <;> fun_prop

@[fun_prop] lemma smooth_start (e : Edge) (D : Zone) {k} : ContDiff ℝ k (e.start D) := by
  cases e <;> unfold start there <;> fun_prop

@[fun_prop] lemma smooth_set (e : Edge) {k} :
    ContDiff ℝ k (fun x : (Plane × G) × ℝ => e.set x.1 x.2) := by
  cases e <;> unfold set <;> fun_prop

@[fun_prop] lemma smooth_project (e : Edge) (D : Zone) {k} :
    ContDiff ℝ k (e.project D : Plane × G → _) := by unfold project; fun_prop

lemma hd_set (e : Edge) (x : Plane × G) (t) :
    HasDerivAt (e.set x) (axis _ e.idx) t := by
  cases e
  · exact (hasDerivAt_pair_left t x.1.2).prodMk (hasDerivAt_const t x.2)
  · exact (hasDerivAt_pair_right x.1.1 t).prodMk (hasDerivAt_const t x.2)

lemma project_eq (e : Edge) (D : Zone) (x : Plane × G) :
    e.project D x = x - e.len D x.1 • axis _ e.idx := by
  cases e
  · change ((_, _), _) = x - _ • (((1 : ℝ), (0 : ℝ)), (0 : G))
    simp [len, here, Prod.ext_iff]
  · change ((_, _), _) = x - _ • (((0 : ℝ), (1 : ℝ)), (0 : G))
    simp [len, here, Prod.ext_iff]

def projectCLM (e : Edge) (D : Zone) : Plane × G →L[ℝ] Plane × G where
  toFun := e.project D
  cont := (e.smooth_project (k := 0) D).continuous
  map_add' x y := by
    cases ht : D.tri <;> cases e <;> simp [project, set, start, there, Zone.start, ht, add_comm]
  map_smul' t x := by
    cases e <;> simp [project, set, start, there, Zone.start]

end Edge

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pds_cmul (w : List ι) {f : E → F} {x : E} (c : ℝ)
    (hf : CAt w.length f x) :
    pds w (fun y => c • f y) x = c • pds w f x :=
  pds_clm (c • ContinuousLinearMap.id ℝ F) w hf

lemma pds_fst {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : List ι) {x : E} {f : E → F × H} (hf : CAt w.length f x) :
    pds w (fun y => (f y).1) x = (pds w f x).1 :=
  pds_clm (ContinuousLinearMap.fst ..) w hf

lemma pds_snd {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : List ι) {x : E} {f : E → F × H} (hf : CAt w.length f x) :
    pds w (fun y => (f y).2) x = (pds w f x).2 :=
  pds_clm (ContinuousLinearMap.snd ..) w hf

lemma pds_pd (w : List ι) (i) {f : E → F} {x : E} (hf : CAt (w.length+1) f x) :
    pds w (pd i f) x = pd i (pds w f) x := by
  rw [← pds_snoc, pds_perm List.perm_append_comm (by simpa using hf)]; rfl

variable [Fintype ι]

def correction (T : E →L[ℝ] E) (i j : ι) :=
  Axes.coord j (T (axis _ i) - axis _ i)

lemma through_linear (T : E →L[ℝ] E) (i : ι) (w : List ι)
    {f : E → F} {x : E} (hf : CAt (w ++ [i]).length f (T x)) :
    pds (w ++ [i]) (f ∘ T) x =
      pds w (pd i f ∘ T) x + ∑ j, correction T i j • pds w (pd j f ∘ T) x := by
  rw [pds_snoc]
  have ev : pd i (f ∘ T) =ᶠ[𝓝 x]
      (fun y => (pd i f ∘ T) y + ∑ j, correction T i j • (pd j f ∘ T) y) := by
    filter_upwards [T.continuous.continuousAt.eventually hf.ev_nat] with y hy
    rw [pd_of i ((hy.diff (by simp)).hasFDerivAt.comp y T.hasFDerivAt),
      ContinuousLinearMap.comp_apply]
    simp only [Function.comp_apply, pd, correction, ← map_smul, ← map_sum, Axes.expansion]
    rw [map_sub]
    abel
  have hpd (j : ι) : CAt w.length (pd j f ∘ T) x :=
    (hf.pd j (by simp)).comp x T.contDiff.contDiffAt
  have hm (j : ι) : CAt w.length (fun y => correction T i j • (pd j f ∘ T) y) x :=
    (CAt.const _).smul (hpd j)
  rw [pds_congr w ev, pds_add w (hpd i) (ContDiffAt.sum fun j _ => hm j),
    pds_sum w (fun j _ => hm j)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => pds_cmul w _ (hpd j))

end

section
open scoped VDom
variable {F G ι : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes G ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Commutator estimate for pullback by T, which should be identity
plus a small correction (`O(σ)`). The correction preserves the distinction
between planar and other letters, and takes values in directions marked by
`keep`; so it suffices to bound the field derivatives with outermost
letter marked. -/
lemma dom_linear_diff (T : ℋ (Plane × G →L[ℝ] Plane × G))
    (keep : Letters ι → Prop)
    {σ : ℋ ℝ} (hσ : σ ≪₀ 1)
    (hc : ∀ i j, correction T i j ≪₀ σ ∧
      ((planar j = planar i ∧ keep j) ∨ Ev (correction T i j = 0)))
    (w : List (Letters ι)) {f : ℋ (Plane × G → F)} {x : ℋ (Plane × G)}
    {a : ℋ ℝ}
    (hf : Ev (CAt w.length f (T x)))
    (hs : ∀ j, keep j → ∀ u : List (Letters ι), u.length + 1 = w.length →
      planes u + planar j = planes w → pd j (pds u f) (T x) ≪₀ a) :
    pds w (f ∘ T) x - pds w f (T x) ≪₀ σ * a := by
  induction w using List.reverseRecOn generalizing f with
  | nil =>
    simp only [pds_nil, Function.comp_apply, sub_self]
    dominance only
  | append_singleton w i ih =>
    have hd (j : Letters ι) (hj : planar j = planar i) :
        pds w (pd j f ∘ T) x - pds w (pd j f) (T x) ≪₀ σ * a := by
      apply ih (hf.mono fun h => h.pd j (by simp))
      intro k hk u hl hp
      simpa only [pds_snoc] using hs k hk (u ++ [j]) (by simp [hl])
        (by rw [planes_snoc, planes_snoc, add_right_comm, hj, hp])
    have sd : ∑ j, correction T i j • pds w (pd j f ∘ T) x ≪₀ σ * a := by
      apply Gauge.Dom.sum
      intro j _
      rcases hc i j with ⟨hdc, ⟨hj, hk⟩ | hz⟩
      · apply hdc.smul
        have h : pds w (pd j f) (T x) ≪₀ a :=
          (hs j hk w (by simp) (by simp [planes_snoc, hj])).congr
            (hf.mono fun h => (pds_pd w j (by simpa using h)).symm)
        vdom [h, hd j hj, hσ]
      · exact Gauge.Dom.zero.congr (hz.mono fun hz => by rw [hz, zero_smul])
    exact ((hd i rfl).add sd).congr (hf.mono fun h => by
      rw [through_linear _ _ _ h, pds_snoc]
      abel)

namespace Edge

omit [Fintype ι] in
lemma correction_project (e : Edge) (D : Zone) (i j : Letters ι)
    (h : ¬ (planar j = planar i ∧ j = e.idx)) :
    correction (e.projectCLM D : Plane × G →L[ℝ] _) i j = 0 := by
  change Axes.coord j (e.project D (axis (Plane × G) i) - _) = 0
  rw [project_eq, sub_right_comm, sub_self, zero_sub, map_neg, map_smul]
  by_cases hj : j = e.idx
  · subst j
    cases i with
    | inl => exact (h ⟨e.planar_idx, rfl⟩).elim
    | inr =>
      have : e.len D 0 = 0 := by cases e <;> simp [len, here, start, there, Zone.start]
      change -(e.len D 0 • _) = 0
      simp [this]
  · unfold axis
    rw [Axes.ne hj, smul_zero, neg_zero]

/-- Recover an arbitrary jet at the incoming edge from the data g
and preceding commuted evolution RHSs. Data equality is imposed
after projection onto the edge, on a set with interior accumulating
at x. The projection handles tangential derivatives also on the
slanted edge. -/
lemma trace (e : Edge) {D : ℋ Zone} {x : ℋ (Plane × G)}
    (hx : Ev (e.here x.1 = e.start D x.1))
    (w : List (Letters ι)) {f g : ℋ (Plane × G → F)} {a : ℋ ℝ}
    (hf : Ev (CAt w.length f x))
    (hg : OB w.length g x a)
    (he : Ev (∃ s, x ∈ closure (interior s) ∧ ∀ y ∈ s,
      f (e.project D y) = g (e.project D y)))
    (hr : ∀ u : List (Letters ι), u.length + 1 = w.length → planes u + 1 = planes w →
      pd e.idx (pds u f) x ≪₀ a) :
    pds w f x ≪₀ a := by
  let T : ℋ (Plane × G →L[ℝ] Plane × G) := e.projectCLM D
  have heq : Ev (T x = x) := hx.mono (e.project_self ·)
  have hc (i j) : correction T i j ≪₀ 1 := by
    -- Matrix depends only on D.tri, eventually fixed.
    obtain ⟨b, -, hb⟩ := Ev.exists_mem_const finite_univ (x := D.tri) (Ev.all (mem_univ _))
    exact (Gauge.Dom.const _).congr (hb.mono fun h => congrArg (fun b =>
      correction (e.projectCLM (G := G) ⟨b, 0, 0⟩) i j) h.symm)
  let v : ℋ (Plane × G → F) := fun y => f y - g y
  have hv : Ev (CAt w.length v (T x)) := by
    evt [heq, hf, hg.uc.ev_nat] with hx hf hg
    rw [hx]; exact hf.sub hg
  -- Commutator controls even the full w jet: v ∘ T has zero jets at x.
  have dh : pds w (v ∘ T) x - pds w v (T x) ≪₀ 1*a := by
    apply dom_linear_diff T (· = e.idx) (Gauge.Dom.const _)
      (fun i j => ⟨hc i j, or_iff_not_imp_left.mpr fun h =>
        Ev.all (e.correction_project D i j h)⟩) w hv
    rintro j rfl u hl hp
    rw [e.planar_idx] at hp
    apply ((hr u hl hp).sub (hg.bound_one (e.idx :: u) (by simp [hl]))).congr
    evt [heq, hf, hg.uc.ev_nat] with hx hf hg
    rw [hx]
    rw [← hl] at hf hg
    exact (pds_sub (e.idx :: u) hf hg).symm
  simp only [one_mul] at dh
  apply ((hg.bound_one w le_rfl).sub dh).congr
  evt [he, hv, heq, hf, hg.uc.ev_nat] with he hv hx hf hg
  obtain ⟨s, hs, he⟩ := he
  rw [pds_eq_boundary hs (g := fun _ => 0) ?_ _ (hv.comp x T.contDiff.contDiffAt)
      (CAt.const _), pds_zero, hx, pds_sub w hf hg]
  · abel
  · filter_upwards [self_mem_nhdsWithin] with y hy using sub_eq_zero.mpr (he y hy)

end Edge
end

/-! ## Integral operator and estimates -/

namespace Edge

variable {F G ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def forward (e : Edge) (D : Zone) (a f : Plane × G → F) (x : Plane × G) :=
  a (e.project D x) + ∫ t in e.start D x.1..e.here x.1, f (e.set x t)

variable {a f : Plane × G → F} {k : ℕ∞}

lemma forward_start (e : Edge) (D : Zone) {x : Plane × G}
    (hx : e.here x.1 = e.start D x.1) :
    e.forward D a f x = a x := by simp [forward, hx, e.project_self hx]

lemma forward_zero (e : Edge) (D : Zone)
    {x : Plane × G} (h : ∀ y : Plane × G, y.2 = x.2 → a y = 0 ∧ f y = 0) :
    e.forward D a f x = 0 := by
  have hf (t) := (h _ (e.snd_set x t)).2
  simp [forward, (h (e.project D x) (by simp [project])).1, hf]

variable [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma dom_forward (e : Edge) (D : Zone)
    {u : ℋ (Plane × G → F)} {C : ℝ}
    (ha : Continuous a) (hu : Ev (∀ y, ‖u y‖ ≤ C))
    {s : Set (Plane × G)} (hs : IsCompact s) {x : ℋ (Plane × G)} (hx : Ev (x ∈ s)) :
    e.forward D a u x ≪₀ 1 := by
  let normer := fun y : Plane × G =>
    ‖a (e.project D y)‖ + C * |e.here y.1 - e.start D y.1|
  have hn : Continuous normer :=
    (ha.comp (e.smooth_project D (k := 0)).continuous).norm.add <|
      continuous_const.mul <|
        (((e.smooth_here (k := 0)).continuous.sub
          (e.smooth_start D (k := 0)).continuous).comp continuous_fst).abs
  refine Gauge.Dom.trans (Gauge.Dom.of_le ?_) (compact_dom hs hx hn.continuousOn)
  evt [hu]
  exact (norm_add_le ..).trans ((add_le_add le_rfl <|
    intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hu _)).trans <|
      le_abs_self _)

variable [CompleteSpace F]

lemma smooth_forward (e : Edge) (D : Zone)
    (ha : ContDiff ℝ k a) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (e.forward D a f) := by
  apply ContDiff.add (ha.comp (e.smooth_project D))
  exact contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_intervalIntegral'
    ((e.smooth_start D).comp contDiff_fst).contDiffAt
    (e.smooth_here.comp contDiff_fst).contDiffAt
    (fun _ _ => (hf.comp e.smooth_set).contDiffAt)

variable [Axes G ι]

lemma pd_forward (e : Edge) (D : Zone)
    (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f) :
    pd e.idx (e.forward D a f) = f := by
  funext x
  let t := e.here x.1
  have h : ContDiff ℝ 1 (e.forward D a f) := e.smooth_forward (k := 1) D ha hf
  have h1 := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (e.hd_set x t)
  have hc : Continuous (fun r => f (e.set x r)) :=
    hf.continuous.comp (continuous_iff_continuousAt.mpr fun r => (e.hd_set x r).continuousAt)
  have h2 := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (e.start D x.1) t) (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
  simp only [Function.comp_def, forward, project_set, start_set, here_set, set_set] at h1
  have h3 := h1.unique (h2.const_add _)
  simpa [t, pd] using h3

end Edge

namespace Iteration

def cost (L : ℝ) (z : Plane) := Real.exp (L * (1 + (z.1 + z.2)))

@[fun_prop] lemma continuous_cost (L : ℝ) : Continuous (cost L) := by
  unfold cost; fun_prop

lemma cost_pos (L : ℝ) (z) : 0 < cost L z := Real.exp_pos _

variable {G : Type}

lemma hd_cost (e : Edge) (L : ℝ) (x : Plane × G) (t) :
    HasDerivAt (fun t => cost L (e.set x t).1) (cost L (e.set x t).1 * L) t := by
  have h : HasDerivAt (fun t => (e.set x t).1.1 + (e.set x t).1.2) 1 t := by
    cases e
    · exact (hasDerivAt_id t).add_const x.1.2
    · exact (hasDerivAt_id t).const_add x.1.1
  unfold cost
  simpa only [mul_one] using ((h.const_add 1).const_mul L).exp

variable {F ι : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes G ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Zone}

lemma le_cost {z : Plane} (hz : z ∈ D.set) {L : ℝ} (hL : 0 ≤ L) :
    L ≤ cost L z :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ (1 : ℝ))).trans
    ((Real.add_one_le_exp L).trans (Real.exp_le_exp.mpr <|
      le_mul_of_one_le_right hL (le_add_of_nonneg_right (Zone.sum_nonneg hz))))

lemma compare (e : Edge) {s : Set G} {f : Plane × G → F} (hf : Differentiable ℝ f)
    {L r : ℝ} {n : ℕ} (hn : 0 < n)
    (ht : ∀ x ∈ D.set ×ˢ s, e.here x.1 = e.start D x.1 →
      ‖f x‖ ≤ r * cost L x.1 ^ n)
    (hd : ∀ x ∈ D.set ×ˢ s, ‖pd e.idx f x‖ ≤
      (n * L) * (r * cost L x.1 ^ n)) :
    ∀ x ∈ D.set ×ˢ s, ‖f x‖ ≤ r * cost L x.1 ^ n := by
  intro x hx
  let z := e.set x
  let a := e.start D x.1
  let b := e.here x.1
  have hab : a ≤ b := e.start_le hx.1
  have hz (t) (h : t ∈ Icc a b) : z t ∈ D.set ×ˢ s :=
    ⟨e.set_mem hx.1 h, by simpa [z] using hx.2⟩
  have hv (t) : HasDerivAt (fun t => f (z t)) (pd e.idx f (z t)) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t (e.hd_set x t)
  have hw (t) : HasDerivAt (fun t => r * cost L (z t).1 ^ n)
      ((n * L) * (r * cost L (z t).1 ^ n)) t := by
    refine (((hd_cost e L x t).pow n).const_mul r).congr_deriv ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [pow_succ, Nat.succ_sub_one, z]
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hv t).continuousAt.continuousWithinAt)
    (fun t _ => (hv t).hasDerivWithinAt)
    (ht _ (hz _ (left_mem_Icc.mpr hab)) (by simp [z, a]))
    hw
    (fun t h => hd _ (hz _ ⟨h.1, h.2.le⟩))
    (right_mem_Icc.mpr hab)
  simpa [b, z] using h

variable {L : ℋ ℝ} {s : Set G}

/-- Comparison at infinite rate L replaces big-O on the right-hand side
by an actual bound for the solution. -/
lemma force (e : Edge) {f : ℋ (Plane × G → F)}
    (hf : Ev (Differentiable ℝ f))
    (hL : Ev (1 ≤ L)) (hbig : ¬ L ≪₀ 1)
    {n : ℕ} (hn : 0 < n) {r : ℋ ℝ} (hr : Ev (0 ≤ r))
    (ht : ∀ x : ℋ (Plane × G), Ev (x ∈ D.set ×ˢ s) →
      Ev (e.here x.1 = e.start D x.1) → f x ≪₀ r * cost L x.1 ^ (n-1))
    (hd : ∀ x : ℋ (Plane × G), Ev (x ∈ D.set ×ˢ s) →
      pd e.idx f x ≪₀ r * cost L x.1 ^ n) :
    Ev (∀ x ∈ D.set ×ˢ s, ‖f x‖ ≤ r * cost L x.1 ^ n) := by
  have hinit : Ev (∀ x ∈ D.set ×ˢ s, e.here x.1 = e.start D x.1 →
      ‖f x‖ ≤ r * cost L x.1 ^ n) := by
    refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun he => ?_
    evt [hx, hL, hr, (ht x hx he).factor_big hbig] with hx hL hr h
    have hl := zero_le_one.trans hL
    have hp := cost_pos L x.1
    calc
      _ ≤ L * (r * cost L x.1 ^ (n-1)) := by
        rwa [abs_of_nonneg hl, abs_of_nonneg (by positivity)] at h
      _ ≤ cost L x.1 * (r * cost L x.1 ^ (n-1)) :=
        mul_le_mul_of_nonneg_right (le_cost hx.1 hl) (by positivity)
      _ = _ := by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
  have hder : Ev (∀ x ∈ D.set ×ˢ s,
      ‖pd e.idx f x‖ ≤ (n * L) * (r * cost L x.1 ^ n)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    evt [hL, hr, (hd x hx).factor_big hbig] with hL hr h
    have hl := zero_le_one.trans hL
    have hp := cost_pos L x.1
    rw [abs_of_nonneg hl, abs_of_nonneg (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hl (by exact_mod_cast hn)) (by positivity))
  evt [hf, hinit, hder]
  exact compare e hf hn hinit hder

/-- Derivative guard for Picard iteration (no restriction on values). -/
def Guard (D : Zone) (s : Set G) (L : ℝ) (k : ℕ) (f : Plane × G → F) : Prop :=
  ∀ w : List (Letters ι), w.length ≤ k → 0 < w.length →
    ∀ x ∈ D.set ×ˢ s, ‖pds w f x‖ ≤ cost L x.1 ^ w.length

variable {k : ℕ}

lemma sym_guard {f : ℋ (Plane × G → F)} (hg : Ev (Guard D s L k f))
    {x : ℋ (Plane × G)} (hx : Ev (x ∈ D.set ×ˢ s))
    (hf : Ev (CAt k f x)) (hv : f x ≪₀ 1) :
    ordinary.Sym k f x (fun _ => cost L x.1) 1 := by
  refine Gauge.Sym.of_iso_cost (UCAt.of_ev hf) (fun w hw _ => ?_)
  simp only [one_mul]
  by_cases hw0 : w.length = 0
  · simpa [List.length_eq_zero_iff.mp hw0] using hv
  · apply Gauge.Dom.of_le
    evt [hx, hg]
    exact (hg w (by exact_mod_cast hw) (Nat.pos_of_ne_zero hw0) _ hx).trans (le_abs_self _)

lemma guard_forward [Fintype ι] [CompleteSpace F]
    (hs : IsCompact s) (hL : Ev (1 ≤ L)) (hbig : ¬ L ≪₀ 1)
    (e : Edge) {a : Plane × G → F} (ha : ContDiff ℝ (k+1) a)
    {f : ℋ (Plane × G → F)} (hf : Ev (ContDiff ℝ (k+1) f))
    (hm : ∀ x : ℋ (Plane × G), Ev (x ∈ D.set ×ˢ s) →
      ordinary.Sym k f x (fun _ => cost L x.1) 1) :
    Ev (Guard D s L k (e.forward D a f)) := by
  apply Ev.forall_words
  intro w hw
  refine Ev.imp_iff.mpr (fun hw0 => ?_)
  have hw0 := Ev.const_iff.mp hw0
  let u : ℋ (Plane × G → F) := e.forward D a f
  have hu : Ev ((∀ x, CAt (k+1) u x) ∧ pd e.idx u = f) := by
    evt [hf]
    have h : ContDiff ℝ (k+1) u := e.smooth_forward (k := k+1) D ha hf
    exact ⟨fun _ => h.contDiffAt, e.pd_forward D (ha.of_le (by simp)) (hf.of_le (by simp))⟩
  have diff : Ev (Differentiable ℝ (pds w u)) :=
    hu.mono fun h x => ((h.1 x).pds w (by rw [add_comm]; gcongr)).diff1
  have hd (v : List _) (hv : v.length ≤ k) (x : ℋ (Plane × G)) (hx : Ev (x ∈ D.set ×ˢ s)) :
      pd e.idx (pds v u) x ≪₀ 1 * cost L x.1 ^ v.length := by
    apply ((hm x hx).bound_iso v (by exact_mod_cast hv)).congr
    evt [hu]
    rw [← hu.2]
    exact pds_pd v _ ((hu.1 x).lower (by gcongr))
  suffices Ev (∀ x ∈ D.set ×ˢ s, ‖pds w u x‖ ≤ 1 * cost L x.1 ^ w.length) by
    simpa only [one_mul] using this
  apply force e diff hL hbig hw0 (Ev.all zero_le_one)
  · intro x hx he
    refine e.trace he w (g := a)
      (hu.mono fun h => (h.1 x).lower ((Nat.cast_le.mpr hw).trans le_self_add)) ?_ ?_ ?_
    · apply (ob_compact (D.compact.prod hs) hx (fun _ _ =>
        (ha.of_le (by exact_mod_cast Nat.le_succ_of_le hw)).contDiffAt)).mono
      apply Gauge.Dom.of_le
      evt [hx, hL]
      rw [one_mul, norm_one]
      exact (one_le_pow₀ (hL.trans (le_cost hx.1 (zero_le_one.trans hL)))).trans (le_abs_self _)
    · exact Ev.all ⟨univ, by simp, fun y _ => e.forward_start D (e.here_project y)⟩
    · intro v hl _
      rw [show w.length-1 = v.length by omega]
      exact hd v (by omega) x hx
  · exact hd w hw

include ι in
lemma diff_forward [CompleteSpace F]
    (hL : Ev (1 ≤ L)) (hbig : ¬ L ≪₀ 1)
    (e : Edge) {a : Plane × G → F} (ha : ContDiff ℝ 1 a)
    {f g : ℋ (Plane × G → F)} (hf : Ev (ContDiff ℝ 1 f)) (hg : Ev (ContDiff ℝ 1 g))
    {r : ℋ ℝ} (hr : Ev (0 ≤ r))
    (hm : ∀ x : ℋ (Plane × G), Ev (x ∈ D.set ×ˢ s) →
      f x - g x ≪₀ r * cost L x.1) :
    Ev (∀ x ∈ D.set ×ˢ s, ‖e.forward D a f x - e.forward D a g x‖ ≤ r * cost L x.1) := by
  let u : ℋ (Plane × G → F) := fun x => e.forward D a f x - e.forward D a g x
  have both : Ev (Differentiable ℝ u ∧ ∀ x, pd e.idx u x = f x - g x) := by
    evt [hf, hg]
    have df := (e.smooth_forward (k := 1) D ha hf).differentiable (by simp)
    have dg := (e.smooth_forward (k := 1) D ha hg).differentiable (by simp)
    refine ⟨df.sub dg, fun x => ?_⟩
    rw [show pd e.idx u x = _ from pd_sub e.idx (df x) (dg x),
      e.pd_forward D ha hf, e.pd_forward D ha hg]
  suffices Ev (∀ x ∈ D.set ×ˢ s, ‖u x‖ ≤ r * cost L x.1 ^ 1) by
    simpa only [pow_one] using this
  apply force e (both.mono fun b => b.1) hL hbig Nat.one_pos hr
  · intro x _ he
    refine Gauge.Dom.zero.congr ?_
    evt [he]
    simp only [u, e.forward_start D he, sub_self]
  · intro x hx
    simp only [pow_one]
    exact (hm x hx).congr (both.mono fun b => (b.2 _).symm)

end Iteration

/-! ## The Picard scheme -/

/-- Picard iteration in a zone with auxiliary compact variables.
The subset `pin` will be where the amplitude parameter is zero;
the data and forcing there allow exact zero solution. -/
structure Scheme (G ι κ τ : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Fintype ι] [Fintype κ] [Fintype τ] (k : ℕ) where
  d : Zone
  s : Set G
  pin : Set G
  compact : IsCompact s
  convex : Convex ℝ s
  spin : τ → G →L[ℝ] G
  maps (i : τ) : MapsTo (spin i) s s
  maps_pin (i : τ) : MapsTo (spin i) pin pin
  data : Plane × G → State ι κ
  rhs : (Plane × G) × (τ → State ι κ) → State ι κ
  reg_data : ContDiff ℝ (k+1) data
  reg_rhs : ContDiff ℝ (k+1) rhs
  bounded : ∃ C : ℝ, ∀ x, ‖rhs x‖ ≤ C
  preset (x : Plane × G) (hx : x.2 ∈ pin) : data x = 0 ∧ rhs (x, 0) = 0

namespace Scheme

open Iteration

variable {G ι κ τ α : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Fintype ι] [Fintype κ] [Fintype τ] {k : ℕ}
  (p : Scheme G ι κ τ k)

def box := p.d.set ×ˢ p.s

lemma compact_box : IsCompact p.box := p.d.compact.prod p.compact

def read (v : Plane × G → State ι κ) (x : Plane × G) :=
  (x, fun i => v (x.1, p.spin i x.2))

def want (v : Plane × G → State ι κ) (x : Plane × G) :=
  p.rhs (p.read v x)

open Edge

def step (v : Plane × G → State ι κ) (x : Plane × G) :=
  (Edge.first.forward p.d (fun y => (p.data y).1) (fun y => (p.want v y).1) x,
   Edge.second.forward p.d (fun y => (p.data y).2) (fun y => (p.want v y).2) x)

def run : ℕ → Plane × G → State ι κ
  | 0 => fun _ => 0
  | n+1 => p.step (run n)

lemma run_zero (n : ℕ) (x : Plane × G) (hx : x.2 ∈ p.pin) : p.run n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hy (y : Plane × G) (h : y.2 = x.2) :
        p.data y = 0 ∧ p.want (p.run n) y = 0 := by
      have hy : y.2 ∈ p.pin := by rwa [h]
      have he : p.read (p.run n) y = (y, 0) :=
        Prod.ext rfl (funext fun i => ih _ (p.maps_pin i hy))
      rw [want, he]
      exact p.preset y hy
    rw [run, step]
    exact Prod.ext
      (first.forward_zero _ (fun y h =>
        ⟨congrArg Prod.fst (hy y h).1, congrArg Prod.fst (hy y h).2⟩))
      (Edge.second.forward_zero _ (fun y h =>
        ⟨congrArg Prod.snd (hy y h).1, congrArg Prod.snd (hy y h).2⟩))

def Decay (L : ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ p.box, ‖p.run (n+1) x - p.run n x‖ ≤ (1/2)^n * cost L x.1

variable {x : ℋ (Plane × G)}

lemma dom_run (n : ℋ ℕ) (hx : Ev (x ∈ p.box)) : p.run n x ≪₀ 1 := by
  by_cases hz : Ev (n = 0)
  · exact Gauge.Dom.zero.congr (hz.mono fun h => by rw [h, run])
  have hn : Ev (n = n-1+1) := (Ev.not_iff.mpr hz).mono fun h => by omega
  obtain ⟨C, hC⟩ := p.bounded
  let u : ℋ (Plane × G → State ι κ) := p.want (p.run (n-1))
  have a : Ev (∀ y, ‖(u y).1‖ ≤ C) :=
    Ev.all fun y => (norm_fst_le _).trans (hC _)
  have b : Ev (∀ y, ‖(u y).2‖ ≤ C) :=
    Ev.all fun y => (norm_snd_le _).trans (hC _)
  have h : p.run (n-1+1) x ≪₀ 1 := by
    simp only [run, step]
    exact (Edge.first.dom_forward p.d p.reg_data.fst.continuous a p.compact_box hx).prodMk
      (Edge.second.dom_forward p.d p.reg_data.snd.continuous b p.compact_box hx)
  exact h.congr (hn.mono fun he => by rw [← he])

lemma dom_read (n : ℋ ℕ) (hx : Ev (x ∈ p.box)) : p.read (p.run n) x ≪₀ 1 :=
  (compact_dom p.compact_box hx continuousOn_id).prodMk
    (Gauge.Dom.pi fun i => p.dom_run n (hx.mono fun h => ⟨h.1, p.maps i h.2⟩))

lemma smooth_want {v : Plane × G → State ι κ} (hv : ContDiff ℝ (k+1) v) :
    ContDiff ℝ (k+1) (p.want v) :=
  p.reg_rhs.comp (show ContDiff ℝ (k+1) (p.read v) by unfold read; fun_prop)

lemma reg_data1 : ContDiff ℝ 1 p.data := p.reg_data.of_le (by simp)

lemma smooth_run (n : ℕ) : ContDiff ℝ (k+1) (p.run n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    exact (Edge.first.smooth_forward (k := k+1) p.d p.reg_data.fst
      (p.smooth_want ih).fst).prodMk
        (Edge.second.smooth_forward (k := k+1) p.d p.reg_data.snd (p.smooth_want ih).snd)

lemma smooth_want1 (n : ℕ) : ContDiff ℝ 1 (p.want (p.run n)) :=
  (p.smooth_want (p.smooth_run n)).of_le (by simp)

variable [Axes G α]

lemma pd_run (n : ℕ) (y : Plane × G) :
    ((pd Edge.first.idx (p.run (n+1)) y).1, (pd Edge.second.idx (p.run (n+1)) y).2)
      = p.want (p.run n) y := by
  have h : CAt 1 (p.run (n+1)) y := ((p.smooth_run _).of_le (by simp)).contDiffAt
  apply Prod.ext
  · exact (pds_fst [Edge.first.idx] h).symm.trans
      (congrFun (Edge.first.pd_forward p.d p.reg_data1.fst (p.smooth_want1 n).fst) y)
  · exact (pds_snd [Edge.second.idx] h).symm.trans
      (congrFun (Edge.second.pd_forward p.d p.reg_data1.snd (p.smooth_want1 n).snd) y)

variable {L : ℋ ℝ} {n : ℋ ℕ}
include α

lemma sym_run (hx : Ev (x ∈ p.box)) (hg : Ev (Guard p.d p.s L k (p.run n))) :
    ordinary.Sym k (p.run n) x (fun _ => cost L x.1) 1 :=
  sym_guard hg hx
    (Ev.all ((p.smooth_run n).of_le (by push_cast; exact le_self_add)).contDiffAt)
    (p.dom_run n hx)

variable [Fintype α] [FiniteDimensional ℝ G]

lemma sym_want (hL : Ev (1 ≤ L)) (hx : Ev (x ∈ p.box))
    (hg : Ev (Guard p.d p.s L k (p.run n))) :
    ordinary.Sym k (p.want (p.run n)) x (fun _ => cost L x.1) 1 := by
  have hr : ordinary.Sym k (p.read (p.run n)) x (fun _ => cost L x.1) 1 := by
    apply Gauge.Sym.prodMk
    · apply (ob_id k (compact_dom p.compact_box hx continuousOn_id)).cost
      intro i
      apply Gauge.Dom.of_le
      evt [hL, hx]
      rw [norm_one]
      exact (hL.trans (le_cost hx.1 (zero_le_one.trans hL))).trans (le_abs_self _)
    · apply Gauge.Sym.pi
      intro i
      let T := (ContinuousLinearMap.id ℝ Plane).prodMap (p.spin i)
      have hy : Ev (T x ∈ p.box) := hx.mono fun h => ⟨h.1, p.maps i h.2⟩
      exact (p.sym_run hy hg).comp (Gauge.Fits.of_linear T (fun a b => by
        change cost L x.1 * _ ≪₀ cost L x.1
        dominance only))
  obtain ⟨_, hs, hmem⟩ := hr.val.qcompact
  exact hr.smooth (fun _ _ =>
    (p.reg_rhs.of_le (by push_cast; exact le_self_add)).contDiffAt)
    (Gauge.Safe.of_compact hs hmem)

lemma guard_succ (hL : Ev (1 ≤ L)) (hbig : ¬ L ≪₀ 1)
    (hg : Ev (Guard p.d p.s L k (p.run n))) :
    Ev (Guard p.d p.s L k (p.run (n+1))) := by
  let f : ℋ (Plane × G → State ι κ) := p.want (p.run n)
  have hf : Ev (ContDiff ℝ (k+1) f) := Ev.all (p.smooth_want (p.smooth_run n))
  have ha := guard_forward p.compact hL hbig (D := p.d) Edge.first p.reg_data.fst
    (hf.mono fun h => h.fst) (fun _ hx => (p.sym_want hL hx hg).fst)
  have hb := guard_forward p.compact hL hbig (D := p.d) Edge.second p.reg_data.snd
    (hf.mono fun h => h.snd) (fun _ hx => (p.sym_want hL hx hg).snd)
  evt [ha, hb]
  intro w hw hw0 x hx
  have h : CAt w.length (p.run (n+1)) x :=
    ((p.smooth_run _).of_le (by exact_mod_cast (Nat.le_succ_of_le hw))).contDiffAt
  rw [Prod.norm_def, ← pds_fst w h, ← pds_snd w h, run]
  exact max_le (ha w hw hw0 x hx) (hb w hw hw0 x hx)

omit [Fintype α] in
lemma decay_succ (hL : Ev (1 ≤ L)) (hbig : ¬ L ≪₀ 1)
    (hg : Ev (p.Decay L n)) : Ev (p.Decay L (n+1)) := by
  let r : ℋ ℝ := (1/2)^(n+1)
  have hr : Ev (0 ≤ r) := by evt []; unfold r; positivity
  have hd (x : ℋ (Plane × G)) (hx : Ev (x ∈ p.box)) :
      p.want (p.run (n+1)) x - p.want (p.run n) x ≪₀ r * cost L x.1 := by
    apply dom_sub (p.reg_rhs.of_le (by simp)) (p.dom_read (n+1) hx) (p.dom_read n hx)
    refine ⟨2, ?_⟩
    evt [hx, hg]
    rw [read, read, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    refine max_le (by positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_))
    refine (hg (x.1, p.spin i x.2) ⟨hx.1, p.maps i hx.2⟩).trans ?_
    rw [show (1/2)^n = 2*r by unfold r; rw [pow_succ]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  have ha := diff_forward (D := p.d) hL hbig Edge.first p.reg_data1.fst
    (Ev.all (p.smooth_want1 (n+1)).fst)
    (Ev.all (p.smooth_want1 n).fst)
    hr (fun _ hx => (hd _ hx).qfst)
  have hb := diff_forward (D := p.d) hL hbig Edge.second p.reg_data1.snd
    (Ev.all (p.smooth_want1 (n+1)).snd)
    (Ev.all (p.smooth_want1 n).snd)
    hr (fun _ hx => (hd _ hx).qsnd)
  evt [ha, hb]
  intro x hx
  rw [Prod.norm_def]
  change max ‖(p.step (p.run (n+1)) x - p.step (p.run n) x).1‖ _ ≤ _
  exact max_le (ha x hx) (hb x hx)

lemma bounds : ∃ L, ∀ n, Guard p.d p.s L k (p.run n) ∧ p.Decay L n := by
  obtain ⟨M, hbig, hM⟩ := Gauge.Dom.exists_big ordinary
  let P := fun L n => Guard p.d p.s L k (p.run n) ∧ p.Decay L n
  have hs : Ev (∀ n, P M n → P M (n+1)) :=
    Ev.forall_imp.mpr fun _ h =>
      (p.guard_succ hM hbig (h.mono fun h => h.1)).and
        (p.decay_succ hM hbig (h.mono fun h => h.2))
  have hz : Ev (P M 0) := by
    apply Ev.and
    · evt []
      intro w _ _ x _
      rw [run, pds_zero, norm_zero]
      exact pow_nonneg (cost_pos ..).le _
    · unfold Decay
      refine Ev.forall_imp.mpr fun x hx => ?_
      have h := ((p.dom_run (0+1) hx).sub (p.dom_run 0 hx)).factor_big hbig
      evt [hM, h, hx]
      rw [abs_one, mul_one, abs_of_nonneg (zero_le_one.trans hM)] at h
      rw [pow_zero, one_mul]
      exact h.trans (le_cost hx.1 (zero_le_one.trans hM))
  apply Ev.const_iff.mp
  evt [hz, hs]
  exact ⟨M, Nat.rec (motive := P M) hz hs⟩

/-- With fixed L (`bounds`), take a limit of late iterates. The only reason
for the `Decay` argument above is to align adjacent limits on values. -/
lemma solve {m : ℕ} (hm : 1 ≤ m) (hk : m+1 ≤ k) :
    ∃ v, COn m v p.box ∧
    ∀ y ∈ p.box,
      ((pd Edge.first.idx v y).1, (pd Edge.second.idx v y).2) = p.want v y ∧
      (y.2 ∈ p.pin → v y = 0) ∧
      (y.1.1 = p.d.start y.1.2 → (v y).1 = (p.data y).1) ∧
      (y.1.2 = p.d.start y.1.1 → (v y).2 = (p.data y).2) := by
  obtain ⟨M, hM⟩ := p.bounds
  let f : ℋ (Plane × G → State ι κ) := p.run (Cur.n+1)
  have hf (x : ℋ (Plane × G)) (hx : Ev (x ∈ p.box)) (_ : x ≪₀ 1) :
      OB (m+1) f x 1 :=
    ((p.sym_run hx (Ev.all (hM (Cur.n+1)).1)).lower (by exact_mod_cast hk)).cost (fun _ =>
      compact_dom p.compact_box hx
        ((continuous_cost M).comp continuous_fst).continuousOn)
  obtain ⟨v, hv, hcv⟩ := jet_limit p.compact_box.isClosed (p.d.convex.prod p.convex) f hf
  have cv (y) (hy : y ∈ p.box) := hcv y (Ev.all hy) y cv_const
  have prev (y) (hy : y ∈ p.box) : Cv (p.run Cur.n y) (v y) := by
    have hc : Cv ((1/2)^Cur.n * cost M y.1) 0 := by
      have hd : Cv ((1/2 : ℝ)^Cur.n) 0 :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp follows_n
      simpa only [zero_mul] using hd.mul_const (cost M y.1)
    have hd : Cv (f y - p.run Cur.n y) 0 :=
      squeeze_zero_norm' (Ev.all ((hM Cur.n).2 y hy)) hc
    simpa using (cv y hy).val.sub hd
  refine ⟨v, hv, fun y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hread : Cv (p.read (p.run Cur.n) y) (p.read v y) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
        prev (y.1, p.spin i y.2) ⟨hy.1, p.maps i hy.2⟩)
    have want : Cv (p.want (p.run Cur.n) y) (p.want v y) :=
      hread.post p.reg_rhs.continuous.continuousAt
    have hd (e : Edge) : Cv (pd e.idx f y) (pd e.idx v y) :=
      (cv y hy).cv [e.idx] (by simpa using hm)
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hd Edge.first).fst_nhds.prodMk_nhds (hd Edge.second).snd_nhds) want ?_
    exact Ev.all (p.pd_run Cur.n y)
  · intro he
    exact tendsto_nhds_unique_of_eventuallyEq
      (cv y hy).val cv_const (Ev.all (p.run_zero _ y he))
  · intro he
    refine tendsto_nhds_unique_of_eventuallyEq (cv y hy).val.fst_nhds tendsto_const_nhds ?_
    exact Ev.all (Edge.first.forward_start (a := fun y => (p.data y).1)
      (f := fun y => (p.want (p.run Cur.n) y).1) p.d he)
  · intro he
    refine tendsto_nhds_unique_of_eventuallyEq (cv y hy).val.snd_nhds tendsto_const_nhds ?_
    exact Ev.all (Edge.second.forward_start (a := fun y => (p.data y).2)
      (f := fun y => (p.want (p.run Cur.n) y).2) p.d he)

end Scheme

/-! ## Centered-difference solutions with variable amplitude -/

private lemma cut {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {s : Set E} (hs : IsCompact s) {f : E → F} (hf : COn k f s) :
    ∃ g, ContDiff ℝ k g ∧ EqOn g f s ∧
      (∀ x, f x = 0 → g x = 0) ∧ ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  -- as in Wave.clip_cutoff
  have ho : IsOpen {x | CAt k f x} := isOpen_iff_mem_nhds.mpr fun _ h => CAt.ev_nat h
  obtain ⟨L, hL, hi, hfL⟩ := exists_compact_between hs ho fun _ hx => hf _ hx
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := k) hs.isClosed hi
  let g x := χ x • f x
  have hz (x) (hx : x ∉ L) : g x = 0 := by simp [g, h0 x hx]
  have hg : ContDiff ℝ (k : ℕ∞) g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ L
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hfL hx)
    · exact (CAt.const 0).congr
        (Filter.mem_of_superset (hL.isClosed.isOpen_compl.mem_nhds hx) fun _ h => hz _ h)
  refine ⟨g, by simpa using hg, ?_, fun x h => by simp [g, h], ?_⟩
  · intro x hx
    have : χ x = 1 := subset_of_mem_nhdsSet h1 hx
    simp [g, this]
  · have h : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hL
      (Function.support_subset_iff'.mpr hz)
    obtain ⟨C, hC⟩ := (h.isCompact_range hg.continuous).exists_bound_of_continuousOn
      continuousOn_id
    exact ⟨C, fun x => hC _ (mem_range_self x)⟩

open scoped Quaternion

def diffAng {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ) (i : Fin 3) (u : Shell → F) (x : Shell) :=
  (2*h)⁻¹ • (u (roll i h x) - u (roll i (-h) x))

def wide (s : Set Plane) : Set Shell := s ×ˢ {g | g ≠ 0}

lemma tube_wide (s : Set Plane) : tube s ⊆ wide s :=
  fun _ hx => ⟨hx.1, norm_ne_zero_iff.mp (by rw [hx.2]; exact one_ne_zero)⟩

lemma Zone.Thick.dense_wide {D : Zone} (h : D.Thick) :
    wide D.set ⊆ closure (interior (wide D.set)) := by
  rw [wide, interior_prod_eq, closure_prod_eq,
    (isOpen_ne_fun continuous_id' continuous_const).interior_eq]
  exact Set.prod_mono h.dense subset_closure

def Edge.face (e : Edge) (D : Zone) :=
  {x ∈ tube D.set | e.here x.1 = e.start D x.1}

lemma Edge.compact_face (e : Edge) (D : Zone) : IsCompact (e.face D) :=
  (D.compact.prod compact_sphere).inter_right
    (isClosed_eq ((e.smooth_here (k := 0)).continuous.comp continuous_fst)
      ((e.smooth_start D (k := 0)).continuous.comp continuous_fst))

/-- Regularized problem (angular centered differences of step h,
amplitude t), together with the field v to be tested as solution. -/
structure Trial (ι κ : Type) where
  D : Zone
  c : System ι κ
  a : Shell → Vec ι
  b : Shell → Vec κ
  h : ℝ
  t : ℝ
  v : Section ι κ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Trial

def medium (p : Trial ι κ) (x : Shell) := p.c (rad x, p.v x)

def jet (p : Trial ι κ) (x : Shell) (i) := diffAng p.h i p.v x

def rhs (p : Trial ι κ) (x : Shell) :=
  (p.medium x).rhs (p.jet x) - (1-p.t) • (p.c (rad x, 0)).src

structure Solution (k : ℕ) (p : Trial ι κ) : Prop where
  step : 0 < p.h ∧ p.h ≤ 1
  amp : p.t ∈ Icc (0 : ℝ) 1
  radial : Radial p.v
  reg : COn k p.v (wide p.D.set)
  eqn (x) (hx : x ∈ wide p.D.set) :
    ((du p.v x).1, (dy p.v x).2) = p.rhs x
  fst (x) (hx : x ∈ wide p.D.set) (he : x.1.1 = p.D.start x.1.2) :
    (p.v x).1 = p.t • p.a (rad x)
  snd (x) (hx : x ∈ wide p.D.set) (he : x.1.2 = p.D.start x.1.1) :
    (p.v x).2 = p.t • p.b (rad x)

end Trial

namespace Make
open Extensions

abbrev G := ℍ[ℝ] × ℝ
abbrev E := Plane × G

def here (t : ℝ) (x : Shell) : E := (x.1, x.2, t)
def there (y : E) : Shell := (y.1, y.2.1)

def s : Set G := Metric.closedBall 0 1 ×ˢ Icc 0 1

def pin : Set G := {g | g.2 = 0}

def active (D : Zone) : Set E := D.set ×ˢ (sphere ×ˢ Icc 0 1)

lemma compact_active (D : Zone) : IsCompact (active D) :=
  D.compact.prod (compact_sphere.prod isCompact_Icc)

abbrev Key := Option (Fin 3 × Bool)

def spin (h : ℝ) (j : Key) : G →L[ℝ] G := match j with
  | none => ContinuousLinearMap.id ℝ G
  | some (i, b) =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
      (turn i (if b then h else -h))).prodMap (ContinuousLinearMap.id ℝ ℝ)

@[simp] lemma spin_none (h : ℝ) (g) : spin h none g = g := rfl

lemma spin_some (h : ℝ) (i : Fin 3) (b : Bool) (g) :
    spin h (some (i, b)) g = (g.1 * turn i (if b then h else -h), g.2) := rfl

variable {D : Zone} {h : ℝ}

abbrev Stencil (ι κ : Type) := Key → State ι κ

def slopes (h : ℝ) (u : Stencil ι κ) (i : Fin 3) :=
  (2*h)⁻¹ • (u (some (i, true)) - u (some (i, false)))

@[fun_prop] lemma smooth_slopes (h : ℝ) {k} :
    ContDiff ℝ k (slopes (ι := ι) (κ := κ) h) := by unfold slopes; fun_prop

def raw (h : ℝ) (c : System ι κ) (w : E × Stencil ι κ) :=
  (c (there w.1, w.2 none)).rhs (slopes h w.2) -
    (1-w.1.2.2) • (c (there w.1, 0)).src

lemma raw_zero (c : System ι κ) {y : E} (hy : y.2 ∈ pin) :
    raw h c (y, 0) = 0 := by
  change y.2.2 = 0 at hy
  have hs : slopes (ι := ι) (κ := κ) h 0 = 0 := funext (by simp [slopes])
  have hr (p : Coeff ι κ) : p.rhs 0 = p.src := by simp [Coeff.rhs]
  simp [raw, hy, hs, hr]

variable {c : System ι κ} {k : ℕ} {r : ℝ}
  {a : Shell → Vec ι} {b : Shell → Vec κ}

lemma reg_raw (hr : 0 ≤ r)
    (hc : COn k c (tube D.set ×ˢ Metric.closedBall 0 r)) :
    COn k (raw h c) (active D ×ˢ Metric.closedBall 0 r) := by
  intro w hw
  have hx : there w.1 ∈ tube D.set := ⟨hw.1.1, hw.1.2.1⟩
  have h1 : CAt k c (there w.1, w.2 none) :=
    hc _ ⟨hx, mem_closedBall_zero_iff.mpr
      ((norm_le_pi_norm w.2 none).trans (mem_closedBall_zero_iff.mp hw.2))⟩
  have h2 : CAt k c (there w.1, 0) := hc _ ⟨hx, Metric.mem_closedBall_self hr⟩
  unfold there CAt at h1 h2
  unfold raw there CAt
  unfold System at c
  fun_prop

def stencil (h : ℝ) (v : E → State ι κ) (y : E) : Stencil ι κ :=
  fun j => v (y.1, spin h j y.2)

/-- Solve for the whole parameter family at once, including amplitude
as a coordinate. `E` is the extended shell; `active` is where amplitude is
in [0,1] and quaternion on the unit sphere (within the zone). -/
lemma joined {m : ℕ} (hm : 1 ≤ m) (hr : 0 ≤ r)
    (hc : COn (m+2 : ℕ) c (tube D.set ×ˢ Metric.closedBall 0 r))
    (ha : COn (m+2 : ℕ) a (Edge.first.face D))
    (hb : COn (m+2 : ℕ) b (Edge.second.face D)) :
    ∃ v : E → State ι κ,
    ∀ y ∈ active D, CAt m v y ∧ (y.2.2 = 0 → v y = 0) ∧
      (‖stencil h v y‖ ≤ r →
        ((pd Edge.first.idx v y).1, (pd Edge.second.idx v y).2)
          = raw h c (y, stencil h v y)) ∧
      (y.1.1 = D.start y.1.2 → (v y).1 = y.2.2 • a (there y)) ∧
      (y.1.2 = D.start y.1.1 → (v y).2 = y.2.2 • b (there y)) := by
  obtain ⟨a', ha', hea, _⟩ := cut (Edge.first.compact_face D) ha
  obtain ⟨b', hb', heb, _⟩ := cut (Edge.second.compact_face D) hb
  obtain ⟨R, hR, heR, hz, hC⟩ :=
    cut ((compact_active D).prod (isCompact_closedBall ..)) (reg_raw (h := h) hr hc)
  have he : ((m+2 : ℕ) : WithTop ℕ∞) = ((m+1 : ℕ) : WithTop ℕ∞) + 1 :=
    Nat.cast_succ _
  rw [he] at ha' hb' hR
  let p : Scheme G ι κ Key (m+1) := {
    d := D
    s := s
    pin := pin
    compact := (isCompact_closedBall ..).prod isCompact_Icc
    convex := (convex_closedBall ..).prod (convex_Icc ..)
    spin := spin h
    maps := by
      rintro (_ | ⟨i, b⟩) g hg
      · simpa using hg
      · rw [spin_some]
        exact ⟨by simpa [mem_closedBall_zero_iff, norm_mul] using hg.1, hg.2⟩
    maps_pin := by
      rintro (_ | ⟨i, b⟩) g hg <;> exact hg
    data := fun y => (y.2.2 • a' (there y), y.2.2 • b' (there y))
    rhs := R
    reg_data := by unfold there; fun_prop
    reg_rhs := hR
    bounded := hC
    preset := by
      intro y hy
      refine ⟨?_, hz _ (raw_zero c hy)⟩
      change y.2.2 = 0 at hy
      simp [hy]
  }
  obtain ⟨v, hv, h⟩ := p.solve hm le_rfl
  refine ⟨v, fun y hy => ?_⟩
  have hy' : there y ∈ tube D.set := ⟨hy.1, hy.2.1⟩
  have hm : y ∈ p.box :=
    ⟨hy.1, mem_closedBall_zero_iff.mpr (le_of_eq hy.2.1), hy.2.2⟩
  obtain ⟨heq, hpin, hfst, hsnd⟩ := h y hm
  refine ⟨hv y hm, hpin, fun hu => heq.trans (heR ⟨hy, mem_closedBall_zero_iff.mpr hu⟩),
    fun hf => ?_, fun hf => ?_⟩
  · rw [← hea ⟨hy', hf⟩]; exact hfst hf
  · rw [← heb ⟨hy', hf⟩]; exact hsnd hf

/-- Slice in amplitude; extend from the sphere by homogeneity. -/
def slice (v : E → State ι κ) (t : ℝ) (x : Shell) :=
  v (here t (rad x))

variable {v : E → State ι κ} {t : ℝ} {x : Shell}

lemma reg_slice_joint (hne : x.2 ≠ 0) (hv : CAt k v (here t (rad x))) :
    CAt k (Function.uncurry (slice v)) (t, x) := by
  have hr : CAt k (fun w : ℝ × Shell => rad w.2) (t, x) :=
    CAt.chain (contDiffAt_rad hne) contDiffAt_snd
  exact hv.comp (t, x) (hr.fst.prodMk (hr.snd.prodMk contDiffAt_fst))

lemma reg_slice (hne : x.2 ≠ 0) (hv : CAt k v (here t (rad x))) :
    CAt k (slice v t) x :=
  (reg_slice_joint hne hv).chain (contDiffAt_const.prodMk contDiffAt_id)

lemma pd_slice (hne : x.2 ≠ 0) (hv : CAt 1 v (here t (rad x))) (e : Edge) :
    pd e.idx (slice v t) x = pd e.idx v (here t (rad x)) := by
  let y := here t (rad x)
  let s := e.here x.1
  have hh : HasDerivAt (fun z => slice v t (e.set x z)) (pd e.idx (slice v t) x) s :=
    (reg_slice (k := 1) hne hv).diff1.along_path (e.hd_set x s) (e.set_here x)
  apply hh.unique
  have eq : (fun z => slice v t (e.set x z)) = fun z => v (e.set y z) := by cases e <;> rfl
  rw [eq]
  exact hv.diff1.along_path (e.hd_set y s) (e.set_here y)

lemma here_active (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ wide D.set) :
    here t (rad x) ∈ active D :=
  ⟨hx.1, (rad_mem hx.1 hx.2).2, ht⟩

omit [Fintype ι] [Fintype κ] in
lemma stencil_none :
    stencil h v (here t (rad x)) none = slice v t x := rfl

omit [Fintype ι] [Fintype κ] in
lemma stencil_some (i : Fin 3) (s : Bool) :
    stencil h v (here t (rad x)) (some (i, s)) =
      slice v t (roll i (if s then h else -h) x) := by
  simp [stencil, spin_some, here, rad, slice, roll, norm_mul]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.roll_wide (i : Fin 3) (q : ℝ)
    {s : Set Plane} (hx : x ∈ wide s) :
    roll i q x ∈ wide s := by
  have h : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
  exact ⟨hx.1, norm_ne_zero_iff.mp (by simpa [roll, norm_mul] using h)⟩

lemma stencil_le (hr : 0 ≤ r) (hb : ∀ y ∈ tube D.set, ‖slice v t y‖ ≤ r)
    (hx : x ∈ wide D.set) :
    ‖stencil h v (here t (rad x))‖ ≤ r := by
  have hy (y) (h : y ∈ wide D.set) : ‖slice v t y‖ ≤ r := by
    have hr := rad_mem h.1 h.2
    simpa only [slice, rad_eq hr.2] using hb _ hr
  rw [pi_norm_le_iff_of_nonneg hr]
  rintro (_ | ⟨i, b⟩)
  · rw [stencil_none]; exact hy x hx
  · rw [stencil_some]; exact hy _ (roll_wide i _ hx)

lemma raw_eq (D : Zone) (c : System ι κ) (a : Shell → Vec ι) (b : Shell → Vec κ) :
    raw h c (here t (rad x), stencil h v (here t (rad x))) =
      Trial.rhs ⟨D, c, a, b, h, t, slice v t⟩ x := by
  let p : Trial ι κ := ⟨D, c, a, b, h, t, slice v t⟩
  have hd : slopes h (stencil h v (here t (rad x))) = p.jet x := by
    funext i
    rw [slopes, stencil_some, stencil_some]
    rfl
  simp only [raw, hd, stencil_none]
  rfl

lemma path {m : ℕ} (hm : 1 ≤ m) (hr : 0 ≤ r)
    (hc : COn (m+2 : ℕ) c (tube D.set ×ˢ Metric.closedBall 0 r))
    (ha : COn (m+2 : ℕ) a (Edge.first.face D))
    (hb : COn (m+2 : ℕ) b (Edge.second.face D))
    (hh : 0 < h ∧ h ≤ 1) :
    ∃ u : ℝ → Section ι κ,
      COn m (Function.uncurry u) (Icc 0 1 ×ˢ wide D.set) ∧
      (∀ x ∈ wide D.set, u 0 x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ x ∈ tube D.set, ‖u t x‖ ≤ r) →
        Trial.Solution m ⟨D, c, a, b, h, t, u t⟩ := by
  obtain ⟨v, hv⟩ := joined (h := h) hm hr hc ha hb
  refine ⟨slice v,
    fun _ hw => reg_slice_joint hw.2.2 (hv _ (here_active hw.1 hw.2)).1,
    fun _ hx => (hv _ (here_active (left_mem_Icc.mpr zero_le_one) hx)).2.1 rfl, ?_⟩
  intro t ht hbound
  have H (x) (hx : x ∈ wide D.set) := hv _ (here_active ht hx)
  exact {
    step := hh
    amp := ht
    radial := radial_radial (v ∘ here t)
    reg := fun _ hx => reg_slice hx.2 (H _ hx).1
    eqn := by
      intro x hx
      have hd : CAt 1 v (here t (rad x)) := (H x hx).1.lower (by exact_mod_cast hm)
      change ((pd Edge.first.idx (slice v t) x).1, (pd Edge.second.idx (slice v t) x).2) = _
      rw [pd_slice hx.2 hd, pd_slice hx.2 hd]
      exact ((H x hx).2.2.1 (stencil_le hr hbound hx)).trans (raw_eq D c a b)
    fst := fun _ hx he => (H _ hx).2.2.2.1 he
    snd := fun _ hx he => (H _ hx).2.2.2.2 he
  }

end Make

/-! ## Bootstrap in the amplitude -/

abbrev Word := List (Letters (Fin 4))

/-- Planar derivatives cost two, angular derivatives cost one. -/
def cost (w : Word) := w.length + planes w

lemma length_le_cost (w : Word) : w.length ≤ cost w := Nat.le_add_right ..

lemma finite_cost (l : ℕ) : {w | cost w ≤ l}.Finite :=
  (List.finite_length_le _ l).subset (fun _ h => (length_le_cost _).trans h)

/-- The low norms to bootstrap. It suffices to take four more commutations
for the L² estimates; six more derivatives of approximate solutions. -/
def Check (l : ℕ) (D : Zone) (v : Section ι κ) (r : ℝ) : Prop :=
  ∀ w : Word, cost w ≤ l → ∀ x ∈ tube D.set, ‖pds w v x‖ ≤ r

namespace Trial

variable {D : Zone} {c : System ι κ} {a : Shell → Vec ι} {b : Shell → Vec κ}
  {l : ℕ} {r h : ℝ}

/-- Continuation in amplitude from 0 (zero solution) to 1. -/
lemma top (hd : D.Thick) (hr : 0 < r)
    (hc : COn (l+8 : ℕ) c (tube D.set ×ˢ Metric.closedBall 0 r))
    (ha : COn (l+8 : ℕ) a (Edge.first.face D))
    (hb : COn (l+8 : ℕ) b (Edge.second.face D))
    (hh : 0 < h ∧ h ≤ 1)
    (improve : ∀ t v, Solution (l+6) ⟨D, c, a, b, h, t, v⟩ →
      Check l D v r → Check l D v (r/2)) :
    ∃ v, Solution (l+6) ⟨D, c, a, b, h, 1, v⟩ ∧ Check l D v r := by
  obtain ⟨u, hu, hz, hsol⟩ := Make.path (m := l+6) (by omega) hr.le hc ha hb hh
  have sol t ht (hc : Check l D (u t) r) := hsol t ht (hc [] (Nat.zero_le _))
  let S := Icc (0 : ℝ) 1
  let K := tube D.set
  have h0 : 0 ∈ S := left_mem_Icc.mpr zero_le_one
  have h1 : 1 ∈ S := right_mem_Icc.mpr zero_le_one
  let Good t := Check l D (u t) r
  suffices h : Good 1 from ⟨_, sol _ h1 h, h⟩
  let f (w : Word) t x := ‖pds w (u t) x‖
  have reg (w) (hw : cost w ≤ l) :
      COn w.length (Function.uncurry u) (S ×ˢ K) :=
    fun _ hx => (hu _ ⟨hx.1, tube_wide _ hx.2⟩).lower
      (by exact_mod_cast (((length_le_cost w).trans hw).trans (Nat.le_add_right l 6)))
  have hc0 : Good 0 := by
    intro w hw x hx
    have he : pds w (u 0) x = 0 := by
      rw [pds_eq_boundary (hd.dense_wide (tube_wide _ hx))
        (g := fun _ => 0) (by filter_upwards [self_mem_nhdsWithin] with y hy using hz y hy)
        _ _ (CAt.const _), pds_zero]
      exact (reg w hw _ ⟨h0, hx⟩).chain
        (contDiffAt_const.prodMk contDiffAt_id)
    rw [he, norm_zero]
    exact hr.le

  -- Bootstrap by connectedness: near parameter values satisfy Check together (or not at all).
  have hc (w) (hw : cost w ≤ l) : ContinuousOn (Function.uncurry (f w)) (S ×ˢ K) := by
    apply ContinuousOn.norm
    exact (((reg w hw).pds (w.map Sum.inr) (l := 0) (by simp)).continuousOn).congr
      (fun _ hy => pds_right w (reg w hw _ hy))
  have step t s (ht : t ∈ S)
      (h : ∀ w, cost w ≤ l → ∀ x ∈ K, dist (f w s x) (f w t x) < r/2)
      (hg : Good t) : Good s := by
    intro w hw x hx
    have hb : f w t x ≤ r/2 := improve _ _ (sol _ ht hg) hg w hw x hx
    have hd := h w hw x hx
    rw [Real.dist_eq, abs_lt] at hd
    change f w s x ≤ r
    linarith only [hb, hd.2]
  refine isPreconnected_Icc.induction₂' (fun t s => Good t → Good s) ?_
    (fun _ _ _ _ _ _ h₁ h₂ hg => h₂ (h₁ hg)) h0 h1 hc0
  intro t ht
  have hh : ∀ᶠ s in 𝓝[S] t, ∀ w, cost w ≤ l → ∀ x ∈ K, dist (f w s x) (f w t x) < r/2 := by
    refine (eventually_all_finite (finite_cost l)).mpr fun w hw => ?_
    have hk : IsCompact (S ×ˢ K) := isCompact_Icc.prod (isCompact_tube D.compact)
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous (hc w hw)) _ (half_pos hr)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
      with s hs hd x hx
    exact h (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ (by simpa [Prod.dist_eq, hδ] using hd)
  filter_upwards [self_mem_nhdsWithin, hh] with s hs hd
  exact ⟨step t s ht hd, step s t hs (by simpa [dist_comm] using hd)⟩

end Trial

/-! ## Preparations for the energy method -/

variable [DecidableEq ι] [DecidableEq κ]

lemma Tame.reg {c : ℋ (System ι κ)} {s : ℋ (Set Plane)} {d} {δ : ℋ ℝ} {r} {n : ℕ}
    (h : Tame n c s d δ r) :
    Ev (COn n c (tube s ×ˢ Metric.closedBall 0 r)) := by
  unfold COn
  refine Ev.forall_imp.mpr fun z hz => ?_
  obtain ⟨ha, hb, h1, h2, hf, _⟩ := h.bounds z.1 (hz.mono fun h => h.1) z.2
    (hz.mono fun h => mem_closedBall_zero_iff.mp h.2)
  evt [ha.uc.ev_nat, hb.uc.ev_nat, h1.uc.ev_nat, h2.uc.ev_nat, hf.uc.ev_nat]
    with ha hb h1 h2 hf
  have h3 : CAt n (fun z => (c z).src.1) z := by
    simpa only [add_sub_cancel_right] using
      h1.sub ((CAt.const d.1).mul contDiffAt_snd.fst)
  have h4 : CAt n (fun z => (c z).src.2) z := by
    simpa only [add_sub_cancel_right] using
      h2.sub ((CAt.const d.2).mul contDiffAt_snd.snd)
  exact (h3.prodMk h4).prodMk (ha.prodMk (hb.prodMk hf))

/-- Bootstrap hypotheses in force during energy estimates. -/
structure Active (l : ℕ) (p : ℋ (Trial ι κ)) (d : State ι κ) (δ : ℋ ℝ)
    (r M : ℝ) : Prop where
  level : 8 ≤ l
  thick : Ev p.D.Thick
  end_le : Ev (p.D.pEnd ≤ M)
  small : Small δ
  tame : Tame (l+8) p.c p.D.set d δ r
  left : ∀ x : ℋ Shell, Ev (x ∈ Edge.first.face p.D) → OB (l+8) p.a x δ
  base : ∀ x : ℋ Shell, Ev (x ∈ Edge.second.face p.D) → OB (l+8) p.b x δ
  sol : Ev (p.Solution (l+6))
  check : Ev (Check l p.D p.v r)

lemma Small.cv {δ : ℋ ℝ} (h : Small δ) : Cv δ 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist δ 0 < ε)
  evt [h.pos, h.small ε hε] with hp hs
  rwa [Real.dist_eq, sub_zero, abs_of_pos hp]

namespace Active
variable {l : ℕ} {p : ℋ (Trial ι κ)} {d} {δ : ℋ ℝ} {r M : ℝ}
  (H : Active l p d δ r M) {x : ℋ Shell}

include H

lemma step : Ev (0 < p.h ∧ p.h ≤ 1) :=
  H.sol.mono fun h => h.step

lemma amp : p.t ≪₀ 1 :=
  compact_dom isCompact_Icc (H.sol.mono fun h => h.amp) continuousOn_id

lemma low (hx : Ev (x ∈ tube p.D.set)) {w} (hw : cost w ≤ l) :
    pds w p.v x ≪₀ 1 := by
  refine ⟨r, ?_⟩
  evt [hx, H.check] with hx h
  rw [abs_one, mul_one]; exact h _ hw _ hx

lemma radius (hx : Ev (x ∈ tube p.D.set)) : Ev (‖p.v x‖ ≤ r) :=
  (H.check.and hx).mono fun h => h.1 [] (Nat.zero_le _) _ h.2

lemma regV : Ev (COn (l+6 : ℕ) p.v (tube p.D.set)) :=
  H.sol.mono fun h _ hx => h.reg _ (tube_wide _ hx)

lemma regM : Ev (COn (l+6 : ℕ) p.medium (tube p.D.set)) := by
  unfold COn
  refine Ev.forall_imp.mpr fun x hx => ?_
  evt [hx, H.radius hx, H.tame.reg, H.regV] with hx hr hc hv
  have hc := hc (rad x, p.v x) ⟨by rwa [rad_eq hx.2], mem_closedBall_zero_iff.mpr hr⟩
  exact (hc.lower (l := (l+6 : ℕ)) (by exact_mod_cast (by omega : l+6 ≤ l+8))).comp x
    ((contDiffAt_rad (tube_wide _ hx).2).prodMk (hv x hx))

end Active

/-- Jet truncation, by total cost and number of planar letters. -/
structure Fits (m n : ℕ) (w : Word) : Prop where
  cost : Char.cost w ≤ m
  planes : Char.planes w ≤ n

@[simp] lemma planes_nil : planes ([] : Word) = 0 := rfl
@[simp] lemma planes_cons (i) (w : Word) : planes (i :: w) = planar i + planes w := rfl

lemma planes_le (w : Word) : planes w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [planar] <;> omega

lemma cost_le (w : Word) : cost w ≤ 2*w.length := by
  unfold cost; have := planes_le w; omega

@[simp] lemma cost_nil : cost [] = 0 := rfl
lemma cost_append (u v : Word) : cost (u ++ v) = cost u + cost v := by
  simp [cost, planes_append]; omega

@[simp] lemma cost_cons (i) (w : Word) : cost (i :: w) = cost w + 1 + planar i := by
  simp [cost]; omega

variable {m n : ℕ} {w : Word}

lemma Fits.length (h : Fits m n w) : w.length ≤ m :=
  (length_le_cost w).trans h.cost

lemma Fits.mono {m' n'} (h : Fits m n w) (hm : m ≤ m') (hn : n ≤ n') :
    Fits m' n' w := ⟨h.cost.trans hm, h.planes.trans hn⟩

lemma Fits.nil : Fits m n [] := ⟨Nat.zero_le _, Nat.zero_le _⟩

lemma finite_fits (m n) : {w | Fits m n w}.Finite :=
  (finite_cost m).subset fun _ h => h.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
