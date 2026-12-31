module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Reveal
import OAI.MathematicalPhysics.NewtonianGravity.NC.Interp
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar
open Filter Metric Set NC
open Cplx (ofReal extend)
open Reveal (dy dy_pos dy_anti dy_add)
open scoped FastNormed Topology
attribute [local instance] Coord.finiteDimensional

section
/-!
## Patch-local oracle evaluator

In our array method each field has fixed small-radius patches. Each level
on such a patch will be computed by an analytic, NC evaluator making
*oracle* reads only inside half-size patches of the previous level.
Each read can have a fixed patch because of contraction. The oracle values
may be arbitrary small perturbations of zero (this accommodates both
reads of true fields and reads via interpolation).

See `Net.Engine`, `exists_engine`. We construct the evaluator inductively
for contracting-read terms; reads use patches around nominal arguments.
-/

variable {S T P E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]

section

/-- Finite analytic patch system with NC centers, covering every field domain. -/
structure Net (M : Model S T P E F) (r : ℝ) where
  valid : M.Valid
  I : Type
  [fin : Fintype I]
  tag : I → T
  center : I → E
  pos : 0 < r
  radius_nc : NCConst r
  center_nc (i) : NCConst (center i)
  inside (i) : center i ∈ M.dom (tag i)
  cover (t) : ∀ x ∈ M.dom t, ∃ i, tag i = t ∧ dist x (center i) < r/16

attribute [instance] Net.fin

namespace Net
variable {M : Model S T P E F} {r : ℝ} (N : Net M r)

def disk (i) := closedBall (ofReal (N.center i)) r
def inner (i) := closedBall (ofReal (N.center i)) (r/2)
abbrev Oracle := N.I → Cplx E → Cplx F

def Small (δ : ℝ) (o : N.Oracle) : Prop :=
  ∀ i, ∀ z ∈ N.inner i, ‖o i z‖ ≤ δ

def Realizes (w : List S) (p : P) (o : N.Oracle) : Prop :=
  ∀ i x, o i (ofReal x) = ofReal (M.f (N.tag i) w (p, x))

/-- Substitutable analytic family of oracles. -/
def Hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (o : X → N.Oracle) (x : X) : Prop :=
  ∀ i, ∀ ⦃z⦄, AnalyticAt ℂ z x → z x ∈ N.inner i →
    AnalyticAt ℂ (fun y => o y i (z y)) x

def Fast {α : Type} (C : Ctx α) (o : α → N.Oracle) : Prop :=
  ∀ i, ∀ ⦃z⦄, RunsR .nc C z → (∀ᶠ a in C.l, z a ∈ N.inner i) →
    RunsR .nc C (fun a => o a i (z a))

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]

/-- Local evaluator, correct in real semantics and analytic and NC on
its patch for small oracles. -/
structure Evaluates (δ : ℝ) (s : Set (Cplx E)) (g : List S → P → E → G)
    (e : N.Oracle → Cplx E → Cplx G) : Prop where
  correct {w p o} : N.Realizes w p o → ∀ x, e o (ofReal x) = ofReal (g w p x)
  analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {o} :
    N.Small δ (o x) → N.Hol o x →
      ∀ ⦃z⦄, AnalyticAt ℂ z x → z x ∈ s → AnalyticAt ℂ (fun y => e (o y) (z y)) x
  run {α : Type} {C : Ctx α} {o} : (∀ᶠ a in C.l, N.Small δ (o a)) → N.Fast C o →
    ∀ ⦃z⦄, RunsR .nc C z → (∀ᶠ a in C.l, z a ∈ s) → RunsR .nc C (fun a => e (o a) (z a))

structure Engine where
  δ : ℝ
  K : ℝ
  positive : 0 < δ
  K_pos : 0 < K
  decay (t w) : ∀ z ∈ M.patch ×ˢ M.dom t, ABound (4*r) (M.f t w) z (K * (2 ^ w.length)⁻¹)
  eval : S → N.I → N.Oracle → Cplx E → Cplx F
  spec (s i) : N.Evaluates δ (N.disk i) (fun w p x => M.f (N.tag i) (s::w) (p, x)) (eval s i)
  bound (s i) {o} : N.Small δ o → ∀ z ∈ N.disk i, ‖eval s i o z‖ ≤ K

end Net
end


/-! ## Term evaluator induction -/

namespace Build
variable {M : Model S T P E F}
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]

def Works (M : Model S T P E F) (t : T) (a : Env S P → E → G) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (N : Net M r), ∀ x ∈ M.dom t, ∀ ε > 0,
    ∃ δ > 0, ∃ e, N.Evaluates δ (closedBall (ofReal x) r) (fun w p => a (some (w, p))) e ∧
      ∀ o, N.Small δ o → ∀ z ∈ closedBall (ofReal x) r,
        dist (e o z) (extend (a none) z) ≤ ε

omit [Coord E] in
theorem radius {s : Set E} (hs : IsCompact s) {Q : Cplx E → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 (ofReal x), Q z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ s, ∀ z ∈ closedBall (ofReal x) r, Q z := by
  have hi : ofReal '' s ⊆ interior {z | Q z} := by
    rintro _ ⟨x, hx, rfl⟩; exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨δ, hδ, hd⟩ := (hs.image Cplx.continuous_ofReal).exists_cthickening_subset_open
    isOpen_interior hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with r hr x hx z hz
  exact interior_subset (hd (closedBall_subset_cthickening (mem_image_of_mem _ hx) _
    (closedBall_subset_closedBall hr hz)))

end Build

theorem Net.Small.mono {M : Model S T P E F} {r δ δ'} {N : Net M r} {o}
    (h : N.Small δ o) (hd : δ ≤ δ') : N.Small δ' o := fun i z hz => (h i z hz).trans hd

theorem packRuns {α : Type} {C : Ctx α} {a : α → Cplx E} {b : α → Cplx F}
    (ha : RunsR .nc C a) (hb : RunsR .nc C b) :
    RunsR .nc C (fun x => Cplx.prodEquiv.symm (a x, b x)) :=
  (ha.cplx_re.pair hb.cplx_re).cplx_mk (ha.cplx_im.pair hb.cplx_im)

namespace Build
variable {M : Model S T P E F}
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]
variable {t : T}

theorem pair {a : Env S P → E → G} {b : Env S P → E → H}
    (hs : IsCompact (M.dom t)) (ha : M.Term t a) (hb : M.Term t b)
    (wa : Works M t a) (wb : Works M t b) :
    Works M t (fun w x => (a w x, b w x)) := by
  let pair := (Cplx.prodEquiv (E := G) (F := H)).symm
  have he (x) (hx : x ∈ M.dom t) :
      extend (fun y => (a none y, b none y)) =ᶠ[𝓝 (ofReal x)]
        (fun z => pair (extend (a none) z, extend (b none) z)) := by
    refine Cplx.extend_eventuallyEq ((pair.analyticAt _).comp
      ((AnalyticAt.extend (ha.nominal x hx).analyticAt).prod
        (AnalyticAt.extend (hb.nominal x hx).analyticAt)))
      (.of_forall fun _ => ?_)
    simp only [Cplx.extend_ofReal]; rfl
  unfold Works at *
  filter_upwards [wa, wb, radius hs he] with r wa wb he N x hx ε hε
  obtain ⟨δ, hd, A, hA, hA'⟩ := wa N x hx ε hε
  obtain ⟨δ', hd', B, hB, hB'⟩ := wb N x hx ε hε
  refine ⟨min δ δ', lt_min hd hd', fun o z => pair (A o z, B o z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w p o ho y
    rw [hA.correct ho y, hB.correct ho y]; rfl
  · intro X _ _ y o ho hov z hz hz'
    exact (pair.analyticAt _).comp ((hA.analytic (ho.mono (min_le_left ..)) hov hz hz').prod
      (hB.analytic (ho.mono (min_le_right ..)) hov hz hz'))
  · intro α C o ho hov z hz hz'
    exact packRuns (hA.run (ho.mono fun _ h => h.mono (min_le_left ..)) hov hz hz')
      (hB.run (ho.mono fun _ h => h.mono (min_le_right ..)) hov hz hz')
  · intro o ho z hz
    rw [he x hx z hz, pair.dist_map, Prod.dist_eq]
    exact max_le (hA' o (ho.mono (min_le_left ..)) z hz)
      (hB' o (ho.mono (min_le_right ..)) z hz)

theorem map {a : Env S P → E → G} {k : G → H}
    (hs : IsCompact (M.dom t)) (ha : M.Term t a)
    (hk : ∀ x ∈ M.dom t, NCAt k (a none x)) (wa : Works M t a) :
    Works M t (fun w x => k (a w x)) := by
  let g := extend (a none)
  let f := extend k
  let D := {w | AnalyticAt ℂ f w ∧ NCAt f w}
  have he (x) (hx : x ∈ M.dom t) : ∀ᶠ z in 𝓝 (ofReal x),
      AnalyticAt ℂ g z ∧ g z ∈ interior D ∧ extend (fun y => k (a none y)) z = f (g z) := by
    have hg := AnalyticAt.extend (ha.nominal x hx).analyticAt
    have hf : AnalyticAt ℂ f (g (ofReal x)) ∧ NCAt f (g (ofReal x)) := by
      rw [show g (ofReal x) = _ from Cplx.extend_ofReal _ _]
      exact ⟨AnalyticAt.extend (hk x hx).analyticAt, (hk x hx).extend⟩
    have hd : g (ofReal x) ∈ interior D := mem_interior_iff_mem_nhds.mpr
      (hf.1.eventually_analyticAt.and hf.2.eventually)
    refine hg.eventually_analyticAt.and ((hg.continuousAt.eventually
      (isOpen_interior.eventually_mem hd)).and ?_)
    exact Cplx.extend_eventuallyEq (hf.1.comp hg) (.of_forall fun _ => by simp [f, g])
  unfold Works at *
  filter_upwards [wa, radius hs he] with r wa he N x hx ε hε
  specialize he x hx
  let s := closedBall (ofReal x) r
  have hc : IsCompact (g '' s) := (isCompact_closedBall ..).image_of_continuousOn
    (fun z hz => (he z hz).1.continuousAt.continuousWithinAt)
  obtain ⟨η, hη, hsub⟩ := hc.exists_cthickening_subset_open isOpen_interior
    (image_subset_iff.mpr (fun z hz => (he z hz).2.1))
  let K := cthickening η (g '' s)
  have hK : K ⊆ D := hsub.trans interior_subset
  have hn := NCAt.ncOn hc.cthickening (fun _ h => (hK h).2)
  obtain ⟨μ, hμ, hf⟩ := uniformContinuousOn_iff.mp (hc.cthickening.uniformContinuousOn_of_continuous
    (fun _ h => (hK h).1.continuousAt.continuousWithinAt)) ε hε
  obtain ⟨δ, hd, A, hA, hA'⟩ := wa N x hx _ (lt_min hη (half_pos hμ))
  have him {o} (ho : N.Small δ o) {z} (hz : z ∈ s) : A o z ∈ K :=
    closedBall_subset_cthickening (mem_image_of_mem g hz) η
      (mem_closedBall.mpr ((hA' _ ho _ hz).trans (min_le_left ..)))
  refine ⟨δ, hd, fun o z => f (A o z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w p o ho y
    rw [hA.correct ho]; exact Cplx.extend_ofReal _ _
  · intro X _ _ y o ho hov z hz hz'
    exact (hK (him ho hz')).1.comp (f := fun y => A (o y) (z y)) (x := y) (hA.analytic ho hov hz hz')
  · intro α C o ho hov z hz hz'
    exact hn (hA.run ho hov hz hz') ((ho.and hz').mono fun _ h => him h.1 h.2)
  · intro o ho z hz
    rw [(he z hz).2.2]
    exact (hf _ (him ho hz) _ (self_subset_cthickening _ (mem_image_of_mem _ hz))
      (((hA' o ho z hz).trans (min_le_right ..)).trans_lt (half_lt_self hμ))).le

theorem read {a : Env S P → E → E} {u : T}
    (hs : IsCompact (M.dom t)) (ha : M.Term t a)
    (hm : MapsTo (a none) (M.dom t) (M.dom u))
    (hd : ∀ x ∈ M.dom t, ‖fderiv ℝ (a none) x‖ ≤ 1/10)
    (wa : Works M t a) :
    Works M t (fun w x => M.val u w (a w x)) := by
  let g := extend (a none)
  have he (x) (hx : x ∈ M.dom t) : ∀ᶠ z in 𝓝 (ofReal x),
      AnalyticAt ℂ g z ∧ ‖fderiv ℂ g z‖ ≤ 1/4 := by
    have hg : AnalyticAt ℂ g (ofReal x) := AnalyticAt.extend (ha.nominal x hx).analyticAt
    refine hg.eventually_analyticAt.and
      (hg.fderiv.continuousAt.norm.eventually (ge_mem_nhds ?_))
    unfold g
    beta_reduce
    rw [Cplx.fderiv_extend_ofReal hg.differentiableAt, Cplx.norm_map]
    exact (hd x hx).trans_lt (by norm_num)
  unfold Works at *
  filter_upwards [wa, radius hs he] with r wa he N x hx ε hε
  obtain ⟨i, hi, hc⟩ := N.cover _ _ (hm hx)
  obtain ⟨δ, hδ, A, hA, hA'⟩ := wa N x hx (r/16) (by est [N.pos])
  specialize he x hx
  have him {o} (ho : N.Small δ o) {z} (hz : z ∈ closedBall (ofReal x) r) :
      A o z ∈ N.inner i := by
    have hl := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (he w hw).1.differentiableAt) (fun w hw => (he w hw).2)
      (mem_closedBall_self N.pos.le) hz
    apply mem_closedBall.mpr
    apply (dist_triangle4 _ (g z) (g (ofReal x)) _).trans
    have ht : dist (g (ofReal x)) (ofReal (N.center i)) < r/16 := by
      simpa [g, Cplx.dist_ofReal] using hc
    have hr : dist (A o z) (g z) ≤ r/16 := hA' o ho z hz
    est [mem_closedBall.mp hz, hr, ht, hl]
  refine ⟨min δ ε, lt_min hδ hε, fun o z => o i (A o z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w p o ho y
    rw [hA.correct ho, ho i, hi]; rfl
  · intro X _ _ y o ho hov z hz hz'
    have ho' := ho.mono (min_le_left ..)
    exact hov i (hA.analytic ho' hov hz hz') (him ho' hz')
  · intro α C o ho hov z hz hz'
    have ho' := ho.mono fun _ h => h.mono (min_le_left ..)
    exact hov i (hA.run ho' hov hz hz') ((ho'.and hz').mono fun _ h => him h.1 h.2)
  · intro o ho z hz
    have eq : extend (fun y => M.val u none (a none y)) = fun _ => 0 :=
      Cplx.extend_eq (fun _ _ => analyticAt_const) (fun _ => Cplx.ofReal_zero.symm)
    rw [eq, dist_zero_right]
    exact (ho i _ (him (ho.mono (min_le_left ..)) hz)).trans (min_le_right ..)

theorem term {a : Env S P → E → G} (hs : IsCompact (M.dom t)) (ha : M.Term t a) :
    Works M t a := by
  induction ha with
  | input =>
    refine .of_forall fun r N x _ ε hε => ⟨1, zero_lt_one, fun _ z => z,
      ⟨fun _ _ => rfl, fun _ _ _ h _ => h, fun _ _ _ h _ => h⟩, fun _ _ z _ => ?_⟩
    have he : extend (fun y : E => y) = fun z => z :=
      Cplx.extend_eq (fun _ _ => analyticAt_id) (fun _ => rfl)
    rw [he, dist_self]
    exact hε.le
  | op ha hb k hk wa wb =>
    exact map hs (ha.pair hb) (hk none trivial) (pair hs ha hb wa wb)
  | read ha u hm hd wa =>
    exact read hs ha (hm none trivial) hd wa

end Build

/-! ## Uniform collection -/

variable {M : Model S T P E F} (h : M.Valid)
include h

theorem exists_net [Finite T] {r : ℝ} (hr : 0 < r) (hn : NCConst r) : Nonempty (Net M r) := by
  let J (t : T) := {x // x ∈ M.dom t ∧ NCConst x}
  let U (t : T) (j : J t) := ball j.val (r/16)
  have hc (t) : M.dom t ⊆ ⋃ j, U t j := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (h.regular t hx) (r/16) (by est [hr])
    obtain ⟨z, ⟨hz, hb⟩, hn⟩ := (dense_ncConst E).inter_open_nonempty
      (interior (M.dom t) ∩ ball x (r/16)) (isOpen_interior.inter isOpen_ball)
      ⟨y, hy, mem_ball'.mpr hd⟩
    exact mem_iUnion.mpr ⟨⟨z, interior_subset hz, hn⟩, mem_ball.mpr (mem_ball'.mp hb)⟩
  choose L hL using fun t => (h.domain t).elim_finite_subcover (U t) (fun _ => isOpen_ball) (hc t)
  exact ⟨{
    I := (t : T) × ↥(L t)
    fin := Fintype.ofFinite _
    tag := Sigma.fst
    center := fun i => i.2.val.val
    valid := h
    pos := hr
    radius_nc := hn
    center_nc := fun i => i.2.val.property.2
    inside := fun i => i.2.val.property.1
    cover := fun t x hx =>
      let ⟨j, hj, hz⟩ := mem_iUnion₂.mp (hL t hx)
      ⟨⟨t, ⟨j, hj⟩⟩, rfl, hz⟩
  }⟩

abbrev l := (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ))

def HasEval {r} (N : Net M r) (s : S) (t : T) (x : E) (c : ℝ × ℝ) :=
  ∃ e, N.Evaluates c.1 (closedBall (ofReal x) r) (fun w p y => M.f t (s::w) (p, y)) e ∧
    ∀ o, N.Small c.1 o → ∀ z ∈ closedBall (ofReal x) r, ‖e o z‖ ≤ c.2

theorem evaluator (s t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (N : Net M r), ∀ x ∈ M.dom t, ∀ᶠ c in l, HasEval N s t x c := by
  obtain ⟨a, ha, eq⟩ := h.step t s
  filter_upwards [Build.term (h.domain t) ha, Build.radius (h.domain t)
    (fun x hx => (AnalyticAt.extend (ha.nominal x hx).analyticAt).eventually_analyticAt)]
    with r wa hb N x hx
  obtain ⟨δ, hd, e, he, hb'⟩ := wa N x hx 1 zero_lt_one
  obtain ⟨K, hK⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn
    (fun z hz => (hb x hx z hz).continuousAt.continuousWithinAt)
  have hle : ∀ᶠ c in l, c.1 ≤ δ :=
    tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd))
  filter_upwards [hle, tendsto_snd.eventually (eventually_ge_atTop (K+1))] with c hc hc'
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w p o ho y
    rw [eq]
    exact he.correct ho y
  · intro X _ _ y o ho hov z
    exact fun hz => he.analytic (ho.mono hc) hov hz
  · intro α C o ho hov z
    exact fun hz => he.run (ho.mono fun _ h => h.mono hc) hov hz
  · intro o ho z hz
    est [hb' _ (ho.mono hc) z hz, hK z hz, hc', norm_le_norm_add_norm_sub
      (e o z) (extend (a none) z)]

def Decays (M : Model S T P E F) (r : ℝ) (t : T) (c : ℝ × ℝ) :=
  ∀ w, ∀ z ∈ M.patch ×ˢ M.dom t, ABound (4*r) (M.f t w) z (c.2 * (2 ^ w.length)⁻¹)

theorem decay (t) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ c in l, Decays M r t c := by
  obtain ⟨R, hR, K, _, hk⟩ := h.decay t
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < R/4 by est [hR]))] with r hr
  change r ≤ R/4 at hr
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop K)] with c hc w z hz
  exact ((hk w z hz).shrink (by est [hr])).mono (mul_le_mul_of_nonneg_right hc (by positivity))

theorem exists_engine [Finite S] [Finite T] :
    ∃ (r : ℝ) (N : Net M r), Nonempty (Net.Engine N) := by
  have ha := eventually_all.mpr fun s => eventually_all.mpr fun t => evaluator h s t
  have hb := eventually_all.mpr fun t => decay h t
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha.and hb)
  obtain ⟨r, hr, hn⟩ := (dense_ncConst ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hu)
  obtain ⟨N⟩ := exists_net h hr.1 hn
  obtain ⟨he, hd⟩ := hsub hr
  have he' : ∀ᶠ c in l, ∀ s i, HasEval N s (N.tag i) (N.center i) c :=
    eventually_all.mpr fun s => eventually_all.mpr fun i => he s _ N _ (N.inside i)
  have hp : ∀ᶠ c in l, 0 < c.1 ∧ 0 < c.2 :=
    (tendsto_fst.eventually self_mem_nhdsWithin).and (tendsto_snd.eventually (eventually_gt_atTop _))
  obtain ⟨c, hc, he, hd⟩ := (hp.and (he'.and (eventually_all.mpr hd))).exists
  choose e hs hb using he
  exact ⟨r, N, ⟨c.1, c.2, hc.1, hc.2, hd, e, hs, fun s i {_} => hb s i _⟩⟩

end

namespace Net

/-! ## Patch coordinates -/
section
variable {α : Type} {C : Ctx α}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]

local notation "d" => Coord.d E

def first : Cplx E ≃L[ℂ] Cplx (Fin d → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (Cplx.map (Coord.e E).toContinuousLinearMap)
    (Cplx.map (Coord.e E).symm.toContinuousLinearMap)
    (fun z => by ext <;> simp)
    (fun z => by ext <;> simp)

theorem first_re (z : Cplx E) : (first z).re = Coord.e E z.re :=
  Cplx.re_map _ _
theorem first_im (z : Cplx E) : (first z).im = Coord.e E z.im :=
  Cplx.im_map _ _

def last (k : ℕ) : (Fin k → Cplx ℝ) ≃ₗᵢ[ℂ] (Fin k → ℂ) where
  toLinearEquiv := LinearEquiv.piCongrRight (fun _ => Cplx.realEquiv.toLinearEquiv)
  norm_map' x := by
    change ‖fun i => Cplx.realEquiv (x i)‖ = ‖x‖
    simp [Pi.norm_def]

def cube : Cplx E ≃L[ℂ] (Fin d → ℂ) :=
  first.trans (((Cplx.piEquiv _).trans (last d)).toContinuousLinearEquiv)

theorem cube_norm (h : ∀ x, ‖Coord.e E x‖ = ‖x‖) (z : Cplx E) : ‖cube z‖ = ‖z‖ := by
  refine (((Cplx.piEquiv _).trans (last d)).norm_map (first z)).trans ?_
  apply eq_of_forall_ge_iff
  intro c
  simp only [Cplx.norm_le_iff, ← map_smul, first_re, h]

theorem cube_re (z : Cplx E) (j) : (cube z j).re = Coord.e E z.re j :=
  congrFun (first_re z) j
theorem cube_im (z : Cplx E) (j) : (cube z j).im = Coord.e E z.im j :=
  congrFun (first_im z) j

theorem cube_run {z : α → Cplx E} (hz : RunsR .nc C z) :
    RunsR .nc C (fun a => cube (z a)) := by
  refine .pi fun j => ((hz.cplx_re.coord j).complex_mk (hz.cplx_im.coord j)).congr ?_
  simp [← cube_re, ← cube_im]

theorem cube_inv {z : α → Fin d → ℂ} (hz : RunsR .nc C z) :
    RunsR .nc C (fun a => (cube (E := E)).symm (z a)) := by
  let w := fun a => (cube (E := E)).symm (z a)
  have h : RunsR .nc C (fun a => cube (w a)) := by simpa only [w, ContinuousLinearEquiv.apply_symm_apply]
  have hr : RunsR .nc C (fun a => (w a).re) := .of_coord fun i => by
    simp only [← cube_re]; exact (h.apply i).re
  have hi : RunsR .nc C (fun a => (w a).im) := .of_coord fun i => by
    simp only [← cube_im]; exact (h.apply i).im
  exact hr.cplx_mk hi

end

variable {S T P E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable {α : Type} {C : Ctx α} {M : Model S T P E F} {r : ℝ} (N : Net M r)
local notation "d" => Coord.d E

def chart (i : N.I) (z : Cplx E) : Fin d → ℂ :=
  (r : ℂ)⁻¹ • cube (z - ofReal (N.center i))

def param (i : N.I) (w : Fin d → ℂ) : Cplx E :=
  ofReal (N.center i) + (r : ℂ) • cube.symm w

theorem param_chart (i z) : N.param i (N.chart i z) = z := by
  rw [param, chart, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr N.pos.ne'), add_sub_cancel]

theorem chart_analytic (i z) : AnalyticAt ℂ (N.chart i) z :=
  analyticAt_const.fun_smul ((cube.analyticAt _).comp (analyticAt_id.sub analyticAt_const))

theorem param_analytic (i w) : AnalyticAt ℂ (N.param i) w :=
  analyticAt_const.add (analyticAt_const.fun_smul (cube.symm.analyticAt _))

theorem chart_norm {i z} (hz : z ∈ N.inner i) :
    ‖N.chart i z‖ ≤ 1/2 := by
  rw [chart, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg N.pos.le,
    cube_norm N.valid.norm, ← dist_eq_norm, inv_mul_le_iff₀ N.pos]
  exact (mem_closedBall.mp hz).trans (by est)

theorem param_dist (i w) :
    dist (N.param i w) (ofReal (N.center i)) = r * ‖w‖ := by
  rw [param, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg N.pos.le, ← cube_norm N.valid.norm, ContinuousLinearEquiv.apply_symm_apply]

theorem chart_run (i) {z} (hz : RunsR .nc C z) :
    RunsR .nc C (fun a => N.chart i (z a)) :=
  (N.radius_nc.runsR.ofReal.inv (.const (norm_pos_iff.mpr
    (Complex.ofReal_ne_zero.mpr N.pos.ne')))).csmul
    (cube_run (hz.sub (N.center_nc i).runsR.cplx_ofReal))

theorem param_run (i) {w} (hw : RunsR .nc C w) :
    RunsR .nc C (fun a => N.param i (w a)) :=
  (N.center_nc i).runsR.cplx_ofReal.add (N.radius_nc.runsR.ofReal.csmul (cube_inv hw))

/-! ## Samples and their interpolated oracle -/

abbrev Grid (m : ℕ) := N.I → Fin (m^d) → Cplx F

def node (i : N.I) (m) (j : Fin (m^d)) := N.param i (Interp.sample d m j)

theorem node_disk (i m j) : N.node i m j ∈ N.disk i := by
  rw [disk, node, mem_closedBall, N.param_dist]
  exact mul_le_of_le_one_right N.pos.le (Interp.norm_sample_le ..)

def read (m) (y : N.Grid m) : N.Oracle :=
  fun i z => Interp.map m (N.chart i z) (y i)

theorem read_small {m} (y : N.Grid m) :
    N.Small (2 ^ d * ‖y‖) (N.read m y) := by
  intro i z hz
  unfold read
  apply ContinuousLinearMap.le_of_opNorm_le_of_le
  · exact Interp.norm_map_le _ (N.chart_norm hz)
  · exact norm_le_pi_norm y i

theorem read_dist {m} (y y' : N.Grid m) {i z} (hz : z ∈ N.inner i) :
    dist (N.read m y i z) (N.read m y' i z) ≤ 2 ^ d * dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, read, read, ← map_sub]
  exact N.read_small (y-y') i z hz

local notation "Vec" m:max => (Fin (m^Coord.d E) → Cplx F)

theorem read_hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {m} {y : X → N.Grid m} (hy : AnalyticAt ℂ y x) :
    N.Hol (fun a => N.read m (y a)) x := by
  intro i z hz _
  have hk := (Interp.analytic_map (F := Cplx F) m _).comp ((N.chart_analytic i _).comp hz)
  have hv : AnalyticAt ℂ (fun a => y a i) x :=
    ((ContinuousLinearMap.proj i : N.Grid m →L[ℂ] Vec m).analyticAt _).comp hy
  exact ((ContinuousLinearMap.apply ℂ (Cplx F)).analyticAt_bilinear _).comp (hv.prod hk)

theorem dim {m : α → ℕ} (hm : Runs .nc C m) (hp : C.Poly m) :
    GoodDim .nc C (fun a => Vec (m a)) := by
  nc

theorem read_run {m : α → ℕ} (hm : Runs .nc C m) (hp : C.Poly m)
    {y : ∀ a, N.Grid (m a)} (hy : RunsV .nc C y) :
    N.Fast C (fun a => N.read (m a) (y a)) :=
  fun i _ hz _ => RunsR.interp_map hm hp (N.chart_run i hz) (hy.apply i (dim hm hp))

def samples (m) (o : N.Oracle) : N.Grid m :=
  fun i j => o i (N.node i m j)

theorem samples_bound (m) {o : N.Oracle} {B : ℝ}
    (hB : 0 ≤ B) (ho : ∀ i, ∀ z ∈ N.disk i, ‖o i z‖ ≤ B) :
    ‖N.samples m o‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun j => ho i _ (N.node_disk i m j)

theorem samples_run {m : α → ℕ} (hm : Runs .nc C m) (hp : C.Poly m)
    {o : α → N.Oracle}
    (ho : ∀ i, RunsROn .nc C (fun a => o a i) (fun _ => N.disk i)) :
    RunsV .nc C (fun a => N.samples (m a) (o a)) := by
  unfold samples
  refine .pi (fun i => ?_) (dim hm hp)
  refine .piFin (by nc) (by nc) ?_ (.const _)
  intro β D p he j hj
  exact (ho i he (N.param_run i (.interp_sample (hm.lift he) (he.poly hp) hj))
    (.of_forall fun _ => N.node_disk i _ _)).v

/-! ## Truth on a patch -/

def pack (p : P) (z : Cplx E) : Cplx (P × E) := Cplx.prodEquiv.symm (ofReal p, z)

def truth (w : List S) (p : P) : N.Oracle :=
  fun i z => extend (M.f (N.tag i) w) (pack p z)

theorem realizes_truth (w p) : N.Realizes w p (N.truth w p) :=
  fun _ x => Cplx.extend_ofReal _ (p, x)

def target (m w p) := N.samples m (N.truth w p)

theorem inner_disk (i) : N.inner i ⊆ N.disk i :=
  closedBall_subset_closedBall (half_le_self N.pos.le)

theorem outer {i} : N.disk i ⊆ ball (ofReal (N.center i)) (4*r) :=
  closedBall_subset_ball (by est [N.pos])

omit [Coord E] [Coord P] in
theorem pack_mem {p : P} {x : E} {z : Cplx E} {k}
    (hz : z ∈ ball (ofReal x) k) : pack p z ∈ ball (ofReal (p, x)) k := by
  change dist (Cplx.prodEquiv.symm (ofReal p, z))
    (Cplx.prodEquiv.symm (ofReal p, ofReal x)) < k
  rw [LinearIsometryEquiv.dist_map, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hz

namespace Engine
variable {N} (L : N.Engine) {p : P}
include L

theorem extended (hp : p ∈ M.patch) (w i) :
    HolBound (4*r) (extend (M.f (N.tag i) w)) (ofReal (p, N.center i))
      (L.K * dy w.length) :=
  L.decay _ _ _ ⟨hp, N.inside i⟩

theorem exact_bound (hp : p ∈ M.patch) (w i) :
    HolBound (4*r) (N.truth w p i) (ofReal (N.center i)) (L.K * dy w.length) := by
  have h := L.extended hp w i
  refine ⟨?_, fun z hz => h.bound _ (pack_mem hz)⟩
  intro z hz
  have ha : AnalyticAt ℂ (pack p) z :=
    (Cplx.prodEquiv.symm.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
  exact (h.analytic _ (pack_mem hz)).comp ha

theorem target_decay (hp : p ∈ M.patch) (m w) :
    ‖N.target m w p‖ ≤ L.K * dy w.length :=
  N.samples_bound m (mul_nonneg L.K_pos.le (dy_pos _).le)
    (fun i _ hz => (L.exact_bound hp w i).bound _ (N.outer hz))

theorem interp (hp : p ∈ M.patch) (m w) {i z} (hz : z ∈ N.inner i) :
    dist (N.read m (N.target m w p) i z) (N.truth w p i z) ≤
      16 ^ d * (L.K * dy w.length) * dy m := by
  have ht := L.exact_bound hp w i
  have hr : MapsTo (N.param i) (ball 0 2) (ball (ofReal (N.center i)) (4*r)) := by
    intro a ha
    rw [mem_ball, N.param_dist]
    est [mem_ball_zero_iff.mp ha, N.pos]
  have hc : HolBound 2 (fun a => N.truth w p i (N.param i a)) 0 (L.K * dy w.length) :=
    ⟨fun a ha => (ht.analytic _ (hr ha)).comp (N.param_analytic i a),
      fun _ ha => ht.bound _ (hr ha)⟩
  have he := Interp.error m hc (N.chart_norm hz)
  rw [param_chart, one_div, inv_pow] at he
  exact he

theorem truth_run (w i) {q : α → P} {z}
    (hq : RunsR .nc C q) (hz : RunsR .nc C z)
    (hqp : ∀ᶠ a in C.l, q a ∈ M.patch) (he : ∀ᶠ a in C.l, z a ∈ N.disk i) :
    RunsR .nc C (fun a => N.truth w (q a) i (z a)) := by
  let g := fun x : P × Cplx E => pack x.1 x.2
  have hg : Continuous g := Cplx.prodEquiv.symm.continuous.comp
    ((Cplx.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
  have hc : IsCompact (g '' (M.patch ×ˢ N.disk i)) :=
    (N.valid.compact.prod (isCompact_closedBall ..)).image hg
  have ha : ∀ y ∈ g '' (M.patch ×ˢ N.disk i), NCAt (extend (M.f (N.tag i) w)) y := by
    rintro _ ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
    have hx := N.valid.ncAt _ w (p, N.center i) ⟨hp, N.inside i⟩
    exact hx.extend.propagate_hol (L.extended hp w i).analytic (convex_ball ..).isPreconnected
      (mem_ball_self (by est [N.pos])) _ (pack_mem (N.outer hz))
  exact NCAt.ncOn hc ha (packRuns hq.cplx_ofReal hz)
    ((hqp.and he).mono fun _ hh => mem_image_of_mem g (mk_mem_prod hh.1 hh.2))

theorem seed_run (w) {m : α → ℕ} (hm : Runs .nc C m) (hp : C.Poly m)
    {p : α → P} (hpr : RunsR .nc C p) (hpe : ∀ᶠ a in C.l, p a ∈ M.patch) :
    RunsV .nc C (fun a => N.target (m a) w (p a)) := by
  apply N.samples_run hm hp
  intro i β D q he z hz hz'
  exact L.truth_run w i (hpr.lift he) hz (he.tendsto.eventually hpe) hz'

/-! ## Sample update, analytic and NC -/

def update (m) (s : S) (y : N.Grid m) : N.Grid m :=
  N.samples m (fun i => L.eval s i (N.read m y))

def radius := L.δ / 2^d

theorem radius_pos : 0 < L.radius := div_pos L.positive (pow_pos (by norm_num) _)

theorem small {m} {y : N.Grid m} (hy : y ∈ ball 0 L.radius) :
    N.Small L.δ (N.read m y) :=
  (N.read_small y).mono ((le_div_iff₀' (pow_pos (by norm_num) _)).mp
    (mem_ball_zero_iff.mp hy).le)

theorem update_hol (m s) : HolBound L.radius (L.update m s) 0 L.K := by
  constructor
  · intro y hy
    refine AnalyticAt.pi (f := fun i y => L.update m s y i) ?_
    intro i
    refine AnalyticAt.pi (f := fun j y => L.update m s y i j) ?_
    intro j
    exact (L.spec s i).analytic (L.small hy) (N.read_hol analyticAt_id)
      analyticAt_const (N.node_disk i m j)
  · intro y hy
    exact N.samples_bound m L.K_pos.le (fun i => L.bound s i (L.small hy))

theorem update_run [Encode S] [Finite S] {s : α → S} (hs : Runs .nc C s)
    {m : α → ℕ} (hm : Runs .nc C m) (hp : C.Poly m)
    {y : ∀ a, N.Grid (m a)} (hy : RunsV .nc C y)
    (he : ∀ᶠ a in C.l, y a ∈ ball 0 L.radius) :
    RunsV .nc C (fun a => L.update (m a) (s a) (y a)) := by
  refine RunsV.switch (x := fun a s => L.update (m a) s (y a)) ?_ hs
  intro t
  apply N.samples_run hm hp
  intro i β D p ep z hz hz'
  exact (L.spec t i).run (ep.tendsto.eventually (he.mono fun _ h' => L.small h'))
    (N.read_run (hm.lift ep) (ep.poly hp) (hy.lift ep)) hz hz'

/-! ## Defect controlled by oracle homotopy

Apply the evaluator interpolating analytically between the sample
reconstruction and truth. The interpolation extends over a disk larger
than needed by a factor 2^m. The sample error is exponentially small
on the read balls; holomorphic bounds control all propagation through
nested reads.
-/

/-- Truth queries reproduce the next field exactly. -/
theorem eval_truth (hp : p ∈ M.patch) {w} (hs : N.Small L.δ (N.truth w p))
    (s i) :
    EqOn (L.eval s i (N.truth w p)) (N.truth (s :: w) p i) (N.disk i) := by
  have ht : ∀ x : Cplx E, N.Hol (fun _ => N.truth w p) x := by
    intro x j z hz hz'
    exact ((L.exact_bound hp w j).analytic _ (N.outer (N.inner_disk _ hz'))).comp hz
  refine Cplx.eqOn_ofReal ?_
    ((L.exact_bound hp _ i).analytic.mono N.outer) (convex_closedBall ..).isPreconnected
    (mem_closedBall_self N.pos.le) (.of_forall fun y => ?_)
  · intro z hz
    exact (L.spec s i).analytic (x := z) (o := fun _ => N.truth w p) hs (ht z) analyticAt_id hz
  · exact ((L.spec s i).correct (N.realizes_truth w p) y).trans (N.realizes_truth _ _ i y).symm

theorem defect (hp : p ∈ M.patch) {w : List S}
    (hw : 16 ^ d * (L.K * dy w.length) ≤ L.δ / 4) (m s) :
    dist (L.update m s (N.target m w p)) (N.target m (s :: w) p) ≤ L.K * dy m := by
  let t := N.truth w p
  let u := N.read m (N.target m w p)
  let o (a : ℂ) : N.Oracle := fun i z => t i z + a • (u i z - t i z)
  have ht : N.Small (L.δ/4) t := by
    intro i z hz
    apply ((L.exact_bound hp w i).bound _ (N.outer (N.inner_disk _ hz))).trans
    exact (le_mul_of_one_le_left (mul_nonneg L.K_pos.le (dy_pos _).le)
      (one_le_pow₀ (by norm_num))).trans hw
  have ha (a) : N.Hol o a := by
    intro i z hz hz'
    have hg : AnalyticAt ℂ (fun a => t i (z a)) a :=
      ((L.exact_bound hp w i).analytic _ (N.outer (N.inner_disk _ hz'))).comp hz
    have hv : AnalyticAt ℂ (fun a => u i (z a)) a :=
      N.read_hol analyticAt_const i hz hz'
    exact hg.add (analyticAt_id.fun_smul (hv.sub hg))
  have hm : 1 ≤ (2:ℝ) ^ m := one_le_pow₀ (by norm_num)
  have ho : ∀ a ∈ ball 0 (2 * 2^m), N.Small L.δ (o a) := by
    intro a hmem i z hz
    have hd : ‖u i z - t i z‖ ≤ L.δ / 4 * (2^m)⁻¹ := by
      rw [← dist_eq_norm]
      exact (L.interp hp m w hz).trans (mul_le_mul_of_nonneg_right hw (dy_pos _).le)
    apply (norm_add_le ..).trans
    rw [norm_smul]
    apply (add_le_add (ht i z hz) (mul_le_mul (mem_ball_zero_iff.mp hmem).le hd
      (norm_nonneg _) (by est [hm]))).trans
    est [L.positive, hm]
  have hnn := mul_nonneg L.K_pos.le (dy_pos m).le
  apply (dist_pi_le_iff hnn).mpr
  intro i
  apply (dist_pi_le_iff hnn).mpr
  intro j
  let z := N.node i m j
  have hz : z ∈ N.disk i := N.node_disk i m j
  have hh : HolBound (2 * 2^m) (fun a => L.eval s i (o a) z) 0 L.K :=
    ⟨fun a hb => (L.spec s i).analytic (ho a hb) (ha a) analyticAt_const hz,
      fun a hb => L.bound s i (ho a hb) z hz⟩
  have hl := hh.lip (s := 2^m) (by est [hm])
    (show (1:ℂ) ∈ closedBall 0 (2^m) by simpa) (mem_closedBall_self (by est [hm]))
  have h0 : o 0 = t := by funext _ _; simp [o]
  have h1 : o 1 = u := by funext _ _; simp [o]
  have eq : L.eval s i t z = _ := L.eval_truth hp (ht.mono (by est [L.positive])) s i hz
  rw [h0, h1, eq, dist_zero_right, norm_one, mul_one,
    show 2 * 2^m - 2^m = (2:ℝ)^m by est, div_eq_mul_inv] at hl
  exact hl

/-! ## Applying Newton revelation -/

section
omit L

theorem small_tail (a : ℝ) {b} (hb : 0 < b) : ∀ᶠ j in atTop, a * dy j ≤ b := by
  have ht : Tendsto dy atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
  exact (ht.const_mul a).eventually (ge_mem_nhds (by simpa))

theorem short [Encode S] [Finite S] {w : α → List S} (hw : Runs .nc C w)
    {J} (he : ∀ᶠ a in C.l, (w a).length ≤ J)
    {X : α → Type} [∀ a, NormedAddCommGroup (X a)] [∀ a, NormedSpace ℝ (X a)]
    [∀ a, Coord (X a)] {y : ∀ a, List S → X a}
    (hy : ∀ v, RunsV .nc C (fun a => y a v)) :
    RunsV .nc C (fun a => y a (w a)) := by
  have : Finite {v : List S // v.length ≤ J} := by
    apply Finite.of_injective (fun v (i : Fin J) => v.val[i.val]?)
    intro v v' hv
    refine Subtype.ext (List.ext_getElem? fun i => ?_)
    by_cases hi : i < J
    · exact congrFun hv ⟨i, hi⟩
    · rw [List.getElem?_eq_none (v.property.trans (not_lt.mp hi)),
          List.getElem?_eq_none (v'.property.trans (not_lt.mp hi))]
  let t (a) : {v : List S // v.length ≤ J} := ⟨(w a).take J, by simp⟩
  have ht : Runs .nc C t := (hw.take (.const J)).subtypeMk
  exact (RunsV.switch (x := fun a (v : {v : List S // v.length ≤ J}) => y a v.val)
    (fun v => hy v.val) ht).congr (he.mono fun _ h => congrArg _ (List.take_of_length_le h))

end

structure Parameters (b J : ℕ) : Prop where
  room : 4 * dy b < L.radius
  smooth (m s) : ∀ y, ‖y‖ ≤ 4 * dy b → CBound 2 (L.update m s) y (2^b/8)
  decay : L.K * dy J ≤ dy (b+b+2)
  deep (j) : J ≤ j → 16 ^ d * (L.K * dy j) ≤ min (L.δ / 4) 1

theorem parameters : ∃ b J, L.Parameters b J := by
  let r' := min (L.radius/2) 1
  have hr : 0 < r' := lt_min (half_pos L.radius_pos) zero_lt_one
  let K' := ((2:ℕ) : ℝ)^2 * L.K / r'^2
  obtain ⟨b, hb, hK⟩ := ((small_tail 4 (half_pos L.radius_pos)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_ge_atTop (8*K')))).exists
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((small_tail L.K (dy_pos (b+b+2))).and
    (small_tail (16^d * L.K) (lt_min (show 0 < L.δ/4 by est [L.positive]) zero_lt_one)))
  refine ⟨b, J, hb.trans_lt (half_lt_self L.radius_pos), ?_, (hJ _ le_rfl).1,
    fun j hj => by rw [← mul_assoc]; exact (hJ j hj).2⟩
  intro m s y hy
  have hd : dist y 0 + r' ≤ L.radius := by
    rw [dist_zero_right]
    unfold r'
    est [hb, hy]
  have hc := ((L.update_hol m s).move hd).cScaled hr 2
  refine ⟨hc.contDiffAt, fun j hj => ?_⟩
  apply le_trans _ (show K' ≤ 2^b/8 by est [hK])
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  apply le_trans _ (hc.bound j hj)
  rw [abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le (min_le_right ..) hj)
    (norm_nonneg _)

def age (J : ℕ) (w : List S) := w.length - J
def word (J : ℕ) (w : List S) (i : ℕ) := w.drop (age J w - i)
def letter (c : S) (J : ℕ) (w : List S) (i : ℕ) := w[age J w - (i+1)]?.getD c
def gridSize (b J B : ℕ) := J + (b+B+2)

variable {L} {b J : ℕ}

theorem reveal_valid (H : L.Parameters b J) {B} {w}
    (hp : p ∈ M.patch) (hw : J ≤ (w : List S).length) (hb : age J w ≤ B) (c : S) :
    Reveal.Valid b (age J w) B (fun i => L.update (gridSize b J B) (letter c J w i))
      (fun i => N.target (gridSize b J B) (word J w i) p) := by
  have len (i) (hi : i ≤ age J w) : (word J w i).length = J+i := by
    rw [word, List.length_drop]
    unfold age at *
    omega
  refine ⟨hb, fun _ _ => H.smooth _ _, ?_, ?_⟩
  · intro i hi
    have hwi : word J w (i+1) = letter c J w i :: word J w i := by
      have hlt : age J w - (i+1) < w.length := by unfold age at *; omega
      rw [word, List.drop_eq_getElem_cons hlt, letter, List.getElem?_eq_getElem hlt,
        show age J w - (i+1) + 1 = age J w - i by omega]
      rfl
    rw [hwi]
    apply (L.defect hp ((H.deep _ (by rw [len i hi.le]; omega)).trans
      (min_le_left ..)) _ _).trans
    rw [gridSize, dy_add, ← mul_assoc]
    have hd : dy (b+b+2) ≤ 1 := (dy_anti (Nat.zero_le _)).trans (by simp [Reveal.dy])
    exact mul_le_of_le_one_left (dy_pos _).le (H.decay.trans hd)
  · intro i hi
    apply (L.target_decay hp _ _).trans
    rw [len i hi, dy_add J, ← mul_assoc, dy_add (b+b+2)]
    exact mul_le_mul_of_nonneg_right H.decay (dy_pos _).le

variable [Finite S] [Encode S]

theorem solve (H : L.Parameters b J) (c : S)
    {p : α → P} (hp : RunsR .nc C p) (hpe : ∀ᶠ a in C.l, p a ∈ M.patch)
    {w : α → List S} (hw : Runs .nc C w) (hwe : ∀ᶠ a in C.l, J ≤ (w a).length)
    {B : α → ℕ} (hB : Runs .nc C B) (hBp : C.Poly B)
    (hBe : ∀ a, age J (w a) ≤ B a)
    (hm : Runs .nc C (fun a => gridSize b J (B a)))
    (hmp : C.Poly (fun a => gridSize b J (B a))) :
    ∃ y, RunsV .nc C y ∧ ∀ᶠ a in C.l,
      dist (y a) (N.target (gridSize b J (B a)) (w a) (p a)) ≤ dy (B a - b*age J (w a)) := by
  let m (a) := gridSize b J (B a)
  have hn : Runs .nc C (fun a => age J (w a)) := hw.length.sub (.const _)
  suffices hh : Reveal.Ready C b (fun a => age J (w a)) B
      (fun a i => L.update (m a) (letter c J (w a) i))
      (fun a i => N.target (m a) (word J (w a) i) (p a)) by
    obtain ⟨y, hy, he⟩ := Reveal.solve hh
    exact ⟨y, hy, he.mono fun _ ha => by simpa only [word, Nat.sub_self, List.drop_zero] using ha⟩
  refine ⟨(dim hm hmp).pi N.I, hn, hB, hBp,
    (hpe.and hwe).mono (fun a h' => reveal_valid H h'.1 h'.2 (hBe _) c), ?_, ?_⟩
  · have hw0 : Runs .nc C (fun a => word J (w a) 0) := hw.drop (hn.sub (.const 0))
    refine short (y := fun a v => N.target (m a) v (p a)) hw0 (J := J) (.of_forall ?_)
      (fun v => L.seed_run v hm hmp hp hpe)
    intro a
    rw [word, age, List.length_drop]
    omega
  · intro β D q e i hi _ y hy hys
    exact L.update_run (((hw.lift e).getElem?_list ((hn.lift e).sub hi.succ)).getD (.const c))
      (hm.lift e) (e.poly hmp) hy
      (hys.mono fun _ hh => mem_ball_zero_iff.mpr (hh.trans_lt H.room))

omit [Finite S] [Encode S] in
theorem recover (H : L.Parameters b J) (hp : p ∈ M.patch)
    {w : List S} (hw : J ≤ w.length) {m k : ℕ} (hm : k+1+d ≤ m)
    {y : N.Grid m} (hy : dist y (N.target m w p) ≤ dy (k+1+d))
    {i z} (hz : z ∈ N.inner i) :
    dist (N.truth w p i z) (N.read m y i z) ≤ dy k := by
  rw [dist_comm]
  apply (dist_triangle _ (N.read m (N.target m w p) i z) _).trans
  have hd := (N.read_dist y (N.target m w p) hz).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))
  have he := (L.interp hp m w hz).trans
    (mul_le_of_le_one_left (dy_pos _).le ((H.deep _ hw).trans (min_le_right ..)))
  have eq : 2^d * dy (k+1+d) = dy (k+1) := by
    rw [dy_add (k+1), mul_left_comm, show dy (Coord.d E) = (2^Coord.d E)⁻¹ from rfl,
      mul_inv_cancel₀ (by positivity), mul_one]
  rw [eq] at hd
  apply (add_le_add hd (he.trans (dy_anti ((Nat.le_add_right ..).trans hm)))).trans
  rw [Reveal.dy_succ, add_halves]

theorem long (H : L.Parameters b J) (c : S)
    {p : α → P} (hp : RunsR .nc C p) (hpe : ∀ᶠ a in C.l, p a ∈ M.patch)
    {w : α → List S} (hw : Runs .nc C w) (hwe : ∀ᶠ a in C.l, J ≤ (w a).length)
    {i z} (hz : RunsR .nc C z) (hze : ∀ᶠ a in C.l, z a ∈ N.inner i) :
    RunsR .nc C (fun a => N.truth (w a) (p a) i (z a)) := by
  apply RunsR.of_approx
  intro k
  let a0 (a) := (C.n a + 2)^k
  let B (a) := a0 a + 1 + d + age J (w a) + b * age J (w a)
  let m (a) := gridSize b J (B a)
  have hn : C.Poly (fun a => age J (w a)) := hw.polyLength.mono
    (.of_forall fun _ => Nat.sub_le ..)
  have hB : Runs .nc C B := by unfold B a0 age; nc
  have hBp : C.Poly B := by unfold B a0; nc
  have hm : Runs .nc C m := by unfold m gridSize; nc
  have hmp : C.Poly m := by unfold m gridSize; nc
  obtain ⟨y, hy, he⟩ := solve H c hp hpe hw hwe hB hBp (by intro a; unfold B; omega) hm hmp
  refine ⟨_, N.read_run hm hmp hy i hz hze, ?_⟩
  filter_upwards [hpe, hwe, he, hze] with a ha hw he hz
  exact recover H ha hw (k := a0 a) (m := m a) (by unfold m B gridSize; omega)
    (he.trans (dy_anti (by unfold B; omega))) hz

variable (L)

theorem on_disk
    {p : α → P} (hp : RunsR .nc C p) (hpe : ∀ᶠ a in C.l, p a ∈ M.patch)
    {w : α → List S} (hw : Runs .nc C w)
    {i z} (hz : RunsR .nc C z) (hze : ∀ᶠ a in C.l, z a ∈ N.inner i) :
    RunsR .nc C (fun a => N.truth (w a) (p a) i (z a)) := by
  have hd := hze.mono fun _ h => N.inner_disk _ h
  cases isEmpty_or_nonempty S with
  | inl h0 =>
    have eq : ∀ v : List S, v = [] := by
      intro v
      cases v with
      | nil => rfl
      | cons s _ => exact isEmptyElim s
    simp only [eq (w _)]
    exact L.truth_run [] i hp hz hpe hd
  | inr hc =>
    obtain ⟨b, J, H⟩ := L.parameters
    apply RunsR.cases ((Runs.const J).le hw.length)
    · exact long H hc.some (hp.on _) ((Ext.on C _).tendsto.eventually hpe)
        (hw.on _) C.mem_on (hz.on _) ((Ext.on C _).tendsto.eventually hze)
    · exact short (y := fun a v => N.truth v (p a) i (z a)) (hw.on _) (J := J)
        (C.mem_on.mono fun _ h => le_of_not_ge h)
        (fun v => ((L.truth_run v i hp hz hpe hd).on _).v)

/-! ## Global conclusion -/

theorem fast : M.Fast := by
  let s : NNReal := ⟨r/8, by est [N.pos]⟩
  refine ⟨s, show 0 < r/8 by est [N.pos], ?_⟩
  intro t α C w x hw hx he
  refine RunsR.of_locally hx.snd ((N.valid.domain t).cthickening (r := s)) ?_ ?_
  · exact fun _ hmem => he.mono fun _ ha =>
      subset_of_mem_nhdsSet hmem (thickening_subset_cthickening _ _ ha.2)
  intro z hz
  have hs : (s : ℝ) < r/4 := by change r/8 < _; est [N.pos]
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (cthickening_subset_thickening hs _ hz)
  obtain ⟨i, rfl, hc⟩ := N.cover t y hy
  refine ⟨ball (N.center i) (r/2), isOpen_ball.mem_nhds (mem_ball.mpr
    ((dist_triangle _ y _).trans_lt (by est [hd, hc]))), ?_⟩
  refine (L.on_disk (hx.fst.on _) ((Ext.on C _).tendsto.eventually
    (he.mono fun _ h => h.1)) (hw.on _) (hx.snd.cplx_ofReal.on _) (i := i) ?_).cplx_re.congr ?_
  · refine C.mem_on.mono fun _ hz => ?_
    rw [inner, mem_closedBall, Cplx.dist_ofReal]
    exact (mem_ball.mp hz).le
  · exact .of_forall fun _ => congrArg Cplx.re (N.realizes_truth _ _ i _)

end Engine
end Net

public theorem grammarSpec : Spec := by
  intro S T P E F _ _ _ _ _ _ _ _ _ _ _ _ M h
  obtain ⟨r, N, ⟨L⟩⟩ := exists_engine h
  exact L.fast

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar
