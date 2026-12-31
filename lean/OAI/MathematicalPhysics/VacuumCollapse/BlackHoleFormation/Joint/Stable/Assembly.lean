module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddlePatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Compact Cauchy stability in marked coordinates

Proof of `Stable.API`.

* Reduced: periodic reduced Einstein solver with Lipschitz dependence,
  on a neighborhood of any compact of a global sliced background. We only
  need stability about a single solution. Use a fixed box in one splitting,
  launching about an artificial periodic background that is not required to
  satisfy the constraints outside the box.
* Lens: fix a large compact box with room for the cones to the
  initial slice. The set whose cones have room is a stable lens; propagate
  constraints there. This uses compact causal stability in sliced
  coordinates (`TubeAPI.causal_closed`).
* Embeddings: obtain the required background in the coordinates of a temporal
  splitting. After evolution, a connected open comparison region is covered
  by one component of the lens, a partial development; embed by maximality.
  For the sequential form use diagonalization for smooth convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Joint.Stable
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Normed

section Reduced

open SmoothBranching.Middle SmoothBranching.PDE SmoothBranching.PDE.Ein

/-!
# Smooth reduced solver on compact patches

We need stability through *all* smooth orders on fixed neighborhoods, and
for smooth parameter families we also need local Lipschitz control. As
in `Middle.Patch`, reduce to the periodic reduced Einstein evolution
after scaling and wrapping, now using the smooth-order solver. We can
wrap the reference globally (temporal splitting).

For each datum, if a smooth periodic solution with the prescribed residual,
value and normal rate exists on a slightly larger slab than needed, pick
one. This selection works on an open neighborhood of the base datum. It
tracks *pairs*: if the data differ by little-o of a bounded scale (in smooth
convergence) and converge, the metrics also differ by little-o and
converge. This supplies Lipschitz control without studying the linearization.
-/

namespace Periodic

structure Reference (g : Met) : Prop where
  reg : ∀ x, Middle.Reg ∞ g x
  per : PerOn univ g

abbrev Field := V 3 → Mat 4 4

def Good (d : Field) : Prop :=
  IsPeriodic d ∧ ContDiff ℝ ∞ d ∧ ∀ x, (d x).IsSymm

structure Sol (g : Met) (I : Set ℝ) (d e : Field) (u : Met) : Prop where
  reg : ∀ x ∈ slab I, Middle.Reg ∞ u x
  per : PerOn I u
  eqn : EqOn (FΛ 0 (settings g) u) (FΛ 0 (settings g) g) (slab I)
  val : slice u 0 = d
  vel : slice (pd 0 u) 0 = e

variable {g : Met} {I : Set ℝ} {u v : Met} {d e : Field}

lemma Reference.cd (hg : Reference g) (p : V 4) :
    ContDiffAt ℝ ∞ (settings g) p :=
  (hg.reg p).settings_cd (k := ∞)

lemma Reference.sol (hg : Reference g) (I : Set ℝ) :
    Sol g I (slice g 0) (slice (pd 0 g) 0) g :=
  ⟨fun x _ => hg.reg x, hg.per.mono (subset_univ _), fun _ _ => rfl, rfl, rfl⟩

lemma Sol.mono (h : Sol g I d e u) {J} (hs : J ⊆ I) : Sol g J d e u :=
  ⟨fun x hx => h.reg x (hs hx), h.per.mono hs, fun _ hx => h.eqn (hs hx), h.val, h.vel⟩

variable [Ein.Evolution]

lemma Sol.unique (hg : Reference g) (hc : I.OrdConnected) (hz : 0 ∈ I)
    (h : Sol g I d e u) (k : Sol g I d e v) : EqOn u v (slab I) :=
  Evolution.unique_slab 0 hc hz
    (fun x _ => (hg.cd x).of_le (by decide))
    (fun x hx => (h.reg x hx).cd.of_le (by decide))
    (fun x hx => (k.reg x hx).cd.of_le (by decide))
    (fun x hx => (h.reg x hx).sliced)
    (fun x hx => (k.reg x hx).sliced)
    (h.eqn.trans k.eqn.symm) h.per (h.val.trans k.val.symm) (h.vel.trans k.vel.symm)

variable {ι : Type} {l : Filter ι} {w : ι → ℝ} {u : ι → Met} {u₀ : Met}
  {d e d' e' : ι → Field}

/-- Track perturbed initial jets about a varying solution, on a smaller slab. -/
lemma perturb (hg : Reference g) (ho : IsOpen I)
    {a b : ℝ} (hs : Icc a b ⊆ I) (hz : 0 ∈ Ioo a b)
    (h : ∀ᶠ i in l, Sol g I (d i) (e i) (u i))
    (ht : TendsCOn ∞ l u u₀ (slab I)) (hu₀ : ∀ x ∈ slab I, Sliced (u₀ x))
    (hd : ∀ᶠ i in l, Good (d' i)) (he : ∀ᶠ i in l, Good (e' i))
    (hw : Weight l w)
    (hv : ∀ x, Tracks ∞ l w d d' x)
    (hr : ∀ x, Tracks ∞ l w e e' x) :
    ∃ v : ι → Met, (∀ᶠ i in l, Sol g (Ioo a b) (d' i) (e' i) (v i)) ∧
      ∀ x ∈ slab (Ioo a b), Tracks ∞ l w u v x := by
  obtain ⟨hne, c, hc⟩ := hw
  have hb : ∀ᶠ i in l, (w i)⁻¹ ≠ 0 ∧ |(w i)⁻¹| ≤ |c| + 1 :=
    (hne.and (hc.abs.eventually (gt_mem_nhds (lt_add_one _)))).mono
      fun _ hi => ⟨inv_ne_zero hi.1, hi.2.le⟩
  refine (fun hyp => ?_) (Evolution.solve_smooth 0 (by decide) le_rfl (.inl rfl)
    ho hs hz (fun x _ => (hg.cd x).tendsCAt) ht hu₀ hb
    (r := fun _ => FΛ 0 (settings g) g) ?_ ?_ ?_ ?_ ?_ hd he ?_)
  · obtain ⟨v, hv, hv'⟩ := hyp
    refine ⟨v, ?_, ?_⟩
    · filter_upwards [hv'] with i hi
      obtain ⟨per, cd, sy, eq, val, vel⟩ := hi
      refine ⟨fun x hx => ?_, per, eq, val, vel⟩
      have hh := (isOpen_slab isOpen_Ioo).eventually_mem hx
      exact ⟨cd.contDiffAt hh, hh.mono sy⟩
    simp only [inv_inv] at hv
    exact hv
  · simp only [inv_inv]
    intro x _
    exact (hv x).congr ((tendsto_fst.eventually h).mono fun _ hj =>
      congrFun hj.val.symm _) (.of_forall fun _ => rfl)
  · simp only [inv_inv]
    intro x _
    exact (hr x).congr ((tendsto_fst.eventually h).mono fun _ hj =>
      congrFun hj.vel.symm _) (.of_forall fun _ => rfl)
  · intro x hx
    refine tendsCAt_fixed.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually h,
      tendsto_snd.eventually ((isOpen_slab ho).eventually_mem hx)] with j hj hm
    simp [hj.eqn hm]
    rfl
  · exact .of_forall fun _ => ⟨(Patch.per_settings hg.per).mono (subset_univ _),
      fun x _ => (hg.cd x).contDiffWithinAt⟩
  · exact h.mono fun _ hi => ⟨hi.per, fun _ hx => (hi.reg _ hx).sliced.isSymm⟩
  · exact .of_forall fun _ => ⟨(Patch.per_F hg.per).mono (subset_univ _),
      fun x _ => (FΛ_regular _ (hg.cd x) (hg.reg x).cd
        (hg.reg x).sliced.det_ne).contDiffWithinAt,
      fun x _ => FΛ_symm _ _ (hg.reg x).metric.eventually_isSymm⟩

abbrev rangeT (T : ℝ) := Ioo (-T) T

variable {T : ℝ} {v : ι → Met}

lemma tracks_sol (hg : Reference g)
    (h : ∀ᶠ i in l, Sol g (rangeT T) (d i) (e i) (u i))
    (ht : TendsCOn ∞ l u u₀ (slab (rangeT T))) (hu₀ : ∀ x ∈ slab (rangeT T), Sliced (u₀ x))
    (hd : ∀ᶠ i in l, Good (d' i)) (he : ∀ᶠ i in l, Good (e' i))
    (hw : Weight l w)
    (hv : ∀ x, Tracks ∞ l w d d' x)
    (hr : ∀ x, Tracks ∞ l w e e' x)
    (h' : ∀ᶠ i in l, Sol g (rangeT T) (d' i) (e' i) (v i)) :
    ∀ x ∈ slab (rangeT T), Tracks ∞ l w u v x := by
  intro x hx
  obtain ⟨t, hxt, htT⟩ := exists_between (abs_lt.mpr (show x 0 ∈ rangeT T from hx))
  have hz : 0 ∈ rangeT t := abs_lt.mp (by simpa using lt_of_le_of_lt (abs_nonneg _) hxt)
  have hs := Icc_subset_Ioo (neg_lt_neg htT) htT
  obtain ⟨k, hk, ht⟩ := perturb hg isOpen_Ioo hs hz h ht hu₀ hd he hw hv hr
  have hx' : x ∈ slab (rangeT t) := abs_lt.mp hxt
  refine (ht x hx').congr (.of_forall fun _ => rfl) ?_
  filter_upwards [tendsto_fst.eventually hk, tendsto_fst.eventually h',
    tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).eventually_mem hx')] with j hj hj' hm
  exact hj.unique hg ordConnected_Ioo hz (hj'.mono (Ioo_subset_Icc_self.trans hs)) hm

variable {d₀ e₀ : Field}

lemma pair_sol (hg : Reference g)
    (h : ∀ᶠ i in l, Sol g (rangeT T) (d i) (e i) (u i))
    (h' : ∀ᶠ i in l, Sol g (rangeT T) (d' i) (e' i) (v i))
    (h₀ : Sol g (rangeT T) d₀ e₀ u₀)
    (hd : ∀ᶠ i in l, Good (d i)) (he : ∀ᶠ i in l, Good (e i))
    (hd' : ∀ᶠ i in l, Good (d' i)) (he' : ∀ᶠ i in l, Good (e' i))
    (hw : Weight l w)
    (hv : ∀ x, Pair ∞ l w d d' d₀ x)
    (hr : ∀ x, Pair ∞ l w e e' e₀ x) :
    ∀ x ∈ slab (rangeT T), Pair ∞ l w u v u₀ x := by
  have hu₀ x hx := (h₀.reg x hx).sliced
  have ht : TendsCOn ∞ l u u₀ (slab (rangeT T)) := by
    have cd x hx := (h₀.reg x hx).cd.tendsCAt (l := l)
    have tr := tracks_sol hg (.of_forall fun _ => h₀) cd hu₀ hd he weight_one
      (fun x => tracks_one (hv x).left.contDiffAt.tendsCAt (hv x).left)
      (fun x => tracks_one (hr x).left.contDiffAt.tendsCAt (hr x).left) h
    exact fun x hx => (tr x hx).tends weight_one (cd x hx)
  intro x hx
  have tr := tracks_sol hg h ht hu₀ hd' he' hw (fun x => (hv x).track)
    (fun x => (hr x).track) h' x hx
  exact ⟨ht x hx, tr.tends hw (ht x hx), tr⟩

end Periodic

/-! ## Patch solver -/

structure Base (d : Data) (g : Met) : Prop where
  smooth : d.SmoothVac
  reg : ∀ x, Middle.Reg ∞ g x
  neg : ∀ x, g x 0 0 < 0
  ricci : ∀ x, Coord.ricci g x = 0
  init : Coord.sliceData g 0 = d

/-- Solution selector on a relative neighborhood of the datum d₀. -/
structure Solver (d₀ : Data) (g : Met) (U : Set (V 4)) where
  domain : Set Data
  sol : Data → Met
  base_mem : d₀ ∈ domain
  eventually {ι : Type} {l : Filter ι} {d : ι → Data} :
    TendsCOn ∞ l d d₀ univ → (∀ᶠ i in l, (d i).SmoothVac) → ∀ᶠ i in l, d i ∈ domain
  self_eq : EqOn (sol d₀) g U
  solves {d} : d ∈ domain →
    ∀ x ∈ U, Middle.Reg ∞ (sol d) x ∧ Reduced g (sol d) d x
  pair {ι : Type} {l : Filter ι} {w : ι → ℝ} {a b : ι → Data} {c : Data} :
    Weight l w → (∀ x, Pair ∞ l w a b c x) →
    (∀ᶠ i in l, a i ∈ domain) → (∀ᶠ i in l, b i ∈ domain) → c ∈ domain →
    ∀ x ∈ U, Pair ∞ l w (sol ∘ a) (sol ∘ b) (sol c) x

variable {d₀ : Data} {g : Met} {U : Set (V 4)}
  {ι : Type} {l : Filter ι} {w : ι → ℝ}

lemma pair_pre {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ι → E → F} {c : E → F} {f : G → E} {x : G}
    (hf : ContDiffAt ℝ ∞ f x) (h : Pair ∞ l w a b c (f x)) :
    Pair ∞ l w (fun i => a i ∘ f) (fun i => b i ∘ f) (c ∘ f) x :=
  ⟨hf.tendsCAt.andThen h.left, hf.tendsCAt.andThen h.right, hf.tendsCAt.andThen h.track⟩

lemma Solver.tends (s : Solver d₀ g U) {a : ι → Data} (ha : TendsCOn ∞ l a d₀ univ)
    (hm : ∀ᶠ i in l, a i ∈ s.domain) (ho : IsOpen U) :
    TendsCOn ∞ l (s.sol ∘ a) g U := by
  intro x hx
  have h := s.pair weight_one (fun x => Pair.refl (ha x trivial)) hm hm s.base_mem x hx
  exact h.left.congr (.of_forall fun _ => rfl)
    ((ho.eventually_mem hx).mono fun _ hy => s.self_eq hy)

section
variable [CauchyAPI]

lemma Base.value_sliced (h : Base d₀ g) {d : Data} (hd : d.SmoothVac) (x) :
    Sliced (value g d x) := by
  unfold value
  refine sliced_of_sliceMetric (CauchyAPI.isSymm_assemble _ (hd.vac x).pos.isSymm) ?_
    (u := Pi.single 0 1) ?_
  · rw [CauchyAPI.sliceMetric_assemble]
    exact (hd.vac x).pos
  · simp [bil, CauchyAPI.assemble_zero]
    exact h.neg _

lemma Base.pair (h : Base d₀ g) {a b : ι → Data} {c : Data} (hc : c.SmoothVac)
    {x} (hp : Pair ∞ l w a b c x) :
    Pair ∞ l w (fun i => value g (a i)) (fun i => value g (b i)) (value g c) x ∧
    Pair ∞ l w (fun i => rate g (a i)) (fun i => rate g (b i)) (rate g c) x := by
  have hg := h.reg (tx 0 x)
  have hr := (hg.cd.tendsCAt (l := l)).mid_slice.post (g := fun m => m 0)
    (contDiffAt_pi.mpr (contDiffAt_id.matrix_elem _))
  have hv : Pair ∞ l w (fun i => value g (a i)) (fun i => value g (b i)) (value g c) x :=
    ((Pair.refl hr).prod (hp.post contDiffAt_fst le_rfl)).post
      CauchyAPI.contDiff_assemble.contDiffAt le_rfl
  have ht := ((hg.settings_cd (k := ∞)).tendsCAt (l := l)).mid_slice
  have hk := hp.post contDiffAt_snd le_rfl
  have h0 : Pair ∞ l w (fun _ _ => (0 : V 4)) _ _ x := Pair.refl tendsCAt_fixed
  exact ⟨hv, ((Pair.refl ht).prod (hv.prod ((hv.grad (k := ∞)).prod (hk.prod h0)))).post
    (CauchyAPI.contDiffAt_velocityJet (h.value_sliced hc x)) le_rfl⟩

end

lemma Base.reg₃ (h : Base d₀ g) (x) : Middle.Reg 3 g x := (h.reg x).of_le (by decide)

open Periodic

private lemma wrap_good [CauchyAPI] (h : Base d₀ g)
    {ψ : V 3 → V 3} (per : IsPeriodic ψ) (cd : ContDiff ℝ ∞ ψ)
    {d : Data} (hd : d.SmoothVac) :
    Good (value g d ∘ ψ) ∧ Good (rate g d ∘ ψ) := by
  have hp x := h.pair hd (Pair.refl (w := fun _ => 1)
    (hd.cd.contDiffAt.tendsCAt (x := x) (l := pure ())))
  refine ⟨⟨per.comp _, ?_, fun _ => (h.value_sliced hd _).isSymm⟩, ⟨per.comp _, ?_, ?_⟩⟩
  · exact (contDiff_iff_contDiffAt.mpr fun x => (hp x).1.left.contDiffAt).comp cd
  · exact (contDiff_iff_contDiffAt.mpr fun x => (hp x).2.left.contDiffAt).comp cd
  · exact fun _ => CauchyAPI.isSymm_velocity _ _ _ (hd.vac _).symm

private lemma wrap_reduced [CauchyAPI] [Reduction] (h : Base d₀ g)
    {ψ : V 3 → V 3} {d : Data} {u : Met} {I : Set ℝ}
    (hu : Sol (g ∘ Patch.wrap ψ) I (value g d ∘ ψ) (rate g d ∘ ψ) u)
    {x : V 4} (hx : x ∈ slab I) (hψ : ψ =ᶠ[𝓝 (sp x)] id) :
    Reduced g u d x := by
  have hm := (hu.reg x hx).of_le (m := 3) (by decide)
  refine ⟨h.reg₃ x, hm, ?_, ?_⟩
  · have he : g ∘ Patch.wrap ψ =ᶠ[𝓝 x] g := by
      filter_upwards [continuous_sp.continuousAt.eventually hψ] with y hy
      simp [Patch.wrap, hy]
    have hs := settings_congr he
    rw [FΛ_congr 0 hs.symm .rfl, hu.eqn hx, FΛ_congr 0 hs he]
    simpa [h.ricci] using residual_neg (h.reg₃ x)
  · intro hx0
    refine meets_of_start ?_ ?_ ?_
    · rwa [← hx0, tx_sp]
    · rw [hu.val]
      exact hψ.mono fun _ => congrArg _
    · rw [hu.vel, Function.comp_apply, hψ.self_of_nhds]; rfl

private lemma solve_small [Ein.Evolution] [CauchyAPI] [Reduction] (h : Base d₀ g)
    {T : ℝ} (hz : 0 ∈ rangeT T) (hu : U ⊆ slab (rangeT T))
    (hb : ∀ x ∈ U, ‖sp x‖ < 1 / 4) :
    Nonempty (Solver d₀ g U) := by
  obtain ⟨ψ, per, cd, -, eq⟩ := exists_contDiff_periodic_local_id_ball 0
    (show (1 : ℝ)/4 < 1/2 by norm_num) zero_lt_one (by norm_num)
  have near x (hx : x ∈ U) : ψ =ᶠ[𝓝 (sp x)] id :=
    (Metric.isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr (hb x hx))).mono
      fun _ hy => eq (Metric.ball_subset_closedBall hy)
  let G := g ∘ Patch.wrap ψ
  have hg : Reference G := by
    refine ⟨fun x => ⟨(h.reg _).cd.comp x (Patch.wrap_cd cd).contDiffAt,
      .of_forall fun _ => (h.reg _).sliced⟩, Patch.wrap_per per g⟩
  let v d := value g d ∘ ψ
  let r d := rate g d ∘ ψ
  have hvd : ∀ {d : Data}, d.SmoothVac → Good (v d) :=
    fun {_} hd => (wrap_good h per cd hd).1
  have hrd : ∀ {d : Data}, d.SmoothVac → Good (r d) :=
    fun {_} hd => (wrap_good h per cd hd).2
  have eqG t x : G (tx t x) = g (tx t (ψ x)) := by simp [G, Patch.wrap]
  have base I : Sol G I (v d₀) (r d₀) G := by
    refine { hg.sol I with val := ?_, vel := ?_ }
    · rw [← h.init]
      exact funext fun x => (eqG _ x).trans (h.reg₃ _).start.1
    rw [← h.init]
    funext x
    refine Eq.trans ?_ (h.reg₃ _).start.2
    have hh := hasDerivAt_tx_left ((hg.reg (tx 0 x)).cd.differentiableAt (by decide))
    simp only [eqG] at hh
    exact hh.unique (hasDerivAt_tx_left (h.reg₃ _).diff)
  let P d := Sol G (rangeT T) (v d) (r d)
  let D := {d : Data | d.SmoothVac ∧ ∃ u, P d u}
  have h₀ : d₀ ∈ D := ⟨h.smooth, _, base _⟩
  choose! sol hs using show ∀ d ∈ D, ∃ u, P d u from fun _ hd => hd.2
  refine ⟨D, sol, h₀, ?_, ?_, ?_, ?_⟩
  · intro α l d ht hd
    have hh x := h.pair h.smooth (show Pair ∞ l (fun _ => 1) (fun _ => d₀) d d₀ x from
      let k := ht x trivial
      ⟨k.contDiffAt.tendsCAt, k, tracks_one k.contDiffAt.tendsCAt k⟩)
    obtain ⟨u, hu, -⟩ := perturb hg isOpen_univ (subset_univ _) hz
      (.of_forall fun _ => base _)
      (fun x _ => (hg.reg x).cd.tendsCAt) (fun x _ => (hg.reg x).sliced)
      (hd.mono fun _ => hvd) (hd.mono fun _ => hrd) weight_one
      (fun _ => (pair_pre cd.contDiffAt (hh _).1).track)
      (fun _ => (pair_pre cd.contDiffAt (hh _).2).track)
    exact (hd.and hu).mono fun _ hi => ⟨hi.1, _, hi.2⟩
  · intro x hx
    have he := Sol.unique hg ordConnected_Ioo hz (hs _ h₀) (base _) (hu hx)
    simpa [G, Patch.wrap, (near _ hx).self_of_nhds] using he
  · exact fun {_} hd x hx =>
      ⟨(hs _ hd).reg x (hu hx), wrap_reduced h (hs _ hd) (hu hx) (near _ hx)⟩
  · intro α l w a b c hw hp ha hb hc x hx
    have hh y := h.pair hc.1 (hp y)
    exact pair_sol hg (ha.mono fun _ => hs _) (hb.mono fun _ => hs _) (hs _ hc)
      (ha.mono fun _ i => hvd i.1) (ha.mono fun _ i => hrd i.1)
      (hb.mono fun _ i => hvd i.1) (hb.mono fun _ i => hrd i.1)
      hw (fun _ => pair_pre cd.contDiffAt (hh _).1) (fun _ => pair_pre cd.contDiffAt (hh _).2)
      x (hu hx)

private lemma tends_zoom {a : ι → Data} {c : Data} (R : ℝ) {x}
    (h : TendsCAt ∞ l a c (R • x)) :
    TendsCAt ∞ l (fun i => (a i).zoom R) (c.zoom R) x :=
  let cd : ContDiffAt ℝ ∞ (fun y => R • y) x := (contDiffAt_const (c := R)).smul contDiffAt_id
  (cd.tendsCAt.andThen h).post (g := fun p => (p.1, R • p.2))
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := R)).smul contDiffAt_snd))

section
variable [CurvatureAPI] [SecondAPI]

private lemma Base.scaled (h : Base d₀ g) {R} (hR : 0 < R) : Base (d₀.zoom R) (scale R g) where
  smooth := h.smooth.zoom R
  reg _ := (h.reg _).scale hR
  neg x := by
    rw [scale_entry, show axis R 0 = 1 by rfl, one_mul, mul_one]
    exact mul_neg_of_pos_of_neg (by positivity) (h.neg _)
  ricci x := by
    rw [ricci_scale hR ((h.reg _).of_le (by decide)), h.ricci]
    simp [pull]
  init := by
    rw [← h.init]
    exact funext fun _ => scale_data hR ((h.reg _).of_le (by decide))

/-- Evolution on any chosen bounded set (before propagating constraints). -/
theorem Base.exists_solver [Ein.Evolution] [Reduction] [CauchyAPI]
    (h : Base d₀ g) (hb : Bornology.IsBounded U) :
    Nonempty (Solver d₀ g U) := by
  have hk := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨c, hc⟩ := hk.bddAbove_image continuous_sp.norm.continuousOn
  obtain ⟨R, hR, hRc⟩ := show ∃ R, 0 < R ∧ 4*c < R by
    simpa only [max_lt_iff] using exists_gt (max 0 (4*c))
  let U' := Static.dil R⁻¹ '' U
  have hsp : ∀ p ∈ U', ‖sp p‖ < 1 / 4 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Static.sp_dil, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
      inv_mul_lt_iff₀ hR]
    have hz : ‖sp p‖ ≤ c := hc (mem_image_of_mem _ (subset_closure hp))
    linarith only [hz, hRc]
  obtain ⟨T, hT⟩ := hk.bddAbove_image (continuous_apply (0 : Fin 4)).abs.continuousOn
  obtain ⟨t, ht⟩ := exists_gt (max 0 T)
  obtain ⟨ht, htT⟩ := max_lt_iff.mp ht
  have hs : U' ⊆ slab (rangeT t) := by
    rintro _ ⟨p, hp, rfl⟩
    change p 0 ∈ rangeT t
    exact abs_lt.mp (lt_of_le_of_lt (hT (mem_image_of_mem _ (subset_closure hp))) htT)
  obtain ⟨s⟩ := solve_small (h.scaled hR) ⟨neg_lt_zero.mpr ht, ht⟩ hs hsp
  refine ⟨{d | d.zoom R ∈ s.domain}, fun d => scale R⁻¹ (s.sol (d.zoom R)),
    s.base_mem, ?_, ?_, ?_, ?_⟩
  · intro α l d ht hd
    exact s.eventually (fun _ _ => tends_zoom R (ht _ trivial)) (hd.mono fun _ hi => hi.zoom R)
  · intro x hx
    refine Eq.trans ?_ (congrFun (inv_scale hR g) x)
    rw [scale_eq_comp, scale_eq_comp R⁻¹]
    exact congrArg (scaler R⁻¹) (s.self_eq (mem_image_of_mem _ hx))
  · intro d hd x hx
    obtain ⟨hreg, hred⟩ := s.solves hd _ (mem_image_of_mem _ hx)
    refine ⟨hreg.scale (inv_pos.mpr hR), ?_⟩
    simpa only [inv_scale hR, zoom_inv hR] using hred.scale (inv_pos.mpr hR)
  · intro α l w a b c hw hp ha hb hc x hx
    have hz y : Pair ∞ l w (fun i => (a i).zoom R) (fun i => (b i).zoom R) (c.zoom R) y :=
      ⟨tends_zoom R (hp _).left, tends_zoom R (hp _).right, (hp _).track.zoom R⟩
    have hh := s.pair hw hz ha hb hc _ (mem_image_of_mem _ hx)
    exact ⟨tends_scale _ hh.left, tends_scale _ hh.right, hh.track.scaleMet _⟩

end

/-! ## Lipschitz dependence -/
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma jet_pair {a b : ι → E → F} {c : E → F} {x y : ι → E} {z : E}
    (hp : Pair ∞ l w a b c z) (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z))
    (he : Tendsto (fun i => w i • (y i - x i)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => w i •
      (iteratedFDeriv ℝ k (b i) (y i) - iteratedFDeriv ℝ k (a i) (x i))) l (𝓝 0) := by
  have hk : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have ht := TendsCAt.tendsto_jet hp.track k hk.le
  rw [iteratedFDeriv_zero] at ht
  have h := (hp.right.iteratedFDeriv_right (k := k) (by
    rw [add_comm]; exact add_le_add_left hk.le 1)).tendsto_smul_sub hx hy he
  rw [map_zero] at h
  have hs := h.add (ht.comp (tendsto_id.prodMk hx))
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [(tendsto_id.prodMk hx).eventually (hp.left.eventually_contDiffAt hk.le hk.ne),
    (tendsto_id.prodMk hx).eventually (hp.right.eventually_contDiffAt hk.le hk.ne)] with i ha hb
  change _ + iteratedFDeriv ℝ k (w i • (b i - a i)) (x i) = _
  simp only [id_eq] at ha hb
  rw [iteratedFDeriv_const_smul_apply (f := b i - a i) (hb.sub ha), iteratedFDeriv_sub_apply hb ha,
    ← smul_add, sub_add_sub_cancel]

private lemma lip_of_tracks {f : E → F} {S : Set E}
    (ht : ∀ z ∈ S, ∀ (x y : ℕ → E) (w : ℕ → ℝ),
      Tendsto x atTop (𝓝 z) → Tendsto y atTop (𝓝 z) → Weight atTop w →
      Tendsto (fun i => w i • (y i - x i)) atTop (𝓝 0) →
      Tendsto (fun i => w i • (f (y i) - f (x i))) atTop (𝓝 0)) :
    LocallyLipschitzOn S f := by
  intro z hz
  by_contra! h
  let N (i : ℕ) : ℝ := i + 1
  have hp i : 0 < N i := by unfold N; positivity
  have bad (i : ℕ) :
      ∃ y x, dist y z ≤ (1/N i)^2 ∧ dist x z ≤ (1/N i)^2 ∧
      N i * dist y x < dist (f y) (f x) := by
    by_contra! k
    exact h ⟨N i, (hp i).le⟩ _ (mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z (pow_pos (one_div_pos.mpr (hp i)) 2)))
      (.of_dist_le_mul fun _ hy _ hx => k _ _ hy hx)
  choose y x hy hx hb using bad
  let w i := (N i * dist (y i) (x i))⁻¹
  have hd i : 0 < dist (y i) (x i) := by
    refine dist_pos.mpr fun e => ?_
    simpa [e] using hb i
  have hw i : 0 < w i := inv_pos.mpr (mul_pos (hp i) (hd i))
  have t : Tendsto (fun i => 1 / N i) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 := t.pow 2
  rw [zero_pow (by decide)] at t2
  have tp := t.add t
  rw [zero_add] at tp
  have hw' : Weight atTop w := by
    refine ⟨.of_forall fun i => (hw i).ne', 0,
      squeeze_zero (fun i => inv_nonneg.mpr (hw i).le) ?_ tp⟩
    · intro i
      rw [show (w i)⁻¹ = _ from inv_inv _]
      calc
        _ ≤ N i * ((1/N i)^2 + (1/N i)^2) := mul_le_mul_of_nonneg_left
          ((dist_triangle_right _ _ z).trans (add_le_add (hy i) (hx i))) (hp i).le
        _ = _ := by have := hp i; field_simp
  have hh : Tendsto (fun i => w i • (y i - x i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) t
    rw [norm_smul, Real.norm_of_nonneg (hw i).le, ← dist_eq_norm_sub]
    have := hd i
    have := hp i
    unfold w
    field_simp
    exact le_rfl
  have he := ht z hz x y w
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hx t2))
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hy t2))
    hw' hh
  obtain ⟨i, hi⟩ := (he.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hw i).le, ← dist_eq_norm_sub] at hi
  have he := (inv_mul_lt_iff₀ (mul_pos (hp i) (hd i))).mp hi
  rw [mul_one] at he
  exact he.not_gt (hb i)

end

lemma Solver.lip (s : Solver d₀ g U) {n : ℕ} {S : Set (V n)} (ho : IsOpen S)
    {d : V n → Data} (hd : ContDiffOn ℝ ∞ (Function.uncurry d) (S ×ˢ univ))
    (hm : MapsTo d S s.domain) (k : ℕ) :
    LocallyLipschitzOn (S ×ˢ U) fun z => iteratedFDeriv ℝ k (s.sol (d z.1)) z.2 := by
  refine lip_of_tracks fun z hz x y w hx hy hw he => ?_
  have hp u : Pair ∞ atTop w (fun i => d (x i).1) (fun i => d (y i).1) (d z.1) u := by
    have h₁ : Pair ∞ atTop w (fun i _ => (x i).1) (fun i _ => (y i).1) (fun _ => z.1) u :=
      ⟨tendsCAt_const hx.fst_nhds, tendsCAt_const hy.fst_nhds, tendsCAt_const he.fst_nhds⟩
    exact (h₁.prod (.refl contDiffAt_id.tendsCAt)).post
      (hd.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hz.1, trivial⟩)) le_rfl
  have hv := (ho.eventually_mem hz.1).mono (show ∀ a ∈ S, d a ∈ s.domain from fun _ h => hm h)
  exact jet_pair
    (s.pair hw hp (hx.fst_nhds.eventually hv) (hy.fst_nhds.eventually hv) (hm hz.1) _ hz.2)
    hx.snd_nhds hy.snd_nhds he.snd_nhds k

end Reduced

section Lens

open SmoothBranching.Middle SmoothBranching.PDE SmoothBranching.PDE.Ein SmoothBranching.Lor

/-!
# A stable lens

Work inside a large compact box K. Retain points whose causal cones
back to time zero stay inside (do not touch the boundary of) K. This
forms an open region with Cauchy zero slice; the compact cone provides
the dependence set for constraint propagation.

This region can be made to cover any compact of a background development
with temporal splitting coordinates, and will continue to cover it under
perturbation by closedness of causal reachability in K under metric limits.
-/

/-- Points to be checked, going back to time zero. -/
def Reach (g : Met) (K : Set (V 4)) (x y : V 4) : Prop :=
  (0 ≤ y 0 ∧ (ofSlice g).Causal K y x) ∨
  (y 0 ≤ 0 ∧ (ofSlice g).Causal K x y)

def lens (g : Met) (K : Set (V 4)) : Set (V 4) :=
  {x | x ∈ interior K ∧ ∀ y, Reach g K x y → y ∈ interior K}

/-- Regularity on the ambient box. -/
structure Box (g : Met) (K : Set (V 4)) : Prop where
  reg : ∀ x ∈ K, Middle.Reg ∞ g x

variable {g : Met} {K : Set (V 4)} {x y z : V 4}

lemma lens_subset : lens g K ⊆ K := fun _ hx => interior_subset hx.1

lemma Reach.mem (h : Reach g K x y) : y ∈ K := by
  rcases h with h | h
  · exact h.2.left_mem
  · exact h.2.right_mem

lemma Box.reg' (hg : Box g K) : ∀ x ∈ K, Bichar.Regular g x :=
  fun _ hx => ⟨(hg.reg _ hx).cd.of_le (by decide), (hg.reg _ hx).ev⟩

section Stability

variable [Geometry.TubeAPI] {ι : Type} {l : Filter ι} {G : ι → Met}

lemma reach_limit (hK : IsCompact K) (hg : Box g K) (ht : TendsCOn ∞ l G g K)
    (hr : ∀ᶠ i in l, Box (G i) K)
    {p q : ι → V 4} (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y))
    (h : ∃ᶠ i in l, Reach (G i) K (p i) (q i)) :
    Reach g K x y := by
  have c {a b : ι → V 4} {v w} (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 w))
      (h : ∃ᶠ i in l, (ofSlice (G i)).Causal K (a i) (b i)) :
      (ofSlice g).Causal K v w := by
    have := frequently_iff_neBot.mp h
    exact Geometry.TubeAPI.causal_closed hK hg.reg'
      ((hr.mono (fun _ => Box.reg')).filter_mono inf_le_left)
      (TendsCOn.tendstoLocallyUniformlyOn (fun _ hx => (ht _ hx).filter_mono inf_le_left))
      (mem_inf_of_right (mem_principal_self _))
      (ha.mono_left inf_le_left) (hb.mono_left inf_le_left)
  have hy := (continuous_apply 0).continuousAt.tendsto.comp hq
  rcases frequently_or_distrib.mp h with h | h
  · exact .inl ⟨isClosed_Ici.mem_of_frequently_of_tendsto (h.mono fun _ hi => hi.1) hy,
      c hq hp (h.mono fun _ hi => hi.2)⟩
  · exact .inr ⟨isClosed_Iic.mem_of_frequently_of_tendsto (h.mono fun _ hi => hi.1) hy,
      c hp hq (h.mono fun _ hi => hi.2)⟩

lemma lens_stable (hK : IsCompact K) (hg : Box g K) (ht : TendsCOn ∞ l G g K)
    (hr : ∀ᶠ i in l, Box (G i) K)
    (hx : x ∈ lens g K) {p : ι → V 4} (hp : Tendsto p l (𝓝 x)) :
    ∀ᶠ i in l, p i ∈ lens (G i) K := by
  have h : ∀ᶠ i in l, ∀ y ∈ K, Reach (G i) K (p i) y → y ∈ interior K := by
    refine hK.eventually_forall_within fun y _ => ?_
    have hy : Tendsto Prod.snd (l ×ˢ 𝓝[K] y) (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    by_contra! hf
    have hh := reach_limit hK hg (fun _ hv => (ht _ hv).reindex tendsto_fst)
      (tendsto_fst.eventually hr) (hp.comp tendsto_fst) hy (hf.mono fun _ hi => hi.1)
    exact hf ((hy.eventually (isOpen_interior.eventually_mem (hx.2 _ hh))).mono
      fun _ hi hn => hn.2 hi)
  filter_upwards [hp.eventually (isOpen_interior.eventually_mem hx.1), h] with i hi k
  exact ⟨hi, fun y hy => k y hy.mem hy⟩

lemma isOpen_lens (hK : IsCompact K) (hg : Box g K) : IsOpen (lens g K) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => lens_stable hK hg
    (fun _ hv => (hg.reg _ hv).cd.tendsCAt) (.of_forall fun _ => hg) hx tendsto_id

lemma lens_stable_compact (hK : IsCompact K) (hg : Box g K) (ht : TendsCOn ∞ l G g K)
    (hr : ∀ᶠ i in l, Box (G i) K)
    {L} (hc : IsCompact L) (hs : L ⊆ lens g K) :
    ∀ᶠ i in l, L ⊆ lens (G i) K :=
  (hc.eventually_forall_within (fun _ hx =>
    lens_stable hK hg (fun _ hv => (ht _ hv).reindex tendsto_fst)
      (tendsto_fst.eventually hr) (hs hx) (tendsto_snd.mono_right nhdsWithin_le_nhds))).mono
        fun _ h _ => h _

lemma compact_reach (hK : IsCompact K) (hg : Box g K) (x) :
    IsCompact {y | Reach g K x y} := by
  refine hK.of_isClosed_subset (isClosed_of_closure_subset fun y hy => ?_) (fun _ => Reach.mem)
  exact reach_limit hK hg (fun _ hx => (hg.reg _ hx).cd.tendsCAt) (.of_forall fun _ => hg)
    tendsto_const_nhds tendsto_id (mem_closure_iff_frequently.mp hy)

end Stability

lemma Box.good (hg : Box g K) : (ofSlice g).GoodOn K :=
  goodOn_ofSlice (fun _ hx => (hg.reg _ hx).sliced)
    (fun _ hx => (hg.reg _ hx).cd.continuousAt.continuousWithinAt)

lemma Box.temporal (hg : Box g K) : (ofSlice g).TemporalOn (fun x => x 0) K :=
  temporalOn_ofSlice fun _ hx => (hg.reg _ hx).sliced

lemma Reach.refl (hx : x ∈ K) : Reach g K x x :=
  (le_total 0 (x 0)).imp (fun h => ⟨h, .refl hx⟩) (fun h => ⟨h, .refl hx⟩)

variable [PathTheory]

lemma Box.eq (hg : Box g K) (hc : (ofSlice g).Causal K x y) (he : y 0 ≤ x 0) : x = y :=
  by_contra fun h => he.not_gt (PathTheory.temporal_lt_causal hc hg.good hg.temporal h)

lemma Reach.trans (hg : Box g K) (h : Reach g K x y) (k : Reach g K y z) :
    Reach g K x z := by
  rcases h with h|h <;> rcases k with k|k
  · exact .inl ⟨k.1, k.2.trans h.2⟩
  · rw [← hg.eq k.2 (k.1.trans h.1)]
    exact .inl h
  · rw [hg.eq k.2 (h.1.trans k.1)]
    exact .inr h
  · exact .inr ⟨k.1, h.2.trans k.2⟩

lemma reach_lens (hg : Box g K) (hx : x ∈ lens g K) :
    {y | Reach g K x y} ⊆ lens g K :=
  fun _ hy => ⟨hx.2 _ hy, fun _ hz => hx.2 _ (Reach.trans hg hy hz)⟩

/-- Short straight steps. -/
lemma Box.steps (hg : Box g K) (hx : x ∈ interior K)
    {v : V 4} (hv : 0 < v 0) (ht : bil (g x) v v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (ofSlice g).Causal K x (x + t • v) ∧
      (ofSlice g).Causal K (x - t • v) x := by
  let q (t : ℝ) := x + t • v
  have d t : HasDerivAt q v t := by
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const v).const_add x
  have h₀ : q 0 = x := by simp [q]
  have hq : Tendsto q (𝓝 0) (𝓝 x) := h₀ ▸ (d 0).continuousAt
  have hk := mem_interior_iff_mem_nhds.mp hx
  have hb : ContinuousAt (fun y => bil (g y) v v) x :=
    (hg.reg _ (interior_subset hx)).cd.continuousAt.bil continuousAt_const continuousAt_const
  have h : ∀ᶠ t in 𝓝 0, q t ∈ K ∧ bil (g (q t)) v v < 0 :=
    hq.eventually ((eventually_mem_set.mpr hk).and (hb.eventually (gt_mem_nhds ht)))
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h
  have step {a b} (ha : -r < a) (hb : b < r) (hab : a ≤ b) :
      (ofSlice g).Causal K (q a) (q b) := by
    have hm t (ht : t ∈ Icc a b) := @hs t (by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)
    refine .of_deriv hab (fun t _ => (d t).differentiableAt)
      (fun t ht => (hm t ht).1) (fun t ht => ?_)
    rw [(d t).deriv]
    exact (hg.reg _ (hm t ht).1).sliced.causal_iff.mpr ⟨(hm t ht).2.le, hv.le⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  constructor
  · simpa [q] using step (neg_lt_zero.mpr hr) ht.2 ht.1.le
  · simpa [q, sub_eq_add_neg] using step (neg_lt_neg ht.2) hr (neg_nonpos.mpr ht.1.le)

lemma depends [Geometry.TubeAPI] (hK : IsCompact K) (hg : Box g K) :
    Depends g (lens g K) {x | x 0 = 0} := by
  intro x hx
  refine ⟨_, compact_reach hK hg x, Reach.refl (lens_subset hx), reach_lens hg hx, 0,
    fun y hy => ?_⟩
  rcases lt_trichotomy 0 (y 0) with hp | he | hn
  · refine .inl (.inl ⟨hp, fun v hv ht => ?_⟩)
    have c : Continuous (fun t : ℝ => (y - t • v) 0) := by fun_prop
    filter_upwards [hg.steps (hx.2 y hy) hv ht,
      ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (le_mem_nhds (by simpa using hp))] with t h hh
    exact Reach.trans hg hy (.inl ⟨hh, h.2⟩)
  · exact .inr he.symm
  · refine .inl (.inr ⟨hn, fun v hv ht => ?_⟩)
    have c : Continuous (fun t : ℝ => (y + t • v) 0) := by fun_prop
    filter_upwards [hg.steps (hx.2 y hy) hv ht,
      ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (ge_mem_nhds (by simpa using hn))] with t h hh
    exact Reach.trans hg hy (.inr ⟨hh, h.1⟩)

lemma lens_cauchy [Geometry.TubeAPI] [LimitAPI] (hK : IsCompact K) (hg : Box g K) :
    (ofSlice g).Cauchy (lens g K) {x | x ∈ lens g K ∧ x 0 = 0} where
  subset _ hx := hx.1
  acausal := by
    intro a ha b hb x hax hxb
    refine hg.eq (hax.mono lens_subset) ?_
    simpa only [ha.2, hb.2] using (hxb.mono lens_subset).temporal_le hg.temporal
  meets := by
    intro p hp
    have hs := LimitAPI.stronglyCausal hg.temporal hg.good
    have hm : MapsTo p univ K := fun t _ => lens_subset (hp.mem t)
    have hc := compact_reach hK hg (p 0)
    have hr := reach_lens hg (hp.mem 0)
    have lo : ∃ t, p t 0 < 0 := by
      by_contra! h
      have he := LimitAPI.tendsto_lower hs hp.causalOn ordConnected_univ hm hc
        (hr.trans lens_subset)
      rw [lowerEnd_univ] at he
      obtain ⟨x, hx, ht⟩ := he ((eventually_le_atBot 0).mono fun t ht => Or.inl
        ⟨h t, (hp.causal ht).mono lens_subset⟩).frequently
      exact hp.past x (hr hx) ht
    have hi : ∃ t, 0 < p t 0 := by
      by_contra! h
      have he := LimitAPI.tendsto_upper hs hp.causalOn ordConnected_univ hm hc
        (hr.trans lens_subset)
      rw [upperEnd_univ] at he
      obtain ⟨x, hx, ht⟩ := he ((eventually_ge_atTop 0).mono fun t ht => Or.inr
        ⟨h t, (hp.causal ht).mono lens_subset⟩).frequently
      exact hp.future x (hr hx) ht
    obtain ⟨a, ha⟩ := lo
    obtain ⟨b, hb⟩ := hi
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      ((continuous_apply 0).comp hp.continuous).continuousOn ⟨ha.le, hb.le⟩
    exact ⟨t, hp.mem _, ht⟩

lemma exists_lens [LimitAPI] (hg : Box g univ)
    (hc : (ofSlice g).Cauchy univ {x | x 0 = 0})
    {A : Set (V 4)} (hA : IsCompact A) :
    ∃ K, IsCompact K ∧ A ⊆ lens g K := by
  have h₁ := hc.isCompact_past_inter_future hg.good isOpen_univ hA (subset_univ _)
  have h₂ := hc.isCompact_future_inter_past hg.good isOpen_univ hA (subset_univ _)
  obtain ⟨K, hK, hs⟩ := exists_compact_superset ((h₁.union h₂).union hA)
  refine ⟨K, hK, fun x hx => ⟨hs (.inr hx), fun y hy => hs (.inl ?_)⟩⟩
  have hor := hc.past_or_future hg.good isOpen_univ (mem_univ y)
  rcases hy with hy|hy
  · refine .inl ⟨⟨x, hx, hy.2.mono (subset_univ _)⟩, hor.elim ?_ id⟩
    rintro ⟨z, hz, hc⟩
    have he := hg.eq hc (le_trans (le_of_eq hz) hy.1)
    exact ⟨z, hz, he ▸ Causal.refl trivial⟩
  · refine .inr ⟨⟨x, hx, hy.2.mono (subset_univ _)⟩, hor.elim id ?_⟩
    rintro ⟨z, hz, hc⟩
    have he := hg.eq hc (le_trans hy.1 (ge_of_eq hz))
    exact ⟨z, hz, he ▸ Causal.refl trivial⟩

/-! ## Stable evolution -/

/-- Solution on an open lens, with horizontal Cauchy slice through time zero.
The scope of this solution may depend on the perturbed datum. -/
structure Piece (d : Data) (u : Met) (L : Set (V 4)) : Prop where
  open_set : IsOpen L
  reg : ∀ x ∈ L, Middle.Reg ∞ u x
  ricci : ∀ x ∈ L, Coord.ricci u x = 0
  slice : ∀ x, tx 0 x ∈ L → Coord.sliceData u 0 x = d x
  cauchy : (ofSlice u).Cauchy L {x | x ∈ L ∧ x 0 = 0}

variable [Geometry.TubeAPI] [LimitAPI] [SecondAPI] [CauchyAPI] [Ein.Evolution]

lemma piece {u : Met} {d : Data} (hK : IsCompact K) (hu : Box u K)
    (hd : d.SmoothVac) (hr : ∀ x ∈ K, Reduced g u d x) :
    Piece d u (lens u K) := by
  have hL := isOpen_lens hK hu
  have hu' x hx := hu.reg x (lens_subset (g := u) hx)
  refine ⟨hL, hu', ?_, ?_, lens_cauchy hK hu⟩
  · have hl x hx := hr x (lens_subset (g := u) hx)
    have he x (hx : x ∈ lens u K) := (hL.eventually_mem hx).mono hl
    intro x hx
    have h := Evolution.vanish 0
      (fun _ hy => (hl _ hy).cmp.settings_cd2)
      (fun _ hy => (hl _ hy).reg.cd)
      (fun _ hy => (hu' _ hy).ev)
      (fun _ hy => (he _ hy).mono fun _ hj => hj.solves)
      (depends hK hu)
      (fun _ hy => fault_jet hy.2 (he _ hy.1) (.of_forall hd.vac))
      x hx
    simpa using h.2.2
  · intro x hx
    simpa using ((hr _ (lens_subset hx)).meets rfl).data

theorem Base.evolve [CurvatureAPI] [Reduction] {d₀ : Data} (hb : Base d₀ g)
    (hc : (ofSlice g).Cauchy univ {x | x 0 = 0})
    {A : Set (V 4)} (hA : IsCompact A)
    {ι : Type} {l : Filter ι} {d : ι → Data}
    (hd : TendsCOn ∞ l d d₀ univ) (hv : ∀ᶠ i in l, (d i).SmoothVac) :
    ∃ U W : Set (V 4), ∃ s : Solver d₀ g W,
      IsOpen U ∧ A ⊆ U ∧ U ⊆ W ∧
      TendsCOn ∞ l (s.sol ∘ d) g U ∧
      ∀ᶠ i in l, d i ∈ s.domain ∧ ∃ L, U ⊆ L ∧ Piece (d i) (s.sol (d i)) L := by
  obtain ⟨B, hB, hAB⟩ := exists_compact_superset hA
  obtain ⟨K, hK, hBK⟩ := exists_lens ⟨fun x _ => hb.reg x⟩ hc hB
  obtain ⟨F, hF, hKF⟩ := exists_compact_superset hK
  have hBF := interior_subset.trans (hBK.trans (lens_subset.trans hKF))
  obtain ⟨s⟩ := hb.exists_solver (hF.isBounded.subset interior_subset)
  have hm := s.eventually hd hv
  have ht := s.tends hd hm isOpen_interior
  refine ⟨_, _, s, isOpen_interior, hAB, hBF, ht.mono hBF, ?_⟩
  have hu : ∀ᶠ i in l, Box (s.sol (d i)) K :=
    hm.mono fun _ hi => ⟨fun x hx => (s.solves hi x (hKF hx)).1⟩
  have he := lens_stable_compact hK ⟨fun x _ => hb.reg x⟩ (ht.mono hKF) hu hB hBK
  filter_upwards [hv, hm, hu, he] with i hv hm hu he
  exact ⟨hm, _, interior_subset.trans he, piece hK hu hv (fun x hx => (s.solves hm x (hKF hx)).2)⟩

end Lens

section Embeddings

open SmoothBranching.Lor

/-!
# Embeddings and conclusion
-/

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X : Mission}

-- As in News.Recovery.Complete.

lemma vac [SurfaceAPI] (h : X.Valid) : X.data.SmoothVac where
  cd := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (h.toRegular.contDiffAt_first (h.cd.cdAt univ_mem) (h.mem x)).prodMk
      (h.toRegular.contDiffAt_dataK (h.cd.cdAt univ_mem) (h.mem x) (h.spacelike x))
  vac x := by
    have hx := h.mem x
    have cd := h.cd.cdAt (x := x) univ_mem
    have hp := h.spacelike x
    obtain ⟨hc, hd⟩ := (h.toRegular.of_le (by decide)).constraints
      (cd.of_le (by decide)) hx hp (h.ricci _ hx)
    exact ⟨⟨hp, (h.toRegular.of_le (by decide)).second_symm (cd.of_le (by decide)) hx _⟩, hc, hd⟩

lemma cd_tx (k : ℕ∞ω) (x : V 3) : CdAt (flat 3) (flat 4) k (tx 0) x :=
  cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)

lemma data_tx [SecondAPI] [SurfaceAPI] {g : V 4 → Mat 4 4} {x : V 3}
    (hx : Sliced (g (tx 0 x))) :
    (ofSlice g).data (tx 0) x = Coord.sliceData g 0 x := by
  rw [Lor.data, dataK, flat_first, Coord.slice_pullback, flat_second, ofSlice_normal_tx _ _ _ hx]
  rfl

/-! ## The global splitting is a suitable background -/

section
variable (hx : X.Valid) (p : Split X.g X.U X.σ)

lemma split_iso : p.lor.IsoEmb X.g ∞ univ X.U p.e := by
  have h : p.lor.IsoEmb X.g ∞ p.e.source p.e.target p.e :=
    isoEmb_chart_symm X.g (k := ∞) (e := p.e.symm) p.chart
  rwa [p.source, p.target] at h

lemma split_vacuum [CurvatureAPI] (h : X.Valid) : p.lor.Vacuum ∞ univ :=
  (split_iso p).toLocalIso.vacuum (by decide) h.toRicciFlat reg_flat isConnected_univ

variable [CurvatureAPI] [PathTheory]
include hx

lemma split_sliced :
    (∀ x, Sliced (p.lor.mat x)) ∧ p.lor = ofSlice p.lor.mat := by
  have ht : p.lor.TemporalOn (fun x => x 0) univ := by
    have he : (fun x => p.e.symm x 0) ∘ p.e = fun x => x 0 := by
      funext x; simp [p.left]
    rw [← he]
    exact fun x hx => (split_iso p).toLocalIso.pull_temporalAt hx (p.temporal _ (p.mem x))
  have h := (split_vacuum p hx).toGoodOn.eq_ofSlice ht
  exact ⟨fun x => h.1 x trivial, Lor.ext (funext fun _ => h.2 trivial)⟩

lemma whole : Book X univ p.lor.mat p.e := by
  refine ⟨?_, ?_, fun x _ => p.mark x, fun x _ => (split_sliced hx p).1 x⟩
  · rw [← (split_sliced hx p).2]
    exact (split_vacuum p hx).toRegular
  · rw [← (split_sliced hx p).2]
    exact split_iso p

lemma split_base [SecondAPI] [SurfaceAPI] : Base X.data p.lor.mat := by
  obtain ⟨hs, he⟩ := split_sliced hx p
  have hv := split_vacuum p hx
  have cd := (regular_flat.mp hv.toRegular).2.2
  refine ⟨vac hx, fun x => ⟨cd.contDiffAt univ_mem, .of_forall hs⟩, ?_,
    fun x => (ricciFlat_flat.mp hv.toRicciFlat).2 x trivial, ?_⟩
  · intro x
    have ht : p.lor.time x (Pi.single 0 1) := p.timelike x
    rw [he] at ht
    simpa [bil] using ((Cone.ofSlice_time _ _).mp ht).1
  · funext x
    rw [← data_tx (hs _)]
    have hi := (whole hx p).iso.toLocalIso
    have hσ : p.e ∘ tx 0 = X.σ := funext p.mark
    have h₁ := hi.first_comp (cd_tx _ x) trivial
    rw [hσ] at h₁
    have hp := hx.spacelike x
    rw [data_h, h₁] at hp
    have h₂ := (hi.of_le (by decide)).dataK_comp (hx.toRegular.of_le (by decide))
      (cd_tx _ x) trivial hp
    rw [hσ] at h₂
    exact Prod.ext h₁.symm h₂.symm

lemma split_cauchy : (ofSlice p.lor.mat).Cauchy univ {x | x 0 = 0} := by
  have hi := (whole hx p).iso
  have ho y (hy : y ∈ X.U) := p.e.continuousAt_symm (p.target.symm ▸ hy)
  have mark (x : V 4) (h : x 0 = 0) : p.e x ∈ range X.σ :=
    ⟨sp x, by rw [← p.mark, ← h, tx_sp]⟩
  refine ⟨subset_univ _, ?_, ?_⟩
  · exact fun _ ha _ hb _ h₁ h₂ => hi.injOn trivial trivial
      (hx.cauchy.acausal (mark _ ha) (mark _ hb)
        (hi.map_causal h₁) (hi.map_causal h₂))
  · intro q hq
    have lim {l} {y} (hy : y ∈ X.U) (ht : Tendsto (p.e ∘ q) l (𝓝 y)) :
        Tendsto q l (𝓝 (p.e.symm y)) :=
      ((ho y hy).tendsto.comp ht).congr fun _ => p.left _
    have hL : X.g.Line X.U (p.e ∘ q) :=
      ⟨hi.map_causalOn (mapsTo_univ _ _) hq.causalOn, fun _ => p.mem _,
        fun _ hy ht => hq.future _ trivial (lim hy ht),
        fun _ hy ht => hq.past _ trivial (lim hy ht)⟩
    obtain ⟨t, x, he⟩ := hx.cauchy.meets hL
    have e := hi.injOn trivial trivial ((p.mark x).trans he)
    exact ⟨t, (congrFun e 0).symm⟩

end

/-! ## Embedding partial solutions -/

variable {U L : Set (V 4)} {g : V 4 → Mat 4 4} {d : Data}

lemma Piece.component (h : Piece d g L) (x) : Piece d g (connectedComponentIn L x) := by
  have hs := connectedComponentIn_subset L x
  refine ⟨h.open_set.connectedComponentIn, fun _ hy => h.reg _ (hs hy),
    fun _ hy => h.ricci _ (hs hy), fun _ hy => h.slice _ (hs hy),
    fun _ hy => hy.1, ?_, ?_⟩
  · intro a ha b hb y h₁ h₂
    exact h.cauchy.acausal ⟨hs ha.1, ha.2⟩ ⟨hs hb.1, hb.2⟩ (h₁.mono hs) (h₂.mono hs)
  · intro q hq
    have lim {l : Filter ℝ} [l.NeBot] {y} (hy : y ∈ L) (ht : Tendsto q l (𝓝 y)) :
        y ∈ connectedComponentIn L x := by
      have hy' := mem_connectedComponentIn hy
      obtain ⟨t, ht⟩ := (ht.eventually (h.open_set.connectedComponentIn.eventually_mem hy')).exists
      rw [connectedComponentIn_eq (hq.mem t), ← connectedComponentIn_eq ht]
      exact hy'
    obtain ⟨t, -, e⟩ := h.cauchy.meets (p := q) ⟨hq.causalOn, fun _ => hs (hq.mem _),
      fun _ hy ht => hq.future _ (lim hy ht) ht, fun _ hy ht => hq.past _ (lim hy ht) ht⟩
    exact ⟨t, hq.mem t, e⟩

variable [SurfaceAPI] [SecondAPI] [CurvatureAPI] [Cau.CBG40]

lemma Piece.book_connected (hx : X.Valid) (h : Piece X.data g L) (hc : IsConnected L) :
    ∃ f, Book X L g f := by
  have hv : (ofSlice g).Vacuum ∞ L :=
    ⟨ricciFlat_flat.mpr ⟨regular_ofSlice (fun _ hy => (h.reg _ hy).sliced) h.open_set
      (fun _ hy => (h.reg _ hy).cd.contDiffWithinAt), h.ricci⟩, hc⟩
  have ct : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  have emb := Function.LeftInverse.isEmbedding (fun _ => rfl) continuous_sp ct
  have eq : tx 0 '' (tx 0 ⁻¹' L) = {x | x ∈ L ∧ x 0 = 0} := by
    ext x
    constructor
    · rintro ⟨_, hy, rfl⟩; exact ⟨hy, rfl⟩
    · rintro ⟨hx, ht⟩
      have e : tx 0 (sp x) = x := by rw [← ht, tx_sp]
      exact ⟨_, show tx 0 (sp x) ∈ L by rwa [e], e⟩
  obtain ⟨f, hi, hm⟩ := hx.mg40.partial_terminal (hv.of_le (by decide))
    (h.open_set.preimage ct)
    (fun x _ => (cd_tx _ x).cdWithinAt) (emb.comp .subtypeVal) (eq.symm ▸ h.cauchy)
    (fun _ hy => (data_tx (h.reg _ hy).sliced).trans (h.slice _ hy))
  exact ⟨f, hv.toRegular,
    (hi.of_le (by decide)).upgrade (by decide) hv.toRegular hx.toRegular,
    fun _ hy => hm hy, fun _ hy => (h.reg _ hy).sliced⟩

lemma Piece.book (hx : X.Valid) (h : Piece X.data g L)
    (ho : IsOpen U) (hc : IsConnected U) (hs : U ⊆ L) :
    ∃ f, Book X U g f := by
  obtain ⟨x, hxU⟩ := hc.nonempty
  have hu := hc.isPreconnected.subset_connectedComponentIn hxU hs
  obtain ⟨f, hf⟩ := (h.component x).book_connected hx
    ⟨hc.nonempty.mono hu, isPreconnected_connectedComponentIn⟩
  exact ⟨f, hf.reg.mono ho hu, hf.iso.restrict ho hu, fun _ hy => hf.mark _ (hu hy),
    fun _ hy => hf.sliced _ (hu hy)⟩

/-! ## Families and sequences -/

variable [PathTheory] [LimitAPI] [Geometry.TubeAPI]
  [PDE.Ein.Evolution] [PDE.Ein.Reduction] [PDE.Ein.CauchyAPI]

/-- Smooth family version on a given compact. -/
lemma family (hx : X.Valid) (p : Split X.g X.U X.σ)
    {K : Set (V 4)} (hK : IsCompact K)
    {n : ℕ} {S : Set (V n)} (ho : IsOpen S)
    {d : V n → Data} (hd : ContDiffOn ℝ ∞ (Function.uncurry d) (S ×ˢ univ))
    (hv : ∀ a ∈ S, (d a).SmoothVac)
    {a₀ : V n} (ha : a₀ ∈ S) (he : d a₀ = X.data) :
    ∃ (U : Set (V 4)) (L : Set (V n)) (g : V n → V 4 → Mat 4 4),
      IsOpen U ∧ K ⊆ U ∧ IsOpen L ∧ a₀ ∈ L ∧ L ⊆ S ∧
      EqOn (g a₀) p.lor.mat U ∧
      (∀ j, LocallyLipschitzOn (L ×ˢ U) fun z => iteratedFDeriv ℝ j (g z.1) z.2) ∧
      ∀ a ∈ L, ∀ Y : Mission, Y.Valid → Y.data = d a → ∃ f, Book Y U (g a) f := by
  obtain ⟨r, hr, hrK⟩ := hK.isBounded.subset_ball_lt 0 0
  have ht : TendsCOn ∞ (𝓝 a₀) d X.data univ := by
    rw [← he]
    intro x hx
    exact ((tendsCAt_const tendsto_id).prodMk contDiffAt_id.tendsCAt).post
      (hd.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨ha, hx⟩))
  obtain ⟨U, W, s, -, hU, hW, -, h⟩ :=
    (split_base hx p).evolve (split_cauchy hx p) (isCompact_closedBall 0 r) ht
      ((ho.eventually_mem ha).mono hv)
  obtain ⟨L, hL, hoL, haL⟩ := mem_nhds_iff.mp ((ho.eventually_mem ha).and h)
  have hLS : L ⊆ S := fun _ hx => (hL hx).1
  have hb := Metric.ball_subset_closedBall.trans hU
  refine ⟨Metric.ball 0 r, L, s.sol ∘ d, Metric.isOpen_ball, hrK, hoL, haL, hLS, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, he]
    exact s.self_eq.mono (hb.trans hW)
  · intro j
    exact (s.lip hoL (hd.mono (prod_mono hLS Subset.rfl)) (fun _ hx => (hL hx).2.1) j).mono
      (prod_mono Subset.rfl (hb.trans hW))
  · intro a ha Y hy he
    obtain ⟨L', hs, hm⟩ := (hL ha).2.2
    have hp : Piece Y.data (s.sol (d a)) L' := he.symm ▸ hm
    exact hp.book hy Metric.isOpen_ball
      ((convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hr⟩) (hb.trans hs)

open Metric

lemma frames (hx : X.Valid) (p : Split X.g X.U X.σ)
    {Y : ℕ → Mission} (hy : ∀ᶠ n in atTop, (Y n).Valid)
    (ht : TendsCOn ∞ atTop (fun n => (Y n).data) X.data univ) :
    ∃ f k, Recut.Frames X p.e p.lor.mat Y f k (tx 0) := by
  classical
  have hb := split_base hx p
  have hl (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let D (k : ℕ) : Set (V 4) := ball 0 (k+1)
  let P (n k : ℕ) := ∃ f g, Book (Y n) (D k) g f ∧
    ∀ x ∈ D k, jnorm k (g - p.lor.mat) x ≤ 1 / (k+1 : ℝ)
  have he (k : ℕ) : ∀ᶠ n in atTop, P n k := by
    have hr : 0 < (k+1 : ℝ) := by positivity
    have hD := (convex_ball (0 : V 4) _).isConnected ⟨_, mem_ball_self hr⟩
    have hc := isCompact_closedBall (0 : V 4) (k+1)
    obtain ⟨U, W, s, -, hs, -, ht, h⟩ :=
      hb.evolve (split_cauchy hx p) hc ht (hy.mono fun _ => vac)
    have hj : ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 (k+1 : ℝ),
        jnorm k (s.sol (Y n).data - p.lor.mat) x ≤ 1 / (k+1 : ℝ) := by
      refine hc.eventually_forall_within fun x hx => ?_
      exact (((ht x (hs hx)).tendsto_jnorm_sub (hl k)).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)).eventually (ge_mem_nhds (one_div_pos.mpr hr))
    filter_upwards [h, hy, hj] with n hn hy hj
    obtain ⟨L, hv, hw⟩ := hn.2
    obtain ⟨f, hf⟩ := hw.book hy isOpen_ball hD (ball_subset_closedBall.trans (hs.trans hv))
    exact ⟨_, _, hf, fun x hx => hj x (ball_subset_closedBall hx)⟩
  let k n := Nat.findGreatest (P n) n
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop.2 fun j => ((eventually_ge_atTop j).and (he j)).mono
      fun _ h => Nat.le_findGreatest h.1 h.2
  have he' : ∀ᶠ n in atTop, P n (k n) :=
    (he 0).mono fun _ => Nat.findGreatest_spec (Nat.zero_le _)
  have (n : ℕ) : Nonempty (Y n).M := ⟨(Y n).σ 0⟩
  choose! f g h using show ∀ n, P n (k n) → P n (k n) from fun _ => id
  have hs K (hK : IsCompact K) : ∀ᶠ n in atTop, K ⊆ D (k n) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop r)]
      with n hn
    exact hr.trans (ball_subset_ball (hn.trans (le_add_of_nonneg_right zero_le_one)))
  have hg x : TendsCAt ∞ atTop g p.lor.mat x := by
    have hh : ∀ᶠ z in atTop ×ˢ 𝓝 x, z.2 ∈ D (k z.1) ∧ P z.1 (k z.1) := by
      filter_upwards [tendsto_fst.eventually (hs _ (isCompact_closedBall x 1)),
        tendsto_snd.eventually (mem_of_superset (ball_mem_nhds x zero_lt_one)
          ball_subset_closedBall), tendsto_fst.eventually he'] with z hs hm he using ⟨hs hm, he⟩
    refine .infty fun j => .of_tendsto_jnorm_sub ((hb.reg x).cd.of_le (hl j)) ?_ ?_
    · filter_upwards [hh] with z hz
      exact ((regular_flat.mp (h _ hz.2).1.reg).2.2.contDiffAt
        (isOpen_ball.mem_nhds hz.1)).of_le (hl j)
    · exact squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
        ((hh.and ((hk.comp tendsto_fst).eventually (eventually_ge_atTop j))).mono
          fun _ hz => (jnorm_mono hz.2).trans ((h _ hz.1.2).2 _ hz.1.1))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hk.comp tendsto_fst))
  have cd : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) := contDiff_const.tx contDiff_id
  have w := whole hx p
  refine ⟨f, g, ⟨?_, hg, ?_⟩, cd, funext p.mark, ?_, hx, hy⟩
  · exact ⟨⟨w.reg, w.iso.toLocalIso⟩, (split_sliced hx p).1,
      fun _ _ => w.iso.injOn trivial trivial, fun _ hx => ⟨_, p.right hx⟩⟩
  · intro K hK
    filter_upwards [hs K hK, he'] with n hs he
    exact ⟨_, hs, (h n he).1.reg, (h n he).1.iso.toLocalIso⟩
  · intro K hK
    filter_upwards [hs _ (hK.image cd.continuous), he'] with n hs he
    exact fun _ hx => (h n he).1.mark _ (hs (mem_image_of_mem _ hx))

public theorem provide : API where
  vac := vac
  whole hx p := whole hx p
  frames := frames
  family := family

end Embeddings

end Joint.Stable
end

namespace Assembly.Joint

attribute [scoped instance] BlackHoleFormation.Joint.Stable.provide

end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
