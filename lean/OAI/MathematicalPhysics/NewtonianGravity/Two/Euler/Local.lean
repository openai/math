module

public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

/-!
# Helpers for local constructions

Choosing branches near (sets of) reference points by proximity to
a guess/reference value. And a way to specify a domain of small data.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local

open Filter Set
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section
variable {X Y : Type*} [MetricSpace Y]

/-- Nearest branch. -/
def IsChoice (R : X × Y → Prop) (g : X → Y) (x : X) (y : Y) : Prop :=
  R (x, y) ∧ ∀ y', R (x, y') → dist y (g x) ≤ dist y' (g x)

/-- Choose a branch by proximity (intended where nearest is unique). -/
def choose [Nonempty Y] (R : X × Y → Prop) (g : X → Y) (x : X) : Y :=
  Classical.epsilon (IsChoice R g x)

variable [TopologicalSpace X] {R : X × Y → Prop} {f g : X → Y} {x : X} {y : Y}

/-- Any continuous local section through the guess value
agrees with the canonical choice, given local uniqueness. -/
lemma eventually_eq_choice {sel : X → Y}
    (hf : Tendsto f (𝓝 x) (𝓝 y)) (hg : Tendsto g (𝓝 x) (𝓝 y))
    (h : ∀ᶠ p in 𝓝 (x, y), R p ↔ f p.1 = p.2)
    (hs : ∀ t, (∃ z, IsChoice R g t z) → IsChoice R g t (sel t)) :
    f =ᶠ[𝓝 x] sel := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε, hε, hv'⟩ := Metric.mem_nhds_iff.mp hv
  have ht : Tendsto (fun t => dist (f t) (g t) + dist (g t) y) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, add_zero] using (hf.dist hg).add (hg.dist (tendsto_const_nhds (x := y)))
  filter_upwards [hu, ht.eventually (gt_mem_nhds hε)] with t hut ht
  have he (z) (hz : dist z (g t) ≤ dist (f t) (g t)) : R (t, z) ↔ f t = z :=
    huv ⟨hut, hv' ((dist_triangle _ (g t) _).trans_lt ((add_le_add_left hz _).trans_lt ht))⟩
  have hc : IsChoice R g t (f t) := by
    refine ⟨(he _ le_rfl).mpr rfl, fun z hz => le_of_not_gt fun hn => ?_⟩
    exact hn.ne' (by rw [(he z hn.le).mp hz])
  have hsel := hs t ⟨_, hc⟩
  exact (he _ (hsel.2 _ hc.1)).mp hsel.1

lemma eventually_eq_choose [Nonempty Y]
    (hf : Tendsto f (𝓝 x) (𝓝 y)) (hg : Tendsto g (𝓝 x) (𝓝 y))
    (h : ∀ᶠ p in 𝓝 (x, y), R p ↔ f p.1 = p.2) :
    f =ᶠ[𝓝 x] choose R g :=
  eventually_eq_choice hf hg h fun _ => Classical.epsilon_spec

end

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local analytic section of a relation. -/
structure Branch (R : E × F → Prop) (f : E → F) (x : E) (y : F) : Prop where
  eq : f x = y
  analytic : AnalyticAt ℝ f x
  graph : ∀ᶠ p in 𝓝 (x, y), R p ↔ f p.1 = p.2

variable {R : E × F → Prop} {f : E → F} {x : E} {y : F}

lemma Branch.tendsto (h : Branch R f x y) : Tendsto f (𝓝 x) (𝓝 y) := by
  rw [← h.eq]; exact h.analytic.continuousAt

lemma Branch.solves (h : Branch R f x y) :
    ∀ᶠ u in 𝓝 x, R (u, f u) :=
  ((tendsto_id.prodMk_nhds h.tendsto).eventually h.graph).mono fun _ e => e.mpr rfl

lemma Branch.eventually [CompleteSpace F] (h : Branch R f x y) :
    ∀ᶠ u in 𝓝 x, Branch R f u (f u) :=
  (h.analytic.eventually_analyticAt.and
    ((tendsto_id.prodMk_nhds h.tendsto).eventually
      (eventually_eventually_nhds.mpr h.graph))).mono fun _ e => ⟨rfl, e.1, e.2⟩

lemma Branch.congr (h : Branch R f x y) {f' : E → F} (e : f =ᶠ[𝓝 x] f') :
    Branch R f' x y :=
  ⟨e.self_of_nhds.symm.trans h.eq, h.analytic.congr e,
    (h.graph.and (continuousAt_fst.eventually e)).mono fun _ h =>
      h.1.trans (by rw [h.2])⟩

lemma Branch.choose (h : Branch R f x y) {g : E → F} (hg : Tendsto g (𝓝 x) (𝓝 y)) :
    Branch R (choose R g) x y :=
  h.congr (eventually_eq_choose h.tendsto hg h.graph)

variable [CompleteSpace E] [CompleteSpace F] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {H : E × F → G}

lemma branch_implicit (h : AnalyticAt ℝ H (x, y)) (h0 : H (x, y) = 0)
    (hi : (fderiv ℝ (fun z => H (x, z)) y).IsInvertible)
    (hR : ∀ᶠ p in 𝓝 (x, y), R p ↔ H p = 0) :
    ∃ f, Branch R f x y := by
  obtain ⟨f, e, a, -, g⟩ := exists_implicit (h.contDiffAt (n := ω)) (by decide) h0 hi
  exact ⟨f, e, a.analyticAt, (hR.and g).mono fun _ h => h.1.trans h.2⟩

lemma branch_choose {g : E → F} (hg : Tendsto g (𝓝 x) (𝓝 y))
    (h : AnalyticAt ℝ H (x, y)) (h0 : H (x, y) = 0)
    (hi : (fderiv ℝ (fun z => H (x, z)) y).IsInvertible)
    (hR : ∀ᶠ p in 𝓝 (x, y), R p ↔ H p = 0) :
    Branch R (choose R g) x y := by
  obtain ⟨_, hf⟩ := branch_implicit h h0 hi hR
  exact hf.choose hg

lemma branch_fixed {T : E × F → F}
    (h : AnalyticAt ℝ T (x, y)) (h0 : ∀ z, T (x, z) = y) :
    Branch (fun p => p.2 = T p) (choose (fun p => p.2 = T p) (fun _ => y)) x y := by
  refine branch_choose tendsto_const_nhds ((AnalyticAt.ngSnd analyticAt_id).fun_sub h)
    (sub_eq_zero.mpr (h0 y).symm) ?_ (.of_forall fun _ => sub_eq_zero.symm)
  simp only [id_eq, h0]
  rw [fderiv_sub_const, fderiv_fun_id]
  exact ⟨.refl ℝ F, rfl⟩

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
  {P : X × Y → Prop} {u : X} {v : Y}

/-- A property holds with room to spare on an entire box,
second factor a ball about zero. Useful to give explicit domains. -/
def Box (P : X × Y → Prop) (p : X × Y) : Prop :=
  ∃ s : Set X, IsOpen s ∧ p.1 ∈ s ∧
    ∃ r > ‖p.2‖, ∀ q : X × Y, q.1 ∈ s → ‖q.2‖ < r → P q

lemma isOpen_box : IsOpen {p | Box P p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨s, hs, hp, r, hr, h⟩
  exact ((continuousAt_fst.eventually (hs.mem_nhds hp)).and
    (continuousAt_snd.norm.eventually (gt_mem_nhds hr))).mono
      fun _ h' => ⟨s, hs, h'.1, r, h'.2, h⟩

lemma Box.prop {p} (h : Box P p) : P p := by
  obtain ⟨_, _, hp, _, hr, h⟩ := h
  exact h p hp hr

lemma Box.mono (h : Box P (u, v)) {w} (h' : ‖w‖ ≤ ‖v‖) : Box P (u, w) := by
  obtain ⟨s, hs, hp, r, hr, h⟩ := h
  exact ⟨s, hs, hp, r, h'.trans_lt hr, h⟩

lemma box_zero (h : ∀ᶠ p in 𝓝 (u, (0 : Y)), P p) : Box P (u, 0) := by
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨interior s, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs, r,
    norm_zero.trans_lt hr, fun _ hp hv => h ⟨interior_subset hp, ht ?_⟩⟩
  rwa [Metric.mem_ball, dist_zero_right]

lemma Box.mono2 {P : X × ℝ × ℝ → Prop} {v w v' w' : ℝ} (h : Box P (u, v, w))
    (hv : |v'| ≤ |v|) (hw : |w'| ≤ |w|) :
    Box P (u, v', w') :=
  h.mono (max_le_max hv hw)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local
