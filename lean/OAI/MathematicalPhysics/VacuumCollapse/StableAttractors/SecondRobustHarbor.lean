module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustAmber
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Calm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Contour
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap

/-!
# Harbor: ambient operator construction

We want an ambient wave operator cheaply invertible (ordinary
coefficient budget, defined on the spatial torus), which replicates
the pinned equation with potential replaced, in selected regions.

* `Calm` tracks local hypotheses ensuring such a budget. `Tame.calm`
  converts the quiet version of our wave-pair contrast.
* `moor_local`, `moor_tube`: take a local model, respectively one
  already available across the cylinder. Globalize by retracting
  into the region on which we have the estimates. Reuse the result
  on a smaller region.
* `local_shore`: model near a non-node. This can be globalized as is,
  e.g. for a patch test where Amber never flashes (`quiet_patch`).
  Or modify first for compatibility with optics (in Beacon).
* `cusp_shore`: ambient for the long estimate (and cusp patch).
  Splice to reference near nodes to have good estimates everywhere.

For both we have the torus extension of the seed available
(`Seed.envelope`), including quiet contrast outside the domain.
The retract methods mean our model needs to be controlled through
the region of interest only, avoiding e.g. spatial periodicity
concerns when splicing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate
open Filter Topology Set Wave ER Aug

namespace Robust
open scoped Dominance

namespace Calm

variable {q : ℋ (LinearEq IdS)} {z : X 4} {a : Coeff IdS}

open Metric

/-- From infinitesimal radius (with a fixed limit) to ordinary radius. -/
private theorem expand (hc : ∀ x : ℋ (X 4), Cv x z → Calm q x a) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℋ (X 4), Ev (x ∈ closedBall z d) → ∃ b, Calm q x b := by
  obtain ⟨s, hs, hn, hg⟩ := exists_compact_subset
    (WP.quad_open.preimage (continuous_fst (X := WP))) (x := a) (hc z cv_const).good.2
  obtain ⟨d, hd, hv⟩ := Spillover.right (r := 0) (p := fun d => ∀ x ∈ closedBall z d,
    CAt 6 q x ∧ Mat.Symm (q.wp x).c ∧ q x ∈ s ∧ ‖first q.wp x‖ ≤ d⁻¹) (fun d hz hd =>
      Ev.forall_imp.mpr fun x hx => by
        have h := hc x (tiny_ball hz hx)
        refine Ev.and h.reg (Ev.and h.symm (Ev.and (h.cv.ev (mem_interior_iff_mem_nhds.mp hn)) ?_))
        dominance only [first_dom h.wp, hd, cv_zero_iff.mp hz])
  refine ⟨d, hd, fun x hx => ?_⟩
  have h := (hv.and hx).mono fun ⟨hv, hx⟩ => hv x hx
  simp only [Ev.and_iff] at h
  obtain ⟨hr, hy, hb, he⟩ := h
  obtain ⟨b, hb, hcv⟩ := exists_cv_mem hs hb
  refine ⟨b, hr, hcv, sym_of_first ?_ ?_, hy, ?_, hg hb⟩
  · dominance only [he]
  · exact hr.mono fun h => (h.lower (by decide)).fst
  · exact Mat.isClosed_symm.mem_of_tendsto hcv.fst_nhds.fst_nhds hy

end Calm

/-- Ready for ambient estimates. -/
abbrev Moored (q : ℋ (LinearEq IdS)) : Prop :=
  ∃ M : ℝ, Ev (Port q M)

/-! ### Globalizing an ambient operator -/

section
open Torus Metric
variable {q : ℋ (LinearEq IdS)}

/-- Given space and time periodicity, it's enough to check near ordinary points. -/
private theorem period_port {L : ℝ} (hl : 0 < L)
    (ht : Ev (Cyl.Periodic q L))
    (hs : Ev (∀ t, Per (slice q t)))
    (hc : ∀ (x : ℋ (X 4)) (z : X 4), Cv x z → ∃ a, Calm q x a) :
    Moored q := by
  refine (Calm.collect (W := univ) (q := q) ?_).imp fun _ hb =>
    (hs.and hb).mono fun h => ⟨h.2.1, h.1, h.2.2⟩
  intro x _
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp (Ev.all (existsUnique_cube x.tail).exists)
  have hy : Ev (X.tail (x + X.cons 0 (step k)) ∈ closure (cube 3)) := hk.mono fun h => by
    rw [X.tail_add, X.tail_cons]
    exact subset_closure h
  have hw := Cyl.PeriodCompact.patch hl (isBounded_cube 3).isCompact_closure
  obtain ⟨n, _, _, _, h⟩ := hw.slip_cv hy
  refine (hc _ _ h).imp fun _ hg => (hg.shift (ht.mono fun h => h.int_mul n)).shift ?_
  evt [hs]
  intro x
  rw [← X.cons_tail x, ← X.cons_add, add_zero]
  exact hs (x 0) _ k

private theorem retract {n : ℕ} (z : X n) {d : ℝ} (hd : 0 < d) (hs : d ≤ Real.pi) :
    ∃ r : X n → X n, ContDiff ℝ 6 r ∧ Per r ∧
      (∀ x, r x ∈ ball z d) ∧ EqOn r id (closedBall z (d/2)) := by
  obtain ⟨w, hw, hp⟩ := Energy.Wrap.wave (d := n) hd hs
  exact ⟨_, (hw.c_smooth z).of_le (by decide), Energy.Wrap.center_per hp z,
    hw.c_dist_lt z, fun _ hx => hw.c_eq hx⟩

theorem moor_local {z : X 4} {a} (hc : ∀ x : ℋ (X 4), Cv x z → Calm q x a) :
    ∃ p : ℋ (LinearEq IdS), Moored p ∧
      ∀ x : ℋ (X 4), Cv x z → Ev (p x = q x) := by
  obtain ⟨d, hd, hv⟩ := Calm.expand hc
  have hs := lt_min hd Real.pi_pos
  obtain ⟨r, hr, hp, hb, he⟩ := retract z hs (min_le_right ..)
  refine ⟨q ∘ r, period_port Real.two_pi_pos ?_ ?_ ?_, ?_⟩
  · evt []
    intro x
    refine congrArg q (Eq.trans ?_ (hp x (Fin.cons 1 0)))
    congr 2
    funext i
    cases i using Fin.cases <;> simp [step_apply]
  · exact Ev.all (Energy.Wrap.slice_per (hp.comp q))
  · intro x y hx
    obtain ⟨a, ha⟩ := hv _ (Ev.all (ball_subset_closedBall (ball_subset_ball (min_le_left ..) (hb x))))
    exact ⟨a, ha.pre hr hx⟩
  · exact fun x hx => (hx.ev (closedBall_mem_nhds z (half_pos hs))).mono
      fun hx => congrArg q (he hx)

private theorem moor_tube {L : ℝ} (hl : 0 < L)
    (ht : Ev (Cyl.Periodic q L))
    (hc : ∀ (x : ℋ (X 4)) (z : X 4), Cv x z → Ev (x.tail ∈ cube 3) →
      ∃ a, Calm q x a) :
    ∃ p : ℋ (LinearEq IdS), Moored p ∧ Ev (EqOn p q (Cyl.tube 1)) := by
  obtain ⟨r, hr, hp, hb, he⟩ := retract (0 : X 3) zero_lt_two Real.two_le_pi
  let f (x : X 4) := X.cons (x 0) (r x.tail)
  have hf : ContDiff ℝ 6 f := X.contDiff_cons.comp
    ((contDiff_apply ℝ ℝ 0).prodMk (hr.comp X.contDiff_tail))
  refine ⟨q ∘ f, period_port hl ?_ ?_ ?_, ?_⟩
  · evt [ht]
    intro x
    refine Eq.trans (congrArg q ?_) (ht (f x))
    simp [f, ← X.cons_add]
  · evt []
    intro t x k
    simp [slice, f, hp x k]
  · intro x y hx
    obtain ⟨a, ha⟩ := hc (f x) _ (hx.post hf.continuous.continuousAt) (by
      evt []
      simp only [f, X.tail_cons]
      exact mem_cube_of_lt ((mem_ball_zero_iff.mp (hb x.tail)).trans_le Real.two_le_pi))
    exact ⟨a, ha.pre hf hx⟩
  · evt []
    intro x hx
    have hx' : ‖x.tail‖ ≤ 1 := (norm_le_len _).trans hx
    have h : r x.tail = x.tail := by apply he; simpa using hx'
    simp [f, h]

end

/-! ### The near-reference criterion -/

section
open Torus
variable {K : Scale} {q : ℋ (LinearEq IdS)} {b : LinearEq IdS}
  {x : ℋ (X 4)} {z : X 4}

private theorem tame_lift {s : Stage} {a : ℋ (LinearEq IdS)} {r : LinearEq IdS}
    (h : Seed K s r a) (he : Envelope K s r a b q)
    (hc : Cv x z)
    (hx : Ev (x.tail ∈ cube 3))
    (ht : Ev (x ∈ s.D) → Tame K r a x) :
    Calm (replacePot q b) x (b z) := by
  have hb : CvJet 6 b x b z := CvJet.fixed ((he.ref.smooth _ trivial).lower (by decide)) hc
  refine Tame.calm (K := K) ?_ hb (he.ref.good _)
    (he.ready.mono fun h => ⟨h.smooth _ trivial, h.good _⟩)
  by_cases hz : Ev (x ∈ s.D)
  · refine Pw.congr (ht hz) ?_
    evt [hz, h.ready, he.ready, he.eq] with hz ha hq heq
    rw [eq_dp h.valid (by decide) hz (hq.smooth _ trivial) (ha.reg x hz)
        (fun _ hx => congrArg Prod.fst (heq hx)),
      eq_dp h.valid (by decide) hz (he.ref.smooth _ trivial) (h.ref.reg x hz)
        (fun _ hx => congrArg Prod.fst (he.ref_eq hx)),
      replacePot_apply, replacePot_apply, heq hz, he.ref_eq hz]
  · exact he.outside x (hx.and (Ev.not_iff.mpr hz))

private theorem fixed_calm (hb : Reference 110 b) (hc : Cv x z) :
    Calm b x (b z) := by
  have h := CvJet.fixed ((hb.smooth _ trivial).lower (show 1 ≤ _ by decide)) hc
  exact ⟨Ev.all ((hb.smooth _ trivial).lower (by decide)), h.val, h.fst.sym,
    Ev.all (hb.good _).1, hb.good _⟩

private theorem Calm.blend {p : ℋ (LinearEq IdS)} {a : Coeff IdS} {χ : X 4 → ℝ}
    (hp : Calm p x a) (hq : Calm q x a ∨ χ =ᶠ[𝓝 z] 0)
    (hχ : CAt 6 χ z) (hc : Cv x z) :
    Calm (fun y => p y + χ y • (q y - p y)) x a := by
  rcases hq with hq|h
  · have hf := CvJet.fixed hχ hc
    refine ⟨?_, ?_, hp.wp.add (((hf.sym.lower (by decide)).smul (hq.wp.sub hp.wp)).mono
      (by dominance only)), ?_, hp.good⟩
    · evt [hp.reg, hq.reg, hf.uc 6 le_rfl] with hp hq h
      exact hp.add (h.smul (hq.sub hp))
    · have h : Cv (p x + χ x • (q x - p x)) (a + χ z • (a - a)) :=
        hp.cv.add (hf.val.smul (hq.cv.sub hp.cv))
      simpa using h
    · evt [hp.symm, hq.symm] with hp hq
      intro i j
      change (p.wp x).c i j + χ x * ((q.wp x).c i j - (p.wp x).c i j) = _
      rw [hp i j, hq i j]
      rfl
  · refine hp.congr ?_
    evt [hc.ev h.eventually_nhds] with h
    filter_upwards [h] with y hy
    simp [hy]

end

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}
local notation "A" => Pinned.eqn p
local notation "B" => Pinned.eqn j.base
local notation "D" => j.D.wedge
local notation "k" => K.val

variable (h : Presented v K p)
include h

theorem local_shore {z} (hz : z ∈ D) (hn : z ∉ j.nodes) :
    ∃ q : ℋ (LinearEq IdS), Ev (EqOn q (replacePot (A) (B)) D) ∧
      ∀ x : ℋ (X 4), Cv x z → Calm q x (B z) := by
  obtain ⟨b, a, he⟩ := h.pin_seed.envelope
  refine ⟨replacePot a b, ?_, fun x hc => ?_⟩
  · evt [he.eq] with ha
    intro x hx
    rw [replacePot_apply, replacePot_apply, ha hx, he.ref_eq hx]
  rw [← he.ref_eq hz]
  refine tame_lift h.pin_seed he hc ?_ (fun hx => h.pin_tame hx hc (fun _ => hn))
  have hz : ‖z.tail‖ ≤ 1 := (norm_le_len _).trans (h.inside hz)
  have hx : Ev (‖x.tail‖ < Real.pi) :=
    (hc.post X.continuous_tail.norm.continuousAt).ev
      (gt_mem_nhds (hz.trans_lt (one_lt_two.trans_le Real.two_le_pi)))
  exact hx.mono fun hx => Torus.mem_cube_of_lt hx

theorem quiet_patch {z} (hz : z ∈ D) (hn : z ∉ j.nodes)
    (hs : ¬∃ x : ℋ (X 4), Cv x z ∧ Ev (x ∈ D) ∧ Ev (amber k (A x) (B x)))
    (H : ℋ ℝ) :
    PatchTest j k H p z := by
  obtain ⟨q', he, hq⟩ := h.local_shore hz hn
  obtain ⟨q, ⟨M, hp⟩, hr⟩ := moor_local hq
  refine ⟨q, M, hp, fun r t W _ _ hw hc => ?_⟩
  have hv : Ev (∀ x ∈ closure W,
      q x = replacePot (A) (B) x ∧ ¬amber k (A x) (B x)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    have hx' : Ev (x ∈ D) := (hw.and hx).mono fun h => (h.1 h.2).1
    refine Ev.and ?_ (Ev.not_iff.mpr fun ha => hs ⟨x, hc x hx, hx', ha⟩)
    evt [hr x (hc x hx), he, hx'] with hr he hx
    exact hr.trans (he hx)
  evt [hv]
  exact ⟨∅, finite_empty, by simp [PairwiseDisjoint], by simp,
    fun x hx _ => ⟨(hv x hx).1, fun ha => False.elim ((hv x hx).2 ha)⟩⟩

/-! ### Arena-wide ambient for use near the cusp

We splice only near nodes. Thus on the frontier, exactly the
correct principal field: the barrier condition is preserved.
We also preserve it near the cusp (for both local and long estimates).
-/

private theorem cusp_safe :
    ∃ d : ℝ, 0 < d ∧
      ∀ x : X 4, (x ∈ frontier D ∨ ‖j.D.rel x‖ ≤ d) → ∀ y ∈ j.nodes, d ≤ dist x y := by
  refine Job.uniform_away _ fun _ hd _ hx => ?_
  rcases Ev.or_iff.mp hx with hx|hx
  · by_contra hn
    obtain ⟨i, n, hc⟩ := Job.near_node hn
    exact Ev.not_iff.mp (hx.mono fun hx hi => hx.2 hi) (h.near_node_inside hc)
  · exact h.source_away (squeeze_zero_norm' hx hd)

theorem cusp_shore :
    ∃ q : ℋ (LinearEq IdS), Moored q ∧
      Ev (∀ x ∈ frontier D, Barrier D (q.wp x).metric x) ∧
      ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv (j.D.rel x) 0 →
        Ev (q x = replacePot (A) (B) x) := by
  obtain ⟨d, hd, hv⟩ := h.cusp_safe
  let χ := 1 - fog j.nodes (d/2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub (fog_contDiff (half_pos hd) _)
  have hp : Cyl.Periodic χ j.root.L :=
    fun x => congrArg (1 - ·) (fog_periodic (half_pos hd) (s := j.nodes)
      (fun y => by simpa [Job.echo] using j.echo_vertices (p := y) (w := 0) 1) x)
  obtain ⟨b, a, he⟩ := h.pin_seed.envelope
  let u : ℋ (LinearEq IdS) := fun y => b y + χ y • (replacePot a b y - b y)
  have ht : Ev (Cyl.Periodic u j.root.L) := by
    evt [he.periodic] with ha
    exact Function.Periodic.add he.ref_per
      (fun x => congrArg₂ (· • ·) (hp x) (Function.Periodic.sub (replacePot_periodic ha he.ref_per) he.ref_per x))
  obtain ⟨q, hm, hq⟩ := moor_tube h.pos ht (fun x z hc hx => by
    refine ⟨_, (fixed_calm he.ref hc).blend ?_ (CAt.lower hf.contDiffAt le_top) hc⟩
    by_cases hz : z ∈ j.nodes
    · right
      filter_upwards [fog_eventually_one (half_pos hd) hz (by simpa using (half_pos hd).le)] with y hy
      simp [χ, hy]
    · exact .inl (tame_lift h.pin_seed he hc hx (fun hx => h.pin_tame hx hc (fun _ => hz))))
  have hh : Ev (∀ x ∈ D, (x ∈ frontier D ∨ ‖j.D.rel x‖ ≤ d) →
      q x = replacePot (A) (B) x) := by
    evt [he.eq, hq] with ha hq
    intro x hx hh
    have hx' : χ x = 1 := by
      have he := fog_eq_zero (half_pos hd) (x := x) (s := j.nodes)
        (fun y hy => by simpa only [two_mul, add_halves] using hv x hh y hy)
      simp [χ, he]
    rw [hq (h.inside hx)]
    change b x + χ x • (replacePot a b x - b x) = _
    rw [hx', one_smul, add_sub_cancel, replacePot_apply, replacePot_apply, ha hx, he.ref_eq hx]
  refine ⟨q, hm, ?_, fun x hx hr => ?_⟩
  · evt [hh, h.pin_shaped] with hh ha
    intro x hx
    have e := hh x (h.pin_seed.valid.closed.frontier_subset hx) (.inl hx)
    rw [show q.wp x = (A x).p from (congrArg Prod.fst e).trans rfl]
    exact ha.barrier x hx
  · have he : Ev (‖j.D.rel x‖ ≤ d) := hr.norm (ge_mem_nhds (by simpa using hd))
    evt [hh, hx, he]
    exact hh x hx (.inr he)

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
