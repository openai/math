module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Separation and vertex monads

Some useful characterizations of `Away`. In particular if not
separated from the vertices, a translate approaches a vertex
(`near_vertices`, `near_node`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

set_option autoImplicit false

public section

open Veil Set

variable {S : Set Pt} {x : ℋ Pt}

theorem Away.mono {T : Set Pt} (h : Away S x) (hs : T ⊆ S) : Away T x := /-impl-/
  let ⟨r, hr, he⟩ := h
  ⟨r, hr, he.mono fun h y hy => h y (hs hy)⟩

theorem not_away (h : ¬ Away S x) :
    ∃ y : ℋ Pt, Ev (y ∈ S) ∧ Cv (dist y x) 0 := /-impl-/ by
  by_contra! bad
  refine h (Spillover.right fun r hr _ => Ev.forall_imp.mpr fun y hy => ?_)
  by_contra! hn
  have he : Ev (dist y x ≤ r) :=
    (Ev.not_iff.mpr hn).mono fun e => by rw [dist_comm]; exact le_of_not_ge e
  exact bad y hy (squeeze_zero' (Ev.all dist_nonneg) he hr)

/-- A uniform gap, tested along sequences with an infinitesimal parameter. -/
theorem uniform_away (P : ℝ → Pt → Prop)
    (h : ∀ d : ℋ ℝ, Cv d 0 → ∀ x : ℋ Pt, Ev (P d x) → Away S x) :
    ∃ d > 0, ∀ x, P d x → ∀ y ∈ S, d ≤ dist x y := /-impl-/ by
  refine (Spillover.right (p := fun d => ∀ x, P d x → ∀ y ∈ S, d ≤ dist x y)
    (r := 0) ?_).imp fun _ he => ⟨he.1, Ev.const_iff.mp he.2⟩
  intro d hd _
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨r, hr, he⟩ := h d hd x hx
  evt [he, hd.ev (ge_mem_nhds hr)] with he hd
  exact fun y hy => hd.trans (he y hy)

variable {c : Source.Config} {j : Job c}

/-- If not separated, there is a vertex and shifts so the shifted sequence
converges to that vertex. -/
theorem near_vertices {w : ℝ} (hx : ¬ Away (j.vertices w) x)
    (hc : ∀ i, ContinuousOn (j.beam i).a.pos (Metric.closedBall (j.tv i) w)) :
    ∃ (i : j.Id) (n : ℋ ℤ) (t : ℝ), |t - j.tv i| ≤ w ∧
      Cv (j.echo n x) ((j.beam i).a.pos t) := /-impl-/ by
  obtain ⟨y, hy, he⟩ := not_away hx
  obtain ⟨i, hi⟩ := Ev.exists_finite.mp hy
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp hi
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp hn
  have hb : Ev (t ∈ Metric.closedBall (j.tv i) w) := ht.mono fun h => h.2
  obtain ⟨u, hu, cu⟩ := exists_cv_mem (isCompact_closedBall ..) hb
  refine ⟨i, -n, u, hu, ?_⟩
  have cy : Cv ((j.beam i).a.pos t) ((j.beam i).a.pos u) :=
    (hc i u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cu, hb⟩)
  have cv : Cv (j.echo (-n) y) ((j.beam i).a.pos u) :=
    cy.congr_ev (ht.mono fun h => h.1.symm)
  exact cv.congr_dist (by simpa only [echo, dist_add_right] using he)

theorem near_node (hx : ¬ Away j.nodes x) :
    ∃ (i : j.Id) (n : ℋ ℤ), Cv (j.echo n x) (j.vertex i) := /-impl-/ by
  obtain ⟨i, n, t, ht, hc⟩ := near_vertices hx (by simp)
  have e : t = j.tv i := sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  rw [e] at hc
  exact ⟨i, n, hc⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job
