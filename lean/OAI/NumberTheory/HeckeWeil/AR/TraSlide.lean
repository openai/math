module

public import OAI.NumberTheory.HeckeWeil.AR.TraCore

/-!
# Transverse projection and longitudinal translation

Longitudinal slides act by translating path time. Taking projections
and allowing these slides gives a dense subset: this just amounts to
representing by exact flow paths from some time.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*} [Cat X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

/-- Projection: run forward from x at time 0. -/
def proj (D : Tits X) (x : X) : Tra D := point D (flow D x)

/-- Longitude motion: forward if s positive. -/
def slide (a : Tra D) (s : ℝ) : Tra D :=
  point D (fun t => a.rep (t + s))

lemma good_flow (D : Tits X) (x : X) : Good D (flow D x) :=
  fun ε hε => (eventually_ge_atTop 0).mono fun s hs t ht => by
    rw [← flow_add D x hs (sub_nonneg.mpr ht), add_sub_cancel, dist_self]
    exact hε

lemma lim_proj (D : Tits X) (x : X) : Lim (flow D x) (proj D x) :=
  (good_flow D x).lim_point

lemma dist_proj_le (D : Tits X) (x y : X) :
    dist (proj D x) (proj D y) ≤ dist x y :=
  le_of_tendsto' ((lim_proj ..).dist (lim_proj ..)) fun _ => dist_flow_le ..

@[simp] lemma proj_zero (D : Tits X) : proj D 0 = 0 :=
  (lim_proj D 0).eq lim_zero fun _ => flow_zero ..

@[fun_prop] lemma continuous_proj : Continuous (proj D) :=
  LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun x y => by simpa using dist_proj_le D x y)

private lemma time_add (u : ℝ) : Tendsto (fun t => t + u) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

lemma Good.slide (hp : Good D p) (u : ℝ) :
    Good D (fun t => p (t + u)) := by
  intro ε hε
  filter_upwards [(time_add u).eventually (hp _ hε)] with s hs
  intro t ht
  simpa using hs (t + u) (add_le_add_left ht u)

lemma Lim.slide (hp : Lim p a) (u : ℝ) :
    Lim (fun t => p (t + u)) (slide a u) :=
  (a.lim_rep.good.slide u).lim_point.congr_dist ((a.lim_rep.dist_zero hp).comp (time_add u))

@[simp] lemma dist_slide (a b : Tra D) (s : ℝ) :
    dist (slide a s) (slide b s) = dist a b :=
  tendsto_nhds_unique ((a.lim_rep.slide s).dist (b.lim_rep.slide s))
    ((a.lim_rep.dist b.lim_rep).comp (time_add s))

@[simp] lemma slide_zero (a : Tra D) : slide a 0 = a :=
  (a.lim_rep.slide 0).eq a.lim_rep fun t => by rw [add_zero]

lemma slide_slide (a : Tra D) (s t : ℝ) : slide (slide a s) t = slide a (s + t) :=
  ((a.lim_rep.slide s).slide t).eq (a.lim_rep.slide (s + t)) fun _ => by
    rw [add_assoc, add_comm t]

lemma proj_flow (D : Tits X) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    proj D (flow D x s) = slide (proj D x) s :=
  ((lim_proj ..).congr ((eventually_ge_atTop 0).mono fun t ht => by
    rw [← flow_add D x hs ht, add_comm])).unique ((lim_proj ..).slide s)

lemma Lim.slide_flow (hp : Lim p a) {s : ℝ} (hs : 0 ≤ s) :
    Lim (fun t => flow D (p t) s) (Tra.slide a s) := by
  apply (hp.slide s).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp.good _ hε] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  simpa using ht (t + s) (le_add_of_nonneg_right hs)

lemma dist_slide_self (a : Tra D) (s t : ℝ) :
    dist (slide a s) (slide a t) = |s - t| * size (D 1) := by
  let u := -(s ⊓ t)
  have hs : 0 ≤ s + u := sub_nonneg.mpr inf_le_left
  have ht : 0 ≤ t + u := sub_nonneg.mpr inf_le_right
  rw [← dist_slide _ _ u, slide_slide, slide_slide]
  exact UL.unique_real (U := sky)
    ((a.lim_rep.slide_flow hs).ultra.dist (a.lim_rep.slide_flow ht).ultra)
    tendsto_const_nhds fun _ => by rw [dist_flow_time D _ hs ht, add_sub_add_right_eq_sub]

@[fun_prop] lemma continuous_slide :
    Continuous (fun p : Tra D × ℝ => slide p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have k := ((continuous_fst.dist (continuous_const (y := z.1))).add
    (((continuous_snd.sub (continuous_const (y := z.2))).abs).mul
      (continuous_const (y := size (D 1))))).tendsto z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dist_self, sub_self,
    abs_zero, zero_mul, zero_add] at k
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) k
  simpa only [dist_slide, dist_slide_self] using! dist_triangle (slide p.1 p.2)
    (slide z.1 p.2) (slide z.1 z.2)

lemma Lim.tendsto_slide_proj (hp : Lim p a) :
    Tendsto (fun t => Tra.slide (proj D (p t)) (-t)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp.good _ (half_pos hε)] with t ht
  exact (le_of_tendsto (((lim_proj ..).slide _).dist hp)
    ((eventually_ge_atTop t).mono fun _ hu => (ht _ hu).le)).trans_lt (half_lt_self hε)

@[elab_as_elim]
lemma induction {P : Tra D → Prop} (a : Tra D) (h : IsClosed {a | P a})
    (base : ∀ x s, P (slide (proj D x) s)) : P a :=
  h.mem_of_tendsto a.lim_rep.tendsto_slide_proj (.of_forall fun _ => base ..)

lemma induction₂ {P : Tra D → Tra D → Prop} (a b : Tra D)
    (h : IsClosed {p : Tra D × Tra D | P p.1 p.2})
    (base : ∀ x y s, P (slide (proj D x) s) (slide (proj D y) s)) : P a b :=
  h.mem_of_tendsto
    (a.lim_rep.tendsto_slide_proj.prodMk_nhds b.lim_rep.tendsto_slide_proj)
    (.of_forall fun _ => base ..)

/-- Coordinate in slide direction (scaled using time-one displacement). -/
def longitude (a : Tra D) : ℝ := pair a (slide 0 1)

end Tra

end OAI.NumberTheory.HeckeWeil.AR
