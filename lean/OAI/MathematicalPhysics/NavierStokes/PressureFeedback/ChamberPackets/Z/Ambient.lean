module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Pose
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SoftInterpolationAndIntegration


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open FieldOps
open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## Ambient sampling at the base configuration
-/

section Depth

variable {k : ℕ} {s : Stage c k} {a : Slot} {n : ℕ} {f : Film E} {A : ℝ}

/-- Like `Ambient` at a variable (possibly lesser) depth. -/
structure Depth (p : CostBounds) (n : ℕ) (f : Film E) (A : ℝ) : Prop where
  limit : n ≤ 2 * p.T
  good : Good f
  jet (t) : JetBoundOn n 2 (p.a 700.5)⁻¹ (f t) univ A

variable [FiniteDimensional ℝ E]

omit [p.Ready] [FiniteDimensional ℝ E] in
theorem Depth.nonneg (h : Depth p n f A) : 0 ≤ A := (h.jet 0).nonneg univ_nonempty

omit [p.Ready] [FiniteDimensional ℝ E] in
theorem Depth.order (h : Depth p n f A) {m} (hm : m ≤ n) : Depth p m f A :=
  ⟨hm.trans h.limit, h.good, fun t => (h.jet t).order hm⟩

theorem Depth.next (h : Depth p (n + 1) f A) : Depth p n (dx f) (p.a 701 * A) := by
  have l : n ≤ 2 * p.T := (Nat.le_succ _).trans h.limit
  have m : (n : ℝ) ≤ 2 * p.T := by exact_mod_cast l
  refine ⟨l, h.good.fderiv, fun t => ((h.jet t).fderiv (by spend [])).weaken ?_⟩
  rw [max_eq_right (by norm_num)]
  spend [h.nonneg, m, Nat.cast_nonneg (α := ℝ) n]

omit [FiniteDimensional ℝ E] in
theorem Depth.strong (h : Depth p n f A) (hn : 398 ≤ n) :
    Strong p 397 f (p.a 701 * A) := by
  refine ⟨h.good, fun t => ?_⟩
  have j := ((h.jet t).order hn).orderChange (τ := 1) (b := 1) zero_le_one (by norm_num)
  have jd := j.shrink (s := p.V⁻¹) (by push_cast; spend [])
  exact (jd.holder (k := 397) convex_univ (by constructor <;> norm_num) (by spend [])).weaken
    (by push_cast; spend [h.nonneg])

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- Charge angular derivatives, spending one level on the ambient field
per generator. -/
private theorem query_micro (h : Depth p (398 + n) f A) (z) :
    QC (micro p) 397 n (gens c z) (f t ∘ s.y t) (strip p z ∩ c.C 950) univ
      (p.a 880.5 * A) := by
  induction n using Nat.strong_induction_on generalizing E A with
  | h n ih =>
    apply QC.of_gdir (by spend [h.nonneg]) ((h.good.smooth t).comp (s.smooth_y t))
    · intro b _
      have route : Route p (slice (s.y t) b) := s.site_route t (fun _ => b)
      exact ((to_micro (route.comp le_rfl ((h.strong (by omega)).sharp t))).weaken
        (by spend [h.nonneg])).subset (subset_univ _)
    intro m hm i
    let v := gens c z i
    have eq : gdir v (f t ∘ s.y t) =
        fun x => (dx f t ∘ s.y t) x (gdir v (s.y t) x) := by
      funext x
      rw [gdir, fderiv_comp x (h.good.diff t _) ((s.smooth_y t).differentiable (by simp) _)]
      rfl
    rw [eq]
    have ml : m ≤ 2 * p.T := by have := h.limit; omega
    have dy := ((s.tiny_y t z i).order (by decide : 397 ≤ 400)).depth ml
    have mr : (m : ℝ) ≤ 2 * p.T := by exact_mod_cast ml
    exact ((ih m hm (h.order (by omega)).next).clm_apply dy).weaken
      (by spend [mr, Nat.cast_nonneg (α := ℝ) m, h.nonneg])

private theorem query_ultra (h : Depth p n f A) (hn : 398 + p.T ≤ n)
    {i} (hi : window i) :
    Ultra c 397 (s.observe t i (f t)) (p.a 880.85 * A) := by
  intro z
  have mask := (s.ok.C.ultra hi.level z).order (by decide : 397 ≤ 400)
  have smooth := mask.smooth.smul ((h.good.smooth t).comp (s.smooth_y t))
  have ha : 0 ≤ p.a 880.84 * A := by spend [h.nonneg]
  refine (QC.glue p.V_pos smooth ha (fun x _ => ?_)).weaken (by spend [h.nonneg])
  by_cases hx : ∃ y ∈ ball x p.V⁻¹, c.C.cut i y ≠ 0
  · obtain ⟨y, hy, hv⟩ := hx
    have sub : ball x p.V⁻¹ ⊆ c.C 950 := by
      refine Subset.trans ?_ ((s.ok.C.margin ⟨by norm_num, by norm_num⟩
        (hi.support s.ok hv)).trans (s.ok.C.mono (by linarith only [p.tick_le])))
      intro r hr
      exact (dist_triangle r x y).trans
        ((add_le_add (mem_ball.mp hr).le (mem_ball'.mp hy).le).trans (by spend []))
    have q := qc_from_micro (by decide) (s.query_micro t (h.order hn) z)
    exact ((mask.subset inter_subset_left Subset.rfl).smul
      (q.subset (inter_subset_inter Subset.rfl sub) Subset.rfl)).weaken (by spend [h.nonneg])
  · push Not at hx
    refine (QC.zero.weaken ha).congr smooth (fun y hy b _ => ?_)
    have nh := (continuous_fst.continuousAt (x := (y, b))) (isOpen_ball.mem_nhds hy.2)
    filter_upwards [nh] with u hu
    simp [blank, hx _ hu]

theorem taste_ball (ha : a.Ok) (h : Depth p n f A) (hn : 398 + p.T ≤ n) :
    Ball c 397 a (c.wall.shade • atPositions f s.base) (p.a 881 * A) :=
  (s.ball_observed ha le_rfl ((h.strong (by omega)).weaken (by spend [h.nonneg]))
    (fun t => s.query_ultra t h hn (slot_window ha))).weaken (by spend [h.nonneg])

end Scene

/-- Lens applied to an ambient-field sample. -/
def sampleAt (c : Camera p) (X : Film R3) (f : Film E) :=
  c.wall.lens • atPositions f X

theorem Stage.sample_plus (s : Stage c k) (ha : a.Ok) (h : Depth p n f A) (hn : 399 + p.T ≤ n) :
    PlusBall c k a (sampleAt c s.base f) (p.a 881.5 * A) := by
  have hk := s.limit
  have v := s.taste_ball ha h (by omega)
  have dv := s.taste_ball ha ((h.order (show 398 + p.T + 1 ≤ n by omega)).next) le_rfl
  exact (s.base_plus ha h.good.diff ((v.order (by omega)).weaken (by spend [h.nonneg]))
    (dv.order (by omega))).weaken (by spend [h.nonneg])

end Depth

/-!
## Sampling along segments of configurations
-/

section Segment

variable [FiniteDimensional ℝ E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

variable {X Y : Film R3} {d : ℝ}

variable {f : Film E} {n : ℕ}

namespace Pose

theorem crude_shaded (hx : Pose s a X) (hf : Strong p (k + 1) f A) :
    Ball c (k + 1) a (c.wall.shade • atPositions f X) (p.x 1.14 * A) := by
  let r t := glass c (s.base t)
  have hr t : Route p (r t) := (s.port_gate t).route_glass
  have ds t := (hx.bound.good s.ok).smooth t
  have hk := s.limit
  refine .bad ((taste_route s.ok hx.moves (by omega) (fun t => r t + (X - s.base) t)
    (fun t => (hr t).smooth.add (ds t)) (fun t => ?_) (fun t x h => ?_) hf).weaken
    (by spend [hx.ok.le_eps p, hf.nonneg]))
  · have d : fderiv ℝ (r t + (X - s.base) t) = fderiv ℝ (r t) + dx (X - s.base) t :=
      funext fun x => fderiv_add ((hr t).smooth.differentiable (by simp) x)
        ((ds t).differentiable (by simp) x)
    rw [Nat.add_sub_cancel, d]
    exact (((hr t).sharp.order (by omega)).add
      ((hx.bound.grad.strong s.ok hx.ok s.lo).sharp t)).weaken (by spend [])
  · simp [r, (s.port_gate t).glass_eq h]

theorem jac_price (hx : Pose s a X) : Ball c k a (c.wall.shade • dx X) (p.a 881.2) := by
  have d := hx.around.derivative
  have de {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g : Film F}
      (h : c.wall.Here (f - g)) : c.wall.shade • f = f - g + c.wall.shade • g :=
    sub_eq_iff_eq_add.mp (by rw [← smul_sub, shade_here s.ok h])
  rw [de d.here]
  exact (d.ball.add (s.jac_base hx.ok)).weaken (by spend [])

theorem crude_sample (hx : Pose s a X) (h : Depth p n f A) (hn : 399 ≤ n) :
    PlusBall c k a (sampleAt c X f) (p.x 1.15 * A) := by
  have hk := s.limit
  have v := hx.crude_shaded ((h.strong (by omega)).order (by omega))
  have dv := hx.crude_shaded (((h.order hn).next.strong le_rfl).order (by omega))
  exact (s.taste_plus hx.ok hx.moves hx.jac_price h.good.diff
    (v.weaken (by spend [h.nonneg])) (dv.order (by omega))).weaken (by spend [h.nonneg])

end Pose

private theorem chord_sub (X Y Z : Film R3) (r) :
    chordAt X Y r - Z = r • (X - Z) + (1 - r) • (Y - Z) := by
  unfold chordAt
  rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
  abel

section

omit [p.Ready]

private theorem chord_plus {Z} (hc : c.Ok) (hx : PlusBall c k a (X - Z) d)
    (hy : PlusBall c k a (Y - Z) d) {r} (hr : r ∈ Icc (0 : ℝ) 1) :
    PlusBall c k a (chordAt X Y r - Z) d := by
  rw [chord_sub]
  refine ((hx.const_smul _ hc).add (hy.const_smul _ hc) hc).weaken ?_
  rw [abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.mpr hr.2), ← add_mul, add_sub_cancel, one_mul]

theorem Pose.chord (hx : Pose s a X) (hy : Pose s a Y)
    {r} (hr : r ∈ Icc (0 : ℝ) 1) : Pose s a (chordAt X Y r) :=
  ⟨hx.ok, by rw [chord_sub]; exact (hx.here.const_smul _).add (hy.here.const_smul _),
    chord_plus s.ok hx.bound hy.bound hr⟩

theorem Duo.chord {Z} (hx : Duo s a X Z d) (hy : Duo s a Y Z d)
    {r} (hr : r ∈ Icc (0 : ℝ) 1) : Duo s a (chordAt X Y r) Z d :=
  ⟨hx.left.chord hy.left hr, hx.right, chord_plus s.ok hx.pay hy.pay hr⟩

end

theorem Duo.ftc (h : Duo s a X Y d) (hf : Good f)
    {g} (hg : Good g)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, PlusBall c k a
      (sampleAt c (chordAt X Y r) (dx f) - g) A) :
    PlusBall c k a (sampleAt c X f - sampleAt c Y f - applyTo g (X - Y))
      (p.a 880.2 * A * d) := by
  have fee := PlusBall.segment_sub s.ok h.ok hf h.right.good (h.pay.good s.ok)
    (isCompact_closedBall ..) h.here.support (good_lens c) hg
    (fun r hr => (hd r hr).clm h.pay s.ok h.ok s.hi)
  have hA := (hd 0 (left_mem_Icc.mpr zero_le_one)).nonneg
  exact fee.weaken (by spend [hA, h.nonneg])

theorem Duo.segment (h : Duo s a X Y d) (hf : Good f)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, PlusBall c k a (sampleAt c (chordAt X Y r) (dx f)) A) :
    PlusBall c k a (sampleAt c X f - sampleAt c Y f) (p.a 880.2 * A * d) :=
  (h.ftc hf (g := 0) (.of_contDiff contDiff_const)
    (by simpa only [sub_zero])).congr (by simp [applyTo])

end Segment

/-!
## Ambient transfer to perturbed configurations
-/

section Ambient

variable [FiniteDimensional ℝ E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

variable {X Y : Film R3} {d : ℝ}

variable {f : Film E} {n : ℕ}

def threshold (p : CostBounds) := 399 + p.T + rounds p

theorem room (p : CostBounds) [p.Ready] : threshold p + 2 ≤ 2 * p.T := by
  have h : 401 + rounds p ≤ (p.T : ℝ) := by
    spend [rounds_small p, Nat.cast_nonneg (α := ℝ) (rounds p)]
  have : 401 + rounds p ≤ p.T := by exact_mod_cast h
  unfold threshold
  omega

-- Start with an exponentially bad price on arbitrary displacements,
-- but good price at base. Each round applies segment FTC (to move
-- off the base) and uses smallness of the displacement to reduce
-- the bad price geometrically; budget one depth per round.
private theorem ambient_iterate (hx : Pose s a X) {i}
    (h : Depth p (399 + p.T + i) f A) :
    PlusBall c k a (sampleAt c X f) (fee p (p.a 881.5) 1 i * A) := by
  induction i generalizing E X A with
  | zero =>
    exact (hx.crude_sample h (by omega)).weaken (by
      spend [h.nonneg, fee_zero p (by spend [] : 0 ≤ p.a 881.5) 1])
  | succ i ih =>
    have base := s.sample_plus hx.ok h (by omega)
    have d := hx.around.segment h.good (fun r hr =>
      ih (hx.chord (s.pose hx.ok) hr) (Depth.next (n := 399 + p.T + i) h))
    have price : 0 ≤ fee p (p.a 881.5) 1 i := by
      unfold fee
      spend [Real.exp_pos (-(i : ℝ))]
    refine ((base.add d s.ok).congr (by simp)).weaken ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (fee_step p (by spend []) zero_le_one i) h.nonneg)
    rw [add_mul]
    exact add_le_add le_rfl (by spend [price, h.nonneg])

theorem Pose.sample (hx : Pose s a X) (h : Depth p (threshold p) f A) :
    PlusBall c k a (sampleAt c X f) (p.a 881.6 * A) :=
  (ambient_iterate hx h).weaken (mul_le_mul_of_nonneg_right
    ((fee_last p _ zero_le_one).trans (by spend [])) h.nonneg)

theorem Duo.sample (h : Duo s a X Y d) (hf : Depth p (threshold p + 1) f A) :
    PlusBall c k a (sampleAt c X f - sampleAt c Y f) (p.a 881.7 * A * d) :=
  (h.segment hf.good (fun r hr => (h.left.chord h.right hr).sample hf.next)).weaken
    (by spend [h.nonneg, hf.nonneg])

theorem Duo.curvature {Z} {e : ℝ} (h : Duo s a X Y e)
    (hx : Duo s a X Z d) (hy : Duo s a Y Z d)
    (hf : Depth p (threshold p + 2) f A) :
    PlusBall c k a (sampleAt c X f - sampleAt c Y f -
      applyTo (sampleAt c Z (dx f)) (X - Y)) (p.a 885 * A * d * e) :=
  (h.ftc hf.good ((good_lens c).smul (hf.next.good.comp hx.right.good))
    (fun r hr => (hx.chord hy hr).sample hf.next)).weaken (by spend [h.nonneg, hx.nonneg, hf.nonneg])

end Ambient

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
