module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksSeamFan
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Future integration and fan calculus

For PRS I.D (seam data, adiabatic fitting). The operator
`back a f` solves y' = a y − f, selected to be bounded in the future
(a positive with a lower bound). Also its iterates with constant
coefficient, as a smoother. Passing the fan tests: the inputs
may need exactly synchronized times; the output does not.

Key estimate: the residual of an equation like this must control
the size of a bounded solution at s, somewhere to the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped FilterAll RealArith

open Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded equation on a future half-line. -/
structure RayEq (y : ℝ → E) (dy : ℝ → E) (s : ℝ) : Prop where
  deriv : ∀ t ≥ s, HasDerivAt y (dy t) t
  bd : ∃ C, ∀ t ≥ s, ‖y t‖ ≤ C

namespace RayEq

variable {y z dy dz : ℝ → E} {s : ℝ}

lemma const (b : E) (s : ℝ) : RayEq (fun _ => b) (fun _ => 0) s :=
  ⟨fun _ _ => hasDerivAt_const .., ‖b‖, fun _ _ => le_rfl⟩

lemma add (h : RayEq y dy s) (g : RayEq z dz s) :
    RayEq (fun t => y t + z t) (fun t => dy t + dz t) s where
  deriv t ht := (h.deriv t ht).add (g.deriv t ht)
  bd :=
    let ⟨_,h⟩ := h.bd
    let ⟨_,g⟩ := g.bd
    ⟨_, fun _ ht => (norm_add_le ..).trans (add_le_add (h _ ht) (g _ ht))⟩

lemma sub (h : RayEq y dy s) (g : RayEq z dz s) :
    RayEq (fun t => y t - z t) (fun t => dy t - dz t) s where
  deriv t ht := (h.deriv t ht).sub (g.deriv t ht)
  bd :=
    let ⟨_,h⟩ := h.bd
    let ⟨_,g⟩ := g.bd
    ⟨_, fun _ ht => (norm_sub_le ..).trans (add_le_add (h _ ht) (g _ ht))⟩

lemma smul (h : RayEq y dy s) (b : ℝ) :
    RayEq (fun t => b • y t) (fun t => b • dy t) s where
  deriv t ht := (h.deriv t ht).const_smul b
  bd :=
    let ⟨_,h⟩ := h.bd
    ⟨_, fun _ ht => (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left (h _ ht) (norm_nonneg _))⟩

lemma shift {r : ℝ} (h : RayEq y dy (r+s)) :
    RayEq (fun t => y (r+t)) (fun t => dy (r+t)) s where
  deriv t ht := (h.deriv _ (by gcongr)).comp_const_add _ _
  bd :=
    let ⟨_,h⟩ := h.bd
    ⟨_, fun _ _ => h _ (by gcongr)⟩

lemma later (h : RayEq y dy s) {t : ℝ} (ht : s ≤ t) : RayEq y dy t :=
  let ⟨_,h1⟩ := h.bd
  ⟨fun _ hu => h.deriv _ (ht.trans hu), _, fun _ hu => h1 _ (ht.trans hu)⟩

lemma witness (h : RayEq y dy s) {b : ℝ} (hb : 0 < b) :
    ∃ t, s ≤ t ∧ ‖y s‖ ≤ Real.exp (-(b*(t-s))) * ‖y t‖ ∧
      ∀ a ≥ b, (a-b) * ‖y s‖ ≤ Real.exp (-(b*(t-s))) * ‖a • y t - dy t‖ := by
  obtain he|he := (norm_nonneg (y s)).eq_or_lt
  · exact ⟨s, le_rfl, by simp, fun _ _ => by rw [← he, mul_zero]; positivity⟩
  obtain ⟨g,hg,e⟩ := exists_dual_vector'' ℝ (y s)
  have bound (x : E) : g x ≤ ‖x‖ :=
    (le_abs_self _).trans (by
      simpa using (g.le_opNorm x).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg x)))
  let f t := Real.exp (-(b*(t-s))) * g (y t)
  have fs : f s = ‖y s‖ := by simpa [f] using e
  have hd t (ht : s ≤ t) :
      HasDerivAt f (Real.exp (-(b*(t-s))) * (g (dy t) - b * g (y t))) t := by
    refine ((((hasDerivAt_id' t).sub_const s).const_mul b).neg.exp.mul
      (g.hasFDerivAt.comp_hasDerivAt t (h.deriv _ ht))).congr_deriv ?_
    simp only [Function.comp_apply]
    rarith
  obtain ⟨C,hC⟩ := h.bd
  have lim : Tendsto (fun u => Real.exp (-(b*u))*C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id, zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hb)).mul_const C
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 0).and (lim.eventually (gt_mem_nhds he))).exists
  have hsu : s ≤ s+u := le_add_of_nonneg_right hu
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hsu)
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
  have hst := fs ▸ (show f s ≤ f t from m (left_mem_Icc.mpr hsu))
  have low : f (s+u) < ‖y s‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((bound _).trans (hC _ hsu)) (Real.exp_pos _).le)
      (by rwa [add_sub_cancel_left])
  have lt : t < s+u := lt_of_le_of_ne ht.2 (ne_of_apply_ne f (low.trans_le hst).ne')
  have hsign := le_of_tendsto ((hd t ht.1).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE _)) (b := 0) (by
      filter_upwards [Ioc_mem_nhdsGT lt] with v hv
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (m ⟨ht.1.trans hv.1.le, hv.2⟩))
        (sub_nonneg.mpr hv.1.le))
  unfold f at hst
  refine ⟨t, ht.1, hst.trans (mul_le_mul_of_nonneg_left (bound _) (Real.exp_pos _).le), ?_⟩
  intro a ha
  refine (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr ha)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (bound _) (Real.exp_pos _).le))
  rw [map_sub, map_smul, smul_eq_mul]
  rarith [hsign]

lemma unique (h : RayEq y dy s) (g : RayEq z dz s)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ t ≥ s, ∃ a ≥ c, a • y t - dy t = a • z t - dz t) :
    y s = z s := by
  obtain ⟨t,ht,-,ht'⟩ := (h.sub g).witness (half_pos hc)
  obtain ⟨a,ha,e⟩ := he t ht
  have ha' := (half_lt_self hc).trans_le ha
  specialize ht' a ha'.le
  rw [smul_sub, sub_sub_sub_comm, e, sub_self, norm_zero, mul_zero] at ht'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right ht' (sub_pos.mpr ha')))

end RayEq

/-! ## Solver -/

def damp (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(∫ t in (0:ℝ)..s, a t))

def back (a : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : E :=
  (damp a s)⁻¹ • ∫ t in Ioi s, damp a t • f t

lemma damp_pos (a : ℝ → ℝ) (s : ℝ) : 0 < damp a s := Real.exp_pos _

lemma deriv_damp {a : ℝ → ℝ} (ha : Continuous a) (s : ℝ) :
    HasDerivAt (damp a) (damp a s * -a s) s := by
  have h : HasDerivAt (fun u => ∫ t in (0:ℝ)..u, a t) (a s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable ..) (ha.stronglyMeasurableAtFilter ..) ha.continuousAt
  exact h.neg.exp

variable {a : ℝ → ℝ} {f : ℝ → E} {c : ℝ}

lemma damp_le (ha : Continuous a) (ha' : ∀ t, c ≤ a t) {s t : ℝ} (ht : s ≤ t) :
    damp a t ≤ damp a s / Real.exp (-c*s) * Real.exp (-c*t) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (ha.intervalIntegrable 0 s) (ha.intervalIntegrable s t)
  have e : (∫ _ in s..t, c) ≤ ∫ u in s..t, a u :=
    intervalIntegral.integral_mono ht intervalIntegrable_const
      (ha.intervalIntegrable ..) ha'
  rw [intervalIntegral.integral_const, smul_eq_mul] at e
  unfold damp
  rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  rarith [h, e]

lemma back_bound (hc : 0 < c) (ha : Continuous a) (ha' : ∀ t, c ≤ a t)
    (hf : Continuous f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (s : ℝ) :
    IntegrableOn (fun t => damp a t • f t) (Ioi s) ∧ ‖back a f s‖ ≤ C / c := by
  have hd : Continuous (damp a) :=
    continuous_iff_continuousAt.mpr (fun t => (deriv_damp ha t).continuousAt)
  let K := damp a s / Real.exp (-c*s)
  have h1 : IntegrableOn (fun t => K * Real.exp (-c*t) * C) (Ioi s) :=
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) s).const_mul K).mul_const C
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioi s)),
      ‖damp a t • f t‖ ≤ K * Real.exp (-c*t) * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := damp_le ha ha' (mem_Ioi.mp ht).le
    rw [norm_smul, Real.norm_of_nonneg (damp_pos ..).le]
    exact mul_le_mul h (hC t) (norm_nonneg _) ((damp_pos ..).le.trans h)
  refine ⟨h1.mono' (hd.smul hf).aestronglyMeasurable h2, ?_⟩
  unfold back
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (damp_pos ..).le,
    inv_mul_le_iff₀ (damp_pos ..)]
  refine (norm_integral_le_of_norm_le h1 h2).trans ?_
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  apply le_of_eq
  dsimp [K]
  field_simp

/-- A bounded regular signal. -/
structure Signal (f : ℝ → E) : Prop where
  cont : Continuous f
  bd : ∃ C, ∀ t, ‖f t‖ ≤ C

/-- Characterizes the output under mild assumptions. -/
structure Returns (a : ℝ → ℝ) (f y : ℝ → E) : Prop where
  bd : ∃ C, ∀ t, ‖y t‖ ≤ C
  deriv : ∀ t, HasDerivAt y (a t • y t - f t) t

lemma Returns.ray {y : ℝ → E} (h : Returns a f y) (s : ℝ) :
    RayEq y (fun t => a t • y t - f t) s :=
  let ⟨_,e⟩ := h.bd
  ⟨fun t _ => h.deriv t, _, fun _ _ => e _⟩

lemma Returns.signal {y : ℝ → E} (h : Returns a f y) : Signal y :=
  ⟨continuous_iff_continuousAt.mpr (fun _ => (h.deriv _).continuousAt), h.bd⟩

lemma Returns.causal {b : ℝ → ℝ} {g y z : ℝ → E}
    (hy : Returns a f y) (hz : Returns b g z)
    (hc : 0 < c) (ha' : ∀ t, c ≤ a t)
    {s : ℝ} (e : ∀ t ≥ s, a t = b t ∧ f t = g t) :
    y s = z s := by
  apply (hy.ray s).unique (hz.ray s) hc
  intro t ht
  refine ⟨_, ha' t, ?_⟩
  rw [(e t ht).1, (e t ht).2, sub_sub_cancel, sub_sub_cancel]

lemma back_ok [CompleteSpace E] (hc : 0 < c) (ha : Continuous a) (ha' : ∀ t, c ≤ a t)
    (hf : Signal f) : Returns a f (back a f) := by
  obtain ⟨_,hC⟩ := hf.bd
  have h := back_bound hc ha ha' hf.cont hC
  refine ⟨⟨_,fun t => (h t).2⟩, ?_⟩
  intro s
  let g t := damp a t • f t
  have hd : Continuous (damp a) :=
    continuous_iff_continuousAt.mpr (fun t => (deriv_damp ha t).continuousAt)
  have hg : Continuous g := hd.smul hf.cont
  have hf' : HasDerivAt (fun r => ∫ t in Ioi r, g t) (-g s) s := by
    have hright : HasDerivAt (fun r => ∫ t in s..r, g t) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable ..)
        (hg.stronglyMeasurableAtFilter ..) hg.continuousAt
    refine (hright.const_sub (∫ t in Ioi s, g t)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun r => by
      have e := intervalIntegral.integral_Ioi_sub_Ioi' (h s).1 (h r).1
      exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp e)).symm
  have hn := (damp_pos a s).ne'
  refine (((deriv_damp ha s).inv hn).smul hf').congr_deriv ?_
  rw [smul_neg]
  unfold back g
  rw [Pi.inv_apply, inv_smul_smul₀ hn, add_comm, sub_eq_add_neg, smul_smul,
    show -(damp a s * -a s) / damp a s ^ 2 = a s * (damp a s)⁻¹ by field_simp]

/-! ## Estimates -/

namespace RayEq

variable {y dy : Hy (ℝ → E)} {s : Hy ℝ}

lemma estimate {a : Hy (ℝ → ℝ)} {d : Hy ℝ} (h : Ev (RayEq y dy s)) (hc : 0 < c)
    (ha : ∀ t : Hy ℝ, Ev (s ≤ t) → Ev (2*c ≤ a t))
    (hf : ∀ t : Hy ℝ, Ev (s ≤ t) → ‖a t • y t - dy t‖ ≲ cost c s d t) :
    ‖y s‖ ≲ d := by
  obtain ⟨t,h1⟩ := ev_exists.mp (h.mono fun h => h.witness hc)
  have ht := ha t h1.left
  have le : Ev (c * ‖y s‖ ≤ Real.exp (-(c*(t-s))) * ‖a t • y t - dy t‖) := by
    filter_upwards [h1,ht] with i hi ha
    exact (mul_le_mul_of_nonneg_right (show c ≤ a t - c by rarith [ha])
      (norm_nonneg _)).trans (hi.2.2 _ (by rarith [ha,hc]))
  have b := (Bound.refl (Real.exp (-(c*(t-s))))).mul (hf t h1.left)
  have b' := b.congr (filter_all _ => rfl) (show Ev (_ = d) from filter_all _ => by
    rw [cost, mul_left_comm, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one])
  exact (b'.const_mul c⁻¹).transV (filter_all _ => (le_inv_mul_iff₀ hc).mpr ¡le)

lemma kill (h : Ev (RayEq y dy s)) (hc : 0 < c) {k : ℝ} (hk : 2*c < k)
    (hy : ∀ t : Hy ℝ, Ev (s ≤ t) → ‖y t‖ ≲ Real.exp (c*(t-s)))
    (hf : ∀ t : Hy ℝ, Ev (s ≤ t) → t-s ≲ 1 → k • y t - dy t ⇢ 0) :
    y s ⇢ 0 := by
  obtain ⟨t,ht⟩ := ev_exists.mp (h.mono fun h => h.witness (show 0 < 2*c by positivity))
  by_cases hb : t-s ≲ 1
  · obtain ⟨_,e⟩ := hb.nearS
    have he := (Near.const (k-2*c)⁻¹).mul
      (((Near.const (2*c)).mul e).neg.expS.mul (hf t ht.left hb).norm)
    simp only [norm_zero, mul_zero] at he
    exact he.squeezeV (filter_all _ =>
      (le_inv_mul_iff₀ (sub_pos.mpr hk)).mpr ((¡ht).2.2 _ hk.le))
  have hn : Near atTop (t-s) := by
    refine near_atTop.mpr fun x => ?_
    by_contra g
    apply hb
    exact bound_one_iff.mpr ⟨x, filter_all _ => by
      rw [abs_of_nonneg (sub_nonneg.mpr (¡ht).1)]
      exact le_of_not_ge ¡(ev_not.mpr g)⟩
  have hdec : Real.exp (-(2*c*(t-s))) * Real.exp (c*(t-s)) ⇢ 0 := by
    have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.tendsto.const_mul_atTop hc)
    simp only [← Real.exp_add, two_mul, add_mul, neg_add_rev, add_assoc, neg_add_cancel,
      add_zero]
    exact lim
  exact (((Bound.rfl.mul (hy t ht.left)).trans_strict hdec.tinyS).zeroS).squeezeV
    (filter_all _ => (¡ht).2.1)

end RayEq

lemma diff_small {f g : Hy (ℝ → E)} {s t : Hy ℝ}
    (e : t-s ⇢ 0) (hf : Ev (∀ r ∈ uIcc s t, HasDerivAt f (g r) r))
    (hg : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → ‖g r‖ ≲ 1) :
    f t - f s ⇢ 0 := by
  obtain ⟨C, -, h⟩ := uniformizeBound (fun r => r ∈ uIcc s t)
    (fun r => ‖g r‖) (fun _ => 1) hg
  simp only [abs_norm, abs_one, mul_one] at h
  have ee := (Near.const C).mul e.norm
  rw [norm_zero, mul_zero] at ee
  exact ee.squeezeV (filter_all _ =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hr => ((¡hf) _ hr).hasDerivWithinAt)
      ¡h left_mem_uIcc right_mem_uIcc)

/-! ## Passing the tests -/

lemma Fan.Beam.smulR {p : Fan} {x : Hy (Tri → E)} {u : Hy (Tri → ℝ)} {a : E}
    (h : p.Beam u) (hx : ∀ i : Tri, x i ⇢ a) :
    p.Beam (fun i => u i • x i) :=
  h.apply (fun i => (hx i).map_nhds
    ((ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt))

lemma residual_sec (d k u v : ℝ) (x y f g : E) :
    (k-u) • sec d x y - sec d u v • y + sec d f g =
      k • sec d x y - sec d (u • x - f) (v • y - g) := by
  unfold sec
  rw [sub_smul, smul_comm u, smul_assoc]
  simp only [smul_sub, sub_smul]
  abel

private lemma kill_fan {p : Fan} {y dy : Hy (Tri → ℝ → E)} {k : ℝ} {s : Hy ℝ}
    (h : ∀ i : Tri, Ev (RayEq (y i) (dy i) s)) (hc : 0 < c) (hk : 2*c < k)
    (hy : ∀ (t : Hy ℝ), Ev (s ≤ t) → ∀ i : Tri, ‖y i t‖ ≲ Real.exp (c*(t-s)))
    (hf : ∀ t : Hy ℝ, Ev (s ≤ t) → t-s ≲ 1 → p.Beam (fun i => k • y i t - dy i t)) :
    p.Beam (fun i => y i s) := by
  refine ⟨fun i => by simpa using hy s (filter_all _ => le_rfl) i,
    RayEq.kill (s := s) (y := fun t => p.mix (fun i => y i t))
      (dy := fun t => p.mix (fun i => dy i t)) ?_ hc hk ?_ ?_⟩
  · exact filter_all _ =>
      (((¡(h 0)).smul _).add ((¡(h 1)).smul _)).add ((¡(h 2)).smul _)
  · intro t ht
    have hh (i : Tri) : ‖p.w i • y i t‖ ≲ Real.exp (c*(t-s)) := by
      simpa using (Bound.const (p.w i)).smulV (hy t ht i)
    exact ((hh 0).addV (hh 1)).addV (hh 2)
  · intro t ht hb
    exact (hf t ht hb).bal.congr (filter_all _ => by
      simp only [Fan.mix, smul_add, smul_sub, smul_comm _ k]
      abel)

namespace Lens

variable {A : Type} {S : Scene A} {L : Lens S}
  {f y : A → ℝ → E} {a : A → ℝ → ℝ} {f₀ : ℝ → E} {a₀ : ℝ → ℝ}
  {P : Panel S} {x : Hy A}

/-- If a derivative plays too, the output glows. -/
lemma Plays.glows {g : A → ℝ → E} {g₀ : ℝ → E}
    (h : L.Plays f f₀) (dg : L.Plays g g₀)
    (hd : ∀ (x : Hy A), S.good x → Ev (∀ t, HasDerivAt (f x) (g x t) t)) :
    L.Glows f f₀ := by
  intro Q hQ v t ht
  refine ⟨fun i b => (h hQ _ (ht i).bS).lim i b, (h hQ v (.const _)).beam.change ?_⟩
  intro i
  have hd' (b : Bool) := hd _ (Q.mark i b).good
  apply diff_small (f := fun r => sec (Q.d i)
      (f (Q.u i true) (Q.s i+r)) (f (Q.u i false) (Q.s i+r)))
    (g := fun r => sec (Q.d i)
      (g (Q.u i true) (Q.s i+r)) (g (Q.u i false) (Q.s i+r)))
    ((ht i).diffV (.const _))
  · filter_upwards [hd' true, hd' false] with _ h1 h2
    exact fun r _ => (((h1 _).sub (h2 _)).const_smul (Q.d i)⁻¹).comp_const_add _ _
  · intro r hr
    obtain ⟨_, _, e⟩ := (Near.const _).uIccS (ht i) hr
    exact (dg hQ r e.bS).beam.b i

structure BackHyp (L : Lens S) (a : A → ℝ → ℝ) (a₀ : ℝ → ℝ)
    (f : A → ℝ → E) (f₀ : ℝ → E) (y : A → ℝ → E) : Prop where
  pos : 0 < S.c
  ratio : ∀ r ∈ Icc (-1) 1, 2*S.c < a₀ r
  coef : L.Plays a a₀
  source : L.Plays f f₀
  result : ∀ x : Hy A, S.good x → Ev (Returns (a x) (f x) (y x))

lemma exp_lb {s t : Hy ℝ} (hc : 0 < c) (ht : Ev (s ≤ t)) :
    1 ≲ Real.exp (c*(t-s)) :=
  .of_le (ev_const.mpr zero_le_one) (filter_all _ =>
    Real.one_le_exp_iff.mpr (mul_nonneg hc.le (sub_nonneg.mpr ¡ht)))

lemma Plays.lower_real (h : L.Plays a a₀)
    (hc : ∀ r ∈ Icc (-1) 1, c < a₀ r) (hx : S.good x) :
    Ev (∀ t, c ≤ a x t) := by
  apply ev_forall.mpr
  intro t
  obtain ⟨r,hr⟩ := Scene.cover hx t
  exact ((Near.const _).ev_lt (h.lim hr) (hc _ hr.mem)).mono le_of_lt

namespace BackHyp

variable (H : BackHyp L a a₀ f f₀ y)
include H

lemma bounded (hx : S.good x) (s : Hy ℝ) : ‖y x s‖ ≲ 1 := by
  have e := (H.result x hx).mono fun h => h.ray s
  refine RayEq.estimate e H.pos
    (fun t _ => (H.coef.lower_real H.ratio hx).all t) ?_
  intro t ht
  simpa only [cost, one_mul, sub_sub_cancel] using
    (H.source.b hx t).trans (exp_lb H.pos ht)

lemma base (h : L.Fits P) (i : Tri) (b : Bool)
    (t : Hy ℝ) (ht : t ≲ 1) :
    y (P.u i b) (P.s i+t) ⇢ (a₀ P.a)⁻¹ • f₀ P.a := by
  let z := (a₀ P.a)⁻¹ • f₀ P.a
  have k := H.ratio _ P.mem
  have hz : a₀ P.a • z = f₀ P.a :=
    smul_inv_smul₀ (((mul_pos zero_lt_two H.pos).trans k).ne') _
  have hx := (P.mark i b).good
  have hr := (H.result _ hx).mono fun g =>
    (g.ray (P.s i+t)).shift.sub (.const z _)
  refine (Near.const z).of_diffV (RayEq.kill hr H.pos k ?_ ?_)
  · intro v hv
    exact ((H.bounded hx _).subV (Bound.const ‖z‖)).trans (exp_lb H.pos hv)
  · intro v _ hv
    have bv : v ≲ 1 := by simpa using hv.add ht
    have h1 := ((Near.const _).diffV ((H.coef h v bv).lim i b)).smulV
      (H.bounded hx (P.s i+v))
    have h2 := h1.add (((H.source h v bv).lim i b).diffV (.const _))
    rw [zero_add] at h2
    exact h2.congr (filter_all _ => by
      rw [sub_zero, smul_sub, hz, sub_smul]
      abel)

lemma diff (h : L.Fits P) (i : Tri)
    (t : Hy ℝ) (ht : After (P.s i) t) :
    ‖y (P.u i true) t - y (P.u i false) t‖ ≲ cost S.c (P.s i) (P.d i) t := by
  have hx (b : Bool) := (P.mark i b).good
  have e := ((H.result _ (hx true)).and (H.result _ (hx false))).mono
    fun hh => (hh.1.ray t).sub (hh.2.ray t)
  refine RayEq.estimate e H.pos
    (fun v _ => (H.coef.lower_real H.ratio (hx true)).all v) ?_
  intro v hv
  simp only [cost_trans]
  have ht' := ht.trans (.of_le hv)
  have hf := H.source.costs h i v ht'
  have ha := (H.coef.costs h i v ht').rS.smulV (H.bounded (hx false) v)
  simp only [mul_one] at ha
  refine (hf.subV ha).congr ?_ (filter_all _ => rfl)
  exact filter_all _ => by rw [sub_smul, smul_sub]; congr 1; abel

lemma scaled (h : L.Fits P) (i : Tri) (t : Hy ℝ) (ht : After 0 t) :
    ‖sec (P.d i) (y (P.u i true) (P.s i+t)) (y (P.u i false) (P.s i+t))‖ ≲
      Real.exp (S.c * t) := by
  have e : After (P.s i) (P.s i+t) :=
    let ⟨_,e⟩ := ht
    ⟨_, filter_all _ => add_le_add_right ((zero_add _).symm.trans_le ¡e) _⟩
  have hd := (Bound.refl (P.d i)⁻¹).smulV (H.diff h i _ e)
  exact hd.trans (.of_ev_eq (filter_all _ => by simp [cost, ¡(P.nz i)]))

lemma small (h : L.Fits P) (i : Tri) (t : Hy ℝ) (ht : t ≲ 1) :
    ‖sec (P.d i) (y (P.u i true) (P.s i+t)) (y (P.u i false) (P.s i+t))‖ ≲ 1 := by
  obtain ⟨_,e⟩ := ht.nearS
  exact (H.scaled h i t (.of_sub (by simpa using ht))).trans
    (((Near.const _).mul e).expS.bS)

lemma plays : L.Plays y (fun r => (a₀ r)⁻¹ • f₀ r) := by
  intro Q h t ht
  refine ⟨fun i b => H.base h i b t ht, ?_⟩
  have hr (i : Tri) := ((H.result _ (Q.mark i true).good).and
    (H.result _ (Q.mark i false).good)).mono fun h' =>
      (((h'.1.ray (Q.s i+t)).shift).sub ((h'.2.ray (Q.s i+t)).shift)).smul (Q.d i)⁻¹
  refine kill_fan hr H.pos (H.ratio _ Q.mem) ?_ ?_
  · intro v hv i
    have e : After 0 v := (After.of_sub (s := 0) (by simpa using ht)).trans (.of_le hv)
    obtain ⟨_,he⟩ := ht.nearS
    refine (H.scaled h i v e).trans ?_
    refine (.trans (.of_ev_eq ?_)
      (Bound.rfl.mulRS (((Near.const S.c).mul he).expS.bS)))
    exact filter_all _ => by rw [← Real.exp_add, ← mul_add, sub_add_cancel]
  · intro v _ hv
    have b : v ≲ 1 := by simpa using hv.add ht
    have g := H.coef h v b
    have j (i : Tri) := ((Near.const _).diffV (g.lim i true)).smulV
      (H.small h i v b)
    have g2 := g.beam.smulR (fun i => H.base h i false v b)
    exact (((Fan.Beam.of_tiny j).sub g2).add (H.source h v b).beam).congr
      (fun i => filter_all _ => residual_sec ..)

lemma glows : L.Glows y (fun r => (a₀ r)⁻¹ • f₀ r) := by
  refine H.plays.glows (g := fun x t => a x t • y x t - f x t)
    (g₀ := fun r => a₀ r • ((a₀ r)⁻¹ • f₀ r) - f₀ r) ?_
    (fun _ hx => (H.result _ hx).mono fun e => e.deriv)
  intro _ p t ht
  exact ((H.coef p t ht).smul (H.plays p t ht)).sub (H.source p t ht)

end BackHyp

lemma Plays.signal (h : L.Plays f f₀) (hx : S.good x)
    (hc : Ev (Continuous (f x))) : Ev (Signal (f x)) := by
  obtain ⟨C,-,he⟩ := uniformizeBound (fun _ => True) (fun t => ‖f x t‖) (fun _ => 1)
    (fun t _ => h.b hx t)
  simp only [abs_norm, abs_one, mul_one, true_implies] at he
  exact filter_all _ => ⟨¡hc, C, ¡he⟩

lemma Plays.backHyp [CompleteSpace E] (hf : L.Plays f f₀)
    (hc : 0 < S.c) (ha : L.Plays a a₀)
    (hr : ∀ r ∈ Icc (-1) 1, 2*S.c < a₀ r)
    (cf : ∀ x : Hy A, S.good x → Ev (Continuous (f x)))
    (ca : ∀ x : Hy A, S.good x → Ev (Continuous (a x))) :
    L.BackHyp a a₀ f f₀ (fun x => back (a x) (f x)) :=
  ⟨hc, hr, ha, hf, fun _ hx => filter_all _ =>
    back_ok (mul_pos zero_lt_two hc) ¡(ca _ hx) ¡(ha.lower_real hr hx)
      ¡(hf.signal hx (cf _ hx))⟩

end Lens

/-! ## Fixed-coefficient smoother -/

def avg (f : ℝ → E) : ℝ → E := back (fun _ => 1) f

def smooth : ℕ → (ℝ → E) → ℝ → E
  | 0, f => f
  | n+1, f => avg (smooth n f)

section

variable [CompleteSpace E]

lemma Signal.avg_ok (h : Signal f) : Returns (fun _ => 1) f (avg f) :=
  back_ok zero_lt_one continuous_const (fun _ => le_rfl) h

lemma Signal.polish (h : Signal f) (n : ℕ) : Signal (smooth n f) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.avg_ok.signal

lemma Signal.smooth_causal (h : Signal f) {g : ℝ → E} (k : Signal g) {s : ℝ}
    (e : ∀ t ≥ s, f t = g t) (n : ℕ) : ∀ t ≥ s, smooth n f t = smooth n g t := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact fun _ ht => (h.polish n).avg_ok.causal (k.polish n).avg_ok
      zero_lt_one (fun _ => le_rfl) (fun _ hv => ⟨rfl, ih _ (ht.trans hv)⟩)

namespace Lens.Plays

variable {A : Type} {S : Scene A} {L : Lens S}
  {f : A → ℝ → E} {f₀ : ℝ → E}
  (h : L.Plays f f₀) (cf : ∀ x : Hy A, S.good x → Ev (Continuous (f x)))
  (hc : S.c ∈ Ioo 0 (1/2))
include h cf hc

lemma glows_avg : L.Glows (fun x => avg (f x)) f₀ := by
  have h1 : L.Plays (fun _ _ => (1:ℝ)) (fun _ => 1) :=
    by intro Q p t ht; exact .const _
  have g := (h.backHyp hc.1 h1 (fun _ _ => by rarith [hc.2]) cf
    (fun _ _ => filter_all _ => continuous_const)).glows
  simp only [inv_one, one_smul] at g
  exact g

lemma polish (n : ℕ) : L.Plays (fun x => smooth n (f x)) f₀ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih.glows_avg (fun _ hx =>
      (h.signal hx (cf _ hx)).mono fun he => (he.polish n).cont) hc).plays

lemma polished (n : ℕ) : L.Glows (fun x => smooth (n+1) (f x)) f₀ :=
  (h.polish cf hc n).glows_avg (fun _ hx =>
    (h.signal hx (cf _ hx)).mono fun he => (he.polish n).cont) hc

end Lens.Plays

end

/-! ## Gaining regularity -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- C convergence with index suppressed. -/
abbrev At (n : ℕ∞ω) (f : Hy (E → F)) (g : E → F) (x : E) : Prop :=
  TendsCAt n uf @f g x

lemma at_zero {f : Hy (E → F)} {g : E → F} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (c : ∀ y : Hy E, y ⇢ x → Ev (ContinuousAt f y))
    (h : ∀ y : Hy E, y ⇢ x → f y ⇢ g x) :
    At 0 f g x :=
  TendsCAt.zero ((tendsto_prod_near _ _).mpr h)
    ((eventually_prod_near _).mpr c) hg

lemma at_succ {f : Hy (E → F)} {g : E → F} {x : E}
    {f' : Hy (E → E →L[ℝ] F)} {g' : E → E →L[ℝ] F} {n : ℕ}
    (h : ∀ y : Hy E, y ⇢ x → f y ⇢ g x)
    (hf : ∀ y : Hy E, y ⇢ x → Ev (HasFDerivAt f (f' y) y))
    (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (g' y) y)
    (hd : At n f' g' x) :
    At ↑(n+1 : ℕ) f g x := by
  rw [Nat.cast_add, Nat.cast_one]
  exact TendsCAt.succ_of_hasFDerivAt ((tendsto_prod_near _ _).mpr h)
    ((eventually_prod_near (fun y => HasFDerivAt f (f' y) y)).mpr hf) hg hd

lemma at_deriv {f : Hy (ℝ → E)} {g : ℝ → E} {x : ℝ}
    {f' : Hy (ℝ → E)} {g' : ℝ → E} {n : ℕ}
    (h : ∀ y : Hy ℝ, y ⇢ x → f y ⇢ g x)
    (hf : ∀ y : Hy ℝ, y ⇢ x → Ev (HasDerivAt f (f' y) y))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' y) y)
    (hd : At n f' g' x) :
    At ↑(n+1 : ℕ) f g x :=
  at_succ h (fun y hy => (hf y hy).mono fun e => e.hasFDerivAt)
    (hg.mono fun _ e => e.hasFDerivAt)
    (hd.clm (ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)))
/-- Back equation regularity gain in a window. -/
lemma at_returns {a : Hy (ℝ → ℝ)} {f y : Hy (ℝ → E)}
    {s : Hy ℝ} {r k : ℝ} {b v : E} {n : ℕ}
    (h : Ev (Returns a f y)) (e : k • v = b)
    (ha : At n (fun t => a (s+t)) (fun _ => k) r)
    (hf : At n (fun t => f (s+t)) (fun _ => b) r)
    (hy : ∀ t : Hy ℝ, t ⇢ r → y (s+t) ⇢ v) :
    At ↑(n+1 : ℕ) (fun t => y (s+t)) (fun _ => v) r := by
  suffices step : ∀ m : ℕ, m ≤ n+1 →
      At m (fun t => y (s+t)) (fun _ => v) r from step _ le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.cast_zero]
    exact at_zero (Eventually.of_forall fun _ => continuousAt_const)
      (fun t _ => h.mono fun h0 =>
        ((h0.deriv (s+t)).comp_const_add _ _).continuousAt)
      hy
  | succ m ih =>
    intro hm
    have le : (m : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hm
    exact at_deriv hy (fun t _ => h.mono fun h0 =>
      (h0.deriv (s+t)).comp_const_add _ _)
      (Eventually.of_forall fun z =>
        (hasDerivAt_const z v).congr_deriv (by rw [e, sub_self]))
      (((ha.of_le le).smul (ih (by omega))).sub (hf.of_le le))

namespace Lens

variable {A : Type} {S : Scene A} {x : Hy A} {s : Hy ℝ} {a : ℝ}

/-- Convergence at each marked window, with steady profile. -/
def Gleams (S : Scene A) (n : ℕ∞ω) (f : A → ℝ → E) (f₀ : ℝ → E) : Prop :=
  ∀ ⦃x : Hy A⦄ ⦃s : Hy ℝ⦄ ⦃a : ℝ⦄, S.Mark x s a → ∀ t,
    At n (fun r => f x (s+r)) (fun _ => f₀ a) t

variable {L : Lens S} {f : A → ℝ → E} {f₀ : ℝ → E}

lemma Plays.win (h : L.Plays f f₀) (hx : S.Mark x s a) {t : Hy ℝ} (ht : t ≲ 1) :
    f x (s+t) ⇢ f₀ a := by
  obtain ⟨_,_,_,p⟩ := L.single hx
  exact (h p t ht).lim 0 true

lemma Plays.gleams (h : L.Plays f f₀) (cf : ∀ x : Hy A, S.good x → Ev (Continuous (f x))) :
    Gleams S 0 f f₀ := by
  intro x s a hx t
  exact at_zero (Eventually.of_forall fun _ => continuousAt_const)
    (fun _ _ => (cf x hx.good).mono fun c =>
      (c.comp (continuous_const.add continuous_id)).continuousAt)
    (fun _ e => h.win hx e.bS)

lemma Plays.gleams_polish [CompleteSpace E] (h : L.Plays f f₀)
    (cf : ∀ x : Hy A, S.good x → Ev (Continuous (f x)))
    (hc : S.c ∈ Ioo 0 (1/2)) (n : ℕ) :
    Gleams S n (fun x => smooth n (f x)) f₀ := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact h.gleams cf
  | succ n ih =>
    intro x s a hx t
    exact at_returns ((h.signal hx.good (cf x hx.good)).mono fun h0 =>
        (h0.polish n).avg_ok)
      (one_smul ℝ _) tendsCAt_fixed (ih hx t)
      (fun _ e => (h.polish cf hc (n+1)).win hx e.bS)

lemma BackHyp.gleams {α : A → ℝ → ℝ} {α₀ : ℝ → ℝ} {y : A → ℝ → E}
    (H : L.BackHyp α α₀ f f₀ y) {n : ℕ} (ha : Gleams S n α α₀) (hf : Gleams S n f f₀) :
    Gleams S ↑(n+1 : ℕ) y (fun r => (α₀ r)⁻¹ • f₀ r) := by
  intro x s a hx t
  have e := (mul_pos zero_lt_two H.pos).trans (H.ratio _ hx.mem)
  exact at_returns (H.result x hx.good) (smul_inv_smul₀ e.ne' _)
    (ha hx t) (hf hx t)
    (fun _ e => H.plays.win hx e.bS)

end Lens

/-! ## Stationary and mode evaluation -/

lemma Returns.const (k : ℝ) (b v : E) (e : k • v = b) :
    Returns (fun _ => k) (fun _ => b) (fun _ => v) :=
  ⟨⟨_, fun _ => le_rfl⟩, fun t =>
    (hasDerivAt_const ..).congr_deriv (by rw [e, sub_self])⟩

lemma back_const [CompleteSpace E] {k : ℝ} (hk : 0 < k) (b v : E) (e : k • v = b) :
    back (fun _ => k) (fun _ => b) = fun _ => v := by
  funext s
  have h := back_ok hk continuous_const (fun _ => le_refl k)
    (show Signal (fun _ => b) from ⟨continuous_const, ‖b‖, fun _ => le_rfl⟩)
  exact h.causal (Returns.const k b v e) hk (fun _ => le_rfl) (fun _ _ => ⟨rfl, rfl⟩)

lemma smooth_const [CompleteSpace E] (b : E) (n : ℕ) :
    smooth n (fun _ => b) = fun _ => b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smooth, ih]
    exact back_const zero_lt_one b b (one_smul ..)

/-- Mode oscillation and multiplier of the smoother's single step. -/
def osc (lam : ℂ) (t : ℝ) : ℂ := Complex.exp (-lam * t)

def gain (lam : ℂ) : ℂ := (1 + lam)⁻¹

variable {lam : ℂ}

lemma plus_lam_ne (h : 0 ≤ lam.re) : 1 + lam ≠ 0 :=
  fun he => by
    have e := congrArg Complex.re he
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at e
    rarith [h,e]

lemma gain_ne (h : 0 ≤ lam.re) : gain lam ≠ 0 := inv_ne_zero (plus_lam_ne h)

lemma osc_deriv (lam : ℂ) (t : ℝ) :
    HasDerivAt (osc lam) (osc lam t * -lam) t :=
  (((hasDerivAt_id' t).ofReal_comp.const_mul (-lam)).cexp).congr_deriv
    (by simp [osc])

lemma osc_zero (lam : ℂ) : osc lam 0 = 1 := by simp [osc]

lemma osc_add (lam : ℂ) (s t : ℝ) : osc lam (s+t) = osc lam s * osc lam t := by
  simp [osc, mul_add, Complex.exp_add]

lemma osc_le (h : 0 ≤ lam.re) {s t : ℝ} (ht : s ≤ t) :
    ‖osc lam t‖ ≤ ‖osc lam s‖ := by
  simp only [osc, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr h)

lemma avg_mode [CompleteSpace E] (h : 0 ≤ lam.re) (hf : Signal f)
    {d s : ℝ} {L : ℂ →L[ℝ] E} {z : ℂ}
    (he : ∀ t ≥ s, f t = d • L (z * osc lam t)) :
    avg f s = d • L (z * gain lam * osc lam s) := by
  let w := z * gain lam
  have e (t : ℝ) :
      w * (osc lam t * -lam) = w * osc lam t - z * osc lam t := by
    have e : z = w * (1+lam) := by
      rw [show w * (1+lam) = z * (gain lam * (1+lam)) from mul_assoc ..,
        gain, inv_mul_cancel₀ (plus_lam_ne h), mul_one]
    rw [e]
    ring
  let y := fun t => d • L (w * osc lam t)
  have hr : RayEq y (fun t => (1:ℝ) • y t - f t) s := by
    constructor
    · intro t ht
      refine ((L.hasFDerivAt.comp_hasDerivAt t
        ((osc_deriv lam t).const_mul w)).const_smul d).congr_deriv ?_
      rw [e t, map_sub, smul_sub, he t ht, one_smul]
    · refine ⟨‖d‖ * (‖L‖ * (‖w‖ * ‖osc lam s‖)), fun t ht => ?_⟩
      dsimp only [y]
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans ?_) (norm_nonneg _)
      rw [norm_mul]
      gcongr
      exact osc_le h ht
  exact (hf.avg_ok.ray s).unique hr zero_lt_one (fun _ _ =>
    ⟨1, le_rfl, by rw [sub_sub_cancel, sub_sub_cancel]⟩)

lemma smooth_mode [CompleteSpace E] (h : 0 ≤ lam.re) (hf : Signal f)
    {d s : ℝ} {L : ℂ →L[ℝ] E} {z : ℂ}
    (he : ∀ t ≥ s, f t = d • L (z * osc lam t)) (n : ℕ) :
    ∀ t ≥ s, smooth n f t = d • L (z * gain lam ^ n * osc lam t) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact he
  | succ n ih =>
    intro t ht
    rw [pow_succ, ← mul_assoc z]
    exact avg_mode h (hf.polish n) (fun _ hv => ih _ (ht.trans hv))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
