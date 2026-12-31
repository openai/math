module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismWindowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismBridgeProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Local estimates for cycle returns

For our displacement and reading predictions it suffices to work on
bounded intervals at a time. Use the short-leg estimates; in particular
compare nearby flows via Duhamel and control their readings against
nearby tests. In this file also basic asymptotic calculus for the loop
arguments. We use estimates at rates that are fixed powers of the
scale M; estimates on families are typically proved by considering all
hyperpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Ray

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

/-- Power of M. -/
def μ [Request] [Design] [Moment] (e : ℝ) := M ^ e

section
variable [Request] [Design] [Moment]

lemma pos (e) : 0 < μ e := Real.rpow_pos_of_pos M_pos e

lemma μ_add (a b) : μ (a+b) = μ a * μ b := Real.rpow_add M_pos ..

lemma μ_zero : μ 0 = 1 := Real.rpow_zero _

lemma μ_antitone : Antitone μ :=
  fun _ _ => Real.rpow_le_rpow_of_exponent_ge M_pos
    (M_lt_h.trans (h_lt_d.trans d_lt_one)).le

lemma μ_neg_mul (e) : μ (-e) * μ e = 1 := by rw [← μ_add,neg_add_cancel,μ_zero]

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma limit_compact {X : Type*} [TopologicalSpace X] {x : Hy X} {s : Set X}
    (hs : IsCompact s) (hx : Ev (x ∈ s)) : ∃ y ∈ s, Near (𝓝 y) x :=
  hs.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)

lemma limit_exists {X : Type*} [TopologicalSpace X] [CompactSpace X] (x : Hy X) :
    ∃ y : X, Near (𝓝 y) x :=
  let ⟨y,_,h⟩ := limit_compact isCompact_univ (x := x) (.of_forall fun {_} => mem_univ _)
  ⟨y,h⟩

lemma uniformize_real {X : Type*} (p : Hy (ℝ → X → Prop)) (hm : Ev (Monotone p))
    (h : ∀ x : Hy X, ∃ C : ℝ, Ev (p C x)) :
    ∃ C, 0 < C ∧ Ev (∀ x, p C x) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, Ev (∀ x, p (n+1) x) := by
    refine uniformize (fun n x => p (n+1) x) ?_ (fun x => ?_)
    · filter_upwards [hm] with i hi
      exact fun x _ _ hab => hi (by exact_mod_cast Nat.succ_le_succ hab) x
    · obtain ⟨C,hC⟩ := h x
      obtain ⟨n,hn⟩ := exists_nat_gt C
      refine ⟨n,?_⟩
      filter_upwards [hm,hC] with i hi hx
      exact hi (hn.le.trans (le_add_of_nonneg_right zero_le_one)) x hx
  exact ⟨n+1,by positivity,hn⟩

variable [Request] [Design] [Scene] {x y : Hy E} {a b e : ℝ}

lemma M_zero : Near (𝓝 0) M := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := little_one_iff.mpr d_small hε
  filter_upwards [he] with i hi
  rw [abs_of_pos d_pos,abs_one,mul_one] at hi
  rw [Real.dist_eq,sub_zero,abs_of_pos M_pos]
  exact (M_lt_h.trans h_lt_d).trans_le hi

lemma μ_tiny (he : 0 < e) : Near (𝓝 0) (μ e) := by
  have h := M_zero.tendsto.rpow_const (Or.inr he.le)
  rwa [Real.zero_rpow he.ne'] at h

lemma μ_gap (C : ℝ) (h : a < b) : Ev (C * μ b < μ a) := by
  have ht := (μ_tiny (sub_pos.mpr h)).tendsto.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have he : μ (b-a)*μ a = μ b := by rw [← μ_add,sub_add_cancel]
  rw [← he, ← mul_assoc]
  exact mul_lt_of_lt_one_left (pos a) hi

def Size (e : ℝ) (x : Hy E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev (‖x‖ ≤ C * μ e)

namespace Size

lemma raw (C : ℝ) (h : Ev (‖x‖ ≤ C * μ e)) : Size e x := by
  obtain ⟨D,hD⟩ := exists_gt (max 0 C)
  exact ⟨D,(max_lt_iff.mp hD).1,h.mono fun hx =>
    hx.trans (mul_le_mul_of_nonneg_right (max_lt_iff.mp hD).2.le (pos _).le)⟩

lemma of_le (h : Ev (‖x‖ ≤ μ e)) : Size e x :=
  raw 1 (by simpa only [one_mul])

lemma lt (h : Size b x) (hab : a < b) : Ev (‖x‖ < μ a) := by
  obtain ⟨C,_,hx⟩ := h
  filter_upwards [hx,μ_gap C hab] with i hi he using hi.trans_lt he

lemma le (h : Size b x) (hab : a < b) : Ev (‖x‖ ≤ μ a) :=
  (h.lt hab).mono fun hx => hx.le

lemma mono (h : Size b x) (hab : a ≤ b) : Size a x := by
  rcases hab.eq_or_lt with rfl | hl
  · exact h
  · exact of_le (h.le hl)

lemma tiny (h : Size e x) (he : 0 < e) : Near (𝓝 0) x := by
  obtain ⟨C,_,hx⟩ := h
  have ht := (μ_tiny he).tendsto.const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero_norm' hx ht

lemma lim (h : Size e (x-y)) (he : 0 < e) {z : E} (hy : Near (𝓝 z) y) :
    Near (𝓝 z) x := by
  have ht := (h.tiny he).tendsto.add hy.tendsto
  simpa only [Near,sub_add_cancel,zero_add] using ht

lemma bounded (h : Size 0 x) : ∃ C : ℝ, 0 < C ∧ Ev (‖x‖ ≤ C) := by
  simpa only [Size,μ_zero,mul_one] using h

lemma limit [ProperSpace E] (h : Size 0 x) : ∃ y : E, Near (𝓝 y) x :=
  let ⟨C,_,hx⟩ := h.bounded
  let ⟨y,_,hy⟩ := limit_compact (isCompact_closedBall (0:E) C) (x := x)
    (hx.mono fun hz => mem_closedBall_zero_iff.mpr hz)
  ⟨y,hy⟩

lemma of_bound (C : ℝ) (h : Ev (‖x‖ ≤ C)) : Size 0 x :=
  raw C (by simpa only [μ_zero,mul_one])

lemma const (z : E) : Size 0 z := of_bound ‖z‖ (.of_forall fun {_} => le_rfl)

lemma of_lim {z : E} (hx : Near (𝓝 z) x) : Size 0 x :=
  let ⟨C,h⟩ := exists_gt ‖z‖
  of_bound C (hx.tendsto.norm.eventually_le_const h)

lemma zero : Size (E := E) e 0 :=
  of_le (.of_forall fun {_} => (norm_zero.trans_le (pos _).le))

lemma smaller {z : Hy F} (h : Size e x) (hz : Ev (‖z‖ ≤ ‖x‖)) : Size e z :=
  let ⟨C,hc,hx⟩ := h
  ⟨C,hc,(hz.and hx).mono fun p => p.1.trans p.2⟩

lemma congr (h : Size e x) (he : Ev (x=y)) : Size e y :=
  h.smaller (he.mono fun e => le_of_eq (congrArg _ e.symm))

lemma norm (h : Size e x) : Size e ‖x‖ :=
  h.smaller (.of_forall fun {_} => (norm_norm _).le)

lemma neg (h : Size e x) : Size e (-x) :=
  h.smaller (.of_forall fun {_} => (norm_neg _).le)

lemma add (h : Size e x) (g : Size e y) : Size e (x+y) := by
  obtain ⟨C,_,hx⟩ := h
  obtain ⟨D,_,hy⟩ := g
  refine raw (C+D) ?_
  filter_upwards [hx,hy] with i h g
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add h g)

lemma sub (h : Size e x) (g : Size e y) : Size e (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma trans {z : Hy E} (h : Size e (x-y)) (g : Size e (y-z)) : Size e (x-z) := by
  simpa only [sub_add_sub_cancel] using h.add g

lemma symm (h : Size e (x-y)) : Size e (y-x) := by
  simpa only [neg_sub] using h.neg

lemma finish (h : Size e (x-y)) (hy : Size e y) : Size e x := by
  simpa only [sub_add_cancel] using h.add hy

variable {t u : Hy ℝ}

lemma above (h : Size e t) (he : Ev (‖x‖ ≤ t)) : Size e x :=
  h.smaller (he.mono fun hx => hx.trans (le_abs_self _))

lemma lower (h : Size e t) (he : Ev (0 ≤ u ∧ u ≤ t)) : Size e u :=
  h.above (he.mono fun hx => (abs_of_nonneg hx.1).trans_le hx.2)

lemma power (r : ℝ) : Size r (μ r) :=
  of_le (.of_forall fun {_} => le_of_eq (abs_of_pos (pos r)))

lemma smul [NormedSpace ℝ E] (ht : Size a t) (hx : Size b x) :
    Size (a+b) (t • x) := by
  obtain ⟨C,hc,h⟩ := ht
  obtain ⟨D,_,g⟩ := hx
  refine raw (C*D) ?_
  filter_upwards [h,g] with i h g
  rw [norm_smul,μ_add,mul_mul_mul_comm C D]
  exact mul_le_mul h g (norm_nonneg _) (mul_nonneg hc.le (pos _).le)

lemma mul (ht : Size a t) (hu : Size b u) : Size (a+b) (t*u) := ht.smul hu

lemma smul₀ [NormedSpace ℝ E] (ht : Size 0 t) (hx : Size e x) : Size e (t • x) :=
  (ht.smul hx).mono (zero_add e).ge

lemma smul_right [NormedSpace ℝ E] (ht : Size e t) (hx : Size 0 x) : Size e (t • x) :=
  (ht.smul hx).mono (add_zero e).ge

lemma mul₀ (ht : Size 0 t) (hu : Size e u) : Size e (t*u) := ht.smul₀ hu

lemma mul_right (ht : Size e t) (hu : Size 0 u) : Size e (t*u) := ht.smul_right hu

lemma times (ht : Size e t) (r : ℝ) : Size e (r*t) := (const r).mul₀ ht

lemma pow (ht : Size e t) (n : ℕ) : Size (n*e) (t^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    exact const _
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul,pow_succ] using ih.mul ht

lemma pair {z : Hy F} (hx : Size e x) (hz : Size e z) : Size e (x,z) :=
  (hx.norm.add hz.norm).above (.of_forall fun {_} => max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

lemma fst {z : Hy (E × F)} (h : Size e z) : Size e z.1 :=
  h.smaller (.of_forall fun {_} => norm_fst_le _)

lemma snd {z : Hy (E × F)} (h : Size e z) : Size e z.2 :=
  h.smaller (.of_forall fun {_} => norm_snd_le _)

variable [NormedSpace ℝ E]

lemma shrink (h : Size e x) : Size 0 (μ (-e) • x) :=
  ((power _).smul h).mono (neg_add_cancel _).ge

lemma expand (h : Size 0 (μ (-e) • x)) : Size e x := by
  simpa only [smul_smul,← μ_add,add_neg_cancel,μ_zero,one_smul] using
    (power e).smul_right h

variable [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}

lemma clm (h : Size a L) (hx : Size b x) : Size (a+b) (L x) :=
  (h.norm.mul hx.norm).above (.of_forall fun {_} => L.le_opNorm x)

lemma clm₀ (h : Size 0 L) (hx : Size e x) : Size e (L x) :=
  (h.clm hx).mono (zero_add e).ge

lemma map (h : Size e x) (A : E →L[ℝ] F) : Size e (A x) :=
  (const A).clm₀ h

lemma vary {f : E → F} {z : E} (h : Size e (x-y)) (he : 0 < e)
    (hx : Near (𝓝 z) x) (hd : ContDiffAt ℝ 1 f z) :
    Size e (f x - f y) := by
  have hy := h.symm.lim he hx
  obtain ⟨K,s,hs,hk⟩ := hd.exists_lipschitzOnWith
  refine (h.norm.times K).above ?_
  filter_upwards [hx.tendsto hs,hy.tendsto hs] with i hu hv using hk.norm_sub_le hu hv

end Size

lemma pair_diff {u v : Hy F} (h : Size e (x-y)) (g : Size e (u-v)) :
    Size e ((x,u)-(y,v)) := h.pair g

omit [Request] [Design] [Scene] in
lemma pair_lim {u : Hy F} {p : E} {q : F} (h : Near (𝓝 p) x) (g : Near (𝓝 q) u) :
    Near (𝓝 (p,q)) (x,u) := h.tendsto.prodMk_nhds g.tendsto

lemma uniform_size {X : Type*} {f : Hy (X → E)} {s : Hy (Set X)}
    (h : ∀ u : Hy X, Ev (u ∈ s) → Size e (f u)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ u ∈ s, ‖f u‖ ≤ C * μ e) := by
  refine uniformize_real (fun C u => u ∈ s → ‖f u‖ ≤ C * μ e)
    (.of_forall fun {_} _ _ hle _ h₁ hu =>
      (h₁ hu).trans (mul_le_mul_of_nonneg_right hle (pos _).le)) (fun u => ?_)
  by_cases hu : Ev (u ∈ s)
  · obtain ⟨C,_,hc⟩ := h u hu
    exact ⟨C,ev_imp.mpr fun _ => hc⟩
  · exact ⟨0,ev_imp.mpr fun hm => (hu hm).elim⟩

lemma size_integral [NormedSpace ℝ E] {f : Hy (ℝ → E)} {t u : Hy ℝ}
    (ht : Size b (u-t))
    (h : ∀ v : Hy ℝ, Ev (v ∈ uIcc t u) → Size a (f v)) :
    Size (a+b) (∫ v in t..u, f v) := by
  obtain ⟨C,_,hv⟩ := uniform_size h
  refine (((Size.power a).times C).mul ht.norm).above ?_
  filter_upwards [hv] with i hi
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v h => hi v ⟨h.1.le,h.2⟩)

lemma size_deriv [NormedSpace ℝ E] {f : Hy (ℝ → E)} {t u : Hy ℝ}
    (ht : Size b (u-t))
    (h : ∀ v : Hy ℝ, Ev (v ∈ uIcc t u) → ∃ w : Hy E, Size a w ∧ Ev (HasDerivAt f w v)) :
    Size (a+b) (f u - f t) := by
  obtain ⟨C,_,hv⟩ := uniform_size (s := uIcc t u) (f := deriv f) (e := a) (fun v hv =>
    let ⟨_,hs,hd⟩ := h v hv
    hs.congr (hd.mono fun hd => hd.deriv.symm))
  have he : Ev (∀ v ∈ uIcc t u, DifferentiableAt ℝ f v) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hh =>
      let ⟨_,_,hd⟩ := h v hh
      hd.mono fun hd => hd.differentiableAt
  refine (((Size.power a).times C).mul ht.norm).above ?_
  filter_upwards [hv,he] with i hi hd
  exact (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v h => (hd v h).hasDerivAt.hasDerivWithinAt) hi left_mem_uIcc right_mem_uIcc

lemma size_interior {t u v : Hy ℝ} (h : Size e (u-t)) (hv : Ev (v ∈ uIcc t u)) :
    Size e (v-t) :=
  h.smaller (hv.mono fun hx => abs_sub_left_of_mem_uIcc hx)

lemma size_segment [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : Hy (E → F)} (hb : Size b (x-y))
    (h : ∀ z : Hy E, Size b (z-y) →
      Ev (DifferentiableAt ℝ f z) ∧ Size a (fderiv ℝ f z)) :
    Size (a+b) (f x - f y) := by
  let ℓ : Hy (ℝ → E) := fun t => t • (x-y) + y
  have hc (t : Hy ℝ) (ht : Ev (t ∈ uIcc 0 1)) : Size b (ℓ t - y) := by
    have hs : Size 0 t :=
      Size.of_bound 1 (ht.mono fun hz => by
        rw [uIcc_of_le zero_le_one] at hz
        exact (abs_of_nonneg hz.1).trans_le hz.2)
    simpa only [ℓ,add_sub_cancel_right] using hs.smul₀ hb
  have hm : Size (a+b+0) (f (ℓ 1) - f (ℓ 0)) := by
    refine size_deriv (f := f ∘ ℓ) (Size.const _) (fun t ht => ?_)
    obtain ⟨hd,hs⟩ := h _ (hc t ht)
    refine ⟨_,hs.clm hb,?_⟩
    filter_upwards [hd] with i hi
    apply hi.hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).add_const y
  simpa only [ℓ,add_zero,one_smul,sub_add_cancel,zero_smul,zero_add] using hm

end

section

/-! ## Phase points -/

variable {p q : Hy Point}

def Strong (p : Hy Point) : Prop :=
  ∃ ξ : V 3, ξ ≠ 0 ∧ Near (𝓝 ξ) p.2

lemma Strong.ne (h : Strong p) : Ev (p.2 ≠ 0) :=
  let ⟨_,hn,hx⟩ := h
  hx.ev (eventually_ne_nhds hn)

lemma sphere_lim {n : ℕ} (v : Hy (sph n)) :
    ∃ w : sph n, Near (𝓝 w.1) v.1 :=
  let ⟨w,hw⟩ := limit_exists v
  ⟨w,hw.map continuous_subtype_val.continuousAt⟩

lemma Strong.pack_lim (h : Strong p) : ∃ v : Point, v.2 ≠ 0 ∧ Near (𝓝 (pack v)) (pack p) :=
  let ⟨ξ,hn,hx⟩ := h
  let ⟨w,hw⟩ := sphere_lim p.1
  ⟨(w,ξ),hn,pair_lim hw hx⟩

lemma Strong.unit (h : Ev (rad p.2 = 1)) : Strong p := by
  obtain ⟨ξ,hξ,hx⟩ := limit_compact (compact_shell 1 1) (x := p.2)
    (h.mono fun e => ⟨e.ge,e.le⟩)
  exact ⟨ξ,rad_pos_iff.mp (zero_lt_one.trans_le hξ.1),hx⟩

lemma Strong.turn (h : Strong p) : Strong (turn p) :=
  let ⟨_,hn,hx⟩ := h
  ⟨_,neg_ne_zero.mpr hn,hx.tendsto.neg⟩

lemma Strong.bands (h : Strong p) (g : Strong q) :
    ∃ r s : ℝ, 0 < r ∧ Ev (band r s (pack p) ∧ band r s (pack q)) := by
  obtain ⟨ξ,hξ,hx⟩ := h
  obtain ⟨η,hη,hy⟩ := g
  obtain ⟨r,hr,r₁,r₂,r₃⟩ : ∃ r, 0 < r ∧ r < 1 ∧ r < rad ξ ∧ r < rad η := by
    simpa only [lt_min_iff] using exists_between (lt_min zero_lt_one
      (lt_min (rad_pos_iff.mpr hξ) (rad_pos_iff.mpr hη)))
  obtain ⟨s,s₁,s₂,s₃⟩ : ∃ s, 1 < s ∧ rad ξ < s ∧ rad η < s := by
    simpa only [max_lt_iff] using exists_gt (max 1 (max (rad ξ) (rad η)))
  have h₁ (x : Point) : rad (pack x).1 ∈ Icc r s := by
    rw [pack_rad]
    exact ⟨r₁.le,s₁.le⟩
  refine ⟨r,s,hr,?_⟩
  filter_upwards [
    (hx.map continuous_rad.continuousAt).tendsto (Icc_mem_nhds r₂ s₂),
    (hy.map continuous_rad.continuousAt).tendsto (Icc_mem_nhds r₃ s₃)] with i hi hj
  exact ⟨⟨h₁ _,hi⟩,h₁ _,hj⟩

lemma Strong.band (h : Strong p) :
    ∃ r s : ℝ, 0 < r ∧ Ev (band r s (pack p)) :=
  let ⟨r,s,hr,hb⟩ := h.bands h
  ⟨r,s,hr,hb.left⟩

lemma Strong.empty [FlowTheory] (h : Strong p) (s : Sense) (a b : Hy ℝ) :
    Strong (flow empty s a b p) :=
  let ⟨ξ,hn,hx⟩ := h
  have hv : Strong p := ⟨ξ,hn,hx⟩
  ⟨ξ,hn,hx.tendsto.congr' (hv.ne.mono fun hp => by dsimp only; rw [flow_empty s a b hp])⟩

variable [Request] [Design] [Scene] {e : ℝ}

lemma Strong.change (h : Strong p) (hs : Size e (pack q - pack p)) (he : 0 < e) : Strong q :=
  let ⟨ξ,hn,hx⟩ := h
  ⟨ξ,hn,Size.lim (x := q.2) (y := p.2) hs.snd he hx⟩

lemma Strong.size (h : Strong p) : Size 0 (pack p) :=
  let ⟨_,_,hx⟩ := h.pack_lim
  Size.of_lim hx

/-! ## Mild metric -/

def Calm (g : Hy Metric) : Prop :=
  Ev (Mild g (μ 0.48))

variable {g : Hy Metric} {a b c d : Hy ℝ}

structure Leg (a b : Hy ℝ) (p : Hy Point) : Prop where
  len : Size 0 (b-a)
  start : Strong p

lemma cycle (a : Hy ℝ) (hp : Strong p) : Leg a (a+2*π) p :=
  ⟨by simpa only [add_sub_cancel_left] using Size.const (2*π),hp⟩

lemma Leg.part (h : Leg a b p) (hc : Ev (c ∈ uIcc a b)) : Leg a c p :=
  ⟨size_interior h.len hc,h.start⟩

namespace Calm

variable (hg : Calm g)
include hg

lemma good : Ev (Good g) :=
  (show Ev _ from hg).mono fun hx => hx.good

variable [ShortTheory]

lemma estimates (T r s : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ Ev (Estimates g 1 T r s C (C * μ 0.48)) := by
  obtain ⟨C,δ,hc,hδ,h⟩ := ShortTheory.quantitative 1 le_rfl T r s hr
  refine ⟨C,hc,?_⟩
  filter_upwards [hg,(μ_tiny (e := 0.48) (by norm_num)).ev (gt_mem_nhds hδ)] with i hi hlt
  exact h g hi.good hi.good.regular _ (pos _) hlt hi.small

lemma two (hp : Leg a b p) (hq : Leg c d q) :
    ∃ C T r s : ℝ, Ev (Estimates g 1 T r s C (C * μ 0.48) ∧
      (a,b,pack p) ∈ legs T r s ∧ (c,d,pack q) ∈ legs T r s) := by
  obtain ⟨T,_,ht⟩ := (hp.len.pair hq.len).bounded
  obtain ⟨r,s,hr,hb⟩ := hp.start.bands hq.start
  obtain ⟨C,_,hc⟩ := hg.estimates T r s hr
  refine ⟨C,T,r,s,?_⟩
  filter_upwards [hc,ht,hb] with i he hi hv
  exact ⟨he,⟨(max_le_iff.mp hi).1,hv.1⟩,(max_le_iff.mp hi).2,hv.2⟩

lemma near (s : Sense) (hp : Leg a b p) :
    Size 0.48 (pack (flow g s a b p) - pack (flow empty s a b p)) := by
  obtain ⟨C,_,_,_,he⟩ := hg.two hp hp
  refine Size.raw C ?_
  filter_upwards [he] with i hi
  simpa only [Pi.sub_apply,joint,liftFlow_pack] using (hi.1.flow_err s).norm hi.2.1

lemma strong [FlowTheory] (s : Sense) (hp : Leg a b p) : Strong (flow g s a b p) :=
  (hp.start.empty s a b).change (hg.near s hp) (by norm_num)

lemma match_flow (s : Sense) (hp : Leg a b p) (hq : Leg c d q)
    (ha : Size e (a-c)) (hb : Size e (b-d)) (hy : Size e (pack p - pack q)) :
    Size e (pack (flow g s a b p) - pack (flow g s c d q)) := by
  obtain ⟨C,_,_,_,he⟩ := hg.two hp hq
  refine ((pair_diff ha (pair_diff hb hy)).norm.times C).above ?_
  filter_upwards [he] with i hi
  simpa only [joint,liftFlow_pack] using (hi.1.flow s).lip hi.2.1 hi.2.2

lemma step [FlowTheory] (s : Sense) (a : Hy ℝ) (hp : Strong p) :
    Size 0.48 (pack (flow g s a (a+2*π) p) - pack p) :=
  (hg.near s (cycle a hp)).congr (hp.ne.mono fun hx => by
    rw [flow_empty_period s _ _ hx,empty_good.flow_self _ _ hx])

lemma d_joint (s : Sense) (hp : Leg a b p) :
    Size 0 (fderiv ℝ (joint g s) (a,b,pack p)) :=
  let ⟨C,_,_,_,he⟩ := hg.two hp hp
  Size.of_bound C (he.mono fun hi => (hi.1.flow s).dnorm le_rfl hi.2.1)

end Calm

/-! ## Jets -/

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {x : Hy E} {r : ℝ}
  {f u : Hy (E → F)}

def Jet (n : ℕ) (e : ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∃ R : Hy ℝ, Size e R ∧ Ev (JetOK n f x R)

namespace Jet
open SmoothBranching.Extensions

lemma mono (h : Jet n e f x) (hr : r ≤ e) : Jet n r f x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,hs.mono hr,hj⟩

lemma cd (h : Jet n e f x) : Ev (ContDiffAt ℝ n f x) :=
  let ⟨_,_,hj⟩ := h
  hj.mono fun hi => hi.cd

lemma size (h : Jet n e f x) : Size e (f x) :=
  let ⟨_,hs,hj⟩ := h
  hs.above (hj.mono fun hi => hi.norm)

lemma norm (h : Jet n e f x) : Size e (jnorm n f x) :=
  let ⟨_,hs,hj⟩ := h
  hs.lower (hj.mono fun hi => ⟨jnorm_nonneg ..,hi.le⟩)

lemma mk (hc : Ev (ContDiffAt ℝ n f x)) (hb : Size e (jnorm n f x)) :
    Jet n e f x := ⟨_,hb,hc.mono fun hi => JetOK.self hi⟩

lemma order (h : Jet n e f x) {m} (hm : m ≤ n) : Jet m e f x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,hs,hj.mono fun hi => hi.order hm⟩

lemma deriv (h : Jet (n+1) e f x) : Jet n e (fderiv ℝ f) x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,hs,hj.mono fun hi => hi.derivJet⟩

lemma germ (h : Jet n e f x) (he : Ev (u =ᶠ[𝓝 x] f)) : Jet n e u x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,hs,(hj.and he).mono fun hi => hi.1.congr hi.2⟩

lemma congr (h : Jet n e f x) (he : Ev (f=u)) : Jet n e u x :=
  h.germ (he.mono fun hi => hi.symm.eventuallyEq)

lemma const {v : Hy F} (hv : Size e v) : Jet n e (fun _ => v) x :=
  ⟨_,hv.norm,.of_forall fun {_} => JetOK.const le_rfl⟩

lemma add (h : Jet n e f x) (j : Jet n e u x) : Jet n e (f+u) x :=
  let ⟨_,hs,hj⟩ := h
  let ⟨_,js,jj⟩ := j
  ⟨_,hs.add js,(hj.and jj).mono fun hi => hi.1.add hi.2⟩

lemma sub (h : Jet n e f x) (j : Jet n e u x) : Jet n e (f-u) x :=
  let ⟨_,hs,hj⟩ := h
  let ⟨_,js,jj⟩ := j
  ⟨_,hs.add js,(hj.and jj).mono fun hi => hi.1.sub hi.2⟩

lemma smul (h : Jet n e f x) {t : Hy ℝ} (ht : Size r t) : Jet n (r+e) (t • f) x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,ht.norm.mul hs,hj.mono fun hi => hi.smul _⟩

lemma pair {v : Hy (E → G)} (h : Jet n e f x) (j : Jet n e v x) :
    Jet n e (fun y => (f y,v y)) x :=
  let ⟨_,hs,hj⟩ := h
  let ⟨_,js,jj⟩ := j
  ⟨_,hs.add js,(hj.and jj).mono fun hi => (hi.1.pair hi.2).mono
    (max_le (le_add_of_nonneg_right hi.2.nonneg) (le_add_of_nonneg_left hi.1.nonneg))⟩

lemma bounded (h : Jet n 0 f x) : ∃ C : ℝ, 0 < C ∧ Ev (JetOK n f x C) :=
  let ⟨_,hs,hj⟩ := h
  let ⟨_,hc,hb⟩ := hs.bounded
  ⟨_,hc,(hj.and hb).mono fun hi => hi.1.mono ((le_abs_self _).trans hi.2)⟩

lemma comp {v : Hy (F → G)} (j : Jet n e v (f x)) (h : Jet n 0 f x) :
    Jet n e (v ∘ f) x :=
  let ⟨C,_,hj⟩ := h.bounded
  let ⟨_,js,jj⟩ := j
  ⟨_,js.times (jetFee n C),(hj.and jj).mono fun hi => hi.1.comp hi.2⟩

lemma shift {z : Hy E} (h : Jet n e f (x+z)) : Jet n e (fun y => f (y+z)) x :=
  let ⟨_,hs,hj⟩ := h
  ⟨_,hs,hj.mono fun hi => hi.shift⟩

lemma fixed {v : E → F} {z : E} (hx : Near (𝓝 z) x) (hd : ContDiffAt ℝ n v z) :
    Jet n 0 v x :=
  mk (hx.ev (hd.eventually (by simp))) (Size.of_lim (hx.map hd.continuousAt_jnorm))

lemma post {k : F → G} {z : F} (h : Jet n 0 f x) (hx : Near (𝓝 z) (f x))
    (hd : ContDiffAt ℝ n k z) : Jet n 0 (k ∘ f) x :=
  (fixed hx hd).comp h

lemma shrink (h : Jet n e f x) : Jet n 0 (μ (-e) • f) x :=
  (h.smul (Size.power _)).mono (neg_add_cancel _).ge

lemma post_diff [ProperSpace F] [CompleteSpace G] {k : F → G} {z : F}
    (h : Jet n 0 f x) (h₁ : Jet n e (u-f) x) (he : 0 < e)
    (hx : Near (𝓝 z) (f x)) (hd : ContDiffAt ℝ ((n:ℕ∞ω) + 1) k z) :
    Jet n e (k ∘ u - k ∘ f) x := by
  have hy := h₁.shrink
  obtain ⟨_,hv⟩ := hy.size.limit
  have hj := h.pair (hy.pair (Jet.const ((Size.power e).mono he.le)))
  have hk := hj.post (pair_lim hx (pair_lim hv (μ_tiny he))) (cd_sl (by simp) hd _)
  refine ((hk.smul (Size.power e)).mono (add_zero _).ge).congr (.of_forall ?_)
  intro i
  funext y
  simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply]
  rw [smul_sl,smul_smul,← μ_add,add_neg_cancel,μ_zero,one_smul,add_sub_cancel]

end Jet

lemma vary_jet {y : Hy E} (hs : Size r (x-y))
    (h : ∀ z : Hy E, Size r (z-y) → Jet 1 e f z) :
    Size (e+r) (f x - f y) :=
  size_segment hs fun z hz => ⟨(h z hz).cd.mono fun hd => hd.differentiableAt_one,
    (h z hz).deriv.size⟩

end

abbrev Raw := ℝ × V 4

section
omit [Request] [Design] [Scene]

def Halo (z : Hy Raw) : Prop := Ev (1/2 ≤ rad z.2 ∧ rad z.2 ≤ 2)

lemma Halo.ne {z : Hy Raw} (hz : Halo z) : Ev (z.2 ≠ 0) :=
  (show Ev _ from hz).mono fun h => rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)

lemma halo (x : Hy ESU) : Halo (incl x) :=
  Ev.of_forall fun {_} => by rw [show rad (incl x).2 = 1 from rad_eq_one.mpr x.2.2]; norm_num

end

lemma halo_of {x : Hy ESU} {z : Hy Raw} (h : Size e (z-incl x)) (he : 0 < e) :
    Halo z := by
  obtain ⟨v,hv⟩ := sphere_lim x.2
  have hz := Size.lim (x := z.2) (y := x.2.1) h.snd he hv
  have hr := hz.map continuous_rad.continuousAt
  rw [rad_eq_one.mpr v.2] at hr
  exact hr.tendsto (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Soft (n : ℕ) (e : ℝ) (f : Hy (ESU → E)) : Prop :=
  ∀ ⦃z : Hy Raw⦄, Halo z → Jet n e (lift f) z

namespace Soft

variable {n : ℕ} {f : Hy (ESU → E)}

lemma size (h : Soft n e f) (x : Hy ESU) : Size e (f x) :=
  (h (halo x)).size.congr (.of_forall fun {_} => lift_incl ..)

lemma vary (h : Soft 1 e f) {x y : Hy ESU} {r : ℝ} (hr : 0 < r)
    (hs : Size r (incl x - incl y)) : Size (e+r) (f x - f y) := by
  simpa only [lift_incl] using vary_jet (f := lift f) hs (fun _ hz => h (halo_of hz hr))

lemma mono (h : Soft n e f) {r : ℝ} (hr : r ≤ e) : Soft n r f :=
  fun _ hz => (h hz).mono hr

lemma order (h : Soft n e f) {m : ℕ} (hm : m ≤ n) : Soft m e f :=
  fun _ hz => (h hz).order hm

lemma continuous (h : Soft n e f) : Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun x => ?_
  filter_upwards [(h (halo x)).cd] with i hi
  have hc : Continuous incl :=
    continuous_fst.prodMk continuous_snd.subtype_val
  simpa only [Function.comp_def,lift_incl] using hi.continuousAt.comp hc.continuousAt

end Soft

end

lemma Calm.soft (h : Calm g) : Soft 2 0.48 (g-empty) := by
  intro z hz
  refine ⟨_,Size.power _,?_⟩
  filter_upwards [h,hz,hz.ne] with i hi hx hn
  exact ⟨without_expected_type
    (hi.good.regular.cd z hn).sub (empty_good.regular.cd z hn),hi.small z hx.1 hx.2⟩

lemma Calm.lim (h : Calm g) (x : Hy ESU) : Near (𝓝 ESU.eta) (g x) :=
  Size.lim (y := ESU.eta) (h.soft.size x) (by norm_num) tendsto_const_nhds

lemma Calm.vary (h : Calm g) {x y : Hy ESU} (hs : Size e (incl x - incl y)) (he : 0 < e) :
    Size (0.48 + e) (g x - g y) :=
  ((h.soft.order (by decide)).vary he hs).congr (.of_forall fun {_} => sub_sub_sub_cancel_right ..)

lemma Soft.mild (h : Soft 2 e (g-empty)) (hg : Ev (g.Regular 2))
    (he : 0 < e) {r : ℝ} (hr : r < e) :
    Ev (Mild g (μ r)) := by
  obtain ⟨C,hc,hC⟩ := near_empty_good
  have ha : Ev (∀ x, ‖g x - ESU.eta‖ < C) :=
    ev_forall.mpr fun x => (h.size x).norm.tiny he |>.ev (gt_mem_nhds hc)
  have hb : Ev (Small g 2 (μ r)) := by
    unfold Ray.Small
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hx' => ?_
    have hz : Halo x := hx.and hx'
    filter_upwards [(h hz).norm.le hr] with i hi
    exact (le_abs_self _).trans hi
  filter_upwards [hg,ha,hb] with i hi hx hy using ⟨hC _ hi hx,hy⟩

lemma Soft.calm (h : Soft 2 e (g-empty)) (hg : Ev (g.Regular 2)) (he : 0.48 < e) :
    Calm g :=
  h.mild hg (lt_trans (by norm_num) he) he

/-! ## Comparing nearby metrics -/

variable {g' : Hy Metric}

lemma data_gap (hg : Ev (Good g)) (hg' : Ev (Good g'))
    {z : Hy Raw} (hz : Ev (z.2 ≠ 0)) (h : Jet 1 e (lift (g-g')) z) :
    Size e (data g z - data g' z) := by
  refine (h.size.pair h.deriv.size).congr ?_
  filter_upwards [hg,hg',hz] with i hi hj hn
  exact Prod.ext rfl (fderiv_sub
    ((hi.regular.cd z hn).differentiableAt (by decide))
    ((hj.regular.cd z hn).differentiableAt (by decide)))

lemma Calm.data_lim (h : Calm g) {z : Hy Raw} (hz : Halo z) :
    Near (𝓝 (ESU.eta,0)) (data g z) := by
  have hs := data_gap h.good (.of_forall fun {_} => empty_good) hz.ne
    ((h.soft hz).order (by decide))
  simp only [data_empty] at hs
  exact hs.lim (by norm_num) tendsto_const_nhds

structure Twin (g g' : Hy Metric) (I : Hy (Set ℝ)) (e : ℝ) : Prop where
  left : Calm g
  right : Calm g'
  pos : 0 < e
  diff {x : Hy ESU} (hx : Ev (x.1 ∈ I)) : Jet 1 e (lift (g-g')) (incl x)

lemma Size.self {E : Type*} [NormedAddCommGroup E] (x : Hy E) : Size e (x-x) := by
  simp only [sub_self]
  exact Size.zero

namespace Twin

variable {I : Hy (Set ℝ)} (h : Twin g g' I e)
include h

lemma gap {x : Hy ESU} (hx : Ev (x.1 ∈ I)) : Size e (g x - g' x) :=
  (h.diff hx).size.congr (.of_forall fun {_} => lift_incl ..)

lemma gap_field (s : Sense) (hp : Strong p) (ha : Ev (a ∈ I)) :
    Size e (field g s a (pack p) - field g' s a (pack p)) := by
  obtain ⟨_,hv,hv'⟩ := hp.pack_lim
  have hz := halo (a,p.1)
  have hd := data_gap h.left.good h.right.good hz.ne (h.diff ha)
  have hs := (pair_diff (Size.self (pack p)) hd).vary h.pos
    (pair_lim hv' (h.left.data_lim hz)) (cd_fieldOp s eta_reg.base hv)
  refine hs.congr ?_
  filter_upwards [h.left.good,h.right.good,hp.ne] with i hi hj hn
  rw [hi.field_fieldOp s a (pack_valid hn),hj.field_fieldOp s a (pack_valid hn)]
  rfl

lemma gap_flow [FlowTheory] [ShortTheory] (s : Sense) (hp : Leg a b p)
    (hi : Ev (uIcc a b ⊆ I)) :
    Size e (pack (flow g s a b p) - pack (flow g' s a b p)) := by
  let F : Hy (ℝ → Space) := fun t =>
    let y := pack (flow g s a t p)
    port g' s (t,b,y) (field g s t y - field g' s t y)
  have hf (t : Hy ℝ) (ht : Ev (t ∈ uIcc a b)) : Size e (F t) := by
    have hq := h.left.strong s (hp.part ht)
    have hv := h.gap_field s hq ((hi.and ht).mono fun v => v.1 v.2)
    have hl := hp.len.trans (size_interior hp.len ht).symm
    have hd := h.right.d_joint s ⟨hl,hq⟩
    refine (hd.clm₀ (Size.zero.pair (Size.zero.pair hv))).congr ?_
    filter_upwards [h.right.good,hq.ne] with i hi hn
    exact hi.joint_vertical s _ _ (pack_valid hn) _
  refine ((size_integral hp.len hf).congr ?_).mono (add_zero _).ge
  filter_upwards [h.left.good,h.right.good,hp.start.ne] with i hi hj hn
  simpa only [F,liftFlow_pack] using hi.duhamel hj s a b (pack_valid hn).2

end Twin

variable {j j' : Hy Metric}

/-- Density as a function of local inputs. -/
def sensor (z : V 3 × Mat 4 4 × Mat 4 4) := readReal z.2.1 .pos z.1 z.2.2

def triple (g j : Metric) (t : ℝ) (p : Point) := (p.2,g (t,p.1),j (t,p.1))

lemma sensor_lim (hg : Calm g) (hj : Soft 1 0 j) (a : Hy ℝ) (hp : Strong p) :
    ∃ z, Near (𝓝 z) (triple g j a p) ∧ ContDiffAt ℝ 1 sensor z := by
  obtain ⟨ξ,hξ,hx⟩ := hp
  obtain ⟨t,ht⟩ := (hj.size (a,p.1)).limit
  have h := pair_lim hx (pair_lim (hg.lim (a,p.1)) ht)
  have hd := RootOpen.cd_readReal (k := 1) (x := (ξ,ESU.eta,t)) (A := fun z => z.2.1)
    eta_reg.base .pos contDiffAt_snd.fst contDiffAt_fst hξ contDiffAt_snd.snd
  exact ⟨_,h,hd⟩

def Clear (j : Metric) (I : Set ℝ) : Prop := ∀ x : ESU, x.1 ∈ I → ContinuousAt j x

omit [Request] [Design] [Scene] in
lemma Clear.record [FlowTheory] {g j : Metric} {I : Set ℝ} (h : Clear j I)
    (hg : Good g) (t : ℝ) {x : Point} (hx : x.2 ≠ 0) :
    ContinuousOn (record g j t x) I := by
  intro u hu
  let q (s) := flow g .pos t s x
  let f (s) : ESU := (s,(q s).1)
  have cq : ContinuousAt q u := (hg.cts_flow_time .pos t hx).continuousAt
  have cf : ContinuousAt f u := continuousAt_id.prodMk cq.fst
  let z (s) := (g (f s),(q s).2,j (f s))
  have cz : ContinuousAt z u :=
    (hg.regular.continuous.continuousAt.comp cf).prodMk
      (cq.snd.prodMk ((h _ hu).comp cf))
  exact (((hg.reg (f u)).base.cts_readReal .pos (hg.flow_ne .pos t u hx)
    (j (f u))).comp (f := z) cz).continuousWithinAt

variable [ShortTheory] [FlowTheory]

lemma Calm.read (hg : Calm g) (hj : Soft 1 0 j) (hp : Leg a b p)
    (hl : Size e (b-a)) : Size e (reading g j a b p) := by
  refine (size_integral (a := 0) (f := record g j a p) hl (fun v hv => ?_)).mono
    (zero_add e).ge
  obtain ⟨_,hx,hd⟩ := sensor_lim hg hj v (hg.strong .pos (hp.part hv))
  exact Size.of_lim (hx.map hd.continuousAt)

lemma Calm.read_end (hg : Calm g) (hj : Soft 1 0 j) (hp : Leg a b p)
    (he : 0 ≤ e) (hl : Size e (c-b)) :
    Size e (reading g j a c p - reading g j a b p) := by
  refine (hg.read hj ⟨hl.mono he,hg.strong .pos hp⟩ hl).congr ?_
  filter_upwards [hg.good,hj.continuous,hp.start.ne] with i hi hc hn
  exact eq_sub_of_add_eq' (hi.reading_join hc a b c hn)

namespace Twin

variable {r : ℝ} {I : Hy (Set ℝ)} (h : Twin g g' I e) (hr : 0 < r) (he : r ≤ e)
  (hj : Soft 1 0 j')
  (hd : ∀ x : Hy ESU, Ev (x.1 ∈ I) → Size r (j x - j' x))
include h hr he hj hd

omit [ShortTheory] [FlowTheory] in
lemma sensor_gap (ha : Ev (a ∈ I)) (hq : Strong q) (hs : Size r (pack q - pack p)) :
    Size r (sensor (triple g j a p) - sensor (triple g' j' a q)) := by
  obtain ⟨_,hx,hz⟩ := sensor_lim h.right hj a hq
  have hi : Size r (incl (a,p.1) - incl (a,q.1)) :=
    (Size.self (e := r) a).pair hs.symm.fst
  have hg := ((h.gap (x := (a,p.1)) ha).mono he).trans
    ((h.right.vary hi hr).mono (le_add_of_nonneg_left (by norm_num)))
  have hv := (hd (a,p.1) ha).trans ((hj.vary hr hi).mono (zero_add r).ge)
  have ht : Size r (triple g' j' a q - triple g j a p) :=
    hs.snd.pair (hg.symm.pair hv.symm)
  exact (ht.vary hr hx hz).symm

lemma gap_read (hp : Leg a b p) (hi : Ev (uIcc a b ⊆ I)) (hc : Ev (Clear j I)) :
    Size r (reading g j a b p - reading g' j' a b p) := by
  have hh (v : Hy ℝ) (hv : Ev (v ∈ uIcc a b)) :
      Size r (record g j a p v - record g' j' a p v) := by
    have ht : Ev (uIcc a v ⊆ I) := (hi.and hv).mono fun w =>
      (uIcc_subset_uIcc left_mem_uIcc w.2).trans w.1
    have hl := hp.part hv
    exact without_expected_type h.sensor_gap hr he hj hd
      (a := v) ((hi.and hv).mono fun w => w.1 w.2) (h.right.strong .pos hl)
      (((h.gap_flow .pos hl ht).mono he).symm)
  refine ((size_integral (f := record g j a p - record g' j' a p) hp.len hh).mono
    (add_zero r).ge).congr ?_
  filter_upwards [hi,hc,h.left.good,h.right.good,hj.continuous,hp.start.ne]
    with i hi hc h₁ h₂ hj hn
  exact intervalIntegral.integral_sub ((hc.record h₁ a hn).mono hi).intervalIntegrable
    ((h₂.cts_record hj a hn).intervalIntegrable a b)

end Twin

end

/-! ## Exact gauge transport -/

def Match (ψ : ESU → ESU) (g h j k : Metric) : Prop :=
  ∀ x, ∃ r : ℝ, 0 < r ∧ g x = r • pull (h (ψ x)) (frameJac ψ x) ∧
    j x = r • pull (k (ψ x)) (frameJac ψ x)

section

variable [FlowTheory] [GaugeTheory]
  {g h j k : Metric} (hg : Good g) (hh : Good h)
  {ψ : ESU → ESU} (ho : Oriented g h ψ .pos)
  {p : Point}
include hg hh ho

omit [FlowTheory] [GaugeTheory] hg hh in
lemma orient_sign (a : ℝ) (hp : p.2 ≠ 0) :
    0 < Sense.pos.val * Sense.pos.val * gaugeRate g .pos ψ a p := by
  simpa only [Sense.val,one_mul] using ho.rate_pos a hp

lemma gauge_flow (a b : ℝ) (hp : p.2 ≠ 0) :
    flow h .pos (gaugeTime ψ a p) (gaugeTime ψ b (flow g .pos a b p))
      (gaugePt g .pos ψ a p) = gaugePt g .pos ψ b (flow g .pos a b p) :=
  hg.flow_gauge hh ψ .pos .pos a b hp (fun _ _ => ho.gauge _)
    (fun t _ => orient_sign ho _ (hg.flow_ne .pos a t hp))

lemma gauge_read (hm : Match ψ g h j k) (hj : Continuous j) (hk : Continuous k)
    (a b : ℝ) (hp : p.2 ≠ 0) :
    reading h k (gaugeTime ψ a p) (gaugeTime ψ b (flow g .pos a b p))
      (gaugePt g .pos ψ a p) = reading g j a b p := by
  let a' := gaugeTime ψ a p
  let p' := gaugePt g .pos ψ a p
  let T (t) := gaugeTime ψ t (flow g .pos a t p)
  have hn : p'.2 ≠ 0 :=
    let ⟨_,hc⟩ := (ho.gauge (a,p.1)).change hg hh
    hc.cot_ne _ hp
  have hd (t) : HasDerivAt (fun s => reading h k a' (T s) p') (record g j a p t) t := by
    let q := flow g .pos a t p
    have hx := hg.flow_ne .pos a t hp
    obtain ⟨r,hr,he,he'⟩ := hm (t,q.1)
    have hc : Ray.Change _ _ _ _ := ⟨hg.reg _,hh.reg _,hr,he⟩
    have hv := hg.gaugeTime_deriv .pos a t hp ((ho.gauge _).cd.differentiableAt (by decide))
    have hu : record g j a p t = gaugeRate g .pos ψ t q * record h k a' p' (T t) := by
      unfold record
      dsimp only [a',p',T]
      rw [he', gauge_flow hg hh ho a t hp]
      exact hc.read hx (orient_sign ho t hx) _
    have h := hh.cts_record hk a' hn
    rw [hu,mul_comm]
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter ..) h.continuousAt).comp t hv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hg.cts_record hj a hp).intervalIntegrable a b)
  have ha : T a = a' := by unfold T a'; rw [hg.flow_self .pos _ hp]
  rw [ha,show reading h k a' a' p' = 0 by simp [reading],sub_zero] at he
  exact he.symm

end

/-! ## Second differences at two scales -/

variable [Request] [Design] [Scene]

lemma Size.delta {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x y u v : Hy E} {a b : ℝ}
    (h : Size (a+b) ((x-y)-(u-v))) (ha : 0 < a) (hb : 0 < b)
    (hx : Size a (x-y)) (hy : Size b (y-v))
    {z : E} (hz : Near (𝓝 z) y) {f : E → F} (hd : ContDiffAt ℝ 2 f z) :
    Size (a+b) ((f x-f y)-(f u-f v)) := by
  have hv := ((Size.power (-a)).smul h).mono (neg_add_cancel_left a b).ge
  have hv : Size b (μ (-a) • (x-y) - μ (-a) • (u-v)) :=
    hv.congr (.of_forall fun {_} => smul_sub ..)
  obtain ⟨_,hw⟩ := hx.shrink.limit
  have hs := (pair_diff hy (pair_diff hv (Size.self (μ a)))).vary hb
    (pair_lim hz (pair_lim hw (μ_tiny ha))) (cd_sl (by decide) hd _)
  refine ((Size.power a).smul hs).congr (.of_forall ?_)
  intro i
  rw [smul_sub,smul_sl,smul_sl,smul_smul,smul_smul,← μ_add,add_neg_cancel,
    μ_zero,one_smul,one_smul,add_sub_cancel,add_sub_cancel]

lemma Size.bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {x y : Hy E} {u v : Hy F} {a b : ℝ}
    (h : Size (a+b) (x-y)) (ha : 0 < a) (hb : 0 < b)
    (hx : Size a x) (hu : Size b (u-v))
    {z : F} (hz : Near (𝓝 z) u) {f : E × F → G} (hd : ContDiffAt ℝ 2 f (0,z))
    (he : ∀ w, f (0,w) = 0) :
    Size (a+b) (f (x,u) - f (y,v)) := by
  have h₀ : Size (a+b) (((x,u)-(0,u))-((y,v)-(0,v))) := by
    simp only [Prod.mk_sub_mk,sub_zero,sub_self]
    exact h.pair Size.zero
  have h₁ : Size a ((x,u)-(0,u)) := pair_diff (hx.sub Size.zero) (Size.self _)
  simpa only [he,sub_zero] using h₀.delta ha hb h₁ (pair_diff (Size.self _) hu)
    (pair_lim tendsto_const_nhds hz) hd

/-! ## Passing through a gauge -/

abbrev Jump := Raw × Mat 4 4

def jump (ψ : ESU → ESU) (x : ESU) : Jump :=
  (incl (ψ x) - incl x, frameJac ψ x - 1)

/-- Increment in time and phase due to change of gauge. -/
def bump (ψ : ESU → ESU) (g : Metric) (t : ℝ) (p : Point) :=
  (gaugeTime ψ t p - t, pack (gaugePt g .pos ψ t p) - pack p)

def shiftOp (x : Jump × Mat 4 4 × V 3) :=
  (x.1.1.1,x.1.1.2,cot x.2.1 (x.1.2 + 1) .pos x.2.2 - x.2.2)

omit [Request] [Design] [Scene] in
lemma shift_cd {v : V 3} (hv : v ≠ 0) :
    ContDiffAt ℝ 2 shiftOp (0,ESU.eta,v) :=
  contDiffAt_fst.fst.fst.prodMk (contDiffAt_fst.fst.snd.prodMk
    ((Extended.cd_cot .pos contDiffAt_snd.fst
      (contDiffAt_fst.snd.add contDiffAt_const) contDiffAt_snd.snd
      eta_reg.base hv (by simp)).sub contDiffAt_snd.snd))

omit [Request] [Design] [Scene] in
lemma origin (G : Mat 4 4) (v : V 3) : shiftOp (0,G,v) = 0 := by
  simp [shiftOp,cot,cotCov,space_rootCov]

omit [Request] [Design] [Scene] in
lemma bump_eq (ψ : ESU → ESU) (g : Metric) (t : ℝ) (p : Point) :
    shiftOp (jump ψ (t,p.1),g (t,p.1),p.2) = bump ψ g t p := by
  unfold shiftOp jump
  dsimp only
  rw [sub_add_cancel]
  rfl

/-- A change of gauge; we compare the displacement of the full cycle at a.
Only need repeatability at the two endpoints, to the indicated accuracy. -/
structure Portal (ψ : Hy (ESU → ESU)) (g h : Hy Metric) (a : Hy ℝ) (e : ℝ) : Prop where
  source : Calm g
  target : Calm h
  exact_gauge : Ev (Oriented g h ψ .pos)
  small : Soft 1 0.48 (jump ψ)
  jump_repeat (v : Hy S3) : Size e (jump ψ (a+2*π,v) - jump ψ (a,v))
  repeat_g (v : Hy S3) : Size e (g (a+2*π,v) - g (a,v))

variable {ψ : Hy (ESU → ESU)} {g h : Hy Metric} {a b : Hy ℝ} {e : ℝ}
  {p q : Hy Point}

def move (g : Metric) (a : ℝ) (p : Point) :=
  pack (flow g .pos a (a+2*π) p) - pack p

lemma Calm.motion [FlowTheory] [ShortTheory] (h : Calm g) (a : Hy ℝ) (hp : Strong p) :
    Size 0.48 (move g a p) := h.step .pos a hp

namespace Portal

variable (H : Portal ψ g h a e)
include H

lemma increment (b : Hy ℝ) (hp : Strong p) : Size 0.48 (bump ψ g b p) := by
  obtain ⟨v,hv,hl⟩ := hp
  have h₁ : Size 0.48 ((0,g (b,p.1),p.2) - (jump ψ (b,p.1),g (b,p.1),p.2)) :=
    pair_diff (Size.zero.sub (H.small.size _)) (Size.self _)
  have hs := h₁.vary (by norm_num)
    (pair_lim tendsto_const_nhds (pair_lim (H.source.lim _) hl))
    ((shift_cd hv).of_le (by decide))
  exact hs.symm.congr (.of_forall fun {_} => by rw [origin,sub_zero]; exact bump_eq ..)

lemma time_gap (hp : Strong p) : Size 0.48 (gaugeTime ψ a p - a) :=
  (H.increment a hp).fst

lemma phase_gap (hp : Strong p) : Size 0.48 (pack (gaugePt g .pos ψ a p) - pack p) :=
  (H.increment a hp).snd

lemma strong (hp : Strong p) : Strong (gaugePt g .pos ψ a p) :=
  hp.change (H.phase_gap hp) (by norm_num)

variable (hp : Strong p) {r : ℝ} (hr : 0 < r) (he : 0.48 + r ≤ e)
include hp hr he

lemma gain (hs : Size r (pack q - pack p)) :
    Size (0.48+r) (bump ψ g (a+2*π) q - bump ψ g a p) := by
  obtain ⟨v,hv,hl⟩ := hp
  have hi : Size r (incl (a,q.1) - incl (a,p.1)) :=
    (Size.self (e := r) a).pair hs.fst
  have hj := ((H.jump_repeat q.1).mono he).trans (H.small.vary hr hi)
  have hg := ((H.repeat_g q.1).mono he).trans (H.source.vary hi hr)
  have hd := pair_diff (hg.mono (le_add_of_nonneg_left (by norm_num))) hs.snd
  have hk := hj.symm.bilinear (by norm_num) hr (H.small.size _) hd.symm
    (pair_lim (H.source.lim _) hl) (shift_cd hv) (fun _ => origin _ _)
  exact hk.symm.congr (.of_forall fun {_} => congrArg₂ (· - ·) (bump_eq ..) (bump_eq ..))

lemma time_error (hs : Size r (pack q - pack p)) :
    Size (0.48+r) (gaugeTime ψ (a+2*π) q - (gaugeTime ψ a p + 2*π)) := by
  refine (H.gain hp hr he hs).fst.congr (.of_forall ?_)
  intro i
  simp only [bump,Prod.fst_sub]
  abel

lemma compare [FlowTheory] [ShortTheory] [GaugeTheory] (hs : Size r (move g a p)) :
    Size (0.48+r) (move g a p - move h (gaugeTime ψ a p) (gaugePt g .pos ψ a p)) := by
  let t : Hy ℝ := gaugeTime ψ a p
  let x : Hy Point := gaugePt g .pos ψ a p
  let q : Hy Point := flow g .pos a (a+2*π) p
  let u : Hy ℝ := gaugeTime ψ (a+2*π) q
  change Size (0.48+r) (move g a p - move h t x)
  have ht : Size (0.48+r) (u-(t+2*π)) := H.time_error hp hr he hs
  have hx : Strong x := H.strong hp
  have hl := cycle t hx
  have hl' : Leg t u x := ⟨(ht.mono (by positivity)).trans hl.len,hx⟩
  have hd := H.target.match_flow .pos hl' hl (Size.self _) ht (Size.self _)
  refine (hd.sub (H.gain hp hr he (q := q) hs).snd).congr ?_
  filter_upwards [H.source.good,H.target.good,H.exact_gauge,hp.ne]
    with i hg hh ho hn
  have eq : flow h .pos t u x = gaugePt g .pos ψ (a+2*π) q :=
    gauge_flow hg hh ho a _ hn
  rw [eq]
  simp only [move,bump,Prod.snd_sub,q,x]
  abel

end Portal

/-! ## Transporting predictions

The step estimate exponent varies a little (lens stage ~1.43;
yard stage ~1.24). We use a fixed exponent for readings.
-/

structure Gentle {E : Type*} [NormedAddCommGroup E] (s : ℝ)
    (F : Hy (ℝ → Point → E)) : Prop where
  size (t : Hy ℝ) {p : Hy Point} (hp : Strong p) : Size s (F t p)
  vary {t u : Hy ℝ} {p q : Hy Point} (hp : Strong p)
    (ht : Size 0.48 (t-u)) (hx : Size 0.48 (pack p - pack q)) :
    Size (s+0.48) (F t p - F u q)
  period (t : Hy ℝ) {p : Hy Point} (hp : Strong p) : Ev (F (t+2*π) p = F t p)

abbrev Velocity := ℝ → Point → Space

abbrev Signal := ℝ → Point → ℝ

def Step (g : Hy Metric) (V : Hy Velocity) (e : ℝ) (a : Hy ℝ) : Prop :=
  ∀ ⦃p : Hy Point⦄, Strong p → Size e (move g a p - V a p)

def Pulse (g j : Hy Metric) (S : Hy Signal) (a : Hy ℝ) : Prop :=
  ∀ ⦃p : Hy Point⦄, Strong p →
    Size 0.83 (reading g j a (a+2*π) p - S a p)

variable {j k : Hy Metric} {V : Hy Velocity} {S : Hy Signal}

lemma Step.mono (hs : Step g V e a) {r : ℝ} (hr : r ≤ e) : Step g V r a :=
  fun _ hp => (hs hp).mono hr

section
variable [FlowTheory] [ShortTheory]

lemma Twin.step {I : Hy (Set ℝ)} (H : Twin g h I e) (hs : Step h V e a)
    (hi : Ev (uIcc a (a+2*π) ⊆ I)) : Step g V e a := by
  intro p hp
  refine Size.trans ?_ (hs hp)
  simpa only [move,sub_sub_sub_cancel_right] using H.gap_flow .pos (cycle a hp) hi

lemma Twin.pulse {I : Hy (Set ℝ)} (H : Twin g h I e) (he : 0.83 ≤ e)
    (hc : Ev (Clear j I)) (hk : Soft 1 0 k)
    (hd : ∀ x : Hy ESU, Ev (x.1 ∈ I) → Size 0.83 (j x - k x))
    (hs : Pulse h k S a) (hi : Ev (uIcc a (a+2*π) ⊆ I)) : Pulse g j S a :=
  fun _ hp => (H.gap_read (by norm_num) he hk hd (cycle a hp) hi hc).trans (hs hp)

variable [GaugeTheory]

lemma Portal.step (H : Portal ψ g h a e) (hl : 0.96 ≤ e) (hu : e ≤ 1.44)
    (hv : Gentle 0.96 V) (hs : ∀ t : Hy ℝ, Step h V e t) :
    Step g V e a := by
  intro p hp
  let t : Hy ℝ := gaugeTime ψ a p
  let q : Hy Point := gaugePt g .pos ψ a p
  have hq : Strong q := H.strong hp
  have hd := hs t hq
  have hm : Size 0.96 (move h t q) :=
    (hd.mono hl).finish (hv.size _ hq)

  -- bootstrap the size of the movement, using that the
  -- discrepancy gains a factor M^0.48 on it
  have hw : Size 0.96 (move g a p) :=
    ((H.compare hp (by norm_num) (by linarith only [hl]) (H.source.motion a hp)).mono
      (by norm_num)).finish hm
  have hw' : Size (e-0.48) (move g a p) := hw.mono (by linarith only [hu])
  have he : Size e (move g a p - move h t q) :=
    (H.compare hp (by linarith only [hl]) (by linarith only) hw').mono (by linarith only)
  exact (he.trans hd).trans ((hv.vary hq (H.time_gap hp) (H.phase_gap hp)).mono
    (by linarith only [hu]))

lemma Portal.pulse (H : Portal ψ g h a e) (hl : 0.96 ≤ e)
    (hv : Gentle 0.48 S) (hj : Soft 1 0 j) (hk : Soft 1 0 k)
    (he : Ev (Match ψ g h j k)) (hs : ∀ t : Hy ℝ, Pulse h k S t) : Pulse g j S a := by
  intro p hp
  let t : Hy ℝ := gaugeTime ψ a p
  let q : Hy Point := gaugePt g .pos ψ a p
  have hq : Strong q := H.strong hp
  have ht := H.time_error hp (by norm_num) (by linarith only [hl]) (H.source.motion a hp)
  have hr := (H.target.read_end hk (cycle t hq) (by norm_num) ht).mono
    (show (0.83:ℝ) ≤ _ by norm_num)
  have hd := (hv.vary hq (H.time_gap hp) (H.phase_gap hp)).mono
    (show (0.83:ℝ) ≤ _ by norm_num)
  refine ((hr.trans (hs t hq)).trans hd).congr ?_
  filter_upwards [H.source.good,H.target.good,H.exact_gauge,he,
    hj.continuous,hk.continuous,hp.ne] with i hg hh ho hm hc hc' hn
  exact congrArg (· - _) (gauge_read hg hh ho hm hc hc' a _ hn)

end

/-! ## Reversal -/

def reflect : Space →L[ℝ] Space :=
  (ContinuousLinearMap.fst ..).prod (-ContinuousLinearMap.snd ..)

omit [Request] [Design] [Scene] in
lemma reflect_reflect (x : Space) : reflect (reflect x) = x :=
  Prod.ext rfl (neg_neg _)

omit [Request] [Design] [Scene] in
lemma turn_pack (p : Point) : reflect (pack p) = pack (turn p) := rfl

def Reversal (g h : Metric) : Prop :=
  ∀ x, g x = pull (h (reverse x)) (eta 4)

section
omit [Request] [Design] [Scene]

variable [FlowTheory] [GaugeTheory]

lemma rev_move {g h : Metric} (hg : Good g) (hh : Good h) (he : Reversal g h)
    (a : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    reflect (move g a p) =
      -move h (-(a+2*π)) (turn (flow g .pos a (a+2*π) p)) := by
  rw [move,map_sub,turn_pack,turn_pack,move,
    show -(a+2*π)+2*π = -a by abel,
    hg.flow_reverse he hh _ _ (hg.flow_ne .pos a _ hp),
    hg.flow_cancel .pos _ _ hp,neg_sub]

lemma rev_read {g h j k : Metric} (hg : Good g) (hh : Good h) (he : Reversal g h)
    (hj : Reversal j k) (a : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    reading g j a (a+2*π) p =
      reading h k (-(a+2*π)) (-(a+2*π)+2*π) (turn (flow g .pos a (a+2*π) p)) := by
  have hn : (turn p).2 ≠ 0 := neg_ne_zero.mpr hp
  rw [show -(a+2*π)+2*π = -a by abel, ← hg.flow_reverse he hh _ _ hp,
    hh.reading_rebase k _ _ _ hn, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [record, hg.flow_reverse he hh a t hp]
  rw [hj]
  exact read_reverse (hg.reg _) (hh.reg _) (he _) (hg.flow_ne _ _ _ hp) _

end

def back {E : Type*} (F : ℝ → Point → E) (t : ℝ) (x : Point) := F (-t) (turn x)

def velocityBack (V : Velocity) : Velocity := fun t x =>
  -reflect (back V t x)

lemma turn_size (h : Size e (pack p - pack q)) :
    Size e (pack (turn p) - pack (turn q)) :=
  (h.map reflect).congr (.of_forall fun {_} => map_sub reflect _ _)

namespace Gentle

variable {E : Type*} [NormedAddCommGroup E] {F : Hy (ℝ → Point → E)}
    {s : ℝ} (hf : Gentle s F)
include hf

lemma neg_period (a : Hy ℝ) (hp : Strong p) :
    Ev (F (-(a+2*π)) p = F (-a) p) := by
  filter_upwards [hf.period (-(a+2*π)) hp] with i hi
  rw [← hi,show -(a+2*π)+2*π = -a by abel]

lemma rev : Gentle s (back F) where
  size t _ hp := hf.size (-t) hp.turn
  vary {t u} _ _ hp ht hx :=
    let ht' : Size 0.48 (-t - -u) :=
      ht.neg.congr (.of_forall fun {_} => by abel)
    hf.vary hp.turn ht' (turn_size hx)
  period t _ hp := hf.neg_period t hp.turn

lemma see_rev (a : Hy ℝ) (hp : Strong p) (hs : Size 0.48 (pack p - pack q)) :
    Size (s+0.48) (F (-(a+2*π)) (turn q) - back F a p) :=
  (hf.vary hp.turn (Size.self (-(a+2*π))) (turn_size hs)).symm.congr
    ((hf.neg_period a hp.turn).mono fun hi => congrArg (_ - ·) hi)

end Gentle

lemma Gentle.rev_velocity {s : ℝ} (hv : Gentle s V) :
    Gentle s (velocityBack V) where
  size t _ hp := ((hv.rev.size t hp).map reflect).neg
  vary hp ht hx :=
    (((hv.rev.vary hp ht hx).map reflect).neg).congr
      (.of_forall fun {_} => by rw [map_sub,neg_sub,velocityBack,velocityBack]; abel)
  period t _ hp := (hv.rev.period t hp).mono fun hi => congrArg (fun x => -reflect x) hi

variable [FlowTheory] [GaugeTheory] [ShortTheory]

lemma step_back (hg : Calm g) (hh : Calm h) (he : Ev (Reversal g h)) (hu : e ≤ 1.44)
    (hv : Gentle 0.96 V) (hs : ∀ t : Hy ℝ, Step h V e t) (a : Hy ℝ) :
    Step g (velocityBack V) e a := by
  intro p hp
  have hx := hg.strong .pos (cycle a hp)
  have ht := hs (-(a+2*π)) hx.turn
  have hd := hv.see_rev a hp (hg.motion a hp).symm
  refine ((ht.trans (hd.mono (by linarith only [hu]))).neg.map reflect).congr ?_
  filter_upwards [hg.good,hh.good,he,hp.ne] with i hg hh he hn
  rw [neg_sub,map_sub,velocityBack]
  have hv := congrArg reflect (rev_move hg hh he a hn)
  rw [reflect_reflect,map_neg] at hv
  rw [hv]
  abel

lemma pulse_back (hg : Calm g) (hh : Calm h) (he : Ev (Reversal g h))
    (hj : Ev (Reversal j k))
    (hv : Gentle 0.48 S) (hs : ∀ t : Hy ℝ, Pulse h k S t) (a : Hy ℝ) :
    Pulse g j (back S) a := by
  intro p hp
  have hx := hg.strong .pos (cycle a hp)
  have ht := hs (-(a+2*π)) hx.turn
  have hd := hv.see_rev a hp (hg.motion a hp).symm
  refine (ht.trans (hd.mono (by norm_num))).congr ?_
  filter_upwards [hg.good,hh.good,he,hj,hp.ne] with i hg hh he hj hn
  exact congrArg (· - _) (rev_read hg hh he hj a hn).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum
