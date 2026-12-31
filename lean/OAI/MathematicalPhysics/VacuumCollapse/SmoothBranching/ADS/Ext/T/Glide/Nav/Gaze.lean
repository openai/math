module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Move
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
Two-resolution germ calculus for continuing the gliders.

IVP and reversal use flows on the open C¹ locus of an arbitrary vector field;
the field need not be C¹ globally.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology Function

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

section Reversal

variable {v : ℝ × E → E} {L : E →L[ℝ] E}
variable [CompleteSpace E]
  {x : E} {s t : ℝ}

lemma mirror_odeC (τ : ℝ → ℝ) (hτ : Involutive τ) (cτ : ContDiff ℝ 1 τ)
    (e : ℝ) (dτ : ∀ t, HasDerivAt τ e t)
    (hL : Involutive L)
    (hv : ∀ t y, v (τ t, L y) = e • L (v (t, y)))
    (ht : (odeC v).Lives s x t) :
    (odeC v).Lives (τ s) (L x) (τ t) ∧
      (odeC v).flow (τ s) (L x) (τ t) = L ((odeC v).flow s x t) := by
  let γ := (odeC v).flow s x
  have g := odeC_good v
  let D := τ '' (odeC v).life s x
  have hs : τ s ∈ D := mem_image_of_mem _ (g.lives_refl (g.start ht))
  have ht' : τ t ∈ D := mem_image_of_mem _ ht
  have hD : IsPreconnected D := (g.isPreconnected_life s x).image _ cτ.continuous.continuousOn
  let f := fun t => L (γ (τ t))
  have h : (odeC v).Sol f D := by
    rintro _ ⟨u, hu, rfl⟩
    change (_, L (γ (τ (τ u)))) ∈ _ ∧ HasDerivWithinAt f (v (_, L (γ (τ (τ u))))) _ _
    rw [hτ]
    constructor
    · change ContDiffAt ℝ 1 v _
      let φ (p : ℝ × E) := (τ p.1, L p.2)
      have eq : v = fun p => e • L (v (φ p)) := by
        funext ⟨a, b⟩
        rw [show φ _ = (τ a, L b) from rfl, ← hv, hτ, hL]
      have cd : ContDiffAt ℝ 1 v (φ (τ u, L (γ u))) := by
        simpa only [φ, hτ _, hL _] using
          (show ContDiffAt ℝ 1 v (u, γ u) from g.finish hu)
      rw [eq]
      exact contDiffAt_const.smul (L.contDiff.comp_contDiffAt _ (cd.comp _ (by fun_prop)))
    · have hd : HasDerivAt γ (v (u, γ u)) (τ (τ u)) := by
        rw [hτ]; exact g.hasDerivAt hu
      rw [hv, ← map_smul]
      exact (L.hasFDerivAt.comp_hasDerivAt _ (hd.scomp _ (dτ _))).hasDerivWithinAt
  simpa only [f, hτ _, γ, Evolution.flow_self] using
    And.intro (g.lives_of_sol hD h hs ht') (g.eq_of_sol hD h hs ht')

/-- Gaussian normal flow: forward equivariance. Holds even off life,
by the constant convention for `Evolution.flow`. -/
lemma mirror_flow (hL : Involutive L) (hv : ∀ t y, v (t, L y) = L (v (t, y))) :
    (odeC v).flow s (L x) t = L ((odeC v).flow s x t) := by
  have H := fun {y : E} => mirror_odeC (v := v) (s := s) (t := t) (x := y)
    id (fun _ => rfl) contDiff_id 1 hasDerivAt_id hL (by simpa)
  by_cases h : (odeC v).Lives s x t
  · exact (H h).2
  have h' : ¬(odeC v).Lives s (L x) t := fun ht =>
    h (by simpa only [hL _, id_eq] using (H ht).1)
  rw [Evolution.flow, dite_eq_right h', Evolution.flow, dite_eq_right h]

lemma bounce (hL : Involutive L) {a : ℝ}
    (hv : ∀ t y, v (2*a - t, L y) = -L (v (t, y)))
    (ha : (odeC v).Lives s x a) (hx : L ((odeC v).flow s x a) = (odeC v).flow s x a)
    (ht : (odeC v).Lives s x t) :
    (odeC v).Lives s x (2*a - t) ∧
      (odeC v).flow s x (2*a - t) = L ((odeC v).flow s x t) := by
  have g := odeC_good v
  have h := mirror_odeC (fun u => 2*a - u) (fun _ => sub_sub_cancel ..)
    (by fun_prop) (-1) (fun u => (hasDerivAt_id' u).const_sub _) hL
    (fun u y => by rw [hv, neg_one_smul]) ((g.lives_flow ha).mpr ht)
  rw [show 2*a-a=a by ring, hx, g.flow_flow ha ht, g.lives_flow ha] at h
  exact ⟨h.1, (g.flow_flow ha h.1).symm.trans h.2⟩

structure Returns (v : ℝ × E → E) (x : E) (L : E →L[ℝ] E) (a : ℝ) : Prop where
  lives : ∀ t, (odeC v).Lives 0 x t
  per : Periodic ((odeC v).flow 0 x) (2*a)
  rev : ∀ t, (odeC v).flow 0 x (-t) = L ((odeC v).flow 0 x t)

lemma double_bounce {a : ℝ} (ha : 0 < a)
    (hL : Involutive L)
    (hv : ∀ t y, v (-t, L y) = -L (v (t, y)))
    (hp : ∀ t y, v (t + 2*a, y) = v (t, y))
    (hl : (odeC v).Lives 0 x a)
    (hx : L x = x)
    (ha' : L ((odeC v).flow 0 x a) = (odeC v).flow 0 x a) :
    Returns v x L a := by
  have g := odeC_good v
  have h0 := g.lives_refl (g.start hl)
  let p := (odeC v).Lives 0 x
  let f := (odeC v).flow 0 x
  have neg {t} (ht : p t) : p (-t) ∧ f (-t) = L (f t) := by
    rw [show -t = 2*0 - t by ring]
    exact bounce hL (by simpa) h0 (by rw [Evolution.flow_self, hx]) ht
  have step {t} (ht : p t) : p (t+2*a) ∧ f (t+2*a) = f t := by
    obtain ⟨h, eq⟩ := neg ht
    rw [show t + 2*a = 2*a - -t by ring]
    have hv' : ∀ u y, v (2*a-u, L y) = -L (v (u, y)) := by
      intro u y
      rw [show 2*a-u = -u+2*a by ring, hp, hv]
    obtain ⟨h', eq'⟩ := bounce hL hv' hl ha' h
    exact ⟨h', eq'.trans ((congrArg L eq).trans (hL _))⟩
  have along (n : ℕ) : p (n*(2*a)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact (step ih).1
  have all (t) : p t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t|/(2*a))
    rw [div_lt_iff₀ (by positivity)] at hn
    exact (g.isPreconnected_life 0 x).ordConnected.out (neg (along n)).1 (along n)
      (abs_le.mp hn.le)
  exact ⟨all, fun t => (step (all t)).2, fun t => (neg (all t)).2⟩

end Reversal

open Ultra
open scoped _root_.ContDiff FastInstances FastInstances.Normed

/-- Who might be watching, and at what resolution. -/
structure Eye (W : Type) where
  world : Hy W
  b : Budget
  B : Hy ℝ
  one : Ev (1 ≤ B)

def Eye.width {W : Type} (v : Eye W) (d : ℕ) : Hy ℝ := v.B ^ (2 ^ d : ℕ)

structure Sight (W : Type) where
  base : W
  l : Filter W
  base_le : pure base ≤ l
  n : ℕ
  viewing : Eye W → Prop

variable {W : Type}

def Sight.ord (s : Sight W) (d : ℕ) := s.n - d + 1

lemma Sight.one (s : Sight W) (d : ℕ) : 1 ≤ (s.ord d : ℕ∞ω) := by
  exact_mod_cast Nat.succ_pos _

/-- Witnessed by a single real test. -/
def Scan (s : Sight W) {α : Type} (l : Filter α) (p : Eye W → Hy α → Prop) : Prop :=
  ∃ H : W × α → Prop, (∀ᶠ z in s.l ×ˢ l, H z) ∧
    ∀ v, s.viewing v → ∀ x : Hy α, Ev (H (v.world, x)) → p v x

namespace Scan

variable {s : Sight W} {α β : Type} {l : Filter α} {p q : Eye W → Hy α → Prop}

lemma mono (hp : Scan s l p) (h : ∀ v x, p v x → q v x) : Scan s l q := by
  obtain ⟨_, h', hp⟩ := hp
  exact ⟨_, h', fun v hv x hx => h v x (hp v hv x hx)⟩

lemma and (hp : Scan s l p) (hq : Scan s l q) :
    Scan s l (fun v x => p v x ∧ q v x) := by
  obtain ⟨_, h, hp⟩ := hp
  obtain ⟨_, h', hq⟩ := hq
  exact ⟨_, h.and h', fun v hv x hx => ⟨hp v hv x hx.left, hq v hv x hx.right⟩⟩

lemma ev {H : W × α → Prop} (h : ∀ᶠ z in s.l ×ˢ l, H z) :
    Scan s l (fun v x => Ev (H (v.world, x))) :=
  ⟨_, h, fun _ _ _ h => h⟩

lemma pre {k : Filter β} {f : W × β → α} (h : Scan s l p)
    (hf : Tendsto f (s.l ×ˢ k) l) :
    Scan s k (fun v x => p v (f (v.world, x))) := by
  obtain ⟨_, h, hp⟩ := h
  exact ⟨_, (tendsto_fst.prodMk hf).eventually h, fun v hv x hx => hp v hv _ hx⟩

section

variable [TopologicalSpace α] {S : Set α}

lemma union {T : Set α} (h : Scan s (𝓝ˢ S) p) (h' : Scan s (𝓝ˢ T) p) :
    Scan s (𝓝ˢ (S ∪ T)) p := by
  obtain ⟨H, h, hp⟩ := h
  obtain ⟨H', h', hp'⟩ := h'
  refine ⟨fun z => H z ∨ H' z, ?_, fun v hv x hx =>
    (ev_or.mp hx).elim (hp v hv x) (hp' v hv x)⟩
  rw [nhdsSet_union, prod_sup, eventually_sup]
  exact ⟨h.mono fun _ => Or.inl, h'.mono fun _ => Or.inr⟩

lemma compact (hs : IsCompact S) (h : ∀ x ∈ S, Scan s (𝓝 x) p) :
    Scan s (𝓝ˢ S) p := by
  refine hs.induction_on ?_ ?_ (fun _ _ => union) ?_
  · exact ⟨fun _ => False, by simp, fun _ _ _ hv => (ev_const.mp hv).elim⟩
  · intro _ _ hsub hp
    obtain ⟨_, h', hp⟩ := hp
    exact ⟨_, h'.filter_mono (Filter.prod_mono le_rfl (nhdsSet_mono hsub)), hp⟩
  · intro x hx
    obtain ⟨H, he, hp⟩ := h x hx
    obtain ⟨u, hu, t, ht, he⟩ := mem_prod_iff.mp he
    obtain ⟨v, hv, ho, hxv⟩ := mem_nhds_iff.mp ht
    exact ⟨v, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxv),
      H, mem_prod_iff.mpr ⟨u, hu, t, mem_of_superset (ho.mem_nhdsSet.mpr Subset.rfl) hv, he⟩, hp⟩

end

omit [NormedSpace ℝ E] in
/-- Bounded in every view. -/
lemma limit {f : W × α → E} {x : E} (hf : Tendsto f (s.l ×ˢ l) (𝓝 x)) :
    Scan s l (fun v y => ‖f (v.world, y)‖ ≲[v.b] 1) := by
  apply (ev (hf.norm.eventually (ge_mem_nhds (show ‖x‖ < ‖x‖ + 1 by simp)))).mono
  exact fun _ _ h => .trans (.of_le (.of_forall (norm_nonneg _)) h) (.const _)

end Scan

def Eye.Resolved (v : Eye W) (d : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ k : ℕ, ZoomAt v.b k (v.width d) f x

/-- A converging low jet and a family of high jet bounds.
One real neighborhood works simultaneously in all allowed hyperreal views. -/
structure Gaze (s : Sight W) (d : ℕ) (f : W → E → F) (x : E) : Prop where
  low : TendsCAt (s.ord d) s.l f (f s.base) x
  high : Scan s (𝓝 x) (fun v => v.Resolved d (f v.world))

variable {s : Sight W} {d : ℕ} {f g : W → E → F} {x : E}

namespace Gaze
open Ultra.Extensions

/-- World-argument germ filter. -/
abbrev locale (s : Sight W) {X : Type} [TopologicalSpace X] (x : X) :=
  s.l ×ˢ 𝓝 x

lemma transfer {X : Type} [TopologicalSpace X] {x : X} {p : W × X → Prop}
    (h : ∀ᶠ z in locale s x, p z) : ∀ᶠ y in 𝓝 x, p (s.base, y) :=
  ((tendsto_const_pure.mono_right s.base_le).prodMk tendsto_id).eventually h

lemma tends (hf : Gaze s d f x) :
    Tendsto (fun z => f z.1 z.2) (locale s x) (𝓝 (f s.base x)) :=
  hf.low.tendsto

lemma maps (hf : Gaze s d f x) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (locale s x) (locale s (f s.base x)) :=
  tendsto_fst.prodMk hf.tends

lemma cd (hf : Gaze s d f x) :
    ContDiffAt ℝ (s.ord d) (f s.base) x :=
  hf.low.contDiffAt

lemma diff (hf : Gaze s d f x) : DifferentiableAt ℝ (f s.base) x :=
  (hf.cd.of_le (s.one d)).differentiableAt_one

lemma ev_cd (hf : Gaze s d f x) :
    ∀ᶠ z in locale s x, ContDiffAt ℝ (s.ord d) (f z.1) z.2 :=
  hf.low.eventually_contDiffAt le_rfl (by simp)

lemma ev_one (hf : Gaze s d f x) :
    ∀ᶠ z in locale s x, ContDiffAt ℝ 1 (f z.1) z.2 :=
  hf.ev_cd.mono fun _ h => h.of_le (s.one d)

lemma lift {e} (hf : Gaze s d f x) (hde : d ≤ e) : Gaze s e f x where
  low := hf.low.of_le (by norm_cast; unfold Sight.ord; omega)
  high := hf.high.mono fun v _ h k => (h k).mono (v.one.mono fun h1 =>
    max_le_max le_rfl (pow_le_pow_right₀ h1 (by gcongr)))

lemma congr (hf : Gaze s d f x) (he : ∀ᶠ z in locale s x, g z.1 z.2 = f z.1 z.2) :
    Gaze s d g x where
  low := hf.low.congr (he.mono fun _ => Eq.symm) (EventuallyEq.symm (transfer he))
  high := (hf.high.and (.ev he.eventually_snd)).mono fun _ _ h k => (h.1 k).congr h.2

lemma thenGo {g : W → F → G} (hf : Gaze s d f x)
    (hg : Gaze s d g (f s.base x)) :
    Gaze s d (fun w y => g w (f w y)) x where
  low := hf.low.andThen hg.low
  high := (hf.high.and (hg.high.pre hf.tends)).mono fun _ _ h k =>
    (h.1 k).comp_left (h.2 k) (.const k)

lemma prod {g : W → E → G} (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => (f w y, g w y)) x where
  low := hf.low.prodMk hg.low
  high := (hf.high.and hg.high).mono fun _ _ h k => (h.1 k).prodMk (h.2 k)

protected lemma id : Gaze s d (fun _ y => y) x where
  low := tendsCAt_id
  high := (Scan.limit tendsto_snd).mono fun _ _ hx _ => .id hx

lemma const (c : F) : Gaze s d (fun _ _ => c) x where
  low := contDiffAt_const.tendsCAt
  high := ⟨fun _ => True, eventually_true _, fun _ _ _ _ _ => .const (.const _)⟩

lemma fst {f : W → E → F × G} (hf : Gaze s d f x) :
    Gaze s d (fun w y => (f w y).1) x where
  low := hf.low.fst
  high := hf.high.mono fun _ _ h k => (h k).fst

lemma snd {f : W → E → F × G} (hf : Gaze s d f x) :
    Gaze s d (fun w y => (f w y).2) x where
  low := hf.low.snd
  high := hf.high.mono fun _ _ h k => (h k).snd

lemma smooth [FiniteDimensional ℝ E] {f : E → F}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : Gaze s d (fun _ => f) x where
  low := (h.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
  high := by
    obtain ⟨r, hr, hf⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
    apply (Scan.ev (tendsto_snd.eventually (Metric.closedBall_mem_nhds x hr))).mono
    intro v y hy k
    obtain ⟨z, hz, hnear⟩ := (isCompact_closedBall ..).exists_near hy
    exact .of_near ((show ContDiffAt ℝ ∞ f z from hf hz).of_le (WithTop.coe_le_coe.mpr le_top)) hnear

lemma post [FiniteDimensional ℝ F] (hf : Gaze s d f x) {g : F → G}
    (hg : ContDiff ℝ ∞ g) : Gaze s d (fun w y => g (f w y)) x :=
  hf.thenGo (.smooth (.of_forall fun _ => hg.contDiffAt))

lemma lowJet (hf : Gaze s d f x) :
    Scan s (𝓝 x) (fun v => JetAt v.b (s.ord d) 1 (f v.world)) := by
  have h := hf.ev_cd.and ((hf.low.tendsto_jnorm le_rfl).eventually
    (ge_mem_nhds (lt_add_one _)))
  exact (Scan.ev h).mono fun _ _ hx => .of_bound (.const _) hx

/-- Charge one for differentiation. -/
lemma deriv (hf : Gaze s d f x) (hd : d < s.n) :
    Gaze s (d + 1) (fun w => fderiv ℝ (f w)) x where
  low := hf.low.fderiv_right (by norm_cast; unfold Sight.ord; omega)
  high := (hf.high.and hf.lowJet).mono (by
    rintro v y ⟨h, hl⟩ k
    constructor
    intro j hj
    by_cases hj1 : Ev (j ≤ 1)
    · exact (hl.of_le (k := s.ord d) (j := j+1) (hj1.mono fun hj => by
        unfold Sight.ord; omega)).fderiv.mono (.of_le (.of_forall zero_le_one)
        (.of_forall (one_le_pow₀ (le_max_left ..))))
    refine ((h (k+1)).jet (j := j+1) (hj.mono Nat.succ_le_succ)).fderiv.mono
      (.of_le (.of_forall (by intro; positivity)) ?_)
    filter_upwards [v.one, ev_not.mpr hj1] with i hB hj
    unfold Eye.width
    rw [max_eq_right (one_le_pow₀ hB), max_eq_right (one_le_pow₀ hB),
      pow_succ, pow_mul v.B, ← pow_mul _ 2]
    exact pow_le_pow_right₀ (one_le_pow₀ hB) (by omega))

end Gaze

lemma Eye.resolve {v : Eye W} {f : Hy (E → F)} {x : Hy E}
    (hval : ‖f x‖ ≲[v.b] 1)
    (h : ∀ k : ℕ, Ev (1 ≤ k) →
      ZoomAt v.b k (v.width d) (fun y => f y - f x) x) :
    v.Resolved d f x := by
  intro k
  simpa only [sub_add_cancel] using
    ((h (k+1) (.of_forall (Nat.succ_pos k))).of_le
      (.of_forall (Nat.le_succ k))).add (.const hval)

/-! ## Simple roots -/

open Classical in
/-- A nearest root, if any. -/
def aim {A B : Type} [MetricSpace A] [Zero B] (y : A) (f : A → B) : A :=
  if h : ∃ a, f a = 0 ∧ ∀ b, f b = 0 → dist a y ≤ dist b y then h.choose else y

lemma aim_eq {A B : Type} [MetricSpace A] [Zero B] {y a : A} {f : A → B}
    {r : ℝ} (ha : a ∈ Metric.ball y r) (hz : f a = 0)
    (hu : ∀ b ∈ Metric.ball y r, f b = 0 → b = a) : aim y f = a := by
  have h : ∃ c, f c = 0 ∧ ∀ b, f b = 0 → dist c y ≤ dist b y := by
    refine ⟨a, hz, fun b hb => ?_⟩
    by_contra! h
    exact h.ne (by rw [hu b (h.trans ha) hb])
  rw [aim, dite_eq_left h]
  exact hu _ ((h.choose_spec.2 _ hz).trans_lt ha) h.choose_spec.1

lemma Scan.unit {α : Type} {l : Filter α} [CompleteSpace E]
    {f : W × α → E →L[ℝ] F} {L : E →L[ℝ] F} (hf : Tendsto f (s.l ×ˢ l) (𝓝 L))
    (h : L.IsInvertible) : Scan s l (fun v x => UnitOn v.b (f (v.world, x))) := by
  have hi := hf.eventually (ContinuousLinearEquiv.isOpen.mem_nhds h)
  have ht := (h.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto
  exact ((ev hi).and (limit (ht.comp hf))).mono
    fun _ _ p => ⟨p.1, p.2⟩

open Gaze

structure Hit (s : Sight W) (d : ℕ) (R : W → E × F → G) (f : W → E → F)
    (x : E) (y : F) : Prop where
  gaze : Gaze s d f x
  center : f s.base x = y
  solves : ∀ᶠ z in locale s x, R z.1 (z.2, f z.1 z.2) = 0
  unique : ∀ᶠ z in locale s (x, y), R z.1 z.2 = 0 → z.2.2 = f z.1 z.2.1

namespace Gaze

section

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {R : W → E × F → G} {y : F}

private lemma high_implicit (h : Gaze s d R (x, y))
    (hd : (fderiv ℝ (fun b => R s.base (x, b)) y).IsInvertible)
    (hc : f s.base x = y)
    (hf : TendsCAt (s.ord d) s.l f (f s.base) x)
    (he : ∀ᶠ z in locale s x, R z.1 (z.2, f z.1 z.2) = 0) :
    Gaze s d f x := by
  subst y
  have hd' := (fderiv_slice2 h.diff) ▸ hd
  have ht := tendsto_snd.prodMk_nhds hf.tendsto
  have hL : Continuous (fun L : E × F →L[ℝ] G => L ∘L .inr ℝ E F) := by fun_prop
  have hu := Scan.unit
    (hL.continuousAt.tendsto.comp (h.low.tendsto_fderiv (s.one d))) hd'
  have sh := (Scan.limit hf.tendsto).and
    (((h.high.and hu).pre ht).and (.ev (hf.eventually_continuousAt.and he.eventually_snd)))
  refine ⟨hf, sh.mono ?_⟩
  rintro v x ⟨hval, ⟨hi, hu⟩, hc⟩
  exact Eye.resolve hval fun k hk => ZoomAt.implicit_hyper (hi k) hk hu hc.left hc.right (.const k)

lemma shoot (h : Gaze s d R (x, y))
    (he : R s.base (x, y) = 0)
    (hd : (fderiv ℝ (fun b => R s.base (x, b)) y).IsInvertible) :
    Hit s d R (fun w a => aim y (fun b => R w (a, b))) x y := by
  obtain ⟨f, f₀, hf, hc, he, he₀, hu, -⟩ := h.low.exists_implicit (s.one d) he hd
  let g w a := aim y (fun b => R w (a, b))
  have ht := hf.tendsto
  have ht₀ := hf.contDiffAt.continuousAt.tendsto
  rw [hc] at ht ht₀
  have eq : ∀ᶠ z in locale s x, f z.1 z.2 = g z.1 z.2 := by
    obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp hu
    obtain ⟨A, hA, B, hB, hab⟩ := mem_prod_iff.mp (nhds_prod_eq (x := x) (y := y) ▸ hV)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hB
    filter_upwards [prod_mem_prod hU hA, he, ht.eventually (Metric.ball_mem_nhds _ hr)]
      with z hz he hf
    exact (aim_eq hf he fun b hbr => h (a := (z.1, z.2, b))
      ⟨hz.1, hab ⟨hz.2, hb hbr⟩⟩).symm
  have eq₀ : f₀ =ᶠ[𝓝 x] g s.base := by
    filter_upwards [(tendsto_id.prodMk_nhds ht₀).eventually (transfer hu), he₀, transfer eq]
      with a hu he eq
    exact (hu he).trans eq
  have center := eq₀.eq_of_nhds.symm.trans hc
  have sol : ∀ᶠ z in locale s x, R z.1 (z.2, g z.1 z.2) = 0 := by
    filter_upwards [eq, he] with z eq he
    rwa [← eq]
  refine ⟨high_implicit h hd center (hf.congr eq eq₀) sol, center, sol, ?_⟩
  filter_upwards [hu, (tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually eq] with z hu eq hz
  exact (hu hz).trans eq

end

lemma smul {f : W → E → ℝ} (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => f w y • g w y) x where
  low := hf.low.smul hg.low
  high := (hf.high.and hg.high).mono fun _ _ h k => (h.1 k).smul (h.2 k) (.const k)

lemma mul {f g : W → E → ℝ} (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => f w y * g w y) x :=
  hf.smul hg

end Gaze

/-! ## IVPs -/

lemma Scan.forall_compact {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {x : α} {S : Set β} {p : Eye W → Hy (α × β) → Prop}
    (hs : IsCompact S) (h : ∀ y ∈ S, Scan s (𝓝 (x, y)) p) :
    Scan s (𝓝 x) (fun v a => ∀ b : Hy β, Ev (b ∈ S) → p v (a, b)) := by
  obtain ⟨H, he, hh⟩ := compact (p := p) ((isCompact_singleton (x := x)).prod hs)
    (by rintro ⟨_, y⟩ ⟨rfl, hy⟩; exact h y hy)
  rw [isCompact_singleton.nhdsSet_prod_eq hs, nhdsSet_singleton] at he
  obtain ⟨A, hA, T, hT, ht⟩ := mem_prod_iff.mp he
  obtain ⟨B, hB, C, hC, hc⟩ := mem_prod_iff.mp hT
  exact ⟨_, prod_mem_prod hA hB, fun v hv a ha b hb =>
    hh v hv _ ((ha.and hb).mono fun h => ht ⟨h.1.1, hc ⟨h.1.2, subset_of_mem_nhdsSet hC h.2⟩⟩)⟩

namespace Gaze

private lemma expTrace {v : W → E × ℝ × F → F} {u : ℝ}
    {X : W → E → ℝ → F}
    (hX : Tendsto (fun z => X z.1 z.2.1 z.2.2)
      (locale s (x, u)) (𝓝 (X s.base x u)))
    (hv : Gaze s d v (x, u, X s.base x u)) :
    Scan s (𝓝 (x, u)) (fun a z =>
      a.Resolved d (v a.world) (z.1, z.2, X a.world z.1 z.2) ∧
      Real.exp ‖fderiv ℝ (fun y => v a.world (z.1, z.2, y)) (X a.world z.1 z.2)‖ ≲[a.b] 1) := by
  have hhi := (hv.high.pre (tendsto_snd.fst_nhds.prodMk_nhds
    (tendsto_snd.snd_nhds.prodMk_nhds hX)))
  have i := Gaze.id (x := ((x, u), X s.base x u)) (s := s) (d := d)
  have h := ((i.fst.fst.prod (i.fst.snd.prod i.snd)).thenGo hv).low.fderiv2
    (m := 0) (by simpa using s.one d)
  have hlim := Scan.limit ((h.tendsto.comp
    (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds hX))).norm.rexp)
  simp only [Function.comp_def, Real.norm_of_nonneg (Real.exp_pos _).le] at hlim
  exact hhi.and hlim

local notation "J" => Icc (0 : ℝ) 1

private lemma zoomEnd [CompleteSpace E] [CompleteSpace F]
    {v : W → E × ℝ × F → F} {X : W → E → ℝ → F}
    (hi : Gaze s d f x)
    (hX : ∀ u ∈ J, Tendsto (fun z => X z.1 z.2.1 z.2.2)
      (locale s (x, u)) (𝓝 (X s.base x u)))
    (hv : ∀ u ∈ J, Gaze s d v (x, u, X s.base x u))
    (he : ∀ᶠ z in locale s x, X z.1 z.2 0 = f z.1 z.2 ∧
      ∀ u ∈ J, HasDerivAt (X z.1 z.2) (v z.1 (z.2, u, X z.1 z.2 u)) u) :
    Scan s (𝓝 x) (fun a => a.Resolved d (fun b => X a.world b 1)) := by
  have ht := (hX 1 (right_mem_Icc.mpr zero_le_one)).comp
    (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  have ha := Scan.forall_compact isCompact_Icc fun u hu =>
    expTrace (hX u hu) (hv u hu)
  refine ((Scan.limit ht).and (hi.high.and (ha.and (.ev he.eventually_snd)))).mono ?_
  rintro a z ⟨hval, hi, ha, he⟩
  exact Eye.resolve hval fun k hk =>
    Move.zoom_param hk (.const k) he (fun u hu => (ha u hu).1 k)
      ((hi k).sub (.const (hi k).val)) (fun u hu => (ha u hu).2)

section

variable [CompleteSpace E] [CompleteSpace F]
  {v : W → E → ℝ × F → F}

local notation "P" w:arg y:arg => odeC (v w y)
local notation:max "γ" w:arg y:arg => Evolution.flow (P w y) 0 (f w y)

private lemma lowFlow {a : ℝ}
    (ha : (P s.base x).Lives 0 (f s.base x) a)
    (h : ∀ u ∈ uIcc 0 a, Gaze s d (fun w => uncurry (v w)) (x, u, γ s.base x u)) :
    TendsCAt (s.ord d) s.l (fun w p => (P w p.1).flowMap p.2)
      (fun p => (P s.base p.1).flowMap p.2) (x, 0, f s.base x, a) ∧
      ∀ᶠ z in locale s (x, 0, f s.base x, a), z.2.2 ∈ (P z.1 z.2.1).flowSet := by
  have hd (u) (hu : u ∈ uIcc 0 a) :
      ∀ᶠ z in locale s (x, u, γ s.base x u), ContDiffAt ℝ 1 (v z.1 z.2.1) z.2.2 :=
    (h u hu).ev_one.mono fun z hz =>
      hz.comp (f := fun y => (z.2.1, y)) _ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨h₁, h₂, -⟩ := tendsCAt_flowMap_param
    (D := fun b => (P s.base b).domain) (D' := fun w b => (P w b).domain)
    (v := v s.base) (w := v) ha (.of_forall fun _ => odeC_good _)
    (.of_forall fun _ => odeC_good _) (s.one d) (by simp)
    (fun u hu => transfer (hd u hu)) hd (fun u hu => (h u hu).low)
  exact ⟨h₁, h₂⟩

private lemma clock {u : ℝ} (hu : u ∈ J) (t : ℝ) : u * t ∈ uIcc 0 t := by
  simpa [pathTime_apply] using pathTime_mem 0 t ⟨u, hu⟩

lemma flow {t : W → E → ℝ} (hi : Gaze s d f x) (ht : Gaze s d t x)
    (ha : (P s.base x).Lives 0 (f s.base x) (t s.base x))
    (h : ∀ u ∈ uIcc 0 (t s.base x),
      Gaze s d (fun w => uncurry (v w)) (x, u, γ s.base x u)) :
    Gaze s d (fun w y => γ w y (t w y)) x ∧
      ∀ᶠ z in locale s x, (P z.1 z.2).Lives 0 (f z.1 z.2) (t z.1 z.2) := by
  obtain ⟨h₁, h₂⟩ := lowFlow ha h
  have hinit := Gaze.id.prod ((const (0 : ℝ)).prod (hi.prod ht))
  have live : ∀ᶠ z in locale s x, (P z.1 z.2).Lives 0 (f z.1 z.2) (t z.1 z.2) :=
    hinit.maps.eventually h₂
  refine ⟨⟨hinit.low.andThen h₁, ?_⟩, live⟩
  let X w y u := γ w y (u * t w y)
  have hX (u) (hu : u ∈ J) :
      Tendsto (fun z => X z.1 z.2.1 z.2.2) (locale s (x, u)) (𝓝 (X s.base x u)) := by
    have hl := (odeC_good _).uIcc_life ha (clock hu _)
    have hlow := (lowFlow hl fun _ hr => h _ (uIcc_subset_uIcc_left (clock hu _) hr)).1
    have i := Gaze.id (x := (x, u)) (s := s) (d := d)
    exact (((i.fst.prod ((const _).prod ((i.fst.thenGo hi).prod
      (i.snd.mul (i.fst.thenGo ht))))).low).andThen hlow).tendsto
  let V w (p : E × ℝ × F) := t w p.1 • v w p.1 (p.2.1 * t w p.1, p.2.2)
  have hv (u) (hu : u ∈ J) : Gaze s d V (x, u, X s.base x u) := by
    have i := Gaze.id (x := (x, u, X s.base x u)) (s := s) (d := d)
    have t' := i.fst.thenGo ht
    exact t'.smul ((i.fst.prod ((i.snd.fst.mul t').prod i.snd.snd)).thenGo (h _ (clock hu _)))
  suffices he : ∀ᶠ z in locale s x, X z.1 z.2 0 = f z.1 z.2 ∧
      ∀ u ∈ J, HasDerivAt (X z.1 z.2) (V z.1 (z.2, u, X z.1 z.2 u)) u by
    simpa only [X, one_mul] using zoomEnd hi hX hv he
  filter_upwards [live] with z hz
  refine ⟨by simp only [X, zero_mul, Evolution.flow_self], fun u hu => ?_⟩
  have hd : HasDerivAt (fun r => r * t z.1 z.2) (t z.1 z.2) u :=
    by simpa using (hasDerivAt_id' u).mul_const (t z.1 z.2)
  have g := odeC_good (v z.1 z.2)
  exact (g.hasDerivAt (g.uIcc_life hz (clock hu _))).scomp (h := fun r => r * t z.1 z.2) u hd

end

lemma primitive_deriv [CompleteSpace F] {f : ℝ → F} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => ∫ u in (0:ℝ)..s, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma primitive [CompleteSpace E] [CompleteSpace F]
    {g : W → E × ℝ → F} {t : W → E → ℝ}
    (ht : Gaze s d t x) (hg : ∀ u, Gaze s d g (x, u)) :
    Gaze s d (fun w y => ∫ u in (0:ℝ)..(t w y), g w (y, u)) x := by
  let v w y (p : ℝ × F) := g w (y, p.1)
  have hbase (u) := (hg u).cd.of_le (s.one d)
  have ha : (odeC (v s.base x)).Lives 0 0 (t s.base x) := by
    have hc : Continuous (fun u => g s.base (x, u)) := continuous_iff_continuousAt.mpr
      fun u => (hbase u).continuousAt.comp (f := fun b => (x, b))
        (continuousAt_const.prodMk continuousAt_id)
    exact ⟨_, fun u _ =>
      ⟨(hbase u).comp (f := fun p : ℝ × F => (x, p.1)) (u, _)
        (contDiffAt_const.prodMk contDiffAt_id.fst),
        (primitive_deriv hc u).hasDerivWithinAt⟩, by simp⟩
  obtain ⟨h, hl⟩ := flow (v := v) (const 0) ht ha (fun u _ =>
    (Gaze.id.fst.prod Gaze.id.snd.fst).thenGo (hg u))
  refine h.congr ?_
  filter_upwards [hl] with z hz
  let φ := (odeC (v z.1 z.2)).flow 0 0
  have good := odeC_good (v z.1 z.2)
  have hc : ContinuousOn (fun u => g z.1 (z.2, u)) (uIcc 0 (t z.1 z.2)) := by
    intro u hu
    have cd : ContDiffAt ℝ 1 (v z.1 z.2) (u, φ u) := good.finish (good.uIcc_life hz hu)
    exact (cd.continuousAt.comp (f := fun b => (b, φ u))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ)
    (fun u hu => good.hasDerivAt (good.uIcc_life hz hu)) hc.intervalIntegrable
  simpa only [φ, Evolution.flow_self, sub_zero] using he

end Gaze

namespace Gaze

/-! ## Convenience rules -/

lemma map (hf : Gaze s d f x) (L : F →L[ℝ] G) :
    Gaze s d (fun w y => L (f w y)) x where
  low := hf.low.clm L
  high := hf.high.mono fun _ _ h k => (h k).map L

lemma add (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => f w y + g w y) x where
  low := hf.low.add hg.low
  high := (hf.high.and hg.high).mono fun _ _ h k => (h.1 k).add (h.2 k)

lemma neg (hf : Gaze s d f x) :
    Gaze s d (fun w y => -f w y) x where
  low := hf.low.neg
  high := hf.high.mono fun _ _ h k => (h k).neg

lemma sub (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => f w y - g w y) x where
  low := hf.low.sub hg.low
  high := (hf.high.and hg.high).mono fun _ _ h k => (h.1 k).sub (h.2 k)

lemma clm_apply {f : W → E → F →L[ℝ] G} (hf : Gaze s d f x) (hg : Gaze s d g x) :
    Gaze s d (fun w y => f w y (g w y)) x where
  low := hf.low.clm_apply hg.low
  high := (hf.high.and hg.high).mono fun _ _ h k => (h.1 k).clm_apply (h.2 k) (.const k)

lemma pow {f : W → E → ℝ} (hf : Gaze s d f x) (n : ℕ) :
    Gaze s d (fun w y => f w y ^ n) x :=
  hf.post (g := (· ^ n)) (by fun_prop)

lemma inv {f : W → E → ℝ} (hf : Gaze s d f x) (hne : f s.base x ≠ 0) :
    Gaze s d (fun w y => (f w y)⁻¹) x :=
  hf.thenGo (smooth (f := Inv.inv)
    ((eventually_ne_nhds hne).mono fun _ hy => contDiffAt_id.inv hy))

lemma div {f g : W → E → ℝ} (hf : Gaze s d f x) (hg : Gaze s d g x)
    (hne : g s.base x ≠ 0) : Gaze s d (fun w y => f w y / g w y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

lemma apply {ι : Type} [Fintype ι] {f : W → E → ι → F}
    (hf : Gaze s d f x) (i : ι) : Gaze s d (fun w y => f w y i) x :=
  hf.map (.proj i)

/-- Promote an operation to more variables by precomposition. -/
lemma atop (hf : Gaze s d f x) {u : W → G → E} {z : G}
    (hu : Gaze s d u z) (hc : u s.base z = x) :
    Gaze s d (fun w y => f w (u w y)) z := by subst x; exact hu.thenGo hf

lemma deriv2 {p : E × F} {f : W → E × F → G}
    (hf : Gaze s d f p) (hd : d < s.n) :
    Gaze s (d+1) (fun w z => fderiv ℝ (fun b => f w (z.1, b)) z.2) p :=
  ((hf.deriv hd).map ((ContinuousLinearMap.compL ℝ F (E × F) G).flip (.inr ℝ E F))).congr
    (hf.ev_one.mono fun _ hz => fderiv_slice2 hz.differentiableAt_one)

lemma dt {p : E × ℝ} {f : W → E × ℝ → G}
    (hf : Gaze s d f p) (hd : d < s.n) :
    Gaze s (d+1) (fun w z => _root_.deriv (fun b => f w (z.1, b)) z.2) p :=
  (hf.deriv2 hd).clm_apply (const 1)

end Gaze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav
