module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Transition
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IntGrad
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# Using surgery on placements

A panel tests whether a placement response, with a small sleeve of
allowed metric corrections, is suitable for surgery. We sew in the
rank criterion to get a joint tuning disk at a success, or a barrier
for degree. With no pin we need no extra ramp for this step.

Compare I, Xl.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig

open Cal Branching.Cyl SmoothBranching.Cyl _root_.Set _root_.Filter TopologicalSpace
open scoped Matrix.Norms.Elementwise Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-! ## Sleeve radius -/

private lemma ma_open [Damping.TransferAPI] {p j : ℕ} (hp : 0 < p) (hj : 2 ≤ j) (ν : ℝ) :
    IsOpen {c : Probe.Cell p j | Damping.Ma ν c.val} := by
  refine isOpen_iff_mem_nhds.mpr fun c hc => Ultra.eventually_iff_near.mpr fun d hd => ?_
  exact Damping.Ma.ev hc hp c.echo (.of_forall d.echo)
    fun x hx => (Cyc.tends hd.tendsto x hx).of_le (by exact_mod_cast hj)

private lemma ma_radius [Damping.TransferAPI] {p j : ℕ} (hp : 0 < p) (hj : 2 ≤ j)
    {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {g : X → Fabric} (hc : Tracks j K g)
    (hv : ∀ x ∈ K, (Cyc.lift p j (g x)).val = g x)
    {ν : ℝ} (hd : ∀ x ∈ K, Damping.Ma ν (g x)) :
    ∃ η > 0, ∀ x ∈ K, ∀ c, dist c (Cyc.lift p j (g x)) < η → Damping.Ma ν c.val := by
  have ht : ContinuousOn (fun x => Cyc.lift p j (g x)) K := by
    have h' : Tracks j K (fun x => (Cyc.lift p j (g x)).val) :=
      hc.congr fun _ hx => (hv _ hx).symm
    exact fun x hx => (Cyc.tendsto_iff hp).mpr (h' x hx)
  obtain ⟨η, hp', hs⟩ := (hk.image_of_continuousOn ht).exists_thickening_subset_open
    (ma_open hp hj ν) (by rintro _ ⟨x, hx, rfl⟩; simpa only [mem_ofPred, hv x hx] using hd x hx)
  exact ⟨η, hp', fun x hx _ h => hs (Metric.mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ hx, h⟩)⟩

/-! ## Single possible responses -/

/-- Summary we retain at every point in the sleeve. -/
structure Leaf (φ : Farm) (J : ℕ) (b r : ℝ) (k : Kit) (s : Shell) : Prop where
  period : s.p = k.period
  echo : Echo s.p s.g
  echo_f : Echo s.p s.f
  isCd : IsCd J s.g
  isCd_f : IsCd J s.f
  ma : Damping.Ma (1.0001 / φ.θ.S) s.g
  small : ∃ u v, Placement.Small (b ^ (0.001 : ℝ)) u ∧
    cdGauge J v (r ^ 4) ∧ s.g - k.g = u + v

structure StrongLeaf (φ : Farm) (J : ℕ) (W b r : ℝ) (k : Kit) (s : Shell)
    (H : Optic.Phases) : Prop extends Leaf φ J b r k s where
  power : Optic.Power J 1000000 W b r k s.g s.f H
  phases : Placement.Ends J b k H

structure WeakLeaf (φ : Farm) (J : ℕ) (W b r : ℝ) (k : Kit) (s : Shell) :
    Prop extends Leaf φ J b r k s where
  tests : Placement.WeakTests J W b r k s.g s.f
  clean : ∀ z, k.mask z = 1 → k.f z = k.g z → s.f z = s.g z

open Placement (Allows Placed)

private lemma leaf_of {φ : Farm} {J : ℕ} {b r : ℝ} {k : Kit} {G F h : Fabric}
    (hp : Placed φ.θ.S b k G F) (hc : IsCd J G) (hf : IsCd J F)
    (ha : Allows J r k h) (hm : Damping.Ma (1.0001 / φ.θ.S) (G + h)) :
    Leaf φ J b r k ⟨k.period, G + h, F + h⟩ :=
  ⟨rfl, fun x => congrArg₂ (· + ·) (hp.reg.echo x) (ha.1 x),
    fun x => congrArg₂ (· + ·) (hp.echo x) (ha.1 x),
    hc.add ha.2.isCd, hf.add ha.2.isCd, hm, G - k.g, h, hp.small, ha.2, add_sub_right_comm ..⟩

private lemma clean_of {k : Kit} {G F : Fabric} (hm : Placement.Masked k G F)
    (h : Fabric) (z) (hx : k.mask z = 1) (he : k.f z = k.g z) :
    (F + h) z = (G + h) z := by
  rw [Pi.add_apply, hm, hx, he, one_smul, add_sub_cancel, Pi.add_apply]

/-! ## Surgery criterion -/

open SmoothBranching.Hb (Tier Program)

structure Panel (X : Type) where
  K : Set X
  pin : X → ℝ
  p : ℕ
  rad : ℝ
  plus : ℝ
  tier : Tier
  P : X → Shell → Program → Prop

namespace Panel

variable {X : Type} [TopologicalSpace X] (d : Panel X)

structure Ready [SiteCore] (m : Brief) (a : KitFamily X)
    (Q : X → Shell → Prop) : Prop where
  compact : IsCompact d.K
  subset : d.K ⊆ a.K
  cont : ContinuousOn d.pin d.K
  pos : 0 < d.p
  period : ∀ x ∈ d.K, (a.d x).period = d.p
  rad : 0.193 ≤ d.rad
  plus : d.plus ∈ Ioc d.rad 0.202
  cap : ∀ x ∈ d.K, 1 < (a.d x).cap
  header : ∀ x ∈ d.K, ∀ s, Q x s → Header m.φ d.plus s
  assets : ∀ x ∈ d.K, ∀ s, Q x s →
    ∀ q, d.P x s q → Assets m d.tier ⟨s, q, default⟩

variable [SiteCore]

def Pass (m : Brief) (h I : ℕ) (Q : X → Shell → Prop) : Prop :=
  (∃ x ∈ d.K, ∃ s, Medal m h d.tier d.rad s ∧
    Q x s.shell ∧ IsCd I s.f ∧ d.P x s.shell s.program) ∨
  (∃ u : Bad X, u.Legal m.φ d.rad d.p m.order d.K d.pin d.P ∧
    ∀ t ∈ u.T, Q (u.σ t) (u.shell t))

variable {d} {m : Brief} {a : KitFamily X} {Q R : X → Shell → Prop}

lemma Ready.of_le (h : d.Ready m a Q) (hle : ∀ x s, R x s → Q x s) :
    d.Ready m a R :=
  { h with
    header := fun _ hx _ hr => h.header _ hx _ (hle _ _ hr)
    assets := fun _ hx _ hr => h.assets _ hx _ (hle _ _ hr) }

variable [HeaderWorld] [Damping.TransferAPI] [SiteBridge]
variable [MetrizableSpace X] [SecondCountableTopology X] [Nonempty X]
variable {J h I j : ℕ} {W b r : ℝ}

private lemma run (high : High m J) (surgery : Surgeon m h J)
    (hi : J ≤ I) (hj : j ∈ Icc I h)
    (hready : d.Ready m a Q) (hr : 0 < r)
    {G F : X → Fabric}
    (hp : Placement.Result (j + Probe.toll) m.θ.S b a G F)
    (hok : ∀ z ∈ a.K, ∀ f, Allows j r (a.d z) f →
      Damping.Ma (1.0001 / m.θ.S) (G z + f) →
      Q z ⟨(a.d z).period, G z + f, F z + f⟩) :
    d.Pass m h I Q := by
  have hj' := hi.trans hj.1
  have hj2 : 2 ≤ j := le_trans (by decide) (high.length.trans hj')
  let t (x : X) : Shell := ⟨d.p, G x, F x⟩
  have hreg : ∀ x ∈ d.K, Render.Reg (cutAll d.rad) d.p (G x) := by
    intro x hx
    rw [← hready.period x hx]
    exact (hp.placed _ (hready.subset hx)).reg.at_full (hready.cap _ hx) (cutAll_pos _)
  have hd : ∀ x ∈ d.K, Dwells m.φ d.rad (t x) := by
    intro x hx
    have hk := hready.subset hx
    have hg := hok _ hk 0 .zero
    rw [hready.period x hx, add_zero, add_zero] at hg
    have hh := hready.header x hx _ (hg (hp.placed _ hk).damped)
    exact .of_reg (hh.mono hready.rad hready.plus.1.le) (hreg _ hx)
  have ht := hp.actual.pull continuousOn_id hready.subset
  have hv : ∀ x ∈ d.K, (Cyc.lift d.p j (G x)).val = G x :=
    fun _ hx => Cyc.val_lift hready.pos (hreg _ hx).echo
      ((hp.of_le (Nat.le_add_right j _)).actual_cd (hready.subset hx))
  obtain ⟨η, hη, hma⟩ := ma_radius hready.pos hj2 hready.compact
    (ht.of_le (Nat.le_add_right _ _)) hv
    (fun _ hx => (hp.placed _ (hready.subset hx)).damped)
  let e : Patch X := ⟨d.K, d.pin, d.p, t, j, min η (r^4), d.rad⟩
  have he : ∀ x ∈ d.K, ∀ s, e.On x s → Q x s := by
    rintro x hx _ ⟨c, hc, -, rfl⟩
    change dist c (Cyc.lift d.p j (G x)) < min η (r^4) at hc
    have ha : Allows j r (a.d x) (c.val - G x) := by
      have hb := (lt_min_iff.mp hc).2
      rw [dist_eq_norm] at hb
      have hb' := (Cyc.norm_le _).mp hb.le
      rw [Cyc.val_sub, hv _ hx] at hb'
      refine ⟨?_, hb'⟩
      rw [hready.period x hx]
      exact fun z => congrArg₂ (· - ·) (c.echo z) ((hreg _ hx).echo z)
    have hg := hok _ (hready.subset hx) _ ha
    rw [hready.period x hx, add_sub_cancel] at hg
    exact hg (hma x hx c (lt_min_iff.mp hc).1)
  have hb : e.Basis m.φ h J :=
    ⟨hready.compact, hready.cont, hready.pos, ⟨hj', hj.2⟩, lt_min hη (pow_pos hr _),
     fun _ _ => rfl, ⟨hready.rad, hready.plus.1.le.trans hready.plus.2⟩,
     hd, ht, hp.fake.pull continuousOn_id hready.subset,
     d.plus, hready.plus,
     fun _ hx _ hs => hready.header _ hx _ (he _ hx _ hs)⟩
  rcases surgery e hb d.tier d.P (fun _ hx _ hs => hready.assets _ hx _ (he _ hx _ hs))
    with ⟨x, hx, s, hm, hs, hc, hp⟩ | ⟨u, hu, ht⟩
  · exact .inl ⟨x, hx, s, hm, he _ hx _ hs, hc.of_le (Nat.cast_le.mpr hj.1), hp⟩
  · exact .inr ⟨u, hu, fun _ hy => he _ (hu.maps hy) _ (ht _ hy)⟩

/-! ### The two modes -/

lemma weak (high : High m J) (surgery : Surgeon m h J) (hr : 0 < r)
    {k : ℕ} (hk : k ≤ h)
    (hready : d.Ready m a (fun x => WeakLeaf m.φ J W b r (a.d x)))
    (hp : Placement.HasWeak J k m.θ.S (· + Probe.toll) W b r a) :
    d.Pass m h J (fun x => WeakLeaf m.φ J W b r (a.d x)) := by
  obtain ⟨j, hj, G, F, hp⟩ := hp
  have hp' := hp.toResult.of_le (le_max_right _ _)
  have hp'' := hp.toResult.of_le (hj.1.trans (le_max_left _ _))
  refine run high surgery le_rfl ⟨hj.1, hj.2.trans hk⟩ hready hr hp' ?_
  intro z hz f ha hd
  exact ⟨leaf_of (hp.placed _ hz) (hp''.actual_cd hz) (hp''.fake_cd hz) (ha.of_le hj.1) hd,
    hp.tests _ hz _ ha, clean_of (hp.masked _ hz) _⟩

lemma strong (high : High m J) (surgery : Surgeon m h J) (hr : 0 < r)
    (hi : J ≤ I) {k : ℕ} (hk : k ≤ h)
    (hready : d.Ready m a (fun x s => ∃ H, StrongLeaf m.φ I W b r (a.d x) s H))
    (hp : Placement.HasStrong I 1000000 k m.θ.S (· + Probe.toll) W b r a) :
    ∃ H, Placement.TracksEnds I a H ∧
      d.Pass m h I (fun x s => StrongLeaf m.φ I W b r (a.d x) s (H x)) := by
  obtain ⟨j, hj, G, F, H, hp⟩ := hp
  have hp' := hp.toResult.of_le (le_max_right _ _)
  have hp'' := hp.toResult.of_le (hj.1.trans (le_max_left _ _))
  have hq : d.Ready m a (fun x s => StrongLeaf m.φ I W b r (a.d x) s (H x)) :=
    hready.of_le fun _ _ ht => ⟨_, ht⟩
  refine ⟨H, hp.tracksEnds, run high surgery hi ⟨hj.1, hj.2.trans hk⟩ hq hr hp' ?_⟩
  intro z hz f ha hd
  exact ⟨leaf_of (hp.placed _ hz) (hp''.actual_cd hz) (hp''.fake_cd hz) (ha.of_le hj.1) hd,
    hp.power _ hz _ ha, hp.ends _ hz⟩

end Panel

/-! ## Smallness at responses -/

open SmoothBranching.Ultra MeasureTheory

private lemma of_cd {J : ℕ} {f : Hy Fabric} {r : Hy ℝ}
    (hr : Near (𝓝 0) r) (hf : Ev (cdGauge J f r)) :
    TendsCOn J uf @f 0 X := by
  apply of_cdGauge_tendsto .zero
  intro ε hε
  filter_upwards [hf, hr.ev (ge_mem_nhds hε)] with i hc he
  rw [sub_zero]
  exact (cdGauge_valid J).mono hc he

private lemma fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y)^4 ≤ 16 * (x^4 + y^4) := by
  rcases le_total x y with h|h
  · refine (pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add_left h y) 4).trans ?_
    linarith only [pow_nonneg hx 4]
  · refine (pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add_right h x) 4).trans ?_
    linarith only [pow_nonneg hy 4]

private lemma intGrad_triangle {K : Set (V 4)} (hK : IsCompact K) (hX : K ⊆ X)
    {g h : Fabric} (hg : IsCd 1 g) (hh : IsCd 1 h) :
    intGrad K (g + h) ≤ 16 * (intGrad K g + intGrad K h) := by
  have hint {k : Fabric} (hk : IsCd 1 k) :
      IntegrableOn (fun x => ‖fderiv ℝ k x‖ ^ 4) K :=
    ContinuousOn.integrableOn_compact hK fun _ hx =>
      (((hk.contDiffAt (hX hx)).continuousAt_fderiv one_ne_zero).norm.pow _).continuousWithinAt
  unfold intGrad
  rw [← integral_add (hint hg) (hint hh), ← integral_const_mul]
  refine setIntegral_mono_on (hint (hg.add hh)) (((hint hg).add (hint hh)).const_mul 16)
    hK.measurableSet fun x hx => ?_
  rw [fderiv_add ((hg.contDiffAt (hX hx)).differentiableAt one_ne_zero)
    ((hh.contDiffAt (hX hx)).differentiableAt one_ne_zero)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans
    (fourth (norm_nonneg _) (norm_nonneg _))

private lemma via_small {g h : Hy Fabric} {g₀ : Fabric} {r : Hy ℝ}
    (hr : Near (𝓝 0) r)
    (hc : Ev (IsCd 1 g)) (hd : Ev (IsCd 1 h)) (hc₀ : IsCd 1 g₀)
    (hs : Ev (Placement.Small r (g - h))) (ht : TendsCOn 1 uf @h g₀ X) :
    TendsCOn 0 uf @g g₀ X ∧ W14 g g₀ := by
  constructor
  · have hdiff : TendsCOn 0 uf (fun _ => g - h) 0 X := by
      rw [← Nat.cast_zero]
      apply of_cd hr
      filter_upwards [hc, hd, hs] with i hc hd hs
      refine ⟨(hc.sub hd).of_le (by simp),
        (norm_nonneg _).trans (hs.point 0), fun _ => ?_⟩
      rw [cnorm_zero]
      exact hs.point _
    intro x hx
    simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add] using!
      (hdiff x hx).add ((ht x hx).of_le (by decide))
  intro K hK hw
  have hX := hw.trans wardRegion_subset
  obtain ⟨s, hcover⟩ := exists_shifts_intGrad (E := EAlg.Ten ℝ) (a := 1/128) (b := 1/5)
    hK (fun hx => hX hx rfl) (by norm_num) (by norm_num)
  have hw14 : W14 h g₀ := .of_tends fun x hx => ht x (wardRegion_subset hx)
  have hh := (hw14 K hK hw).tendsto
  have ht' := ((hr.tendsto.const_mul (s.card : ℝ)).add hh).const_mul 16
  rw [mul_zero, add_zero, mul_zero] at ht'
  refine squeeze_zero' (.of_forall (fun _ => integral_nonneg fun _ => by positivity)) ?_ ht'
  filter_upwards [hc, hd, hs] with i hc hd hs
  have d {f : Fabric} (hf : IsCd 1 f) (x) (hx : x ∈ K) := hf.contDiffAt (hX hx)
  rw [← intGrad_sub hK.measurableSet (d hc) (d hc₀), ← intGrad_sub hK.measurableSet (d hd) (d hc₀),
    ← sub_add_sub_cancel g h g₀]
  refine (intGrad_triangle hK hX (hc.sub hd) (hd.sub hc₀)).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num))
  refine (hcover (g - h) (fun _ hx => (hc.sub hd).contDiffAt hx)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => hs.grad j

lemma leaf_tends {φ : Farm} {J : ℕ} {b r : Hy ℝ} {k : Hy Kit} {s : Hy Shell}
    (hj : 1 ≤ J) (hb : Near (𝓝 0) b) (hr : Near (𝓝 0) r)
    (hp : Ev (Leaf φ J b r k s)) {g : Hy Fabric} {g₀ : Fabric}
    (he : Ev (k.g = g)) (hc : Ev (IsCd 1 g)) (hc₀ : IsCd 1 g₀)
    (ht : TendsCOn 1 uf @g g₀ X) :
    TendsCOn 0 uf (fun _ => s.g) g₀ X ∧ W14 s.g g₀ := by
  obtain ⟨u, hu⟩ := ev_exists.mp (hp.mono fun h => h.small)
  obtain ⟨v, hv⟩ := ev_exists.mp hu
  have hd : Ev (cdGauge 1 v (r ^ 4)) := hv.mono fun h => h.2.1.lower hj
  have hs : Near (𝓝 0) (b ^ (0.001 : ℝ)) := by
    have hpos : (0 : ℝ) < 0.001 := by norm_num
    have h := hb.tendsto.rpow_const (.inr hpos.le)
    rwa [Real.zero_rpow hpos.ne'] at h
  refine via_small (h := g + v) hs (hp.mono fun h => h.isCd.of_le (by exact_mod_cast hj)) ?_ hc₀ ?_ ?_
  · filter_upwards [hc, hd] with i hc hd
    exact hc.add (hd.isCd.of_le (by simp))
  · filter_upwards [hv, he] with i h e
    rw [← e, ← sub_sub, h.2.2, add_sub_cancel_right]
    exact h.1
  · have hr' := hr.tendsto.pow 4
    rw [zero_pow (by decide : 4 ≠ 0)] at hr'
    have htv := of_cd hr' hd
    rw [Nat.cast_one] at htv
    intro x hx
    simpa only [Pi.zero_apply, add_zero] using! (ht x hx).add (htv x hx)

/-! ## Lowering jet budgets in responses -/

lemma ends_lower {k : Kit} {H : Optic.Phases} {b : ℝ} {i j : ℕ}
    (h : Placement.Ends j b k H) (hle : i ≤ j) : Placement.Ends i b k H := by
  intro l hl
  have e := h l hl
  exact
    ⟨fun t n hn => (e.cd t n hn).of_le (Nat.cast_le.mpr (by omega)), e.zero,
     fun t n hn z hz => (jnorm_mono hle).trans (e.small t n hn z hz),
     fun n n' hn hn' h1 h2 z hz => (jnorm_mono hle).trans (e.corner n n' hn hn' h1 h2 z hz)⟩

lemma weak_tests_lower {k : Kit} {G F : Fabric} {W b r : ℝ} {i j : ℕ}
    (h : Placement.WeakTests j W b r k G F) (hle : i ≤ j) :
    Placement.WeakTests i W b r k G F where
  read :=
    ⟨fun l hl z hz => (jnorm_mono hle).trans (h.read.tiny l hl z hz),
     fun hc z hz => (jnorm_mono hle).trans (h.read.focus hc z hz)⟩
  lens :=
    { h.lens with
      away_metric := fun _ hz he => (jnorm_mono hle).trans (h.lens.away_metric _ hz he)
      away_ray := fun s e t hr ht hu => (jnorm_mono hle).trans (h.lens.away_ray s e t hr ht hu)
      kick_ray := fun _ _ _ _ _ _ _ _ ht =>
        let h' := h.lens.kick_ray _ _ _ _ _ _ _ _ ht
        ⟨h'.1, (jnorm_mono hle).trans h'.2⟩ }

/-! ## Accuracy in both coordinates -/

def Accurate (b : ℝ) (k : Kit) (s : Shell) : Prop :=
  (∀ z, dist (met s.g z) (met k.g z) ≤ b ^ (0.0001 : ℝ)) ∧
  (∀ z, rad (sp z) ≤ 0.14 → dist (s.i z) (gi k.g z) ≤ b ^ (0.0001 : ℝ))

lemma accurate : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ (φ : Farm) (J : ℕ) (r : ℝ)
    (k : Kit) (s : Shell), Leaf φ J b r k s → r ∈ Icc 0 b → Accurate b k s := by
  let f (x : EAlg.Ten ℝ × V 3) := pull (EAlg.mat x.1) (frame .i (tx 0 x.2))
  have hf : Continuous f :=
    (EAlg.mat.continuous.comp continuous_fst).pull
      ((contDiff_frame .i).continuous.comp
        ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_snd)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall 0 2).prod
    (isCompact_rad_le 0.14)).exists_bound_of_continuousOn hf.continuousOn
  have rate (a : ℝ) : ∀ᶠ b in 𝓝[>] (0 : ℝ), a * b ^ (0.001 : ℝ) ≤ b ^ (0.0001 : ℝ) := by
    have ht : Tendsto (fun b : ℝ => a * b ^ (0.0009 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [Real.zero_rpow (by norm_num : (0.0009 : ℝ) ≠ 0), mul_zero] using
        (hid.rpow_const (p := (0.0009 : ℝ))
          (.inr (by norm_num))).const_mul a
    filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds zero_lt_one)] with b hb he
    change 0 < b at hb
    rw [show (0.001 : ℝ) = 0.0009 + 0.0001 by norm_num, Real.rpow_add hb, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) he
  obtain ⟨D, hD⟩ := (isCompact_closedBall 0 2).exists_bound_of_continuousOn
    EAlg.mat.continuous.continuousOn
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    rate C, rate D] with b hb h1 h2 h3
  change 0 < b at hb
  intro φ J r k s hp hr
  let t := b ^ (0.001 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have bd (z) : ‖(s.g - k.g) z‖ ≤ 2 * t := by
    obtain ⟨u, v, hu, hv, huv⟩ := hp.small
    rw [huv, two_mul]
    have hr4 : r^4 ≤ t := by
      have : (b : ℝ)^4 ≤ t := by
        exact_mod_cast Real.rpow_le_rpow_of_exponent_ge hb h1 (by norm_num : (0.001:ℝ) ≤ 4)
      exact (pow_le_pow_left₀ hr.1 hr.2 _).trans this
    exact (norm_add_le _ _).trans
      (add_le_add (hu.point z) ((CdBall.eval hv z).trans hr4))
  have hm (z) : t⁻¹ • ((s.g - k.g) z) ∈ Metric.closedBall (0 : EAlg.Ten ℝ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht, mul_comm t]
    exact bd _
  constructor
  · intro z
    rw [dist_eq_norm, met, met, ← map_sub]
    have hz := hD _ (hm z)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht, mul_comm t] at hz
    exact hz.trans h3
  · intro z hz
    rw [dist_eq_norm]
    change ‖(back .i s.g - back .i k.g) z‖ ≤ _
    rw [← back_sub]
    have hx := hC (t⁻¹ • ((s.g - k.g) (place .i z)), sp z)
      ⟨hm _, hz⟩
    dsimp only [f] at hx
    rw [← frame_shift .i _ (z 0), ← tx_add, zero_add, add_zero, tx_sp,
      map_smul, smul_pull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht, mul_comm t] at hx
    exact hx.trans h2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
