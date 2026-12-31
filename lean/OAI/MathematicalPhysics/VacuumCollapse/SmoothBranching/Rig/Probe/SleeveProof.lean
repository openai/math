module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.CycDensity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Regular

/-!
# Surgery on the retraction

Implementation of `Sleeve.avoid` via the regular-design filter.
The density of high regularity lets us test rank at a *fixed* minimum
level, yet obtain disks restored through the high level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

noncomputable section

section

open Cyl Render Filter Set
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {α : ℝ} {p n j h : ℕ}

namespace Surgery
open Gauge

/-! ## A retraction patch -/

abbrev Inp (p n : ℕ) := Cell p (n + toll)
abbrev high {m n : ℕ} (le : m ≤ n) : Inp p n →L[ℝ] Inp p m :=
  Cyc.lower (Nat.add_le_add_right le toll)

/-- One retraction, working over a low-level open set at a whole
range of regularity levels. -/
structure Patch (α : ℝ) (p n h : ℕ) where
  hp : 0 < p
  le : n ≤ h
  proj : Tensor → Tensor
  fake : Tensor × Tensor → Tensor
  dom : Set (Inp p n)
  isOpen : IsOpen dom
  ok {m : ℕ} (hm : n ≤ m) (hh : m ≤ h) (x : Inp p m) (hx : high hm x ∈ dom) :
    Retracts α p 4 (m + toll) proj fake x.val

namespace Patch

variable (P : Patch α p n h)

def π (m : ℕ) (x : Inp p m) : Cell p m := Cyc.lift p m (P.proj x.val)

theorem high_refl (x : Inp p n) : high (le_refl n) x = x :=
  Cyc.val_injective (by simp [high])

section
variable (hj : n ≤ j) (hh : j ≤ h) {x : Inp p j} (hx : high hj x ∈ P.dom)
include hj hh hx

theorem val : (P.π j x).val = P.proj x.val :=
  ((P.ok hj hh x hx).through (by decide : 2 < _) (Nat.add_sub_cancel ..).ge).2.self_of_nhds

theorem cd : ContDiffAt ℝ 2 (P.π j) x :=
  ((P.ok hj hh x hx).through (by decide : 2 < _) (Nat.add_sub_cancel ..).ge).1

theorem reg : Render.Reg α p (P.π j x).val := by
  rw [P.val hj hh hx]
  exact (P.ok hj hh x hx).reg

end

theorem low {x : Inp p n} (hx : x ∈ P.dom) :
    Retracts α p 4 (n + toll) P.proj P.fake x.val :=
  P.ok le_rfl P.le x (by rwa [high_refl])

theorem low_val {x : Inp p n} (hx : x ∈ P.dom) : (P.π n x).val = P.proj x.val :=
  P.val le_rfl P.le (by rwa [high_refl])

theorem low_cd {x : Inp p n} (hx : x ∈ P.dom) : ContDiffAt ℝ 2 (P.π n) x :=
  P.cd le_rfl P.le (by rwa [high_refl])

abbrev Defect (p n : ℕ) := Cell p (n + toll - 2)

theorem probe {x : Inp p n} (hx : x ∈ P.dom)
    (fixed : (P.π n x).val = x.val)
    (F : Cell p n → ℝ) (hf : ContDiffAt ℝ 2 F (P.π n x))
    (hs : Stationary (F ∘ P.π n) x) : CanProbe α p n F x.val := by
  refine ⟨by simpa only [← fixed, Cyc.lift_val], x, rfl, P.π n, fixed, P.low_cd hx, hs, ?_⟩
  obtain ⟨hd, he⟩ := (P.low hx).fake_through (by decide : 2 < _) (Nat.add_sub_cancel ..).ge
  refine ⟨_, hd, ?_, ?_⟩
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he,
      P.isOpen.mem_nhds hx] with y e hy
    apply Cyc.val_injective
    refine e.trans ?_
    simpa using (P.low hy).fake_zero
  · filter_upwards [he, (continuous_fst.tendsto (x, (0 : Defect p n))).eventually
      (show ∀ᶠ y in 𝓝 x, y ∈ P.dom from P.isOpen.mem_nhds hx)] with z e hz
    intro h
    rw [e, P.low_val hz]
    exact (P.low hz).fake_eq (z.2.isCd.of_le bot_le) h

/-! ## Rank -/

variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- High-center submersion gives restored disk. -/
theorem disk (F : Fabric → A → Y)
    (x : Inp p n) (hx : x ∈ P.dom) (hi : x ∈ range (high (p := p) P.le)) (a : A)
    (hr : let f := fun z : Inp p n × A => F (P.π n z.1).val z.2
          ContDiffAt ℝ 2 f (x, a) ∧ Function.Surjective (fderiv ℝ f (x, a))) :
    Disc α p h F (P.π n x).val a := by
  let j := (high (p := p) P.le).prodMap (.id ℝ A)
  have dj : DenseRange j := by
    change DenseRange (Prod.map (high (p:=p) P.le) (@id A))
    exact (Cyc.denseRange_lower P.hp _).prodMap denseRange_id
  obtain ⟨z, rfl⟩ := hi
  obtain ⟨v, hv, hvc, he⟩ := Regular.disk_exact (hr.1.of_le (by decide)) hr.2 dj
  let path := fun y => z + (v y).1
  have init : path 0 = z := by simp [path, hv]
  have pc : ContDiffAt ℝ 1 path 0 := contDiffAt_const.add hvc.fst
  have tend : Tendsto (fun y => high P.le (path y)) (𝓝 0) (𝓝 (high P.le z)) :=
    init ▸ (high P.le).continuous.continuousAt.tendsto.comp pc.continuousAt.tendsto
  refine ⟨fun y => (P.π h (path y), a + (v y).2), ?_, by simp [hv], ?_, ?_⟩
  · dsimp only
    rw [init, P.val P.le le_rfl hx, P.low_val hx]
    simp [high]
  · refine (ContDiffAt.comp (g := P.π h) 0 ?_ pc).prodMk (contDiffAt_const.add hvc.snd)
    rw [init]
    exact (P.cd P.le le_rfl hx).of_le (by decide)
  · filter_upwards [he, tend (P.isOpen.mem_nhds hx)] with y e hy
    refine ⟨?_, P.reg P.le le_rfl hy⟩
    have vval : (P.π h (path y)).val = (P.π n (high P.le (path y))).val := by
      rw [P.val P.le le_rfl hy, P.low_val hy]
      simp [high]
    rw [vval]
    unfold path
    rw [map_add]
    exact e

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- A hit at the center gives a whole neighborhood admitting a disk
(for regular designs in that neighborhood with high lifts). -/
theorem local_disk [FiniteDimensional ℝ A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : E →L[ℝ] Inp p n} (hj : DenseRange j)
    (b : B) {e : E} (hx : j e ∈ P.dom)
    (fixed : (P.π n (j e)).val = (j e).val)
    {F : Fabric → X → A → Y} {t : X} {a : A}
    (hf : Active α p n F (j e).val t a) :
    ∃ V ∈ 𝓝 (t, a), ∀ᶠ z in Regular B E ⊓ 𝓝 (b, e), ∀ u ∈ V,
      j z.2 ∈ P.dom → j z.2 ∈ range (high (p := p) P.le) →
      Disc α p h (fun G => F G u.1) (P.π n (j z.2)).val u.2 := by
  rw [← nhdsSet_singleton]
  apply Regular.compact (P := fun _ (u : X × A) z =>
    j z ∈ P.dom → j z ∈ range (high (p := p) P.le) →
      Disc α p h (fun G => F G u.1) (P.π n (j z)).val u.2) isCompact_singleton
  rintro _ rfl
  let c : B × X × A → A := fun t => t.2.2
  let f (z : B × X × A) (v : Inp p n × A) :=
    F (P.π n v.1).val z.2.1 v.2
  have hc : ContDiffAt ℝ 2
      (fun z : Cell p n × X × A => F z.1.val z.2.1 z.2.2) (P.π n (j e), t, a) := by
    simpa only [← fixed, Cyc.lift_val] using hf.cd
  refine (Regular.rank (f := f) hj (c := c) contDiff_snd.snd ?_ ?_).mono ?_
  · let z := ((b, t, a), j e, a)
    have g : ContDiffAt ℝ 2 (fun v => P.π n v.2.1) z :=
      (P.low_cd hx).comp (f := fun v => v.2.1) z contDiffAt_snd.fst
    exact hc.comp z (g.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd.snd))
  · intro r g hv hs
    apply hf.test
    · simpa only [f, c, fixed] using hv
    · refine P.probe hx fixed _ ?_ hs
      exact r.contDiff.contDiffAt.comp _
        (hc.comp (f := fun G => (G, t, a)) _ (contDiffAt_id.prodMk contDiffAt_const))
  · intro z hr hx hi
    exact P.disk (fun G => F G z.1.2.1) _ hx hi _ hr

/-! ## Avoidance -/

theorem local_miss
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : E →L[ℝ] Inp p n} (hj : DenseRange j)
    (b : B) {e : E} (hx : j e ∈ P.dom)
    (fixed : (P.π n (j e)).val = (j e).val)
    {l : Filter Fabric} (ht : Thin α p n h (j e).val l) :
    ∃ T ∈ l, ∀ᶠ z in Regular B E ⊓ 𝓝 (b, e),
      j z.2 ∈ P.dom → j z.2 ∈ range (high (p := p) P.le) →
      P.proj (j z.2).val ∉ T := by
  rcases ht with rfl | ⟨X, A, Y, _, _, _, _, _, _, _, _, _, F, t, a, hf, hn⟩
  · exact ⟨∅, mem_bot, Eventually.of_forall fun _ _ _ => notMem_empty _⟩
  obtain ⟨V, hV, h⟩ := P.local_disk hj b hx fixed hf
  refine ⟨_, hn V hV, ?_⟩
  filter_upwards [h] with z hz
  rintro hx hi ⟨u, hu, no⟩
  exact no (P.low_val hx ▸ hz u hu hx hi)

theorem fixed (hj : n ≤ j) (hh : j ≤ h)
    {x : Inp p j} (hx : high hj x ∈ P.dom) (hv : Vac α x.val) :
    (P.π j x).val = x.val := by
  rw [P.val hj hh hx]
  exact (P.ok hj hh x hx).fixes hv

theorem local_avoid (hj : n ≤ j) (hh : j ≤ h)
    {b : B} {x : Inp p j} (hx : high hj x ∈ P.dom) (hv : Vac α x.val)
    {S : Set (B × Cell p j)}
    (ht : Thin α p n h x.val (map (fun z => z.2.val) (𝓝[S] (b, P.π j x)))) :
    ∀ᶠ z in Regular B (Inp p j) ⊓ 𝓝 (b, x), high hj z.2 ∈ P.dom ∧
      (z.2 ∈ range (high (p := p) hh) → (z.1, P.π j z.2) ∉ S) := by
  have ex (z : Inp p j) : (high hj z).val = z.val := Cyc.val_lower ..
  rw [← ex x] at ht
  obtain ⟨T, hT, miss⟩ := P.local_miss (Cyc.denseRange_lower P.hp _) b hx
    (by rw [P.low_val hx]; exact (P.low hx).fixes (by rwa [ex])) ht
  have nh : ∀ᶠ z in 𝓝 (b, P.π j x), z ∈ S → z.2.val ∈ T := by
    apply eventually_nhdsWithin_iff.mp
    exact hT
  have tn := (P.cd hj hh hx).continuousAt.tendsto.comp (continuous_snd.tendsto (b, x))
  have ed : ∀ᶠ z in 𝓝 (b, x), high hj z.2 ∈ P.dom :=
    ((high hj).continuous.comp continuous_snd).continuousAt (P.isOpen.mem_nhds hx)
  filter_upwards [ed.filter_mono inf_le_right, miss,
    ((continuousAt_fst.tendsto.prodMk_nhds tn).eventually nh).filter_mono inf_le_right]
    with z hx hz he
  refine ⟨hx, fun hi hS => hz hx ?_ ?_⟩
  · obtain ⟨w, hw⟩ := hi
    exact ⟨w, Cyc.val_injective (by rw [← hw]; simp [high])⟩
  · rw [ex, ← P.val hj hh hx]
    exact he hS

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem close {K : Set B} {b : B} {f : B → Cell p j} {x : Inp p j}
    (hf : ContinuousWithinAt f K b)
    (cx : ContinuousAt (P.π j) x) (eqn : P.π j x = f b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (b, x), z.1 ∈ K → dist (P.π j z.2) (f z.1) < ε := by
  apply (eventually_nhdsWithin_iff (s := Prod.fst ⁻¹' K)).mp
  have cf := hf.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ (continuousAt_fst (p := (b, x))).continuousWithinAt self_mem_nhdsWithin)
  exact (((cx.tendsto.comp (continuousAt_snd (p := (b, x))).continuousWithinAt).dist cf).eventually
    (gt_mem_nhds (by rwa [eqn, dist_self])))

abbrev forget : Inp p j →L[ℝ] Cell p j :=
  Cyc.lower (Nat.le_add_right _ _)

theorem avoid (hj : n ≤ j) (hh : j ≤ h)
    {K : Set B} (hk : IsCompact K)
    {g : B → Inp p j} (hc : ContinuousOn g K)
    (hg : ∀ b ∈ K, high hj (g b) ∈ P.dom ∧ Vac α (g b).val)
    {S : Set (B × Cell p j)}
    (ht : ∀ b ∈ K, Thin α p n h (g b).val
      (map (fun z => z.2.val) (𝓝[S] (b, forget (g b)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : B → Cell p j, ContinuousOn u K ∧ ∀ b ∈ K,
      Render.Reg α p (u b).val ∧ dist (u b) (forget (g b)) < ε ∧ (b, u b) ∉ S := by
  let Q b x := high hj x ∈ P.dom ∧
    (b ∈ K → dist (P.π j x) (forget (g b)) < ε) ∧
    (x ∈ range (high hh) → (b, P.π j x) ∉ S)
  have hQ b (hb : b ∈ K) : ∀ᶠ z in Regular B _ ⊓ 𝓝 (b, g b), Q z.1 z.2 := by
    obtain ⟨hx, hv⟩ := hg b hb
    have e : P.π j (g b) = forget (g b) := Cyc.val_injective (by
      simpa [forget] using P.fixed hj hh hx hv)
    have close := P.close (forget.continuous.comp_continuousOn hc b hb)
      (P.cd hj hh hx).continuousAt e hε
    filter_upwards [P.local_avoid hj hh hx hv (by rw [e]; exact ht b hb),
      close.filter_mono inf_le_right] with z a c using ⟨a.1, c, a.2⟩
  obtain ⟨u, cu, hu⟩ := Regular.perturb hk hc (j := high hh) (Cyc.denseRange_lower P.hp _) hQ
  refine ⟨P.π j ∘ high hh ∘ u, ?_, ?_⟩
  · intro b hb
    have tn := ((high hh).continuous.comp cu).continuousAt (x := b)
    exact ((P.cd hj hh (hu b hb).1).continuousAt.tendsto.comp tn.tendsto).mono_left
      nhdsWithin_le_nhds
  · intro b hb
    obtain ⟨mem, cl, no⟩ := hu b hb
    exact ⟨P.reg hj hh mem, cl hb, no ⟨_, rfl⟩⟩

end Patch

/-! ## Assembly -/

theorem make [RetractAPI] (ha : IsCut α) (hp : 0 < p)
    (hn : coreLevel ≤ n) (hh : n ≤ h)
    {K : Set (Inp p n)} (hk : IsCompact K)
    (hg : ∀ x ∈ K, Render.Reg α p x.val ∧ Damping.Damped (h + toll) x.val) :
    ∃ P : Patch α p n h, K ⊆ P.dom := by
  have hc : (cdGauge (n + toll)).Compact (Cyc.val '' K) :=
    compact_image hk (fun x _ => ⟨_, x.ball⟩) fun _ _ =>
      Cyc.tendsto_gauge_iff.mp continuousWithinAt_id
  obtain ⟨ε, hε, proj, fake, ok⟩ := RetractAPI.vac (d := 4) ha hp (by decide)
    (Nat.add_le_add_right hn toll) (Nat.add_le_add_right hh toll) hc
    (by rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).1)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).2)
  refine ⟨⟨hp, hh, proj, fake, Metric.thickening ε K, Metric.isOpen_thickening, ?_⟩,
    Metric.self_subset_thickening hε _⟩
  intro m h₁ h₂ x hx
  apply ok _ ⟨Nat.add_le_add_right h₁ toll, Nat.add_le_add_right h₂ toll⟩ _ x.echo x.isCd
  obtain ⟨y, hy, d⟩ := Metric.mem_thickening_iff.mp hx
  refine ⟨y.val, ⟨_, hy, rfl⟩, ?_⟩
  rw [dist_eq_norm] at d
  simpa [high] using! (high h₁ x - y).norm_le.mp d.le

end Surgery

open Surgery

public theorem makeSleeve [RetractAPI] : Sleeve where
  avoid := by
    intro α p n j h hp hn hj hh B _ _ _ K hk g hc hg S ht ε hε
    rcases K.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact ⟨0, continuousOn_const, by simp⟩
    obtain ⟨P, hP⟩ := make (hg b₀ hb₀).1.hα hp hn (hj.trans hh)
      (hk.image_of_continuousOn ((high hj).continuous.comp_continuousOn hc))
      (by rintro _ ⟨b, hb, rfl⟩; simpa [high] using hg b hb)
    exact P.avoid hj hh hk hc (fun b hb => ⟨hP ⟨_, hb, rfl⟩, (hg b hb).1.vac⟩) ht hε

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Probe.makeSleeve

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
