module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# More score calculations: windows and phase decay

Calculations after translation of clock centers. Includes convergence of step and basic
scores in a weak geometry comparison assuming corrected sheets track in C¹. Transfer
of strict or pin rate conditions by applying decay criteria to these comparisons.

Also the distance ratio estimate around a moving marked angle: the ratio can fail to
be continuous at coincidence, but its max with the inverse derivative norm behaves
continuously.

Finally `decay_phase`, `decayAt_phase`: decay transferred to full projective phase
by a triangular estimate (`decay_triangle`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

namespace Geometry
open scoped RealArith

open Ultra
open Filter Set
open scoped ContDiff Topology FastInstances

/-! ## Helpers for hyper families -/

variable {α : Type*} {l : Filter α}

lemma ev_prod_iff [l.IsCountablyGenerated] {p : UIdx × α → Prop} :
    (∀ᶠ y in uf ×ˢ l, p y) ↔ ∀ x : Hy α, Near l x → Ev (p (inferInstance, x)) := by
  refine ⟨fun h x hx => (tendsto_id.prodMk hx.tendsto).eventually h, fun h => ?_⟩
  obtain ⟨s, hs, hp⟩ := exists_set_of_near (fun y => p (inferInstance, y)) h
  filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually (eventually_mem_set.2 hs)]
    with y h hy using h y.2 hy

lemma tends_prod_iff [l.IsCountablyGenerated] {β : Type*} {m : Filter β}
    {f : UIdx × α → β} :
    Tendsto f (uf ×ˢ l) m ↔ ∀ x : Hy α, Near l x → Near m (f (inferInstance, x)) :=
  ⟨fun h _ hx => h.comp (tendsto_id.prodMk hx.tendsto),
    fun h => tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
      ev_prod_iff.mpr fun x hx => (h x hx).tendsto hs⟩

lemma near_change {u v : Hy α} (hu : Near l u) (he : Ev (u = v)) : Near l v :=
  hu.tendsto.congr' he

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {f : UIdx → E → F} {f₀ : E → F} {x : E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.uf_near (hf : TendsCAt k uf f f₀ x)
    {y : Hy E} (hy : Near (𝓝 x) y) :
    Near (𝓝 (f₀ x)) (f inferInstance y) :=
  hf.tendsto_apply hy.tendsto

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.uf_congr {g : UIdx → E → F}
    (hf : TendsCAt k uf f f₀ x)
    (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (f inferInstance y = g inferInstance y)) :
    TendsCAt k uf g f₀ x :=
  hf.congr (ev_prod_iff.mpr h) EventuallyEq.rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.uf_linear (hf : TendsCAt 1 uf f f₀ x)
    {y z : Hy E} (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z) {ε : ℝ} (he : 0 < ε) :
    Ev (‖f inferInstance y - f inferInstance z - fderiv ℝ f₀ x (y-z)‖ ≤ ε * ‖y-z‖) := by
  obtain ⟨R, hR, h⟩ := hf.approximatesLinear he
  have hb := Metric.closedBall_mem_nhds x hR
  filter_upwards [h, hy.tendsto hb, hz.tendsto hb] with i h hy hz using h z hz y hy

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.uf_secant (hf : TendsCAt 1 uf f f₀ x)
    {y z : Hy E} (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z)
    {M : ℝ} (hm : ‖fderiv ℝ f₀ x‖ < M) :
    Ev (dist (f inferInstance y) (f inferInstance z) ≤ M * dist y z) := by
  filter_upwards [hf.uf_linear hy hz (sub_pos.mpr hm)] with i h
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := norm_sub_norm_le (f i y - f i z) (fderiv ℝ f₀ x (y-z))
  have h2 := (fderiv ℝ f₀ x).le_opNorm (y-z)
  rarith [h1, h2, h]

end

namespace Sheet
open SmoothBranching.Extensions
open Bichar

variable {k : ℕ∞ω} {τ : Hy ℝ} {h guide : Hy Sheet} {h₀ : Sheet}

lemma Tracks.of_le (ht : Tracks k h τ h₀) {j : ℕ∞ω} (hj : j ≤ k) : Tracks j h τ h₀ :=
  fun _ hx => (ht _ hx).of_le hj

lemma Tracks.at_sphere (ht : Tracks k h τ h₀) (s : ℝ) {x : V 3} (hx : rad x = 1) :
    TendsCAt k uf (fun _ v => h.state (v.1+τ, v.2)) h₀.state (s,x) :=
  ht _ hx

lemma Tracks.near (ht : Tracks k h τ h₀)
    {s₀ : ℝ} {x₀ : V 3} {s : Hy ℝ} {x : Hy (V 3)}
    (hx₀ : rad x₀ = 1) (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.state (s₀,x₀))) (h.state (s+τ,x)) :=
  (ht.at_sphere s₀ hx₀).uf_near (y := (s,x)) (hs.tendsto.prodMk_nhds hx.tendsto)

lemma Tracks.phase (ht : Tracks k h τ h₀) (s : ℝ) {x : V 3} (hx : rad x = 1) :
    TendsCAt k uf (fun _ v => h.phase (v.1+τ) v.2)
      (fun v => h₀.phase v.1 v.2) (s,x) :=
  (tendsCAt_snd.prodMk (ht.at_sphere s hx)).andThen (cd_toPhase hx _).tendsCAt

lemma Tracks.locates (ht : Tracks 1 h τ h₀) : Locates h τ h₀ := by
  intro s₀ s hs x hx
  exact ((tendsCAt_const hs.tendsto).prodMk tendsCAt_id).andThen (ht.at_sphere s₀ hx)

lemma Locates.unique {h₁ : Sheet} (hl : Locates guide τ h₀)
    (hl' : Locates guide τ h₁) (hc : h₀.Canonical) (hc' : h₁.Canonical) :
    h₀ = h₁ := by
  refine hc.ext hc' fun s x hx => ?_
  exact tendsto_nhds_unique
    ((hl s s tendsto_const_nhds x hx).tendsto_apply tendsto_const_nhds)
    ((hl' s s tendsto_const_nhds x hx).tendsto_apply tendsto_const_nhds)

lemma Locates.shift (hl : Locates guide τ h₀)
    {a₀ : ℝ} {a : Hy ℝ} (ha : Near (𝓝 a₀) a) :
    Locates guide (a+τ) (h₀.shift a₀) := by
  intro s₀ s hs x hx
  simp only [← add_assoc, shift_state]
  exact hl _ (s+a) (hs.tendsto.add ha.tendsto) x hx

lemma Tracks.shift (ht : Tracks k h τ h₀)
    {a₀ : ℝ} {a : Hy ℝ} (ha : Near (𝓝 a₀) a) :
    Tracks k h (a+τ) (h₀.shift a₀) := by
  rintro ⟨s,x⟩ hx
  change TendsCAt k uf (fun _ (v : ℝ × V 3) => h.state (v.1+(a+τ),v.2)) _ _
  simp only [← add_assoc]
  exact ((tendsCAt_fst.add (tendsCAt_const ha.tendsto)).prodMk tendsCAt_snd).andThen
    (x := (s,x))
    (ht.at_sphere (s+a₀) hx)

lemma Follows.shift {E : Type*} [TopologicalSpace E] {q : Hy (ℝ → E)} {q₀ : ℝ → E}
    (hq : Follows q τ q₀) {a₀ : ℝ} {a : Hy ℝ} (ha : Near (𝓝 a₀) a) :
    Follows q (a+τ) (fun s => q₀ (s+a₀)) := by
  intro s₀ s hs
  simp only [← add_assoc]
  exact hq _ (s+a) (hs.tendsto.add ha.tendsto)

lemma Follows.center {E : Type*} [TopologicalSpace E] {q : Hy (ℝ → E)} {q₀ : ℝ → E}
    (hq : Follows q τ q₀) : Near (𝓝 (q₀ 0)) (q τ) := by
  simpa only [zero_add] using hq 0 0 tendsto_const_nhds

/-! ## Correction basics -/

lemma corrected_phase (h : Sheet) (c : Corr) (s : ℝ) (x : V 3) :
    (h.corrected c).phase s x = normed (c.dress s (h.phase s x)) := rfl

lemma corrected_shift (h : Sheet) (c : Corr) (a : ℝ) :
    (h.corrected c).shift a = (h.shift a).corrected (c.shift a) := by
  apply Sheet.ext
  funext ⟨s,x⟩
  change (h.r (s+a) x, (normed (c.dress (s+a) (h.phase _ x))).2) =
    (h.r (s+a) x, (normed ((c.shift a).dress s (h.phase (s+a) x))).2)
  simp only [Corr.dress, Corr.shift, Bichar.shift, tx_translate]

lemma Canonical.corrected {H : Sheet} (hc : H.Canonical) (c : Corr) :
    (H.corrected c).Canonical := by
  intro s x
  simp only [Sheet.corrected, r, hc.phase, hc s x]

variable {g : Hy Met} {c : Hy Corr} {g₀ : Met} {U : Set (V 4)}

lemma Window.through (hw : Window g c τ g₀ h₀ U)
    (s : ℝ) (x : V 3) (t : ℝ) :
    Through g₀ U s (h₀.phase s x) t := by
  refine ⟨hw.valid.lives .., fun u _ => ?_⟩
  change tx u (pRay g₀ s _ u).1 ∈ U
  rw [hw.valid.invariant]
  exact hw.inside _ _ (h₀.rad_step ..)

/-- Comparison in one window of a raw varying sheet with a valid model. -/
structure TracksWindow (g : Hy Met) (c : Hy Corr) (h : Hy Sheet) (τ : Hy ℝ)
    (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) : Prop extends Window g c τ g₀ h₀ U where
  raw : Ev (h.Raw g)
  tracks : Tracks 1 (h.corrected c) τ h₀

namespace TracksWindow
variable (hw : TracksWindow g c h τ g₀ h₀ U)
include hw

lemma near_pt {s₀ : ℝ} {x₀ : V 3} (hx₀ : rad x₀ = 1)
    {s : Hy ℝ} {x : Hy (V 3)} (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.pt s₀ x₀)) ((h.shift τ).pt s x) := by
  have hp := (hw.tracks.phase s₀ hx₀).tendsto_apply (hs.tendsto.prodMk_nhds hx.tendsto)
  exact (txCLE 3).continuous.continuousAt.tendsto.comp
    (hs.tendsto.prodMk_nhds hp.fst_nhds)

lemma fiber {s₀ : ℝ} {x₀ : V 3} (hx₀ : rad x₀ = 1)
    {s : Hy ℝ} {x : Hy (V 3)} (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Ev ((c.shift τ).Fiber ((h.shift τ).pt s x)) := by
  have hreg := ev_prod_iff.mp
    (hw.weak.corr.eventually_regular _ (hw.inside s₀ x₀ hx₀))
    ((h.shift τ).pt s x) (hw.near_pt hx₀ hs hx)
  exact hreg.mono fun hr => hr.self_of_nhds.1

lemma near_p {s₀ : ℝ} {x₀ : V 3} (hx₀ : rad x₀ = 1)
    {s : Hy ℝ} {x : Hy (V 3)} (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.p s₀ x₀)) (h.p (s+τ) x) := by
  have hu : Ev (rad (h.p (s+τ) x) = 1) := hw.raw.mono fun h => h.unit ..
  obtain ⟨p, hp, hn⟩ := near_angle hu
  let q : Hy (V 3) := (c.shift τ).fwd ((h.shift τ).pt s x) (h.p (s+τ) x)
  have hp0 : p ≠ 0 := rad_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have hq : Near (𝓝 p) q :=
    tends_prod_iff.mp (hw.weak.corr.value _ (hw.inside s₀ x₀ hx₀) p hp0)
      ((h.shift τ).pt s x, h.p (s+τ) x)
      ((hw.near_pt hx₀ hs hx).tendsto.prodMk_nhds hn.tendsto)
  have hr : Near (𝓝 (1 : ℝ)) (rad q) := by
    rw [← hp]
    exact continuous_rad.continuousAt.tendsto.comp hq.tendsto
  have hz : Near (𝓝 p) ((rad q)⁻¹ • q) := by
    have hz := (hr.tendsto.inv₀ one_ne_zero).smul hq.tendsto
    rw [inv_one, one_smul] at hz
    exact hz
  have hz' : Near (𝓝 (h₀.p s₀ x₀)) (((h.corrected c).shift τ).p s x) :=
    (hw.tracks.near hx₀ hs hx).tendsto.snd_nhds
  simp only [corrected_shift] at hz'
  have he : p = h₀.p s₀ x₀ := tendsto_nhds_unique hz.tendsto hz'.tendsto
  rwa [← he]

lemma near_state {s₀ : ℝ} {x₀ : V 3} (hx₀ : rad x₀ = 1)
    {s : Hy ℝ} {x : Hy (V 3)} (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.state (s₀,x₀))) (h.state (s+τ,x)) :=
  (hw.tracks.near hx₀ hs hx).tendsto.fst_nhds.prodMk_nhds (hw.near_p hx₀ hs hx).tendsto

end TracksWindow

lemma Reg.off {H : Sheet} (hr : H.Reg k) (hc : H.Canonical)
    (s : ℝ) {x : V 3} (hx : x ≠ 0) : ContDiffAt ℝ k H.state (s,x) := by
  have he : H.state = H.state ∘ fun v => (v.1, angle v.2) :=
    funext fun v => (hc v.1 v.2).symm
  rw [he]
  have ha : ContDiffAt ℝ k (fun v => angle v.2) (s,x) :=
    (contDiffAt_angle hx).comp (s,x) (g := angle) (f := Prod.snd) contDiffAt_snd
  exact (hr s (rad_angle x)).comp (s,x) (contDiffAt_fst.prodMk ha)

namespace TracksWindow
variable (hw : TracksWindow g c h τ g₀ h₀ U)
include hw

lemma ordinary : Tracks 0 h τ h₀ := by
  rintro ⟨s,x⟩ hx
  change rad x = 1 at hx
  have hn : x ≠ 0 := rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)
  have he : ∀ᶠ v in 𝓝 (s,x), v.2 ≠ 0 :=
    continuousAt_snd (compl_singleton_mem_nhds hn)
  apply TendsCAt.zero
  · exact tends_prod_iff.mpr fun _ hy => hw.near_state hx hy.tendsto.fst_nhds hy.tendsto.snd_nhds
  · apply ev_prod_iff.mpr
    intro y hy
    filter_upwards [hw.raw, hy.ev he] with i hv hne
    exact ((hv.reg.shift τ).off (hv.canonical.shift τ) _ hne).continuousAt
  · exact he.mono fun _ hn => (hw.valid.reg.off hw.valid.canonical _ hn).continuousAt

variable [RayAPI]

lemma matches_m : Matches (h.m g) τ (h₀.m g₀) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  have hp := (hw.ordinary.phase s₀ hx₀).uf_near (y := (s,x))
    (hs.tendsto.prodMk_nhds hx.tendsto)
  have hf := (hw.weak.flow _ (hw.through s₀ x₀ t₀)).uf_near
    (y := (s,h.phase (s+τ) x,t))
    (hs.tendsto.prodMk_nhds (hp.tendsto.prodMk_nhds ht.tendsto))
  have hn := (rad_pos_iff.mpr (RayAPI.end_ne (hw.valid.lives s₀ x₀ t₀))).ne'
  have hq : Near (𝓝 (h₀.m g₀ s₀ x₀ t₀)) ((h.shift τ).m (Bichar.shift τ g) s x t) :=
    (continuous_rad.continuousAt.tendsto.comp hp.tendsto.snd_nhds).div
      (continuous_rad.continuousAt.tendsto.comp hf.tendsto.snd_nhds) hn
  exact near_change hq (hw.raw.mono fun hv => hv.shift_m ..)

lemma matches_inv_m : Matches (h.m g)⁻¹ τ (h₀.m g₀)⁻¹ := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  exact (hw.matches_m hx₀ hs hx hx' ht).tendsto.inv₀ (hw.valid.raw.m_pos ..).ne'

lemma step (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    TendsCAt 1 uf (fun _ v => h.step g (v.1+τ) v.2.1 (v.2.2+τ))
      (tri (h₀.step g₀)) (s,x,t) := by
  have hp : TendsCAt 1 uf (fun _ v => (h.corrected c).phase (v.1+τ) v.2.1)
      (fun v => h₀.phase v.1 v.2.1) (s,x,t) :=
    (tendsCAt_fst.prodMk tendsCAt_snd.fst).andThen (x := (s,x,t)) (hw.tracks.phase s hx)
  have hf := (tendsCAt_fst.prodMk (hp.prodMk tendsCAt_snd.snd)).andThen
    (hw.weak.proj _ (hw.through s x t))
  have hn : (pRay g₀ s (h₀.phase s x) t).1 ≠ 0 := by
    rw [hw.valid.invariant]
    exact hw.valid.phase_ne _ _
  have ha := hf.fst.andThen (contDiffAt_angle hn).tendsCAt
  apply ha.uf_congr
  intro v hv
  filter_upwards [hw.raw, hw.fiber hx hv.tendsto.fst_nhds hv.tendsto.snd_nhds.fst_nhds]
    with i hr hc
  change angle (pcRay (Bichar.shift τ g) (c.shift τ) v.1
    (((h.corrected c).shift τ).phase v.1 v.2.1) v.2.2).1 = _
  rw [corrected_shift, corrected_phase, RayAPI.base_pc ((hr.shift τ).lives ..) hc]
  exact hr.shift_step ..

end TracksWindow

/-- The C¹ comparison of the dynamics alone. -/
structure StepTracks (g : Hy Met) (h : Hy Sheet) (τ : Hy ℝ)
    (g₀ : Met) (h₀ : Sheet) : Prop where
  raw : Ev (h.Raw g)
  raw₀ : h₀.Raw g₀
  step (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    TendsCAt 1 uf (fun _ v => h.step g (v.1+τ) v.2.1 (v.2.2+τ))
      (tri (h₀.step g₀)) (s,x,t)

lemma TracksWindow.stepTracks [RayAPI] (hw : TracksWindow g c h τ g₀ h₀ U) :
    StepTracks g h τ g₀ h₀ :=
  ⟨hw.raw, hw.valid.raw, hw.step⟩

lemma Raw.stepTracks [RayAPI] (hv : h₀.Raw g₀) : StepTracks g₀ h₀ 0 g₀ h₀ where
  raw := ev_const.mpr hv
  raw₀ := hv
  step s _ hx t := by
    simp only [add_zero]
    exact (hv.cd_step s hx t).tendsCAt

namespace StepTracks
variable (ht : StepTracks g h τ g₀ h₀)
include ht

variable {s₀ t₀ : ℝ} {x₀ : V 3} {s t : Hy ℝ} {x : Hy (V 3)}

lemma slice (hx₀ : rad x₀ = 1) (hs : Near (𝓝 s₀) s) (he : Near (𝓝 t₀) t) :
    TendsCAt 1 uf (fun _ y => h.step g (s+τ) y (t+τ))
      (fun y => h₀.step g₀ s₀ y t₀) x₀ :=
  ((tendsCAt_const hs.tendsto).prodMk (tendsCAt_id.prodMk
    (tendsCAt_const he.tendsto))).andThen (ht.step s₀ hx₀ t₀)

lemma near_step (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) (he : Near (𝓝 t₀) t) :
    Near (𝓝 (h₀.step g₀ s₀ x₀ t₀)) (h.step g (s+τ) x (t+τ)) :=
  (ht.slice hx₀ hs he).uf_near hx

lemma near_jac (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) (he : Near (𝓝 t₀) t) :
    Near (𝓝 (h₀.jac g₀ s₀ x₀ t₀)) (h.jac g (s+τ) x (t+τ)) :=
  ((ht.slice hx₀ hs he).fderiv_right (m := 0) (zero_add _).le).uf_near hx

lemma matches_b : Matches (h.b g) τ (h₀.b g₀) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' he
  exact (ht.near_jac hx₀ hs hx he).tendsto.norm

lemma matches_a : Matches (h.a g) τ (h₀.a g₀) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' he
  exact (ht.near_jac (h₀.rad_step ..) he (ht.near_step hx₀ hs hx he) hs).tendsto.norm

lemma ev_secant {y : Hy (V 3)} (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y)
    (he : Near (𝓝 t₀) t) {B : ℝ} (hb : h₀.b g₀ s₀ x₀ t₀ < B) :
    Ev (dist (h.step g (s+τ) x (t+τ)) (h.step g (s+τ) y (t+τ)) ≤ B * dist x y) :=
  (ht.slice hx₀ hs he).uf_secant hx hy hb

end StepTracks

/-! ## Weight ratio -/

/-- Two-point weight ratio, upper enveloped with inverse norm. -/
def pairA (h : Sheet) (g : Met) (s : ℝ) (x y : V 3) (t : ℝ) : ℝ :=
  max (h.a g s x t) (dist x y / dist (h.step g s x t) (h.step g s y t))

lemma pairA_self (h : Sheet) (g : Met) (s : ℝ) (x : V 3) (t : ℝ) :
    h.pairA g s x x t = h.a g s x t := by
  rw [pairA, dist_self, zero_div, max_eq_left (h.a_nonneg ..)]

lemma Orbit.pairA_eq {H : Sheet} {G : Met} {q : ℝ → V 3}
    (hq : H.Orbit G q) (s : ℝ) (x : V 3) (t : ℝ) :
    (H.a G ⊔ H.wRatio G q) s x t = H.pairA G s x (q s) t := by
  rw [pairA, hq.step]
  rfl

lemma Raw.pairA_period [RayAPI] (hv : h₀.Raw g₀) {P : ℝ} (hp : h₀.Periodic g₀ P)
    (s : ℝ) (x y : V 3) (t : ℝ) :
    h₀.pairA g₀ (s+P) x y (t+P) = h₀.pairA g₀ s x y t := by
  simp only [pairA, hv.a_period hp, hv.step_period hp]

variable {q : Hy (ℝ → V 3)} {q₀ : ℝ → V 3}

lemma near_maxDiv {a b d : Hy ℝ} {a₀ b₀ d₀ : ℝ}
    (ha : Near (𝓝 a₀) a) (hb : Near (𝓝 b₀) b) (hd : Near (𝓝 d₀) d)
    (ha₀ : 0 ≤ a₀) (hd' : Ev (0 ≤ d))
    (hz : d₀ = 0 → ∀ B : ℝ, a₀ < B → Ev (b ≤ B*d)) :
    Near (𝓝 (max a₀ (b₀/d₀))) (max a (b/d)) := by
  by_cases hz' : d₀ = 0
  · rw [hz', div_zero, max_eq_left ha₀]
    apply tendsto_order.2
    refine ⟨fun B h => ?_, fun B h => ?_⟩
    · filter_upwards [ha.ev (lt_mem_nhds h)] with i h using lt_max_of_lt_left h
    · obtain ⟨C, hc, hc'⟩ := exists_between h
      filter_upwards [ha.ev (gt_mem_nhds h), hz hz' C hc, hd'] with i ha hz hd
      refine max_lt ha (lt_of_le_of_lt ?_ hc')
      rcases hd.eq_or_lt with hd | hd
      · rw [← hd, div_zero]; exact (ha₀.trans hc.le)
      exact (div_le_iff₀ hd).mpr hz
  exact ha.tendsto.max (hb.tendsto.div hd.tendsto hz')

lemma StepTracks.near_pairA [RayAPI] (ht : StepTracks g h τ g₀ h₀)
    {s₀ t₀ : ℝ} {x₀ y₀ : V 3} {s t : Hy ℝ} {x y : Hy (V 3)}
    (hx₀ : rad x₀ = 1) (hy₀ : rad y₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 y₀) y)
    (he : Near (𝓝 t₀) t) (hx' : Ev (rad x = 1)) (hy' : Ev (rad y = 1)) :
    Near (𝓝 (h₀.pairA g₀ s₀ x₀ y₀ t₀)) (h.pairA g (s+τ) x y (t+τ)) := by
  have hpx := ht.near_step hx₀ hs hx he
  have hpy := ht.near_step hy₀ hs hy he
  apply near_maxDiv (ht.matches_a hx₀ hs hx hx' he)
    (hx.tendsto.dist hy.tendsto) (hpx.tendsto.dist hpy.tendsto)
    (h₀.a_nonneg ..) (Ev.of_forall dist_nonneg)
  intro hz B hb
  rw [← dist_eq_zero.mp hz] at hpy
  filter_upwards [ht.raw, hx', hy', ht.ev_secant (h₀.rad_step ..) he hpx hpy hs hb]
    with i hr hx hy h
  rw [hr.step_inv _ hx, hr.step_inv _ hy] at h
  exact h

lemma StepTracks.matches_weight [RayAPI] (ht : StepTracks g h τ g₀ h₀)
    (hq : Ev (h.Orbit g q)) (hq₀ : h₀.Orbit g₀ q₀) (hf : Follows q τ q₀) :
    Matches (h.a g ⊔ h.wRatio g q) τ (h₀.a g₀ ⊔ h₀.wRatio g₀ q₀) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' he
  rw [hq₀.pairA_eq]
  apply near_change (ht.near_pairA hx₀ (hq₀.rad _) hs hx (hf _ _ hs) he hx'
    (hq.mono fun h => h.rad _))
  exact hq.mono fun h => (h.pairA_eq ..).symm

namespace Raw
variable [RayAPI] (hv : h₀.Raw g₀) {P : ℝ} (hp : h₀.Periodic g₀ P)
include hv hp

lemma short_pairA (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s x y t, rad x = 1 → rad y = 1 → |t-s| ≤ L →
      h₀.pairA g₀ s x y t ≤ M := by
  let Q := fun M => ∀ s x y t, rad x = 1 → rad y = 1 → |t-s| ≤ L →
    h₀.pairA g₀ s x y t ≤ M
  suffices he : ∀ᶠ M in atTop, Q M from ((eventually_gt_atTop 0).and he).exists
  apply eventually_iff_near.mpr
  intro M hM
  refine ev_forall.mpr fun s => ev_forall.mpr fun x => ev_forall.mpr fun y =>
    ev_forall.mpr fun t => ev_imp.mpr fun hx' => ev_imp.mpr fun hy' => ev_imp.mpr fun hl => ?_
  obtain ⟨x₀, hx₀, hx⟩ := near_angle hx'
  obtain ⟨y₀, hy₀, hy⟩ := near_angle hy'
  obtain ⟨s₀, n, hs⟩ := recenter hp.pos s
  have hd : Ev (t-s ∈ Icc (-L) L) := hl.mono fun h => abs_le.mp h
  obtain ⟨d, _, hd⟩ := near_of_isCompact isCompact_Icc hd
  have ht : Near (𝓝 (d+s₀)) (t+n•P) := by
    have ha : Near (𝓝 (d+s₀)) (t-s+(s+n•P)) := hd.tendsto.add hs.tendsto
    simpa only [← add_assoc, sub_add_cancel] using ha
  have ha := hv.stepTracks.near_pairA hx₀ hy₀ hs hx hy ht hx' hy'
  simp only [add_zero] at ha
  obtain ⟨C, hc⟩ := exists_gt (h₀.pairA g₀ s₀ x₀ y₀ (d+s₀))
  filter_upwards [ha.ev (ge_mem_nhds hc), near_atTop.mp hM C] with i h hc
  have he := joint_zsmul (F := fun s t => h₀.pairA g₀ s x y t)
    (P := P) (fun s t => hv.pairA_period hp s x y t) n s t
  rw [← he]
  exact h.trans hc

lemma tame_wRatio (hq : h₀.Orbit g₀ q₀) : h₀.Tame g₀ (h₀.wRatio g₀ q₀) := by
  refine ⟨hv.factor_wRatio hq, fun L => ?_⟩
  obtain ⟨M, _, hm⟩ := hv.short_pairA hp L
  refine ⟨M, fun s x t hx hl => ?_⟩
  apply le_trans _ (hm s x _ t hx (hq.rad s) hl)
  rw [← hq.pairA_eq]
  exact le_sup_right

lemma steady_weight (hq : h₀.Orbit g₀ q₀) (hqp : Function.Periodic q₀ P) :
    Steady P (h₀.a g₀ ⊔ h₀.wRatio g₀ q₀) := by
  refine ⟨fun s x t => ?_, hv.stepTracks.matches_weight (ev_const.mpr hq) hq ?_⟩
  · simp only [hq.pairA_eq, hqp s, hv.pairA_period hp]
  intro s₀ s hs
  simp only [add_zero]
  exact (hq.cd hv).continuous.continuousAt.tendsto.comp hs.tendsto

end Raw

/-! ## Transfer of rates -/

lemma ev_nat_le {p : Hy (ℕ → Prop)} {n : ℕ} (h : ∀ i ≤ n, Ev (p i)) :
    Ev (∀ i ≤ n, p i) :=
  (eventually_all_finite (p := fun i w => @p w i) (finite_Iic n)).mpr h

variable {σ : ℝ} {j : ℕ}

lemma ev_strict [RayAPI] (hσ : |σ| = 1)
    (w : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, TracksWindow g c h τ g₀ h₀ U ∧ h₀.Strict g₀ σ j) :
    Ev (h.Strict g σ j) := by
  obtain ⟨_, _, _, hw, _⟩ := w 0
  unfold Strict
  apply ev_nat_le
  intro i hi
  apply ev_decay (h' := h) (g' := g) hσ
    (hw.raw.mono fun hr => hr.factor_m.mul (hr.factor_a.pow i))
  intro τ
  obtain ⟨_, _, _, hw, hs⟩ := w τ
  exact ⟨_, hw.matches_m.mul (hw.stepTracks.matches_a.pow i), hs i hi⟩

lemma Decay.mul_sup {p f k : Score} (hf : Decay σ (p*f)) (hk : Decay σ (p*k))
    (hn : ∀ s x t, rad x = 1 → 0 ≤ p s x t) :
    Decay σ (p * (f ⊔ k)) :=
  (hf.sup hk).mono fun s x t hx => (mul_max_of_nonneg _ _ (hn s x t hx)).le

lemma PinRates.decay_weight [RayAPI] (hp : h₀.PinRates g₀ σ j q₀)
    (hv : h₀.Raw g₀) (hj : 1 ≤ j) :
    Decay σ (h₀.m g₀ * (h₀.a g₀ ⊔ h₀.wRatio g₀ q₀)) := by
  apply Decay.mul_sup _ hp.weight hv.factor_m.nonneg
  simpa only [pow_one] using hp.positive 1 (by decide) hj

lemma PinRates.decay_weightInv [RayAPI] (hp : h₀.PinRates g₀ σ j q₀)
    (hv : h₀.Raw g₀) (hj : 2 ≤ j) :
    Decay σ (h₀.m g₀ * h₀.a g₀ * (h₀.a g₀ ⊔ h₀.wRatio g₀ q₀)) := by
  apply Decay.mul_sup _ hp.weightInv (hv.factor_m.mul hv.factor_a).nonneg
  rw [mul_assoc, ← pow_two]
  exact hp.positive 2 (by decide) hj

lemma ev_pinRates [RayAPI] (hσ : |σ| = 1) (hj : 2 ≤ j) (hq : Ev (h.Orbit g q))
    (w : ∀ τ : Hy ℝ, ∃ g₀ h₀ U q₀,
      TracksWindow g c h τ g₀ h₀ U ∧ h₀.PinRates g₀ σ j q₀ ∧ Follows q τ q₀) :
    Ev (h.PinRates g σ j q) := by
  have hr : Ev (h.Raw g) := by
    obtain ⟨_, _, _, _, hw, _⟩ := w 0
    exact hw.raw
  have hf : Ev (h.Factor g (h.a g ⊔ h.wRatio g q)) := by
    filter_upwards [hr, hq] with i hr hq using hr.factor_a.sup (hr.factor_wRatio hq)
  have pos : Ev (∀ i ≤ j, 0 < i → Decay σ (h.m g * h.a g ^ i)) := by
    refine ev_nat_le fun i hi => ev_imp.mpr fun hi' => ?_
    apply ev_decay (h' := h) (g' := g) hσ
      (hr.mono fun hr => hr.factor_m.mul (hr.factor_a.pow i))
    intro τ
    obtain ⟨_, _, _, _, hw, hp, _⟩ := w τ
    exact ⟨_, hw.matches_m.mul (hw.stepTracks.matches_a.pow i),
      hp.positive i (ev_const.mp hi') hi⟩
  have d : Ev (Decay σ (h.m g * (h.a g ⊔ h.wRatio g q))) := by
    apply ev_decay (h' := h) (g' := g) hσ
      ((hr.and hf).mono fun h => h.1.factor_m.mul h.2)
    intro τ
    obtain ⟨_, _, _, _, hw, hp, hf⟩ := w τ
    exact ⟨_, hw.matches_m.mul (hw.stepTracks.matches_weight hq hp.orbit hf),
      hp.decay_weight hw.valid.raw (by omega)⟩
  have d' : Ev (Decay σ (h.m g * h.a g * (h.a g ⊔ h.wRatio g q))) := by
    apply ev_decay (h' := h) (g' := g) hσ
      ((hr.and hf).mono fun h => (h.1.factor_m.mul h.1.factor_a).mul h.2)
    intro τ
    obtain ⟨_, _, _, _, hw, hp, hf⟩ := w τ
    exact ⟨_, (hw.matches_m.mul hw.stepTracks.matches_a).mul
      (hw.stepTracks.matches_weight hq hp.orbit hf), hp.decay_weightInv hw.valid.raw hj⟩
  filter_upwards [hr, hq, pos, d, d'] with i hr hq pos d d'
  refine ⟨hq, fun n hn hn' => pos n hn' hn, d.mono ?_, d'.mono ?_⟩
  · exact fun s x t _ => mul_le_mul_of_nonneg_left le_sup_right (hr.m_pos s x t).le
  exact fun s x t hx => mul_le_mul_of_nonneg_left le_sup_right
    ((hr.factor_m.mul hr.factor_a).nonneg s x t hx)

end Sheet

namespace Sheet
open Bichar

/-! ## Triangle estimate -/

variable {g : Met} {h : Sheet} {σ : ℝ}

/-- If splitting costs a decaying factor on either term, short-block bounds imply decay.
This occurs for operator norms of products of triangular matrices. -/
lemma decay_triangle {p f k : Score} (hσ : |σ| = 1)
    (hs : ShortBound p) (hn : ∀ s x t, rad x = 1 → 0 ≤ p s x t)
    (hf : Decay σ f) (hk : Decay σ k)
    (ht : ∀ s x t, rad x = 1 → ∀ u,
      p s x t ≤ p s x u * f u (h.step g s x u) t + k s x u * p u (h.step g s x u) t) :
    Decay σ p := by
  obtain ⟨L, hL, hl⟩ := (hf.sup hk).pos (by rarith : (0 : ℝ) < 1/4)
  obtain ⟨M, hM, hm⟩ := hs.pos (2*L)
  have splitMid {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
      (hl : ∀ s x t, rad x = 1 → L ≤ σ*(t-s) → (f ⊔ k) s x t ≤ d)
      {s x t} (hx : rad x = 1) (h1 : 2*L ≤ σ*(t-s))
      (ih : ∀ s' t', 0 ≤ σ*(t'-s') → σ*(t'-s') ≤ σ*(t-s)-L →
        ∀ x', rad x' = 1 → p s' x' t' ≤ M) : p s x t ≤ d*(2*M) := by
    let u := (s+t)/2
    let y := h.step g s x u
    have hu : L ≤ σ*(u-s) := by unfold u; rarith [h1]
    have hv : L ≤ σ*(t-u) := by unfold u; rarith [h1]
    have hy : rad y = 1 := h.rad_step ..
    have ha := ih s u (hL.le.trans hu) (by rarith [hv]) x hx
    have hb := ih u t (hL.le.trans hv) (by rarith [hu]) y hy
    have hfa : f u y t ≤ d := le_trans le_sup_left (hl _ _ _ hy hv)
    have hkb : k s x u ≤ d := le_trans le_sup_right (hl _ _ _ hx hu)
    apply (ht s x t hx u).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hfa (hn _ _ _ hx))
      (mul_le_mul_of_nonneg_right hkb (hn _ _ _ hy))).trans
    rarith [hd*ha, hd*hb]
  have hb : ∀ s t, 0 ≤ σ*(t-s) → ∀ x, rad x = 1 → p s x t ≤ M := by
    refine span_induction hL (σ := σ) (fun s t => ∀ x, rad x = 1 → p s x t ≤ M) ?_
    intro s t h0 ih x hx
    rcases le_total (σ*(t-s)) (2*L) with h1 | h1
    · apply hm s x t hx
      rwa [← span_abs hσ, abs_of_nonneg h0]
    exact (splitMid hL (by rarith : (0:ℝ) < 1/4) hl hx h1 ih).trans (by rarith [hM])
  intro ε he
  have h2 : 0 < 2*M := by rarith [hM]
  obtain ⟨T, hT, hd⟩ := (hf.sup hk).pos (div_pos he h2)
  exact ⟨2*T, fun _ _ _ hx h1 =>
    (splitMid hT (div_pos he h2) hd hx h1 (fun s t hh _ => hb s t hh)).trans
      (div_mul_cancel₀ _ h2.ne').le⟩

lemma Decay.scale {p : Score} (hp : Decay σ p) {C : ℝ} (hC : 0 < C) :
    Decay σ (fun s x t => p s x t * C) := by
  intro ε he
  obtain ⟨T, hT⟩ := hp _ (div_pos he hC)
  exact ⟨T, fun s x t hx ht => (le_div_iff₀ hC).mp (hT _ _ _ hx ht)⟩

/-- Also with a uniform constant in the estimate, and additional weight score. -/
lemma decay_triangle_weight {p f k w : Score} (hσ : |σ| = 1)
    (hs : ShortBound p) (hn : ∀ s x t, rad x = 1 → 0 ≤ p s x t)
    (hw : h.Tame g w) (hf : Decay σ (f*w)) (hk : Decay σ (k*w))
    {C : ℝ} (hC : 0 < C)
    (ht : ∀ s x t, rad x = 1 → ∀ u,
      p s x t ≤ C * (p s x u * f u (h.step g s x u) t + k s x u * p u (h.step g s x u) t)) :
    Decay σ (p*w) := by
  refine decay_triangle (g := g) (h := h) hσ (hs.mul hw.short hw.nonneg)
    (fun s x t hx => mul_nonneg (hn _ _ _ hx) (hw.nonneg _ _ _ hx))
    (hf.scale hC) (hk.scale hC) ?_
  intro s x t hx u
  simp only [Pi.mul_apply]
  apply (mul_le_mul_of_nonneg_left (hw.submul s x t hx u) (hn _ _ _ hx)).trans
  have hw0 := mul_nonneg (hw.nonneg s x u hx)
    (hw.nonneg u _ t (h.rad_step g s x u))
  rarith [hw0 * (ht s x t hx u)]

/-! ## Full projective phase derivative -/

def phaseJac (h : Sheet) (g : Met) (s : ℝ) (x : V 3) (t : ℝ) : Phase →L[ℝ] Phase :=
  phaseD (pRay g) s (h.phase s x) t

def phaseNorm (h : Sheet) (g : Met) : Score := fun s x t => ‖h.phaseJac g s x t‖
def normalNorm (h : Sheet) (g : Met) : Score := fun s x t => ‖h.normal g s x t‖

abbrev Tube := V 3 × (ℝ × V 3)

/-- Angle and defect, the coordinates for the triangle estimate. -/
def pack (h : Sheet) (s : ℝ) (e : Phase) : Tube := (angle e.1, h.defect s e)

def unpack (h : Sheet) (s : ℝ) (z : Tube) : Phase :=
  toPhase z.1 (z.2 + h.state (s,z.1))

def packD (h : Sheet) (s : ℝ) (x : V 3) : Phase →L[ℝ] Tube :=
  fderiv ℝ (h.pack s) (h.phase s x)

def unpackD (h : Sheet) (s : ℝ) (x : V 3) : Tube →L[ℝ] Phase :=
  fderiv ℝ (h.unpack s) (x,0)

lemma unpack_pack (h : Sheet) (s : ℝ) (e : Phase) : h.unpack s (h.pack s e) = e := by
  simp only [pack, unpack, defect, sub_add_cancel, recoverPhase]

lemma unpack_zero (h : Sheet) (s : ℝ) (x : V 3) :
    h.unpack s (x,0) = h.phase s x := by
  simp only [unpack, zero_add]
  rfl

namespace Raw
variable (hv : h.Raw g)
include hv

lemma cd_pack (s : ℝ) (x : V 3) :
    ContDiffAt ℝ 1 (Function.uncurry h.pack) (s,h.phase s x) :=
  ((contDiffAt_angle (hv.phase_ne s x)).comp (s,h.phase s x)
    (f := fun v : ℝ × Phase => v.2.1) contDiffAt_snd.fst).prodMk
      (hv.reg_one.cd_defect s (hv.phase_ne _ _))

lemma cd_unpack (s : ℝ) {x : V 3} (hx : rad x = 1) :
    ContDiffAt ℝ 1 (Function.uncurry h.unpack) (s,x,0) := by
  have hz := (hv.reg_one s hx).comp (s,x,(0 : ℝ × V 3))
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (cd_toPhase hx _).comp (s,x,(0 : ℝ × V 3))
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add hz))

lemma hasPack (s : ℝ) (x : V 3) :
    HasFDerivAt (h.pack s) (h.packD s x) (h.phase s x) :=
  (((hv.cd_pack s x).comp (h.phase s x) (contDiffAt_const.prodMk contDiffAt_id)
    (f := Prod.mk s)).differentiableAt one_ne_zero).hasFDerivAt

lemma hasUnpack (s : ℝ) {x : V 3} (hx : rad x = 1) :
    HasFDerivAt (h.unpack s) (h.unpackD s x) (x,0) :=
  (((hv.cd_unpack s hx).comp (x,0) (contDiffAt_const.prodMk contDiffAt_id)
    (f := Prod.mk s)).differentiableAt one_ne_zero).hasFDerivAt

lemma unpack_packD (s : ℝ) {x : V 3} (hx : rad x = 1) (v : Phase) :
    h.unpackD s x (h.packD s x v) = v := by
  have hh : HasFDerivAt (h.unpack s) (h.unpackD s x) (h.pack s (h.phase s x)) := by
    rw [pack, hv.defect_phase, hv.angle_phase, angle_eq hx]
    exact hv.hasUnpack s hx
  have hc := hh.comp _ (hv.hasPack s x)
  rw [show h.unpack s ∘ h.pack s = id from funext (h.unpack_pack s)] at hc
  exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id _)) v

end Raw

lemma continuous_partial {E X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y → Z} {e : E} {a : E → X} {b : E → Y}
    (hf : ContDiffAt ℝ 1 (Function.uncurry F) (a e,b e))
    (ha : ContDiffAt ℝ 1 a e) (hb : ContDiffAt ℝ 1 b e) :
    ContinuousAt (fun w => fderiv ℝ (F (a w)) (b w)) e := by
  have hh : ContDiffAt ℝ 1 (Function.uncurry (fun w => F (a w))) (e,b e) :=
    hf.comp (e,b e) ((ha.comp (e,b e) contDiffAt_fst).prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (m := 0) (f := fun w => F (a w)) (g := b)
    hh (hb.of_le (by decide)) (zero_add _).le).continuousAt

variable {P : ℝ}

lemma bound_periodic {f : ℝ × V 3 → ℝ} (hP : 0 < P)
    (hp : ∀ s x, f (s+P,x) = f (s,x))
    (hc : ∀ s x, rad x = 1 → ContinuousAt f (s,x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ s x, rad x = 1 → f (s,x) ≤ K := by
  have hs : Steady P (fun s x _ => f (s,x)) :=
    ⟨fun _ _ _ => hp _ _, matches_zero_of_cont fun s x t hx =>
      (hc s x hx).comp (x := (s,x,t)) (continuousAt_fst.prodMk continuousAt_snd.fst)⟩
  obtain ⟨K, hK, h⟩ := (hs.short hP).pos 0
  exact ⟨K, hK, fun s x hx => h s x s hx (by simp)⟩

namespace Raw
variable (hv : h.Raw g)
include hv

lemma boundTube (hp : h.Periodic g P) :
    ∃ K : ℝ, 0 < K ∧ ∀ s x, rad x = 1 →
      ‖h.packD s x‖ ≤ K ∧ ‖h.unpackD s x‖ ≤ K := by
  let f := fun v : ℝ × V 3 => max ‖h.packD v.1 v.2‖ ‖h.unpackD v.1 v.2‖
  suffices h : ∃ K : ℝ, 0 < K ∧ ∀ s x, rad x = 1 → f (s,x) ≤ K by
    obtain ⟨K, hK, hk⟩ := h
    exact ⟨K, hK, fun s x hx => max_le_iff.mp (hk s x hx)⟩
  apply bound_periodic hp.pos
  · intro s x
    have he : h.pack (s+P) = h.pack s := by
      funext e
      simp only [pack, defect, hp.state_period]
    have hu : h.unpack (s+P) = h.unpack s := by
      funext z
      simp only [unpack, hp.state_period]
    simp only [f, packD, unpackD, hp.phase_period, he, hu]
  · intro s x hx
    have h1 : ContinuousAt (fun v => h.packD v.1 v.2) (s,x) :=
      continuous_partial (F := h.pack) (a := Prod.fst) (b := fun v => h.phase v.1 v.2)
        (hv.cd_pack s x) contDiffAt_fst (hv.reg_one.phase s hx)
    have h2 : ContinuousAt (fun v => h.unpackD v.1 v.2) (s,x) :=
      continuous_partial (F := h.unpack) (a := Prod.fst) (b := fun v => (v.2,0))
        (hv.cd_unpack s hx) contDiffAt_fst (contDiffAt_snd.prodMk contDiffAt_const)
    exact h1.norm.max h2.norm

variable [RayAPI]

lemma hasPhaseJac (s : ℝ) (x : V 3) (t : ℝ) :
    HasFDerivAt (fun e => pRay g s e t) (h.phaseJac g s x t) (h.phase s x) :=
  (((RayAPI.cd (hv.lives s x t)).1.comp (h.phase s x) (f := fun e => (s,e,t))
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
    one_ne_zero).hasFDerivAt

lemma phaseJac_comp (s : ℝ) (x : V 3) (u t : ℝ) :
    h.phaseJac g s x t =
      (h.phaseJac g u (h.step g s x u) t).comp (h.phaseJac g s x u) := by
  have h₂ : HasFDerivAt (fun e => pRay g u e t)
      (h.phaseJac g u (h.step g s x u) t) (pRay g s (h.phase s x) u) := by
    rw [hv.invariant]
    exact hv.hasPhaseJac ..
  apply (hv.hasPhaseJac s x t).unique
  apply (h₂.comp (h.phase s x) (f := fun e => pRay g s e u)
     (hv.hasPhaseJac s x u)).congr_of_eventuallyEq
  have hl (t : ℝ) : ∀ᶠ e in 𝓝 (h.phase s x), Lives g s e t := by
    have hc : ContinuousAt (fun e => (s,e,t)) (h.phase s x) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact hc.eventually (RayAPI.local_lives (hv.lives s x t))
  filter_upwards [hl u, hl t] with e hu ht using (RayAPI.comp hu ht).1.symm

lemma phaseJac_unpack (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) (v : V 3) :
    h.phaseJac g s x t (h.unpackD s x (v,0)) =
      h.unpackD t (h.step g s x t) (h.jac g s x t v,0) := by
  have h₀ := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0 : ℝ × V 3) x)
  have h₁ := (hv.hasUnpack s hx).comp x h₀
  have hf : HasFDerivAt (fun e => pRay g s e t)
      (h.phaseJac g s x t) (h.unpack s (x,0)) := by rw [unpack_zero]; exact hv.hasPhaseJac ..
  have hd := hf.comp x (f := h.unpack s ∘ fun y => (y,0)) h₁
  have hj : HasFDerivAt (fun y => h.step g s y t) (h.jac g s x t) x :=
    (hv.diff_step s hx t).hasFDerivAt
  have hk := (hv.hasUnpack t (h.rad_step g s x t)).comp x
    (f := fun y => (h.step g s y t,0)) (hj.prodMk (hasFDerivAt_const _ _))
  have he := hd.unique (hk.congr_of_eventuallyEq (by
    filter_upwards with y
    simp only [Function.comp_apply, unpack_zero, hv.invariant]))
  exact DFunLike.congr_fun he v

lemma packD_phaseJac (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) (v : Phase) :
    (h.packD t (h.step g s x t) (h.phaseJac g s x t v)).2 =
      h.normal g s x t (h.packD s x v).2 := by
  have hp : HasFDerivAt (h.pack t)
      (h.packD t (h.step g s x t)) (pRay g s (h.phase s x) t) := by
    rw [hv.invariant]
    exact hv.hasPack ..
  have hd := (hp.comp (h.phase s x) (f := fun e => pRay g s e t)
    (hv.hasPhaseJac s x t)).snd
  have he := hv.normal_chain s hx t (w := h.phase s x) differentiableAt_id rfl
  have hk := DFunLike.congr_fun (hv.hasPack s x).snd.fderiv v
  exact (DFunLike.congr_fun (hd.fderiv.symm.trans he) v).trans
    (congrArg (h.normal g s x t) hk)

lemma factor_phase : h.Factor g (h.phaseNorm g) where
  nonneg _ _ _ _ := norm_nonneg _
  submul s x t _ u := by
    unfold phaseNorm
    rw [hv.phaseJac_comp s x u t, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le ..

lemma steady_phase (hp : h.Periodic g P) : Steady P (h.phaseNorm g) where
  period s x t := by
    have hc : ContinuousAt (fun e => (s+P,e,t+P)) (h.phase (s+P) x) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have he : (fun e => pRay g s e t) =ᶠ[𝓝 (h.phase (s+P) x)] fun e =>
        pRay g (s+P) e (t+P) := by
      filter_upwards [hc.eventually (RayAPI.local_lives (hv.lives (s+P) x (t+P)))] with e h
      have h' := (RayAPI.translation (s := s) (t := t) (a := P) h).2.1
      rwa [hp.metric] at h'
    unfold phaseNorm phaseJac phaseD
    rw [← he.fderiv_eq, hp.phase_period]
  matches_zero := by
    apply matches_zero_of_cont
    intro s x t hx
    let F := fun (p : ℝ × ℝ) e => pRay g p.1 e p.2
    have hf : ContDiffAt ℝ 1 (Function.uncurry F) ((s,t),h.phase s x) :=
      (RayAPI.cd (hv.lives s x t)).1.comp ((s,t),h.phase s x)
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    exact (continuous_partial (e := (s,x,t))
      (a := fun v => (v.1,v.2.2)) (b := fun v => h.phase v.1 v.2.1) hf
      (contDiffAt_fst.prodMk contDiffAt_snd.snd) (hv.cd_phase_input s hx t).snd.fst).norm

lemma tame_phase (hp : h.Periodic g P) : h.Tame g (h.phaseNorm g) :=
  ⟨hv.factor_phase, (hv.steady_phase hp).short hp.pos⟩

end Raw

private lemma op_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} {x : E} {a b : ℝ} (h : ‖L‖ ≤ a) (hx : ‖x‖ ≤ b) :
    ‖L x‖ ≤ a*b :=
  (L.le_of_opNorm_le h _).trans (mul_le_mul_of_nonneg_left hx ((norm_nonneg _).trans h))

lemma Raw.triangle_phase [RayAPI] (hv : h.Raw g) (hp : h.Periodic g P) :
    ∃ C : ℝ, 0 < C ∧ ∀ s x t, rad x = 1 → ∀ u,
      h.phaseNorm g s x t ≤ C * (h.phaseNorm g s x u * h.b g u (h.step g s x u) t +
        h.normalNorm g s x u * h.phaseNorm g u (h.step g s x u) t) := by
  obtain ⟨K, hK, hk⟩ := hv.boundTube hp
  refine ⟨K^2, pow_pos hK _, fun s x t hx u => ?_⟩
  let y := h.step g s x u
  let z := h.step g u y t
  have hy : rad y = 1 := h.rad_step ..
  have hz : rad z = 1 := h.rad_step ..
  let D₁ := h.phaseJac g s x u
  let D₂ := h.phaseJac g u y t
  let N := h.normal g s x u
  let J := h.jac g u y t
  unfold phaseNorm
  rw [hv.phaseJac_comp s x u t]
  change ‖D₂.comp D₁‖ ≤ K^2 * (‖D₁‖ * ‖J‖ + ‖N‖ * ‖D₂‖)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := h.packD u y (D₁ v)
  have hh : D₁ v = h.unpackD u y (w.1,0) + h.unpackD u y (0,w.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    exact (hv.unpack_packD u hy _).symm
  change ‖D₂ (D₁ v)‖ ≤ _
  rw [hh, map_add]
  apply (norm_add_le ..).trans
  have hw₁ : ‖w.1‖ ≤ K * (‖D₁‖ * ‖v‖) := by
    have hw : ‖w‖ ≤ K * (‖D₁‖ * ‖v‖) := op_le (hk u y hy).1 (D₁.le_opNorm _)
    exact (le_max_left ..).trans hw
  have hw₂ : ‖w.2‖ ≤ ‖N‖ * (K * ‖v‖) := by
    have he : w.2 = N (h.packD s x v).2 := hv.packD_phaseJac s hx u v
    rw [he]
    apply op_le le_rfl
    have hh : ‖h.packD s x v‖ ≤ K * ‖v‖ := op_le (hk s x hx).1 le_rfl
    exact (le_max_right ..).trans hh
  have ha : ‖D₂ (h.unpackD u y (w.1,0))‖ ≤ K * (‖J‖ * (K * (‖D₁‖ * ‖v‖))) := by
    have he : D₂ (h.unpackD u y (w.1,0)) = h.unpackD t z (J w.1,0) :=
      hv.phaseJac_unpack u hy t w.1
    rw [he]
    apply op_le (hk t z hz).2
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact op_le le_rfl hw₁
  have hb : ‖D₂ (h.unpackD u y (0,w.2))‖ ≤ ‖D₂‖ * (K * (‖N‖ * (K * ‖v‖))) := by
    apply op_le le_rfl
    apply op_le (hk u y hy).2
    rwa [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  rarith [ha, hb]

lemma decay_phase [RayAPI] (hv : h.Raw g) (hp : h.Periodic g P) (hσ : |σ| = 1)
    {f : Score} (hf : h.Tame g f) (hb : Decay σ (h.b g * f))
    (hn : Decay σ (h.normalNorm g * f)) :
    Decay σ (h.phaseNorm g * f) := by
  obtain ⟨_, hC, ht⟩ := hv.triangle_phase hp
  exact decay_triangle_weight hσ (hv.tame_phase hp).short hv.factor_phase.nonneg hf hb hn hC ht

/-- Restrict a score to a single orbit. -/
def focus (q : ℝ → V 3) (f : Score) : Score :=
  fun s x t => if x = q s then f s x t else 0

variable {q : ℝ → V 3} {f : Score}

lemma Tame.focus (hf : h.Tame g f) (hq : h.Orbit g q) : h.Tame g (focus q f) where
  nonneg s x t hx := by
    unfold Sheet.focus
    split
    · exact hf.nonneg s x t hx
    exact le_rfl
  submul s x t hx u := by
    by_cases he : x = q s
    · subst x
      simpa only [Sheet.focus, hq.step, ↓reduceIte] using hf.submul s (q s) t hx u
    · simp only [Sheet.focus, ite_eq_right he, zero_mul, le_refl]
  short L := by
    obtain ⟨M, hM, hm⟩ := hf.short.pos L
    refine ⟨M, fun s x t hx ht => ?_⟩
    unfold Sheet.focus
    split
    · exact hm s x t hx ht
    exact hM.le

lemma decay_focus_iff (hq : h.Orbit g q) (k : Score) :
    Decay σ (k * focus q f) ↔ DecayAt σ (k * f) q := by
  constructor
  · intro h ε he
    obtain ⟨T, ht⟩ := h ε he
    refine ⟨T, fun s t hl => ?_⟩
    simpa only [Pi.mul_apply, focus, ↓reduceIte] using ht s (q s) t (hq.rad _) hl
  · intro h ε he
    obtain ⟨T, ht⟩ := h ε he
    refine ⟨T, fun s x t _ hl => ?_⟩
    simp only [Pi.mul_apply, focus]
    split
    · subst x
      exact ht s t hl
    rw [mul_zero]
    exact he.le

lemma decayAt_normal [QuotientAPI] (hv : h.Valid g) (hp : h.Periodic g P)
    (hσ : |σ| = 1) (hq : h.Orbit g q)
    (hf : h.Tame g f) (hm : DecayAt σ (h.m g * f) q)
    (ha : DecayAt σ (h.m g * h.a g * f) q) :
    DecayAt σ (h.normalNorm g * f) q :=
  (decay_focus_iff hq _).mp (decay_normal hv hp hσ (hf.focus hq).toFactor (hf.focus hq).short
    ((decay_focus_iff hq _).mpr hm) ((decay_focus_iff hq _).mpr ha))

lemma decayAt_phase [RayAPI] [QuotientAPI] (hv : h.Valid g) (hp : h.Periodic g P)
    (hσ : |σ| = 1) (hq : h.Orbit g q)
    (hf : h.Tame g f) (hm : DecayAt σ (h.m g * f) q)
    (ha : DecayAt σ (h.m g * h.a g * f) q)
    (hb : DecayAt σ (h.b g * f) q) :
    DecayAt σ (h.phaseNorm g * f) q :=
  (decay_focus_iff hq _).mp (decay_phase hv.raw hp hσ (hf.focus hq)
    ((decay_focus_iff hq _).mpr hb)
    ((decay_focus_iff hq _).mpr (decayAt_normal hv hp hσ hq hf hm ha)))

end Sheet
end Geometry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
