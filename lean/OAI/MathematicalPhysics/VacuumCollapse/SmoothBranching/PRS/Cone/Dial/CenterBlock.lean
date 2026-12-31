module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.Profiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterSlant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZ

/-!
# Profiles of the weighted gauge block

Using the language of `Dial.Profiles`. This file also collects
profiles-to-model lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Ultra Set Filter Render.WDZ EAlg
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem open_sliced : IsOpen {a | Sliced (mat a)} := by
  convert isOpen_sliced.preimage mat.continuous using 1
  ext a
  simp [isSymm_mat]

private def buffered (r : ℝ) : Set (Ten ℝ) :=
  Metric.closedBall 0 r ∩ ⋂ y, ⋂ (_ : ¬Sliced (mat y)), {a | r⁻¹ ≤ dist a y}

private theorem buffered_compact (r : ℝ) : IsCompact (buffered r) :=
  (isCompact_closedBall ..).inter_right (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_id.dist continuous_const))

private theorem buffered_spec {r : ℝ} (hr : 0 < r) {a} (ha : a ∈ buffered r) :
    Sliced (mat a) := by
  by_contra hn
  have h : r⁻¹ ≤ dist a a := mem_iInter₂.mp ha.2 a hn
  exact (inv_pos.mpr hr).not_ge ((dist_self a) ▸ h)

private theorem buffered_nhds {a} (ha : Sliced (mat a)) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 a, ∀ r ≥ c, x ∈ buffered r := by
  obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.mp open_sliced a ha
  refine ⟨max (‖a‖ + 1) (d/2)⁻¹, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
      (ge_mem_nhds (lt_add_one ‖a‖)), Metric.ball_mem_nhds a (half_pos hd)] with x hx hx' r hr
  obtain ⟨hb, hr⟩ := max_le_iff.mp hr
  refine ⟨mem_closedBall_zero_iff.mpr (hx.trans hb), mem_iInter₂.mpr fun y hy => ?_⟩
  change r⁻¹ ≤ dist x y
  have hdy : d ≤ dist y a := le_of_not_gt fun hy' => hy (h hy')
  have hi := inv_anti₀ (inv_pos.mpr (half_pos hd)) hr
  rw [inv_inv] at hi
  apply hi.trans
  rw [dist_comm]
  linarith only [Metric.mem_ball.mp hx', hdy.trans (dist_triangle y x a)]

variable {g : Hy Tensor}

theorem Safe.buffer (h : Safe g) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ a ∈ K, Sliced (mat a)) ∧ Ev (MapsTo g X K) := by
  obtain ⟨r, hr, h⟩ := uniform_constant (fun r x => x ∈ X → g x ∈ buffered r)
    (fun x => by
      by_cases hx : Ev (x ≠ 0)
      · obtain ⟨a, ha, ht⟩ := h x hx
        obtain ⟨c, hc⟩ := buffered_nhds ha
        refine ⟨c, ?_⟩
        filter_upwards [ht.tendsto.eventually hc] with _ h r hr _
        exact h r hr
      · exact ⟨0, (ev_not.mpr hx).mono fun hn _ _ h => (hn h).elim⟩)
  exact ⟨_, buffered_compact r, fun _ => buffered_spec hr,
    h.mono fun h _ => h _⟩

theorem Safe.robust (h : Safe g) : Ev (Robust g) :=
  let ⟨_, hk, hs, hg⟩ := h.buffer
  hg.mono fun hg => ⟨_, hk, hg, hs⟩

theorem robust_iff_safe {A : Tensor} : Robust A ↔ Safe A := by
  constructor
  · rintro ⟨_, hk, hg, hs⟩ x hx
    obtain ⟨a, ha, ht⟩ := compact_near (x := A x) hk (hx.mono fun hx => hg hx)
    exact ⟨a, hs _ ha, ht⟩
  · exact fun h => ev_const.mp h.robust

theorem robust_echo {A : Tensor} {p : ℕ} (hp : 0 < p) (he : Echo p A)
    (hb : Cb 1 A) (hg : Good A) : Robust A :=
  robust_iff_safe.mpr (safe_echo hp he hb hg)

private def bump := (2 : ℝ) • WDZ.pack
private theorem bump_eq (A w) : block A w = canonical A + bump ∘ w := block_eq A w

variable {k : ℕ} {w : Hy VField}

theorem canonical_bounded (hs : Safe g) (hg : Bounded (k+1) g) :
    Bounded k (canonical g) := by
  obtain ⟨r, _, hr⟩ := hg.ball
  obtain ⟨d, _, hd⟩ := hs.margin
  obtain ⟨C, _, hb⟩ := (canonical_controls k).bound r d
  apply Bounded.of_ball (r := C)
  filter_upwards [hr, hd] with _ hr hd
  exact hb hr hd

theorem block_bounded (hs : Safe g) (hg : Bounded (k+1) g) (hw : Bounded k w) :
    Bounded k (block g w) := by
  simp only [bump_eq]
  refine (canonical_bounded hs hg).add ?_
  obtain ⟨r, _, hr⟩ := hw.ball
  exact Bounded.of_ball (hr.mono fun hw => hw.clm_comp bump)

theorem block_cb {A : Tensor} {w : VField}
    (hs : Safe A) (hg : Cb (k+1) A) (hw : Cb k w) :
    Cb k (block A w) :=
  block_mem (robust_iff_safe.mpr hs) hg hw

variable {A : Tensor}

theorem canonical_near (hg : Bounded 2 g) (hn : Near (𝓝 A) g) (hA : Good A) :
    Near (𝓝 (canonical A)) (canonical g) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp only [hx, canonical, puncture_at_zero]
    exact tendsto_const_nhds
  simp only [canonical, puncture_eq _ hx]
  refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
  have ht := (tends_rj1 (n := 0) hx
    (cd_ascoli_ultra hg hn (by decide : 1 < 2) x hx)).tendsto_apply tendsto_const_nhds
  have hc : ContinuousAt chr (rj1 A x) :=
    (chr_cd (n := 0) (x := rj1 A x) contDiffAt_id (hA x hx).det_ne).continuousAt
  exact hc.tendsto.comp ht

theorem block_near {w₀ : VField} (hg : Bounded 2 g) (hn : Near (𝓝 A) g)
    (hw : Near (𝓝 w₀) w) (hA : Good A) :
    Near (𝓝 (block A w₀)) (block g w) := by
  simp only [bump_eq]
  refine (canonical_near hg hn hA).tendsto.add (tendsto_pi_nhds.mpr fun x => ?_)
  exact (bump.continuous.tendsto _).comp (tendsto_pi_nhds.mp hw x)

theorem scroll_block (i : ℤ) (A : Tensor) (w : VField) :
    scroll i (block A w) = block (scroll i A) (scroll i w) :=
  (block_scroll ..).symm

theorem infinitesimal {E : Type} [NormedAddCommGroup E]
    {a : E} {x : Hy E} (h : Near (𝓝 a) x) :
    ‖x-a‖ ≺ 1 := by
  refine little_one_iff.mp (fun C hC => ?_)
  exact (Metric.tendsto_nhds.mp h C hC).mono fun _ hx => by
    simpa [dist_eq_norm] using hx.le

theorem model {Ω : Weight} (h : Cb 50 A) (hr : Robust A) (hp : Ω.Proper)
    (hs : Slant 1 Ω A) : Model A Ω.omega :=
  let ⟨c, hc, C, _, he⟩ := hs
  ⟨h, hp.cd_omega _, hr, Ω.val, hp.wdzLog, c, hc, C, he⟩

theorem modeled_of_profiles {Ω : Hy Weight} (hk : 1 ≤ k)
    (h : ∀ i : Hy ℤ, ∃ A W, Cb 50 A ∧ Robust A ∧ SlantProfile k g Ω i A W) :
    Modeled g Ω.omega := by
  intro i
  obtain ⟨A, W, ha, hr, _, _, hp, hs, hg, hw⟩ := h i
  exact ⟨A, W.omega, model ha hr hp (hs.of_le hk),
    fun x => infinitesimal (tendsto_pi_nhds.mp hg x),
    fun x => infinitesimal (tendsto_pi_nhds.mp hw x)⟩

theorem Safe.profile_robust (h : Safe g) {i : Hy ℤ} (hn : Near (𝓝 A) (scroll i g)) :
    Robust A := by
  obtain ⟨K, hk, hs, hg⟩ := h.buffer
  exact ⟨K, hk, fun x hx => hk.isClosed.mem_of_tendsto (tendsto_pi_nhds.mp hn x)
    (hg.mono fun hg => by
      rw [scroll_apply]; exact hg ((dy_eq_zero _).not.mpr hx)),
    hs⟩

theorem Safe.of_scroll (hb : Bounded 1 g)
    (h : ∀ i : Hy ℤ, ∃ a, Good a ∧ Near (𝓝 a) (scroll i g)) : Safe g := by
  exact of_profiles (p := 1) one_pos hb (fun i => h _)

/-- For a profile analysis with Slant through an order at least one. -/
theorem models_of_profiles {Ω : Hy Weight} (hb : Bounded 1 g) (hk : 1 ≤ k)
    (h : ∀ i : Hy ℤ, ∃ a W, Cb 50 a ∧ SlantProfile k g Ω i a W) :
    Safe g ∧ Modeled g Ω.omega := by
  have hs : Safe g := Safe.of_scroll hb fun i =>
    let ⟨_, _, _, _, hg, _, _, hn, _⟩ := h i
    ⟨_, hg, hn⟩
  exact ⟨hs, modeled_of_profiles hk fun i =>
    let ⟨a, W, ha, hp⟩ := h i
    ⟨a, W, ha, hs.profile_robust hp.2.2.2.2.1, hp⟩⟩

variable [SlantAPI]

/-- Profiles at escaping windows suffice for models. -/
theorem models_of_ends {Ω : Weight} (hb : Cb 50 A) (hg : Good A)
    (hp : Ω.Proper) (hk : 1 ≤ k)
    (h : ∀ i : Hy ℤ, (Near atBot i ∨ Near atTop i) →
      ∃ a W, Cb 50 a ∧ SlantProfile k A Ω i a W) :
    Safe A ∧ Slant k Ω A ∧ Modeled A Ω.omega := by
  have hc := hb.lower (by decide : 3 ≤ 50)
  have hs : Slant k Ω A := SlantAPI.ends hc hg hp fun i hi => by
    have he : Near atBot i ∨ Near atTop i := by
      rcases int_cases i with h | h | ⟨r, hr⟩
      · exact .inr h
      · exact .inl h
      · obtain ⟨_, hn, he⟩ := ((hi r.natAbs).and hr).exists
        rw [he] at hn
        exact hn.false.elim
    obtain ⟨a, W, _, ha⟩ := h i he
    exact ⟨a, W, ha⟩
  suffices Safe A ∧ Modeled A Ω.omega from ⟨this.1, hs, this.2⟩
  refine models_of_profiles (hb.lower (by decide)).bounded hk fun i => ?_
  rcases int_cases i with he | he | ⟨r, hr⟩
  · exact h i (.inr he)
  · exact h i (.inl he)
  refine ⟨scroll r A, Ω.roll r, hb.recenter r, hc.recenter r, good_recenter hg r, hp.roll r,
    SlantAPI.roll hc hg hp hs r,
    tendsto_const_nhds.congr' (hr.mono fun h => by beta_reduce; rw [h]),
    tendsto_const_nhds.congr' (hr.mono fun h => by beta_reduce; rw [h, Weight.roll_omega]; rfl)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial
