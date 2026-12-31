module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Finite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Transfer: probe and aperture

The remaining sector-test transfer proofs after `Finite`. For Xc3,
especially the unlimited-age assertions: the tests here allow
varying models and long periods, also covering the fixed-period case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector

set_option autoImplicit false

public section
noncomputable section
open Ultra.Extensions

/-!
## Probe transfer proof

Future exits and the segment to entry into the inner chamber are handled
by finite comparison. Beyond entry, weak long-tail aperture transfer in
the chamber suffices, even for absence of conjugate points. See in
particular the corrected-variation hypothesis of `Sheet.Tail.variation`.
-/

section
namespace Proof
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra Bichar Cyl
open scoped Topology Matrix.Norms.Elementwise

/-! ### Patching to the I chamber -/

/-- Inner agreement with a possibly different I-chamber arena metric. -/
@[expose] def Agrees (f : Met) (g : Fabric) : Prop :=
  ∀ z ∈ shell 0 0.114, gi g =ᶠ[𝓝 z] f

theorem Agrees.self (g : Fabric) : Agrees (gi g) g :=
  fun _ _ => .rfl

structure World (cap : ℝ) (g : Fabric) (h : Sheet) (f : Met) : Prop where
  gate : Gate cap g
  base : Cyl.Base g
  agree : Agrees f g
  arena : ∃ P ξ, h.Arena f P R ξ

/-- Through to an inner slice. -/
structure Entry (g : Fabric) (s q : ℝ) (e : Phase) : Prop where
  through : Through (met g) X q e (slice s)
  small : rad (enter g s q e).1 < 0.114

variable {rho cap : ℝ}

section Real

variable {g : Fabric} {f : Met} {h : Sheet} {s q t u P ξ : ℝ} {e : Phase}

lemma shell_inside : shell 0 0.114 ⊆ inside :=
  fun _ hx => inside_117 (hx.2.trans (by norm_num))

lemma lt_R {x : ℝ} (hx : x < 0.114) : x ≤ R :=
  hx.le.trans (by norm_num [R])

lemma Entry.p (he : Entry g s q e) : (enter g s q e).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' he.through.lives.finish.2

lemma Entry.r (he : Entry g s q e) : rad (enter g s q e).1 ≤ R :=
  lt_R he.small

lemma resize_enter (g : Fabric) (s q : ℝ) (e : Phase) :
    resize s (enter g s q e) = ray (met g) q e (slice s) := by
  simp [resize, enter, inPhase, Real.exp_neg]

private lemma phase_ev {Q : ℝ × Phase × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (s, e, t), Q z) :
    ∀ᶠ e' in 𝓝 e, Q (s, e', t) :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually h

lemma Entry.diff (he : Entry g s q e) : DifferentiableAt ℝ (enter g s q) e := by
  have h := (phaseD_deriv he.through.lives.cd1).differentiableAt
  exact (h.fst.const_smul (Real.exp s)).prodMk (h.snd.const_smul (Real.exp (-s)))

lemma Entry.eventually (he : Entry g s q e) : ∀ᶠ e' in 𝓝 e, Entry g s q e' := by
  filter_upwards [phase_ev (he.through.eventually isOpen_X),
    ((continuous_rad.tendsto _).comp he.diff.continuousAt.fst) (Iio_mem_nhds he.small)]
      with e' ht hs
  exact ⟨ht, hs⟩

lemma as_slice (ht : t ≤ slice s) : ∃ u ≤ s, slice u = t := by
  have he : slice (-Real.log (-t)) = t := by
    have ht' := neg_pos.mpr (ht.trans_lt (neg_lt_zero.mpr (Real.exp_pos _)))
    rw [slice, neg_neg, Real.exp_log ht', neg_neg]
  exact ⟨_, qTime_strictMono.le_iff_le.mp ((he.le).trans ht), he⟩

namespace World

variable (w : World cap g h f)
include w

lemma stays (he : Lives f s e t) (ht : t ≤ s) (he' : rad e.1 < 0.114) :
    rad (ray f s e t).1 < 0.114 := by
  rcases ht.eq_or_lt with rfl | hts
  · rwa [ray_self]
  let r (x : V 4) := rad (sp x)
  have rr : Continuous r := continuous_rad.comp (spCLM 3).continuous
  let y u := tx u (ray f s e u).1
  have le (u : ℝ) (hu : u ∈ Icc t s) : Lives f s e u := he.sub (by rwa [uIcc_of_ge ht])
  by_contra! hc
  refine not_lt_of_ge he'.le (?_ : 0.114 < rad e.1)
  suffices 0.114 < r (y s) by simpa [r, y] using this
  refine after_crossing (f := r ∘ y) hts (fun u hu =>
      rr.continuousAt.comp (f := y) (le u hu).base_deriv.continuousAt) ?_
      (by simpa [y, r])
  intro u hu he
  change rad (sp (y u)) = _ at he
  have hr : DifferentiableAt ℝ r (y u) :=
    ((contDiffAt_rad (k := 1) (rad_pos_iff.mp (by rw [he]; norm_num))).differentiableAt
      one_ne_zero).comp _ (spCLM 3).differentiableAt
  rw [(hr.hasFDerivAt.comp_hasDerivAt u (le u hu).base_deriv).deriv]
  have hrise := w.base.rad_i (x := y u) (by rw [he]; norm_num)
  rw [(w.agree _ ⟨rad_nonneg _, he.le⟩).eq_of_nhds] at hrise
  apply hrise
  · exact tang_causal (le u hu).finish.1.sliced (le u hu).finish.2
  · exact fun hh => by simpa [tang] using congrFun hh 0

variable [Sheet.BasinAPI]

lemma inner (he : Entry g s q e) (hu : u ≤ s) :
    Through f (shell 0 0.114) s (enter g s q e) u := by
  obtain ⟨_, _, ha⟩ := w.arena
  have h := (ha.through_past he.r he.p u hu).lives
  refine ⟨h, fun t ht => ⟨rad_nonneg _, ?_⟩⟩
  rw [sp_tx]
  exact (w.stays (h.sub ht) (by rw [uIcc_of_ge hu] at ht; exact ht.2) he.small).le

variable [ChangeAPI]

lemma earlier (he : Entry g s q e) (hu : u ≤ s) :
    Through (met g) X q e (slice u) ∧
      ray (met g) q e (slice u) = resize u (ray f s (enter g s q e) u) := by
  obtain ⟨ht, heq⟩ := (w.inner he hu).congr w.agree
  have ht' := (through_resize w.gate.live shell_inside).mpr ht
  rw [resize_enter] at ht'
  have hx : Through _ _ _ _ (slice u) := he.through.trans (ht'.mono (image_subset_iff.mpr fun _ _ =>
    domI_subset_X (ofI_mem _)))
  refine ⟨hx, ?_⟩
  rw [← he.through.lives.comp hx.lives, ← resize_enter g s q e, ← heq]
  exact ray_resize w.gate.live shell_inside ht

lemma earlier_stage (ht : Through (met g) (stage cap) q e (slice s))
    (he : Entry g s q e) (hu : u ≤ s) :
    Through (met g) (stage cap) q e (slice u) := by
  rcases le_total (slice u) q with ht'|ht'
  · exact w.gate.past (w.earlier he hu).1 ht' ht.start
  · exact ht.sub (Icc_subset_uIcc ⟨ht', qTime_strictMono.monotone hu⟩)

end World

lemma entry_of_probe (hp : Probe rho cap g h f s q e) : Entry g s q e :=
  ⟨hp.through.mono stage_subset, hp.small⟩

lemma world_self (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ) :
    World cap g h (gi g) :=
  ⟨hg, hb, Agrees.self _, P, ξ, ha⟩

variable [Sheet.BasinAPI] [ChangeAPI]

lemma earlier (hg : Gate cap g) (hb : Cyl.Base g)
    (ha : h.Arena (gi g) P R ξ)
    (ht : Through (met g) (stage cap) q e (slice s))
    (hx : rad (enter g s q e).1 < 0.114)
    {u : ℝ} (hu : u ≤ s) :
    Through (met g) (stage cap) q e (slice u) ∧
    Through (gi g) (shell 0 0.114) s (enter g s q e) u ∧
    ray (met g) q e (slice u) = resize u (ray (gi g) s (enter g s q e) u) := by
  have w := world_self hg hb ha
  have he : Entry g s q e := ⟨ht.mono stage_subset, hx⟩
  exact ⟨w.earlier_stage ht he hu, w.inner he hu, (w.earlier he hu).2⟩

lemma World.through_past (w : World cap g h f) (hp : Probe rho cap g h f s q e) (ht : t ≤ q) :
    Through (met g) (stage cap) q e t := by
  rcases le_total (slice s) t with h | h
  · exact hp.through.sub (by rw [uIcc_of_ge hp.past.le]; exact ⟨h, ht⟩)
  · obtain ⟨u, hu, rfl⟩ := as_slice h
    exact w.earlier_stage hp.through (entry_of_probe hp) hu

lemma through_past (hp : Probe rho cap g h (gi g) s q e)
    (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ)
    {t : ℝ} (ht : t ≤ q) :
    Through (met g) (stage cap) q e t :=
  (world_self hg hb ha).through_past hp ht

/-! ### Probe congruence -/

lemma probe_congr {g' : Fabric}
    (hp : Probe rho cap g h (gi g) s q e)
    (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ)
    (hg' : Gate cap g')
    (he : ∀ z ∈ stage cap \ tube rho, g' =ᶠ[𝓝 z] g) :
    Probe rho cap g' h (gi g) s q e ∧
    ∀ t, Through (met g) (stage cap) q e t →
      Through (met g') (stage cap) q e t ∧ ray (met g') q e t = ray (met g) q e t := by
  let U := {z | met g' =ᶠ[𝓝 z] met g}
  have hu : stage cap \ tube rho ⊆ U :=
    fun _ hz => (he _ hz).mono fun _ hz => by simp only [met, hz]
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ => eventually_eventually_nhds.mpr
  have stays (t) (ht : Through (met g) (stage cap) q e t) :
      Through (met g) (stage cap \ tube rho) q e t :=
    ⟨ht.lives, fun x hx => ⟨ht.mem x hx, hp.avoids (ht.sub hx)⟩⟩
  have eq (t) (ht : Through (met g) (stage cap) q e t) :
      Through (met g') (stage cap) q e t ∧ ray (met g') q e t = ray (met g) q e t := by
    obtain ⟨ht', heq⟩ := (stays t ht).congr (g' := met g') (fun _ hz => hu hz)
    exact ⟨ht'.mono sdiff_subset, heq⟩
  have local_eq (t) (ht : Through (met g) (stage cap) q e t) :
      (fun y => ray (met g') q y t) =ᶠ[𝓝 e] (fun y => ray (met g) q y t) := by
    filter_upwards [phase_ev (((stays t ht).mono hu).eventually op)] with y hy
    exact (hy.congr (g' := met g') (fun _ hz => hz)).2
  obtain ⟨u, hu1, hut, huend⟩ := hp.exit
  obtain ⟨hut', hue⟩ := eq u hut
  rw [← hue] at huend
  have back (t) (ht : Through (met g') (stage cap) q e t) :
      Through (met g) (stage cap) q e t := by
    rcases le_total t q with h | h
    · exact through_past hp hg hb ha h
    · exact hut.sub (Icc_subset_uIcc ⟨h, hg'.last (hut'.mono stage_subset) huend.ge ht⟩)
  have ent : enter g' s q =ᶠ[𝓝 e] enter g s q :=
    (local_eq _ hp.through).fun_comp (inPhase s)
  refine ⟨⟨⟨u, hu1, hut', huend⟩, ?_, ?_, hp.past, (eq _ hp.through).1, ?_, ?_⟩, eq⟩
  · intro t hne ht
    unfold Lens phaseD
    rw [(local_eq t (back t ht)).fderiv_eq]
    exact hp.lens hne (back t ht)
  · intro t ht
    rw [(eq t (back t ht)).2]
    exact hp.avoids (back t ht)
  · rw [ent.eq_of_nhds]
    exact hp.small
  · rw [(ent.fun_comp (h.label (gi g) s)).fderiv_eq]
    exact hp.rank

/-! ### Entrance variations -/

/-- Variation at entrance from a vertical variation at the vertex. -/
@[expose] def swing (g : Fabric) (s q : ℝ) (e : Phase) (v : V 3) : Phase :=
  fderiv ℝ (enter g s q) e (0, v)

omit [ChangeAPI] in
lemma World.swing_label [Sheet.LabelAPI] (w : World cap g h f)
    (he : Entry g s q e) (v : V 3) :
    fderiv ℝ (h.label f s) (enter g s q e) (swing g s q e v) =
      fderiv ℝ (h.label f s ∘ enter g s q) e (0, v) := by
  obtain ⟨_, _, ha⟩ := w.arena
  have h := ha.labeling.label_cd (ha.approaches s he.r he.p)
  rw [fderiv_comp _ _ he.diff]
  · rfl
  exact (h.differentiableAt one_ne_zero).comp (f := fun y => (s, y)) _
    (differentiableAt_const s |>.prodMk differentiableAt_id)

lemma World.swing_base (w : World cap g h f) (he : Entry g s q e) (hu : u ≤ s) (v : V 3) :
    (phaseD (ray (met g)) q e (slice u) (0, v)).1 =
      Real.exp (-u) • (phaseD (ray f) s (enter g s q e) u (swing g s q e v)).1 := by
  have d1 := (phaseD_deriv (w.earlier he hu).1.lives.cd1).fst
  have d2 := ((phaseD_deriv (w.inner he hu).lives.cd1).fst.comp e he.diff.hasFDerivAt).const_smul
    (Real.exp (-u))
  have dd := d1.unique (d2.congr_of_eventuallyEq (he.eventually.mono fun _ hh =>
    congrArg Prod.fst (w.earlier hh hu).2))
  exact DFunLike.congr_fun dd (0, v)

omit [Sheet.BasinAPI] [ChangeAPI]

private lemma diff_corr {c : Corr} (hc : c.Regular 1 (tx s e.1)) (hp : e.2 ≠ 0) :
    DifferentiableAt ℝ (normed ∘ c.dress s) e := by
  obtain ⟨hf, hd⟩ := hc.self_of_nhds
  have hp' : (c.dress s e).2 ≠ 0 := by
    have hz : c.fwd (tx s e.1) 0 = 0 := by simpa using hf.smul le_rfl 0
    exact (hf.left.injective.ne hp).trans_eq hz
  apply ((cd_normed (n := 1) hp').differentiableAt one_ne_zero).comp
  have ha := (hd _ hp).1.differentiableAt one_ne_zero
  have ht : DifferentiableAt ℝ (fun y => tx s y.1) e :=
    (txCLE 3).differentiableAt.comp (f := fun y : Phase => (s, y.1)) _
      ((differentiableAt_const s).prodMk differentiableAt_fst)
  have hb := ha.comp e (ht.prodMk differentiableAt_snd)
  exact differentiableAt_fst.prodMk hb

lemma swing_map (he : Entry g s q e) (v : V 3) {k : Phase → Phase}
    (hk : DifferentiableAt ℝ k (enter g s q e)) :
    fderiv ℝ k (enter g s q e) (swing g s q e v) =
      fderiv ℝ (fun p => k (enter g s q (e.1, p))) e.2 v := by
  have h := (hk.hasFDerivAt.comp e he.diff.hasFDerivAt).comp (f := fun p => (e.1, p)) e.2
    ((hasFDerivAt_const e.1 e.2).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun h.fderiv.symm v

lemma vertical (p : V 3) (L : Phase →L[ℝ] V 3)
    (h : ∀ v ∈ Metric.sphere (0 : V 3) 1, p ⬝ᵥ v = 0 → L (0, v) ≠ 0)
    (v : V 3) (hv : p ⬝ᵥ v = 0) (hLv : L (0, v) = 0) :
    v = 0 := by
  by_contra hne
  apply h (‖v‖⁻¹ • v) (by simp [norm_smul, hne]) (by rw [dotProduct_smul, hv, smul_zero])
  simpa using (L.map_smul ‖v‖⁻¹ (0, v)).trans (by rw [hLv, smul_zero])

end Real

lemma ev_vertical {p : Hy (V 3)} {p₀ : V 3} (hp : Near (𝓝 p₀) p)
    (L : Hy (Phase →L[ℝ] V 3))
    (h : ∀ v : Hy (V 3), ∀ v₀ : V 3, Near (𝓝 v₀) v →
      v₀ ≠ 0 → p₀ ⬝ᵥ v₀ = 0 → Ev (L (0, v) ≠ 0)) :
    Ev (∀ v : V 3, p ⬝ᵥ v = 0 → L (0, v) = 0 → v = 0) := by
  suffices Ev (∀ v ∈ Metric.sphere (0 : V 3) 1, p ⬝ᵥ v = 0 → L (0, v) ≠ 0) by
    filter_upwards [this] with _ hi using vertical _ _ hi
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun he => ?_
  obtain ⟨v₀, hv₀, hv⟩ := (isCompact_sphere _ _).exists_near hv
  exact h v v₀ hv (by rintro rfl; simp at hv₀)
    (isClosed_singleton.mem_of_tendsto (hp.tendsto.dotProduct hv.tendsto) he)

/-! ### Convergent probes -/

structure Testing (rho cap : ℝ) (g : Hy Fabric) (h : Hy Sheet) (f : Hy Met) (c d : Hy Corr)
    (s q : Hy ℝ) (e : Hy Phase)
    (g₀ : Fabric) (h₀ : Sheet) (f₀ : Met) (s₀ q₀ : ℝ) (e₀ : Phase) : Prop where
  small : rho < 0.001
  target : Ev (World cap g h f)
  above : Ev (AboveTube h)
  linked : Ev (Linked c d)
  rolls : Sheet.Rolls R h f c
  phys : Match cap g d g₀
  window : Sheet.ArenaWindow R h f c 0 h₀ f₀
  ns : Near (𝓝 s₀) s
  nq : Near (𝓝 q₀) q
  ne : Near (𝓝 e₀) e
  seed : World cap g₀ h₀ f₀
  probe : Probe rho cap g₀ h₀ f₀ s₀ q₀ e₀

variable {g : Hy Fabric} {h : Hy Sheet} {f : Hy Met} {c d : Hy Corr}
  {g₀ : Fabric} {h₀ : Sheet} {f₀ : Met}

lemma bot_le {u t : Hy ℝ} {a : ℝ} (hu : Near atBot u) (ht : Near (𝓝 a) t) :
    Ev (u ≤ t) := by
  filter_upwards [hu.ev (eventually_le_atBot (a - 1)), ht.ev (le_mem_nhds (sub_one_lt _))]
    with _ hu' ht'
  exact hu'.trans ht'

lemma bot_or_limit {u t : Hy ℝ} {a : ℝ} (ht : Near (𝓝 a) t) (hle : Ev (u ≤ t)) :
    Near atBot u ∨ ∃ v ≤ a, Near (𝓝 v) u := by
  by_cases h : ∀ c : ℝ, Ev (u ≤ c)
  · exact Or.inl (tendsto_atBot.mpr h)
  obtain ⟨c, hc⟩ := not_forall.mp h
  obtain ⟨v, hv, hn⟩ := near_Icc (.const c) ht (x := u) (by
    filter_upwards [ev_not.mpr hc, hle] with _ hc' hle' using ⟨le_of_not_ge hc', hle'⟩)
  exact Or.inr ⟨v, hv.2, hn⟩

namespace Testing

variable {s q t : Hy ℝ} {e : Hy Phase} {s₀ q₀ t₀ : ℝ} {e₀ : Phase}
  (b : Testing rho cap g h f c d s q e g₀ h₀ f₀ s₀ q₀ e₀)

include b

lemma ntime : Near (𝓝 (slice s₀)) (slice s) :=
  b.ns.map slice_cont.continuousAt

lemma gate : Ev (Gate cap g) := b.target.mono fun hw => hw.gate

lemma past : Ev (slice s < q) :=
  b.ntime.tendsto.eventually_lt b.nq.tendsto b.probe.past

lemma exit : Ev (Exit g cap q e) ∧
    Near (𝓝 (landing g₀ cap q₀ e₀)) (landing g cap q e) := by
  obtain ⟨_, hu, hf⟩ := b.phys.weak
  obtain ⟨hx, hn, -⟩ := transfer_exit b.gate b.seed.gate hu hf.toLite b.nq b.ne b.probe.exit
  exact ⟨hx, hn⟩

lemma through : Ev (Through (met g) (stage cap) q e (slice s)) := by
  obtain ⟨U, hu, hf⟩ := b.phys.weak
  have ht := ev_through hf.toLite b.nq b.ne b.ntime (isOpen_X.inter hf.op)
    inter_subset_right (b.probe.through.mono (subset_inter stage_subset hu))
  filter_upwards [b.gate, b.past, b.exit.1, ht] with _ hg hp hx hy
  exact hg.past (hy.mono inter_subset_left) hp.le hx.spec.2.1.start

lemma seedEntry : Entry g₀ s₀ q₀ e₀ := entry_of_probe b.probe

lemma nentry : Near (𝓝 (enter g₀ s₀ q₀ e₀)) (enter g s q e) := by
  obtain ⟨_, hu, hf⟩ := b.phys.weak
  exact ((b.ns.prodMk (ray_near hf.toLite b.nq b.ne b.ntime
    (b.probe.through.mono hu))).map inPhase_cont.continuousAt)

lemma entry : Ev (Entry g s q e) := by
  have hx := b.nentry.fst.map continuous_rad.continuousAt
  filter_upwards [b.through, hx.open isOpen_Iio b.seedEntry.small] with _ ht hx'
  exact ⟨ht.mono stage_subset, hx'⟩

lemma tail [Sheet.GentleTransferAPI] :
    Sheet.Tail R h f c 0 h₀ f₀ s (enter g s q e) s₀ (enter g₀ s₀ q₀ e₀) :=
  b.rolls.tail b.window (by simpa using b.ns) b.nentry (b.entry.mono fun he => he.r) b.seedEntry.p

variable {v : Hy (V 3)} {v₀ : V 3}

lemma corr_regular : Ev (c.Regular 1 (tx s (enter g s q e).1)) := by
  obtain ⟨_, hu, hw⟩ := b.window.window
  have hx : tx s₀ (enter g₀ s₀ q₀ e₀).1 ∈ shell 0 R :=
    ⟨rad_nonneg _, by simpa using b.seedEntry.r⟩
  have hr := (near_tx b.ns b.nentry.fst).index_pair.ev
    (hw.weak.corr.eventually_regular _ (hu hx))
  simpa [Corr.shift] using hr

lemma nswing (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (fderiv ℝ normed (enter g₀ s₀ q₀ e₀) (swing g₀ s₀ q₀ e₀ v₀)))
      (fderiv ℝ (normed ∘ c.dress s) (enter g s q e) (swing g s q e v)) := by
  obtain ⟨_, hu, hf⟩ := b.phys.weak
  have hi : tx s₀ (enter g₀ s₀ q₀ e₀).1 ∈ inside :=
    shell_inside ⟨rad_nonneg _, by simpa using b.seedEntry.small.le⟩
  have hd := dressed_limit hf b.linked (b.probe.through.mono hu) hi b.nq b.ns b.ne.fst
  have hn := ((hd.fderiv_right (m := 0) (by simp)).near b.ne.snd).clm_apply hv
  rw [swing_map b.seedEntry v₀ ((cd_normed (n := 1) b.seedEntry.p).differentiableAt one_ne_zero)]
  refine hn.congr ?_
  filter_upwards [b.corr_regular, b.entry] with _ hc he
  exact (swing_map he _ (diff_corr hc he.p)).symm

variable [Sheet.GentleTransferAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]

lemma variation (hv : Near (𝓝 v₀) v) (hne : v₀ ≠ 0) (he : e₀.2 ⬝ᵥ v₀ = 0) :
    Ev (fderiv ℝ (h.label f s) (enter g s q e) (swing g s q e v) ≠ 0) ∧
      ∀ u : Hy ℝ, Near atBot u →
        Ev ((phaseD (ray f) s (enter g s q e) u (swing g s q e v)).1 ≠ 0) := by
  have h := b.tail.variation ?_ _ (b.nswing hv)
  · exact ⟨h.1, fun u hu => h.2 u (by simpa using hu)⟩
  rw [b.seed.swing_label b.seedEntry]
  exact fun hh => hne (b.probe.rank v₀ he hh)

lemma rank : Ev (∀ v : V 3, e.2 ⬝ᵥ v = 0 →
    fderiv ℝ (h.label f s ∘ enter g s q) e (0, v) = 0 → v = 0) := by
  refine ev_vertical b.ne.snd _ (fun _ _ hv hne he => ?_)
  filter_upwards [(b.variation hv hne he).1, b.entry, b.target] with _ hv' he hw
  rwa [← hw.swing_label he]

variable [ChangeAPI]

lemma lens_late {u : Hy ℝ} (hu : Near atBot u) :
    Ev (Lens (met g) q e (slice u)) := by
  refine ev_vertical b.ne.snd
    ((ContinuousLinearMap.fst ℝ _ _).comp (phaseD (ray (met g)) q e (slice u)))
      (fun _ _ hv hne he => ?_)
  have hus := bot_le hu b.ns
  filter_upwards [(b.variation hv hne he).2 u hu, b.entry, b.target, hus]
    with _ hv' he hw hus'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hw.swing_base he hus']
  exact smul_ne_zero (Real.exp_pos _).ne' hv'

omit [Sheet.LabelAPI] in
lemma avoids_late {u : Hy ℝ} (hu : Near atBot u) :
    Ev (tx (slice u) (ray (met g) q e (slice u)).1 ∉ tube rho) := by
  have hd := (b.tail.defect u (by simpa using hu)).fst
  filter_upwards [hd.open isOpen_Ioi (show (-0.001 : ℝ) < 0 by norm_num),
    b.entry, b.target, b.above, bot_le hu b.ns] with _ hd' he hw ha hus
  let y := (ray f s (enter g s q e) u).1
  change -0.001 < rad y - h.r u (angle y) at hd'
  have hy : tx u y ∈ inside := shell_inside (hw.inner he hus).finish
  have heq : ofI (tx u y) = tx (slice u) (ray (met g) q e (slice u)).1 := by
    rw [inside_place hy, tx_zero, sp_tx, (hw.earlier he hus).2]
    rfl
  rw [← heq]
  intro hh
  have : rad y ≤ rho := by simpa using hh.2
  linarith only [this, hd', b.small, ha u (angle y)]

variable [LensAPI]

lemma clean : Ev (∀ t, Through (met g) (stage cap) q e t →
    (t ≠ q → Lens (met g) q e t) ∧
    tx t (ray (met g) q e t).1 ∉ tube rho) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hle : Ev (t ≤ landing g cap q e) := by
    filter_upwards [ht, b.exit.1, b.gate] with _ ht' hx hg using hx.le_landing hg ht'
  rcases bot_or_limit b.exit.2 hle with hn | ⟨t₀, hle₀, hn⟩
  · have hu : Ev (∃ u, slice u = t) := by
      filter_upwards [bot_le hn b.ntime] with _ h
      obtain ⟨u, -, hu⟩ := as_slice h
      exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := ev_exists.mp hu
    have hu' : Near atBot u := by
      refine tendsto_atBot.mpr fun a => ?_
      filter_upwards [hu, hn.ev (eventually_le_atBot (slice a))] with i he hle'
      exact qTime_strictMono.le_iff_le.mp (he.le.trans hle')
    filter_upwards [hu, b.lens_late hu', b.avoids_late hu'] with _ he hl ha
    rw [← he]
    exact ⟨fun _ => hl, ha⟩
  have ht₀ : Through (met g₀) (stage cap) q₀ e₀ t₀ := by
    rcases le_total t₀ q₀ with h | h
    · exact b.seed.through_past b.probe h
    · exact b.probe.exit.spec.2.1.sub (Icc_subset_uIcc ⟨h, hle₀⟩)
  obtain ⟨_, hu, hf⟩ := b.phys.weak
  refine ev_and.mpr ⟨?_, ev_not.mpr ?_⟩
  · have hl := hf.lens (ht₀.mono hu) b.nq.tendsto hn.tendsto b.ne.tendsto
      (or_iff_not_imp_right.mpr fun he => b.probe.lens (Ne.symm he) ht₀)
    filter_upwards [hl] with _ hl' he using hl' he.symm
  · have hz := near_tx hn (ray_near hf.toLite b.nq b.ne hn (ht₀.mono hu)).fst
    exact fun h => b.probe.avoids ht₀ (limit_tube ht₀.finish.1 hz h)

lemma transfer : Ev (Probe rho cap g h f s q e) := by
  filter_upwards [b.exit.1, b.clean, b.past, b.through, b.entry, b.rank]
    with _ hx hc hp ht he hr
  exact ⟨hx, fun hne ht => (hc _ ht).1 hne, fun ht => (hc _ ht).2, hp, ht, he.small, hr⟩

end Testing

variable [Sheet.GentleTransferAPI] [Sheet.BasinAPI] [Sheet.LabelAPI] [ChangeAPI] [LensAPI]
  {s q : Hy ℝ} {e : Hy Phase} {s₀ q₀ : ℝ} {e₀ : Phase}

lemma transfer_probe_of_agrees
    (hr : rho < 0.001)
    (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
    (ha : Ev (Agrees f g))
    (hw : Sheet.Rolls R h f c)
    (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
    (hf : Sheet.ArenaWindow R h f c 0 h₀ (gi g₀))
    (hs : Near (𝓝 s₀) s) (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e)
    (hp : Probe rho cap g₀ h₀ (gi g₀) s₀ q₀ e₀) :
    Ev (Probe rho cap g h f s q e) := by
  refine Testing.transfer ⟨hr, ?_, ht.mono fun h => h.2.2.1, ht.mono fun h => h.2.2.2,
    hw, hm, hf, hs, hq, he, ⟨hm.gate, hb, Agrees.self _, hf.arena⟩, hp⟩
  filter_upwards [ht, ha, hw.target] with _ ht' ha' hw'
  obtain ⟨P, ξ, hh, -⟩ := hw'
  exact ⟨ht'.1, ht'.2.1, ha', P, ξ, hh⟩

lemma transfer_probe
    (hr : rho < 0.001)
    (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
    (hw : Sheet.Rolls R h (gi g) c)
    (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
    (hf : Sheet.ArenaWindow R h (gi g) c 0 h₀ (gi g₀))
    (hs : Near (𝓝 s₀) s) (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e)
    (hp : Probe rho cap g₀ h₀ (gi g₀) s₀ q₀ e₀) :
    Ev (Probe rho cap g h (gi g) s q e) :=
  transfer_probe_of_agrees hr ht (Eventually.of_forall fun _ => Agrees.self _) hw hm hb hf
    hs hq he hp

/-! ### Centers for pinning -/

open Real

@[expose] def LocalPin (rho cap : ℝ) (g : Hy Fabric) (h : Hy Sheet) (f : Hy Met)
    (locus : Set (V 3)) : Prop :=
  ∀ y ∈ zone locus, ∀ z : Hy (V 4), Near (𝓝 y) z →
    Ev (∃ s p, Probe rho cap g h f s (z 0) (sp z, p))

variable {locus : Set (V 3)} {L : Hy (Set (V 3))}

lemma local_pin
    (hr : rho < 0.001)
    (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
    (ha : Ev (Agrees f g))
    (hw : Sheet.Rolls R h f c)
    (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
    (hf : Sheet.ArenaWindow R h f c 0 h₀ (gi g₀))
    (hp : Pin rho locus cap g₀ h₀ (gi g₀)) :
    LocalPin rho cap g h f locus := by
  intro y hy z hn
  obtain ⟨s, p, he⟩ := hp y hy
  have h := transfer_probe_of_agrees hr ht ha hw hm hb hf (.const s)
    (hn.map (continuous_apply 0).continuousAt)
    ((hn.map continuous_sp.continuousAt).prodMk (.const p)) he
  filter_upwards [h] with _ hi using ⟨s, p, hi⟩

omit [Sheet.GentleTransferAPI] [ChangeAPI] [LensAPI]

@[expose] def ZLimit (L : Hy (Set (V 3))) (locus : Set (V 3)) : Prop :=
  ∀ (z : Hy (V 4)) y, y ∈ X → Near (𝓝 y) z → Ev (z ∈ zone L) → y ∈ zone locus

omit [Sheet.BasinAPI] [Sheet.LabelAPI] in
lemma zLimit_const (hk : IsCompact locus) : ZLimit locus locus :=
  fun _ _ hy hn => limit_zone hk hy hn

lemma pin_centers (hzl : ZLimit L locus)
    (hc : Centers fun τ => LocalPin rho cap (dilate (exp τ) g)
      (h.shift (-τ)) (Bichar.shift (-τ) f) locus) :
    Ev (Pin rho L cap g h f) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨τ, hp, y, hy, hn⟩ := hc z (hz.mono fun hz => domI_subset_X hz.1)
  have hy' := hzl _ y hy hn (hz.mono fun hz =>
    (mem_zone_smul (inv_pos.mpr (exp_pos _))).mpr hz)
  filter_upwards [hp y hy' _ hn] with i hi
  rw [show -τ = -(log (exp τ)) by simp] at hi
  obtain ⟨s, p, he⟩ := hi
  have hh := he.of_dilate (exp_pos τ)
  exact ⟨s - τ, p, by simpa [blow, sp_smul, (exp_pos _).ne'] using hh⟩

lemma pin_echo {p : ℕ} (hp : 0 < p) (hg : Ev (Echo p g))
    (hf : Ev (h.Periodic f (Cyl.shift p)))
    (hzl : ZLimit L locus) (he : LocalPin rho cap g h f locus) :
    Ev (Pin rho L cap g h f) := by
  refine pin_centers hzl (.echo hp fun k y hy z hn => ?_)
  filter_upwards [he y hy z hn, hg, hf] with i hi hg' hf'
  rw [hg'.dilate_shift, show -Cyl.shift (k * p) = (-k) • Cyl.shift p by simp [Cyl.shift_mul],
      Sheet.shift_zsmul hf'.sheet, Sheet.regionShift_zsmul hf'.metric]
  exact hi

end Proof
end

/-!
## Transfer of aperture

For finite cone receivers, choose the window at the emission time on
a reference rail. All other emissions of interest are in the window too.
Receiver times are bounded above in-window; for receivers of unlimited
past age we project their angle forward to the center via sheet dynamics.
All relevant emissions then have the corresponding limit past label,
read on the center section.
-/

section
namespace Proof
namespace Aperture

open Set Filter Ultra Bichar
open scoped Topology Matrix.Norms.Elementwise

/-! ### Setting -/

structure Stop (speed rho : ℝ) (ok : Rule) (δ : ℝ)
    (h : Hy Sheet) (f : Hy Met) (c : Hy Corr)
    (τ : Hy ℝ) (h₀ : Sheet) (f₀ : Met) : Prop where
  window : Sheet.ArenaWindow R h f c τ h₀ f₀
  wide : WideAt speed rho f₀
  seed : I rho ok h₀ f₀
  patch : Spread rho ok h₀ f₀ δ

structure Trail (speed rho : ℝ) (ok : Rule) (δ : ℝ) (ε : Hy ℝ)
    (h : Hy Sheet) (f : Hy Met) (c : Hy Corr) : Prop where
  vel : rho ≤ speed
  pos : 0 < rho
  small : rho < 0.001
  cont : Continuous (Function.uncurry ok)
  margin : Near (𝓝 δ) ε
  nonneg : Ev (0 ≤ ε)
  target : Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c)
  models : ∀ τ : Hy ℝ, ∃ h₀ f₀, Stop speed rho ok δ h f c τ h₀ f₀

structure Here (speed rho : ℝ) (ok : Rule) (δ : ℝ) (ε : Hy ℝ)
    (h : Hy Sheet) (f : Hy Met) (c : Hy Corr)
    (τ : Hy ℝ) (h₀ : Sheet) (f₀ : Met) : Prop extends
    Trail speed rho ok δ ε h f c, Stop speed rho ok δ h f c τ h₀ f₀

variable {speed rho δ : ℝ} {ok : Rule} {ε : Hy ℝ}
  {h : Hy Sheet} {f : Hy Met} {c : Hy Corr}
  {s t d τ : Hy ℝ} {s₀ t₀ d₀ : ℝ} {x p : Hy (V 3)} {x₀ p₀ : V 3}
  {y : Hy (V 4)} {h₀ : Sheet} {f₀ : Met}

lemma unit_ne (hx : rad x₀ = 1) : x₀ ≠ 0 := rad_pos_iff.mp (by simp [hx])

lemma nr {n : ℕ} {x : Hy (V n)} {y : V n} (h : Near (𝓝 y) x) :
    Near (𝓝 (rad y)) (rad x) :=
  h.map continuous_rad.continuousAt

namespace Trail

variable (b : Trail speed rho ok δ ε h f c)
include b

lemma here (τ : Hy ℝ) : ∃ h₀ f₀, Here speed rho ok δ ε h f c τ h₀ f₀ := by
  obtain ⟨h₀, f₀, hs⟩ := b.models τ
  exact ⟨h₀, f₀, b, hs⟩

lemma rolls : Sheet.Rolls R h f c := by
  refine ⟨b.target, fun τ => ?_⟩
  obtain ⟨h₀, f₀, hs⟩ := b.models τ
  exact ⟨h₀, f₀, hs.window⟩

lemma δ_nonneg : 0 ≤ δ := isClosed_Ici.mem_of_tendsto b.margin.tendsto b.nonneg

lemma housed : rho < R :=
  b.small.trans (by norm_num [R])

lemma raw : Ev (h.Raw f) := by
  filter_upwards [b.target] with _ ht
  obtain ⟨_, _, ha, -⟩ := ht
  exact ha.setting.valid.raw

lemma width : Ev (WideAt speed rho f) := by
  refine transfer_wide fun z x hx hn => ?_
  obtain ⟨h₀, f₀, a⟩ := b.models (z 0)
  obtain ⟨_, hu, hw⟩ := a.window.window
  have hx' : tx 0 x ∈ shell 0 R :=
    ⟨rad_nonneg _, by simpa using hx.trans b.housed.le⟩
  refine ⟨f₀, 0, a.wide, ?_⟩
  have hg := (hw.weak.metric _ (hu hx')).near (near_tx (.const 0) hn)
  simpa [shift, ← tx_add] using! hg

variable [Sheet.GentleTransferAPI]

lemma rail : Ev (∀ x, rad x ≤ rho → h.Rail f R x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀, hx₀, hn⟩ := (isCompact_rad_le rho).exists_near hx
  refine Sheet.transfer_rail c hn b.target fun τ => ?_
  obtain ⟨h₀, f₀, a⟩ := b.models τ
  exact ⟨h₀, f₀, a.window, a.seed.rail x₀ hx₀⟩

end Trail

/-- A converging start in the window. -/
structure Start (rho : ℝ) (τ s : Hy ℝ) (x p : Hy (V 3)) (s₀ : ℝ) (x₀ p₀ : V 3) : Prop where
  ns : Near (𝓝 s₀) (s - τ)
  nx : Near (𝓝 x₀) x
  np : Near (𝓝 p₀) p
  inside : rad x₀ ≤ rho
  unit : rad p₀ = 1

lemma start_center (hx : Ev (rad x ≤ rho)) (hp : Ev (rad p = 1)) (τ : Hy ℝ) :
    ∃ x₀ p₀, Start rho τ τ x p 0 x₀ p₀ := by
  obtain ⟨x₀, hx₀, nx⟩ := (isCompact_rad_le rho).exists_near hx
  obtain ⟨p₀, hp₀, np⟩ := (isCompact_rad_eq 1).exists_near hp
  exact ⟨x₀, p₀, by simpa using Near.const (0 : ℝ), nx, np, hx₀, hp₀⟩

lemma start_near (nx : Near (𝓝 x₀) x) (hx : rad x₀ ≤ rho)
    (hs : Ev (|s - τ| ≤ 1)) (hp : Ev (rad p = 1)) :
    ∃ s₀ p₀, Start rho τ s x p s₀ x₀ p₀ ∧ |s₀ - 0| ≤ 1 := by
  obtain ⟨s₀, hs₀, ns⟩ := isCompact_Icc.exists_near (hs.mono fun h => abs_le.mp h)
  obtain ⟨p₀, hp₀, np⟩ := (isCompact_rad_eq 1).exists_near hp
  exact ⟨s₀, p₀, ⟨ns, nx, np, hx, hp₀⟩, by simpa using abs_le.mpr hs₀⟩

namespace Here

variable (a : Here speed rho ok δ ε h f c τ h₀ f₀)
include a

lemma score (z : Start rho τ s x p s₀ x₀ p₀)
    (hs : δ < ok x₀ (-p₀)) :
    Ev (ε < ok x (-p)) :=
  a.margin.tendsto.eventually_lt
    ((a.cont.tendsto _).comp (z.nx.tendsto.prodMk_nhds z.np.tendsto.neg)) hs

lemma incidence (z : Start rho τ s x p s₀ x₀ p₀)
    (hd : Near (𝓝 d₀) d) (hi : Ev (Incidence f R d (tx s x) p y))
    (nt : Near (𝓝 t₀) (y 0 - τ)) :
    ∃ v, Near (𝓝 v) (sp y) ∧ Incidence f₀ R d₀ (tx s₀ x₀) p₀ (tx t₀ v) := by
  obtain ⟨_, hu, hw⟩ := a.window.window
  have ht : Ev (Through (shift τ f) (shell 0 R) (s - τ) (x, p) (y 0 - τ)) := by
    filter_upwards [hi] with i hi'
    rw [through_shift (W := shell 0 R) _ (by simp [shell, sp_add])]
    simpa using hi'.through
  have ne := z.nx.prodMk z.np
  have hc : IsClosed (shell 0 R) :=
    isClosed_Icc.preimage (continuous_rad.comp (spCLM 3).continuous)
  have ht₀ := Sheet.GentleProof.through_limit hc subset_rfl
    (fun _ hv => hw.weak.regular _ (hu hv)) hw.weak.op hu ht (unit_ne z.unit)
    z.ns ne nt (fun _ hl _ nr =>
      near_tx nr (ray_near hw.weak.toLite z.ns ne nr hl).fst)
  have nr := ray_near hw.weak.toLite z.ns ne nt (ht₀.mono hu)
  refine ⟨_, nr.fst.congr ?_, z.unit, ?_, by simpa, by simp⟩
  · filter_upwards [hi] with _ hi'
    simpa [ray_shift] using hi'.pos
  · rw [tx_zero, tx_zero]
    refine isClosed_Ici.mem_of_tendsto (hd.tendsto.mul (nt.tendsto.sub z.ns.tendsto)) ?_
    filter_upwards [hi] with _ hi'
    simpa using hi'.sign

variable {v θ : V 3}

lemma gap_angle (nt : Near (𝓝 t₀) (y 0 - τ)) (nv : Near (𝓝 v) (sp y))
    (hn : Near (𝓝 θ) (angle (sp y))) (hθ : rad θ = 1) :
    Near (𝓝 (rad v - h₀.r t₀ θ)) (h.gap y) := by
  have hh := (a.window.tracks.near hθ nt hn).fst
  simp only [sub_add_cancel] at hh
  exact (nr nv).sub hh

lemma r_pos (t : ℝ) (x : V 3) : 0 < h₀.r t x := by
  obtain ⟨_, _, ha⟩ := a.window.arena
  exact (ha.setting.inside t x).1

lemma gap (hv : v ≠ 0)
    (nt : Near (𝓝 t₀) (y 0 - τ)) (nv : Near (𝓝 v) (sp y)) :
    Near (𝓝 (h₀.gap (tx t₀ v))) (h.gap y) := by
  rw [Sheet.gap, RadGraph.gap_tx]
  exact a.gap_angle nt nv (nv.map (contDiffAt_angle (k := 1) hv).continuousAt) (rad_angle _)

lemma gap_le (nt : Near (𝓝 t₀) (y 0 - τ)) (nv : Near (𝓝 v) (sp y))
    (hle : Ev (h.gap y ≤ 0)) : h₀.gap (tx t₀ v) ≤ 0 := by
  by_cases hv : v = 0
  · subst v
    rw [Sheet.gap, RadGraph.gap_tx, rad_zero]
    exact sub_nonpos.mpr (a.r_pos _ _).le
  exact isClosed_Iic.mem_of_tendsto (a.gap hv nt nv).tendsto hle

lemma gap_eq (nt : Near (𝓝 t₀) (y 0 - τ)) (nv : Near (𝓝 v) (sp y))
    (he : Ev (h.gap y = 0)) : v ≠ 0 ∧ h₀.gap (tx t₀ v) = 0 := by
  have hv : v ≠ 0 := by
    obtain ⟨θ, hθ, hn⟩ := (isCompact_rad_eq 1).exists_near
      (x := angle (sp y)) (Eventually.of_forall fun _ => rad_angle _)
    have heq := ((a.gap_angle nt nv hn hθ).congr he).unique (.const 0)
    exact rad_pos_iff.mp ((sub_eq_zero.mp heq).symm ▸ a.r_pos _ _)
  exact ⟨hv, ((a.gap hv nt nv).congr he).unique (.const 0)⟩

variable [Sheet.GentleTransferAPI]

lemma tail (z : Start rho τ s x p s₀ x₀ p₀) :
    Sheet.Tail R h f c τ h₀ f₀ s (x, p) s₀ (x₀, p₀) :=
  a.rolls.tail a.window z.ns (z.nx.prodMk z.np)
    ((nr z.nx).ev (Iic_mem_nhds (z.inside.trans_lt a.housed)))
    (unit_ne z.unit)

lemma short (z : Start rho τ s x p s₀ x₀ p₀)
    (hi : Ev (Incidence f R d (tx s x) p y)) :
    ¬Near atTop (y 0 - τ) := by
  have hz := a.seed.rail x₀ z.inside s₀
  have ht := (a.tail z).short (Sheet.GentleProof.of_gap_ne hz.gap.ne)
  exact fun hn => ht (y 0) hn (hi.mono fun h => by simpa using h.through)

lemma age (z : Start rho τ s x p s₀ x₀ p₀)
    (hi : Ev (Incidence f R d (tx s x) p y)) :
    Near atBot (y 0 - τ) ∨ ∃ t, Near (𝓝 t) (y 0 - τ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ¬ Ev (b ≤ y 0 - τ) :=
    not_forall.mp fun h => a.short z hi (tendsto_atTop.mpr h)
  rcases bot_or_limit (.const b) ((ev_not.mpr hb).mono fun h => le_of_not_ge h)
      with h | ⟨t, _, hn⟩
  · exact .inl h
  · exact .inr ⟨t, hn⟩

variable [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]

omit [Sheet.GentleTransferAPI] in
lemma to_center (z : Start rho τ s x p s₀ x₀ p₀)
    {u : Hy (V 3)} (hn : Near (𝓝 (h₀.label f₀ s₀ (x₀, p₀))) u) :
    Near (𝓝 (h₀.labelAt f₀ s₀ (x₀, p₀) 0)) (h.step f s u τ) := by
  obtain ⟨U, _, hw⟩ := a.window.window
  have tw : Sheet.TracksWindow f c h τ f₀ h₀ U := ⟨hw, a.raw, a.window.tracks⟩
  obtain ⟨_, _, hA⟩ := a.window.arena
  have hr := hA.labeling.label_unit (hA.approaches s₀ (e := (x₀, p₀))
    (z.inside.trans a.housed.le) (unit_ne z.unit))
  simpa [Sheet.labelAt] using tw.stepTracks.near_step hr z.ns hn (.const 0)

lemma label (z : Start rho τ s x p s₀ x₀ p₀) :
    Near (𝓝 (h₀.labelAt f₀ s₀ (x₀, p₀) 0)) (h.labelAt f s (x, p) τ) :=
  a.to_center z (a.tail z).label

lemma far (z : Start rho τ s x p s₀ x₀ p₀)
    (hi : Ev (Incidence f R d (tx s x) p y))
    (nt : Near atBot (y 0 - τ)) :
    Near (𝓝 (h₀.labelAt f₀ s₀ (x₀, p₀) 0))
      (h.step f (y 0) (angle (sp y)) τ) := by
  refine (a.to_center z ((a.tail z).project (y 0) nt)).congr ?_
  filter_upwards [a.raw, hi] with _ hr hi'
  have he := hi'.pos
  rw [tx_zero, sp_tx] at he
  rw [Sheet.project, hr.step_comp, ← he]
  rfl

end Here

namespace Trail

variable [Sheet.GentleTransferAPI] (b : Trail speed rho ok δ ε h f c)
include b

lemma incoming : Ev (∀ s x, rad x ≤ rho → ∀ p, rad p = 1 →
    rad (h.label f s (x, p) - p) < 0.000001) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨_, _, a⟩ := b.here s
  obtain ⟨_, _, z⟩ := start_center hx hp s
  exact (nr ((a.tail z).label.sub z.np)).open isOpen_Iio
    (a.seed.incoming _ _ z.inside _ z.unit)

lemma outgoing : Ev (∀ z, rad (sp z) ≤ rho → ∀ p y, Incidence f R 1 z p y → h.gap y = 0 →
    rad (angle (sp y) + p) < 0.000001) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hx => ev_forall.mpr fun p =>
    ev_forall.mpr fun y => ev_imp.mpr fun hi => ev_imp.mpr fun hg => ?_
  obtain ⟨_, _, a⟩ := b.here (z 0)
  obtain ⟨_, _, u⟩ := start_center hx (hi.mono fun h => h.unit) (z 0)
  have hi' : Ev (Incidence f R 1 (tx (z 0) (sp z)) p y) := by simpa
  rcases a.age u hi' with hf | ⟨t, nt⟩
  · exfalso
    have hu : Ev False := by
      filter_upwards [hi, hf.ev (eventually_lt_atBot 0)] with _ h k
      exact k.not_ge (by simpa using h.sign)
    exact ev_const.mp hu
  obtain ⟨v, nv, hi₀⟩ := a.incidence u (.const 1) hi' nt
  obtain ⟨hv, hg₀⟩ := a.gap_eq nt nv hg
  have hb := a.seed.outgoing _ (by simpa using u.inside) _ _ hi₀ hg₀
  rw [sp_tx] at hb
  exact (nr ((nv.map (contDiffAt_angle (k := 1) hv).continuousAt).add u.np)).open isOpen_Iio hb

end Trail

/-! ### Transfer of patches -/

def Patch (rho δ : ℝ) (Q : V 3 → Prop) : Prop :=
  ∃ x, ∀ x', rad (x' - x) ≤ δ →
    rad x' ∈ Ioo δ (rho - δ) ∧ Q x'

lemma Trail.transferPatch (b : Trail speed rho ok δ ε h f c)
    {Q₀ : V 3 → Prop} {Q : Hy (V 3 → Prop)}
    (h₀ : Patch rho δ Q₀)
    (ht : ∀ (x : Hy (V 3)) (x₀ : V 3), Near (𝓝 x₀) x → rad x₀ < rho → Q₀ x₀ → Ev (Q x)) :
    Ev (Patch rho ε Q) := by
  obtain ⟨v, hv⟩ := h₀
  refine ev_exists.mpr ⟨v, ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
  have hk : Ev (rad (x - v) ≤ δ + 1) := by
    filter_upwards [hx, b.margin.ev (Iic_mem_nhds (lt_add_one δ))] with _ h k using h.trans k
  obtain ⟨u, _, nu⟩ := (isCompact_rad_le _).exists_near hk
  have hu := le_of_tendsto_of_tendsto (nr nu).tendsto b.margin.tendsto hx
  have nx : Near (𝓝 (u + v)) x := by simpa using nu.add (.const v)
  obtain ⟨hi, hq⟩ := hv (u + v) (by simpa)
  exact ev_and.mpr ⟨ev_and.mpr ⟨b.margin.tendsto.eventually_lt (nr nx).tendsto hi.1,
    (nr nx).tendsto.eventually_lt (tendsto_const_nhds.sub b.margin.tendsto) hi.2⟩,
    ht x _ nx (hi.2.trans_le (sub_le_self _ b.δ_nonneg)) hq⟩

def InfTest (ok : Rule) (h : Sheet) (f : Met) (δ t : ℝ) (θ x : V 3) : Prop :=
  ∀ s, |s - t| ≤ 1 → ∀ p, rad p = 1 →
    h.labelAt f s (x, p) t = θ → δ < ok x (-p)

def FinTest (ok : Rule) (f : Met) (δ d : ℝ) (y : V 4) (x : V 3) : Prop :=
  ∀ s p, Incidence f R d (tx s x) p y → δ < ok x (-p) ∧ δ < |y 0 - s|

lemma Stop.inf_patch (a : Stop speed rho ok δ h f c τ h₀ f₀) {θ : V 3} (hθ : rad θ = 1) :
    Patch rho δ (InfTest ok h₀ f₀ δ 0 θ) :=
  a.patch.infinite 0 θ hθ

lemma close_emit [Sheet.ArenaAPI] {P ξ d : ℝ} {y : V 4}
    (hA : h₀.Arena f₀ P R ξ)
    (hr : ∀ x, rad x ≤ rho → h₀.Rail f₀ R x) (hw : WideAt speed rho f₀)
    (hv : rho ≤ speed) (hs : 0 < speed)
    (hd : d = 1 ∨ d = -1) (hy : y ∈ h₀.recvRegion R d)
    (hx : rad x₀ ≤ rho) (hi : Incidence f₀ R d (tx s₀ x₀) p₀ y) :
    |s₀ - emit f₀ R d 0 y| ≤ 1 := by
  have hc : Convex ℝ {x : V 3 | rad x ≤ rho} := by
    intro x hx y hy a b ha hb he
    refine (rad_add_le _ _).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul, he, one_mul])
  have hz : rad (0 : V 3) ≤ rho := (rad_zero.le.trans (rad_nonneg _)).trans hx
  have ht := hA.emit_lip hc hr hs
    (fun x hx t => hw (tx t x) (by simpa using hx)) hd hy hx hz
  have he := hA.emit_eq hd (by simpa using hr _ hx) hi
  rw [sp_tx, tx_zero] at he
  rw [he, sub_zero] at ht
  exact ht.trans ((div_le_iff₀ hs).mpr (by simpa using hx.trans hv))

def Close (rho : ℝ) (f : Hy Met) (d τ : Hy ℝ) (y : Hy (V 4)) : Prop :=
  Ev (∀ s x p, rad x ≤ rho → Incidence f R d (tx s x) p y → |s-τ| ≤ 1)

namespace Here

variable (a : Here speed rho ok δ ε h f c τ h₀ f₀)
include a

lemma finite_patch (hc : Close rho f d τ y)
    {Q : V 3 → Prop} (hp : Patch rho δ Q)
    (ht : ∀ (s : Hy ℝ) (x p : Hy (V 3)) s₀ x₀ p₀,
      Start rho τ s x p s₀ x₀ p₀ → |s₀-0| ≤ 1 → Q x₀ →
      Ev (Incidence f R d (tx s x) p y) →
      δ < ok x₀ (-p₀) ∧ Ev (ε < |y 0 - s|)) :
    Ev (Patch rho ε (FinTest ok f ε d y)) := by
  refine a.transferPatch hp (fun x x₀ nx hx hq =>
    ev_forall.mpr fun s => ev_forall.mpr fun p => ev_imp.mpr fun hi => ?_)
  have hs : Ev (|s-τ| ≤ 1) := by
    filter_upwards [hc, hi, (nr nx).ev (Iic_mem_nhds hx)] with _ hc' hi' hx'
    exact hc' _ _ _ hx' hi'
  obtain ⟨_, _, z, hz⟩ := start_near nx hx.le hs (hi.mono fun h => h.unit)
  obtain ⟨h1, h2⟩ := ht _ _ _ _ _ _ z hz hq hi
  exact ev_and.mpr ⟨a.score z h1, h2⟩

lemma finite_near (hc : Close rho f d τ y)
    (hd : Near (𝓝 d₀) d) (hd₀ : |d₀| = 1)
    (nt : Near (𝓝 t₀) (y 0 - τ)) {v : V 3} (nv : Near (𝓝 v) (sp y))
    (hv : tx t₀ v ∈ h₀.recvRegion R d₀) (hg : h₀.gap (tx t₀ v) ≤ 0) :
    Ev (Patch rho ε (FinTest ok f ε d y)) := by
  have hp : Patch rho δ (FinTest ok f₀ δ d₀ (tx t₀ v)) :=
    a.patch.finite d₀ hd₀ _ hv hg
  refine a.finite_patch hc hp ?_
  intro s x p s₀ x₀ p₀ z _ hq hi
  obtain ⟨v', nv', hi₀⟩ := a.incidence z hd hi nt
  obtain rfl := nv'.unique nv
  obtain ⟨h1, h2⟩ := hq _ _ hi₀
  rw [tx_zero] at h2
  refine ⟨h1, ?_⟩
  simpa using! a.margin.tendsto.eventually_lt (nt.tendsto.sub z.ns.tendsto).abs h2

variable [Sheet.GentleTransferAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]

lemma finite_far (hc : Close rho f d τ y)
    (nt : Near atBot (y 0 - τ)) :
    Ev (Patch rho ε (FinTest ok f ε d y)) := by
  obtain ⟨θ, hθ, hn⟩ := (isCompact_rad_eq 1).exists_near
    (x := h.step f (y 0) (angle (sp y)) τ) (Eventually.of_forall fun _ => Sheet.rad_step ..)
  refine a.finite_patch hc (a.inf_patch hθ) ?_
  intro s x p s₀ x₀ p₀ z hs hq hi
  refine ⟨hq s₀ hs p₀ z.unit ((a.far z hi nt).unique hn), ?_⟩
  have hm := z.ns.sub a.margin
  filter_upwards [hm.ev (lt_mem_nhds (sub_one_lt _)),
    nt.ev (eventually_le_atBot (s₀ - δ - 1))] with _ hm' nt'
  exact lt_of_lt_of_le (by linarith) (neg_le_abs (y 0 - s))

lemma infinite {θ : Hy (V 3)} (hθ : Ev (rad θ = 1)) :
    Ev (Patch rho ε (InfTest ok h f ε τ θ)) := by
  obtain ⟨θ₀, hθ₀, hn⟩ := (isCompact_rad_eq 1).exists_near hθ
  refine a.transferPatch (a.inf_patch hθ₀) (fun x x₀ nx hx hq =>
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun p =>
    ev_imp.mpr fun hp => ev_imp.mpr fun he => ?_)
  obtain ⟨_, _, z, hz⟩ := start_near nx hx.le hs hp
  exact a.score z (hq _ hz _ z.unit (((a.label z).congr he).unique hn))

end Here

namespace Trail

variable [Sheet.GentleTransferAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]
  [Sheet.ArenaAPI]
variable (b : Trail speed rho ok δ ε h f c)
include b

lemma finite (hd : Ev (|d| = 1)) (hy : Ev (y ∈ h.recvRegion R d)) (hg : Ev (h.gap y ≤ 0)) :
    Ev (Patch rho ε (FinTest ok f ε d y)) := by
  let τ : Hy ℝ := emit f R d 0 y
  have hz : rad (0 : V 3) ≤ rho := by simpa using b.pos.le
  have hi : Ev (Incidence f R d (tx τ 0) (aim f R d 0 y) y) := by
    filter_upwards [b.target, b.rail, hd, hy] with _ ht hr hd' hy'
    obtain ⟨_, _, ha, -⟩ := ht
    exact ha.incidence ((abs_eq zero_le_one).mp hd') (hr _ hz) hy'
  have hc : Close rho f d τ y := by
    filter_upwards [b.target, b.rail, b.width, hd, hy] with _ ht hr hw hd' hy' s x p hx hi'
    obtain ⟨_, _, ha, -⟩ := ht
    exact close_emit ha hr hw b.vel (b.pos.trans_le b.vel)
       ((abs_eq zero_le_one).mp hd') hy' hx hi'
  obtain ⟨_, _, a⟩ := b.here τ
  obtain ⟨_, _, z⟩ := start_center (ev_const.mpr hz) (hi.mono fun h => h.unit) τ
  rcases a.age z hi with nt | ⟨t₀, nt⟩
  · exact a.finite_far hc nt
  obtain ⟨d₀, hd₀, nd⟩ := (isCompact_sphere (0 : ℝ) 1).exists_near
    (x := d) (by simpa using hd)
  have hd₀' : |d₀| = 1 := by simpa using hd₀
  obtain ⟨v, nv, hi₀⟩ := a.incidence z nd hi nt
  refine a.finite_near hc nd hd₀' nt nv ?_ (a.gap_le nt nv hg)
  obtain ⟨_, _, ha⟩ := a.window.arena
  exact ha.recv ((abs_eq zero_le_one).mp hd₀')
    (by simpa using a.seed.rail _ z.inside) hi₀

lemma spread : Ev (Spread rho ok h f ε) := by
  have hf : Ev (∀ d : ℝ, |d| = 1 → ∀ y ∈ h.recvRegion R d, h.gap y ≤ 0 →
      Patch rho ε (FinTest ok f ε d y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hd => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hy => ev_imp.mpr (b.finite hd hy)
  have hi : Ev (∀ t θ, rad θ = 1 → Patch rho ε (InfTest ok h f ε t θ)) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun _ => ev_imp.mpr fun hθ => ?_
    obtain ⟨_, _, a⟩ := b.here t
    exact a.infinite hθ
  filter_upwards [hf, hi] with _ hf' hi' using ⟨hf', hi'⟩

lemma transfer : Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f ε) := by
  filter_upwards [b.width, b.rail, b.outgoing, b.incoming, b.spread, b.nonneg]
    with _ hw hr ho hi hs hε
  exact ⟨hw, ⟨hr, ho, hi, hs.mono hε⟩, hs⟩

end Trail

end Aperture
end Proof
end

/-! ### Time translation -/

section

open Bichar

variable {speed rho δ : ℝ} {ok : Rule} {h : Sheet} {f : Met}

lemma WideAt.shift (hw : WideAt speed rho f) (a : ℝ) : WideAt speed rho (Bichar.shift a f) :=
  fun z hz => hw (z + tx a 0) (by simpa [sp_add] using hz)

variable [Sheet.BasinAPI]

lemma Spread.shift (hs : Spread rho ok h f δ) (a : ℝ) :
    Spread rho ok (h.shift a) (Bichar.shift a f) δ where
  finite d hd y hy hg := by
    have hy' : y + tx a 0 ∈ h.recvRegion R d := by
      simpa [Sheet.recvRegion, shell, sp_add, Sheet.shift_gap] using hy
    rw [Sheet.shift_gap] at hg
    obtain ⟨x, hx⟩ := hs.finite d hd _ hy' hg
    refine ⟨x, fun x' hx' => ⟨(hx x' hx').1, ?_⟩⟩
    intro s p hi
    rw [Sheet.incidence_shift, ← tx_add, add_zero] at hi
    simpa using (hx x' hx').2 (s + a) p hi
  infinite t θ hθ := by
    obtain ⟨x, hx⟩ := hs.infinite (t + a) θ hθ
    refine ⟨x, fun x' hx' => ⟨(hx x' hx').1, ?_⟩⟩
    intro s hs p hp he
    rw [Sheet.labelAt, Sheet.label_shift, Sheet.GentleProof.step_shift] at he
    exact (hx x' hx').2 (s + a) (by simpa) p hp he

lemma I.shift (hi : I rho ok h f) (a : ℝ) : I rho ok (h.shift a) (Bichar.shift a f) where
  rail x hx := (Sheet.rail_shift ..).mpr (hi.rail x hx)
  outgoing z hz p y hy hg := by
    rw [Sheet.incidence_shift] at hy
    rw [Sheet.shift_gap] at hg
    simpa [sp_add] using hi.outgoing _ (by simpa [sp_add] using hz) _ _ hy hg
  incoming s x hx p hp := by
    rw [Sheet.label_shift]
    exact hi.incoming _ x hx p hp
  spread := hi.spread.shift a

end

/-! ### General transfer result -/

section
namespace Proof

open Bichar Ultra
open scoped Topology

variable [Sheet.GentleTransferAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]
  [Sheet.ArenaAPI]
variable {speed rho : ℝ} {ok : Rule} {locus : Set (V 3)} {δ : ℝ}
  {h : Hy Sheet} {f : Hy Met}

lemma transfer_margin (c : Hy Corr) {ε : Hy ℝ}
    (hvel : rho ≤ speed) (hb : Base rho ok locus) (hm : Near (𝓝 δ) ε) (hε : Ev (0 ≤ ε))
    (ht : Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ f₀, Sheet.ArenaWindow R h f c τ h₀ f₀ ∧
      WideAt speed rho f₀ ∧ I rho ok h₀ f₀ ∧ Spread rho ok h₀ f₀ δ) :
    Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f ε) := by
  refine Aperture.Trail.transfer ⟨hvel, hb.pos, hb.small, hb.cont, hm, hε, ht, fun τ => ?_⟩
  obtain ⟨h₀, f₀, ha, hw, hi, hs⟩ := hf τ
  exact ⟨h₀, f₀, ha, hw, hi, hs⟩

lemma transfer_spread (c : Hy Corr)
    (hvel : rho ≤ speed) (hb : Base rho ok locus) (hδ : 0 ≤ δ)
    (ht : Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ f₀, Sheet.ArenaWindow R h f c τ h₀ f₀ ∧
      WideAt speed rho f₀ ∧ I rho ok h₀ f₀ ∧ Spread rho ok h₀ f₀ δ) :
    Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f δ) :=
  transfer_margin c hvel hb (.const δ) (ev_const.mpr hδ) ht hf

end Proof
end

/-! ## Putting transfer together -/

section
namespace Proof

open Set Filter Ultra Bichar Cyl Real
open scoped Topology Matrix.Norms.Elementwise

variable {speed rho cap P δ : ℝ} {ok : Rule} {locus : Set (V 3)} {g : Hy Fabric}
  {h : Hy Sheet} {f : Hy Met} {c d : Hy Corr} {h₀ : Sheet} {f₀ : Met}

private lemma corr_add (d : Corr) (a b : ℝ) :
    (d.shift a).shift b = d.shift (b + a) := by simp only [Corr.shift, shift_shift]

private lemma shift_window {a b : Hy ℝ} (hw : Sheet.ArenaWindow R h f c (b + a) h₀ f₀) :
    Sheet.ArenaWindow R (h.shift a) (Bichar.shift a f) (c.shift a) b h₀ f₀ := by
  obtain ⟨U, hu, hw'⟩ := hw.window
  refine ⟨⟨⟨U, hu, hw'.valid, hw'.inside, ?_⟩, ?_⟩, hw.arena⟩
  · simpa only [shift_shift, corr_add] using hw'.weak
  · simpa only [Sheet.Tracks, ← Sheet.corrected_shift, ← Sheet.shift_add, add_comm]
      using hw.tracks

private lemma shift_rolls [Sheet.BasinAPI] (hr : Sheet.Rolls R h f c) (a : Hy ℝ) :
    Sheet.Rolls R (h.shift a) (Bichar.shift a f) (c.shift a) := by
  constructor
  · filter_upwards [hr.target] with _ ha
    obtain ⟨P, ξ, hh, hc⟩ := ha
    exact ⟨P, ξ, hh.arena_shift _, by rw [corr_add, add_comm, ← corr_add, hc]⟩
  intro b
  obtain ⟨h₀, f₀, hw⟩ := hr.freeze (b + a)
  exact ⟨h₀, f₀, shift_window hw⟩

@[expose] def Fixed (h : Hy Sheet) (f : Hy Met) (c : Hy Corr) (P : ℝ) : Prop :=
  Ev (∃ ξ, h.Arena f P R ξ ∧ c.shift P = c)

namespace Fixed

lemma target (ht : Fixed h f c P) :
    Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c) :=
  ht.mono fun ht' => ⟨_, ht'⟩

lemma periodic (ht : Fixed h f c P) :
    Ev (h.Periodic f P) :=
  ht.mono fun ⟨_, hh, _⟩ => hh.setting.periodic

lemma self {ξ : ℝ} (ha : h₀.Arena f₀ P R ξ) : Fixed h₀ f₀ Corr.unit P :=
  ev_const.mpr ⟨ξ, ha, rfl⟩

variable [Sheet.ArenaWindowAPI]

lemma recenter (ht : Fixed h f c P) (hw : Sheet.ArenaWindow R h f c 0 h₀ f₀)
    (τ : Hy ℝ) :
    ∃ a : ℝ, Sheet.ArenaWindow R h f c τ (h₀.shift a) (Bichar.shift a f₀) := by
  apply hw.recenter
  refine ⟨P, ht.mono ?_⟩
  exact fun ⟨_, hh, hc⟩ => ⟨_, le_rfl, hh.setting.valid, hh.setting.periodic, hc⟩

lemma rolls (ht : Fixed h f c P) (hw : Sheet.ArenaWindow R h f c 0 h₀ f₀) :
    Sheet.Rolls R h f c where
  target := ht.target
  freeze τ := by
    obtain ⟨_, ha⟩ := ht.recenter hw τ
    exact ⟨_, _, ha⟩

end Fixed

variable [Sheet.ArenaWindowAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]

section

variable [Sheet.ArenaAPI] [Sheet.RayAPI]

lemma fixed_margin {ε : Hy ℝ} (hvel : rho ≤ speed) (hb : Base rho ok locus) (hm : Near (𝓝 δ) ε)
    (hε : Ev (0 ≤ ε))
    (ht : Fixed h f c P) (hw : Sheet.ArenaWindow R h f c 0 h₀ f₀)
    (hw₀ : WideAt speed rho f₀) (hi : I rho ok h₀ f₀) (hs : Spread rho ok h₀ f₀ δ) :
    Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f ε) := by
  refine transfer_margin c hvel hb hm hε ht.target fun τ => ?_
  obtain ⟨a, ha⟩ := ht.recenter hw τ
  exact ⟨_, _, ha, hw₀.shift a, hi.shift a, hs.shift a⟩

lemma exists_spread {ξ : ℝ} (hi : I rho ok h₀ f₀) (hvel : rho ≤ speed) (hb : Base rho ok locus)
    (ha : h₀.Arena f₀ P R ξ) (hw : WideAt speed rho f₀) :
    ∃ δ > 0, Spread rho ok h₀ f₀ δ := by
  suffices ∀ᶠ δ in 𝓝[>] 0, Spread rho ok h₀ f₀ δ from
    ((eventually_mem_nhdsWithin.and this).exists)
  refine eventually_iff_near.mpr fun ε hε => ?_
  have hp : Ev (0 < ε) := hε.mem self_mem_nhdsWithin
  have h := fixed_margin hvel hb (hε.mono nhdsWithin_le_nhds)
    (hp.mono fun hx => hx.le) (Fixed.self ha) ha.fixed hw hi hi.spread
  exact h.mono fun hx => hx.2.2

end

variable [ChangeAPI] [LensAPI] {g₀ : Fabric}

lemma probe_open {ξ : ℝ} (hr : rho < 0.001)
    (hg : Gate cap g₀) (hb : Cyl.Base g₀) (ha : h₀.Arena (gi g₀) P R ξ) (hh : AboveTube h₀) :
    IsOpen {a : ℝ × ℝ × Phase | Probe rho cap g₀ h₀ (gi g₀) a.1 a.2.1 a.2.2} := by
  refine isOpen_iff_mem_nhds.mpr fun a hp => eventually_iff_near.mpr fun z hz => ?_
  have hm : Match cap g₀ Corr.unit g₀ :=
    ⟨hg, X, stage_subset, weak_self isOpen_X hg.live⟩
  exact transfer_probe hr (ev_const.mpr ⟨hg, hb, hh, linked_unit⟩)
    ((Fixed.self ha).rolls ha.fixed) hm hb ha.fixed hz.fst hz.snd.fst hz.snd.snd hp

lemma pin_fixed {L : Hy (Set (V 3))} {p : ℕ}
    (hr : rho < 0.001) (hz : ZLimit L locus) (hp : 0 < p)
    (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
    (he : Ev (Echo p g)) (ha : Ev (Agrees f g))
    (hw : Fixed h f c (Cyl.shift p))
    (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
    (hf : Sheet.ArenaWindow R h f c 0 h₀ (gi g₀))
    (hs : Pin rho locus cap g₀ h₀ (gi g₀)) :
    Ev (Pin rho L cap g h f) :=
  pin_echo hp he hw.periodic hz (local_pin hr ht ha (hw.rolls hf) hm hb hf hs)

omit [Sheet.ArenaWindowAPI] in
lemma transfer_pin {rho cap : ℝ} {locus : Set (V 3)}
    {g : Hy Fabric} {h : Hy Sheet} (c d : Hy Corr)
    (hr : rho < 0.001) (hk : IsCompact locus)
    (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
    (ha : Ev (∃ P ξ, h.Arena (gi g) P R ξ ∧ c.shift P = c))
    (hf : ∀ τ : Hy ℝ, ∃ g₀ h₀, Match cap (dilate (exp τ) g) (d.dilate (exp τ)) g₀ ∧
      Cyl.Base g₀ ∧ Sheet.ArenaWindow R h (gi g) c (-τ) h₀ (gi g₀) ∧
      Pin rho locus cap g₀ h₀ (gi g₀)) :
  Ev (Pin rho locus cap g h (gi g)) := by
  have hw : Sheet.Rolls R h (gi g) c := by
    refine ⟨ha, fun τ => ?_⟩
    obtain ⟨g₀, h₀, -, -, hf', -⟩ := hf (-τ)
    exact ⟨h₀, gi g₀, by simpa using hf'⟩
  refine pin_centers (zLimit_const hk) (.of_all fun τ => ?_)
  obtain ⟨g₀, h₀, hm, hb, hf', hp⟩ := hf τ
  refine local_pin hr ?_ ?_ (shift_rolls hw (-τ)) hm hb (shift_window ?_) hp
  · filter_upwards [ht] with i ht'
    obtain ⟨hg, hb', hh, hl⟩ := ht'
    have he := exp_pos τ
    exact ⟨hg.dilate he, hb'.dilate he, fun _ _ => hh _ _, by simpa using hl.dilate he⟩
  · refine Eventually.of_forall fun i => ?_
    simpa only [gi_dilate (exp_pos _), log_exp] using Agrees.self (dilate (exp τ) g)
  · simpa using hf'

theorem sectorAPI [Sheet.RayAPI] [Sheet.ArenaAPI] : API where
  transfer_round := transfer_round
  transfer_round_fixed := transfer_round_fixed
  transfer_wide_fixed := transfer_wide_fixed
  transfer_spread := transfer_spread
  transfer_spread_fixed hvel hb hδ := fixed_margin hvel hb (.const _) (ev_const.mpr hδ)
  exists_spread := exists_spread
  transfer_exit := transfer_exit
  transfer_cone := transfer_cone
  transfer_cone_fixed := transfer_cone_fixed
  earlier := earlier
  through_past := through_past
  probe_congr := probe_congr
  probe_open := probe_open
  transfer_probe := transfer_probe
  transfer_pin := transfer_pin
  transfer_pin_fixed hr hk hp ht :=
    pin_fixed hr (zLimit_const hk) hp
      (ht.mono fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (ht.mono fun h => h.2.2.2.2)
      (Eventually.of_forall fun _ => Agrees.self _)

end Proof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sector.Proof.sectorAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector
