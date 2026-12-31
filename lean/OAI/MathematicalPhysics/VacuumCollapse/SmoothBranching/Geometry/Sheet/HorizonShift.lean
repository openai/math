module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Shift and repeat

Windows can be translated by arbitrary bounded time displacements. In a periodic
setting they can also be moved by any internal number of periods. As a result, for
instance, if period is bounded it suffices to have the comparison at one center.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open Bichar Ultra _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {g₀ : Met} {h₀ : Sheet} {U : Set (V 4)}

lemma InRegion.shift (hi : h₀.InRegion U) (a : ℝ) :
    (h₀.shift a).InRegion (shiftRegion a U) := by
  intro s x hx
  change (h₀.shift a).pt s x + tx a 0 ∈ U
  rw [pt, shift_phase, tx_shift]
  exact hi _ _ hx

variable {g : Hy Met} {c : Hy Corr} {h guide : Hy Sheet}
  {τ τ' a : Hy ℝ} {k : ℕ} {high : Prop} {a₀ : ℝ}

section
variable [RayAPI]

lemma Window.shift (hw : Window g c τ g₀ h₀ U) (ha : Near (𝓝 a₀) a) :
    Window g c (a+τ) (Bichar.shift a₀ g₀) (h₀.shift a₀) (shiftRegion a₀ U) where
  valid := hw.valid.shift _
  inside := hw.inside.shift _
  weak := by
    simpa only [shift_shift, Corr.shift_shift] using hw.weak.shift ha.tendsto

lemma TracksWindow.shift (hw : TracksWindow g c h τ g₀ h₀ U) (ha : Near (𝓝 a₀) a) :
    TracksWindow g c h (a+τ) (Bichar.shift a₀ g₀) (h₀.shift a₀) (shiftRegion a₀ U) :=
  ⟨hw.toWindow.shift ha, hw.raw, hw.tracks.shift ha⟩

lemma Model.shift (hm : Model k high g c guide τ g₀ h₀ U) (ha : Near (𝓝 a₀) a) :
    Model k high g c guide (a+τ) (Bichar.shift a₀ g₀) (h₀.shift a₀)
      (shiftRegion a₀ U) where
  toWindow := hm.toWindow.shift ha
  periodic := hm.periodic.imp fun _ hp => hp.shift _
  locates := hm.locates.shift ha
  regular y hy := by
    have ht := (tendsto_fst.prodMk (tends_translate ha.tendsto 0 y).tendsto).eventually
      (hm.regular _ hy)
    filter_upwards [ht] with z hz
    let : UIdx := z.1
    change ContDiffAt ℝ _ (Bichar.shift (a+τ) g) z.2 ∧
      (c.shift (a+τ)).Regular _ z.2
    rw [← shift_shift, ← Corr.shift_shift]
    exact ⟨hz.1.comp (f := (· + tx a 0)) z.2 (contDiffAt_id.add contDiffAt_const),
      hz.2.of_shift⟩
  higher hh := by
    refine ⟨?_, (hm.higher hh).2⟩
    simpa only [shift_shift] using tends_shift (hm.higher hh).1 ha.tendsto

end

/-! ## Changing representative of a center -/

variable {m : ℕ∞ω}

lemma Tracks.change (ht : Tracks m h τ h₀) (he : Ev (h.shift τ = h.shift τ')) :
    Tracks m h τ' h₀ := by
  intro x hx
  refine (ht x hx).congr ?_ EventuallyEq.rfl
  filter_upwards [tendsto_fst.eventually he] with z hz
  rw [hz]

lemma Locates.change (hl : Locates guide τ h₀) (he : Ev (guide.shift τ = guide.shift τ')) :
    Locates guide τ' h₀ := by
  intro s₀ s hs x hx
  refine (hl s₀ s hs x hx).congr ?_ EventuallyEq.rfl
  filter_upwards [tendsto_fst.eventually he] with z hz
  exact congrArg (fun u : Sheet => u.state (@s z.1,z.2)) hz

lemma Window.change (hw : Window g c τ g₀ h₀ U)
    (hg : Ev (Bichar.shift τ g = Bichar.shift τ' g))
    (hc : Ev (c.shift τ = c.shift τ')) :
    Window g c τ' g₀ h₀ U :=
  ⟨hw.valid, hw.inside, hw.weak.congr hg hc⟩

lemma TracksWindow.change (hw : TracksWindow g c h τ g₀ h₀ U)
    (hg : Ev (Bichar.shift τ g = Bichar.shift τ' g))
    (hc : Ev (c.shift τ = c.shift τ'))
    (hh : Ev (h.shift τ = h.shift τ')) :
    TracksWindow g c h τ' g₀ h₀ U := by
  refine ⟨hw.toWindow.change hg hc, hw.raw, hw.tracks.change ?_⟩
  filter_upwards [hh,hc] with i hh hc
  rw [corrected_shift, corrected_shift, hh, hc]

lemma Model.change (hm : Model k high g c guide τ g₀ h₀ U)
    (hg : Ev (Bichar.shift τ g = Bichar.shift τ' g))
    (hc : Ev (c.shift τ = c.shift τ'))
    (hh : Ev (guide.shift τ = guide.shift τ')) :
    Model k high g c guide τ' g₀ h₀ U where
  toWindow := hm.toWindow.change hg hc
  periodic := hm.periodic
  locates := hm.locates.change hh
  regular y hy := by
    filter_upwards [hm.regular y hy, tendsto_fst.eventually hg, tendsto_fst.eventually hc]
      with z hz hg hc
    rwa [← hg, ← hc]
  higher h := by
    refine ⟨fun y hy => ((hm.higher h).1 y hy).congr ?_ EventuallyEq.rfl, (hm.higher h).2⟩
    filter_upwards [tendsto_fst.eventually hg] with z hz
    rw [hz]

/-! ## Moving by a bounded offset and a multiple of the period -/

section
variable {P : Hy ℝ}

def Move (P τ τ' : Hy ℝ) (a₀ : ℝ) : Prop :=
  ∃ (a : Hy ℝ) (n : Hy ℤ), Near (𝓝 a₀) a ∧ Ev (τ' = a + τ + n•P)

lemma exists_move {C : ℝ} (hp : Ev (P ∈ Ioc 0 C)) (τ τ' : Hy ℝ) :
    ∃ a₀ : ℝ, a₀ ∈ Icc 0 C ∧ Move P τ τ' a₀ := by
  have he : Ev (∃ n : ℤ, τ'-τ + n•P ∈ Icc 0 C) := by
    refine hp.mono fun hp => ?_
    obtain ⟨n,h₁,h₂⟩ := (existsUnique_add_zsmul_mem_Ico hp.1 (τ'-τ) 0).exists
    rw [zero_add] at h₂
    exact ⟨n,h₁,h₂.le.trans hp.2⟩
  obtain ⟨n, hn⟩ := ev_exists.mp he
  obtain ⟨a₀, ha, hm⟩ := near_of_isCompact isCompact_Icc hn
  exact ⟨a₀, ha, _, -n, hm, Ev.of_forall fun {_} => by
    rw [neg_smul, add_right_comm _ _ τ, sub_add_cancel, add_neg_cancel_right]⟩

lemma periodic_corr {c : Corr} {P : ℝ} (hc : c.shift P = c) :
    Function.Periodic c.shift P := by
  intro x
  rw [← Corr.shift_shift, hc]

lemma Follows.move {E : Type*} [TopologicalSpace E]
    {q : Hy (ℝ → E)} {q₀ : ℝ → E}
    (hf : Follows q τ q₀) (hm : Move P τ τ' a₀)
    (hp : Ev (Function.Periodic q P)) :
    Follows q τ' (fun s => q₀ (s+a₀)) := by
  obtain ⟨a,n,ha,he⟩ := hm
  intro s₀ s hs
  apply near_change ((hf.shift ha) s₀ s hs)
  filter_upwards [hp,he] with i hp he
  rw [he, ← add_assoc s _ (n•P), hp.zsmul]

lemma Tracks.move (ht : Tracks m h τ h₀) (hm : Move P τ τ' a₀)
    (hp : Ev (h.shift P = h)) :
    Tracks m h τ' (h₀.shift a₀) := by
  obtain ⟨a,n,ha,he⟩ := hm
  apply (ht.shift ha).change
  filter_upwards [hp,he] with i hp he
  rw [he, (shift_periodic hp).zsmul]

lemma Locates.move (hl : Locates guide τ h₀) (hm : Move P τ τ' a₀)
    (hp : Ev (guide.shift P = guide)) :
    Locates guide τ' (h₀.shift a₀) := by
  obtain ⟨a,n,ha,he⟩ := hm
  apply (hl.shift ha).change
  filter_upwards [hp,he] with i hp he
  rw [he, (shift_periodic hp).zsmul]

variable [RayAPI]

lemma Window.move (hw : Window g c τ g₀ h₀ U) (hm : Move P τ τ' a₀)
    (hg : Ev (Bichar.shift P g = g)) (hc : Ev (c.shift P = c)) :
    Window g c τ' (Bichar.shift a₀ g₀) (h₀.shift a₀) (shiftRegion a₀ U) := by
  obtain ⟨a,n,ha,he⟩ := hm
  apply (hw.shift ha).change
  · filter_upwards [hg,he] with i hg he
    exact he.symm ▸ ((regionShift_periodic hg).zsmul n (a+τ)).symm
  · filter_upwards [hc,he] with i hc he
    exact he.symm ▸ ((periodic_corr hc).zsmul n (a+τ)).symm

lemma TracksWindow.move (hw : TracksWindow g c h τ g₀ h₀ U)
    (hm : Move P τ τ' a₀) (hp : Ev (Repeat g c h P)) :
    TracksWindow g c h τ' (Bichar.shift a₀ g₀) (h₀.shift a₀) (shiftRegion a₀ U) :=
  ⟨hw.toWindow.move hm (hp.mono fun h => h.1.metric) (hp.mono fun h => h.2),
    hw.raw, hw.tracks.move hm (hp.mono fun h => by rw [corrected_shift, h.1.sheet, h.2])⟩

lemma Model.move (hf : Model k high g c guide τ g₀ h₀ U)
    (hm : Move P τ τ' a₀) (hp : Ev (Repeat g c guide P)) :
    Model k high g c guide τ' (Bichar.shift a₀ g₀) (h₀.shift a₀) (shiftRegion a₀ U) := by
  obtain ⟨a,n,ha,he⟩ := hm
  apply (hf.shift ha).change <;> filter_upwards [hp,he] with i hp he
  · exact he.symm ▸ ((regionShift_periodic hp.1.metric).zsmul n (a+τ)).symm
  · exact he.symm ▸ ((periodic_corr hp.2).zsmul n (a+τ)).symm
  · exact he.symm ▸ ((shift_periodic hp.1.sheet).zsmul n (a+τ)).symm

end

/-! ## Fixed-period specialization -/

/-- Comparison around one periodic model, fixed period. No locator input is needed. -/
structure FixedModel (k : ℕ) (high : Prop) (g : Hy Met) (c : Hy Corr)
    (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) (P : ℝ) : Prop where
  valid : h₀.Valid g₀
  periodic : h₀.Periodic g₀ P
  inside : h₀.InRegion U
  metric_period : Ev (Bichar.shift P g = g)
  corr_period : Ev (c.shift P = c)
  weak : Weak uf (fun _ => g) (fun _ => c) g₀ U
  regular : ∀ y ∈ U, ∀ᶠ z in uf ×ˢ 𝓝 y,
    letI : UIdx := z.1
    ContDiffAt ℝ (k+3 : ℕ) g z.2 ∧ c.Regular (k+2 : ℕ) z.2
  higher : high → TendsCOn (k+3 : ℕ) uf (fun _ => g) g₀ U ∧ Ev (c = Corr.unit)

structure FixedOutput (k : ℕ) (high : Prop) (g : Hy Met) (c : Hy Corr) (h : Hy Sheet)
    (h₀ : Sheet) (P : ℝ) : Prop where
  valid : Ev (h.Valid g)
  periodic : Ev (h.Periodic g P)
  reg : Ev (h.Reg k)
  tracks : Tracks 1 (h.corrected c) 0 h₀
  ordinary : Tracks 0 h 0 h₀
  higher : high → Tracks k h 0 h₀

variable {P σ : ℝ}

lemma exists_move_fixed (hp : 0 < P) (τ τ' : Hy ℝ) :
    ∃ a₀ : ℝ, a₀ ∈ Icc 0 P ∧ Move P τ τ' a₀ :=
  exists_move (ev_const.mpr ⟨hp,le_rfl⟩) _ _

lemma Reg.tracks (hr : h₀.Reg m) : Tracks m h₀ 0 h₀ := by
  rintro ⟨s,x⟩ hx
  simpa only [Sheet.shift_zero] using (hr s hx).tendsCAt

lemma Valid.locates (hv : h₀.Valid g₀) : Locates h₀ 0 h₀ :=
  hv.raw.reg_one.tracks.locates

namespace FixedModel

variable (hf : FixedModel k high g c g₀ h₀ U P)
include hf

lemma repeats : Ev (Repeat g c h₀ P) := by
  filter_upwards [hf.metric_period, hf.corr_period] with i hg hc
  exact ⟨⟨hf.periodic.pos,hg,hf.periodic.sheet⟩,hc⟩

lemma window : Window g c 0 g₀ h₀ U :=
  ⟨hf.valid, hf.inside, by simpa only [Bichar.shift_zero, Corr.shift_zero] using hf.weak⟩

lemma tracksWindow (ho : FixedOutput k high g c h h₀ P) :
    TracksWindow g c h 0 g₀ h₀ U :=
  ⟨hf.window, ho.valid.mono (fun h => h.raw), ho.tracks⟩

lemma model : Model k high g c h₀ 0 g₀ h₀ U where
  toWindow := hf.window
  periodic := ⟨_,hf.periodic⟩
  locates := hf.valid.locates
  regular := by simpa only [Bichar.shift_zero, Corr.shift_zero] using hf.regular
  higher := by simpa only [Bichar.shift_zero] using hf.higher

lemma output (hc : Continued k high g c h₀ P h) : FixedOutput k high g c h h₀ P :=
  ⟨hc.valid, hc.periodic, hc.reg, hc.tracks hf.valid.canonical hf.valid.locates,
    hc.ordinary hf.valid.canonical hf.valid.locates,
    fun hh => hc.higher hh hf.valid.canonical hf.valid.locates⟩

variable [RayAPI] [TransferAPI]

lemma strict (hk : 2 ≤ k) (hσ : |σ| = 1) (hs : h₀.Strict g₀ σ (k+3)) :
    ∃ h : Hy Sheet, FixedOutput k high g c h h₀ P ∧
      Ev (h.Strict g σ (k+3)) ∧
      ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ 1 T ε) := by
  refine (TransferAPI.strict high hk hσ hf.repeats ?_).imp fun _ hh => ⟨hf.output hh.1,hh.2⟩
  intro τ
  obtain ⟨a, _, hm⟩ := exists_move_fixed hf.periodic.pos 0 τ
  exact ⟨_,_,_, hf.model.move hm hf.repeats, hs.shift hf.valid.raw a⟩

lemma pin (hk : 2 ≤ k) (hσ : |σ| = 1)
    {e : Hy (ℝ → Phase)} (he : Ev (Marked g e ∧ Function.Periodic e P))
    {q₀ : ℝ → V 3} (hp : h₀.PinRates g₀ σ (k+3) q₀)
    (hqe : Follows e 0 (fun s => h₀.phase s (q₀ s))) :
    ∃ h : Hy Sheet, FixedOutput k high g c h h₀ P ∧
      Ev (h.PinRates g σ (k+3) (markDir e)) ∧
      Ev (∀ s, h.phase s (markDir e s) = e s) ∧
      ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ (pinWeight (markDir e)) T ε) := by
  refine (TransferAPI.pin high hk hσ hf.repeats he ?_).imp fun _ hh => ⟨hf.output hh.1,hh.2⟩
  intro τ
  obtain ⟨a, _, hm⟩ := exists_move_fixed hf.periodic.pos 0 τ
  exact ⟨_,_,_,_, hf.model.move hm hf.repeats, hp.shift hf.valid.raw a, hqe.move hm he.right⟩

end FixedModel

lemma follows_zero {E : Type*} [TopologicalSpace E] {q : ℝ → E} (hc : Continuous q) :
    Follows q 0 q := by
  intro s₀ s hs
  simp only [add_zero]
  exact hc.continuousAt.tendsto.comp hs.tendsto

variable [RayAPI] {src₀ sink₀ : ℝ → V 3}

lemma TracksWindow.fixed_NS (hw : TracksWindow g c h 0 g₀ h₀ U)
    (hp : h₀.Periodic g₀ P) (hr : Ev (Repeat g c h P))
    (hσ : |σ| = 1) (hn : h₀.NS g₀ σ src₀ sink₀) :
    ∃ src sink : Hy (ℝ → V 3), Follows src 0 src₀ ∧ Follows sink 0 sink₀ ∧
      Ev (h.NS g σ src sink) := by
  have hs := follows_zero (hn.sourcePole.orbit.cd hw.valid.raw).continuous
  have hk := follows_zero (hn.sinkPole.orbit.cd hw.valid.raw).continuous
  obtain ⟨hps,hpk⟩ := hn.periodic hw.valid hp hσ
  have hf : NSFamily g h σ src₀ sink₀ := by
    refine ⟨hσ, fun τ => ?_⟩
    obtain ⟨a, _, hm⟩ := exists_move_fixed hp.pos 0 τ
    exact ⟨_,_,_,_, (hw.move hm hr).stepTracks, hn.shift hw.valid.raw a,
      hs.move hm (ev_const.mpr hps), hk.move hm (ev_const.mpr hpk)⟩
  obtain ⟨_,_,h₁,h₂,hv⟩ := hf.transfer
  exact ⟨_,_,h₁.follows hs, h₂.follows hk, hv⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
