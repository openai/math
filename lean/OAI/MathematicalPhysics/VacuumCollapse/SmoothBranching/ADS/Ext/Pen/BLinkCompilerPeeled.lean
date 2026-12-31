module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGlint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Peeling mask modes

Softness of mask modes at their phase from all-mask-time peels of fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc DSL
variable [Zoom] {s : Staff}

namespace Snap

variable {p : Snap s K} {e : Bool} {k : Key} {ct : K} {f : K → K4 → KC}

theorem MPeel.hol_here (h : p.MPeel k e ct f) {q} (hf : p.face e q)
    (hc : IntK (ct - p.clkT e q)) :
    Hol (fun u => f u (p.hit e q)) (disc (k.w 101000) (p.clkM e q)) := by
  refine ((h q hf hc).comp (.pair (.const q.a)
    (.add (.sub .id (.const (p.clkM e q))) (.const q.t))) ?_).congr ?_
  · intro u hu
    apply High.pair mem_disc_self
    rw [add_sub_cancel_right]
    exact hu
  · intro u _
    dsimp only [dab]
    rw [p.clkM_retouch e q _ _ q.t, p.hit_retouch e q _ _ q.t, retouch_here]
    congr 2
    ring

theorem MPeel.hol (h : p.MPeel k e ct f) {x} (hx : p.maskFoot e x ct) (u) :
    Hol (fun v => f v x) (disc (k.w 101000) u) := by
  obtain ⟨q, rfl, hc, hf⟩ := hx
  have ham := h.hol_here (q := p.setMask e q u) hf hc
  rw [clkM_setMask] at ham
  exact ham

theorem MPeel.hol_coord (h : p.MPeel k e ct f) {q} (hf : p.face e q)
    (hc : IntK (ct - p.clkT e q)) (v : K) :
    Hol (fun a => f (v + -(q.t - p.clkM e (p.retouch e q a q.t)))
      (p.hit e (p.retouch e q a q.t))) (disc (k.w 101000) q.a) := by
  refine ((h (q.z, q.a, v) hf hc).comp (.pair .id (.const v)) (fun _ ha =>
    High.pair ha mem_disc_self)).congr fun a _ => ?_
  rw [neg_sub, ← clkM_retouch]
  rfl

variable [FourierTheory]

theorem msoft_fourier (h : ∀ e, p.MPeel k e ct f)
    (hl : ∀ x, Lifts (fun u => f u x)) (hp : ∀ x, PeriodicZ (fun u => f u x))
    {j : K} (hj : CartInt j) :
    p.MSoft k ct j (fun x => fourierCoeffZ (fun u => f u x) j) := by
  intro e q hf hc
  let g (a) := fun v => f (v + -(q.t - p.clkM e (p.retouch e q a q.t)))
    (p.hit e (p.retouch e q a q.t))
  have gl a : Lifts (g a) := (.post (.add .id (.const _)) (hl _))
  have gp a : PeriodicZ (g a) := by
    intro t u hu
    unfold g
    rw [add_right_comm]
    exact hp _ _ _ hu
  have gh : Hol (fun a => fourierCoeffZ (g a) j) (disc (k.w 101000) q.a) := by
    intro c ch cm
    exact (arc_iff_fourierCoeffZ (f := fun v => g (c v)) (fun _ _ => gl _) (fun _ _ => gp _)).mp
      (fun t => ((h e).hol_coord hf hc t).arc ch cm) _ hj
  refine gh.congr (fun a _ => ?_)
  dsimp only [g]
  rw [fourierCoeffZ_translate (hl _) (hp _) _ hj, smul_eq_mul, waveZ,
    pairZ_k, mul_neg, KC.wave_neg, div_eq_inv_mul]

end Snap

/-! ## Footprint geometry -/

section
variable {k : Key} {r : Stave.Gear} {p : Snap s K}

namespace Snap

variable {e e' : Bool} {i i' : s.Lane} {q : Spot} {ct cm : K} {x y : K4}

theorem fit.maskFoot (h : p.fit e x ct cm q) (hf : p.face e q) :
    p.maskFoot e x ct :=
  ⟨_, h.1, h.2.1, hf⟩

theorem hardFoot.maskFoot (h : p.hardFoot e i x ct cm) : p.maskFoot e x ct := by
  obtain ⟨_, ht, hl⟩ := h
  exact ht.maskFoot hl.1

namespace SpotAPI

variable (h : p.SpotAPI k r)
include h

theorem badge_on {q} (hok : (p.badge e i q).OK) : (p.badge e i q).taper ≠ 0 :=
  ((h.badge _ _ _).taper_one hok).symm ▸ one_ne_zero

theorem slot {q} (hok : (p.badge e i q).OK) : p.SpotSlot e i q :=
  (h.badge _ _ _).on (h.badge_on hok)

theorem live_unique (h₁ : p.live e i q) (h₂ : p.live e i' q) : i = i' :=
  (h.slot h₁.2).unique (h.badge_on h₂.2)

end SpotAPI

namespace Built

variable [SpotTheory] (h : p.Built k r)
include h

theorem mask_unique (h₁ : p.maskFoot e x ct) (h₂ : p.maskFoot e' x ct) :
    e = e' := by
  obtain ⟨_, hx, hc, hf⟩ := h₁
  obtain ⟨_, hx', hc', hf'⟩ := h₂
  exact h.spotAPI.separate (fun _ => h.mast) (h.spotAPI.face hf).lit (h.spotAPI.face hf).positive hx hc
    (h.spotAPI.face hf').lit (h.spotAPI.face hf').positive hx' hc'

theorem hard_unique (h₁ : p.hardFoot e i x ct cm) (h₂ : p.hardFoot e' i' x ct cm) :
    e = e' ∧ i = i' := by
  obtain rfl := h.mask_unique h₁.maskFoot h₂.maskFoot
  obtain ⟨_, ht, hl⟩ := h₁
  exact ⟨rfl, h.spotAPI.live_unique hl ((h.spotAPI.live_iff (h.spotAPI.face hl.1).lit ht i').mpr h₂)⟩

theorem mask_iff (ht : p.fit e x ct cm q) (hf : p.face e q) (e') :
    p.maskFoot e' x ct ↔ e' = e :=
  ⟨fun hx => h.mask_unique hx (ht.maskFoot hf), fun h => h ▸ ht.maskFoot hf⟩

theorem hard_iff (ht : p.fit e x ct cm q) (hf : p.face e q) (e' i) :
    p.hardFoot e' i x ct cm ↔ e' = e ∧ (p.badge e i q).OK := by
  constructor
  · intro hx
    obtain rfl := (h.mask_iff ht hf _).mp hx.maskFoot
    exact ⟨rfl, ((h.spotAPI.live_iff (h.spotAPI.face hf).lit ht _).mpr hx).2⟩
  · rintro ⟨rfl, hok⟩
    exact ⟨_, ht, hf, hok⟩

end Built

/-- Along any read, there is an initial face for that tile clock;
even with any prescribed mask clock. -/
theorem Read.exists_pass (hx : p.Read ct x y) (cm) :
    ∃ e q u, p.fit e x ct cm q ∧ p.face e q ∧ (p.wing e).Pass q.l q.r u ∧
      p.fit e y ct cm (q.slide u) := by
  obtain ⟨e, z, a, u, rfl, rfl, ⟨hf, hc⟩, hp⟩ := hx
  have hm : IntK (cm - p.clkM e (p.setMask e (z, a, 0) cm)) := by
    rw [clkM_setMask, sub_self]
    exact .zero
  exact ⟨e, p.setMask e (z, a, 0) cm, u, ⟨rfl, hc, hm⟩, hf, .inr hp, rfl, hc, hm⟩

section
variable [Stave.Theory] [Stave.ShadeTheory]

theorem Built.face_slide (h : p.Built k r) (hf : p.face e q) {u}
    (hs : (p.wing e).Pass q.l q.r u) :
    p.face e (q.slide u) :=
  h.rich.face_pass hf hs

theorem Built.live_slide (h : p.Built k r) (hf : p.live e i q) {u}
    (hs : (p.wing e).Pass q.l q.r u) :
    p.live e i (q.slide u) :=
  ⟨h.face_slide hf.1 hs, hf.2⟩

variable [SpotTheory]

/-- Each read preserves each mask aperture (using its tile clock). -/
theorem Read.maskFoot_iff (hx : p.Read ct x y) (h : p.Built k r) (e) :
    p.maskFoot e x ct ↔ p.maskFoot e y ct := by
  obtain ⟨_, _, _, hx, hf, hs, hy⟩ := hx.exists_pass 0
  rw [h.mask_iff hx hf, h.mask_iff hy (h.face_slide hf hs)]

/-- Each read preserves each hard aperture (using its tile clock). -/
theorem Read.hardFoot_iff (hx : p.Read ct x y) (h : p.Built k r) (e i cm) :
    p.hardFoot e i x ct cm ↔ p.hardFoot e i y ct cm := by
  obtain ⟨_, _, _, hx, hf, hs, hy⟩ := hx.exists_pass cm
  rw [h.hard_iff hx hf, h.hard_iff hy (h.face_slide hf hs)]
  rfl

end
end Snap

/-! ## Transport of peels -/
namespace Snap

variable {e : Bool} {i : s.Lane} {h : Label} {ct : K} {f g : K → K4 → KC}

theorem HPeel.zero : p.HPeel k e i h ct 0 := by
  intro q _ _
  exact (Hol.const 0).congr fun _ _ => (zero_div _).symm

theorem MPeel.zero : p.MPeel k e ct 0 :=
  fun _ _ _ => .const 0

theorem HPeel.add (hf : p.HPeel k e i h ct f) (hg : p.HPeel k e i h ct g) :
    p.HPeel k e i h ct (f + g) :=
  fun q hq hc => ((hf q hq hc).add (hg q hq hc)).congr (fun _ _ => (add_div ..).symm)

theorem MPeel.add (hf : p.MPeel k e ct f) (hg : p.MPeel k e ct g) :
    p.MPeel k e ct (f + g) :=
  fun q hq hc => (hf q hq hc).add (hg q hq hc)

theorem HPeel.congr (hf : p.HPeel k e i h ct f) (hp : p.SpotAPI k r)
    (hfg : ∀ cm x, p.hardFoot e i x ct cm → f cm x = g cm x) :
    p.HPeel k e i h ct g := by
  intro q hq hc
  refine (hf q hq hc).congr fun u hu => ?_
  dsimp only [dab]
  rw [hfg]
  refine ⟨_, ⟨rfl, ?_, ?_⟩, hp.retouch_live hq hu⟩
  · rwa [clkT_retouch]
  · rw [sub_self]; exact .zero

theorem MPeel.congr (hf : p.MPeel k e ct f) (hp : p.SpotAPI k r)
    (hfg : ∀ cm x, p.maskFoot e x ct → f cm x = g cm x) :
    p.MPeel k e ct g := by
  intro q hq hc
  refine (hf q hq hc).congr fun u hu => ?_
  exact hfg _ _ ⟨_, rfl, by rwa [clkT_retouch], hp.retouch_face hq hu⟩

variable [SpotTheory]

theorem HPeel.every (hf : p.HPeel k e i h ct f) (hp : p.Built k r)
    (su : ∀ cm x, f cm x ≠ 0 → p.hardFoot e i x ct cm) (e' i') :
    p.HPeel k e' i' h ct f := by
  by_cases he : e = e' ∧ i = i'
  · obtain ⟨rfl, rfl⟩ := he
    exact hf
  exact HPeel.zero.congr hp.spotAPI fun _ _ hx =>
    (not_ne_iff.mp fun hn => he (hp.hard_unique (su _ _ hn) hx)).symm

theorem MPeel.every (hf : p.MPeel k e ct f) (hp : p.Built k r)
    (su : ∀ cm x, f cm x ≠ 0 → p.maskFoot e x ct) (e') :
    p.MPeel k e' ct f := by
  by_cases he : e = e'
  · exact he ▸ hf
  exact MPeel.zero.congr hp.spotAPI fun _ _ hx =>
    (not_ne_iff.mp fun hn => he (hp.mask_unique (su _ _ hn) hx)).symm

end Snap

end

/-! ## The two clocks -/

open Score (Cases Board Gr)
open Function (update)
variable {t : Tune} {σ β ρ : Type}

namespace Rig

variable (r : Rig t σ β ρ s)
variable (y : Sheet β t.key ρ) (b : Cases β ρ) (θ : Clocks t.key)

abbrev hs : Clock (Fin 23) × K4 → KC :=
  Clocks.focus r.seat.hard (y.slice b) θ

abbrev ms : Clock (Fin 1) × K4 → KC :=
  Clocks.focus r.seat.mask (y.slice b) θ

/-- A hard-clock mode viewed over mask time. -/
def across (κ : Clock (Fin 23)) (cm : K) : K4 → KC :=
  Clock.mode (r.hs y b (update θ r.seat.mask (Clock.flat cm))) κ

theorem hs_here (x) :
    r.hs y b θ (θ r.seat.hard, x) = y.slice b (θ, x) := by
  unfold hs Clocks.focus
  rw [Function.update_eq_self]

theorem ms_here (x) :
    r.ms y b θ (θ r.seat.mask, x) = y.slice b (θ, x) := by
  unfold ms Clocks.focus
  rw [Function.update_eq_self]

theorem across_here (κ) :
    r.across y b θ κ (θ r.seat.mask 0) = Clock.mode (r.hs y b θ) κ := by
  have : Subsingleton (t.key r.seat.mask) := inferInstanceAs (Subsingleton (Fin 1))
  unfold across
  rw [Clock.flat_eta, Function.update_eq_self]

theorem hs_swap (cm ch x) :
    r.hs y b (update θ r.seat.mask (Clock.flat cm)) (ch, x) =
      r.maskField y b (update θ r.seat.hard ch) cm x := by
  unfold hs maskField Clocks.focus
  erw [Function.update_comm r.seat.hard_lt_mask.ne]

variable {r y b θ}

theorem Repeats.zero : r.Repeats 0 :=
  fun _ _ => Clock.periodic_zero

theorem Repeats.add {z} (h : r.Repeats y) (g : r.Repeats z) : r.Repeats (y + z) :=
  fun b θ => (h b θ).add (g b θ)

theorem Repeats.maskField (h : r.Repeats y) (b θ x) :
    PeriodicZ (fun u => r.maskField y b θ u x) :=
  Clock.periodic_flat (h b θ x)

theorem Repeats.across (h : r.Repeats y) (b θ κ) :
    PeriodicZ (r.across y b θ κ) := by
  intro u a ha
  unfold Rig.across
  congr 1
  funext ⟨ch, x⟩
  rw [hs_swap, hs_swap]
  exact h.maskField _ _ x _ _ ha

theorem across_zero (r : Rig t σ β ρ s) (b θ κ) :
    r.across 0 b θ κ = 0 :=
  funext fun _ => congrFun Clock.mode_zero κ

theorem across_add (r : Rig t σ β ρ s) (y z b θ κ) :
    r.across (y + z) b θ κ = r.across y b θ κ + r.across z b θ κ :=
  funext fun _ => congrFun (Clock.mode_add ..) κ

namespace Note

variable {h : Label} (hy : r.Note h y)
include hy

theorem apply (b θ ch x) :
    r.hs y b θ (ch, x) = waveZ h.band ch * r.hs y b θ (0, x) :=
  hy ..

theorem periodic (b θ) : Clock.Periodic (r.hs y b θ) := by
  intro x u a ha
  dsimp only
  rw [hy.apply, periodicZ_waveZ h.whole_band u _ ha]
  exact (hy.apply ..).symm

variable [FourierTheory] {κ : Clock (Fin 23)}

theorem mode_ite (b θ) (hk : CartInt κ) (x) :
    Clock.mode (r.hs y b θ) κ x = if κ = h.band then r.hs y b θ (0, x) else 0 := by
  rw [Clock.mode_apply, funext (fun ch => hy.apply b θ ch x)]
  refine (fourierCoeffZ_waveZ_smul (r.hs y b θ (0, x)) h.whole_band hk).trans ?_
  congr 1

theorem mode (b θ x) :
    Clock.mode (r.hs y b θ) h.band x = r.hs y b θ (0, x) := by
  rw [hy.mode_ite _ _ h.whole_band, ite_eq_left rfl]

theorem mode_out (hk : CartInt κ) (hne : κ ≠ h.band) :
    Clock.mode (r.hs y b θ) κ = 0 :=
  funext fun _ => (hy.mode_ite _ _ hk _).trans (ite_eq_right hne)

theorem across (b θ) :
    r.across y b θ h.band = r.maskField y b (update θ r.seat.hard 0) :=
  funext fun _ => funext fun _ => (hy.mode ..).trans (hs_swap ..)

theorem across_out (hk : CartInt κ) (hne : κ ≠ h.band) :
    r.across y b θ κ = 0 :=
  funext fun _ => hy.mode_out hk hne

end Note
end Rig

section
variable {r : Rig t σ β ρ s} {y : Sheet β t.key ρ}
  {e : Bool} {i : s.Lane} {h : Label} {b : Cases β ρ} {θ : Clocks t.key} {x : K4}

theorem exists_of_mode_ne {ι : Type} [Finite ι] {f : Clock ι × K4 → KC} {κ : Clock ι}
    (hx : Clock.mode f κ x ≠ 0) :
    ∃ t, f (t, x) ≠ 0 := by
  by_contra! h
  exact hx (by rw [Clock.mode_apply, funext h, fourierCoeffZ_zero])

namespace Address.Lit

theorem hard_touch (hl : (hard e i h).Lit r y) {cm}
    (hx : r.maskField y b θ cm x ≠ 0) :
    (r.snap b).hardFoot e i x (θ r.seat.tile 0) cm := by
  have := hl _ _ _ hx
  rwa [Function.update_of_ne r.seat.mask_lt_tile.ne', Function.update_self] at this

theorem mask_touch (hl : (mask e).Lit r y) {cm}
    (hx : r.maskField y b θ cm x ≠ 0) :
    (r.snap b).maskFoot e x (θ r.seat.tile 0) := by
  have := hl _ _ _ hx
  rwa [Function.update_of_ne r.seat.mask_lt_tile.ne'] at this

theorem hard_mode (hl : (hard e i h).Lit r y) {κ}
    (hx : Clock.mode (r.hs y b θ) κ x ≠ 0) :
    (r.snap b).hardFoot e i x (θ r.seat.tile 0) (θ r.seat.mask 0) := by
  obtain ⟨_, ht⟩ := exists_of_mode_ne hx
  have := hl _ _ _ ht
  rwa [Function.update_of_ne r.seat.hard_lt_tile.ne',
    Function.update_of_ne r.seat.hard_lt_mask.ne'] at this

theorem mask_mode (hl : (mask e).Lit r y) {κ}
    (hx : Clock.mode (r.ms y b θ) κ x ≠ 0) :
    (r.snap b).maskFoot e x (θ r.seat.tile 0) := by
  obtain ⟨_, ht⟩ := exists_of_mode_ne hx
  have := hl _ _ _ ht
  rwa [Function.update_of_ne r.seat.mask_lt_tile.ne'] at this

end Address.Lit
end

/-! ## Revealed information on pure-axis sheets -/

namespace Rig

/-- Information revealed at hard. -/
structure RevealsH (r : Rig t σ β ρ s) (tests : ℕ) (y : Sheet β t.key ρ) : Prop where
  periodic (b θ) : Clock.Periodic (r.hs y b θ)
  repeats : r.Repeats y
  footprint {b θ κ x} : CartInt κ → Clock.mode (r.hs y b θ) κ x ≠ 0 →
    ∃ h : Label, h.band = κ ∧ h.Small tests ∧ h ≠ 0 ∧
      (r.snap b).hardFace h x (θ r.seat.tile 0) (θ r.seat.mask 0)
  peel (b θ) (h : Label) (e i) :
    (r.snap b).HPeel r.key e i h (θ r.seat.tile 0) (r.across y b θ h.band)

/-- Information revealed at mask. -/
structure RevealsM (r : Rig t σ β ρ s) (y : Sheet β t.key ρ) : Prop where
  repeats : r.Repeats y
  footprint {b θ κ x} : Clock.mode (r.ms y b θ) κ x ≠ 0 →
    (r.snap b).maskFace x (θ r.seat.tile 0)
  peel (b θ e) :
    (r.snap b).MPeel r.key e (θ r.seat.tile 0) (r.maskField y b θ)

variable {r : Rig t σ β ρ s} {y : Sheet β t.key ρ}

private theorem ne_or_ne_of_add_ne_zero {c d : KC} (h : c + d ≠ 0) : c ≠ 0 ∨ d ≠ 0 := by
  by_cases hc : c = 0
  · rw [hc, zero_add] at h
    exact .inr h
  exact .inl hc

namespace RevealsH

variable {tests : ℕ}

theorem soft (hy : r.RevealsH tests y) (b θ) (h : Label) :
    (r.snap b).HSoft r.key (θ r.seat.tile 0) (θ r.seat.mask 0) h
      (Clock.mode (r.hs y b θ) h.band) :=
  ⟨_, hy.repeats.across b θ _, across_here .., fun _ _ _ => hy.peel b θ h _ _⟩

theorem zero : r.RevealsH tests 0 where
  periodic _ _ := Clock.periodic_zero
  repeats := .zero
  footprint _ hx := (hx (congrFun (congrFun Clock.mode_zero _) _)).elim
  peel _ _ _ _ _ := by rw [across_zero]; exact .zero

theorem add {z} (hy : r.RevealsH tests y) (hz : r.RevealsH tests z) :
    r.RevealsH tests (y + z) where
  periodic b θ := (hy.periodic b θ).add (hz.periodic b θ)
  repeats := hy.repeats.add hz.repeats
  footprint {b θ κ x} hk hx := by
    change Clock.mode (r.hs y b θ + r.hs z b θ) κ x ≠ 0 at hx
    rw [Clock.mode_add, Pi.add_apply, Pi.add_apply] at hx
    rcases ne_or_ne_of_add_ne_zero hx with h | h
    · exact hy.footprint hk h
    · exact hz.footprint hk h
  peel b θ h e i := by rw [across_add]; exact (hy.peel b θ h e i).add (hz.peel b θ h e i)

end RevealsH

namespace RevealsM

theorem zero : r.RevealsM 0 where
  repeats := .zero
  footprint hx := (hx (congrFun (congrFun Clock.mode_zero _) _)).elim
  peel _ _ _ := .zero

theorem add {z} (hy : r.RevealsM y) (hz : r.RevealsM z) :
    r.RevealsM (y + z) where
  repeats := hy.repeats.add hz.repeats
  footprint {b θ κ x} hx := by
    change Clock.mode (r.ms y b θ + r.ms z b θ) κ x ≠ 0 at hx
    rw [Clock.mode_add, Pi.add_apply, Pi.add_apply] at hx
    rcases ne_or_ne_of_add_ne_zero hx with h | h
    · exact hy.footprint h
    · exact hz.footprint h
  peel b θ e := (hy.peel b θ e).add (hz.peel b θ e)

variable {b : Cases β ρ} {θ : Clocks t.key}

private theorem lifts (l : Lifts (r.ms y b θ)) (x) :
    Lifts (fun u => r.maskField y b θ u x) :=
  .post (.pair Clock.lifts_flat (.const x)) l

variable [FourierTheory] [IntegrationTheory] {κ : Clock (Fin 1)}

theorem soft (hy : r.RevealsM y) (l : Lifts (r.ms y b θ)) (hk : CartInt κ) :
    (r.snap b).MSoft r.key (θ r.seat.tile 0) (κ 0) (Clock.mode (r.ms y b θ) κ) := by
  rw [funext (Clock.mode_flat 0 l κ)]
  exact Snap.msoft_fourier (hy.peel b θ) (lifts l) (hy.repeats.maskField b θ)
    (cartInt_k.mpr ((Clock.cartInt_iff 0).mp hk))

theorem spectrum (hy : r.RevealsM y) (l : Lifts (r.ms y b θ)) (hk : CartInt κ)
    {x} (hx : Clock.mode (r.ms y b θ) κ x ≠ 0) :
    Price (-r.key.w 101000) κ := by
  obtain ⟨e, he⟩ := hy.footprint hx
  rw [Clock.mode_flat 0 l] at hx
  have hp := (hol_iff_fourierCoeffZ (lifts l x) (hy.repeats.maskField b θ x)).mp
    ((hy.peel b θ e).hol he) (κ 0) (cartInt_k.mpr ((Clock.cartInt_iff 0).mp hk)) hx
  exact price_pi_iff.mpr fun i => Subsingleton.elim 0 i ▸ hp

end RevealsM

omit [Zoom] in
private theorem list_rec {X : Type} [AddMonoid X] {P L : X → Prop}
    (p0 : P 0) (padd : ∀ {x y}, P x → P y → P (x + y))
    (step : ∀ {x}, L x → P x) {x} (hx : ∃ l : List X, (∀ y ∈ l, L y) ∧ x = l.sum) : P x := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => simpa only [List.sum_nil]
  | cons y l ih =>
    rw [List.sum_cons]
    exact padd (step (hl y (List.mem_cons_self ..))) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

variable {B : Board t σ β ρ} {D : Set (MI σ)} {a : Setup t σ β ρ s}
  {G : Gr t σ β ρ} {d : MI σ} {W : Address s → Sheet β t.key ρ → Prop}

namespace Glints

theorem hard_induction (hg : r.Glints a D G d W)
    {P : Sheet β t.key ρ → Prop} (hy : G d y) (ho : ∀ b, Clocks.Only r.seat.hard (y b))
    (p0 : P 0) (padd : ∀ {y z}, P y → P z → P (y + z))
    (step : ∀ {e i h y}, W (.hard e i h) y → P y) :
    P y :=
  list_rec p0 padd (fun ⟨_, _, _, hw⟩ => step hw) (hg.hard hy ho)

theorem mask_induction (hg : r.Glints a D G d W)
    {P : Sheet β t.key ρ → Prop} (hy : G d y) (ho : ∀ b, Clocks.Only r.seat.mask (y b))
    (p0 : P 0) (padd : ∀ {y z}, P y → P z → P (y + z))
    (step : ∀ {e y}, W (.mask e) y → P y) :
    P y :=
  list_rec p0 padd (fun ⟨_, hw⟩ => step hw) (hg.mask hy ho)

end Glints

variable [Finite ρ]

theorem Sound.built (h : r.Sound a B) (b) :
    (r.snap b).Built r.key a.gear :=
  (h.prepared b.1).built b.2

variable [SpotTheory]

theorem Glints.revealsH [FourierTheory] (hg : r.Glints a D G d W)
    (hs : r.Sound a B) (hy : G d y) (ho : ∀ b, Clocks.Only r.seat.hard (y b)) :
    r.RevealsH a.mill.tests y := by
  refine hg.hard_induction hy ho .zero (fun h g => h.add g) ?_
  intro e i h y hw
  have lit := hg.lit hw
  have note := hg.note hw
  obtain ⟨sm, nz, tk⟩ := hg.eligible hw
  refine ⟨note.periodic, hg.repeats hw, ?_, ?_⟩
  · intro b θ κ x hk hx
    have he : κ = h.band := by
      by_contra he
      exact hx (congrFun (note.mode_out hk he) x)
    exact ⟨_, he.symm, sm, nz, e, i, tk, lit.hard_mode hx⟩
  intro b θ h' e' i'
  by_cases he : h'.band = h.band
  · obtain rfl := Label.band_injective he
    rw [note.across]
    have peel := hg.hpeel hw b (update θ r.seat.hard 0)
    have every := peel.every (hs.built b) (fun _ _ => lit.hard_touch) e' i'
    rwa [Function.update_of_ne r.seat.hard_lt_tile.ne'] at every
  · rw [note.across_out h'.whole_band he]
    exact .zero

theorem Glints.revealsM (hg : r.Glints a D G d W)
    (hs : r.Sound a B) (hy : G d y) (ho : ∀ b, Clocks.Only r.seat.mask (y b)) :
    r.RevealsM y := by
  refine hg.mask_induction hy ho .zero (fun h g => h.add g) ?_
  intro e y hw
  have lit := hg.lit hw
  exact ⟨hg.repeats hw, fun hx => ⟨e, lit.mask_mode hx⟩, fun b θ =>
    (hg.mpeel hw b θ).every (hs.built b) (fun _ _ => lit.mask_touch)⟩

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
