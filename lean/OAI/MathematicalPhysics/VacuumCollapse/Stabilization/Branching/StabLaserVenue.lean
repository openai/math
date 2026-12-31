module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Using wedge regularity on the laser album

Given the geometry, the base station and album song data meet the
hypotheses for wedge regularity. This includes songs arising from the
nilpotent columns (unit twists). We also note that the playback
parts vanish outside the cone `M.cone` in the central copy.

Here "venue" refers to the box size for laser album page primitives (not
the qualification of a take in the seam theory).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Set Filter
open scoped Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Weyl.Fast

variable {θ : Turf} {R : ℝ}

namespace Wedge
open SmoothBranching.Wedge

/-! ### Playback support -/

namespace Mold
open SmoothBranching.Wedge.Mold

variable [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI] {M : Mold}
  {cut P : ℝ} {p : ℤ → Page}

lemma emit_zero (hθ : θ.Valid) (hP : 0 < P) {w : Cusp.View θ}
    (hw : w.Well cut)
    (hp : Cusp.Fed θ P p)
    (hs : ∀ j, tsupport (p j) ⊆ M.cone w.r)
    {x : V 4} (hx : ‖sp x‖ ≤ 0.6)
    (ho : w.frame.inv (sp x) ∉ M.cone w.r) :
    Cusp.emit θ cut P p (x, w) = 0 ∧
    fderiv ℝ (Cusp.emit θ cut P p) (x, w) = 0 := by
  obtain ⟨ha, hb⟩ := Cusp.EmitAPI.sum hθ hP hp hx hw
  have he (j : ℤ) : Cusp.flash θ cut (j * P) (p j) =ᶠ[𝓝 (x, w)] 0 :=
    Cusp.FlashAPI.vanish hθ _ _ hw.toFine
      (fun h => ho ((M.dil_mem_cone hw.bright.valid.weights _ _).mp (hs j h)))
  constructor
  · apply ha.unique
    simp_rw [fun j => (he j).eq_of_nhds]
    exact hasSum_zero
  · apply hb.unique
    refine hasSum_zero.congr_fun (fun j => ?_)
    rw [(he j).fderiv_eq, fderiv_zero]
    rfl

lemma hushed_play (hθ : θ.Valid) (hP : 0 < P) {i : Cusp.Input θ}
    (hi : i.Well cut univ)
    (hp : Cusp.Fed θ P p)
    (hs : ∀ j, tsupport (p j) ⊆ M.cone i.r) :
    M.Hushed (View.slot i.r i.frame) (i.play cut P p) := by
  intro x hx ho
  rw [Ground.uncurry_apply, Cusp.EmitAPI.play, tx_sp]
  exact (emit_zero hθ hP (hi.view (mem_univ _)) hp hs hx ho).1

lemma hushed_dplay (hθ : θ.Valid) (hP : 0 < P) {i : Cusp.Input θ}
    (hi : i.Well cut univ)
    (hp : Cusp.Fed θ P p)
    (hs : ∀ j, tsupport (p j) ⊆ M.cone i.r)
    (v : Cusp.Input θ) {dp}
    (hd : Cusp.Fed θ P dp)
    (hds : ∀ j, tsupport (dp j) ⊆ M.cone i.r) :
    M.Hushed (View.slot i.r i.frame) (i.dplay v cut P p dp) := by
  intro x hx ho
  have hw := hi.view (mem_univ (x 0))
  rw [Ground.uncurry_apply, Cusp.EmitAPI.dplay hθ hP p dp hw, tx_sp,
    (emit_zero hθ hP hw hp hs hx ho).2, (emit_zero hθ hP hw hd hds hx ho).1]
  simp

end Mold

/-- Tape uniformly bounded through all standard seminorms. -/
lemma Taped.fed_one {B : Budget} {P : Hy ℝ} {r : Hy Frame.Rates} {lo : Hy ℝ}
    {p : Hy (ℤ → Page)} (hp : Taped B r lo 1 p) :
    Ev (Cusp.Fed θ P p) := by
  obtain ⟨Q, hQ, hbox⟩ := hp.box
  obtain ⟨C, _, hc, h⟩ := B.uniform (fun (_ : ℤ) => True)
    (fun j => Weyl.size (θ.S ^ 4) (p j)) (fun _ => 1) (fun j _ => hp.size (θ.S ^ 4) j 0)
  filter_upwards [hbox, hc, h] with _ hbox hc h
  refine ⟨Q, hQ, C, fun j => ⟨?_, ?_⟩⟩
  · exact subset_trans subset_closure ((hbox j).trans inter_subset_left)
  · apply le_trans (le_abs_self _)
    refine (h j trivial).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [abs_one]; exact Real.one_le_exp (by positivity)) hc.le

/-! ### Song data at one station -/

/-- Input with better tape bounds and cone support. -/
structure Note [Tracks] (τ : Take θ) (M : Mold) (s : Hy (Song θ)) : Prop where
  input : WInput .base τ M.lo s 1
  tape : Taped .base τ.rates M.lo 1 s.tape
  cone : Ev (∀ j, tsupport (s.tape j) ⊆ M.cone τ.rates)

/-- Ordinary note. Via wedge regularity, `Ev (OrdNote ...)` gives
*eventual* all-orders conclusions and `Note ...` gives the standard-order
uniform estimates. -/
abbrev OrdNote [Tracks] (τ : Take θ) (M : Mold) (s : Song θ) := Note τ M s

section

variable [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI] {τ : Take θ} {M : Mold}

lemma Mold.hushed_cusp (h : τ.On) (hc : tsupport τ.tape ⊆ M.cone τ.rates) :
    M.Hushed τ.view τ.cusp := by
  obtain ⟨Q, hQ, hq⟩ := h.tape
  rw [Take.cusp]
  exact Mold.hushed_play (i := τ.tip) h.valid h.pos h.reg.toWell (Cusp.fed_const hQ hq) (fun _ => hc)

lemma Note.hushed [Tracks] {s : Hy (Song θ)} (hs : Note τ M s)
    (h : τ.On) (hc : tsupport τ.tape ⊆ M.cone τ.rates) :
    Ev (M.Hushed τ.view (songCusp τ s)) := by
  obtain ⟨Q, hQ, hq⟩ := h.tape
  filter_upwards [hs.tape.fed_one (θ := θ) (P := τ.P), hs.cone] with _ hf he
  exact Mold.hushed_dplay h.valid h.pos h.reg.toWell (Cusp.fed_const hQ hq)
    (fun _ => hc) (songTip s) hf he

end
end Wedge

namespace Stab.Laser
open SmoothBranching.Stab.Laser
open Branching.Wedge SmoothBranching.Wedge

namespace Band

lemma tsupport_tape {c : Band θ} (h : Function.support c.page ⊆ Page.box R) :
    tsupport c.tape ⊆ Page.box R :=
  (Page.tsupport_long ..).trans (closure_minimal h (Page.isClosed_box _))

variable [Tracks] {τ : Take θ} {M : Mold}

lemma Melody.tape {c : Hy (Band θ)} {s : Hy (Song θ)} (h : Melody τ R c s) (k : ℕ) :
    Weyl.size k c.tape ≲[Budget.base] 1 := by
  obtain ⟨r, hr, h⟩ := h.page (k + θ.μ)
  exact Budget.Bound.trans (.of_le (.of_forall (Weyl.size_nonneg ..))
    (hr.mono fun hr => (Weyl.size_Dv k θ.μ c.page).trans hr)) h

/-! ### Real columns -/

namespace Voice

variable {c : Hy (Band θ)}

lemma box_tape (h : Voice τ R c) :
    Ev (tsupport c.tape ⊆ Page.box R) :=
  h.melody.box.mono fun hb => tsupport_tape hb

lemma of_loop {c : Band θ} (hl : τ.Loop c.tape c.song)
    (hb : Function.support c.page ⊆ Page.box R) :
    Voice τ R c := by
  obtain ⟨r, h⟩ := hl.2.2.2
  exact ⟨.of_forall hl, .of_forall (fun hy => hb hy),
    fun k => ⟨_, .of_forall le_rfl, .const (Weyl.size k c.page)⟩,
    ⟨r, .of_forall h, .const r⟩⟩

lemma note (h : Voice τ R c)
    (hκ : 0 ≤ τ.rates.κ) (hR : 0 < R) (hb : Page.box R ⊆ M.cone τ.rates) :
    Note τ M c.song := by
  have ht : Taped .base τ.rates M.lo 1 c.song.tape :=
    ⟨⟨R, hR, h.box_tape.mono fun h _ => h⟩,
     h.box_tape.mono fun h _ => M.clears (h.trans hb), fun k _ _ => h.melody.tape k⟩
  refine ⟨.of_periodic (.of_forall hκ) (h.loop.mono fun h => h.2.2.1)
      (h.loop.mono fun h => h.2.1) h.melody.slice h.unforced ?_ ht, ht,
    h.box_tape.mono fun h _ => h.trans hb⟩
  exact Budget.Bound.const ‖(0 : Frame.Rates)‖

end Voice

/-! ### Nilpotent (twisted) columns -/

namespace Choir

variable {z : Hy ℂ} {c : Hy (Cx (Band θ))}

/-- Page support even with no bound on the complex coefficient. -/
lemma box_all (h : Choir τ R z c) :
    Ev (∀ w, Function.support (c w).page ⊆ Page.box R) := by
  filter_upwards [(h.melody 1 (.const ‖(1 : ℂ)‖)).box,
    (h.melody (-Complex.I) (.const _)).box] with _ h₁ h₂ w
  rw [Cx.formula c w, map_sub, map_smul, map_smul]
  let S := Page.supported (Page.box R)
  exact S.sub_mem (S.smul_mem _ h₁) (S.smul_mem _ h₂)

omit [Tracks] in
lemma wind_zero_page (z w : ℂ) (c : Cx (Band θ)) :
    (wind z c w).tape 0 = (c w).tape := by
  change (c (w * z ^ (0 : ℤ))).tape = _
  rw [zpow_zero, mul_one]

/-- Enough to check melodies at fixed scalars. -/
lemma note_of_turns {w : Hy ℂ}
    (hg : (stGauge θ θ.mid).Valid)
    (hz : Ev (‖z‖ = 1))
    (ht : Ev (τ.Wind z (Cx.map Band.tape c) (wind z c)))
    (hb : Ev (∀ w, Function.support (c w).page ⊆ Page.box R))
    (hm : ∀ w : ℂ, Melody τ R (c w) (wind z c w))
    (hκ : 0 ≤ τ.rates.κ) (hR : 0 < R) (hc : Page.box R ⊆ M.cone τ.rates)
    (hw : ‖w‖ ≲ 1) :
    Note τ M (wind z c w) := by
  have hw' := Budget.base.of_bound hw
  have he : Ev (Cx.map (Song.shift τ.P 1) (wind z c) = z • wind z c) :=
    ht.mono (fun h => h.2.1)
  have hn : Ev (z ≠ 0) := hz.mono fun h => norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hpower (n : Hy ℤ) : ‖z ^ n‖ ≲[Budget.base] 1 :=
    .of_ev_eq (hz.mono fun h => by rw [norm_zpow, h, one_zpow])
  have htape : Taped .base τ.rates M.lo 1 (wind z c w).tape := by
    refine WInput.echo_tape (τ := τ) hn he ?_ hR ?_ ?_ (fun n _ => hpower n) hw'
    · simp only [wind_zero_page]
      exact fun k w => (hm w).tape k
    · simp only [wind_zero_page]
      exact hb.mono fun h w => tsupport_tape (h w)
    · simp only [wind_zero_page]
      exact hb.mono fun h w => M.clears ((tsupport_tape (h w)).trans hc)
  refine ⟨.of_zero_force (.one (.of_forall hκ)) (ht.mono fun h => (h.2.2 w).1)
    (fun n => WInput.echo_seam hg hn he (fun w => (hm w).slice) hw' n (hpower n)) ?_
    (fun _ => .const ‖(0 : Frame.Rates)‖) (htape.to_tab (.of_forall hκ)),
    htape, hb.mono fun h j => (tsupport_tape (h (w * z ^ j))).trans hc⟩
  exact ht.mono fun h => congrArg (fun p : Cx Drive => (p w).force) h.1

lemma fixed_note
    (hg : (stGauge θ θ.mid).Valid)
    {z : ℂ} (hz : ‖z‖ = 1) {c : Cx (Band θ)}
    (ht : τ.Wind z (Cx.map Band.tape c) (wind z c))
    (hb : ∀ w, Function.support (c w).page ⊆ Page.box R)
    (hκ : 0 ≤ τ.rates.κ) (hR : 0 < R) (hc : Page.box R ⊆ M.cone τ.rates)
    (w : ℂ) :
    Note τ M (wind z c w) := by
  refine note_of_turns hg (.of_forall hz) (.of_forall ht) (.of_forall hb) (fun v => ?_)
    hκ hR hc (.const ‖w‖)
  obtain ⟨r, h⟩ := (ht.2.2 v).2
  exact ⟨.of_forall (fun hy => hb v hy),
    fun k => ⟨_, .of_forall le_rfl, .const (Weyl.size k (c v).page)⟩,
    ⟨r, .of_forall h, .const r⟩⟩

lemma note (h : Choir τ R z c) (hg : (stGauge θ θ.mid).Valid)
    (hκ : 0 ≤ τ.rates.κ) (hR : 0 < R) (hc : Page.box R ⊆ M.cone τ.rates)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    Note τ M (wind z c w) :=
  note_of_turns hg h.unit h.turns h.box_all
    (fun v => h.melody v (.const _)) hκ hR hc hw

end Choir
end Band

/-! ### Application to the laser plan -/

namespace Plan.Fits

open Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Album.Base
open Stab.Port.Control.Base

variable [Keys] [Album.Base] [Base] [Layout]
variable {e : Cal.Env} {M : Mold}

lemma kappa_pos (h : Fits e M) : 0 < (show0 e).rates.κ :=
  h.built.core_valid.weights.κ_pos

lemma vocal [Cusp.Engine] [Gear.Climate] [Stage] [Wedge.StageAPI]
    (h : Fits e M) (hr : Rendered e false (show0 e)) :
    Vocal (show0 e) (show0 e).toTake M :=
  hr.vocal h.built h.clears

lemma hushed [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI]
    (h : Fits e M) (ho : (show0 e).On) :
    M.Hushed (show0 e).view (show0 e).cusp :=
  Mold.hushed_cusp ho h.tape_cone

variable [Tracks] {c : Hy (Band e.θ)}

lemma voice (h : Fits e M) (hc : Band.Voice (show0 e).toTake (venue e) c) :
    Note (show0 e).toTake M c.song :=
  hc.note h.kappa_pos.le h.venue_pos h.box_venue

lemma ord_voice (h : Fits e M) (hc : Band.Voice (show0 e).toTake (venue e) c) :
    Ev (OrdNote (show0 e).toTake M c.song) := by
  filter_upwards [hc.loop, hc.melody.box] with _ hl hb
  exact h.voice (Band.Voice.of_loop hl hb)

variable {z : Hy ℂ} {d : Hy (Cx (Band e.θ))}

lemma choir (h : Fits e M) (hg : (stGauge e.θ e.θ.mid).Valid)
    (hd : Band.Choir (show0 e).toTake (venue e) z d)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    Note (show0 e).toTake M (Band.wind z d w) :=
  hd.note hg h.kappa_pos.le h.venue_pos h.box_venue hw

lemma ord_choir (h : Fits e M) (hg : (stGauge e.θ e.θ.mid).Valid)
    (hd : Band.Choir (show0 e).toTake (venue e) z d) :
    Ev (∀ w, OrdNote (show0 e).toTake M (Band.wind z d w)) := by
  filter_upwards [hd.unit, hd.turns, hd.box_all] with _ hz ht hb
  exact Band.Choir.fixed_note hg hz ht hb h.kappa_pos.le h.venue_pos h.box_venue

lemma hushed_note [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI]
    (h : Fits e M) (ho : (show0 e).On)
    {w : Hy (Song e.θ)} (hw : Note (show0 e).toTake M w) :
    Ev (M.Hushed (show0 e).view (songCusp (show0 e).toTake w)) :=
  hw.hushed ho h.tape_cone

end Plan.Fits
end Stab.Laser

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
