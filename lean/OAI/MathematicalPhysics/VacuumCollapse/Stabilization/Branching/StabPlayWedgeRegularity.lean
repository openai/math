module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Smoothness and high wedge weights at undetuned stations

Slit wedge regularity, Hh1.2 and Hh2 (and [V] H3).
This is the portion used here; e.g., no two-derivative family assertions
are needed in this API. We work at an undetuned periodic
base and nearby undetuned stations with compact smooth tapes, and
with global linearized songs there (possibly forced).

For songs we require a seam estimate and all-orders bounds on tape
and forcing; see `WInput`. Estimates may have a positive time envelope,
allowed a small rate of backward growth.

We state the conclusion at the largest cap and barrier levels. Smaller
levels just use restriction. In addition to smoothness strictly off
the red ray (i.e. throughout the domain), we track quantitative smooth
bounds away and tip weights after subtraction of the explicit cusp.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Wedge
open SmoothBranching SmoothBranching.Wedge
open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

variable {θ : Turf}

/-- The station hypotheses. In particular: base tuned, undetuned nearby,
clean compact tapes (actual), wedge fitted (base). -/
structure Vocal [Cusp.Engine] [Gear.Climate]
    (s : Show θ) (τ : Hy (Take θ)) (M : Mold) : Prop where
  built : M.Built s.ref
  west : EqOn s.site.i s.I {x | sp x ∈ Ha.ki}
  base : ∃ r, s.Tuned r ∧ Ev (τ.k = 0 ∧ τ.tune r = 0)
  on : Ev τ.On
  near : s.Near τ
  wires (k : ℕ) : τ.setup.wires ≲g[Ha.Setup.iso k] 1
  tape : Taped .base τ.rates M.lo 1 (fun _ => τ.tape)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jet estimate on the largest domain with crude polynomial losses
in inverse tip distance. Both frame coordinates and physical distance
versions for convenience. -/
structure Away (B : Budget) (τ : Hy (Take θ)) (M : Mold)
    (A : Hy (ℝ → ℝ)) (f : Hy (V 4 → E)) : Prop where
  coord (n : ℕ) (x : Hy (V 4)) : Ev (x ∈ M.D τ.view 2 2) →
    JetAt B n (A (x 0) / ‖τ.view.coord x‖ ^ ((θ.a + 1) * n)) f x
  phys (n : ℕ) (x : Hy (V 4)) : Ev (x ∈ M.D τ.view 2 2) →
    JetAt B n (A (x 0) / ‖x - τ.tip.tip (x 0)‖ ^ ((θ.a + 1) * n)) f x

end

local notation "Field" => Ground (Ten ℝ)

structure Sounds (B : Budget) (τ : Hy (Take θ)) (M : Mold)
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (u cusp : Hy Field)
    (q : Hy (ℝ → Cusp.Slots θ)) : Prop where
  slots (t : Hy ℝ) : AllJetAt B (A t) q t
  valid : WValid (M.core τ.view 2)
  away : Away B τ M A u.uncurry
  away_cusp : Away B τ M A cusp.uncurry
  high (x : Hy (V 4)) : Ev (x ∈ M.D τ.view 2 2) →
    JetAt B (θ.prominence + 1000) (A (x 0)) (u - cusp).uncurry x
  pure : WPure B (M.core τ.view 2) A b (cusp.uncurry ∘ Frame.chart τ.frame)
  remainder : WField B (M.core τ.view 2) A (θ.prominence + 1000)
    ((u - cusp).uncurry ∘ Frame.chart τ.frame)
  below : Ev (b ≤ θ.prominence + 1000)
  low_cusp (n : ℕ) (hle : Ev (↑n ≤ b)) (x : Hy (V 4)) : Ev (x ∈ M.D τ.view 2 2) →
    JetAt B n (A (x 0)) cusp.uncurry x

/- The next abbreviations expose the expressions independently of
linear map packaging (see the seam law). -/

/-- Tip variation data. -/
abbrev songTip (s : Song θ) : Cusp.Input θ :=
  (s.rates, 0, s.u, s.slots)

/-- Eulerian variation of the cusp field. -/
abbrev songCusp [Cusp.Engine] (τ : Take θ) (s : Song θ) : Field :=
  τ.tip.dplay (songTip s) τ.cut τ.P (fun _ => τ.tape) s.tape

class RegularityAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  sounds {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) :
      Sounds .base τ M 1 τ.rates.m τ.u τ.cusp τ.slots
  sounds_song {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) {B : Budget} {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)}
      (hw : WInput B τ M.lo w A) :
      Sounds B τ M A θ.underfoot w.u (songCusp τ w) w.slots
  /-- Seam hypothesis can equivalently use slices of unshifted song. -/
  shift_slice {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) {w : Hy (Song θ)} (hf : Ev (τ.Flows w))
      {B : Budget} {A : Hy (ℝ → ℝ)}
      (ht : Taped B τ.rates M.lo (tab θ τ.P τ.rates A) w.tape)
      (ha : Breath τ.rates.κ A) (n : Hy ℤ) :
      Ev (τ.slice 0 (Song.shift τ.P n w) = τ.slice (n * τ.P) w)

  env {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) :
      WSmooth .base univ 1 (τ.scene.env τ.u).uncurry
  denv {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) {B : Budget} {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)}
      (hw : WInput B τ M.lo w A) :
      WSmooth B univ A (τ.scene.denv τ.u w.u).uncurry

namespace Vocal

export RegularityAPI (sounds sounds_song shift_slice env denv)
end Vocal

/-- The preliminary, finite-regularity checks that do not need
compact tapes or all-orders settings bounds. -/
class VocalGeometryAPI [Cusp.Engine] [Gear.Climate] : Prop where
  closeSlots {θ : Turf} {s : Show θ} {τ : Hy (Take θ)}
      (h : s.On) (hτ : Ev τ.On) (hn : s.Near τ) :
      CloseSlots s.ref τ.rates τ.frame
  honed {θ : Turf} {s : Show θ} {τ : Hy (Take θ)}
      (h : s.On) (hτ : Ev τ.On) (hn : s.Near τ)
      (hw : EqOn s.site.i s.I {x | sp x ∈ Ha.ki})
      {x : Hy (V 4)} (hx : Ev (x ∈ s.ref.chamber)) :
      Honed s.ref τ.view τ.I x
  /-- Fixed-station constructor, with just a tape support condition. -/
  of_const {θ : Turf} {s : Show θ} {M : Mold} {r : Gear.Rack}
      (h : s.Tuned r)
      (hw : EqOn s.site.i s.I {x | sp x ∈ Ha.ki})
      (hm : M.Built s.ref) {Q : ℝ} (hQ : 0 < Q)
      (hb : tsupport s.tape ⊆ Page.box Q)
      (hc : Clears s.rates M.lo s.tape) :
      Vocal s s.toTake M

namespace Vocal

export VocalGeometryAPI (of_const)

variable [Cusp.Engine] [Gear.Climate] {s : Show θ} {τ : Hy (Take θ)} {M : Mold}

lemma base_on (h : Vocal s τ M) : s.On :=
  h.base.choose_spec.1.on

lemma valid (h : Vocal s τ M) : θ.Valid := h.base_on.valid

lemma off (h : Vocal s τ M) : Ev (τ.k = 0) :=
  h.base.choose_spec.2.mono fun h => h.1

variable [VocalGeometryAPI]

lemma closeSlots (h : Vocal s τ M) : CloseSlots s.ref τ.rates τ.frame :=
  VocalGeometryAPI.closeSlots h.base_on h.on h.near

lemma honed (h : Vocal s τ M) {x : Hy (V 4)} (hx : Ev (x ∈ s.ref.chamber)) :
    Honed s.ref τ.view τ.I x :=
  VocalGeometryAPI.honed h.base_on h.on h.near h.west hx

variable [MoldAPI]

lemma close (h : Vocal s τ M) : Close s.ref τ.view :=
  h.built.ok.close_slot h.closeSlots

lemma fit (h : Vocal s τ M) : ∃ ε : ℝ, 0 < ε ∧ Ev (M.Fit s.ref τ.view ε) := by
  obtain ⟨ε,hε,he⟩ := h.built.fits
  exact ⟨ε,hε,he _ h.close⟩

lemma maps (h : Vocal s τ M) : Ev (M.Maps s.ref τ.rates τ.frame) :=
  h.built.maps h.closeSlots

lemma wValid (h : Vocal s τ M) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    WValid (M.core τ.view w) :=
  h.built.wValid h.close hw

end Vocal

namespace Mold
open SmoothBranching.Wedge.Mold

lemma core_subset (M : Mold) {c : View} (hc : c.r.Weights) {w w' : ℝ}
    (hw : w ≤ w') :
    (M.core c w).domain ⊆ (M.core c w').domain := by
  rintro x ⟨t, r, b, h⟩
  refine ⟨t, r, b, h.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_right hw _) _) (hc.rho_nonneg _)

lemma D_subset (M : Mold) {c : View} (hc : c.r.Weights) {u u' w w' : ℝ}
    (hu : u ≤ u') (hw : w ≤ w') :
    M.D c u w ⊆ M.D c u' w' := by
  intro x hx
  rw [mem_D] at hx ⊢
  refine ⟨lt_of_lt_of_le hx.1 hu, fun h => (hx.2 h).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_right hw _) _) (hc.rho_nonneg _)

end Mold

section
variable {B B' : Budget} {τ : Hy (Take θ)} {M : Mold} {A A' : Hy (ℝ → ℝ)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Hy (V 4 → E)} {x : Hy (V 4)}

lemma Away.mono_budget (h : Away B τ M A f) (hle : B ≤ B') :
    Away B' τ M A f where
  coord n x hx := (h.coord n x hx).mono_budget hle
  phys n x hx := (h.phys n x hx).mono_budget hle

private lemma div_both {a b c : Hy ℝ} (h : a ≲[B] b) : a / c ≲[B] b / c := by
  simp only [div_eq_mul_inv]
  exact h.mul .rfl

lemma Away.mono (h : Away B τ M A f) (hle : ∀ t : Hy ℝ, A t ≲[B] A' t) :
    Away B τ M A' f where
  coord n x hx := (h.coord n x hx).mono (div_both (hle _))
  phys n x hx := (h.phys n x hx).mono (div_both (hle _))

lemma div_pow_bound {a d : Hy ℝ} (h : 1 ≲[B] d) (n : ℕ) : a / d ^ n ≲[B] a := by
  have hd := h.nz (.of_forall one_ne_zero)
  have e := (Budget.Bound.refl (a / d ^ n)).mul (h.pow n)
  simp only [one_pow, mul_one] at e
  exact e.trans (.of_ev_eq (hd.mono fun h => div_mul_cancel₀ _ (pow_ne_zero n h)))

lemma Away.jet_coord (h : Away B τ M A f)
    (hx : Ev (x ∈ M.D τ.view 2 2)) (ha : 1 ≲[B] ‖τ.view.coord x‖) :
    AllJetAt B (A (x 0)) f x :=
  fun n => (h.coord n x hx).mono (div_pow_bound ha _)

lemma Away.jet_phys (h : Away B τ M A f)
    (hx : Ev (x ∈ M.D τ.view 2 2)) (ha : 1 ≲[B] ‖x - τ.tip.tip (x 0)‖) :
    AllJetAt B (A (x 0)) f x :=
  fun n => (h.phys n x hx).mono (div_pow_bound ha _)

lemma Away.contDiffAt {f : V 4 → E} {x : V 4} (h : Away B τ M A f)
    (hx : Ev (x ∈ M.D τ.view 2 2)) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (h.coord k x hx).cd

lemma Away.std_contDiffAt {τ : Take θ} {f : V 4 → E} {x : V 4}
    (h : Away B τ M A f) (hx : x ∈ M.D τ.view 2 2) :
    ContDiffAt ℝ ∞ f x :=
  h.contDiffAt (.of_forall hx)

variable {c : Hy View} {w w' b : Hy ℝ}

lemma WField.core (h : WField B (M.core c w) A b f)
    (hs : WValid (M.core c w)) (hw : Ev (w' ≤ w)) :
    WField B (M.core c w') A b f := by
  refine h.restrict hs (.of_forall rfl) ?_ (.of_forall (fun h => h))
  filter_upwards [hs.valid, hw] with i hi he
  exact M.core_subset hi.weights he

lemma WPure.core (h : WPure B (M.core c w) A b f)
    (hs : WValid (M.core c w)) (hw : Ev (w' ≤ w)) :
    WPure B (M.core c w') A b f := by
  refine h.restrict hs (.of_forall rfl) ?_ (.of_forall (fun h => h))
  filter_upwards [hs.valid, hw] with i hi he
  exact M.core_subset hi.weights he

end

namespace Sounds

variable {b : Hy ℝ} {u c : Hy Field} {q : Hy (ℝ → Cusp.Slots θ)}

lemma mono_budget (h : Sounds B τ M A b u c q) (hle : B ≤ B') :
    Sounds B' τ M A b u c q where
  slots t := (h.slots t).mono_budget hle
  valid := h.valid
  away := h.away.mono_budget hle
  away_cusp := h.away_cusp.mono_budget hle
  high x hx := (h.high x hx).mono_budget hle
  pure := h.pure.mono_budget hle
  remainder := h.remainder.mono_budget hle
  below := h.below
  low_cusp n hn x hx := (h.low_cusp n hn x hx).mono_budget hle

lemma mono (h : Sounds B τ M A b u c q) (hle : ∀ t : Hy ℝ, A t ≲[B] A' t) :
    Sounds B τ M A' b u c q where
  slots t := (h.slots t).mono (hle t)
  valid := h.valid
  away := h.away.mono hle
  away_cusp := h.away_cusp.mono hle
  high x hx := (h.high x hx).mono (hle _)
  pure := h.pure.mono fun t _ => hle t
  remainder := h.remainder.mono fun t _ => hle t
  below := h.below
  low_cusp n hn x hx := (h.low_cusp n hn x hx).mono (hle _)

lemma mono_b (h : Sounds B τ M A b u c q) {b' : Hy ℝ} (hle : Ev (b' ≤ b)) :
    Sounds B τ M A b' u c q :=
  { h with
    pure := h.pure.mono_b h.valid hle
    below := by filter_upwards [hle, h.below] with i h g using h.trans g
    low_cusp := fun n hn => h.low_cusp n (by
      filter_upwards [hn, hle] with i h g using h.trans g) }

lemma whole (h : Sounds B τ M A b u c q) :
    WField B (M.core τ.view 2) A b (u.uncurry ∘ Frame.chart τ.frame) := by
  refine ((h.remainder.mono_b h.valid h.below).add h.pure.field).congr
    h.valid (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma low (h : Sounds B τ M A b u c q) (n : ℕ) (hn : Ev (↑n ≤ b))
    (x : Hy (V 4)) (hx : Ev (x ∈ M.D τ.view 2 2)) :
    JetAt B n (A (x 0)) u.uncurry x := by
  have hle : Ev (n ≤ θ.prominence + 1000) := by
    filter_upwards [hn, h.below] with i h g
    exact_mod_cast h.trans g
  exact (((h.high x hx).of_le hle).add (h.low_cusp n hn x hx)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma smooth_slots {q : ℝ → Cusp.Slots θ} (h : Sounds B τ M A b u c q) :
    ContDiff ℝ ∞ q := by
  refine contDiff_iff_contDiffAt.mpr fun t => contDiffAt_infty.mpr fun k => ?_
  exact ev_const.mp (h.slots t k).cd

end Sounds
end

lemma Clears.mono_lo {r : Frame.Rates} {lo lo' : ℝ} {p : Page}
    (h : Clears r lo p) (hr : r.Weights) (hle : lo' ≤ lo) :
    Clears r lo' p :=
  fun y hy => le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left hle _) (hr.rho_nonneg _)) (h y hy)

lemma Taped.mono_lo {B : Budget} {r : Hy Frame.Rates} {lo lo' : Hy ℝ}
    {a : Hy (ℤ → ℝ → ℝ)} {p : Hy (ℤ → Page)} (h : Taped B r lo a p)
    (hr : Ev r.Weights) (hle : Ev (lo' ≤ lo)) :
    Taped B r lo' a p :=
  { h with
    clears := by
      filter_upwards [h.clears, hr, hle] with i hc hr he j
      exact (hc j).mono_lo hr he }

lemma WInput.mono_lo [Tracks] {B : Budget} {τ : Hy (Take θ)} {lo lo' : Hy ℝ}
    {w : Hy (Song θ)} {A : Hy (ℝ → ℝ)} (h : WInput B τ lo w A)
    (hr : Ev τ.rates.Weights) (hle : Ev (lo' ≤ lo)) :
    WInput B τ lo' w A :=
  { h with tape := h.tape.mono_lo hr hle }

/-! ## Rendered stations -/

open Filter

lemma Vocal.smooth_i [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI]
    {s : Show θ} {M : Mold} (h : Vocal s s.toTake M)
    {x : V 4} (hx : x ∈ M.D s.view 2 2) :
    ContDiffAt ℝ ∞ s.site.i x := by
  have e : ContDiffAt ℝ ∞ s.I x :=
    Reduced.decode_cd (h.sounds.away.std_contDiffAt hx)
  apply e.congr_of_eventuallyEq
  have hf := ((M.mem_D ..).mp hx).1
  exact (h.built.smooth.continuous.continuousAt.eventually (gt_mem_nhds hf)).mono fun y hy =>
    h.west (h.built.inside _ hy.le).le

class StageAPI [Cusp.Engine] [Gear.Climate] [Stage] : Prop where
  vocal {e : Cal.Env} {laser : Bool} {s : Show e.θ}
      (r : Rendered e laser s) {M : Mold} (h : M.Built s.ref)
      (hc : Clears s.rates M.lo s.tape) :
      Vocal s s.toTake M
  exists_vocal {e : Cal.Env} {laser : Bool} {s : Show e.θ}
      (r : Rendered e laser s) :
      ∀ᶠ hi in atTop, ∀ᶠ lo in atBot, ∀ ε > 0,
        ∃ M : Mold, Vocal s s.toTake M ∧ M.hi = hi ∧ M.lo = lo ∧
          M.rad < ε ∧ M.R < ε ∧ M.Tight s.ref ε ∧
          ∀ x, M.f x ≤ 2 → SmoothBranching.rad (sp x) < 0.122

end Wedge
end

namespace Stab.Stage.Rendered
open SmoothBranching SmoothBranching.Stab
export Wedge.StageAPI (vocal exists_vocal)
end Stab.Stage.Rendered

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
