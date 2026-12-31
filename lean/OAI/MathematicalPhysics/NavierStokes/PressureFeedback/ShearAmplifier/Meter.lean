module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Collapse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Pane

/-!
# What the terminal hears

A terminal reading pairs a final shape variation against the fully
amplified cell; spatial discs transport it analytically. A pulse test
localized about focus hears the displacement energy at full strength.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open scoped FastCol
open Cell
open scoped Estimates Costs

namespace Terminal

variable [Scale] [p : Params]

/-! ## Terminal readings -/

/-- The point sampled at angle y. -/
def point (f : Focus) (s : Cell.Path) (h : Bool) (t y : 𝓡) :=
  spot (full f).bed (s t) (battery.mode f s h t) y

/-- Clipped terminal reading density. For playback, we want
precisely the pairing against the actual spot stress. For the
planning oracle, we want an affordable nonvanishing functional. -/
def meter (f : Focus) (s : Cell.Path) (h : Bool) (v : Test) (t : 𝓡) :=
  clip f.time h t * sample f (s t) (battery.mode f s h t) (v t)

/-- The actual reading functional. -/
class Listening [Terminal] : Prop where
  reads (f a b s h v) : hear f a b s h v = intervalIntegral a b (meter f s h v)

/-! ## All-late playback -/

theorem pack_bound [Separated p] {u} (hu : LateOK u) :
    ‖Sharp.Packed u‖ ≤ cap 800.005 := by
  unfold Sharp.Packed
  have h : ‖u‖ = max (max (max ‖u.Q‖ ‖u.η‖) ‖u.D‖) ‖u.T‖ := rfl
  trop [hu.norm, h]

/-- Treating the hearing interval as all late for cell evolution. -/
abbrev span (a b : 𝓡) : Span := ⟨Icc a b, a, a, b⟩

namespace Late

variable {a b : 𝓡} {f : Focus} {s : Cell.Path} (h : Late f a b s)
include h

private lemma le : a ≤ b := by
  have : 0 < window := sp_pos _
  tiny_linarith [h.pre, h.post]

private lemma sub : uIcc a b ⊆ Icc a b := (uIcc_of_le h.le).subset

private lemma congr {s' : Cell.Path} (e : EqOn s s' (Icc a b)) : Late f a b s' :=
  let ⟨u, g, k⟩ := h.peak.close
  { h with peak := ⟨h.peak.ni.congr e.symm, u, g, fun _ ht => (e ht) ▸ k _ ht⟩ }

private lemma run [Separated p] : Run (span a b) (full f) s where
  span :=
    ⟨ordConnected_Icc, ⟨le_rfl, h.le⟩, ⟨le_rfl, h.le⟩, ⟨h.le, le_rfl⟩, le_rfl, h.le, h.pre, h.post,
      fun _ ht _ hr => (abs_sub_le_iff.mpr
        ⟨sub_le_sub hr.2 ht.1, sub_le_sub ht.2 hr.1⟩).trans h.short⟩
  pulse := full_ok h.peak.focus
  path := h.peak.ni
  pos _ ht := (h.peak.late _ ht).pos
  bounds _ ht := (pack_bound (h.peak.late _ ht)).trans (by trop)
  early := .inl fun _ ht => ⟨ht, ht.1⟩
  focus := h.peak.mono inter_subset_left

end Late

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-- View without temporal arcs. -/
abbrev suffix (U : Set X) (a b : 𝓡) : View X :=
  ⟨span a b, U, ∅, fun _ => ∅⟩

variable [Separated p]

lemma guided {U : Set X} {a b f s}
    (late : ∀ x ∈ U, Late (f x) a b (s x)) (ni : Familial U (span a b) f s) :
    (suffix U a b).Guided f s where
  valid := ⟨fun _ hb => hb.elim, fun _ _ _ hb => hb.elim⟩
  family := ni
  run _ hx := (late _ hx).run
  clock _ hx _ ht := ((late _ hx).peak.late _ ht).T_bound.trans (by trop)
  glides _ hb := hb.elim
  arcing _ _ _ _ _ hb := hb.elim

/-! ## Uncolored line tests -/

/-- State variations on a through line. -/
structure Favors (s : Span) (t : 𝓡) (u v : State) : Prop where
  same : ‖v.D‖ = ‖u.D‖ ∧ ‖v.Q‖ = ‖u.Q‖
  close :
    Sharp.Likes u v 1 ∧ ‖v.T - u.T‖ ≤ ‖B‖ ^ 2 / cap 749 ∧
    (t ∈ s.late → Sharp.Likes u v (cap 749)⁻¹)

lemma favors {s t u v} (h : Sharp.Likes u v (cap 749)⁻¹)
    (c : ‖v.T - u.T‖ ≤ ‖B‖ ^ 2 / cap 749) : Favors s t u v :=
  ⟨⟨by trop [h.D], by trop [h.Q]⟩, h.mono (by trop), c, fun _ => h⟩

/-- Continuation through one disc in the family. -/
structure Ray (f : 𝓡 → Focus) (s : 𝓡 → Cell.Path) (k : Bool) (t : 𝓡) : Prop where
  clip : Disc (fun z => clip (f z).time k t)
  point (y) : Disc (fun z => point (f z) (s z) k t y)
  axis : Disc (fun z => (s z t).D⁻¹)

/-- Add just one spatial test to conduct point charges along that disc. -/
lemma ray [FamilyTheory] {w : View X} {f : X → Focus} {s : X → Cell.Path}
    (h : w.Guided f s) (x : 𝓡 → X)
    (mem : ∀ z, ‖z‖ < 1 → x z ∈ w.dom)
    (disk : Disc (f ∘ x))
    (time : ∀ z, ‖z‖ < 1 → (f (x z)).time = (f (x 0)).time)
    (small : ∀ z, ‖z‖ < 1 → Tempered (f (x 0)) (f (x z)))
    (ds : ∀ t ∈ w.I, Disc (fun z => s (x z) t))
    (close : ∀ t ∈ w.I, ∀ z, ‖z‖ < 1 → Favors w.toSpan t (s (x 0) t) (s (x z) t))
    {k t} (ht : t ∈ w.I) : Ray (f ∘ x) (s ∘ x) k t := by
  let l : Scan X := ⟨x, w.I, {0}, fun _ _ _ => False⟩
  let v := {w with line := {l}}
  have packed t (ht : t ∈ w.I) : Disc (fun z => Sharp.Packed (s (x z) t)) :=
    .prodMk (ds t ht) (.prodMk
      ((ds t ht).fst.fst.fst.inv_of_norm_le fun z hz => (close t ht z hz).same.2.le)
      ((ds t ht).fst.snd.inv_of_norm_le fun z hz => (close t ht z hz).same.1.le))
  have g : v.Guided f s := by
    refine ⟨⟨?_, h.valid.arc⟩, h.family, h.run, h.clock, ?_, h.arcing⟩
    · rintro _ rfl
      exact ⟨mem, by rintro _ rfl; trop, rfl, (h.run _ (mem 0 (by simp))).span.ord,
        Subset.rfl, inter_subset_left, .inl rfl, fun hf => hf.elim⟩
    · rintro _ rfl
      exact ⟨disk, time, small, ⟨fun t ht _ _ _ => packed t ht, fun hf => hf.elim⟩,
        fun t ht z hz => (close t ht z hz).close, fun hf => hf.elim⟩
  exact ⟨((FamilyTheory.charges g).clip k |>.lines l rfl).disc t ht 0 0 rfl,
    fun y => ((((FamilyTheory.charges g).spot k).lines l rfl).disc t ht y 0 rfl).congr
      fun _ _ => by rw [mul_zero, add_zero]; rfl,
    (packed t ht).snd.snd⟩

/-! ## Plot transport -/

open PlaneKinematics (unit_mem unit₀)

private lemma likes {u v : State}
    (d : ‖v.D - u.D‖ ≤ (cap 749)⁻¹ * ‖u.D‖)
    (q : ‖v.Q - u.Q‖ ≤ (cap 749)⁻¹ * ‖u.Q‖)
    (e : ‖v.η - u.η‖ ≤ (cap 749)⁻¹ * ‖u.r‖) :
    Sharp.Likes u v (cap 749)⁻¹ :=
  ⟨d, q, by open scoped Tropical.DiffRules in trop [d, q], e⟩

private lemma Plot.ray [FamilyTheory] {a b f s} (h : Plot a b f s)
    (k : Bool) {t} (ht : t ∈ Icc a b) : Ray f s k t := by
  refine Terminal.ray (guided h.late ⟨h.ni, h.states⟩) id (fun _ => unit_mem) h.disc
    (fun _ hz => h.time _ (unit_mem hz)) (fun _ hz =>
      ⟨h.axis _ (unit_mem hz), h.lens _ (unit_mem hz), h.height _ (unit_mem hz)⟩)
    h.arc ?_ ht
  intro t ht z hz
  have l := ((h.late _ unit₀).peak.late t ht).norm
  change Favors _ _ (s 0 t) (s z t)
  apply favors
  · exact likes (by trop [l, h.depth _ (unit_mem hz) _ ht])
      (by trop [l, h.close _ (unit_mem hz) _ ht]) (by trop [l, h.close _ (unit_mem hz) _ ht])
  · trop [h.close _ (unit_mem hz) _ ht]

/-! ## Regularity through each load -/

section
omit [Params] [Separated p]

lemma energy_ni {U : Set X} {z : X → 𝓒} (h : NearlyInternalOn z U) :
    NearlyInternalOn (fun t => SeedResponse.cEnergy (z t)) U :=
  (h.cre.pow 2).add (h.cim.pow 2)

lemma energy_disc {z : 𝓡 → 𝓒} (h : Disc z) :
    Disc (fun t => SeedResponse.cEnergy (z t)) :=
  ((h.map cre).pow 2).add ((h.map cim).pow 2)

private lemma ni_load {U : Set X} {z : X → Spot} {s : X → State} {v : X → PlaneKinematics.Shape}
    (hz : NearlyInternalOn z U) (hs : NearlyInternalOn s U)
      (hv : NearlyInternalOn v U) (hd : ∀ t ∈ U, (s t).D ≠ 0) :
    NearlyInternalOn (fun t => (z t).load (s t) (v t)) U := by
  have h : NearlyInternalOn (fun t => (z t).flux (s t) (v t)) U :=
    .sub
      (.add
        (.mul hv.fst.fst (.add (.neg (energy_ni hz.fst.fst)) (energy_ni hz.fst.snd)))
        (.mul (.mul (.mul (.const _) hs.fst.snd) hv.fst.snd)
          (hz.fst.fst.star.mul hz.fst.snd).cre))
      (.mul (.mul (.mul (.const _) (hv.snd.div hs.fst.snd hd)) hs.fst.fst.fst)
        (energy_ni hz.fst.snd))
  exact h.sub (((hv.fst.fst.mul hz.snd.snd.fst).mul hz.snd.snd.snd).mul (energy_ni hz.snd.fst))

private lemma disk_load {z : 𝓡 → Spot} {s : 𝓡 → State} {v : 𝓡 → PlaneKinematics.Shape}
    (hz : Disc z) (hs : Disc s) (hv : Disc v) (hd : Disc (fun t => (s t).D⁻¹)) :
    Disc (fun t => (z t).load (s t) (v t)) := by
  have h : Disc (fun t => (z t).flux (s t) (v t)) := by
    simp only [Spot.flux, div_eq_mul_inv]
    exact .sub
      (.add
        (.mul hv.fst.fst (.add (.neg (energy_disc hz.fst.fst)) (energy_disc hz.fst.snd)))
        (.mul (.mul (.mul (.const _) hs.fst.snd) hv.fst.snd)
          ((hz.fst.fst.star.mul hz.fst.snd).map cre)))
      (.mul (.mul (.mul (.const _) (hv.snd.mul hd)) hs.fst.fst.fst)
        (energy_disc hz.fst.snd))
  exact h.sub (((hv.fst.fst.mul hz.snd.snd.fst).mul hz.snd.snd.snd).mul (energy_disc hz.snd.fst))

private lemma load_linear (z : Spot) (s : State) (c : 𝓡) (v w : PlaneKinematics.Shape) :
    z.load s (c • v + w) = c * z.load s v + z.load s w := by
  simp only [Spot.load, Spot.flux, PlaneKinematics.Shape.Q,
    PlaneKinematics.Shape.η, PlaneKinematics.Shape.D,
    Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  ring

end

variable {a b : 𝓡} {U : Set X}

private lemma charges [FamilyTheory] {f s}
    (hl : ∀ x ∈ U, Late (f x) a b (s x)) (nf : Familial U (span a b) f s) :
    (suffix U a b).Charges f s :=
  FamilyTheory.charges (guided hl nf)

private lemma ni_meter [FamilyTheory] (k : Bool) {f s} {v : X → Test}
    (hl : ∀ x ∈ U, Late (f x) a b (s x)) (nf : Familial U (span a b) f s)
    (nv : NearlyInternalOn (Function.uncurry v) (U ×ˢ Icc a b)) :
    NearlyInternalOn (fun z => meter (f z.1) (s z.1) k (v z.1) z.2) (U ×ˢ Icc a b) := by
  have r := charges hl nf
  have clipper := NearlyInternalOn.comp (r.clip k).joint (S := U ×ˢ Icc a b)
    (.prod NearlyInternalOn.id.fst (.prod NearlyInternalOn.id.snd (.const 0)))
      (fun _ h => ⟨h.1, h.2, trivial⟩)
  have ray := NearlyInternalOn.comp (r.spot k).joint (S := (U ×ˢ Icc a b) ×ˢ uIcc 0 1)
    (.prod NearlyInternalOn.id.fst.fst (.prod NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1.1, h.1.2, trivial⟩)
  unfold meter sample
  exact clipper.mul (.intervalIntegral_const (ni_load ray
    (nf.path.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (nv.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (fun _ h => ((hl _ h.1.1).peak.late _ h.1.2).pos.2.ne')))

namespace Late

variable {f : Focus} {s : Cell.Path} (hl : Late f a b s)
include hl

omit [Separated p] in
private lemma family :
    Familial (univ : Set 𝓡) (span a b) (fun _ => f) (fun _ => s) :=
  ⟨.const _, hl.peak.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)⟩

private lemma ni [FamilyTheory] (k : Bool) {v : Test} (hv : NearlyInternalOn v (Icc a b)) :
    NearlyInternalOn (meter f s k v) (uIcc a b) := by
  have r := (ni_meter k (fun _ _ => hl) hl.family (v := fun _ => v)
    (hv.comp NearlyInternalOn.id.snd (fun _ h => h.2))).comp (S := uIcc a b)
    (.prod (.const 0) .id) (fun _ h => ⟨trivial, hl.sub h⟩)
  exact r

private lemma ni_angle [FamilyTheory] (k : Bool) {t} (ht : t ∈ Icc a b) (v) :
    NearlyInternalOn (fun y => (spot (full f).bed (s t) (battery.mode f s k t) y).load (s t) v)
      (uIcc 0 1) := by
  have r := (charges (fun _ _ => hl) hl.family).spot k
  have ray := NearlyInternalOn.comp r.joint (S := uIcc 0 1)
    (.prod (.const 0) (.prod (.const t) .id)) (fun _ _ => ⟨trivial, ht, trivial⟩)
  exact ni_load ray (.const _) (.const _) (fun _ _ => (hl.peak.late _ ht).pos.2.ne')

end Late

/-! ## Integrating -/

private def read (f : Focus) (a b : 𝓡) (s : Cell.Path) (k : Bool) (v : Test) :=
  intervalIntegral a b (meter f s k v)

omit p [Separated p] in
private lemma fold {f g : 𝓡 → 𝓡} (c) (hf : NearlyInternalOn f (uIcc a b))
    (hg : NearlyInternalOn g (uIcc a b)) :
    intervalIntegral a b (fun t => c * f t + g t) = c *
      intervalIntegral a b f + intervalIntegral a b g := by
  rw [intervalIntegral_add ((NearlyInternalOn.const _).mul hf) hg, intervalIntegral_const_mul hf]

namespace Late

variable {f : Focus} {s : Cell.Path} (hl : Late f a b s) {v w : Test} {k : Bool}
include hl

private lemma linear [FamilyTheory] (c : 𝓡)
    (hv : NearlyInternalOn v (Icc a b)) (hw : NearlyInternalOn w (Icc a b)) :
    read f a b s k (c • v + w) = c * read f a b s k v + read f a b s k w := by
  rw [read, read, read, ← fold c (hl.ni _ hv) (hl.ni _ hw)]
  refine intervalIntegral_congr (fun t ht => ?_)
  unfold meter sample
  rw [mul_left_comm c, ← mul_add]
  rw [← fold c (hl.ni_angle _ (hl.sub ht) _) (hl.ni_angle _ (hl.sub ht) _)]
  exact congrArg _ (intervalIntegral_congr fun _ _ => load_linear ..)

end Late

private lemma Plot.disk_read [FamilyTheory] {f s} (h : Plot a b f s) (k : Bool) {v : 𝓡 → Test}
    (hv : NearlyInternalOn (Function.uncurry v) (units ×ˢ Icc a b))
    (dv : ∀ t ∈ Icc a b, Disc (fun z => v z t)) :
    Disc (fun z => read (f z) a b (s z) k (v z)) := by
  unfold read
  apply Disc.ci
  · intro t ht
    have ht' := (h.late _ unit₀).sub ht
    have r := h.ray k ht'
    exact r.clip.mul (.ci
      (fun y _ => disk_load (r.point y) (h.arc t ht') (dv _ ht') r.axis)
      (fun z hz => (h.late _ (unit_mem hz)).ni_angle k ht' _))
  · intro z hz
    exact (h.late _ (unit_mem hz)).ni k
      (hv.comp (.prod (.const z) .id) (fun _ ht => ⟨unit_mem hz, ht⟩))

private lemma Late.read_eq [BatteryTheory] {f s s' k v w} (hl : Late f a b s)
    (e : EqOn s s' (Icc a b)) (m : EqOn v w (during f a b k)) :
    read f a b s k v = read f a b s' k w := by
  have u := wired.congr_mode k hl.run (hl.congr e).run e
  refine intervalIntegral_congr fun t ht => ?_
  unfold meter
  by_cases h : clip f.time k t = 0
  · rw [h, zero_mul, zero_mul]
  rw [m ⟨hl.sub ht, clip_support h⟩, e (hl.sub ht), u (hl.sub ht)]

/-! ## Seeing a test pulse -/

private lemma mass_Q {f s} (hl : Late f a b s) {t} (ht : t ∈ Icc a b)
    (h : ‖t - f.time‖ ≤ ‖window‖) :
    ‖(s t).Q‖ = ‖f.D‖ * ‖f.r‖ := by
  obtain ⟨g, hg, close⟩ := hl.peak.close
  obtain ⟨_, _, _, _, near, _⟩ := hg.rates _ ht
  unfold window at h
  have w : ‖u f.time t‖ < 1 := by unfold u; trop [h]
  have e : |u f.time t| ≤ sp 0.9 := (col_abs_lt (sp_pos _).le (by trop [w])).le
  have d := (near e).D_shape
  have r := (near e).height_shape
  unfold height at r
  trop [w, d, r, close _ ht, hg.focus.norm, Estimates.state_Q_sub (s t) (g t)]

omit [Separated p] in
lemma weight_price (x h t) : weight x h t ∈ Icc 0 1 := by
  unfold weight; split <;> constructor <;> trop

namespace Late

variable {f : Focus} {s : Cell.Path} (hl : Late f a b s)
include hl

private lemma wrap [BatteryTheory] (k : Bool) : Wrap (Icc a b) (battery.mode f s k) :=
  (wired.primed hl.run).wrap k

lemma bright [BatteryTheory] (k : Bool) {t} (ht : t ∈ Icc a b) :
    Loop (battery.mode f s k t) ∧ Bright (full f) (battery.mode f s k t) (weight f.time k t) :=
  ⟨(hl.wrap k).loop ht, wired.bright k hl.run t ⟨ht, ht.1⟩⟩

end Late

private def volume (f : Focus) := ‖f.D‖ * ‖f.r‖ * ‖gap f‖ * ‖J f‖ ^ 2

open Cell.Side (left right)

omit [Separated p] in
private lemma mag_nn (f g i) : 0 ≤ mag f g i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Separated p] in
private lemma norm_strong {f g C} (h : Bright (full f) g C) (v) :
    ‖strong f g v‖ = ‖v.Q‖ * ‖gap f‖ * ‖J f‖ ^ 2 * C ^ 2 := by
  have e (i) : ‖mag f g i‖ = C ^ 2 := by
    rw [Cell.mag, SeedResponse.norm_cEnergy, norm_mul, norm_algebraMap', h.size]
  rw [strong, norm_mul, norm_add_of_nonneg (mag_nn ..) (mag_nn ..), e, e, max_self]
  exact congrArg (· * C ^ 2) (by trop)

-- Clipped leading density (noncancelling for these localized tests).
private def leading (f : Focus) (s : Cell.Path) (k : Bool) (v : Test) (t : 𝓡) :=
  clip f.time k t * strong f (battery.mode f s k t) (v t)

namespace Pulse

variable {f : Focus} {s : Cell.Path} {k : Bool} {v : Test}
variable (hv : Pulse f a b s k v) (hl : Late f a b s)
include hv hl

private lemma ni_leading [BatteryTheory] : NearlyInternalOn (leading f s k v) (Icc a b) := by
  have m (i) : NearlyInternalOn (fun t => mag f (battery.mode f s k t) i) (Icc a b) := by
    have h := (hl.wrap k).ni.comp (S := Icc a b)
      (NearlyInternalOn.id.prod (.const ((full f).site i))) (fun _ h => ⟨h, trivial⟩)
    exact energy_ni ((NearlyInternalOn.const _).mul h)
  exact ((regular_clip _ _).ni.mono (subset_univ _)).mul
    (.mul (.div (.mul (.mul hv.ni.fst.fst (.const _)) (.const _)) (.const _)
      (fun _ _ => two_ne_zero))
      ((m left).add (m right)))

omit [Separated p] in
private lemma signed :
    ∃ e : 𝓡, ‖e‖ = 1 ∧ ∀ t ∈ Icc a b, 0 ≤ e * leading f s k v t := by
  obtain ⟨e, u, g⟩ := hv.sign
  refine ⟨e, by rcases u with rfl | rfl <;> simp, fun t ht => ?_⟩
  rw [leading]
  by_cases hc : clip f.time k t = 0
  · rw [hc, zero_mul, mul_zero]
  rw [mul_left_comm]
  apply mul_nonneg clip_nonneg
  rw [strong, ← mul_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (g t ⟨ht, clip_support hc⟩) (gap_pos hl.peak.focus).le) (sq_nonneg _))
      zero_le_two) (add_nonneg (mag_nn ..) (mag_nn ..))

omit hv hl [Separated p] in
private lemma zero_sample (x u g) : sample x u g 0 = 0 := by
  have z (p : Spot) : p.load u 0 = 0 := by
    simpa using load_linear p u 1 0 0
  simp [sample, z]

/-- Price times distance: one factor window from pulse localization. -/
private lemma price [BatteryTheory] {t} (ht : t ∈ Icc a b) :
    ‖t - f.time‖ * ‖leading f s k v t‖ ≤ ‖window‖ * volume f ∧
    ‖t - f.time‖ * ‖meter f s k v t - leading f s k v t‖ ≤
      ‖window‖ * volume f * ‖sp (-0.005)‖ := by
  unfold leading meter
  rw [← mul_sub]
  have nn : 0 ≤ volume f := by unfold volume; positivity
  by_cases hc : clip f.time k t = 0
  · rw [hc, zero_mul, zero_mul]; constructor <;> trop [nn]
  have listens : t ∈ during f a b k := ⟨ht, clip_support hc⟩
  by_cases hr : 3 * window < |t - f.time|
  · have z (x g) : strong x g 0 = 0 := by simp [strong, PlaneKinematics.Shape.Q]
    rw [hv.localize t listens hr, zero_sample, z, sub_self, mul_zero]
    constructor <;> trop [nn]
  have dist : ‖t - f.time‖ ≤ ‖window‖ := by trop [norm_le_of_abs_le (le_of_not_gt hr)]
  have ok := hl.peak.late t ht
  have pair : ‖(v t).Q‖ ≤ ‖(s t).Q‖ ∧ ‖(v t).η‖ ≤ ‖(s t).r‖ := by
    obtain ⟨q, e⟩ := hv.bounded t listens
    unfold level at q
    exact ⟨by trop [ok.norm, q], by trop [ok.norm, e]⟩
  obtain ⟨loop, g⟩ := hl.bright k ht
  have err := Jump.signal hl.peak.focus ok loop g (hv.axis t listens) pair.1 pair.2
  unfold volume
  have cc : ‖clip f.time k t‖ ≤ 1 := clip_small
  obtain ⟨nn', cheap⟩ := weight_price f.time k t
  constructor
  · trop [dist, cc, nn', cheap, norm_strong g (v t), pair.1, mass_Q hl ht dist]
  · trop [dist, cc, nn', cheap, err, mass_Q hl ht dist]

private lemma full [BatteryTheory] {t} (ht : t ∈ during f a b k)
    (hr : |t - f.time| ∈ Icc (0.5 * window) (0.75 * window)) :
    ‖leading f s k v t‖ = volume f := by
  have w : ‖(0.75 : 𝓡)‖ = 1 := by rw [show (0.75 : 𝓡) = 3 / 4 by norm_num]; trop
  have dist : ‖t - f.time‖ ≤ ‖window‖ := by trop [norm_le_of_abs_le hr.2, w]
  obtain ⟨clip, weight⟩ := clip_plateau ht.2 hr.1
  have eq := hv.plateau t ht hr
  unfold level at eq
  rw [leading, clip, one_mul, norm_strong (hl.bright k ht.1).2, weight, volume]
  trop [eq, mass_Q hl ht.1 dist]

omit hv [Separated p] in
private lemma interval (k : Bool) :
    ∃ x y, a ≤ x ∧ x ≤ y ∧ y ≤ b ∧ ‖y - x‖ = ‖window‖ ∧
      ∀ t ∈ Icc x y, listens f.time k t ∧
        |t - f.time| ∈ Icc (0.5 * window) (0.75 * window) := by
  have w : 0 < window := sp_pos _
  suffices ∃ x y, a ≤ x ∧ x ≤ y ∧ y ≤ b ∧ y - x = window / 4 ∧
      ∀ t ∈ Icc x y, listens f.time k t ∧
        |t - f.time| ∈ Icc (0.5 * window) (0.75 * window) from
    let ⟨x, y, l, h, r, e, g⟩ := this; ⟨x, y, l, h, r, by rw [e]; trop, g⟩
  rw [show (0.75 : 𝓡) = 3 / 4 by norm_num, show (0.5 : 𝓡) = 1 / 2 by norm_num]
  cases k
  · refine ⟨f.time - 3 / 4 * window, f.time - 1 / 2 * window,
      ?_, ?_, ?_, by tiny_linarith, fun t ht => ?_⟩
    · tiny_linarith [hl.pre]
    · tiny_linarith
    · tiny_linarith [hl.post]
    have l : t < f.time := by tiny_linarith [ht.2]
    rw [abs_of_neg (sub_neg.mpr l)]
    exact ⟨l, by tiny_linarith [ht.2], by tiny_linarith [ht.1]⟩
  · refine ⟨f.time + 1 / 2 * window, f.time + 3 / 4 * window,
      ?_, ?_, ?_, by tiny_linarith, fun t ht => ?_⟩
    · tiny_linarith [hl.pre]
    · tiny_linarith
    · tiny_linarith [hl.post]
    have l : f.time < t := by tiny_linarith [ht.1]
    rw [abs_of_pos (sub_pos.mpr l)]
    exact ⟨l, by tiny_linarith [ht.1], by tiny_linarith [ht.2]⟩

private lemma exact_read [FamilyTheory] [BatteryTheory] :
    ‖read f a b s k v‖ = ‖window‖ * volume f := by
  have n := hv.ni_leading hl
  have n' := n.mono hl.sub
  -- upper bound via distance-weighted price;
  -- lower bound via a whole listening subinterval with full response.
  have main : ‖intervalIntegral a b (leading f s k v)‖ = ‖window‖ * volume f := by
    refine le_antisymm (norm_intervalIntegral_le_of_center n' _
      (fun _ ht => (hv.price hl (hl.sub ht)).1)) ?_
    obtain ⟨e, eu, g⟩ := hv.signed hl
    obtain ⟨x, y, l, m, r, wide, j⟩ := interval hl k
    have fee := ((NearlyInternalOn.const e).smul n).norm_intervalIntegral_rect
      (C := volume f) g l m r (fun t ht => by
      rw [norm_smul, eu, hv.full hl ⟨Icc_subset_Icc l r ht, (j t ht).1⟩ (j t ht).2, one_mul])
    rwa [wide, intervalIntegral_smul n', norm_smul, eu, one_mul] at fee
  -- Strictly cheaper integrated error.
  have nn := hl.ni k hv.ni
  have err : ‖read f a b s k v - intervalIntegral a b (leading f s k v)‖ ≤
      ‖window‖ * volume f * ‖sp (-0.005)‖ := by
    rw [read, ← intervalIntegral_sub nn n']
    exact norm_intervalIntegral_le_of_center (nn.sub n') _ (fun _ ht => (hv.price hl (hl.sub ht)).2)
  rw [← main] at err ⊢
  trop [err]

end Pulse

/-! ## Terminal law -/

private local instance bank : Terminal := ⟨read⟩

variable [FamilyTheory] [BatteryTheory]

private lemma law : @Law _ _ bank where
  ni {_ _ _ U a b _ _ v} k hl nf ns nv := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact (NearlyInternalOn.const 0).congr (fun _ h => h.elim)
    have n := ni_meter k hl ⟨nf, ns⟩ (v := v) nv
    exact NearlyInternalOn.intervalIntegral_const (n.mono (prod_mono Subset.rfl (hl x hx).sub))
  disc _ _ plot := plot.disk_read _
  congr hl := hl.read_eq
  linear c {_ _ _ _ _ _ _} hl := hl.linear c
  signal := by
    refine ⟨‖window‖ * ‖burst‖ ^ 2 / ‖mu‖, ?_, fun hl hv => ?_⟩
    · unfold window; constructor <;> trop
    · change ‖read _ _ _ _ _ _‖ ∈ _
      rw [hv.exact_read hl, volume]
      constructor <;> trop [hl.peak.focus.norm]

end Terminal

theorem listen [BatteryTheory] [FamilyTheory] :
    WStep (HarmonicTransfer.FarApart)
      (Terminal Terminal.Law : Terminal.Listening) := by
  filter_upwards
  intros
  let := Terminal.bank
  exact ⟨Terminal.bank, Terminal.law, ⟨fun _ _ _ _ _ _ => rfl⟩⟩

end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
