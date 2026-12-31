module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Walk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.ControlAtlasClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField

/-!
# Launch data and solution operators

We specify launch data separately for each half of the leg in its
own chamber; this is a useful way to mix data given at a common brim
with data given in the overlap with a slot (PRS III). The latter
are often only given on certain live slots; the `track` operation copies
them to all echoes, in both directions.

Then we obtain the full exterior solution with its jet costs and
support conditions, in terms of these launch data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Data on one half of each ray, in both channels. -/
abbrev Strip := Bool → UnitID → Label → ℝ → Ten ℝ

/-- Collect strips on both sides. -/
def roll (v : Half → Strip) : Duo Start :=
  fun b i k => v k b i

/-- Abbreviation for using different strips on the two sides. -/
def sides (back out : Strip) : Half → Strip
  | .back => back
  | .out => out

section

variable {s : Site} {i : UnitID} {l : Label} {u : Cue}

lemma used_iff : u.uses s i ↔ s.home i ∧ (u.pin → i.origin = u.side) := by
  by_cases h : u.pin <;> simp [Cue.uses, h]

open scoped Classical in
/-- Copy data from live slots. -/
def track (s : Site) (u : Cue) (z : ℂ) (v : Strip) : Strip :=
  fun b i =>
    let j := i.reduce s.ticks
    if u.uses s j then fun l θ => rotate (z ^ i.epoch s.ticks) (fun c => v c j l θ) b
    else 0

lemma track_yes (h : u.uses s (i.reduce s.ticks)) (z v b) :
    track s u z v b i =
      fun l θ => rotate (z ^ i.epoch s.ticks) (fun c => v c (i.reduce s.ticks) l θ) b :=
  ite_eq_left h

lemma track_no (h : ¬u.uses s (i.reduce s.ticks)) (z v b) :
    track s u z v b i = 0 :=
  ite_eq_right h

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma identity_spin (f : Duo E) (b : Bool) : rotate 1 f b = f b := by
  cases b <;> simp [rotate, Replay.probe]

lemma twice_spin (z w : ℂ) (f : Duo E) (b : Bool) :
    rotate (z * w) f b = rotate z (rotate w f) b := by
  unfold rotate
  rw [← mul_assoc]
  generalize Replay.probe b * z = t
  simp [Complex.mul_re, Complex.mul_im, Replay.probe]
  module

end

lemma track_used (h : u.uses s i) (z v b) : track s u z v b i = v b i := by
  have e := (used_iff.mp h).1.2
  rw [track_yes (UnitID.reduce_eq e |>.symm ▸ h), UnitID.reduce_eq e, Tag.epoch_eq_zero e,
    zpow_zero]
  exact funext fun _ => funext fun _ => identity_spin _ _

lemma track_next {z : ℂ} (hz : z ≠ 0) (hp : 0 < s.ticks) (u : Cue)
    (v : Strip) (i l θ b) :
    track s u z v b (i.shift s.ticks) l θ =
      rotate z (fun c => track s u z v c i l θ) b := by
  have e := i.reduce_shift_mul 1 s.ticks
  have j := i.epoch_shift_mul 1 hp
  rw [one_mul] at e j
  classical
  simp only [track, e, j]
  split
  · rw [add_comm, zpow_add₀ hz, zpow_one]
    exact twice_spin ..
  · simp [rotate]

lemma track_dry {v : Strip} {θ : ℝ}
    (h : u.uses s (i.reduce s.ticks) → ∀ b, v b (i.reduce s.ticks) l θ = 0)
    (z b) : track s u z v b i l θ = 0 := by
  by_cases e : u.uses s (i.reduce s.ticks)
  · rw [track_yes e]; simp [rotate, h e]
  · rw [track_no e]; rfl

lemma Walk.ticks_pos (G : Walk s) : 0 < s.ticks :=
  Nat.lt_of_lt_of_le (by decide) G.regular.ticks

lemma Walk.size_reduce (G : Walk s) (hi : s.has i) (l : Label) :
    s.way.size (i.reduce s.ticks) l = s.way.size i l := by
  have hj : s.has (i.reduce s.ticks) := hi
  have e : s.way.size ((i.reduce s.ticks).shift (i.epoch s.ticks * s.ticks)) = _ :=
    (G.repeat_echo (i.epoch s.ticks)).size hj
  rw [UnitID.shift_reduce] at e
  exact congrFun e.symm _

lemma Walk.fits_reduce (G : Walk s) (f : Fits s i l) : Fits s (i.reduce s.ticks) l :=
  ⟨f.has, by rw [G.size_reduce f.has]; exact f.size⟩

lemma rowCost_shift {z : ℂ} (hz : z ≠ 0) (hp : s.period ≠ 0)
    (i : UnitID) (k : ℤ) :
    rowCost s z (i.shift (k * s.ticks)) = rowCost s z i * ‖z ^ k‖ := by
  rw [rowCost, rowCost, UnitID.shift_toTag, Tag.shift_slot, shift_add, mul_add, Real.exp_add]
  congr 1
  rw [← Real.exp_log (norm_pos_iff.mpr (zpow_ne_zero k hz)), norm_zpow, Real.log_zpow]
  congr 1

  rw [Site.bias, shift_mul, ← Site.period]
  field_simp

lemma norm_power {z : ℂ} (hz : z ≠ 0) (hb : 0 ≤ s.bias z) (G : Walk s)
    (i : UnitID) : ‖z ^ i.epoch s.ticks‖ ≤ rowCost s z i := by
  have hp : s.period ≠ 0 := (one_pos.trans_le G.regular.one_le_period).ne'
  have e := rowCost_shift hz hp (i.reduce s.ticks) (i.epoch s.ticks)
  rw [UnitID.shift_reduce] at e
  rw [e]
  apply le_mul_of_one_le_left (norm_nonneg _)
  apply Real.one_le_exp
  refine mul_nonneg hb (mul_nonneg ?_ (Real.log_nonneg (by norm_num)))
  exact_mod_cast (i.reduce_home G.ticks_pos).1

end

/-! ## Strip predicates -/

variable (w : Theater) (r : Ask)

/-- Prices of launch data on one leg, plus pin and twist conditions. -/
structure Stamp (k : Half) (v : Hy Strip) : Prop where
  jet (b : Bool) (i : Hy UnitID) (l : Hy Label) (θ : Hy ℝ) : Ev (Fits w.site i l) →
    SmoothJetAt w.scale.sub (rowCost w.site r.z i) (Function.uncurry (v b i)) (l, θ)
  twist : Ev (∀ i l, Fits w.site i l → ∀ θ b, v b (i.shift w.site.ticks) l θ =
    rotate r.z (fun c => v c i l θ) b)
  pin : r.pin → Ev (∀ i l, Fits w.site i l → (k = .back ∨ i.origin ≠ r.side) →
    ∀ θ b, v b i l θ = 0)

/-- The additional amplitude conditions. -/
structure Flicker (k : Half) (n : ℕ) (v : Hy Strip) : Prop extends Stamp w r k v where
  narrow (δ : ℝ) (hδ : 0 < δ) (i : Hy UnitID) (l : Hy Label) :
    Ev (Fits w.site i l) → Ev (δ ≤ w.site.way.size i l) →
    ∀ b : Bool, Ev (∀ θ, v b i l θ = 0)
  music (i : Hy UnitID) (l : Hy Label) :
    Ev (Fits w.site i l) → ∀ b : Bool, ∃ m : ℕ, Ev (Musical m n (v b i l))

variable {w r} {k : Half} {n : ℕ}

lemma Stamp.zero : Stamp w r k 0 where
  jet _ _ _ _ _ := JAt.zero
  twist := Ev.of_forall fun _ _ _ _ _ => by simp [rotate]
  pin _ := Ev.of_forall fun _ _ _ _ _ _ => rfl

lemma Flicker.zero : Flicker w r k n 0 where
  toStamp := .zero
  narrow _ _ _ _ _ _ _ := Ev.of_forall fun _ => rfl
  music _ _ _ _ := ⟨0, Ev.of_forall Musical.zero⟩

section

lemma scale_by_small {b : Budget} {x : Hy Frame} {f : Hy (Frame → Ten ℝ)} {c d : Hy ℝ}
    (hf : SmoothJetAt b 1 f x) (hc : Ev (|c| ≤ d)) :
    SmoothJetAt b d (fun y => (c : ℝ) • f y) x := by
  have h : SmoothJetAt b d (fun _ => (c : ℝ)) x := by
    apply JAt.const
    exact Budget.Bound.of_le (Ev.of_forall (norm_nonneg _)) hc
  simpa only [mul_one] using h.smul hf

variable (G : Ev (Walk w.site))
include G

lemma Stamp.copy (hz : Ev (r.z ≠ 0)) (hb : Ev (0 ≤ w.site.bias r.z)) (pk : r.pin → k ≠ .back)
    (v : Hy Strip)
    (jet : ∀ (i : Hy UnitID), Ev (r.cue.uses w.site i) → ∀ (l : Hy Label),
      Ev (Fits w.site i l) → ∀ (b : Bool) (θ : Hy ℝ),
        SmoothJetAt w.scale.sub 1 (Function.uncurry (v b i)) (l, θ)) :
    Stamp w r k (track w.site r.cue r.z v) where
  twist := by
    filter_upwards [G, hz] with _ G hz i l _ θ b using track_next hz G.ticks_pos ..
  pin hr := Ev.of_forall fun i l _ he θ b => track_dry
    (fun h => ((he.resolve_left (pk hr)) ((used_iff.mp h).2 hr)).elim) _ _
  jet b i l θ f := by
    by_cases h : Ev (r.cue.uses w.site (i.reduce w.site.ticks))
    · have ht := jet _ h l (by filter_upwards [G, f] with _ G f using G.fits_reduce f)
      have bound : Ev (‖Replay.probe b * r.z ^ i.epoch w.site.ticks‖ ≤ rowCost w.site r.z i) := by
        filter_upwards [hz, hb, G] with _ hz hb G
        rw [norm_mul, show ‖Replay.probe b‖ = 1 by cases b <;> simp [Replay.probe], one_mul]
        exact norm_power hz hb G i
      apply ((scale_by_small (ht false θ) (bound.mono fun e =>
        (Complex.abs_re_le_norm _).trans e)).sub (scale_by_small (ht true θ)
        (bound.mono fun e => (Complex.abs_im_le_norm _).trans e))).congr
      exact h.mono fun he => .of_forall fun x => by
        rw [Function.uncurry, track_yes he]
        rfl
    · exact JAt.zero.congr ((ev_not.mpr h).mono fun he => .of_forall fun x => by
        rw [Function.uncurry, track_no he]
        rfl)

lemma Flicker.copy (v : Hy Strip) (st : Stamp w r k (track w.site r.cue r.z v))
    (narrow : ∀ δ : ℝ, 0 < δ → ∀ (i : Hy UnitID), Ev (r.cue.uses w.site i) →
      ∀ (l : Hy Label), Ev (Fits w.site i l) → Ev (δ ≤ w.site.way.size i l) →
        ∀ b : Bool, Ev (∀ θ, v b i l θ = 0))
    (music : ∀ (i : Hy UnitID), Ev (r.cue.uses w.site i) → ∀ (l : Hy Label),
      Ev (Fits w.site i l) → ∀ b : Bool, ∃ m : ℕ, Ev (Musical m n (v b i l))) :
    Flicker w r k n (track w.site r.cue r.z v) where
  toStamp := st
  narrow δ hδ i l f he b := by
    by_cases h : Ev (r.cue.uses w.site (i.reduce w.site.ticks))
    · have hf := narrow δ hδ _ h l (by filter_upwards [G, f] with _ G f using G.fits_reduce f)
        (by filter_upwards [G, f, he] with _ G f he; rwa [G.size_reduce f.has])
      exact Ev.mono (eventually_all.mpr hf) fun hf θ => track_dry (fun _ c => hf c θ) _ b
    · exact (ev_not.mpr h).mono fun h _ => track_dry (fun e => (h e).elim) _ b
  music i l f b := by
    by_cases h : Ev (r.cue.uses w.site (i.reduce w.site.ticks))
    · have hf := music _ h l (by filter_upwards [G, f] with _ G f using G.fits_reduce f)
      obtain ⟨m, hm⟩ := hf false
      obtain ⟨m', hm'⟩ := hf true
      refine ⟨max m m', ?_⟩
      filter_upwards [h, hm, hm'] with _ h hm hm'
      rw [track_yes h]
      exact ((hm.mono (le_max_left _ _)).const_smul _).sub
        ((hm'.mono (le_max_right _ _)).const_smul _)
    · refine ⟨0, (ev_not.mpr h).mono fun h => ?_⟩
      rw [track_no h]
      exact Musical.zero

end

section

/-! ## Collecting strips -/

abbrev Stamped (w : Theater) (r : Ask) (d : Hy (Duo Start)) : Prop :=
  ∀ k : Half, Stamp w r k (fun b i => d b i k)

abbrev Flickers (w : Theater) (r : Ask) (n : ℕ) (d : Hy (Duo Start)) : Prop :=
  ∀ k : Half, Flicker w r k n (fun b i => d b i k)

variable {d : Hy (Duo Start)}

lemma Flickers.stamped (h : Flickers w r n d) : Stamped w r d :=
  fun k => (h k).toStamp

lemma select_finite {α : Type} [Finite α] (x : Hy α) : ∃ a : α, Ev ((x : α) = a) := by
  by_contra! h
  have : Ev (∀ a : α, (x : α) ≠ a) :=
    eventually_all.mpr fun a => ev_not.mpr (h a)
  obtain ⟨_, hx⟩ := Filter.Eventually.exists this
  exact hx _ rfl

lemma Stamped.jet (h : Stamped w r d) (b : Bool) (i : Hy UnitID) (k : Hy Half)
    (l : Hy Label) (θ : Hy ℝ) (f : Ev (Fits w.site i l)) :
    SmoothJetAt w.scale.sub (rowCost w.site r.z i) (Function.uncurry (d b i k)) (l, θ) := by
  obtain ⟨k, hk⟩ := select_finite k
  exact ((h k).jet b i l θ f).congr (hk.mono fun e => .of_forall fun x => by rw [e])

lemma Stamped.twist (h : Stamped w r d) : Ev (StartTwist w.site r.z d) :=
  ev_forall.mpr fun _ => eventually_all.mpr fun k => (h k).twist.all _

lemma Stamped.spare {a : Plan} (h : Stamped w r d)
    (hu : a.cue = r.cue) (hr : r.pin → a.rim) :
    Ev (∀ b, Spare w.site a (d b)) := by
  simp only [Spare, hu]
  refine eventually_all.mpr fun b => ?_
  by_cases hp : r.pin
  · filter_upwards [eventually_all.mpr fun k => (h k).pin hp] with _ h _
    exact ⟨hr hp, fun i k l f e θ => h k i l f e θ b⟩
  · exact Ev.of_forall fun e => (hp e).elim

lemma Flickers.narrow (h : Flickers w r n d) (δ : ℝ) (hδ : 0 < δ) :
    Ev (∀ b, Narrow w.site δ (d b)) :=
  eventually_all.mpr fun b => ev_forall.mpr fun i => eventually_all.mpr fun k =>
    ev_forall.mpr fun l => ev_imp.mpr fun f => ev_imp.mpr fun e =>
      (h k).narrow δ hδ i l f e b

lemma Flickers.music (h : Flickers w r n d) :
    ∃ m : ℕ, Ev (∀ b i k l, Fits w.site i l → Musical m n (d b i k l)) := by
  refine (uniformize
    (fun m (x : Bool × UnitID × Half × Label) =>
      Fits w.site x.2.1 x.2.2.2 → Musical m n (d x.1 x.2.1 x.2.2.1 x.2.2.2))
    (Ev.of_forall fun _ _ _ e hk f => (hk f).mono e) ?_).imp
      fun _ hm => hm.mono fun hk b i k l => hk (b, i, k, l)
  · intro x
    by_cases f : Ev (Fits w.site x.2.1 x.2.2.2)
    · obtain ⟨b, hb⟩ := select_finite x.1
      obtain ⟨k, hk⟩ := select_finite x.2.2.1
      obtain ⟨m, hm⟩ := (h k).music _ _ f b
      refine ⟨m, ?_⟩
      filter_upwards [hb, hk, hm] with _ hb hk hm _
      rw [hb, hk]
      exact hm
    · exact ⟨0, (ev_not.mpr f).mono fun h f => (h f).elim⟩

end

/-! ## Reading rollout in Cartesian variables -/

/-- Inputs to the exterior step. -/
structure Studio (w : Theater) (r : Ask) : Prop extends Lit w where
  walk : Ev (Walk w.site)
  loops : Ev (Loops w.site)
  brim : Ev (r.cue.brim ⊆ w.site.exterior)
  climate : w.Climate
  wind : Wind w r

variable {p : Hy Leg} {i : Hy UnitID} {l : Hy Label} {θ t : Hy ℝ}
variable {a : Plan} {v : Voice} {g : Hy (Duo WaveFn)}

namespace Studio
open scoped Ultra.Grow

variable (P : Studio w r)
include P

lemma size_jet (f : Ev (Fits w.site i l)) :
    SmoothJetAt w.scale.sub 1 (w.site.way.size i) l := by
  have fare := P.climate.rig.fare (f.mono fun k => k.has)
  have h := fare.label (f.mono fun k => k.small)
  exact (fare.size (by ugrow [h])).mono_budget w.toLoc.level_le_sub

private lemma age_ok (h : Ev (Clear w.site p l t)) : Ev (p.i.age t ≤ 100 * w.site.H p.i) := by
  filter_upwards [P.walk, h] with _ G k
  linarith only [k.age, G.large k.has]

lemma place_slide (h : Ev (Clear w.site p l t)) :
    Slide w.scale.sub (Function.uncurry (place w.site p)) (l, t) := by
  have k := P.climate.rig.ray_pass (h.mono fun k => k.toPass) (P.age_ok h)
  simpa only [sub_add_cancel] using!
    (Slide.of_jet k.place).add (Slide.const (w.site.way.event p.i))

lemma label_slide (h : Ev (Clear w.site p l t)) :
    Slide w.scale.sub (w.site.way.label p.c) (place w.site p l t) := by
  have a := h.mono fun k => k.on
  exact .of_jet (P.climate.rig.lane a (P.climate.rig.far a (h.mono fun k => k.ext))
    (P.age_ok h)).label

omit P in
private lemma field (h : Ev (Clear w.site p l t)) :
    Ev (rad (sp (place w.site p l t)) ≤ 0.14) :=
  h.mono fun k => (show rad (sp _) < 0.138 from k.field).le.trans (by norm_num)

variable [FieldAPI]

lemma restrict {M : Hy ℝ} {f : Hy WaveFn} (h : Ev (Clear w.site p l t))
    (hf : CJfast w.scale.sub M f (cart w.site p l t) θ) :
    SmoothJetAt w.scale.sub M (fun y : Station => source w.site f p y.1.1 y.1.2 y.2)
      ((l, θ), t) := by
  have j := (cjfast_put (field h)).mp hf
  have id : Slide w.scale.sub (fun y : Station => y) ((l, θ), t) := .id
  exact (((id.fst.fst.pair id.snd).thenDo (P.place_slide h)).pair id.fst.snd).pre j

lemma render {M : Hy ℝ} {f : Hy WaveFn} {g : Hy (Station → Ten ℝ)}
    (eq : Ev (∀ l t, Clear w.site p l t → ∀ θ, f (cart w.site p l t, θ) = g ((l, θ), t)))
    (h : Ev (Clear w.site p l t)) (hg : SmoothJetAt w.scale.sub M g ((l, θ), t)) :
    CJfast w.scale.sub M f (cart w.site p l t) θ := by
  have id : Slide w.scale.sub (fun y : V 4 × ℝ => y) (place w.site p l t, θ) := .id
  have s := ((id.fst.thenDo (P.label_slide h)).pair id.snd).pair
    (show Slide _ (fun y => y.1 0) _ from ⟨id.fst.center.apply 0⟩)
  apply (cjfast_put (field h)).mpr
  refine (s.pre (hg.congr_point ?_)).congr ?_

  · filter_upwards [P.walk, h] with _ G k
    exact Prod.ext (Prod.ext (G.label_eq k.on).symm rfl) rfl
  · filter_upwards [P.walk, h, eq] with _ G k eq
    filter_upwards [continuousAt_fst.eventually (G.near_clear k)] with y ⟨h, e⟩
    rw [← eq _ _ h, cart, e]

lemma windy : Windy w r.z := ⟨P.wind.bias, P.wind.bias_nonneg⟩

lemma weight (h : Ev (Clear w.site p l t)) :
    w.site.weight r.z (cart w.site p l t) ≐[w.scale.sub]
      Real.exp (w.site.bias r.z * t) :=
  (P.wind.weight_put (field h)).mono w.toLoc.level_le_sub

lemma weight_phase (h : Ev (Clear w.site p l t)) :
    w.site.weight r.z (cart w.site p l t) ≐[w.scale.sub] toll w.site .phase r.z p.i t := by
  simpa only [toll, Voice.cost, Voice.delta, neg_zero, zero_mul, Real.exp_zero, mul_one]
    using P.weight h

lemma weight_wave (h : Ev (Clear w.site p l t)) :
    w.site.weight r.z (cart w.site p l t) * fading (p.i.age t) ≐[w.scale.sub]
      toll w.site .wave r.z p.i t :=
  (P.weight h).mul (.refl _)

lemma toll_le (v : Voice) (h : Ev (Clear w.site p l t)) :
    toll w.site v r.z p.i t ≲[w.scale.sub] w.site.weight r.z (cart w.site p l t) := by
  have c : v.cost (p.i.age t) ≲[w.scale.sub] 1 := by
    apply Budget.Bound.mono _ w.toLoc.level_le_sub
    have d : v.delta * max (-p.i.age t) 0 ≲[Budget.level 1] 1 := by ugrow [P.young h]
    rw [← Real.exp_zero]
    apply exp_bound d
    refine Ev.of_forall ?_
    intro
    rw [add_zero, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by cases v <;> norm_num [Voice.delta])
  unfold toll
  ugrow [c, (P.weight h).2]

end Studio

/-- Exterior signal with lane decay. -/
structure Tuned (w : Theater) (r : Ask) (v : Voice) (g : Hy (Duo WaveFn)) : Prop
    extends SoundFast w r w.site.exterior g where
  cost (b : Bool) (p : Hy Leg) (l : Hy Label) (θ t : Hy ℝ) :
    Ev (Clear w.site p l t) →
    CJfast w.scale.sub (toll w.site v r.z p.i t) (g b) (cart w.site p l t) θ

def screen (s : Site) (a : Plan) (g : Duo WaveFn) (d : Duo Start) : Duo WaveFn :=
  fun b => paint s a (g b) (d b)

lemma exterior_ne {s : Site} {x : V 4} (h : x ∈ s.exterior) : x ≠ 0 := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact putAt_ne _ _

lemma smooth_fast (h : SoundFast w r w.site.exterior g) :
    Ev (∀ x ∈ w.site.exterior, ∀ b θ, ContDiffAt ℝ ∞ (g b) (x, θ)) :=
  h.sm.mono fun h x hx => h x hx (exterior_ne hx)

lemma cj_move {b : Budget} {M N : Hy ℝ} {f : Hy WaveFn} {x y : Hy (V 4)}
    (h : CJfast b M f x θ) (e : Ev ((x : V 4) = y)) (eq : Ev ((M : ℝ) = N)) :
    CJfast b N f y θ :=
  ((h.mono (.of_ev_eq eq)).congr_point (y := (dir (y : V 4), (θ : ℝ)))
    (e.mono fun he => Prod.ext (congrArg dir he) rfl)).congr
      (e.mono fun he => by dsimp only; rw [he])

/-- The full setup. -/
structure Broadcast (w : Theater) (r : Ask) (a : Plan) (g : Hy (Duo WaveFn)) (d : Hy (Duo Start)) :
    Prop extends Studio w r where
  cue : a.cue = r.cue
  rim : r.pin → a.rim
  tuned : Tuned w r a.voice g
  stamp : Stamped w r d

variable {d : Hy (Duo Start)}

namespace Broadcast
variable [FieldAPI] (B : Broadcast w r a g d)
include B

lemma supply (b : Bool) : Supplied w r.z a (g b) (d b) where
  toWindy := B.windy
  toLit := B.toLit
  source_sm := (smooth_fast B.tuned.toSoundFast).mono fun h x hx => h x hx b
  source_jet _ _ _ _ h := B.restrict h (B.tuned.cost b _ _ _ _ h)
  d_jet := B.stamp.jet b

lemma casting : Ev (∀ b, Casting w.site a (g b) (d b)) :=
  eventually_all.mpr fun b =>
    (B.supply b).casting (B.walk.mono fun G _ _ _ h => G.marks_sm h)

lemma cost (b : Bool) (h : Ev (Clear w.site p l t)) (θ : Hy ℝ) :
    CJfast w.scale.sub (toll w.site a.voice r.z p.i t)
      (screen w.site a g d b) (cart w.site p l t) θ := by
  have id : Slide w.scale.sub (fun y : Station => y) ((l, θ), t) := .id
  have tap := (id.fst.fst.pair id.snd).pre (taper_jet (p := p) a.voice
    (B.size_jet (h.mono fun k => k.fits)))
  refine B.render ?_ h (scale_jet tap ((B.supply b).raw_jet h θ))
  exact B.casting.mono fun C _ _ k => (C b).painted k

omit [FieldAPI] in
lemma outside (b : Bool) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior))
    (h : ¬Ev (x ∈ w.site.surround)) {M : Hy ℝ} :
    CJfast w.scale.sub M (screen w.site a g d b) x θ := by
  have z : CJfast w.scale.sub M (fun _ => (0 : Ten ℝ)) x θ := JAt.zero
  apply z.change
  filter_upwards [B.walk, hx, ev_not.mpr h] with _ G hx h
  filter_upwards [continuousAt_fst.eventually (G.paint_outside a hx h)] with y hy
  exact hy _ _ _

lemma result : Tuned w r a.voice (screen w.site a g d) where
  twist := by
    filter_upwards [B.loops, B.casting, B.tuned.twist, B.stamp.twist] with _ L C hg hd
    exact twist_paint L C hg hd
  support := by
    filter_upwards [B.walk, B.casting, B.tuned.support, B.stamp.spare B.cue B.rim]
      with _ G C hg hd x _ he b
    rw [← B.cue] at hg he
    exact (C b).shape_paint G (fun _ hx h => hg _ hx h b) (hd b) he
  jets b x θ hx := by
    by_cases h : Ev (x ∈ w.site.surround)
    · obtain ⟨p, hp⟩ := ev_exists.mp ((B.walk.and h).mono fun hh => hh.1.surround_view hh.2)
      obtain ⟨l, hl⟩ := ev_exists.mp hp
      obtain ⟨t, ht⟩ := ev_exists.mp hl
      obtain ⟨k, e⟩ := ev_and.mp ht
      exact cj_move ((B.cost b k θ).mono (B.toll_le a.voice k)) e
        (e.mono fun he => congrArg _ he)
    · exact B.outside b hx h
  cost b _ _ _ _ h := B.cost b h _

lemma solves :
    Ev (∀ b x, x ∈ target w.site a.voice → ∀ θ,
      test w.site a.voice (fun y => screen w.site a g d b (y, θ)) x = g b (x, θ)) := by
  filter_upwards [B.walk, B.casting, smooth_fast B.result.toSoundFast]
    with _ G C hs b x hx θ
  obtain ⟨p, l, t, h, rfl, hn, ha⟩ := G.target_view hx
  exact (C b).solves h hn ha θ ((hs _ hx.1 b θ).fun_comp (cart w.site p l t)
    (contDiffAt_id.prodMk contDiffAt_const))

end Broadcast

/-! ## Wave-specific reading -/

namespace Studio
variable [FieldAPI] (P : Studio w r)
include P

lemma wave_tuned (hg : Wave w r n g) : Tuned w r .wave g where
  toSoundFast := hg.toSoundFast
  cost b p l θ t h := by
    refine JAt.mono ?_ (P.weight_wave h).1
    obtain ⟨c, hc⟩ := select_finite p.c
    let y : Hy (V 4) := place w.site p l t
    have he : Ev (putAt c y ∈ w.site.exterior ∧ ∃ m, w.site.way.On c p.i m y) := by
      filter_upwards [hc, h] with _ hc k
      rw [← hc]
      exact ⟨k.cartesian, _, k.on⟩
    have e : Ev (putAt c y = cart w.site p l t) :=
      hc.mono fun hc => by rw [← hc]; rfl
    exact cj_move (hg.decay b c p.i y θ he) e (e.mono fun e => by rw [e]; rfl)

end Studio

lemma thin (hg : Wave w r n g) {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ b, Thin w.site δ (g b)) :=
  (hg.lane δ hδ).mono fun h b x hx he => (h x hx he).self_of_nhds b

def wavePlan (u : Cue) (rim : Bool) : Plan := ⟨.wave, u, rim⟩

structure LiveWave (w : Theater) (r : Ask) (rim : Bool) (n : ℕ)
    (g : Hy (Duo WaveFn)) (d : Hy (Duo Start)) : Prop extends Studio w r where
  pin : r.pin → rim
  wave : Wave w r n g
  flickers : Flickers w r n d

namespace LiveWave
variable [FieldAPI] {rim : Bool} (P : LiveWave w r rim n g d)
include P

lemma broadcast : Broadcast w r (wavePlan r.cue rim) g d :=
  ⟨P.toStudio, rfl, P.pin, P.wave_tuned P.wave, P.flickers.stamped⟩

lemma casting : Ev (∀ b, Casting w.site (wavePlan r.cue rim) (g b) (d b)) :=
  P.broadcast.casting

lemma result : Wave w r n (screen w.site (wavePlan r.cue rim) g d) where
  toSoundFast := P.broadcast.result.toSoundFast
  lane d₀ hd := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 16))
    filter_upwards [P.walk, P.casting, thin P.wave hδ, P.flickers.narrow δ hδ]
      with _ G C hg hn x hx he
    exact (G.separate (lt_min_iff.mp h).1 (lt_min_iff.mp h).2 hx he).mono
      fun y hy b => (C b).narrow G (hg b) (hn b) y hy

  music := by
    obtain ⟨m, hm⟩ := P.wave.music
    obtain ⟨k, hk⟩ := P.flickers.music
    refine ⟨max m k, ?_⟩
    filter_upwards [P.casting, hm, hk] with _ C hm hk x _ b
    exact (C b).music (fun _ hx => (hm _ hx b).mono (le_max_left _ _))
      (fun i h l f => (hk b i h l f).mono (le_max_right _ _)) x
  decay b c i y θ h := by
    by_cases he : Ev (putAt c y ∈ w.site.surround)
    · obtain ⟨l, hl⟩ := ev_exists.mp (h.mono fun h => h.2)
      let p : Hy Leg := viaLeg w.site c i l y
      have k : Ev (Clear w.site p l (y 0)) := by
        filter_upwards [P.walk, hl, he] with _ G h he using G.via_surround h he
      have e : Ev (cart w.site p l (y 0) = putAt c y) := hl.mono fun h => cart_via h
      exact cj_move ((P.broadcast.cost b k θ).mono (P.weight_wave k).2) e
        (e.mono fun e => by rw [e]; rfl)
    · exact P.broadcast.outside b (h.mono fun h => h.1) he

lemma solves {f : Hy (Duo WaveFn)} (hf : Wave w r n f)
    (hs : Ev (∀ b, g b = sound (f b))) :
    Ev (∀ b z, z.1 ∈ w.site.young →
      w.site.W (screen w.site (wavePlan r.cue rim) g d b) z = -f b z) := by
  obtain ⟨_, hm⟩ := hf.music
  filter_upwards [P.broadcast.solves, smooth_fast P.result.toSoundFast, hs, hm]
    with _ h sm hs hm b z hz
  refine sound_solves (exterior_ne hz.1) (hm _ hz.1 b) (sm _ hz.1 b) ?_ z.2
  intro θ
  rw [← hs]
  exact h b _ hz θ

end LiveWave

lemma zero_wave : Wave (E := Ten ℝ) w r n 0 where
  twist := Ev.of_forall fun _ _ _ _ => by simp [rotate]
  support := Ev.of_forall fun _ _ _ _ _ => rfl
  jets _ _ _ _ := JAt.zero
  lane _ _ := Ev.of_forall fun _ _ _ => .of_forall fun _ _ _ => rfl
  decay _ _ _ _ _ _ := JAt.zero
  music := ⟨0, Ev.of_forall fun _ _ _ => Musical.zero⟩

/-! ## Brim launches -/

def brimPoint (s : Site) (u : Cue) (i : UnitID) (l : Label) : V 4 :=
  cart s (here i .back) l (meet s u (here i .back) l)

def brimData (s : Site) (u : Cue) (f : Duo WaveFn) : Strip :=
  fun b i l θ => f b (brimPoint s u i l, θ)

namespace Studio
variable [FieldAPI] (P : Studio w r)
include P

lemma brim_flicker (hg : Wave w r n g) :
    Flicker w r .back n (brimData w.site r.cue g) where

  jet b i l θ f := by
    let p : Hy Leg := here i .back
    have k : Ev (Clear w.site p l (Light.meet w.site r.cue p l)) := by
      filter_upwards [P.aligned, f] with _ A f using A.meet_here f r.cue
    obtain ⟨ha, hs⟩ := P.meet r.cue p l f
    have id : Slide w.scale.sub (fun y : Frame => y) (l, θ) := .id
    exact ((id.pair (id.fst.thenDo hs)).pre
      (P.restrict k ((P.wave_tuned hg).cost b _ _ θ _ k))).mono (P.windy.early .wave ha).1
  twist := by
    filter_upwards [P.aligned, P.loops, hg.twist] with _ A L ht i l f θ b
    have e := L.cart_next (A.meet_here f r.cue)
    rw [← L.meet_next (p := here i .back) f r.cue, again_here] at e
    simp only [brimData, brimPoint]
    rw [e]
    exact ht θ _ (A.meet_here f r.cue).cartesian b
  pin hp := by
    filter_upwards [P.walk, P.aligned, hg.support] with _ G A hs i l f _ θ b
    exact hs _ (A.meet_here f r.cue).cartesian (brim_shape hp (G.brim f r.cue _)) b θ
  narrow δ hδ i l f he b := by
    filter_upwards [P.walk, P.aligned, thin hg hδ, f, he] with _ G A ht f he
    have k := A.meet_here f r.cue
    exact ht b _ k.cartesian (fun h => (G.width_of_beam k h).not_ge he)
  music i l f b := by
    obtain ⟨m, hm⟩ := hg.music
    refine ⟨m, ?_⟩

    filter_upwards [hm, P.aligned, f] with _ hm A f
    exact hm _ (A.meet_here f r.cue).cartesian b

end Studio

lemma LiveWave.launch [FieldAPI] (P : LiveWave w r true n g d) {f : Hy (Duo WaveFn)}
    (hf : Wave w r n f)
    (e : Ev (∀ b i, d b i .back = brimData w.site r.cue f b i)) :
    Ev (∀ b z, z.1 ∈ r.cue.brim →
      screen w.site (wavePlan r.cue true) g d b z = f b z) := by
  have ten : (0:ℝ) < 10 := by norm_num
  filter_upwards [P.walk, P.brim, P.casting, thin P.result ten, thin hf ten, e]
    with _ G br C ht hf e b z hz
  exact (C b).launch G rfl (ht b) (hf b)
    (fun i l _ θ => congrFun (congrFun (e b i) l) θ) (br hz) hz z.2

/-! ## Phase-specific reading -/

def phasePlan (u : Cue) : Plan := ⟨.phase, u, u.pin⟩

def whisper (e : Duo PhaseFn) : Duo WaveFn :=
  fun b z _ => -e b z.1

/-- Take one scalar component. -/
def low (s : Site) (u : Cue) (e : Duo PhaseFn) (d : Duo Start) : Duo PhaseFn :=
  fun b x => screen s (phasePlan u) (whisper e) d b (x, 0) 0

structure LivePhase (w : Theater) (r : Ask) (e : Hy (Duo PhaseFn))
    (d : Hy (Duo Start)) : Prop extends Studio w r where
  slow : Slow w r e
  stamped : Stamped w r d

variable {e : Hy (Duo PhaseFn)}

lemma whispered (h : Slow w r e) :
    SoundFast w r w.site.exterior (whisper e) where
  support := h.support.mono fun h x hx he b _ => funext fun _ => by
    simp [whisper, h x hx he b]
  twist := h.twist.mono fun h _ x hx b => funext fun _ => by
    simp only [whisper, rotate, Pi.sub_apply, Pi.smul_apply, h x hx b]
    rw [smul_neg, smul_neg, neg_sub_neg, neg_sub]
  jets b x θ hx := by
    have i : Slide w.scale.sub (fun y : V 4 × ℝ => y) (dir x, θ) := .id
    exact .pi fun _ => (i.fst.pre (h.jets b x hx)).neg

namespace LivePhase
variable [FieldAPI] (P : LivePhase w r e d)
include P

lemma broadcast : Broadcast w r (phasePlan r.cue) (whisper e) d where
  toStudio := P.toStudio
  cue := rfl
  rim h := h
  tuned := ⟨whispered P.slow, fun b _ _ θ _ h =>
    ((whispered P.slow).jets b _ θ (h.mono fun k => k.cartesian)).mono (P.weight_phase h).1⟩
  stamp := P.stamped

lemma casting : Ev (∀ b, Casting w.site (phasePlan r.cue) (whisper e b) (d b)) :=
  P.broadcast.casting

lemma result : Phase w r (low w.site r.cue e d) where
  support := P.broadcast.result.support.mono fun h x hx he b => congrFun (h x hx he b 0) 0
  twist := P.broadcast.result.twist.mono fun h x hx b => congrFun (h 0 x hx b) 0
  jets b x hx :=
    ((Slide.id.pair (Slide.const _)).pre (P.broadcast.result.jets b x 0 hx)).apply 0
  lane := Ev.of_forall fun x _ h _ => by
    simp [low, screen, paint, empty_off h]

lemma solves :
    Ev (∀ b x, x ∈ w.site.aperture → w.site.D (low w.site r.cue e d b) x = -e b x) :=
  P.broadcast.solves.mono fun h b x hx => congrFun (h b x hx 0) 0

end LivePhase

end

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Phase readings -/

open MeasureTheory

variable {s : Site} {p : Leg} {i : UnitID} {l : Label} {t : ℝ}

structure Reads (s : Site) (u : Cue) (e ψ : PhaseFn) : Prop where
  cd : ∀ x ∈ s.exterior, ContDiffAt ℝ ∞ ψ x
  solve : ∀ x ∈ s.aperture, s.D ψ x = -e x
  support : ∀ x ∈ s.exterior, x ∉ u.shape → ψ x = 0

lemma LivePhase.reads [FieldAPI] {w : Theater} {r : Ask} {e : Hy (Duo PhaseFn)}
    {d : Hy (Duo Start)} (P : LivePhase w r e d) :
    Ev (∀ b, Reads w.site r.cue (e b) (low w.site r.cue e d b)) := by
  filter_upwards [P.result.sm, P.solves, P.result.support] with _ h hs hp b
  exact ⟨fun x hx => h x hx (exterior_ne hx) b, hs b, fun x hx he => hp x hx he b⟩

lemma Reads.deriv {u : Cue} {e ψ : PhaseFn} (h : Reads s u e ψ)
    (A : Aligned s) (k : Clear s p l t) (hx : cart s p l t ∈ s.aperture) :
    HasDerivAt (fun t => ψ (cart s p l t))
      ((denom s p.c (place s p l t))⁻¹ * e (cart s p l t)) t := by
  have d := (A.play k .phase (fun x _ => ψ x) (contDiffAt_pi.mpr fun _ => h.cd _ hx.1)
    (fun _ => -e (cart s p l t))).mpr (funext fun _ => h.solve _ hx)

  simp only [Signal, line, unit, Wire.inject, trace, Matrix.one_mulVec, Matrix.zero_mulVec,
    zero_add] at d
  simpa only [Pi.smul_apply, smul_eq_mul, neg_mul_neg] using hasDerivAt_pi.mp d 0

private lemma smooth_ftc (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f t ∧ HasDerivAt f (g t) t) :
    ∫ t in a..b, g t = f b - f a := by
  have hc : ContinuousOn (deriv f) (uIcc a b) := fun t ht =>
    ((h _ ht).1.derivWithin (m := 0) (by decide)).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (h _ ht).2)
  exact (hc.congr fun t ht => (h _ ht).2.deriv.symm).intervalIntegrable

lemma Walk.road_sm (G : Walk s) (k : Clear s p l t) :
    ContDiffAt ℝ ∞ (place s p l) t :=
  (G.place_cd k.has k.small k.after.le).fun_comp t
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Reading between an exterior section and the seam. The integrand
here can later be rewritten as a variation of the principal symbol
in the chamber coordinates. -/
lemma Reads.bill {u : Cue} {e₀ e₁ ψ₀ ψ₁ : PhaseFn}
    (h₀ : Reads s u e₀ ψ₀) (h₁ : Reads s u e₁ ψ₁)
    (G : Walk s) (A : Aligned s) (hp : u.pin)
    (hi : s.has i) (hc : i.origin = u.side) (hl : s.way.size i l < 10)
    (rate : ℝ → ℝ)
    (hr : ∀ t, Clear s (here i .back) l t → cart s (here i .back) l t ∈ s.aperture →
      rate t = s.way.ζ i * ((denom s i.origin (place s (here i .back) l t))⁻¹ *
        (e₁ (cart s (here i .back) l t) - e₀ (cart s (here i .back) l t)))) :
    s.way.ζ i * ((ψ₁ - ψ₀) (cart s (here i .back) l (s.way.seam i .back))) =
      ∫ t in s.way.kick i.origin i..s.way.seam i .back, rate t := by
  have f : Fits s i l := ⟨hi, hl.trans (by norm_num)⟩
  have k := G.kick f
  have hx := G.kick_outside f hp hc

  rw [smooth_ftc _ _ (fun t => s.way.ζ i * (ψ₁ - ψ₀) (cart s (here i .back) l t))]
  · simp [h₁.support _ k.cartesian hx, h₀.support _ k.cartesian hx]
  intro t ht
  have kt : Clear s (here i .back) l t := G.seg k (G.seam f .back) ht
  have ha : i.age t < s.H i := by
    apply lt_of_le_of_lt _ (G.early_seam hi .back)
    exact sub_le_sub_right (ht.2.trans (max_le (G.kick_seam hi).le le_rfl)) _
  have ap := kt.aperture hl (ha.trans_le (G.le_limit hi .phase))
  constructor
  · have cd : ContDiffAt ℝ ∞ (cart s (here i .back) l) t :=
      (contDiff_putAt _).contDiffAt.fun_comp t (G.road_sm kt)
    exact contDiffAt_const.mul (((h₁.cd _ kt.cartesian).sub
      (h₀.cd _ kt.cartesian)).fun_comp t cd)
  · rw [hr t kt ap, mul_sub (denom _ _ _)⁻¹]
    exact ((h₁.deriv A kt ap).sub (h₀.deriv A kt ap)).const_mul _

/-! ## Seam values -/

def gate (s : Site) (i : UnitID) (k : Half) (l : Label) :=
  cart s (here i k) l (s.way.seam i k)

lemma ten_fit (hi : s.has i) (hl : s.way.size i l < 10) : Fits s i l :=
  ⟨hi, hl.trans (by norm_num)⟩

namespace Casting
variable {a : Plan} {g : WaveFn} {d d' : Start} (C : Casting s a g d)
include C

lemma at_gate (G : Walk s) (hi : s.has i) (hl : s.way.size i l < 10)
    (k : Half) (hk : k = .out ∨ a.rim = false) (θ) :
    paint s a g d (gate s i k l, θ) = d i k l θ := by
  have f := ten_fit hi hl
  have ha := (G.early_seam hi k).trans_le (G.le_limit hi a.voice)
  rw [gate, C.bright (C.seam f k) hl ha, ← born_here s a (l := l) hk]
  exact C.start_here f k θ

lemma gate_eq (C' : Casting s a g d') (f : Fits s i l)
    (k : Half) (θ) (h : d i k l θ = d' i k l θ) :
    paint s a g d (gate s i k l, θ) = paint s a g d' (gate s i k l, θ) := by
  have kf := C.seam f k
  rw [gate, C.painted kf, C'.painted kf, raw, initial_here, h, raw, initial_here]

lemma all_zero (hd : d = 0) (hg : ∀ x ∈ s.exterior, ∀ θ, g (x, θ) = 0) :
    paint s a g d = 0 := by
  subst d
  funext z
  by_contra h
  obtain ⟨_, _, _, k, _, _, hf⟩ := paint_of_ne_zero (θ := z.2) h
  exact hf (C.dry k _ rfl (fun _ _ h => hg _ h.cartesian _))

lemma gate_dry (f : Fits s i l)
    (k : Half) (θ) (hd : d i k l θ = 0) (hg : g = 0) :
    paint s a g d (gate s i k l, θ) = 0 := by
  subst g
  have kf := C.seam f k
  rw [gate, C.painted kf, C.dry kf θ hd (fun _ _ _ => rfl), smul_zero]

end Casting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
