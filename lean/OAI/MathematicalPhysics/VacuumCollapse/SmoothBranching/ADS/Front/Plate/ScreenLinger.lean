module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.ScreenTuning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenProtocol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIImage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI

/-!
# Following the screen emission

Part of ADS Y (source seen by low frequencies). Compare the action
on a low kernel of the ray budget with that of the smooth physical
radiation. Input: a comparison against sufficiently cheap measurements
on the strip (`Measured`). This is clipped in time and angle but
allows us, in particular, to compare after averaging at poor
resolution. We prepare such a measurement tailored to a given low
kernel (`send`, in `Tuning`). Apply once per launch pole; integrate
the per-ray replacements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Ultra.Auction
open Ultra Years RM Action Null Soft WGeo
open MeasureTheory Set Filter
open scoped Years.TimePrice FastInstances Real

def tilt (a : Bool) (n : S2) := if a then -n else n

@[simp] theorem tilt_tilt (a : Bool) (n : S2) : tilt a (tilt a n) = n := by
  cases a <;> simp [tilt]
  exact Subtype.ext (neg_neg n.1)

theorem tilt_dist (a : Bool) (n m : S2) : dist (tilt a n) (tilt a m) = dist n m := by
  cases a
  · rfl
  · exact dist_neg_neg n.1 m.1

theorem tilt_cont (a : Bool) : Continuous (tilt a) :=
  (isometry_iff_dist_eq.mpr (tilt_dist a)).continuous

/-! ## Recording flash labels and summing -/

def castList {α : Type} [AddMonoid α] (era : Era) (pay : Flash → α) := (era.map pay).sum

theorem cast_congr {α : Type} [AddMonoid α] {era : Era} {f g : Flash → α}
    (h : ∀ i ∈ era, f i = g i) : castList era f = castList era g :=
  congrArg List.sum (List.map_congr_left h)

theorem cast_zero {α : Type} [AddMonoid α] (era : Era) :
    castList era (fun _ => (0:α)) = 0 := by simp [castList]

theorem cast_equal {era : Era} {f g : Flash → ℂ} {C : ℝ}
    (h : ∀ i ∈ era, ‖f i - g i‖ ≤ C * i.cost) :
    ‖castList era f - castList era g‖ ≤ C * era.cost := by
  induction era with
  | nil => simp [castList, Era.cost]
  | cons i era ih =>
    simp only [castList, Era.cost, List.map_cons, List.sum_cons, mul_add, add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add (h _ List.mem_cons_self)
      (ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))))

variable [Request] [Design] [Scene]

local instance : Nonempty Flash :=
  ⟨⟨fun _ => Classical.ofNonempty, 0⟩⟩

theorem Toll.castList_bound {era : Hy Era} {f g : Hy (Flash → ℂ)} {a : Hy ℝ}
    (h : ∀ i : Hy Flash, Ev (i ∈ era) → Toll (a*i.cost) (f i) (g i)) :
    Toll (a * era.cost) (castList era f) (castList era g) := by
  obtain ⟨C, c, p, b⟩ := faint.uniform (fun i => i ∈ era) (fun i => ‖f i - g i‖)
    (fun i => a*i.cost) h
  refine ⟨_, c, p, ?_⟩
  filter_upwards [p, b] with _ p b
  rw [abs_mul, abs_norm, ← mul_assoc]
  refine le_trans (cast_equal ?_) (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  intro i hi
  have h0 : 0 ≤ i.cost := volumeH_nonneg _
  simpa only [abs_norm, abs_mul, abs_of_nonneg h0, ← mul_assoc] using b i hi

/-- Labels. Angles always in the northern convention. -/
structure Script where
  w : ℝ → ℝ
  pole : Flash → Bool
  angle : Flash → S2
  height : Flash → ℝ

def Script.dir (s : Script) (f : Flash) : S2 := tilt (s.pole f) (s.angle f)

section

variable [Yard] [Pace]

structure Plays (era : Hy Era) (s : Hy Script) : Prop where
  cheap : Cheap era (Ray.flow Yard.dome)
  taper : Ev (Taper s.w)
  tag : Ev (∀ f ∈ era, Label s.w f (s.pole f) (s.dir f) (s.height f))

theorem play {era : Hy Era} (cheap : Cheap era (Ray.flow Yard.dome))
    (fr : Frozen era) : ∃ s, Plays era s := by
  have hs : Ev (∃ s : Script, Taper s.w ∧
      ∀ f ∈ era, Label s.w f (s.pole f) (s.dir f) (s.height f)) := by
    unfold Frozen at fr
    filter_upwards [fr] with _ hw
    obtain ⟨w, t, h⟩ := hw
    choose! p n c tag using h
    refine ⟨⟨w, p, fun i => tilt (p i) (n i), c⟩, t, fun f hf => ?_⟩
    simpa only [Script.dir, tilt_tilt] using tag f hf
  obtain ⟨s, h⟩ := ev_exists.mp hs
  exact ⟨_, cheap, h.left, h.right⟩

end

/-! ## Strip measurements -/

structure Sensor [UIdx] (F : ℝ → S2 → ℂ) : Prop where
  supp (t : ℝ) (n : S2) : F t n ≠ 0 → t ∈ strip
  val (t : ℝ) (n : S2) : ‖F t n‖ ≤ N ^ eps
  lip (t u : ℝ) (n m : S2) :
    ‖F t n - F u m‖ ≤ N ^ (1/(c 5.55:ℝ)) * dist (t,n) (u,m)

theorem Sensor.cont [UIdx] {F : ℝ → S2 → ℂ} (h : Sensor F) :
    Continuous (Function.uncurry F) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (N ^ (1/(c 5.55:ℝ))))
    (fun _ _ => (dist_eq_norm ..).trans_le ((h.lip ..).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)))).continuous

/-- Score on matching flashes. -/
def Script.sum (s : Script) (era : Era) (a : Bool) (F : ℝ → S2 → ℂ) :=
  castList era fun f =>
    if s.pole f = a then hear f.energy (fun t => F t (s.angle f)) else 0

omit [Request] [Design] [Scene] in
theorem daily {I : Set ℝ} (hi : IsCompact I) {f : ℝ → S2 → ℂ}
    (c : Continuous (Function.uncurry f)) (s : ∀ t n, f t n ≠ 0 → t ∈ I) :
    Integrable (fun n => ∫ t, f t n) area2 :=
  (cont_bus (f := fun n t => f t n) hi (c.comp continuous_swap) (fun n _ => s _ n)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section

variable [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]

def dial [UIdx] (F : ℝ → S2 → ℂ) : ℂ :=
  ∫ n, hear (glint n) (fun t => F t n) ∂area2

/-- The clip comparison we will need; the two sides are measurements
on the physical and model energy. -/
def Measured (era : Hy Era) (s : Hy Script) : Prop :=
  ∀ (a : Bool) (F : Hy (ℝ → S2 → ℂ)), Ev (Sensor F) →
    Toll (N ^ (-0.2*eps)) (dial F) (s.sum era a F)

theorem dial_int (gl : Gloss) {F : Hy (ℝ → S2 → ℂ)} (sf : Ev (Sensor F)) :
    Ev (Integrable (fun n => hear (glint n) (fun t => F t n)) area2) := by
  filter_upwards [gl.glint_cts, sf] with _ c h
  refine daily (I := strip) (f := fun t n => glint n t • F t n)
    isCompact_Icc ?_ (fun _ _ hn => h.supp _ _ (right_ne_zero_of_smul hn))
  refine continuous_iff_continuousAt.mpr fun ⟨t, n⟩ => ?_
  by_cases ht : t ∈ strip
  · exact (c _ ht _).smul h.cont.continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [continuous_fst.continuousAt
      ((show IsClosed strip from isClosed_Icc).isOpen_compl.mem_nhds ht)] with y hy
    dsimp only [Function.uncurry]
    rw [not_ne_iff.mp (mt (h.supp y.1 y.2) hy), smul_zero]

end

/-! ## Geometric channels -/

abbrev Scope := ESU → S2 → ℂ

def raw (K : Scope) (t : ℝ) (p : Ray.Point) : ℂ := K (t, p.1) (sph.toSph p.2)

variable [Yard]

def line [UIdx] (K : Scope) (a : Bool) (n : S2) : Channel where
  raw t := raw K t (Optic.off a n t)
  r t := rad (Optic.off a n t).2
  marked t := sampleRay K t (Optic.mark a n t)
  markedRadius t := rad (Optic.mark a n t).2

variable [Pace]

/-- Estimates along and between rays used here. -/
structure Reception (K : Hy Scope) : Prop where
  clear (a : Hy Bool) (n : Hy S2) : ClearLine (line K a n)
  pair (a : Hy Bool) (n m : Hy S2) :
    Stereo (line K a n) (line K a m) (dist n m) (N ^ (1/(c 5.57:ℝ)))
  continuous : Ev (∀ a, Continuous (fun p : ℝ × S2 => (line K a p.2).marked p.1))

/-! ## Comparing with the weather -/

def dispatch [UIdx] (K : Scope) (a : Bool) (t : ℝ) (n : S2) :=
  (line K a (tilt a n)).send t

attribute [local price_def] mesh

section
variable [sp : Sparse] [tim : Timing]
include sp tim

theorem Reception.sensor {K : Hy Scope} (h : Reception K) (a : Hy Bool) :
    Ev (Sensor (dispatch K a)) := by
  have v : Ev (∀ t n, ‖dispatch K a t n‖ ≤ N ^ eps) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun n => ?_
    unfold dispatch
    price [(h.clear a (tilt a n)).send_price t, swallowed]
  have lip : Ev (∀ t u n m, ‖dispatch K a t n - dispatch K a u m‖ ≤
      N ^ (1/(c 5.55:ℝ)) * dist (t,n) (u,m)) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun u =>
      ev_forall.mpr fun n => ev_forall.mpr fun m => ?_
    have sg := h.pair a (tilt a n) (tilt a m)
    have l : Ev (|t-u| ≤ dist (t,n) (u,m) ∧ dist (tilt a n) (tilt a m) ≤ dist (t,n) (u,m)) :=
      .of_forall (by
        intro _
        rw [tilt_dist, Prod.dist_eq, ← Real.dist_eq]
        exact ⟨le_max_left .., le_max_right ..⟩)
    have p : Ev (0 ≤ dist (tilt a n) (tilt a m)) := .of_forall dist_nonneg
    have b : Toll (N ^ (1/(c 5.56:ℝ)) * dist (t,n) (u,m)) (dispatch K a t n) (dispatch K a u m) :=
      ((sg.time (h.clear ..) (by price []) t u).mono (by price [l])).trans
        ((sg.angle (h.clear ..) (h.clear ..) u).mono (by price [l,p]))
    price [b.bound, swallowed, l]
  exact (v.and lip).mono fun u => ⟨fun _ _ => listen_supp, u.1, u.2⟩

end

section
omit [Request] [Design] [Scene] [Yard] [Pace]

def overAir (f : ℝ → S2 → ℂ) := ∫ n, (∫ t, f t n) ∂area2

structure Airy (f : ℝ → S2 → ℂ) : Prop where
  time (n : S2) : Integrable (fun t => f t n) volume
  angle : Integrable (fun n => ∫ t, f t n) area2

variable {f g k : ℝ → S2 → ℂ}

theorem airy {I : Set ℝ} (hi : IsCompact I) (c : Continuous (Function.uncurry f))
    (s : ∀ t n, f t n ≠ 0 → t ∈ I) : Airy f :=
  ⟨fun n => (c.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hi (fun _ => s _ n)), daily hi c s⟩

theorem air_add (a : Airy f) (b : Airy g) (h : ∀ t n, k t n = f t n + g t n) :
    overAir k = overAir f + overAir g := by
  unfold overAir
  rw [← integral_add a.angle b.angle]
  simp_rw [h, integral_add (a.time _) (b.time _)]

theorem air_sub (a : Airy f) (b : Airy g) (h : ∀ t n, k t n = f t n - g t n) :
    overAir k = overAir f - overAir g := by
  unfold overAir
  rw [← integral_sub a.angle b.angle]
  simp_rw [h, integral_sub (a.time _) (b.time _)]

end

section
variable [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot] [UIdx]

def signal (K : Scope) (a : Bool) (t : ℝ) (n : S2) :=
  (line K a (tilt a n)).marked t

def duo (K : Scope) := signal K false + signal K true

def receiver (K : Scope) (a : Bool) :=
  overAir fun t n => layer pulseDay t n • signal K a t n

structure OnAir (K : Scope) : Prop where
  cont (a : Bool) : Continuous (Function.uncurry (signal K a))
  layer_cont (j : ℕ) : Continuous (Function.uncurry (layer j))
  se : Season

namespace OnAir

variable {K : Scope} (h : OnAir K)
include h

theorem station {L : ℝ → S2 → ℂ} (c : Continuous (Function.uncurry L)) {j : ℕ} (hj : 10 ≤ j) :
    Airy (fun t n => layer j t n • L t n) := by
  refine airy (I := Icc 0 (max 1 (date j))) isCompact_Icc ((h.layer_cont j).smul c) (fun t n hn => ?_)
  by_contra ht
  exact hn (by rw [layer_supp h.se.toShort hj (le_max_left ..) (le_max_right ..) ht]; simp)

theorem solo (a : Bool) : Airy (fun t n => layer pulseDay t n • signal K a t n) :=
  h.station (h.cont _) h.se.day_ge

theorem duet {j : ℕ} (hj : 10 ≤ j) : Airy (fun t n => layer j t n • duo K t n) :=
  h.station (L := duo K) ((h.cont false).add (h.cont true)) hj

theorem step (j : ℕ) (hj : 10 ≤ j) :
    markIntegral (pulse j turn) K =
      markIntegral (layer (j+1)) K - markIntegral (layer j) K :=
  air_sub (k := fun t n => pulse j turn t n • duo K t n) (h.duet (Nat.le_succ_of_le hj))
    (h.duet hj) (fun _ _ => by rw [layer_step, add_smul, add_sub_cancel_left]; rfl)

theorem day :
    markIntegral (layer 10) K + ∑ j ∈ Finset.Ico 10 pulseDay, markIntegral (pulse j turn) K =
      receiver K false + receiver K true := by
  rw [Finset.sum_congr rfl (fun j hj => h.step _ (Finset.mem_Ico.mp hj).1),
    Finset.sum_Ico_sub (fun j => markIntegral (layer j) K) h.se.day_ge, add_sub_cancel]
  exact air_add (k := fun t n => layer pulseDay t n • duo K t n)
    (h.solo _) (h.solo _) (fun _ _ => smul_add ..)

end OnAir
end

def Script.reply [UIdx] (s : Script) (K : Scope) (f : Flash) :=
  hear f.energy (line K (s.pole f) (s.dir f)).send

theorem reply_eq [UIdx] (s : Script) (K : Scope) (era : Era) :
    castList era (s.reply K) =
      s.sum era false (dispatch K false) + s.sum era true (dispatch K true) := by
  unfold Script.sum castList
  rw [← List.sum_map_add]
  refine cast_congr (fun f _ => ?_)
  unfold Script.reply Script.dir
  cases s.pole f <;> simp [dispatch]

def hearFlash (K : Scope) (f : Flash) :=
  hear f.energy fun t => K (t, (f.path t).1) (f.path t).2

namespace Plays

variable {era : Hy Era} {s : Hy Script} (p : Plays era s)
include p

theorem hangs (K : Hy Scope) {f : Hy Flash} (hf : Ev (f ∈ era)) :
    Ev (Hanging (line K (s.pole f) (s.dir f)) s.w f.energy (s.height f)) := by
  filter_upwards [hf, p.cheap.good, p.tag] with _ hf c tag
  exact ⟨(tag _ hf).before, (tag _ hf).after, (c _ hf).smooth⟩

variable [sp : Sparse] [tm : Timing] {K : Hy Scope}
include sp tm

theorem tone {f : Hy Flash} (hf : Ev (f ∈ era)) : Ev (Tone sun f.energy) := by
  filter_upwards [p.hangs (fun _ _ => 0) hf, p.taper, season] with _ h t s
  exact h.tone s t

theorem answer (h : Reception K) :
    Toll (N ^ (-eps/10)) (castList era (s.reply K)) (Era.integral era K) := by
  refine (Toll.castList_bound (a := N ^ (-0.15*eps)) (g := hearFlash K) ?_).mono
    (by price [p.cheap.cost])
  intro f hf
  refine ((h.clear ..).flash p.taper (p.hangs K hf)).trans (.eq ?_)
  filter_upwards [hf, p.tag] with _ hf tag
  unfold hearFlash
  simp_rw [(tag _ hf).path]
  rfl

end Plays

section

variable [sp : Sparse] [tm : Timing]
  [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]
  (g : Gloss) {K : Hy Scope} (h : Reception K)
include sp tm g h

theorem on_air : Ev (OnAir K) := by
  filter_upwards [h.continuous, g.layer_cts, season] with _ c l s
  exact ⟨fun a => by
    have v : Continuous (fun x : ℝ × S2 => (x.1, tilt a x.2)) :=
      continuous_fst.prodMk ((tilt_cont a).comp continuous_snd)
    exact without_expected_type (c a).comp v, l, s⟩

theorem receive (a : Bool) :
    Toll (N ^ (-0.15*eps)) (dial (dispatch K a)) (receiver K a) :=
  Toll.integral (dial_int g (h.sensor a)) ((on_air g h).mono fun s => (s.solo a).angle)
    (fun n => (h.clear a (tilt a n)).sheet g n)

theorem linger {era : Hy Era} {s : Hy Script} (p : Plays era s) (m : Measured era s) :
    Toll (N ^ (-eps/10)) (Era.integral era K)
      (markIntegral (layer 10) K +
        ∑ j ∈ Finset.Ico 10 pulseDay, markIntegral (pulse j turn) K) := by
  have bill (a : Bool) : Toll (N ^ (-eps/10))
      (s.sum era a (dispatch K a)) (receiver K a) :=
    ((m a _ (h.sensor a)).symm.mono (by price [])).trans
      ((receive g h a).mono (by price []))
  exact (p.answer h).symm.trans
    ((Toll.eq (.of_forall (reply_eq s K era))).trans
      (((bill false).add (bill true)).trans
        (.eq ((on_air g h).mono fun v => v.day.symm))))

end

/-! ## Continuity and directional comparisons -/

section
omit [Request] [Design] [Scene] [Yard] [Pace]

theorem phase_unit (n : S2) : rad n.1 = 1 := sph.rad_incl _

theorem phase_ne (n : S2) : n.1 ≠ 0 :=
  rad_pos_iff.mp ((phase_unit n).symm ▸ zero_lt_one)

theorem rad_chord (u v : V 3) : |rad u - rad v| ≤ rad (u-v) := by
  have a := rad_add_le (u-v) v
  have b := rad_sub_le u (u-v)
  rw [sub_add_cancel] at a
  rw [sub_sub_cancel] at b
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr a, sub_le_iff_le_add'.mpr b⟩

theorem angle_chord (u v : V 3) :
    rad u * dist (sph.toSph u) (sph.toSph v) ≤ 2 * rad (u-v) := by
  let p := sph.incl (sph.toSph u)
  let q := sph.incl (sph.toSph v)
  have a : rad u • (p-q) = u-v - (rad u-rad v) • q := by
    unfold p q
    rw [smul_sub, sub_smul, sph.rad_smul_incl_toSph, sph.rad_smul_incl_toSph, sub_sub_sub_cancel_right]
  change rad u * dist p q ≤ _
  rw [dist_eq_norm, two_mul]
  calc
    _ = ‖rad u • (p-q)‖ := by rw [norm_smul, Real.norm_of_nonneg (rad_nonneg _)]
    _ ≤ _ := by
      rw [a]
      refine (norm_le_rad _).trans ((rad_sub_le ..).trans (add_le_add le_rfl ?_))
      rw [rad_smul, sph.rad_incl, mul_one]
      exact rad_chord _ _

theorem launch_cont [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g)
    {X : Type} [TopologicalSpace X] {p : X → Ray.Point} {t : X → ℝ}
    (hp : Continuous p) (hne : ∀ x, (p x).2 ≠ 0) (ht : Continuous t) :
    Continuous (fun x => Ray.flow g .pos 0 (t x) (p x)) := by
  let f := fun x => Ray.flow g .pos 0 (t x) (p x)
  have i : Continuous (fun x => ((0:ℝ), t x, Ray.pack (p x))) :=
    continuous_const.prodMk (ht.prodMk (hp.fst.subtype_val.prodMk hp.snd))
  have j : Continuous (fun x => Ray.joint g .pos ((0:ℝ), t x, Ray.pack (p x))) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (hg.cd_joint _ 0 (t x) (Ray.pack_valid (hne x))).continuousAt.comp_of_eq i.continuousAt rfl)
  have k : Continuous (fun x => Ray.pack (f x)) := j.congr (fun _ => Ray.liftFlow_pack ..)
  exact (k.fst.subtype_mk (fun x => (f x).1.2)).prodMk k.snd

theorem scope_cont {K : Scope} (kc : Continuous (Function.uncurry K))
    {X : Type} [TopologicalSpace X] {p : X → Ray.Point} {t : X → ℝ}
    (ht : Continuous t) (hp : Continuous p) (hne : ∀ x, (p x).2 ≠ 0) :
    Continuous (fun x => raw K (t x) (p x)) := by
  have h : Continuous (fun x => sph.toSph (p x).2) :=
    continuous_iff_continuousAt.mpr fun x =>
      (sph.continuousAt_toSph (hne x)).comp_of_eq hp.snd.continuousAt rfl
  exact kc.comp ((ht.prodMk hp.fst).prodMk h)

end

@[local price_def] def limit [UIdx] := N ^ (1/(c 5.6:ℝ))

def Beacon : Prop :=
  Ev (Ray.Good Yard.dome ∧ ∀ a (n : S2), ∀ t ∈ strip, rad (Optic.mark a n t).2 = 1)

section
variable [UIdx]

structure Daylight (K : Scope) : Prop where
  val (y : ESU) (n : S2) : ‖K y n‖ ≤ limit
  lip (y z : ESU) (n m : S2) : ‖K y n - K z m‖ ≤ limit * (dist y z + dist n m)
  good : Ray.Good Yard.dome
  unit (a : Bool) (n : S2) : ∀ t ∈ strip, rad (Optic.mark a n t).2 = 1
  se : Season
  look : Optic.Outlook

namespace Daylight
variable {K : Scope} (d : Daylight K)
include d

theorem cont : Continuous (Function.uncurry K) := by
  have p : 0 ≤ limit := Real.rpow_nonneg N_pos.le _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨limit*2, by positivity⟩)
    (fun _ _ => (dist_eq_norm ..).trans_le ((d.lip ..).trans ?_))).continuous
  change _ ≤ limit*2*_
  rw [Prod.dist_eq, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left ..) (le_max_right ..)) p

variable (a : Bool)

theorem signal_joint [Ray.FlowTheory] :
    Continuous (fun p : ℝ × S2 => (line K a p.2).marked p.1) := by
  let w (p : ℝ × S2) := (Optic.pole a, p.2.1)
  have ne (p : ℝ × S2) : (w p).2 ≠ 0 := phase_ne p.2
  have h : Continuous (fun p : ℝ × S2 => Optic.mark a p.2 p.1) :=
    launch_cont d.good (continuous_const.prodMk continuous_snd.subtype_val) ne continuous_fst
  exact (continuous_rad.comp h.snd).smul (scope_cont d.cont continuous_fst h
    (fun p => d.good.flow_ne _ _ _ (ne p)))

variable (n : S2)

theorem mark_cont : Continuous (line K a n).markedRadius :=
  (d.look.ray_energy 0 (Optic.pole a, n.1) (phase_ne n)).1.continuous

theorem raw_cont [Ray.FlowTheory] : Continuous (line K a n).raw := by
  let p := (Optic.start a n, n.1)
  have ne : p.2 ≠ 0 := phase_ne n
  exact scope_cont d.cont continuous_id
    (launch_cont d.good continuous_const (fun _ => ne) continuous_id)
    (fun _ => d.good.flow_ne _ _ _ ne)

theorem r_stats :
    ContDiff ℝ 1 (line K a n).r ∧
    ∀ t, |deriv (line K a n).r t| ≤ (line K a n).r t :=
  d.look.ray_energy 0 (Optic.start a n, n.1) (phase_ne n)

theorem calm {t : ℝ} (ht : t ∈ sun) : 4 * Real.exp (-(sigma*t)) ≤ 4 :=
  mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg d.se.rate.le ht.1)))

theorem off_r {t : ℝ} (ht : t ∈ sun) :
    Optic.rho ≤ rad (Optic.off a n t).2 ∧ rad (Optic.off a n t).2 ≤ 4 :=
  (d.look.off_energy a (phase_unit n) (d.se.day ht)).imp id (·.trans (d.calm ht))

theorem mark_r {t : ℝ} (ht : t ∈ sun) : rad (Optic.mark a n t).2 ≤ 4 :=
  (d.look.mark_energy a (phase_unit n) (d.se.day ht)).2.trans (d.calm ht)

theorem r_both {t B : ℝ} (ht : t ∈ sun) (hb : 4 * Real.exp (-(sigma*t)) ≤ B) :
    |(line K a n).r t| ≤ B ∧ |deriv (line K a n).r t| ≤ B :=
  let u := (d.look.off_energy a (phase_unit n) (d.se.day ht)).2.trans hb
  ⟨(abs_of_nonneg (rad_nonneg _)).trans_le u, ((d.r_stats a n).2 t).trans u⟩

theorem raw_gap (t : ℝ) (p q : Ray.Point) :
    ‖raw K t p - raw K t q‖ ≤
    limit * (rad (p.1.1-q.1.1) + dist (sph.toSph p.2) (sph.toSph q.2)) := by
  refine (d.lip ..).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
    (Real.rpow_nonneg N_pos.le _))
  rw [dist_prod_same_left, Subtype.dist_eq, dist_eq_norm]
  exact norm_le_rad _

end Daylight
end

attribute [local price_def] Optic.tau Optic.nu Optic.rho Optic.A

/-- Three comparisons to change the ray and/or its weight. -/
structure Patch (K : Hy Scope) (t : Hy ℝ) (p q : Hy Ray.Point) (b : Hy ℝ) : Prop where
  bare : Toll b (raw K t p) (raw K t q)
  weight : Toll b (rad q.2 • raw K t p) (sampleRay K t p)
  kernel : Toll b (rad q.2 • raw K t p) (sampleRay K t q)

section
variable [sp : Sparse] {K : Hy Scope} (d : Ev (Daylight K))
include d

omit sp in
theorem raw_size (p : Hy Ray.Point) (t : Hy ℝ) : ‖raw K t p‖ ≲[faint] limit :=
  .of_le (.of_forall (norm_nonneg _)) (d.mono fun h => h.val ..)

include sp

theorem patch {t : Hy ℝ} {p q : Hy Ray.Point} {x b : Hy ℝ}
    (r : Ev (Optic.rho ≤ rad p.2 ∧ rad q.2 ≤ 4))
    (pos : rad (p.1.1-q.1.1) ≲[faint] x)
    (mom : rad (p.2-q.2) ≲[faint] x)
    (fee : limit * Optic.nu * x ≲[faint] b) :
    Patch K t p q b := by
  have a : dist (sph.toSph p.2) (sph.toSph q.2) ≲[faint] Optic.nu*x := by
    have h : Ev (0 ≤ dist (sph.toSph p.2) (sph.toSph q.2) ∧
        rad p.2 * dist (sph.toSph p.2) (sph.toSph q.2) ≤ 2*rad (p.2-q.2)) :=
      .of_forall ⟨dist_nonneg, angle_chord ..⟩
    price [h, r, mom]
  have k : Toll b (raw K t p) (raw K t q) := by
    apply Toll.mono _ fee
    unfold Toll
    price [a, pos, d.mono fun h => h.raw_gap t p q]
  refine ⟨k, ?_, (k.smul _).mono ?_⟩
  · have u : Ev (|rad q.2 - rad p.2| ≤ rad (p.2-q.2)) :=
      .of_forall ((abs_sub_comm ..).trans_le (rad_chord ..))
    exact (Toll.smult (raw K t p) _ _).mono (Budget.Bound.trans
      (by price [u, mom, raw_size d p t]) fee)
  · have v : Ev (0 ≤ rad q.2) := .of_forall (rad_nonneg _)
    aprice [v, r]

variable (a : Hy Bool) (n m : Hy S2)

theorem patch_mark {t : Hy ℝ} (ht : Ev (t ∈ sun)) :
    Patch K t (Optic.off a n t) (Optic.mark a n t) N⁻¹ := by
  have gap := (d.and ht).mono fun ⟨d, t⟩ => d.look.off_mark a (phase_unit n) (d.se.day t)
  exact patch d ((d.and ht).mono fun ⟨d, t⟩ => ⟨(d.off_r a n t).1, d.mark_r a n t⟩)
    (.of_le (.of_forall (rad_nonneg _)) gap.left)
    (.of_le (.of_forall (rad_nonneg _)) gap.right) (by price [])

theorem patch_off {t : Hy ℝ} (ht : Ev (t ∈ sun)) :
    Patch K t (Optic.off a n t) (Optic.off a m t) (N^(1/(c 5.57:ℝ))*dist n m) := by
  refine patch d (x := Optic.nu * rad (n.1-m.1)) ((d.and ht).mono fun ⟨d, t⟩ =>
    ⟨(d.off_r a n t).1, (d.off_r a m t).2⟩) ?_ ?_ ?_
  · refine Budget.Bound.trans (.of_le (.of_forall (rad_nonneg _))
      ((d.and ht).mono fun ⟨d, t⟩ => d.look.off_pos a (phase_unit n) (phase_unit m)
        (d.se.day t))) ?_
    have v : Ev (|Real.sin t| ≤ 1) := .of_forall (Real.abs_sin_le_one _)
    price [v]
  · exact .of_le (.of_forall (rad_nonneg _)) ((d.and ht).mono fun ⟨d, t⟩ =>
      d.look.off_mom a (phase_unit n) (phase_unit m) (d.se.day t))
  · have u : Ev (0 ≤ rad (n.1-m.1) ∧ rad (n.1-m.1) ≤ √(↑(3:ℕ)) * dist n m) :=
      .of_forall ⟨rad_nonneg _, (by rw [Subtype.dist_eq, dist_eq_norm]; exact rad_le _)⟩
    price [u]

theorem paired :
    Stereo (line K a n) (line K a m) (dist n m) (N ^ (1/(c 5.57:ℝ))) where
  volume t _ := (raw_size d _ t).trans (by price [])
  bare _ ht := (patch_off d a n m ht).bare
  full _ ht := (patch_off d a n m ht).weight.symm.trans (patch_off d a n m ht).kernel

end

/-! ## Low kernel on offset rays -/

def dry [UIdx] (a : Bool) (n : S2) (f : ℝ → ℝ) : Flash where
  energy := f
  path t := ((Optic.off a n t).1, sph.toSph (Optic.off a n t).2)

omit [Pace] in
theorem dry_ray [Ray.FlowTheory] [UIdx] (g : Ray.Good Yard.dome)
    (a : Bool) (n : S2) (f : ℝ → ℝ) :
    (dry a n f).Ray (Ray.flow Yard.dome) := by
  intro t u
  let p := Optic.off a n t
  let q := Optic.off a n u
  let s : Ray.Point := (Optic.start a n, n.1)
  have ne : s.2 ≠ 0 := phase_ne n
  have hp : p.2 ≠ 0 := g.flow_ne _ _ _ ne
  have r := rad_pos_iff.mpr hp
  have e : (sph.toSph p.2).1 = (rad p.2)⁻¹ • p.2 :=
    (eq_inv_smul_iff₀ r.ne').mpr (sph.rad_smul_incl_toSph _)
  have c : Ray.flow Yard.dome .pos t u p = q := g.flow_comp _ _ _ _ ne
  change (q.1, sph.toSph q.2) = (fun v : Ray.Point => (v.1, sph.toSph v.2))
    (Ray.flow Yard.dome .pos t u (p.1, (sph.toSph p.2).1))
  rw [e, g.flow_smul _ _ _ hp (inv_pos.mpr r), c]
  simp only [sph.toSph_smul (inv_pos.mpr r)]

section
omit [Request] [Design] [Scene] [Yard] [Pace]

theorem lp_cast {f : ℝ → ℝ} (c : Continuous f) :
    lpNorm (fun t => (f t : ℂ)) 2 volume = lpNorm f 2 volume := by
  have d := Complex.continuous_ofReal.comp c
  rw [← lpNorm_norm c.aestronglyMeasurable]
  exact (lpNorm_norm d.aestronglyMeasurable _).symm.trans (by simp)

theorem d_cast {f : ℝ → ℝ} (c : ContDiff ℝ 1 f) :
    lpNorm (deriv (fun t => (f t : ℂ))) 2 volume = lpNorm (deriv f) 2 volume := by
  have h (t : ℝ) := (c.differentiable one_ne_zero t).hasDerivAt.ofReal_comp.deriv
  rw [funext h]
  exact lp_cast (c.continuous_deriv le_rfl)

end

section

variable [Kit] [Stage] [RakeData] [Potentials] [Mosaic] [TieSym] [RawKit]
  [im : ImageOK] [Span] [GoodSpan]
  {i : HPane} {x : Hy RunField} (hx : Player i x) (a : Hy Bool) (n : Hy S2)
include im hx

theorem played [GeoMetric] [sp : Sparse] [tim : Timing] [geo : Optic.Geometry]
    (guide : Beacon) : Ev (Daylight (lowKern x)) := by
  unfold Beacon at guide
  filter_upwards [ImageOK.low_lip hx, guide, season, Optic.Geometry.bounds] with _ h b s l
  exact ⟨fun y m => (h y y m m).1, fun _ _ _ _ =>
    (h ..).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (cdist_le_dist ..) le_rfl) (Real.rpow_nonneg N_pos.le _)),
    b.1, b.2, s, l⟩

variable [Ray.FlowTheory] (d : Ev (Daylight (lowKern x)))
include d

theorem low_hear (f : Hy (ℝ → ℝ)) (t : Hy ℝ)
    (hf : Ev (Tone (Icc t (t+0.01)) f)) :
    ‖hear f (line (lowKern x) a n).raw‖ ≲[faint]
      √(lpNorm f 2 volume * lpNorm (deriv f) 2 volume) := by
  refine (ImageOK.low_ray hx (d.mono fun h => dry_ray h.good a n f) (fun u => f u)
    (hf.mono fun h => Complex.ofRealCLM.contDiff.comp h.cd)
    (hf.mono fun h => ⟨_, fun _ v => h.supp (Complex.ofReal_ne_zero.mp v)⟩)).trans ?_
  exact .of_ev_eq (hf.mono fun h => by rw [d_cast h.cd, lp_cast h.cd.continuous])

theorem low_dual : ∃ A : Hy ℝ, (A ≲[faint] 1) ∧
    Ev (0 ≤ A ∧ Dual A (line (lowKern x) a n).raw) := by
  obtain ⟨A, c, p, b⟩ := faint.uniform
    (fun g : (ℝ → ℝ) × ℝ => Tone (Icc g.2 (g.2+0.01)) g.1)
    (fun g => ‖hear g.1 (line (lowKern x) a n).raw‖)
    (fun g => √(lpNorm g.1 2 volume * lpNorm (deriv g.1) 2 volume))
    (fun g => low_hear hx a n d g.1 g.2)
  refine ⟨A, by aprice [c], ?_⟩
  filter_upwards [p,b] with _ p b
  exact ⟨p.le, fun f t hf => by
    simpa only [abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)] using b (f,t) hf⟩

variable [sp : Sparse]
include sp

theorem low_long (f : Hy (ℝ → ℝ)) (hf : Ev (Tone sun f)) (c : volumeH f ≲[faint] 1) :
    ‖hear f (line (lowKern x) a n).raw‖ ≲[faint] volumeH f := by
  have eq : Ev (Era.cost [dry a n f] = volumeH f) :=
    .of_forall (by simp [Era.cost, Flash.cost, dry, volumeH])
  have l : Cheap [dry a n f] (Ray.flow Yard.dome) := by
    refine ⟨?_, by price [eq,c]⟩
    filter_upwards [hf, d] with _ h d
    simp only [List.mem_singleton, forall_eq]
    exact ⟨dry_ray d.good a n f, h.cd, fun _ hn => d.se.sun_period (h.supp hn)⟩
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((ImageOK.low_era hx l).trans (.of_ev_eq eq))
  exact .of_forall (by
    simp only [Era.integral, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    intro; rfl)

theorem low_clear : ClearLine (line (lowKern x) a n) where
  raw_cont := d.mono fun h => h.raw_cont a n
  marked_cont := d.mono fun h => without_expected_type
    (h.signal_joint a).comp (continuous_id.prodMk (continuous_const (y := n)))
  r_smooth := d.mono fun h => (h.r_stats a n).1
  marked_r := d.mono fun h => h.mark_cont a n
  r_bound := d.mono fun h _ ht => h.r_both a n ht (h.calm ht)
  red :=
    have z : Ev (4*N ^ (-(0.8*chi)) ≤ N ^ (-chi/2)) := by price []
    (d.and z).mono fun ⟨h,z⟩ _ ht => h.r_both a n (h.se.after_sun ht)
      ((mul_le_mul_of_nonneg_left (h.se.red ht) (by norm_num)).trans z)
  dual := low_dual hx a n d
  long := low_long hx a n d
  early := d.mono fun h => h.unit a n
  to_loud _ ht := (patch_mark d a n ht).weight
  to_mark _ ht := (patch_mark d a n ht).kernel

theorem low_reception : Reception (lowKern x) where
  clear a n := low_clear hx a n d
  pair := paired d
  continuous := d.mono fun h a => h.signal_joint a

omit d in
/-- Weather comparison after measurement. -/
theorem matches_low [Timing] [GeoMetric] [Optic.Geometry]
    [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]
    (guide : Beacon) (gl : Gloss)
    {era : Hy Era} {s : Hy Script} (p : Plays era s) (m : Measured era s) :
    Toll (N ^ (-eps/10)) (Era.integral era (lowKern x)) (weather (layer 10) turn x) :=
  linger gl (low_reception hx (played hx guide)) p m

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
