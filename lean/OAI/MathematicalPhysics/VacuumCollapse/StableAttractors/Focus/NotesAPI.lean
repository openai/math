module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MusicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Neighbors -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteCell -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Exterior amplitude operations

Part of the focused recurrence. Editing a
single tick of a healthy world by adding fast wave amplitudes (notes).
`World.Score` describes the edit and `Track.Singing` the desired equations
afterwards. We use one insertion device `load`:

* Positive harmonics can be assigned independently; this suffices as
  both exact and estimated equations then follow at negative harmonics
  by reality (`singing`). At each positive harmonic require the
  incident estimates (`Tracks`) on the new amplitude, and solve for the
  *increment* by transport on each beam (`Driven`).
* Why does this suffice? Once we insert the increments (and complex
  conjugates) and check regularity (`amplify_healthy`), the transport
  certificate gives the exterior wave equation by `fast_fill` or
  `fast_add` in `MusicAPI`. The latter is used if we already had a
  solution and are adding homogeneous radiation.

Three applications (individual-amplitude solvers in `RouteAPI`):

* Particular: solve for the residual (`fill`, via `wave`; source
  conditions via `amplitude_source`).
* Homogeneous: broadcast an outgoing correction (`broadcast`, via
  `send`; used for matching after work in the corners). Here the
  solver doesn't directly give the incidence estimates. Rather we show
  the correction is invisible in incoming jets, by interior density
  (`invisible_sent`); this allows transferring the estimates already
  established (`tracks_sent`).
* Initialization: inject leading amplitudes (`ProgressAPI`, via
  `melody`). Again homogeneous; wave holds beforehand by quietness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
noncomputable section

open ER
variable {c : Source.Config} {j : Job c}

@[expose] public section

/-- A note edit. -/
structure World.Score (z : Tick) (w d : World j) : Prop where
  off (t : Tick) (_ : t ≠ z) : w t = d t
  chord : (w z).chord = (d z).chord
  ink : (w z).ink = (d z).ink
  phase : (w z).phase = (d z).phase
  fork : (w z).fork = (d z).fork

/-- Exterior fast equations at a tick; all harmonics for incidence. -/
structure Track.Singing (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop where
  wave (t : Tone) (_ : t.tick = z) (_ : t.k ≠ 0) : Ev (World.Wave s.v w t)
  incident (t : Tone) (_ : t.tick = z) : World.Incident s.v s.K s.e s.u w t

end

section
variable {s : Track j} {w : ℋ (World j)} {z : Tick} {t : Tone}

-- begin internal

/-! ## Incident estimates

An amplitude assigned to a harmonic should come with the estimates `Tracks`
that couple it to the incident lead. After committing to the actual world,
these become the `Incident` part of the recurrence system. Here we record
how the estimates transform when both the amplitude and the lead undergo
the same linear operation. We even allow an additive perturbation if it
vanishes in jets along the incoming families of rays.
-/

open Filter Set Topology Veil Gauge
variable {v : j.Venue} {K : Scale} {b : ℝ}
    {d : ℋ (World j)} {u u' : ℋ (Harp j)} {e : Tick} {t' : Tone}

namespace Floor

abbrev W := Ten ℂ
abbrev Verse := Pt → W
abbrev Act := W →L[ℝ] W

lemma incident_tracks :
    World.Incident s.v s.K s.e s.u w t ↔ Tracks s w t (w.scroll.A t) :=
  ⟨fun h => ⟨h.now, h.classic⟩, fun h => ⟨h.now, h.classic⟩⟩

section
variable [c.Ready] {f g : ℋ Verse}

def SameLead (e : Tick) (u u' : Harp j) (w d : World j) (t t' : Tone) (L : Act) :=
  ∀ i n x, Label ((j.beam i).dec x) →
    L (j.lead e u w.scroll.toLogbook t i n x) = j.lead e u' d.scroll.toLogbook t' i n x

omit [c.Ready] in
lemma width (scene : Scene v) : 4*j.w ≤ 32*j.w := by linarith only [scene.sound.pos]

lemma near_label (scene : Scene v) {i : j.Id} {I : Set ℝ} {n : ℤ}
    {x : Pt} (hx : x ∈ v.rig I i n (4*j.w)) :
    ∀ᶠ y in 𝓝 x, Label ((j.beam i).dec (v.fly i y)) := by
  have fly := (Skein.play scene).atStrip (width scene) (Skein.strip_rig hx)
  exact fly.reg.continuousAt.eventually fly.edge.near_label

/-- Discrepancy invisible along incoming packets. -/
def Invisible (v : j.Venue) (δ : Verse) :=
  ∀ i n x, x ∈ v.rig univ i n (4*j.w) → JEq x ⊤ (δ ∘ j.echo n ∘ v.fly i) 0

omit [c.Ready] in
lemma invisible_bound {I : Set ℝ} {G : Gauge} {δ : ℋ Verse} (h : Ev (Invisible v δ))
    {i : j.Id} {n : ℋ ℤ} {x : ℋ Pt} (hx : Ev (x ∈ v.rig I i n (4*j.w))) {r : ℋ ℝ} :
    G.Sym ⊤ (δ ∘ j.echo n ∘ v.fly i) x 1 r := by
  have je : Ev (JEq x ⊤ (δ ∘ j.echo n ∘ v.fly i) 0) :=
    (h.and hx).mono fun g => g.1 i n x ⟨g.2.1, g.2.2.1, trivial⟩
  exact ⟨UCAt.of_ev (je.mono JEq.left), fun l hl _ =>
    Dom.zero.congr (je.mono fun e => ((e.jets l hl).trans (pds_zero l)).symm)⟩

lemma shift_amp (scene : Scene v) {G : Gauge} {I : Set ℝ}
    (old : v.IncAmp G I e u w.scroll.toLogbook t f)
    (L : Act) (hs : Ev (Invisible v (g - L ∘ f))) (hl : Ev (SameLead e u u' w d t t' L)) :
    v.IncAmp G I e u' d.scroll.toLogbook t' g := by
  constructor
  · intro i n x hx
    refine (((old.all i n x hx).clm L).add (invisible_bound hs hx)).congr ?_
    exact Ev.all (Eventually.of_forall fun y => (add_sub_cancel _ _).symm)
  · intro i n x hx
    refine (((old.error i n x hx).clm L).add (invisible_bound hs hx)).congr ?_
    evt [hx, hl] with hx hl
    filter_upwards [near_label scene hx] with y hy
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, hl i n _ hy]
    abel

variable (s)

lemma shift (scene : Scene s.v) (old : Tracks s w t f)
    (L : Act) (hs : Ev (Invisible s.v (g - L ∘ f)))
    (hl : Ev (SameLead s.e s.u u' w d t t' L)) :
    Tracks { s with u := u' } d t' g := by
  refine ⟨shift_amp scene old.now L hs hl, ?_⟩
  evt [old.classic, hs, hl] with test hs hl
  exact fun a => shift_amp scene (test a) L (Ev.all hs) (Ev.all hl)

lemma tracks_map (scene : Scene s.v) (old : Tracks s w t f)
    (L : Act) (hf : Ev (g = L ∘ f)) (hl : Ev (SameLead s.e s.u u' w d t t' L)) :
    Tracks { s with u := u' } d t' g := by
  refine shift s scene old L ?_ hl
  evt [hf] with hf
  rw [hf, sub_self]
  intro i n x _
  exact JEq.refl (CAt.const _)

lemma tracks_congr (scene : Scene s.v) (old : Tracks s w t f)
    (log : Ev (w.scroll.toLogbook = d.scroll.toLogbook)) (hf : Ev (g = f)) :
    Tracks s d t g :=
  tracks_map s scene old (.id ℝ _) hf (by
    evt [log] with l
    intro i n x _
    rw [l]
    rfl)

end

def rev : Act := (starL' ℝ).toContinuousLinearMap

lemma symm_tone (t : Tone) (n : ℕ) : Tone.Admits n t.opp.k ↔ Tone.Admits n t.k := by
  rw [Tone.k_opp]
  unfold Tone.Admits
  omega

lemma lead_star (w : World j) (e : Tick) (u : Harp j) (t : Tone)
    (hu : ∀ i x, Label x → u i (-t.k) x = star (u i t.k x)) :
    SameLead e u u w w t t.opp rev := by
  intro i n x hx
  simp only [Job.lead, symm_tone, Tone.tick_opp]
  split
  · rw [Tone.k_opp, hu i _ hx, blend.conj]
    rfl
  · exact map_zero _

end Floor

open Floor

-- end internal

/-- Incidence for a silent harmonic with no lead (the health hypothesis
is not needed). -/
public lemma Track.Fits.incident_mute [c.Ready] {s : Track j} (hf : s.Fits)
    {w : ℋ (World j)} (_hw : s.Healthy w) {t : Tone}
    (ha : Ev (w.scroll.A t = 0)) (hk : t.k = 0 ∨ ¬Tone.Admits s.e.n t.k) :
    World.Incident s.v s.K s.e s.u w t := /-impl-/ by
  -- Reduce to the zero harp since the lead vanishes on labels.
  have h0 : World.Incident s.v s.K s.e 0 w t :=
    World.incident_zero ha (Ev.all (funext fun i => funext fun n => funext fun x => by
      simp [Job.lead, blend.zero]))
  refine (incident_tracks (s := s)).mpr
    (tracks_map { s with u := 0 } hf.toScene (incident_tracks.mp h0) 0 ha ?_)
  have hu : Ev (∀ i x, Label x → s.u i 0 x = 0) := Ev.forall_finite.mpr hf.harp.mean
  evt [hu] with hu
  intro i n x hx
  simp only [zero_apply, Job.lead]
  split
  · rename_i he
    rw [hk.resolve_right (not_not.mpr he.2), hu _ _ hx, blend.zero]
  · rfl

-- begin internal

namespace Floor
open scoped EvRW

lemma mean [c.Ready] (hf : s.Fits) (hw : s.Healthy w) (hk : t.k = 0) :
    World.Incident s.v s.K s.e s.u w t := by
  apply hf.incident_mute hw _ (.inl hk)
  evt [(hw.safe t.tick).notes.mean] with h
  rw [World.A_eq, hk, h]

lemma opp [c.Ready] (hf : s.Fits) (hw : s.Healthy w)
    (hi : World.Incident s.v s.K s.e s.u w t) :
    World.Incident s.v s.K s.e s.u w t.opp := by
  have hu : Ev (∀ i x, Label x → s.u i (-t.k) x = star (s.u i t.k x)) :=
    Ev.forall_finite.mpr fun i => hf.harp.real i t.k
  exact (incident_tracks (s := s)).mpr (tracks_map s hf.toScene (incident_tracks.mp hi) rev
    (hw.shape.mono fun h => h.opp t)
    (hu.mono fun h => lead_star _ _ _ _ h))

lemma invisible_sent [c.Ready] (scene : Scene v)
    {p : Tag j W} {f : Verse} (hs : COn ⊤ f v.exterior) (h : v.Sent p f) : Invisible v f := by
  intro i n x hx
  have play := Skein.play scene
  have mem := play.fly_leg (width scene) (Skein.strip_rig hx)
  have smooth : CAt ⊤ (f ∘ j.echo n) (v.fly i x) :=
    (hs _ ((v.echo_exterior scene.ground.deck n).mpr mem.1.1)).chain (j.echo_reg n _)
  have jet : JEq (v.fly i x) ⊤ (f ∘ j.echo n) 0 := by
    refine .of_closure smooth (CAt.const _) (closure_mono (interior_mono ?_) (play.leg_dense
      ⟨by linarith only [scene.sound.pos], width scene⟩ mem))
    rintro y ⟨band, flank⟩
    change Skein.flank i y = .incoming at flank
    exact (h i n y band).trans (ite_eq_right (by intro lt; simp [Skein.flank, lt] at flank))
  exact jet.pre (play.atStrip (width scene) (Skein.strip_rig hx)).reg

lemma tracks_sent [c.Ready] (s : Track j) (scene : Scene s.v)
    (hi : World.Incident s.v s.K s.e s.u w t)
    {p : ℋ (Tag j W)} {f : ℋ Verse} (hs : Ev (COn ⊤ f s.v.exterior)) (he : Ev (s.v.Sent p f)) :
    Tracks s w t (w.scroll.A t + f) := by
  refine shift s scene (incident_tracks.mp hi) (.id ℝ _) ?_ (Ev.all fun _ _ _ _ => rfl)
  evt [hs, he] with hs he
  change Invisible s.v (_ + _ - w.scroll.A t)
  rw [add_sub_cancel_left]
  exact invisible_sent scene hs he

/-! ## Inserting the new amplitudes

Update the world's notes on a single tick. To respect reality use the
pair of harmonics `k, -k` together, then sum over positive harmonics.
The regularity estimates on the exterior are stable under these operations.
-/

lemma repeat_map {late : Bool} {f : Verse} (h : Scroll.Repeat v late f) (L : Act) :
    Scroll.Repeat v late (L ∘ f) := by
  cases late
  · exact fun x hx n => congrArg L (h x hx n)
  · exact fun x hx ht => (congrArg L (h x hx ht)).trans (map_zero _)

lemma fine_map {f : ℋ Verse} (hf : FineAmp v K b f) (L : ℋ Act)
    (hm : K.g.Dom L 1) :
    FineAmp v K b (L ∘ f) where
  smooth := hf.smooth.mono fun h _ hx => (h _ hx).clm L
  bounds := by
    refine ⟨fun x hx => ?_, ?_⟩
    · have H := (hf.bounds.now x hx).map hm
      simp only [one_mul] at H
      exact H
    · evt [hf.bounds.classic] with test
      exact fun a x hx => (test a x hx).clm L
  aim _ he := (hf.aim _ he).mono fun h x hx hn =>
    (h x hx hn).mono fun _ e => (congrArg L e).trans (map_zero _)

def single (t : Tone) (f : Verse) : Notes :=
  fun k => if k = t.k then f else if k = -t.k then star f else 0

def Vivid (s : Track j) (z : Tick) (f : ℋ Verse) :=
  FineAmp s.v s.K s.b f ∧ Ev (Scroll.Repeat s.v (s.pin && z.δ) f)

lemma single_ok {f : ℋ Verse} (ht : 0 < t.k) (hf : Vivid s z f) :
    Notes.Suitable s.v s.K s.pin s.b z (single t f) where
  mean := Ev.all (by intro; simp [single, ne_of_gt ht, Ne.symm (ne_of_gt ht)])
  real := by
    refine Ev.all fun k => ?_
    by_cases hp : k = t.k
    · subst k
      simp [single, show -t.k ≠ t.k by omega]
    by_cases hn : k = -t.k
    · subst k
      simp [single, hp]
    simp only [single, ite_eq_right hp, ite_eq_right hn, ite_eq_right (show -k ≠ t.k by omega),
      ite_eq_right (show -k ≠ -t.k by omega), star_zero]
  beat := by
    evt [hf.2] with h
    intro k
    rw [single]
    split
    · exact h
    split
    · exact repeat_map h rev
    exact Scroll.Repeat.zero
  fine k := by
    have cases : Ev (single t f k = f ∨ single t f k = star f ∨ single t f k = 0) :=
      Ev.all (by
        intro
        simp only [single]
        split_ifs
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl))
    rw [Ev.or_iff, Ev.or_iff] at cases
    rcases cases with e | e | e <;> evrw [e]
    · exact hf.1
    · exact fine_map hf.1 rev (.const _)
    · exact FineAmp.disk.zero

def keys (z : Tick) := z.tones.filter fun t => 0 < t.k

@[simp] lemma mem_keys : t ∈ keys z ↔ t.tick = z ∧ 0 < t.k := by simp [keys]

def soundboard (z : Tick) (f : Tone → Verse) : Notes :=
  ∑ t ∈ keys z, single t (f t)

lemma board_ok {f : ℋ (Tone → Verse)} (hf : ∀ t ∈ keys z, Vivid s z (f t)) :
    Notes.Suitable s.v s.K s.pin s.b z (soundboard z f) :=
  Notes.Suitable.disk.sum _ fun _ ht => single_ok (mem_keys.mp ht).2 (hf _ ht)

lemma board_hit (f : Tone → Verse) (ht : t ∈ keys z) : soundboard z f t.k = f t := by
  obtain ⟨hz, hk⟩ := mem_keys.mp ht
  rw [soundboard, Finset.sum_apply, Finset.sum_eq_single_of_mem t ht, single, ite_eq_left rfl]
  intro a ha ne
  obtain ⟨ha, hp⟩ := mem_keys.mp ha
  rw [single, ite_eq_right (fun e => ne (Tone.ext_tick (ha.trans hz.symm) e.symm)), ite_eq_right (by omega)]

def amplify (z : Tick) (f : Tone → Verse) (w : World j) : World j :=
  fun y => ((w y).chord, (w y).ink, (w y).phase,
    (w y).notes + if y = z then soundboard z f else 0, (w y).fork)

lemma amplify_off (z : Tick) (f : Tone → Verse) (w : World j) (y : Tick) (hy : y ≠ z) :
    amplify z f w y = w y := by
  rw [amplify, ite_eq_right hy, add_zero]
  rfl

lemma hit (f : Tone → Verse) (w : World j) (ht : t ∈ keys z) :
    (amplify z f w).scroll.A t = w.scroll.A t + f t := by
  rw [World.A_eq, amplify, ite_eq_left (mem_keys.mp ht).1]
  change w.scroll.A t + soundboard z f t.k = _
  rw [board_hit _ ht]

lemma diff (f : Tone → Verse) (w : World j) (ht : t ∈ keys z) :
    (amplify z f w).scroll.A t - w.scroll.A t = f t := by
  rw [hit f w ht, add_sub_cancel_left]

lemma amplify_score (z : Tick) (f : Tone → Verse) (w : World j) :
    World.Score z w (amplify z f w) :=
  ⟨fun y ne => (amplify_off z f w y ne).symm, rfl, rfl, rfl, rfl⟩

lemma amplify_healthy (hw : s.Healthy w) (hz : 0 < z.n)
    {f : ℋ (Tone → Verse)} (hf : ∀ t ∈ keys z, Vivid s z (f t)) :
    s.Healthy (amplify z f w) := by
  refine hw.change (z := z) (fun he => ?_) (Ev.all (amplify_off z f w)) ?_
  · exact (ne_of_gt hz) (congrArg Tick.n he)
  · have old := hw.safe z
    simp only [amplify, ite_eq_left]
    exact ⟨old.chord, old.ink, old.phase, Notes.Suitable.disk.add old.notes (board_ok hf),
      old.echo⟩

/-- Only need solve at positive harmonics. -/
lemma singing [c.Ready] (hf : s.Fits) (hw : s.Healthy w)
    (pos : ∀ t ∈ keys z,
      Ev (World.Wave s.v w t) ∧ World.Incident s.v s.K s.e s.u w t) :
    s.Singing w z where
  wave t ht ne := by
    rcases lt_or_gt_of_ne ne with hk | hk
    · evt [hw.shape, (pos t.opp (by simp [ht, hk])).1] with sh h
      simpa only [Tone.opp_opp] using sh.wave_opp h
    · exact (pos t (mem_keys.mpr ⟨ht, hk⟩)).1
  incident t ht := by
    rcases lt_trichotomy 0 t.k with hk | hk | hk
    · exact (pos t (mem_keys.mpr ⟨ht, hk⟩)).2
    · exact mean hf hw hk.symm
    · simpa only [Tone.opp_opp] using opp hf hw (pos t.opp (by simp [ht, hk])).2

/-- Increment either solves for the current residual, or solves the
homogeneous problem when the wave equation already holds. -/
def Driven (v : j.Venue) (w : World j) (a : Tone) (g : Verse) :=
  v.AmpRoute g (w.gapA a) ∨ World.Wave v w a ∧ v.AmpRoute g 0

/-- Load a new tick. The choice of amplitude increments at positive
harmonics is independent across harmonics; we allow an arbitrary extra
constraint `P` to carry properties of the chosen increments through. -/
lemma load [c.Ready] (hf : s.Fits) (hw : s.Healthy w) (hz : 0 < z.n)
    (P : Tone → ℋ (Verse → Prop))
    (hp : ∀ t ∈ keys z, ∃ g : ℋ Verse,
      Vivid s z g ∧ Tracks s w t (w.scroll.A t + g) ∧
      Ev (Driven s.v w t g) ∧ Ev (P t g)) :
    ∃ d : ℋ (World j), s.Healthy d ∧ Ev (World.Score z w d) ∧ s.Singing d z ∧
      ∀ t ∈ keys z, Ev (P t (d.scroll.A t - w.scroll.A t)) := by
  choose! f vivid tracks driven last using hp
  let ff : ℋ (Tone → Verse) := fun t => f t
  have hd := amplify_healthy hw hz (f := ff) vivid
  refine ⟨_, hd, Ev.all (amplify_score ..), singing hf hd ?_, fun t ht => ?_⟩
  · intro a ha
    have wave : Ev (World.Wave s.v (amplify z ff w) a) := by
      have hb : s.b < j.w/2 := by linarith only [hf.width.2, hf.sound.pos]
      have drv : Ev (Driven s.v w a (ff a)) := driven a ha
      evt [drv, hw.shape, hd.shape, hd.dark hb] with drive hw hd dark
      have p (y : Tick) (hy : y < a.tick) : World.Parallel w (amplify z ff w) y :=
        .of_eq (amplify_off z ff w y (by rw [← (mem_keys.mp ha).1]; exact hy.ne)).symm
      have ne := (mem_keys.mp ha).2.ne'
      rw [← diff ff w ha] at drive
      rcases drive with full | ⟨old, add⟩
      · exact hw.fast_fill hd hf.toScene ne p dark full
      · exact hw.fast_add hd hf.toScene old ne p dark add
    exact ⟨wave, (incident_tracks (s := s)).mpr
      (tracks_congr s hf.toScene (tracks a ha) (Ev.all rfl) (Ev.all (hit ff w ha)))⟩
  · evt [last t ht] with ok
    rw [diff _ _ ht]
    exact ok

lemma tracks_add [c.Ready] (hf : s.Fits) (ha : Ev (w.scroll.A t = 0))
    {f : ℋ Verse} (ht : Tracks s w t f) :
    Tracks s w t (w.scroll.A t + f) :=
  tracks_congr s hf.toScene ht (Ev.all rfl) (ha.mono fun e => by rw [e, zero_add])

end Floor

-- end internal

end

open Floor -- internal

namespace Track.Fits
variable [c.Ready] {s : Track j} (hf : s.Fits) {w : ℋ (World j)} {z : Tick}
include hf

/-- Solve the fast equations at a new tick (all nonzero harmonics), by
applying the particular amplitude transport solver. -/
public theorem fill (hr : Routed s w z) (hz : 0 < z.n)
    (hi : ∀ t : Tone, t.tick < z → World.Incident s.v s.K s.e s.u w t)
    (he : Ev ((w z).notes = 0)) :
    ∃ d : ℋ (World j), s.Healthy d ∧ Ev (World.Score z w d) ∧ s.Singing d z := /-impl-/ by
  obtain ⟨d, healthy, score, singing, _⟩ :=
    load hf hr.healthy hz (fun _ => fun _ => True) (by
      intro t ht
      obtain ⟨rfl, hk⟩ := mem_keys.mp ht
      have mute : Ev (w.scroll.A t = 0) := he.mono fun h => by rw [World.A_eq, h]; rfl
      obtain ⟨idle, aim⟩ := hf.amplitude_source hr.healthy hk.ne'
      obtain ⟨g, fine, tracks, song⟩ := hf.wave hr hi hz hk.ne' mute idle aim
      exact ⟨g, ⟨fine, song.mono And.left⟩, tracks_add hf mute tracks,
        song.mono (fun h => Or.inl h.2), Ev.all trivial⟩)
  exact ⟨d, healthy, score, singing⟩

/-- Add a homogeneous correction without disturbing incidence. This lets us
adjust the mismatch at outflow. Only uses tags on positive harmonics. -/
public theorem broadcast (hw : s.Healthy w) (hz : 0 < z.n)
    (hs : s.Singing w z)
    (p : Tone → ℋ (Tag j (Ten ℂ)))
    (hp : ∀ t : Tone, t.tick = z → 0 < t.k →
      Tag.Good s.K (s.pin && z.δ) (p t) ∧ Tag.Tight s.v s.b (p t)) :
    ∃ d : ℋ (World j), s.Healthy d ∧ Ev (World.Score z w d) ∧ s.Singing d z ∧
      ∀ t : Tone, t.tick = z → 0 < t.k →
        Ev (s.v.Sent (p t) (d.scroll.A t - w.scroll.A t)) := /-impl-/ by
  obtain ⟨d, healthy, score, singing, sent⟩ :=
    load hf hw hz (fun t => s.v.Sent (p t)) (by
      intro t ht
      obtain ⟨ht, hk⟩ := mem_keys.mp ht
      obtain ⟨good, tight⟩ := hp t ht hk
      obtain ⟨g, fine, sent⟩ := hf.toScene.send (fun e => hf.seams (Bool.and_eq_true _ _ |>.mp e).1)
        hf.width good tight
      have sends := sent.mono fun h => h.2.2
      exact ⟨g, ⟨fine, sent.mono And.left⟩,
        tracks_sent s hf.toScene (hs.incident t ht) fine.smooth sends,
        ((hs.wave t ht hk.ne').and sent).mono (fun h => Or.inr ⟨h.1, h.2.2.1⟩), sends⟩)
  exact ⟨d, healthy, score, singing, fun t ht hk => sent t (mem_keys.mpr ⟨ht, hk⟩)⟩

end Track.Fits

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
