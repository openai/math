module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.LoopBed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.TuneCalc

/-!
# Calibration

Proof of the steering and shaping interfaces laid out in `Bed`.
First we construct a voice (successful tangents); then use it for
exact pulses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Bed

set_option autoImplicit false
noncomputable section

section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# A global family of successful tangents

From pointwise angular design (in a linear system) to a global family:

* At each anchor, use linearity and offset by a large flat-response
  signal to yield a family in mark knobs with strictly positive stencil.
* Continue the tangents locally in the stage. We are free to give up
  **exact** polynomial angular responses. This makes it enough to
  continue as equation tangents, then use IFT and Lyapunov persistence
  to retune. Continuation as equation tangents uses the pulse corrector
  (and extraction of second-order term in the corrected family).
* Blend along the stage by convex combination, using linearity again.

On regularity losses: for gluing and for checking the equation on
continued tangents pay for smoothness of the equation. For continuation
pay also a few derivatives for angular readings and IFT and, of course,
the pulse correction step itself.
-/

section

open Render Sphere Sphere.Steer
open PRS.Steer.Tune
open PRS.Steer (Stencil pedestal)
open Readings

variable {L : Bed} {k j n : ℕ}

/-! ## Signal algebra -/

structure Backing (L : Bed) (k : ℕ) : Prop where
  base (p) : SeedAt 1 k L.y p
  crown (p b x) : rad x = 1 → PRS.Eye.Crown (L.y p).1 b x
  tangent (p g) : Tangent (answer (L.y p).1 g)
  smooth : L.motor.Smooth 3 k

lemma Sound.backing (h : L.Sound n) (hs : L.motor.Smooth 3 j)
    (hj : j ≤ k) (hk : k ≤ n) : L.Backing k :=
  ⟨fun p => (h.baseAt p).of_le hk, h.crown, h.tangent,
   ⟨hs.le.trans hj, fun hy => hs.eval (hy.of_le hj)⟩⟩

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f g : P → Signal} {q : P} {p : ℝ} {A D : Pattern}

lemma Clean.of_le (h : Clean k f q) (hj : j ≤ k) : Clean j f q :=
  ⟨h.seed.of_le hj, h.stencil, fun x v hx => (h.cd x v hx).of_le (Nat.cast_le.mpr hj)⟩

lemma Clean.congr (h : Clean k f q) (he : g =ᶠ[𝓝 q] f) : Clean k g q where
  seed := h.seed.congr (he.fun_comp Prod.fst)
  stencil := he.eq_of_nhds ▸ h.stencil
  cd x v hx := by
    apply (h.cd x v hx).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (q, x, v)).eventually he] with z hz
    rw [hz]

lemma Clean.comp {m : Q → P} {r}
    (h : Clean k f (m r)) (hm : ContDiffAt ℝ k m r) :
    Clean k (fun z => f (m z)) r :=
  ⟨h.seed.comp hm, h.stencil,
    fun x v hx => (h.cd x v hx).comp (f := fun z => (m z.1, z.2)) (r, x, v)
      ((hm.comp _ contDiffAt_fst).prodMk contDiffAt_snd)⟩

lemma Emits.comp {m : Q → P} {r}
    (h : L.Emits k p f (m r) A) (hm : ContDiffAt ℝ k m r) :
    L.Emits k p (fun z => f (m z)) r A :=
  ⟨⟨h.toClean.comp hm, h.allows⟩, h.reading⟩

lemma Clean.static (h : Clean k f q) :
    SeedAt 1 k (fun _ => (f q).1) (0 : ℝ × ℝ) :=
  h.seed.comp (m := fun _ => q) contDiffAt_const

lemma Clean.static_extra (h : Clean k f q) :
    PhaseAt 2 k (fun _ => extra (f q)) (0 : ℝ × ℝ) :=
  .const (h.stencil.phase_pedestal_sq_mul.of_le (Stage.nat_le_top _))
    h.stencil.css_pedestal_sq_mul

lemma Sends.add (B : L.Backing k) (h : L.Sends k p f q) (t : L.Sends k p g q) :
    L.Sends k p (f + g) q where
  seed := h.seed.add t.seed
  stencil := h.stencil.add t.stencil
  cd x v hx := (h.cd x v hx).add (t.cd x v hx)
  allows := by
    have e : extra ((f + g) q) = extra (f q) + extra (g q) := mul_add ..
    rw [Allowed, e]
    exact B.smooth.add_admits (a := p) ((B.base p).comp (m := fun _ => p) contDiffAt_const)
      h.static t.static h.static_extra t.static_extra h.allows t.allows

lemma Sends.smul (h : L.Sends k p f q) {a : P → ℝ} (ha : ContDiffAt ℝ k a q) :
    L.Sends k p (fun z => a z • f z) q where
  seed := h.seed.smul ha
  stencil := h.stencil.smul _
  cd x v hx := (ha.comp _ contDiffAt_fst).smul (h.cd x v hx)
  allows := by
    have e : extra (a q • f q) = a q • extra (f q) := mul_smul_comm ..
    rw [Allowed, e]
    exact System.Admits.smul h.allows _

lemma read_mix (B : L.Backing k) (h : Clean k f q) (t : Clean k g q) (p) (r s : ℝ)
    (b x) (hx : rad x = 1) :
    L.read p (r • f q + s • g q) b x =
      r • L.read p (f q) b x + s • L.read p (g q) b x := by
  have hk : (3 : ℕ∞ω) ≤ k := by exact_mod_cast B.smooth.le
  exact answer_mix (B.crown p b x hx) ((reg_center (B.base p).fst b).of_le hk)
    ((reg_center h.seed.fst b).of_le hk) ((reg_center t.seed.fst b).of_le hk) hx
    ((G_add _ _ _).trans (congrArg₂ _ (G_smul ..) (G_smul ..)))

lemma Emits.add (B : L.Backing k) (h : L.Emits k p f q A) (t : L.Emits k p g q D) :
    L.Emits k p (f + g) q (A + D) where
  toSends := h.toSends.add B t.toSends
  reading b x hx := by
    simpa only [Pi.add_apply, one_smul, h.reading b x hx, t.reading b x hx] using
      read_mix B h.toClean t.toClean p 1 1 b x hx

lemma Emits.smul (B : L.Backing k) (h : L.Emits k p f q A)
    {a : P → ℝ} (ha : ContDiffAt ℝ k a q) :
    L.Emits k p (fun z => a z • f z) q (a q • A) where
  toSends := h.toSends.smul ha
  reading b x hx := by
    simpa only [Pi.smul_apply, zero_smul, add_zero, h.reading b x hx] using
      read_mix B h.toClean h.toClean p (a q) 0 b x hx

variable {c d : Chord} {u : Knobs}

lemma Tone.of_le (h : Tone k c u) (hj : j ≤ k) : Tone j c u :=
  ⟨h.toClean.of_le hj, h.cost_cd.of_le (Nat.cast_le.mpr hj), h.positive⟩

lemma Rings.of_le (h : L.Rings k c u) (hj : j ≤ k) : L.Rings j c u :=
  ⟨h.toTone.of_le hj, h.allows, h.hits⟩

lemma Rings.sends (h : L.Rings k c u) : L.Sends k u.1 (signal c) u :=
  ⟨h.toClean, h.allows⟩

lemma Rings.congr (h : L.Rings k c u) (he : d =ᶠ[𝓝 u.1] c) : L.Rings k d u where
  toClean := h.toClean.congr <| by
    filter_upwards [(continuous_fst.tendsto u).eventually he] with v hv
    rw [signal, hv]
    rfl
  cost_cd := h.cost_cd.congr_of_eventuallyEq (he.fun_comp Prod.fst)
  positive := by rw [signal, he.eq_of_nhds]; exact h.positive
  allows := by rw [signal, he.eq_of_nhds]; exact h.allows
  hits := by rw [stroke, signal, cost, he.eq_of_nhds]; exact h.hits

lemma Tone.sweeps (B : L.Backing k) (h : Tone k c u) {l : ℕ∞ω} (hl : l+2 ≤ k) :
    Sweeps l (L.stroke c) u where
  tangent b x hx := by
    rw [wind, stroke, Pi.sub_apply, Pi.sub_apply, Prod.snd_sub, iso, sub_zero]
    rw [read]
    exact B.tangent u.1 (signal c u).1.1 b x hx
  cd b x hx := by
    simp only [stroke, read, Pi.sub_apply, iso]
    have base := ((B.base u.1).comp (m := Prod.fst) (q := u) contDiffAt_fst).fst
    have v := answer_cd (p := u) (i := b) (g := fun v => (L.y v.1).1)
      (h := fun v => (signal c v).1.1) (reg_chamber base b) (reg_chamber h.seed.fst b)
      (B.crown u.1 b x hx) hx hl
    exact v.sub
      (((contDiffAt_pi.mp (h.cost_cd.of_le (le_self_add.trans hl)) b).comp (u, x)
        contDiffAt_fst.fst).prodMk contDiffAt_const)

lemma Tone.diff (B : L.Backing k) (h : Tone k c u) : Diff (L.stroke c u) :=
  (h.sweeps B (l := 1) (by exact_mod_cast B.smooth.le)).diff one_ne_zero

lemma iso_smul (r : ℝ) (v : Color) : iso (r • v) = r • iso v := by
  funext b x
  exact Prod.ext rfl (smul_zero _).symm

lemma iso_add (v w : Color) : iso (v + w) = iso v + iso w := by
  funext b x
  exact Prod.ext rfl (add_zero _).symm

lemma Rings.mix (B : L.Backing k) (h : L.Rings k c u) (t : L.Rings k d u)
    {a b : ℝ → ℝ} (ha : ContDiffAt ℝ k a u.1) (hb : ContDiffAt ℝ k b u.1)
    (hna : 0 ≤ a u.1) (hnb : 0 ≤ b u.1) (he : a u.1 + b u.1 = 1) :
    L.Rings k (fun p => a p • c p + b p • d p) u := by
  let e p := a p • c p + b p • d p
  have ef : signal e = fun v => a v.1 • signal c v + b v.1 • signal d v := rfl
  have ec : cost e = fun p => a p • cost c p + b p • cost d p := rfl
  have s : L.Sends k u.1 (signal e) u := by
    rw [ef]
    exact (h.sends.smul (ha.comp _ contDiffAt_fst)).add B
      (t.sends.smul (hb.comp _ contDiffAt_fst))
  have g : Tone k e u :=
    ⟨s.toClean, (ha.smul h.cost_cd).add (hb.smul t.cost_cd), fun x v =>
      convex_Ioi (0 : ℝ) (h.positive x v) (t.positive x v) hna hnb he⟩
  change L.Rings k e u
  refine ⟨g, s.allows, (h.hits.mix t.hits hna hnb he).congr (g.diff B) ?_⟩
  intro i x hx
  simp only [stroke, ef, ec, iso_add, iso_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    read_mix B h.toClean t.toClean _ _ _ _ _ hx, smul_sub]
  exact add_sub_add_comm ..

/-! ## Gluing -/

def Spot (L : Bed) (k : ℕ) (p : ℝ) (c : Chord) :=
  ∀ m ∈ goals, ∀ᶠ u in 𝓝 (p, m), L.Rings k c u

lemma glue (B : L.Backing k) (hc : ∀ p, ∃ c, L.Spot k p c) : ∃ c, L.Voice k c := by
  have t (p) : ∃ c, ∀ᶠ v in 𝓝 p, L.Spot k v c := by
    obtain ⟨c, h⟩ := hc p
    exact ⟨c, goals_compact.eventually_forall_of_forall_eventually fun m hm =>
      (h m hm).eventually_nhds⟩
  obtain ⟨e, he⟩ := glue_real t t (fun c d v z => (1-z) • c v + z • d v)
    (by intros; simp) (by intros; simp)
  refine ⟨e, fun p m hm => ?_⟩
  obtain ⟨c, d, χ, hc, hd, cd, mem, eq⟩ := he p
  filter_upwards [hc m hm, hd m hm, (continuous_fst.tendsto (p, m)).eventually
    eq.eventually_nhds] with u hu hd eq
  have g := (cd.of_le (Stage.nat_le_top k)).contDiffAt (x := u.1)
  exact (hu.mix B hd (a := fun p => 1-χ p) (contDiffAt_const.sub g) g
    (sub_nonneg.mpr (mem _).2) (mem _).1 (sub_add_cancel _ _)).congr eq

/-! ## The anchor -/

def Available (L : Bed) (n : ℕ) (p : ℝ) (W : Marks → Marks) :=
  ∃ (f : Marks → Signal) (b : Marks → ℝ), Continuous b ∧
    (∀ m, L.Emits n p f m (designs (W m))) ∧
    ∀ m x v, |(f m).2 x v| ≤ b m

lemma available_id (R : L.Rich n) (B : L.Backing n) (p) : L.Available n p id := by
  classical
  let e := Module.finBasis ℝ Marks
  suffices ∀ t, L.Available n p (fun m => ∑ i ∈ t, e.coord i m • e i) by
    rw [show id = (fun m => ∑ i, e.coord i m • e i) from funext fun m => (e.sum_repr m).symm]
    exact this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨s, h⟩ := R.designable p 0
    obtain ⟨M, hm⟩ := h.stencil.bounded
    exact ⟨_, _, continuous_const, fun _ =>
      h.comp (m := fun _ => 0) contDiffAt_const, fun _ => hm⟩
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨f, b, cb, hf, hb⟩ := ih
    obtain ⟨s, h⟩ := R.designable p (e i)
    obtain ⟨M, hm⟩ := h.stencil.bounded
    have cd : ContDiff ℝ n (e.coord i) := (e.coord i).toContinuousLinearMap.contDiff
    refine ⟨fun m => e.coord i m • s + f m, fun m => |e.coord i m| * M + b m,
      (cd.continuous.abs.mul continuous_const).add cb, fun m => ?_, fun m x v => ?_⟩
    · rw [map_add, map_smul]
      exact ((h.comp (m := fun _ => 0) (r := m) contDiffAt_const).smul B
        cd.contDiffAt).add B (hf m)
    · change |e.coord i m * s.2 x v + _| ≤ _
      refine (abs_add_le ..).trans (add_le_add ?_ (hb m x v))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hm x v) (abs_nonneg _)

/-- An anchor chord: good tone nearby, rings on the anchor slice. -/
def AtAnchor (L : Bed) (n : ℕ) (p : ℝ) (c : Chord) :=
  ∀ m ∈ goals, ∀ᶠ u in 𝓝 (p, m), Tone n c u ∧ (u.1 = p → L.Rings n c u)

lemma anchor (R : L.Rich n) (B : L.Backing n) (p) : ∃ c, L.AtAnchor n p c := by
  obtain ⟨f, b, cb, hf, hb⟩ := available_id R B p
  obtain ⟨M, hM⟩ := goals_compact.bddAbove_image cb.continuousOn
  obtain ⟨d, s, he, hs⟩ := R.flat p
  let r := M + 1
  let c : Chord := fun _ => (r • d, fun m => f m + r • s)
  refine ⟨c, fun m hm => ?_⟩
  have lt : b m < r := (hM (mem_image_of_mem b hm)).trans_lt (lt_add_one M)
  filter_upwards [((cb.comp continuous_snd).tendsto (p, m)).eventually
    (gt_mem_nhds lt)] with u (hu : b u.2 < r)
  have e : L.Emits n p (signal c) u (design u.2 + iso (cost c u.1)) := by
    rw [show cost c u.1 = r • d from rfl, iso_smul]
    exact ((hf u.2).comp (m := Prod.snd) (r := u) contDiffAt_snd).add B
      ((he.comp (m := fun _ => 0) contDiffAt_const).smul B (a := fun _ => r) contDiffAt_const)
  have t : Tone n c u := ⟨e.toClean, contDiffAt_const, fun x v => by
    change 0 < (f u.2).2 x v + r * s.2 x v
    rw [hs, Pi.one_apply, Pi.one_apply, mul_one]
    exact neg_lt_iff_pos_add'.mp ((neg_le_abs _).trans_lt ((hb ..).trans_lt hu))⟩
  refine ⟨t, ?_⟩
  rintro rfl
  refine ⟨t, e.allows, (designed u.2).congr (t.diff B) (fun i x hx => ?_)⟩
  rw [stroke, Pi.sub_apply, Pi.sub_apply, e.reading i x hx, Pi.add_apply, Pi.add_apply,
    add_sub_cancel_right]

/-! ## Local continuation -/

def Expanded (L : Bed) (k : ℕ) (p : ℝ) (c : Chord) :=
  ∀ m ∈ goals, ∀ᶠ u in 𝓝 (p, m), Tone k c u ∧ L.Allowed u.1 (signal c u) ∧
    (u.1 = p → Hits u.2 (L.stroke c u))

lemma expand (h : L.Sound n) (B : L.Backing k) (hs : L.motor.Step k j) (hj : j ≤ n)
    (hc : L.AtAnchor n p c) : ∃ d, L.Expanded k p d := by
  obtain ⟨t, ht⟩ := h.play hs hj c
  let d : Chord := fun x => (cost c x, fun m => (t ((x, m), 0), (signal c (x, m)).2))
  refine ⟨d, fun m hm => ?_⟩
  filter_upwards [(hc m hm).eventually_nhds] with u hu
  obtain ⟨tz, rings⟩ := hu.self_of_nhds
  have f := ht u (hu.mono fun v hv => hv.1.of_le hj)
  have t₀ := tz.of_le (hs.le.trans hj)
  have tc : Tone k d u :=
    ⟨⟨f.second.comp (m := fun z => (z, 0)) (contDiffAt_id.prodMk contDiffAt_const),
      t₀.stencil, t₀.cd⟩, t₀.cost_cd, t₀.positive⟩
  have v := f.valid B.smooth le_rfl
  rw [Pulse.Valid, tz.sq] at v
  refine ⟨tc, v, fun e => ?_⟩
  have he : signal d u = signal c u := Prod.ext (f.agrees (rings e).allows) rfl
  rw [stroke, he]
  exact (rings e).hits

lemma continue_local (hk : 1 ≤ k) (B : L.Backing (k+3)) (hc : L.Expanded (k+3) p c) :
    ∃ d, L.Spot k p d := by
  let r := retune (L.stroke c)
  let d : Chord := fun x => (cost c x, fun m => signal c (r (x, m)))
  refine ⟨d, fun m hm => ?_⟩
  have h := hc m hm
  obtain ⟨e, cd, hits⟩ := retuned (p := p) (k := k) (F := L.stroke c) (by exact_mod_cast hk)
    (h.mono fun u hu => hu.1.sweeps B (by norm_num [add_assoc]))
    hm (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h).mono fun _ ht => ht.2.2 rfl)
  have t : Tendsto r (𝓝 (p, m)) (𝓝 (p, m)) :=
    by simpa only [e] using cd.continuousAt.tendsto
  filter_upwards [t.eventually h, cd.eventually (by simp), hits] with u hu cu hits
  have v := hu.1.of_le (Nat.le_add_right k 3)
  exact ⟨⟨v.toClean.comp cu, v.cost_cd, v.positive⟩, hu.2.1, hits⟩

public theorem voiceAPI [Motor.API] : VoiceAPI where
  make k := by
    obtain ⟨j, hj, smooth⟩ := Motor.API.smooth 3
    let i := max k j
    obtain ⟨l, hl, step⟩ := Motor.API.step (i+3)
    filter_upwards [eventually_ge_atTop l] with n hn L R
    have h := R.toSound
    have s := smooth (by omega) h.toReference
    have b := h.backing s (k := i+3) (by omega) (hl.trans hn)
    have spots (p) : ∃ c, L.Spot i p c := by
      obtain ⟨c, hc⟩ := anchor R (h.backing s (by omega) le_rfl) p
      obtain ⟨d, hd⟩ := expand h b (step hn h.toReference) hn hc
      exact continue_local (by omega) b hd
    obtain ⟨c, hc⟩ := glue (h.backing s (by omega) (by omega)) spots
    exact ⟨c, fun p m hm => (hc p m hm).mono fun _ u => u.of_le (le_max_left ..)⟩

end

/-!
# Tuning the two chambers

Take the pulse corresponding to a successful tangent family,
correct to exact solutions, and calibrate both gravity and wind
on the actual horizons. As with the tangent step, this uses
Lyapunov persistence and an IFT to transpose the knobs.

To see the readings at zero amplitude:
* extract angular fields by secant in a metric perturbation factor
  (as for the I horizon steering in SB);
* at amplitude zero get the first variation readings by
  `Tune.d_answer`. These are the successful tangent readings
  (after subtracting the cost from gravity).
-/

section

open Render Sphere Sphere.Steer
open PRS.Steer.Tune
open PRS.Steer (Stencil pedestal)
open Readings

open Geometry Geometry.Sheet Cyl Bichar PRS

/-! ## The angular fields -/

structure Act where
  L : Bed
  c : Chord
  t : Raw → Seed

namespace Act

variable (a : Act)

def output := Pulse.output a.L.start (flash a.c) a.t

def chamber (z : Raw) (b) := Eye.G (a.output z).1 b

def vary (b) (v : Raw × ℝ) := Eye.path (a.L.start v.1).1 (a.t v.1).1 b v.2

def reading (g : Met) (x) := (Sky.K g x, Sky.B g x)

def slope (z : Raw) (b x) :=
  dslope (fun r => reading (a.vary b (z, r)) x) 0 (z.2^2)

def field (z : Raw) : Pattern :=
  a.slope z - iso (cost a.c (ad z))

lemma zero (z b) : a.vary b (z, 0) = a.L.center (ad z) b :=
  Eye.path_base _ _ _

lemma sq (z : Raw) (b) : a.vary b (z, z.2^2) = a.chamber z b := by
  simp [chamber, output, Pulse.output, System.pulse, G_add, G_smul, vary, Eye.path]

structure Ready (k : ℕ) (q : Knobs) : Prop
    extends fixing : a.L.Fixed (k+5) a.c a.t q where
  opening : a.L.Opening
  crown (b x) : rad x = 1 → Eye.Crown (a.L.y q.1).1 b x
  allows : a.L.Allowed q.1 (signal a.c q)
  cost_cd : ContDiffAt ℝ (k+1 : ℕ) (cost a.c) q.1
  hits : Hits q.2 (a.L.stroke a.c q)

def Good (k : ℕ) :=
  ∀ p, ∀ m ∈ goals, ∀ᶠ q in 𝓝 (p, m), a.Ready k q

lemma smul (z : Raw) (b x) :
    z.2^2 • a.slope z b x =
      reading (a.chamber z b) x - reading (a.L.center (ad z) b) x := by
  rw [slope, smul_dslope, sq, zero]

variable {a} {k : ℕ} {q : Knobs}

lemma heat_eq (h : a.L.Opening) (z : Raw) (b x) (hx : rad x = 1) :
    Sky.K (a.chamber z b) x = (a.L.β b (ad z) + z.2^2 * cost a.c (ad z) b) +
      z.2^2 * temp (a.field z) b x := by
  change _ = _ + z.2^2 * ((a.slope z b x).1 - cost a.c (ad z) b)
  rw [mul_sub, add_assoc, add_sub_cancel, ← smul_eq_mul, ← Prod.smul_fst, smul,
    Prod.fst_sub, reading, reading]
  have e : Sky.K (a.L.center (ad z) b) x = a.L.β b (ad z) := by
    rw [Sky.K, h.sky, h.grav _ _ _ hx]
  rw [e, add_sub_cancel]

lemma wind_eq (h : a.L.Opening) (z : Raw) (b) :
    Sky.B (a.chamber z b) = z.2^2 • Readings.wind (a.field z) b := by
  have e : Sky.B (a.L.center (ad z) b) = 0 := by rw [Sky.B, h.sky, h.still]
  funext x
  change _ = z.2^2 • ((a.slope z b x).2 - 0)
  rw [sub_zero, ← Prod.smul_snd, smul, Prod.snd_sub, reading, reading, e,
    Pi.zero_apply, sub_zero]

lemma Ready.origin (h : a.Ready k q) : a.output (q, 0) = a.L.y q.1 :=
  h.toTrial.origin

variable [ParameterAPI] [RayAPI] [CSSAPI]

lemma Ready.sky (h : a.Ready k q) (b) :
    Sky.Smooth (k+2) (a.vary b) ((q, 0), 0) := by
  let g (v : Raw × ℝ) := (a.L.start v.1).1 + v.2 • (a.t v.1).1
  have e : a.vary b = (fun v => Eye.G (g v) b) := by
    funext v
    simp only [vary, Eye.path, g, G_add, G_smul]
  rw [e]
  have hg : RegAt (k+5) g ((q, 0), 0) := by
    refine RegAt.add ?_ (RegAt.smul ?_ contDiffAt_snd)
    · exact h.seed.fst.comp (m := Prod.fst) (q := ((q, 0), (0 : ℝ))) contDiffAt_fst
    · exact h.second.fst.comp (m := Prod.fst) (q := ((q, 0), (0 : ℝ))) contDiffAt_fst
  exact h.opening.smooth (p := q.1) (by omega) hg (by simp [g, start, ad]) b

lemma Ready.cd_field (h : a.Ready k q) (b x) (hx : rad x = 1) :
    ContDiffAt ℝ (k+1 : ℕ) (fun y => a.field y.1 b y.2) ((q, 0), x) := by
  have m := h.sky b
  simp only [field, Pi.sub_apply, iso]
  exact (Sky.smooth_slope_sq (P := Knobs) (q := q) (F := fun v => reading (a.vary b v))
    ((m.grav x hx).prodMk (m.wind x hx))).sub
    (((contDiffAt_pi.mp h.cost_cd b).comp ((q, 0), x) contDiffAt_fst.fst.fst).prodMk contDiffAt_const)

omit [ParameterAPI] [RayAPI] in
lemma d_path {g h : Fabric} {b}
    (hg : ContDiff ℝ 3 (Eye.G g b)) (hh : ContDiff ℝ 3 (Eye.G h b))
    (c : ∀ x, rad x = 1 → Eye.Crown g b x)
    (e : Sky.sky (Eye.G g b) = roundI) (t : roundI.wind (Eye.G g b) = 0)
    (s : Sky.Smooth 2 (Eye.path g h b) 0) (x) (hx : rad x = 1) :
    HasDerivAt (fun z => reading (Eye.path g h b z) x) (answer g h b x) 0 := by
  refine d_answer hg hh (f := fun z => Sky.sky (Eye.path g h b z)) ?_ hx
  refine ⟨c, hg.differentiable (by decide), hh.differentiable (by decide), ?_,
    fun y _ => congrFun t y, s.horizon.mono fun _ hy => hy.1, ?_, ?_⟩
  · rw [Eye.path_base, e]
    rfl
  · intro y hy
    exact ((s.horizon.self_of_nhds.2 0 y hy).comp (f := fun z => (z.1, 0, z.2)) (0, y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst
  · intro y hy
    exact ((s.wind y hy).comp (f := fun z => (z, y)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)

lemma Ready.field_zero (h : a.Ready k q) (b x) (hx : rad x = 1) :
    a.field (q, 0) b x = a.L.stroke a.c q b x := by
  have le : (3 : ℕ∞ω) ≤ (k+5 : ℕ) := by exact_mod_cast (by omega : 3 ≤ k + 5)
  have d := d_path ((reg_center h.seed.fst b).of_le le)
    ((reg_center h.second.fst b).of_le le) (h.crown b)
    (h.opening.sky q.1 b) (h.opening.still q.1 b)
    (((h.sky b).of_le (by omega)).comp (f := fun z => ((q, 0), z)) (q := 0)
      (contDiffAt_const.prodMk contDiffAt_id))
    x hx
  simp only [field, stroke, read, Pi.sub_apply, slope, vary, zero_pow (OfNat.ofNat_ne_zero 2)]
  rw [dslope_same, d.deriv, h.agrees h.allows]
  rfl

lemma Ready.zero_hits (h : a.Ready k q) : Hits q.2 (a.field (q, 0)) :=
  h.hits.congr (fun b j => (((h.cd_field b _ (Pole.rad_pt j)).comp _
    (contDiffAt_const.prodMk contDiffAt_id)).snd).differentiableAt (by simp)) h.field_zero

def Rising (a : Act) (z : Raw) : Prop :=
  ∀ b, (Sky.sky (a.chamber z b)).CSS (a.chamber z b) ∧ 0 < (Sky.sky (a.chamber z b)).facing 0 N

lemma Ready.near_rising (h : a.Ready k q) :
    ∀ᶠ z in 𝓝 (q, 0), a.Rising z := by
  refine eventually_all.mpr fun b => ?_
  have sky := h.opening.smooth (k := k+2) (g := fun z => (a.output z).1)
    (by omega) h.reg.fst (congrArg Prod.fst h.origin) b
  exact ((sky.horizon.mono fun _ hg => hg.1).and
    (sky.facing_north (by rw [h.origin]; exact h.opening.sky _ _)))

lemma tangent {z : Raw} (h : a.Ready k z.1) (r : a.Rising z) :
    Tangent (a.field z) := by
  by_cases e : z.2 = 0
  · rw [show z = (z.1, 0) from Prod.ext rfl e]
    exact h.zero_hits.tangent
  intro b x hx
  have v : x ⬝ᵥ Sky.B (a.chamber z b) x = 0 := (r b).1.laws.tang hx
  rw [wind_eq h.opening, Pi.smul_apply, dotProduct_smul, smul_eq_mul] at v
  exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ e)

lemma near_sweeps (h : ∀ᶠ u in 𝓝 q, a.Ready k u) :
    ∀ᶠ z in 𝓝 (q, 0), Sweeps ((k : ℕ∞ω)+1) a.field z := by
  have v := h.self_of_nhds
  rw [← Nat.cast_add_one]
  have hk : IsCompact {x : V 3 | rad x = 1} :=
    (isCompact_rad_le 1).of_isClosed_subset
      (isClosed_eq continuous_rad continuous_const) (fun _ hx => le_of_eq hx)
  have cd : ∀ᶠ z in 𝓝 (q, 0), ∀ b x, rad x = 1 →
      ContDiffAt ℝ (k+1 : ℕ) (fun y => a.field y.1 b y.2) (z, x) :=
    eventually_all.mpr fun b => hk.eventually_forall_of_forall_eventually fun x hx =>
      (v.cd_field b x hx).eventually (by simp)
  filter_upwards [cd, v.near_rising, (continuous_fst.tendsto (q, 0)).eventually h] with z d r u
  exact ⟨tangent u r, d⟩

/-! ## Calibration -/

abbrev Keys := (ℝ × ℝ) × Marks

def raw (w : Keys) : Raw := ((w.1.1, w.2), w.1.2)

def set (u : Console) : Keys := (u.1, aim u.2)

def tune (a : Act) (u : Console) : Raw := raw (retune (a.field ∘ raw) (set u))

omit [ParameterAPI] [RayAPI] [CSSAPI] in
lemma raw_cd (k : ℕ∞ω) : ContDiff ℝ k raw :=
  (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd

lemma Good.tune_ok (h : a.Good k) (hk : 1 ≤ k) (p) {d} (hd : d ∈ stops) :
    a.tune ((p, 0), d) = ((p, aim d), 0) ∧ ContDiffAt ℝ k a.tune ((p, 0), d) ∧
    ∀ᶠ u in 𝓝 ((p, 0), d), Hits (aim u.2) (a.field (a.tune u)) := by
  have v := h p _ (aims hd)
  have t := (raw_cd 0).continuous.tendsto ((p, 0), aim d)
  have s : ∀ᶠ w in 𝓝 ((p, 0), aim d), Sweeps ((k : ℕ∞ω)+1) (a.field ∘ raw) w :=
    (t.eventually (near_sweeps v)).mono fun w e => ⟨e.tangent, fun b x hx =>
      (e.cd b x hx).comp (f := fun y => (raw y.1, y.2)) (w, x)
        (((raw_cd _).comp_contDiffAt _ contDiffAt_fst).prodMk contDiffAt_snd)⟩
  obtain ⟨e, cd, hits⟩ := retuned (by exact_mod_cast hk) s (aims hd)
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually v).mono fun _ u => u.zero_hits)
  have c : ContDiffAt ℝ k set ((p, 0), d) :=
    contDiffAt_fst.prodMk ((aim_cd _).comp_contDiffAt _ contDiffAt_snd)
  exact ⟨congrArg raw e, (raw_cd _).comp_contDiffAt _ (cd.comp (f := set) ((p, 0), d) c),
    c.continuousAt.tendsto.eventually hits⟩

def cabinet (a : Act) : Cabinet where
  β := a.L.β
  cost b p := cost a.c p b
  seed u := a.output (a.tune u)

omit [ParameterAPI] [RayAPI] [CSSAPI] in
lemma rates (d μ : ℝ) : Tempo.rates d μ = fun i => μ * Pole.rate d true i := by
  funext i
  fin_cases i <;> simp [Tempo.rates, Pole.rate]

omit [ParameterAPI] [RayAPI] [CSSAPI] in
lemma starred (h : a.L.Opening) {u : Console} (hu : 0 < u.1.2) (hd : |u.2.1| < 1)
    (r : a.Rising (a.tune u)) (hits : Hits (aim u.2) (a.field (a.tune u))) :
    Starred a.cabinet u := by
  intro b
  rw [rates]
  exact Sky.star_pole (hits.ready hd b) (r b).1 (r b).2 (sq_pos_of_pos hu)
    (heat_eq h (a.tune u) b) (wind_eq h _ _)

lemma Good.shaped (h : a.Good k) (hk : 1 ≤ k) : a.L.Shaped k a.cabinet := by
  refine ⟨rfl, fun b => continuous_iff_continuousAt.mpr fun p => ?_, fun p d hd => ?_⟩
  · have hd : ((0, 0) : Dial) ∈ stops := by norm_num [stops]
    exact (contDiffAt_pi.mp (h p _ (aims hd)).self_of_nhds.cost_cd b).continuousAt
  have v := (h p _ (aims hd)).self_of_nhds
  obtain ⟨e, cd, hits⟩ := h.tune_ok hk p hd
  refine ⟨(congrArg a.output e).trans v.origin, ?_, ?_⟩
  · have s : SeedAt 1 k a.output (a.tune ((p, 0), d)) := by
      rw [e]
      exact v.reg.of_le (by omega)
    exact s.comp cd
  have t := cd.continuousAt.tendsto
  rw [e] at t
  have l : ∀ᶠ u : Console in 𝓝 ((p, 0), d), |u.2.1| < (1 : ℝ) :=
    (continuous_snd.fst.abs.tendsto _).eventually (gt_mem_nhds (stops_d hd))
  filter_upwards [hits, l, t.eventually v.near_rising, t.eventually v.exact]
    with u hu hd r ex
  exact ⟨(Motor.solves 2 a.L.y _).mp ex, fun hp => starred v.opening hp hd r hu⟩

end Act

public theorem shaping [ParameterAPI] [RayAPI] [CSSAPI] [Motor.API] [VoiceAPI] : ShapeAPI where
  make k hk := by
    obtain ⟨l, hl, step⟩ := Motor.API.step (k+5)
    filter_upwards [eventually_ge_atTop l, VoiceAPI.make l] with n hn vc L R O
    obtain ⟨c, hc⟩ := vc L R
    obtain ⟨t, ht⟩ := R.play (step hn R.toReference) hn c
    let a : Act := ⟨L, c, t⟩
    have h : a.Good k := by
      intro p m hm
      filter_upwards [(hc p m hm).eventually_nhds] with q e
      have r := e.self_of_nhds
      exact ⟨ht q (e.mono fun _ u => u.toTone), O, R.crown q.1, r.allows,
        r.cost_cd.of_le (Nat.cast_le.mpr (by omega)), r.hits⟩
    exact ⟨a.cabinet, h.shaped hk⟩

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Bed.voiceAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Bed.shaping

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Bed
