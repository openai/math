module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Vibrato
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Interference

/-!
# The principal signal at the event

Within the two-tone hall we have full demodulation at the event
and metric demodulation throughout. This file applies the interference
formulas to extract the crucial principal coefficient, in suitable
horizontal classes even for weak dark signals. See `Deck.replay`.

After conjugating away the singles (nonresonant), the beat-slot
gain, modulo the slip frequency, is the scalar shear-coupling
`shine` divided by a weight. Localize this identity in phase
space near the event, correcting the slip term so the gain has
fixed principal amplitude, nonzero at the event. Implement
the correction on the unknown itself (`detect`).
Then its demodulated source (`amplified`) has a principal term
given simply by the vertical derivative (`ripple`) of the calibrated
readout times this amplitude.

Rather than introduce horizontal wavefront bounds yet, allow
any differential subalgebra accepting slow strengths and pure
weak ground elements (`RLink.Wide`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open ER Diff Filter Topology Weak
open scoped Accelerate Quick

local notation "dj" => d.onJets
local notation "ℏ" => powK (-1)

variable {K : Scale} {u : Dark} {l : Step K} {v : ℋ (Cube Dark)}
  {V : 𝒲 VecF} {Ψ : Bool → ScalF} {P : Set Z} {z : Z} {U : Set ST}
  {h : Hall u l v V Ψ z P} (b : Deck h U)

/-! ## Regularity on the entire arc; quiet endpoints -/

/-- Strong-only slow. -/
abbrev white : Depot (d : Diff iZ (A K P)) where
  rel x _ := pr x = x ∧ Slow x
  add h g := ⟨by rw [map_add, h.1, g.1], h.2.add g.2⟩
  mul h g := ⟨by rw [map_mul, h.1, g.1], h.2.mul g.2⟩
  deriv i _ _ h := ⟨by rw [compat_d, h.1], h.2.d _⟩
  rat q := ⟨by simp, Low.rat _⟩

lemma Tells.white {f} {x : A K P} (h : Tells f x) : white.has x := ⟨h.fixed, h.slow⟩

lemma white_h : white.has (ℏ : A K P) :=
  ⟨pr_powK _, (low_powK _).inc (by norm_num)⟩

lemma white_cover : crest.Covers (white (K := K) (P := P)) :=
  fun _ h => ⟨_, h.2.lead⟩

section

variable {s : Shell (J K P)} {w} {y}

lemma Tracks.pos (a : Tracks u l v s w y) (hz : z ∈ P) : 0 < tangent u.g z 0 :=
  tangent_pos (a.signal _ hz).base.1.self_of_nhds.temporal (a.signal _ hz).base.2

lemma Tracks.tells_inv (a : Tracks u l v s w y) (i j) :
    Tells (fun z => (phys u.g z.1).inv i j) ((s.map jb).u i j) :=
  (a.inv i j).tells (a.same.mono fun _ e => by rw [e.metric])

lemma Tracks.tells_g (a : Tracks u l v s w y) (i j) :
    Tells (fun z => phys u.g z.1 i j) ((s.map jb).g i j) :=
  (a.g i j).tells (a.same.mono fun _ e => by rw [e.metric])

lemma Tracks.white (a : Tracks u l v s w y) : white.Regular (s.map jb) where
  metric := ⟨fun i j => (a.tells_g i j).white, fun i j => (a.tells_inv i j).white⟩
  coord i := ((a.p i).tells (g := fun z => z.2 i) (a.same.mono fun _ _ => rfl)).white
  H := a.tells_H.white
  inv :=
    let ⟨_, t, e⟩ := (a.tells_ell 0).inv (fun _ h => (a.pos h).ne')
    ⟨_, e, t.white⟩

/-- Vanishing metric slots. -/
structure Muted (s : Shell (J K P)) : Prop where
  single c i j : js c (s.g i j) = 0
  mixed i j : jc (s.g i j) = 0

lemma Tracks.white_muted (a : Tracks u l v s w y) (m : Muted s) : Beat.white.jets.Regular s :=
  Beat.white.regular_jets a.laws.null a.pinned
    (fun i j => Beat.white.has_jets.mpr ⟨(a.tells_g i j).white, fun c => by
      rw [m.single]; exact Beat.white.zero, by rw [m.mixed]; exact Beat.white.zero⟩)
    a.white

lemma Tracks.muted_H (a : Tracks u l v s w y) (m : Muted s) (c) :
    js c s.H = 0 :=
  Shell.js_zero a.laws.null a.pinned
    (a.laws.map (hom_jb d)).up c (m.single c)

structure RLink.Wide (n : Depot (Beat.d : Diff iZ (A K P))) : Prop where
  larger : n.Larger white
  ground {x} : Ground Beat.d x → pr x = 0 → n.has x

variable {n : Depot (Beat.d : Diff iZ (A K P))}

lemma RLink.Wide.jets (hn : n.Wide) {x : J K P} (g : Ground dj x) (p : pr x = 0) :
    n.jets.has x := by
  obtain ⟨g, u, v⟩ := ground_d_jet.mp g
  obtain ⟨p, s, t⟩ := pure_slots.mp p
  exact n.has_jets.mpr ⟨hn.ground g p, fun c => hn.ground (u c) (s c), hn.ground v t⟩

lemma Tracks.endpoint (a : Tracks u l v s w y) (m : Muted s) (hn : n.Wide)
    (lin : ∀ z ∈ P, AllLinear v z) : n.has (jc y) := by
  obtain ⟨V, p, g, rfl⟩ := a.linear lin
  apply (n.has_jets.mp _).2.2
  exact n.jets.dot (hn.larger.jets.regular (a.white_muted m)).q
    (fun i => hn.jets (g i) (p i))

end

/-! ## Two inversions -/

section
open scoped TensRing

variable {H x t : A K P}

private def drVec (H : A K P) : iZ → A K P
| .inl i => Fin.cases 1 (fun a => dp d a H) i
| .inr a => -(dx d a.succ H)

private lemma drVec_sum (H x c : A K P) :
    (∑ i, c * drVec H i * d i x) = c * rayD d H x := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [drVec, rayD, bracket, dp, dx, restrictDiff, Fin.cases_zero, Fin.cases_succ]
  tens_ring

private lemma drVec_white (g : white.has H) : white.hasV (drVec H) := by
  rintro (i | a)
  · induction i using Fin.cases
    · exact white.one
    · exact white.deriv _ g
  · exact white.neg (white.deriv _ g)

/-- Standard envelope inversion away from resonance; retains support. -/
lemma envelope (g : white.has H) (f : white.has x)
    (n : white.HasInv t) :
    ∃ y, white.has y ∧ t * y + ℏ * rayD d H y = x ∧
      ∀ z (hz : z ∈ P), here hz x = 0 → here hz y = 0 := by
  obtain ⟨a, e, ha⟩ := n
  let v i := ℏ * (-a) * drVec H i
  have wa := white.neg ha
  have hv i : pr (v i) = v i := (white.mul (white.mul white_h wa) (drVec_white g i)).1
  have lv i : Low (-1) (v i) :=
    ((low_powK _).mul_right wa.2).mul_right (drVec_white g i).2
  have fa := white.mul ha f
  obtain ⟨y, hy, ly, eq, cut⟩ := adv_exists fa.1 fa.2 hv lv
  refine ⟨y, ⟨hy, ly⟩, ?_, fun z hz q => ?_⟩
  · unfold v at eq
    rw [drVec_sum] at eq
    linear_combination t * eq + (x - ℏ * rayD d H y) * e
  · apply cut; rw [map_mul, q, mul_zero]

end

section

variable {c : ℂ} {x y : A K P}

lemma Seeds.project (f : Seeds z c x) : Seeds z c (pr x) := by
  obtain ⟨_, _, s, l, rfl⟩ := f
  exact ⟨_, _, s, by simpa [s.fixed] using l.project, rfl⟩

lemma Seeds.approx (f : Seeds z c x) (l : Low lo (y - x)) : Seeds z c y := by
  obtain ⟨_, _, s, g, rfl⟩ := f
  exact ⟨_, _, s, by simpa using l.add g, rfl⟩

/-- Suppose gain `x` is seed `σ` divided by weight `m`, modulo slip `y`.
Correct the gain to make its principal amplitude fixed. -/
lemma gain_correct (fx : white.has x) (fy : white.has y)
    {m σ : A K P} {w} (hm : Tells w m)
    (hz : z ∈ P) (nz : w z ≠ 0) (seed : Seeds z c (here hz σ)) (nc : c ≠ 0)
    (factor : crest.factor y (m * x - σ)) {O : Set Z} (ho : O ∈ 𝓝 z) :
    ∃ a, white.has a ∧ Localized O a ∧
      ∃ d, d ≠ 0 ∧ Seeds z d (here hz (x - y * a)) := by
  obtain ⟨_, A, hf, g⟩ := factor
  have l : Low lo (m * x - σ - y * A.rep) :=
    (crest.sub g (crest.mul hf A.rel)).eq_zero.mp (sub_self _)
  let r := here (K := K) hz
  obtain ⟨u, v, e⟩ := (hm.res (Set.singleton_subset_iff.mpr hz)).inv
    (by rintro _ rfl; exact nz)
  change r m * u = 1 at e
  have n : Seeds z c (r (m*x - y * A.rep)) := by
    apply seed.approx
    rw [← map_sub, sub_right_comm]
    exact l.res _
  -- Divide in the germ at z.
  have q := (v.seeds z).mul n
  rw [map_sub, map_mul, map_mul, mul_sub,
    mul_left_comm u (r y), ← mul_assoc, mul_comm u (r m), e, one_mul] at q
  -- This fixes the principal signal at z up to a slip term y·(u·A).
  -- Use that same correction nearby, then cut off.
  have sl : Slow (u * r A.rep) := v.slow.mul (A.rel.slow.res _)
  obtain ⟨a, ea, loc, wa⟩ := sl.project.extend_pr (pr_pr _) hz ho
  use a, wa, loc, ↑((w z)⁻¹) * c, mul_ne_zero (by simp [nz]) nc
  have q' := q.project
  rw [map_sub, map_mul, ← res_pr _ x, ← res_pr _ y, fx.1, fy.1, ← ea] at q'
  rw [map_sub, map_mul]
  exact q'

abbrev seedLink (hz : z ∈ P) :
    RLink (still : Diff Empty (A K P)) (still : Diff Empty ℂ) where
  rel x c := Seeds z c (here hz x)
  add h g := by rw [map_add]; exact h.add g
  mul h g := by rw [map_mul]; exact h.mul g
  rat q :=
    have t : Shows (fun _ => algebraMap ℚ ℂ q) (algebraMap ℚ (A K P) q) :=
      Stage.Rel.rat q
    (t.res _).seeds z
  deriv i := i.elim

end

/-! ## Working over a Deck -/

lemma here_air {y} (hy : y ∈ P) (x : A K (floorOf P)) :
    here hy (air (floor_above P) x) =
      air (above_singleton y) (here (floor_above P hy) x) := by
  rw [air_res, res_air]

lemma here_jet_air {y} (hy : y ∈ P) (x : J K (floorOf P)) :
    jmap (here hy) (jmap (air (floor_above P)) x) =
      jmap (air (above_singleton y)) (jmap (here (floor_above P hy)) x) :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext (here_air ..) (here_air ..))
    (TrivSqZeroExt.ext (here_air ..) (here_air ..))

lemma white_jet {x : J K P} (e : pr x = x) (h : soft.jets.has x) : white.jets.has x :=
  let ⟨a, b, c⟩ := soft.has_jets.mp h
  white.has_jets.mpr ⟨⟨congrArg jb e, a⟩, fun i => ⟨by rw [← js_pr, e], b i⟩, ⟨congrArg jc e, c⟩⟩

lemma soft_air {S : Set ST} {x : J K S} (r : Above P S) (h : soft.jets.has x) :
    soft.jets.has (jmap (air r) x) :=
  let ⟨⟨a, b⟩, c, d⟩ := h
  ⟨⟨Low.air a _, Low.air b _⟩, Low.air c _, Low.air d _⟩

namespace Deck

local notation "r" => floor_above P
local notation "air₀" => air (floor_above P)

/- The two frequencies k and carriers E (modulation), F (demodulation),
pulled back from spacetime. Also: two shells (base; tuned), phase
and field in the chosen gauge (y, w). -/

def k c := vmap air₀ (b.voices.k c)
def E c := air₀ (b.voices.e c)
def F c := air₀ (b.voices.f c)
def k₂ := joint b.k
def F₂ := b.F false * b.F true
def base := b.shell.map jb
def tuned := b.shell.map (tune b.F)
def y := sing r b.shell b.song b.g
def w := mmap (jmap air₀) (strum b.metr b.field b.g)

lemma metric : b.metr.map (jmap air₀) = b.shell.toGPair :=
  b.tracks.metric b.projects r

lemma vacuum : Vacuum (dx dj) b.shell.toGPair := by
  rw [← b.metric]
  exact b.projects.sol.vacuum.map (hom_air r).jet

lemma scan : b.shell.Scan dj b.w b.y :=
  b.tracks.scan_sing b.projects b.g

lemma tells_k (c i) :
    Tells (fun z => grad4 (Ψ c) z.1 i) (b.k c i) :=
  ((b.voices.pitch c).freq i).air r

lemma white_k (c) : white.hasV (b.k c) := fun i => (b.tells_k c i).white

lemma tells_k₂ (i) :
    Tells (fun z => grad4 (joint Ψ) z.1 i) (b.k₂ i) := by
  have t := (b.voices.pitch₂.freq i).air r
  simp only [Voices.k₂, joint, Pi.add_apply, map_add] at t
  exact t

lemma cancel (c) : b.F c * b.E c = 1 := by
  unfold F E
  rw [← map_mul, (b.voices.pitch _).cancel, map_one]

lemma burst (c) : Burst d ℏ (b.k c) (b.F c) where
  vertical i := air_ground ..
  spatial := by
    simpa only [k, F, air_powK] using (b.voices.pitch c).fall.map (hom_air r)

lemma tells_jump (c) : Tells (vibrance u (Ψ c)) (b.k c ⬝ᵥ b.base.ell) :=
  Tells.sum fun i => (b.tells_k c i).mul (b.tracks.tells_ell i)

lemma jump (c) : white.HasInv (b.k c ⬝ᵥ b.base.ell) :=
  let ⟨_, t, e⟩ := (b.tells_jump c).inv (h.detuned c)
  ⟨_, e, t.white⟩

lemma slip_inv (c) : white.HasInv (slip d b.base.H (b.k c)) := by
  obtain ⟨a, e, f⟩ := b.jump c
  refine ⟨_, ?_, white.mul (b.tracks.white.ell 0) f⟩
  have l : b.base.Laws d := b.tracks.laws.map (hom_jb d)
  rw [l.dot_ell, mul_assoc] at e; exact e

lemma fixed_F (c) : pr (b.F c) = b.F c := by
  unfold F; rw [← air_pr, (b.voices.pitch c).minus.fixed]

lemma tuned_entry (x) :
    tune b.F (jmap air₀ x) = jmap air₀ (tune b.voices.f x) :=
  (jmap_tune ..).symm

lemma tune_pr (x) : pr (tune b.F x) = tune b.F (pr x) :=
  (jmap_tune b.F x pr).trans (by rw [show vmap pr b.F = b.F from funext b.fixed_F]; rfl)

lemma white_metric : white.jets.hasM b.tuned.g := by
  intro i j
  change white.jets.has (tune _ _)
  apply white_jet
  · rw [b.tune_pr, (b.tracks.g i j).fixed]
  · rw [← b.metric, GPair.map_g, mmap, b.tuned_entry]
    exact soft_air _ (b.projects.slowBeat b.voices h.play i j)

lemma regular : white.jets.Regular b.tuned :=
  white.regular_jets (Shell.null_map b.tracks.laws.null _)
    (b.tracks.pinned.tune _)
    b.white_metric b.tracks.white

lemma muted {x} (hx : x ∈ P) (q : Quiet K l.δ v.metric x.1) :
    Muted (b.shell.map (jmap (here hx))) := by
  obtain ⟨s, m⟩ := (b.projects.res (Set.singleton_subset_iff.mpr (r hx))).quiet
    (by rintro _ rfl; exact q)
  refine ⟨fun c i j => ?_, fun i j => ?_⟩ <;>
    rw [Shell.map_metric, GPair.map_g, ← b.metric, GPair.map_g, mmap, mmap, here_jet_air]
  · rw [js_map, show js c (jmap (here (r hx)) (b.metr.g i j)) = 0 from
      congrFun (congrFun (s c) i) j, map_zero]
  · rw [jc_map, show jc (jmap (here (r hx)) (b.metr.g i j)) = 0 from
      congrFun (congrFun m i) j, map_zero]

lemma muted_H {x} (hx : x ∈ P) (q : Quiet K l.δ v.metric x.1) c :
    here hx (js c b.tuned.H) = 0 := by
  rw [tuned, Shell.map_H, js_tune, map_mul, ← js_map]
  exact mul_eq_zero_of_right _ ((b.tracks.res _).muted_H (b.muted hx q) c)

/-! ## Principal gain via interference -/

/-- Positive-phase generators solving away the incident singles. -/
structure Generators (s G : Bool → A K P) : Prop where
  slow : white.hasV s
  driven : Driven d ℏ b.k s b.F G b.shell.H
  cut : ∀ x (hx : x ∈ P), Quiet K l.δ v.metric x.1 → ∀ c, here hx (G c) = 0

lemma generators : ∃ s G, b.Generators s G := by
  choose s hs e cut using fun c => envelope b.tracks.white.H
    ((white.has_jets.mp b.regular.H).2.1 c) (b.slip_inv c)
  let G c := b.E c * (ℏ * s c)
  have env c : b.F c * G c = ℏ * s c := by rw [← mul_assoc, b.cancel, one_mul]
  refine ⟨s, G, hs, ⟨fun _ => d_powK .., powK_unit _, b.burst, env, fun c => ?_⟩,
    fun x hx q c => ?_⟩
  · apply (isUnit_iff_exists_inv.mpr ⟨_, b.cancel c⟩).mul_left_cancel
    rw [(b.burst c).rayD_scaled (fun _ => d_powK ..) (powK_unit _) (env c)]
    exact (e c).trans (js_tune ..)
  · unfold G; rw [map_mul, map_mul, cut c x hx (b.muted_H hx q c), mul_zero, mul_zero]

/- Gain calculation: weight·gain = shine modulo lower orders and
modulo the slip frequency. Weight is an ordinary smooth germ, shine
has such a germ as principal part at z. Both nonzero there. -/

def weight := ballast b.base.u b.base.ell b.k
def shine := gleam b.base.u b.base.ell b.k (slot b.tuned.toGPair)
def miss := slip d b.base.H b.k₂
def gain (s) := demodChord d ℏ b.k s b.tuned.H

lemma white_miss : white.has b.miss :=
  white.slip (white.joint b.white_k) b.tracks.white.H

lemma anchor : ∃ t, Tells t b.weight ∧ t z ≠ 0 := by
  have vk : Tells (fun z => volumeKey u Ψ z.1) (bil b.base.u b.k₂ b.k₂) :=
    Tells.sum fun i => Tells.sum fun j =>
      ((b.tracks.tells_inv i j).mul (b.tells_k₂ i)).mul (b.tells_k₂ j)
  have two : Tells (fun _ => 2) (2 : A K P) := by
    simpa [map_ofNat] using (Tells.rat (K := K) (S := P) 2)
  refine ⟨_, (((two.mul (b.tells_jump false)).mul (b.tells_jump true)).mul vk).mul
    (b.tracks.tells_ell 0), ?_⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (h.detuned _ _ h.event)) (h.detuned _ _ h.event)) h.key)
    (b.tracks.pos h.event).ne'

lemma shines : ∃ c, c ≠ 0 ∧ Seeds z c (here h.event b.shine) := by
  obtain ⟨_, nz, a⟩ := h.resounds (b.projects.res h.spot) (b.voices.res h.spot)
  refine ⟨_, nz, (seedLink h.event).gleam
    (fun i j => ((b.tracks.tells_inv i j).res _).seeds z)
    (fun i => ((b.tracks.tells_ell i).res _).seeds z)
    (fun c i => ((b.tells_k c i).res _).seeds z)
    (fun c i j => ?_)⟩
  change Seeds _ _ (here h.event _)
  rw [tuned, slot, Shell.map_metric, GPair.map_g, mmap, mmap,
    ← b.metric, GPair.map_g, mmap, b.tuned_entry, js_map, js_tune, here_air,
    map_mul (here _), ← js_map]
  exact (a c i j).air _

variable {s G : Bool → A K P}

lemma white_gain (a : b.Generators s G) : white.has (b.gain s) :=
  white.demodChord white_h b.white_k a.slow b.regular.H

lemma factor (a : b.Generators s G) : crest.factor b.miss (b.weight * b.gain s - b.shine) :=
  factor_gleam crest white_cover lead_h
    b.tracks.laws b.vacuum b.tracks.pinned a.driven b.regular
    (fun _ _ _ => air_ground ..) b.white_k a.slow b.jump

structure Patch (s : Bool → A K P) (x : A K P) : Prop where
  smooth : white.has x
  cut : Localized (Prod.fst ⁻¹' U) x
  seed : ∃ c, c ≠ 0 ∧ Seeds z c (here h.event (b.gain s - b.miss * x))

lemma patch (a : b.Generators s G) (hu : U ∈ 𝓝 z.1) : ∃ x, b.Patch s x :=
  let ⟨_, m, n⟩ := b.anchor
  let ⟨_, p, q⟩ := b.shines
  let ⟨_, w, l, g⟩ := gain_correct (b.white_gain a) b.white_miss m h.event n q p
    (b.factor a) (continuousAt_fst hu)
  ⟨_, w, l, g⟩

/-! ## Propagating the detection

Correct the unknown `sound` (Lie-transformed mixed phase), using
the localized patch x above, modulated at the beat frequency.
Compute its source `amplified`: the ray derivative times ℏ, demodulated.
By `Driven.emission`, this will now be the corrected gain times
a vertical derivative of the calibrated readout (`wheel`),
plus noise carrying an extra power of ℏ.
-/

def E₂ := b.E false * b.E true
def wheel := slotD d b.k₂ (jb b.y)
def detect (G) (x) := sound d G b.y - b.E₂ * (x * b.wheel)
def amplified (B) := ℏ * (b.F₂ * rayD d b.base.H B)
def remainder (s) :=
  demodSound d ℏ b.k s (tune b.F (rayD dj b.shell.H b.y)) - bracket d (b.gain s) (jb b.y)
def noise (s) (x) := b.remainder s - rayD d b.base.H (x * b.wheel)

lemma cancel₂ : b.F₂ * b.E₂ = 1 := by
  unfold F₂ E₂
  rw [mul_mul_mul_comm, b.cancel, b.cancel, one_mul]

lemma amplified_carrier (x) :
    b.amplified (b.E₂ * x) = ℏ * rayD d b.base.H x + b.miss * x := by
  have f : Burst d ℏ b.k₂ b.F₂ := (b.burst _).mul (b.burst _)
  rw [amplified, f.rayD, ← mul_assoc, b.cancel₂, one_mul]
  rfl

lemma amplified_add (x y) :
    b.amplified (x + y) = b.amplified x + b.amplified y :=
  by simp [amplified, rayD_add, mul_add]

lemma amplified_detect (a : b.Generators s G) (x) :
    b.amplified (b.detect G x) =
      (b.gain s - b.miss * x) * b.wheel + ℏ * b.noise s x := by
  have e : b.detect G x + b.E₂ * (x * b.wheel) = sound d G b.y :=
    sub_add_cancel ..
  have p := congrArg b.amplified e
  rw [b.amplified_add, b.amplified_carrier] at p
  have q : b.amplified (sound d G b.y) = b.gain s * b.wheel + ℏ * b.remainder s :=
    a.driven.emission b.y
  unfold noise
  linear_combination p + q

variable {x : A K P}

lemma cut_y {j} (hj : j ∈ P) (o : j.1 ∉ U) :
    jmap (here hj) b.y = jmap (here hj) b.song := by
  simp [y, sing, dotProduct, here_jet_air, b.cut _ _ o]

lemma cut_detect (a : b.Generators s G) (e : b.Patch s x)
    {j} (hj : j ∈ P) (o : j.1 ∉ U) (q : Quiet K l.δ v.metric j.1) :
    here hj (b.detect G x) = here hj (jc b.song) := by
  have f : Hom d d (here (K := K) hj) := res_d _
  rw [detect, map_sub, map_mul, map_mul, e.cut _ hj o, zero_mul, mul_zero, sub_zero,
    f.sound, b.cut_y hj o, sound_zero _ _ (a.cut _ hj q), jc_map]

/-- Sufficient conditions for control of the noise, and hence
of the whole source. Two applications: (1) horizontal control
on the whole arc (by taking n sufficiently large), (2) slow control
at the event (via full demodulation there). -/
structure Control (n : Depot (d : Diff iZ (A K P))) : Prop where
  large : n.Larger white
  base : n.has (jb b.y)
  field : n.jets.hasM (mmap (tune b.F) b.w)

variable {n : Depot (d : Diff iZ (A K P))}

lemma wheel_control (t : b.Control n) : n.has b.wheel :=
  n.slotD (fun _ => t.large (white.joint b.white_k _)) t.base

lemma noise_control (t : b.Control n) (a : b.Generators s G) (e : b.Patch s x) :
    n.has (b.noise s x) :=
  let g := t.large.jets.regular b.regular
  let j := n.mul (t.large e.smooth) (b.wheel_control t)
  n.sub (n.sub (n.demodSound (t.large white_h) (fun _ _ => t.large (b.white_k ..))
      (fun _ => t.large (a.slow _)) (n.ray_signal b.scan g t.field))
    (n.bracket (t.large (b.white_gain a)) t.base))
    (n.rayD (t.large b.tracks.white.H) j)

lemma amplified_control (t : b.Control n) (a : b.Generators s G) (e : b.Patch s x) :
    n.has (b.amplified (b.detect G x)) := by
  rw [b.amplified_detect a]
  exact n.add (n.mul (t.large (white.sub (b.white_gain a)
    (white.mul b.white_miss e.smooth))) (b.wheel_control t))
    (n.mul (t.large white_h) (b.noise_control t a e))

lemma wide_control (hn : n.Wide) (base : n.has (jb b.song)) : b.Control n where
  large := hn.larger
  base := by
    rw [y, jb_sing]
    refine n.add base (n.dot (hn.larger.regular b.tracks.white).q (fun i =>
      hn.ground (fun _ => air_ground ..) ?_))
    rw [vmap, vmap, ← air_pr, ← jb_pr, b.pure, map_zero, map_zero]
  field i j := by
    apply hn.jets
    · exact (jair_ground r _).tune fun _ => (b.burst _).vertical
    · rw [mmap, w, mmap, b.tune_pr, ← jair_pr, b.projects.pure_strum b.pure, map_zero, map_zero]

lemma event_y : Hears (readout u V) (here h.event (jb b.y)) := by
  simp only [y, jb_sing, dotProduct, map_add, map_sum, map_mul, vmap, here, res_air]
  exact b.echo.readout (b.tracks.hears_y.res _) (fun i => (b.tracks.tells_q i).res _) _

abbrev spot (hz : z ∈ P) : Depot (d : Diff iZ (A K P)) where
  rel x _ := Slow (here hz x)
  add h g := by rw [map_add]; exact h.add g
  mul h g := by rw [map_mul]; exact h.mul g
  deriv i _ _ h := by rw [res_d]; exact h.d i
  rat q := (Low.rat q).res _

lemma event_control : b.Control (spot h.event) where
  large := fun _ e => e.2.res _
  base := b.event_y.slow
  field i j := by
    change soft.jets.has (jmap (here h.event) _)
    rw [mmap, w, mmap, b.tuned_entry, here_jet_air, jmap_tune]
    exact soft_air _ (b.control i j)

end Deck

/-! ## Algebra output -/

namespace Deck

lemma event_wheel : Hears (ripple u V (joint Ψ)) (here h.event b.wheel) := by
  simp only [wheel, slotD, map_sum, map_mul, dp, restrictDiff, here, res_d]
  exact Hears.sum fun i : i3 => (b.event_y.d (Sum.inr i)).mul_left ((b.tells_k₂ i.succ).res _)

/-- Algebra output. `B` will be scanned along the listening arc.
Its source has a fixed principal term from the calibrated readout;
it also admits horizontal estimates (by `wide`, applied to the
appropriate depot). -/
structure Replay (B : A K P) (p : Z → ℂ) : Prop where
  reg : ∀ᶠ x in 𝓝 z, CAt ⊤ p x
  nonzero : p z ≠ 0
  principal : ∃ x,
    WShows (fun w => p w * (ripple u V (joint Ψ) w : ℂ)) x ∧
      Low lo (here h.event (b.amplified B) - x)
  wide {n : Depot (d : Diff iZ (A K P))} :
    n.Wide → n.has (jb b.song) → n.has (b.amplified B)
  cut {j} (hj : j ∈ P) :
    j.1 ∉ U → Quiet K l.δ v.metric j.1 →
      here hj B = here hj (jc b.song)

lemma endpoint {j} (hj : j ∈ P) (q : Quiet K l.δ v.metric j.1) (lin : AllLinear v j)
    {n : Depot (d : Diff iZ (A K {j}))} (hn : n.Wide) :
    n.has (here hj (jc b.song)) := by
  rw [← jc_map]
  exact (b.tracks.res _).endpoint (b.muted hj q) hn (by rintro _ rfl; exact lin)

theorem replay (hu : U ∈ 𝓝 z.1) : ∃ B p, b.Replay B p := by
  obtain ⟨s, G, a⟩ := b.generators
  obtain ⟨x, e⟩ := b.patch a hu
  obtain ⟨_, nz, p, t, g, low, rfl⟩ := e.seed
  refine ⟨b.detect G x, p, ?_, nz, ⟨_, WShows.mul_left b.event_wheel g, ?_⟩,
    fun hn base => b.amplified_control (b.wide_control hn base) a e, b.cut_detect a e⟩
  · simpa using g.reg
  · rw [b.amplified_detect a, map_add, map_mul, map_mul (here _) ℏ,
      add_sub_right_comm, ← sub_mul]
    exact (low.mul_right b.event_wheel.slow).add
      (((Stage.rel_zero_iff.mp lead_h).res _).mul_right
        (b.noise_control b.event_control a e))

end Deck

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
