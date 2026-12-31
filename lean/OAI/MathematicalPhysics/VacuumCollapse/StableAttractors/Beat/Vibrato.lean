module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Solo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Gleam

/-!
# Demodulation for both probes

This handles the difficulty that quadratic metric corrections, **especially**
the dark variation slots, are potentially wild compared with geometric
optics scaling. In the quotient by negligible errors:

* The difficult estimate itself, on a probe segment and in a suitable
  gauge: `Solo.slow` of Beat.Solo.
* `Plucked.start` applies this argument to a single gauged probe. Merge
  gauges on the basis of a common calibration and correct the mixed slot
  too (`Projects.vibrato`). Improve for mixed as for single; simpler
  because mixed is off characteristic.
* Setup for interference (`Hall`) and its internal data (`Deck`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open ER TrivSqZeroExt Diff Filter Topology Weak
open scoped Accelerate Quick

variable {K : Scale}

variable {S : Set ST} {m : GPair (A K S)} {φ : ScalF}
  {k t : V4 (A K S)} {E F : A K S}

/-! ## Changing a gauge -/

lemma pure_slots {R : Type} [CommRing R] [Split R] {x : Jet R} :
    pr x = 0 ↔ pr (jb x) = 0 ∧ (∀ c, pr (js c x) = 0) ∧ pr (jc x) = 0 := by
  simp only [← jb_pr, ← js_pr, ← jc_pr]
  constructor
  · intro h; simp [h]
  · exact fun ⟨a, b, c⟩ => jet_ext a (fun i => by rw [b, map_zero]) c

local notation "dj" => d.onJets

variable {M : GPair (J K S)} {w : M4 (J K S)} {n : V4 (J K S)}

/-- Dark metric in a gauge. -/
def strum (M : GPair (J K S)) (w : M4 (J K S)) (n : V4 (J K S)) : M4 (J K S) :=
  w + (dj).lie n M.g

lemma strum_add (n' : V4 (J K S)) : strum M w (n + n') = strum M w n + (dj).lie n' M.g := by
  rw [strum, strum, lie_add, ← add_assoc]

lemma Hom.jet {ι R T : Type} [CommRing R] [CommRing T]
    {D : Diff ι R} {P : Diff ι T} {f} (h : Hom D P f) :
    Hom D.onJets P.onJets (jmap f) :=
  fun _ _ => ext (ext (h ..) (h ..)) (ext (h ..) (h ..))

lemma Hom.strum_eq {T : Type} [CommRing T] [Algebra ℚ T] {D : Diff i4 T} {f}
    (h : Hom (D := (dj : Diff i4 (J K S))) (P := D) f)
    (M : GPair (J K S)) (w n) :
    mmap f (strum M w n) = mmap f w + D.lie (vmap f n) (M.map f).g := by
  change _ = _ + D.lie _ (mmap f _)
  rw [← h.lie]
  exact funext fun _ => funext fun _ => map_add f _ _

lemma strum_res {T} (r : T ⊆ S) :
    let j := jmap (res (K := K) r)
    mmap j (strum M w n) = strum (M.map j) (mmap j w) (vmap j n) := by
  have h : Hom d d (res (K := K) r) := fun _ _ => res_d ..
  exact h.jet.strum_eq M w n

lemma strum_base :
    mmap jb (strum M w n) = mmap jb w + d.lie (vmap jb n) (M.map jb).g :=
  (hom_jb d).strum_eq ..

lemma strum_congr {n' : V4 (J K S)} (hb : vmap jb n = vmap jb n') {c}
    (hs : vmap (js c) n = vmap (js c) n') :
    mmap (js c) (strum M w n) = mmap (js c) (strum M w n') := by
  have e : vmap (jslice c) n = vmap (jslice c) n' :=
    funext fun i => ext (congrFun hb i) (congrFun hs i)
  have g : mmap (jslice c) (strum M w n) = mmap (jslice c) (strum M w n') := by
    rw [(hom_jslice d c).strum_eq, (hom_jslice d c).strum_eq, e]
  exact congrArg (mmap snd) g

lemma strum_single_add (c) (n' : V4 (J K S)) (h : ∀ i, jb (n' i) = 0) :
    mmap (js c) (strum M w (n + n')) =
      mmap (js c) (strum M w n) + d.lie (vmap (js c) n') (M.map jb).g := by
  have e := lie_snd d (v := vmap (jslice c) n') h (mmap (jslice c) M.g)
  rw [← (hom_jslice d c).lie] at e
  rw [strum_add]
  refine Eq.trans ?_ (congrArg (mmap (js c) (strum M w n) + ·) e)
  exact funext fun _ => funext fun _ => map_add (js c) _ _

variable {l : Step K} {u : Dark} {v : ℋ (Cube Dark)} {P : Set Z}

namespace Projects

variable (b : Projects u l v M w)
include b

lemma unique {M' w'} (b' : Projects u l v M' w') : M = M' ∧ w = w' :=
  ⟨GPair.ext (funext fun i => funext fun j => (b.g i j).unique (b'.g i j)),
    funext fun i => funext fun j => (b.field i j).unique (b'.field i j)⟩

lemma sol_strum (n) : Sol dj M (strum M w n) := b.sol.gauge _

lemma pure_strum (pn : ∀ i, pr (n i) = 0) (i j) : pr (strum M w n i j) = 0 :=
  (map_add pr (w i j) _).trans (by
    rw [(b.field i j).null, pure_lie compat_d.onJets pn, add_zero])

lemma soft : Soft (M.map jb) :=
  ⟨fun i j => (b.base.g i j).slow, fun i j => (b.base.inv i j).slow⟩

lemma slow_strum (sn : Beat.soft.hasV (vmap jb n)) : LowM 0 (mmap jb (strum M w n)) := by
  rw [strum_base]
  exact fun i j => (b.base.field i j).slow.add (Beat.soft.lie sn b.soft.1 i j)

end Projects

lemma jair_ground (r : Above P S) (x : J K S) : Ground dj (jmap (air r) x) :=
  fun _ => ext (ext (air_ground ..) (air_ground ..)) (ext (air_ground ..) (air_ground ..))

lemma jair_pr (r : Above P S) (x : J K S) :
    jmap (air r) (pr x) = pr (jmap (air r) x) :=
  ext (ext (air_pr ..) (air_pr ..)) (ext (air_pr ..) (air_pr ..))

/-- Phase response in the same gauge. -/
def sing (r : Above P S) (s : Shell (J K P)) (y : J K P) (n : V4 (J K S)) : J K P :=
  y + s.q ⬝ᵥ vmap (jmap (air r)) n

variable {s : Shell (J K P)} {y : J K P} {r : Above P S}

lemma Tracks.scan_sing (h : Tracks u l v s (mmap (jmap (air r)) w) y)
    (b : Projects u l v M w) (n) :
    s.Scan dj (mmap (jmap (air r)) (strum M w n)) (sing r s y n) := by
  rw [(hom_air r).jet.strum_eq, h.metric b r]
  exact h.scan.gauge h.laws fun _ => jair_ground r _

lemma Tracks.linear_sing (h : Tracks u l v s (mmap (jmap (air r)) w) y)
    (ha : ∀ z ∈ P, AllLinear v z) (pn : ∀ i, pr (n i) = 0) :
    ∃ N, (∀ i, pr (N i) = 0) ∧ s.Linear dj N (sing r s y n) := by
  obtain ⟨V, p, lin⟩ := h.linear ha
  refine ⟨_, fun i => ?_, lin.gauge fun _ => jair_ground r _⟩
  rw [Pi.add_apply, map_add, p, zero_add]
  exact (jair_pr r _).symm.trans (by rw [pn, map_zero])

lemma jb_sing :
    jb (sing r s y n) = jb y + (s.map jb).q ⬝ᵥ vmap (air r) (vmap jb n) := by
  simp only [sing, Shell.map_q, dotProduct, map_add, map_sum, map_mul, vmap, jb_map]

lemma Projects.pledge (b : Projects u l v M w) {z : Z} (r : Above {z} S)
    (sig : Signal u K l.δ v z) (ha : AllLinear v z)
    (pn : ∀ i, pr (n i) = 0)
    {V : 𝒲 VecF} (tune : u.Tuned z V) {hx : z.1 ∈ S} (echo : EchoAt (-V) (vmap jb n) hx) (c) :
    ∃ q, Pledge (M.map jb) (mmap (js c) M.g)
      (mmap jb (strum M w n)) (mmap (js c) (strum M w n)) r q := by
  obtain ⟨⟨G, _, _⟩, y, h⟩ := b.tracks r (by rintro _ rfl; exact sig)
  obtain rfl : _ = G := h.metric b r
  have hz := ((echo.readout h.hears_y h.tells_q r).eq Hears.zero).mpr
    (by rintro _ rfl; exact tune.silent)
  rw [← jb_sing] at hz
  have p := hom_jslice (d : Diff _ (A K {z})) c
  obtain ⟨u', pure, lin⟩ := h.linear_sing (by rintro _ rfl; exact ha) pn
  obtain ⟨a, d, ew, eb⟩ := ((h.scan_sing b n).map p).endpoint (h.laws.map p)
    (fun _ _ => congrArg (fun x => jslice c (jmap (air r) x)) ((b.sol_strum n).sym ..))
    (fun _ _ => (jair_ground r _).map p)
    (lin.map p) hz
  have hv := fun i => (pure_slots.mp (pure i)).2.1 c
  cases c <;> exact ⟨_, hv, a, d, ew, eb⟩

/-! ## Apply the one-mode estimate -/

variable {x : ST} {V : 𝒲 VecF} {a : ℝ} {c : Bool}

/-- A probe (color c), with local phase `a • φ`. Start x, linear response
at finish. Expect to apply in a gauge with base V at x. -/
structure Pluck (u : Dark) (l : Step K) (v : ℋ (Cube Dark)) (V : 𝒲 VecF)
    (x : ST) (c : Bool) (φ : ScalF) (a : ℝ) (S : Set ST) : Prop extends Stroke u φ S where
  nonzero : a ≠ 0
  start : x ∈ S
  held : Held u φ V x
  probe (y : ST) : y ∈ S → Signal u K l.δ v (backRay φ y)
  finish : ∃ y ∈ S, x ≠ y ∧ AllLinear v (backRay φ y)
  wave (y : ST) : y ∈ S → Carries K (single l.δ v.metric c) (a • φ) y

lemma Projects.normalize (b : Projects u l v M w)
    (hc : IsCompact S) (p : Pitch φ k E F) (ht : LowV 0 t) (kt : k ⬝ᵥ t = 1)
    (c) {n : V4 (A K S)} (pn : ∀ i, pr (n i) = 0) :
    ∃ N : V4 (J K S), vmap jb N = n ∧ (∀ i, pr (N i) = 0) ∧
      LowV 0 (mv (F • mmap (js c) (strum M w N)) t) := by
  let N := vmap jin n
  have ph i : pr (N i) = 0 := by
    apply jet_ext <;> simp [N, pn]
  have hp i j : pr (js c (strum M w N i j)) = 0 :=
    (pure_slots.mp (b.pure_strum ph i j)).2.1 c
  obtain ⟨d, pd, eq⟩ := b.soft.normalize hc p ht kt hp
  let D i := Jet.of 0 (fun _ => d i) 0
  refine ⟨N + D, ?_, fun i => ?_, ?_⟩
  · funext; simp [N, D]
  · rw [Pi.add_apply, map_add, ph, zero_add]
    apply jet_ext <;> simp [D, pd]
  · rw [strum_single_add _ _ (fun _ => rfl), show vmap (js c) D = d from funext fun _ => js_of ..]
    exact eq

/-- Obtain a gauge in which the dark single is under demodulation control. -/
lemma Pluck.solo (h : Pluck u l v V x c φ a S) (b : Projects u l v M w)
    (p : Pitch (a • φ) k E F) :
    ∃ N : V4 (J K S), EchoAt V (vmap jb N) h.start ∧ (∀ i, pr (N i) = 0) ∧
      LowM 0 (F • mmap (js c) (strum M w N)) := by
  -- Choose base gauge flexibly along this particular probe:
  -- V at x, cancelling U at y, and always preserving nullness.
  obtain ⟨y, hy, ne, lin⟩ := h.finish
  obtain ⟨U, fit⟩ := (h.probe y hy).affine lin
  obtain ⟨n, pn, sn, echo, ec, pl⟩ :=
    plumb h.start hy ne b.base h.bow h.held ((h.bow y hy).fit fit) p
  obtain ⟨t, ht, kt⟩ := b.base.test p fun y hy => (h.bow y hy).scaled_ne h.nonzero
  -- Gauge chosen; now fix the single slot by normalizing.
  obtain ⟨N, rfl, pN, slice⟩ := b.normalize h.compact p (fun i => (ht i).slow) kt c pn
  refine ⟨N, echo, pN, ?_⟩
  refine Solo.slow (M := M.map (jslice c)) (w := mmap (jslice c) (strum M w N))
    ⟨p, ht, kt, h.toStroke.bowing b.base h.nonzero p, ?_, b.slow_strum sn, ?_,
     (b.single_mode c).slow p (fun y hy => .inl (h.wave y hy)), slice,
     (b.sol_strum N).map (hom_jslice d c), ?_⟩
  · exact (strum_base.symm ▸ pl)
  · exact fun i j => (pure_slots.mp (b.pure_strum pN i j)).2.1 c
  · have r : Above {backRay φ y} S := by rintro _ rfl; exact hy
    exact ⟨_, r, b.pledge (V := U) (hx := hy) r (h.probe y hy) lin pN fit ec c⟩

def Plucked (u : Dark) (l : Step K) (v : ℋ (Cube Dark)) (V : 𝒲 VecF)
    (x : ST) (c : Bool) (ψ : ScalF) : Prop :=
  ∃ φ a S, Pluck u l v V x c φ a S ∧ ψ =ᶠ[𝓝 x] a • φ

/-- The shared base gauge, as a weak spacetime germ. -/
def Echo (V : 𝒲 VecF) (n : V4 (J K {x})) : Prop :=
  ∀ i, Hears (fun y => V y i) (jb (n i))

/-- Transfer this to germs at the start. -/
lemma Plucked.start {M : GPair (J K {x})} {w k} {E F : A K {x}}
    (h : Plucked u l v V x c φ)
    (b : Projects u l v M w) (p : Pitch φ k E F) :
    ∃ n, Echo V n ∧ (∀ i, pr (n i) = 0) ∧
      LowM 0 (F • mmap (js c) (strum M w n)) := by
  obtain ⟨ψ, a, S, h, e⟩ := h
  have s : Sounded u l v S := fun y hy => ⟨_, h.probe y hy⟩
  obtain ⟨M', w', b'⟩ := s.projects
  let r : ({x} : Set ST) ⊆ S := Set.singleton_subset_iff.mpr h.start
  obtain ⟨rfl, rfl⟩ := b.unique (b'.res r)
  obtain ⟨_, _, _, p'⟩ := Pitch.get K (φ := a • ψ) (S := S)
    (eventually_nhdsSet_iff_forall.mpr fun y hy => (h.bow y hy).eik.mono fun _ e =>
      contDiffAt_const.smul e.1)
  obtain ⟨-, -, rfl⟩ := p.unique (p'.res r) (by rwa [nhdsSet_singleton])
  obtain ⟨N, echo, hN, low⟩ := h.solo b' p'
  refine ⟨vmap (jmap (res r)) N, fun i => echo i, fun i => ?_, ?_⟩
  · have e : pr (jmap (res r) (N i)) = jmap (res r) (pr (N i)) :=
      ext (ext (res_pr ..).symm (res_pr ..).symm) (ext (res_pr ..).symm (res_pr ..).symm)
    exact e.trans (by rw [hN, map_zero])
  · rw [← strum_res]
    intro i j
    simpa using (low i j).res r

/-! ## Two modes -/

variable {Ψ : Bool → ScalF}

/-- A pair of phases, with choices of carriers over the set in question. -/
structure Voices (K : Scale) (S : Set ST) (Ψ : Bool → ScalF) where
  k : Bool → V4 (A K S)
  e : Bool → A K S
  f : Bool → A K S
  pitch c : Pitch (Ψ c) (k c) (e c) (f c)

namespace Voices

lemma get (K : Scale) (h : ∀ c, ∀ᶠ x in 𝓝ˢ S, CAt ⊤ (Ψ c) x) :
    Nonempty (Voices K S Ψ) := by
  choose k e f p using fun c => Pitch.get K (h c)
  exact ⟨k, e, f, p⟩

variable (a : Voices K S Ψ)

def res {T} (r : T ⊆ S) : Voices K T Ψ :=
  ⟨_, _, _, fun c => (a.pitch c).res r⟩

def k₂ := joint a.k
def e₂ := a.e false * a.e true
def f₂ := a.f false * a.f true

lemma pitch₂ : Pitch (joint Ψ) a.k₂ a.e₂ a.f₂ :=
  (a.pitch _).add (a.pitch _)

/-- Slowly varying after demodulation by the two carriers. -/
def SlowBeat (w : M4 (J K S)) : Prop :=
  soft.jets.hasM (mmap (tune a.f) w)

variable {a}

variable (base : LowM 0 (mmap jb w)) (single : ∀ c, LowM 0 (a.f c • mmap (js c) w))
include base single

lemma SlowBeat.intro (mixed : LowM 0 (a.f₂ • mmap jc w)) : a.SlowBeat w := by
  intro i j
  simp only [RLink.jets_iff, mmap, jb_tune, js_tune, jc_tune]
  exact ⟨base i j, fun c => single c i j, mixed i j⟩

/-- Mixed normal-slice demodulation. -/
lemma mixed (hc : IsCompact S)
    (s : Soft (M.map jb)) (wave : a.SlowBeat M.g)
    (sol : Sol dj M w) (pw : ∀ i j, pr (w i j) = 0)
    (ht : LowV 0 t) (kt : a.k₂ ⬝ᵥ t = 1)
    (slice : LowV 0 (mv (a.f₂ • mmap jc w) t))
    (nn : soft.HasInv (bil (M.map jb).u a.k₂ a.k₂)) :
    a.SlowBeat w := by
  obtain ⟨N, hm⟩ := soft_cover.jets.metric (m := M.map (tune a.f))
    wave (soft.jets_metric_u wave s.2)
  let l := fun c => vmap gr (a.k c)
  have hk c : crest.vec (a.k c) (l c) := fun i => ((a.pitch c).freq i).slow.lead
  have ge : crest.mat (M.map jb).u (N.map jb).u := fun i j => (crest.jets_iff.mp (hm.2 i j)).1
  have gk : crest.vec a.k₂ (joint l) := fun _ => crest.add (hk ..) (hk ..)
  have gtn : crest.vec t (vmap gr t) := fun _ => (ht _).lead
  let p := crest.toPlane (fun _ => d_powK ..) lead_h hk (fun c => (a.pitch c).fall)
  have hpm : p.metric M N := hm
  -- The metrics themselves are slow after demodulation. p passes
  -- differentials scaled by ℏ into plane-wave differentials.
  refine SlowBeat.intro base single (lower_order (fun n => LowM n (a.f₂ • mmap jc w))
    (pure_highM (by simp [← jc_pr, pw]) hc) ?_)
  intro n hn high
  let B := (powK (-n) : A K S) • a.f₂ • mmap jc w
  let b := mmap gr B
  have hb : crest.mat B b := fun i j => (high i j).normalize.lead
  have hz : Low lo (powK (-n) : A K S) := (low_powK _).inc (neg_le.mp hn)
  have hn : LowV lo (mv B t) := by unfold B; rw [smul_mv]; exact slice.times hz
  have norm : mv b (vmap gr t) = 0 :=
    funext fun i => crest.uniq (crest.mv hb gtn i) (hn i).lead_zero
  -- In passing the scaled dark field, only the mixed slot survives.
  have gx : p.mat ((jin (powK (-n)) : J K S) • w) (mmap pop b) := by
    intro i j
    apply crest.jets_iff.mpr
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, tune_jin, jb_jin, jb_tune, mmap,
      jb_pop, js_mul, js_jin, js_tune, js_pop, jc_mul, jc_jin, jc_tune, jc_pop, zero_mul, add_zero]
    exact ⟨((base.times hz) i j).lead_zero, fun c => (((single c).times hz) i j).lead_zero, hb i j⟩
  have gp := p.sol hpm gx ((sol.smul (const_jin (fun _ => d_powK ..))).shrink _)
  have z := of_nonnull (crest.eq kt (crest.dot gk gtn) crest.one)
    (soft_cover.unit (crest.bil ge gk gk) nn) norm gp.pop_plane
  rw [z] at hb
  exact fun _ _ => lowered (hb ..)

end Voices

lemma Soft.test (s : Soft m) (hk : soft.hasV k)
    (nn : soft.HasInv (bil m.u k k)) :
    ∃ t, LowV 0 t ∧ k ⬝ᵥ t = 1 := by
  obtain ⟨a, e, ha⟩ := nn
  have : LowV 0 (m.sharp k) := soft.mv s.2 hk
  refine ⟨_, this.times ha, ?_⟩
  rw [dotProduct_smul, smul_eq_mul, mul_comm, ← e]
  congr 1
  simp only [dotProduct, GPair.sharp, mv, bil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section

variable {a : Voices K {x} Ψ} {M : GPair (J K {x})} {w : M4 (J K {x})}

/-- Joint demodulation estimate. -/
theorem Projects.vibrato (b : Projects u l v M w) (wave : a.SlowBeat M.g)
    (nn : Beat.soft.HasInv (bil (M.map jb).u a.k₂ a.k₂))
    (h : ∀ c, Plucked u l v V x c (Ψ c)) :
    ∃ n, Echo V n ∧ (∀ i, pr (n i) = 0) ∧ a.SlowBeat (strum M w n) := by
  choose g echo pure single using fun c => (h c).start b (a.pitch c)
  -- Merge the two gauges. Echo fixes the common base slot.
  let G (d : V4 (A K {x})) (i : i4) :=
    Jet.of (jb (g false i)) (fun c => js c (g c i)) (d i)
  have clean d (pd : ∀ i, pr (d i) = 0) i : pr (G d i) = 0 :=
    pure_slots.mpr ⟨(pure_slots.mp (pure false i)).1, fun c => by
      unfold G; rw [js_of]; exact (pure_slots.mp (pure c i)).2.1 c, pd i⟩
  -- Mixed slot still free. Use it to normalize mixed.
  obtain ⟨t, ht, kt⟩ := b.soft.test (fun _ => (a.pitch₂.freq _).slow) nn
  have pm i j : pr (jc (strum M w (G 0) i j)) = 0 :=
    (pure_slots.mp (b.pure_strum (clean _ (by simp)) i j)).2.2
  obtain ⟨d, pd, eq⟩ := b.soft.normalize isCompact_singleton a.pitch₂ ht kt pm
  have hv : Echo V (G d) := echo false
  refine ⟨G d, hv, clean d pd,
    Voices.mixed (b.slow_strum (fun i => (hv i).slow)) (fun c => ?_)
      isCompact_singleton b.soft wave (b.sol_strum _) (b.pure_strum (clean d pd)) ht kt ?_ nn⟩
  · rw [strum_congr (funext fun i => (hv i).unique (echo c i))
      (funext fun _ => js_of ..)]
    exact single c
  · have e : G d = G 0 + vmap pop d := by funext; apply jet_ext <;> simp [G]
    have ch : mmap jc (strum M w (G d)) =
        mmap jc (strum M w (G 0)) + Beat.d.lie d (M.map jb).g := by
      rw [e, strum_add, lie_pop]
      funext; simp
    rwa [ch]

end

/-! ## Setting up for interference -/

/-- Metric probe data active around the heard segment. -/
def Playing (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark)) (Ψ : Bool → ScalF) (x : ST) : Prop :=
  CarriesPair K δ v.metric Ψ x ∨ Quiet K δ v.metric x

lemma Projects.slowBeat (b : Projects u l v M w) (A : Voices K S Ψ)
    (h : ∀ x ∈ S, Playing K l.δ v Ψ x) : A.SlowBeat M.g :=
  .intro b.soft.1
    (fun c => (b.single_mode c).slow (A.pitch c)
      (fun x hx => (h x hx).imp (fun r => r.1 c) (fun r => r.mono fun _ g => g.1 c)))
    (b.mixed_mode.slow A.pitch₂
      (fun x hx => (h x hx).imp (fun r => r.2) (fun r => r.mono fun _ g => g.2)))

lemma extend_jet {b : J K {x}} (h : pr b = 0) (hx : x ∈ S)
    {U : Set ST} (hu : U ∈ 𝓝 x) :
    ∃ a : J K S, jmap (here hx) a = b ∧ pr a = 0 ∧
      ∀ y (hy : y ∈ S), y ∉ U → jmap (here hy) a = 0 := by
  have ext (z : A K {x}) (e : pr z = 0) :
      ∃ b, here hx b = z ∧ Localized U b ∧ pr b = 0 := by
    obtain ⟨_, l⟩ := moderate isCompact_singleton (a := z) (by rw [e]; exact .zero)
    obtain ⟨b, r, s, p, _⟩ := l.extend_wk e hx hu
    exact ⟨b, r, s, p⟩
  obtain ⟨p, s, t⟩ := pure_slots.mp h
  obtain ⟨b₀, e₀, l₀, h₀⟩ := ext _ p
  choose b₁ e₁ l₁ h₁ using fun c => ext _ (s c)
  obtain ⟨b₂, e₂, l₂, h₂⟩ := ext _ t
  refine ⟨Jet.of b₀ b₁ b₂, ?_, ?_, fun y hy n => ?_⟩
  · apply jet_ext <;> simp [here, e₀, e₁, e₂]
  · apply jet_ext <;> simp [h₀, h₁, h₂]
  · apply jet_ext <;> simp [l₀ y hy n, l₂ y hy n, fun c => l₁ c y hy n]

def volumeKey (u : Dark) (Ψ : Bool → ScalF) (x : ST) :=
  bil (phys u.g x).inv (grad4 (joint Ψ) x) (grad4 (joint Ψ) x)

lemma Projects.key (b : Projects u l v M w) (a : Voices K S Ψ) :
    Tells (volumeKey u Ψ) (bil (M.map jb).u a.k₂ a.k₂) :=
  Tells.sum fun i => Tells.sum fun j =>
    ((b.base.inv i j).mul (a.pitch₂.freq i)).mul (a.pitch₂.freq j)

/-- Signal of interaction, computed from the two single amplitudes. -/
def chime (u : Dark) (Ψ : Bool → ScalF) (z : Z) (b : Bool → M4 ℂ) :=
  gleam (mmap Complex.ofReal (phys u.g z.1).inv)
    (vmap Complex.ofReal (tangent u.g z))
    (fun c => vmap Complex.ofReal (grad4 (Ψ c) z.1)) b

/-- Nonvanishing signal on the leading amplitudes. -/
def Resounds (u : Dark) (l : Step K) (v : ℋ (Cube Dark)) (Ψ : Bool → ScalF)
    (z : Z) : Prop :=
  ∀ {M : GPair (J K {z.1})} {w}, Projects u l v M w →
    ∀ a : Voices K {z.1} Ψ,
    ∃ b, chime u Ψ z b ≠ 0 ∧
      ∀ c i j, Seeds z.1 (b c i j) (a.f c * js c (M.g i j))

abbrev floorOf (P : Set Z) : Set ST := Prod.fst '' P

lemma floor_above (P : Set Z) : Above P (floorOf P) :=
  fun _ h => ⟨_, h, rfl⟩

/-- Inputs for the interference argument, on a set of phase points
(the listening arc), with a chosen point (the event). -/
structure Hall (u : Dark) (l : Step K) (v : ℋ (Cube Dark))
    (V : 𝒲 VecF) (Ψ : Bool → ScalF) (z : Z) (P : Set Z) : Prop where
  event : z ∈ P
  valid : ∀ y ∈ P, u.Valid y
  signals : ∀ y ∈ P, Signal u K l.δ v y
  play : ∀ x ∈ floorOf P, Playing K l.δ v Ψ x
  pluck : ∀ c, Plucked u l v V z.1 c (Ψ c)
  reg c : ∀ᶠ x in 𝓝ˢ (floorOf P), CAt ⊤ (Ψ c) x
  detuned : ∀ c y, y ∈ P → vibrance u (Ψ c) y ≠ 0
  key : volumeKey u Ψ z.1 ≠ 0
  resounds : Resounds u l v Ψ z

variable {z : Z}

lemma Hall.start (h : Hall u l v V Ψ z P) : z.1 ∈ floorOf P :=
  floor_above P h.event

lemma Hall.spot (h : Hall u l v V Ψ z P) : {z.1} ⊆ floorOf P :=
  Set.singleton_subset_iff.mpr h.start

/-- Working data over a Hall. -/
structure Deck (h : Hall u l v V Ψ z P) (U : Set ST) where
  voices : Voices K (floorOf P) Ψ
  metr : GPair (J K (floorOf P))
  field : M4 (J K (floorOf P))
  projects : Projects u l v metr field
  shell : Shell (J K P)
  song : J K P
  tracks : Tracks u l v shell (mmap (jmap (air (floor_above P))) field) song
  g : V4 (J K (floorOf P))
  echo : EchoAt V (vmap jb g) h.start
  pure i : pr (g i) = 0
  cut : ∀ y (hy : y ∈ floorOf P), y ∉ U → ∀ i, jmap (here hy) (g i) = 0
  control : (voices.res h.spot).SlowBeat (mmap (jmap (here h.start)) (strum metr field g))

lemma Hall.deck (h : Hall u l v V Ψ z P) {U} (hu : U ∈ 𝓝 z.1) :
    Nonempty (Deck h U) := by
  obtain ⟨a⟩ := Voices.get K h.reg
  have s : Sounded u l v (floorOf P) := by
    rintro _ ⟨_, m, rfl⟩; exact ⟨_, h.signals _ m⟩
  obtain ⟨_, _, b⟩ := s.projects
  obtain ⟨_, _, t⟩ := b.tracks _ h.signals
  -- Gauge at event
  let A := a.res h.spot
  have bx := b.res h.spot
  obtain ⟨_, hi, e⟩ := (bx.key A).inv (by rintro _ rfl; exact h.key)
  have w := bx.slowBeat A (by rintro _ rfl; exact h.play _ h.start)
  obtain ⟨n, hv, pn, q⟩ := bx.vibrato w ⟨_, e, hi.slow⟩ h.pluck
  -- Extend with small support.
  choose N en p cut using fun i => extend_jet (pn i) h.start hu
  refine ⟨a, _, _, b, _, _, t, N, fun i => ?_, p, fun y hy e i => cut i y hy e, ?_⟩
  · change Hears _ (jb (jmap (here h.start) (N i)))
    rw [en]
    exact hv _
  · rw [strum_res, show vmap _ N = n from funext en]
    exact q

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
