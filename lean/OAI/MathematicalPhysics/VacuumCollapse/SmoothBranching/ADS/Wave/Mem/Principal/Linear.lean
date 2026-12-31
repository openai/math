module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Tray

/-!
# Leading linear chamber problem

Reflecting proof; ADS §hcell. Inversion for `Camp.score`. This file
gives the conclusions used to build the membrane proofs, including
the passage from the nondegeneracy conditions to `Seat.Head`.

* `Tray.Answer`: solving on carrier data (no soft harmonics).
* `Flash`: bounds specialized to ordinary chambers.
* `Moon`: comparison to a reference transverse solution, for probe
  estimates.
* `LinearTheory`: inversion contract.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable {T : Troupe}

namespace Tray

/-- Solving on a tray. We use a weak class for uniqueness; further
bandwidth and longitudinal regularity come from the data. -/
structure Answer (U : Tray T) (p : Camp T) (lock : Bool) (y z : Vars) : Prop where
  room : U.Room 1 z
  eq : U.mark p lock z = y

def answer (U : Tray T) (p : Camp T) (lock : Bool) (y : Vars) :=
  Classical.epsilon (U.Answer p lock y)

end Tray

/-- Bandwidth, symmetries, carrier support of input or output. -/
structure Page (d : Dress) (T : Troupe) (y : Vars) : Prop extends T.all.Twist y where
  band (i) : Reel.BandOK y i (Camp.beam d.M) (d.band (tag i))

namespace Camp

/-- Inversion conditions. -/
structure Licensed (p : Camp T) (s : Seat) (M : Meter) : Prop extends p.Accord s M where
  green : ∃ g, p.RegularStatic g

/-- Hypotheses to obtain a `Seat.HeadArc`. -/
structure Tour (p : K → Camp T) (s : K → Seat) (M : Meter) : Prop where
  license : ∀ t ∈ delta, (p t).Licensed (s t) M
  picture {a : K} : Price 0 a → Picture (fun t => p (a*t)) M 0
  fixed : ∀ t ∈ delta, (s t).marks = (s 0).marks
  base : Arc fun t => (s t).base
  times : Arc fun t => (s t).τ
  w : Arc fun t => (s t).w
  field (ψ) {z} : Price (M.r - 4 * M.m M.r) z → Arc fun t => (s t).W (lon 1 ψ z)
  step : ∀ t ∈ delta, Price (M.a * c 16) ((s t).pace (s 0))

/-- New data after shifting **arguments** by a. Hence this corresponds
to turning by `-a`. -/
structure Shifted (p : Camp T) (a : K) (p' : Camp T) : Prop where
  m {i} : T.Play i → ∀ ψ, p'.m i ψ = p.m i (ψ+a)
  f {i} : T.Play i → ∀ ψ, p'.f i ψ = p.f i (ψ+a)
  u {i} : T.Play i → ∀ ψ, p'.u i ψ = p.u i (ψ+a)
  h {i} : T.Play i → ∀ ψ, p'.h i ψ = p.h i (ψ+a)
  relative {i} : T.Play i → ∀ ψ, p'.relative i ψ = p.relative i (ψ+a)
  key : p'.key = p.key

end Camp

/-- Even/odd split by the full screen reflection (the pin components
are odd). -/
structure Parity (T : Troupe) (odd : Bool) (z : Vars) : Prop where
  geo : odd = false → z.geo = 0
  scalar : odd = true → z.m = 0 ∧ z.f = 0 ∧ z.nu = 0 ∧ z.b = 0
  wave {i} : T.Play i → ∀ j ψ y,
    let b := (T.role i).parity
    z.u i j ψ (-y) = (if odd then -b else b) • z.u i j ψ y

/-- Orthogonality condition on carrier data or solution. -/
def Camp.Across (p : Camp T) (z : Vars) : Prop :=
  ∀ i, T.Play i → ∀ j ψ, kip2 (p.u i ψ) (z.u i j ψ) = 0

/-- Control on a tray of carriers, pin lanes and level in an ordinary
chamber. We allow a separate weight in the energy/detuning slot. -/
structure Flash {P R : Type} [Reps P R]
    (U : Tray T) (s : Spot P) (q : ℝ) (A B : K) (y : P → Vars) : Prop where
  m {i} : U.has i → ∀ j, Gem s A (fun x => (y x).m i j)
  f {i} : U.has i → ∀ j, Gem s A (fun x => (y x).f i j)
  u {i} : U.has i → ∀ j, Orb s q A (fun x => (y x).u i j)
  nu {i} : U.has i → Token s B (fun x => (y x).nu i)
  geo {i} : T.Pin i → ∀ k, Token s A (fun x => (y x).geo i k)
  b : Token s A (fun x => (y x).b)

abbrev tax (A : K) := A / K.logSize^2

/-! ## Comparison to a reference solution -/

def tick (b : Bool) (t : K) : Dial := ⟨(b,t)⟩

def lit (d : Dial) : Dial := tick true d.val.2

abbrev litSpot (n : ℕ) := arcSpot n (KBound.rfl (x := 1))

/-- A comparison problem, specifying a solution at the reference.
Along each arc of data we compare to reference data; the data precision
is measured here by `e`. In comparing the operators we need this
precision on only some of the coefficients (`Shade`), because
the reference solution is purely transverse. -/
structure Moon (U : Tray T) (lock : Bool) (n : ℕ) {e} (he : e ≲ₖ[haze] 1)
    (p : Dial → Camp T) (A : K) (y : Dial → Vars) (v : Vars)
    (z : K → Vars) : Prop where
  ord : T.primary = false
  shade : Shade (arcSpot n he) p
  scene : Scene (litSpot n) (fun d => p (lit d))
  pace (d) : ∃ D, (p d).Pace D
  flash : Flash U (arcSpot n he) 0 A 0 y
  m : v.m = 0
  f : v.f = 0
  reference : ∀ t ∈ delta, let d := tick false t
    U.Answer (p d) lock (y d) v
  solves : ∀ t ∈ delta, let d := tick true t
    U.Answer (p d) lock (y d) (z t)

/-- Estimate along the arc. With the energy row suppressed, mass
and frequency gain an additional ε. -/
structure Glow (U : Tray T) (n : ℕ) (e : K)
    (p : Dial → Camp T) (A : K) (v : Vars)
    (z : K → Vars) : Prop where
  m {i} : T.Live i → ∀ j ψ,
    Fog haze n (e*A*(p (tick true 0)).eps) (fun t => (z t).m i j ψ)
  f {i} : T.Live i → ∀ j ψ,
    Fog haze n (e*A*(p (tick true 0)).eps) (fun t => (z t).f i j ψ)
  u {i} : T.Live i → ∀ j ψ,
    FogCap haze n (e*A) (fun t => (z t).u i j ψ - v.u i j ψ)
  nu {i} : U.has i →
    (z 0).nu i - v.nu i ≲ₖ[haze] e*A*(p (tick true 0)).F i

/-! ## Contract -/

open Camp

/-- Principal inversion. -/
class LinearTheory : Prop where
  /-- Degenerate cases of the static hypothesis. -/
  zero_static {T : Troupe} {p : Camp T} :
    T.primary = false ∨ T.noise = false → p.RegularStatic 0

  head {T : Troupe} {p : Camp T} {s M} :
    p.Licensed s M → s.Head M T.noise

  arc {T : Troupe} {p : K → Camp T} {s M} :
    Tour p s M → Seat.HeadArc s M T.noise

  /-- Jointness; a single static Green kernel suffices for
  our use here even though we allow the meter to vary. -/
  joint {T : Troupe} {P R : Type} [Reps P R] {p : P → Camp T} {s M S} {k} :
    (∀ x ∈ S, (p x).Accord (s x) (M x)) →
    (∀ x ∈ S, (p x).RegularStatic k) →
    Seat.Joint s S →
    (∀ g : Test S, Camp.Joint (fun x => p (g.app x))) →
    Seat.HeadJoint s M S T.noise

  /-- For probe data and other carrier responses. -/
  page {T : Troupe} {p : Camp T} {s} {d : Dress} {y lock} :
    p.Licensed s d.M → T.noise = true → lock ≤ !T.primary →
    Page d T y →
    let z := s.resolvent lock y
    Page d T z ∧ T.all.Answer p lock y z

  unique {T : Troupe} {p : Camp T} {D k} {U : Tray T} {lock y z z'} :
    p.Pace D → p.RegularStatic k → lock ≤ !T.primary →
    U.Answer p lock y z → U.Answer p lock y z' → z = z'

  parity {T : Troupe} {p : Camp T} {D k} {U : Tray T} {lock y z odd} :
    p.Pace D → p.RegularStatic k → lock ≤ !T.primary →
    U.Answer p lock y z → Parity T odd y → Parity T odd z

  shift {T : Troupe} {p p' : Camp T} {U : Tray T} {a lock y z} :
    p.Standard → p'.Standard → p.Shifted a p' →
    U.Answer p lock y z → U.Answer p' lock (y.turn (-a)) (z.turn (-a))

  /-- A priori estimate on the live response. `Slide` allows
  estimating suprema or watching differences over one step in
  longitude. -/
  flash {T : Troupe} {p : Camp T} {U : Tray T} {lock y z A D q}
      {b} [Wispy b] {hb : haze ≤ b} {a : Slide b} :
    T.primary = false → p.Pace D → a.Pays D →
    Bandwidth q → (b ≠ thin → q = 0) →
    U.Answer p lock y z →
    Flash T.castOnly (a.test hb) q A (tax A) (fun _ => y) →
    Flash T.castOnly (a.test hb) q A A (fun _ => z)

  /-- Estimate for detuning, including passive colors in the tray. -/
  detune {T : Troupe} {p : Camp T} {U : Tray T} {lock y z A D i} :
    T.primary = false → p.Pace D →
    U.Answer p lock y z →
    Flash U stillSkid.spot 0 A (tax A) (fun _ => y) →
    U.has i →
    z.nu i ≲ₖ[haze] A * p.F i

  /-- Carrier solution over a parameter family, given regular
  data in angular Lipschitz estimates at some cost. Use this also
  to vary canvas beyond the regularity required for actual seats. -/
  carriers {T : Troupe} {P R : Type} [Reps P R] {p : P → Camp T}
      {U : Tray T} {y} (lock : Bool) {D : P → K} {A} :
    T.primary = false →
    Camp.Joint p → (∀ x, (p x).Pace (D x)) →
    (∀ x, U.Twist (y x)) →
    (∀ x, ∀ a : Slide haze, a.Pays (D x) →
      Flash U ((⟨haze, le_rfl, x, a⟩ : Skid P).spot) 0 A (tax A) y) →
    let z x := U.answer (p x) lock (y x)
    (∀ x, U.Answer (p x) lock (y x) (z x)) ∧
      Vars.Joint z Set.univ

  moon {T : Troupe} {U : Tray T} {lock n} {e} {he : e ≲ₖ[haze] 1} {p A y v z} :
    Moon U lock n he p A y v z →
    Glow U n e p A v z

/-! ## Venue decomposition

`Page` uses angular bandwidth up to the probe aperture. Here is also
a version using the usual venue apertures for each slot.
-/

structure Leaf (d : Dress) (T : Troupe) (z : Vars) : Prop extends T.all.Twist z where
  band (i) : Reel.BandOK z i (d.span (tag i)) (d.band (tag i))

structure Rack (d : Dress) (s : Seat) (g : Word → Sheets) : Prop where
  shot {w} : g w ≠ 0 →
    Harm w ∧ UnevenWord w ∧ s.board.Positive w ∧ s.board.Pure w
  harm (w) : Sheets.Reg (d.span (tagH w)) (d.aperture (tagH w)) 1 (g w)
  lifts (j) : LiftsOn (fun t : Word × K × Y => g t.1 j t.2.1 t.2.2) {t | IntWord t.1}

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

variable {d : Dress} {s : Seat} {p : Camp T} {z : Vars}

theorem Page.leaf (h : Page d T z) : Leaf d T z where
  toTwist := h.toTwist
  band i :=
    let b := h.band i
    let w := d.beam.trans (d.span_le (tag i))
    ⟨fun j => (b.m j).mono w, fun j => (b.f j).mono w,
      fun j => (b.u j).mono w le_rfl le_rfl⟩

def plain (z : Vars) := attach z 0

theorem plain_eq (h : z.harm = 0) : plain z = z := by
  unfold plain
  rw [← h]
  rfl

theorem Leaf.room (h : Leaf d T z) : T.all.Room d.band z where
  toTwist := h.toTwist
  pm i j := ((h.band i).m j).periodic
  pf i j := ((h.band i).f j).periodic
  lm i j := ((h.band i).m j).lifts
  lf i j := ((h.band i).f j).lifts
  lace i j :=
    let f := (h.band i).u j
    ⟨f.periodic, f.lifts, f.band⟩

theorem rack_zero : Rack d s 0 where
  shot h := (h rfl).elim
  harm _ := ⟨fun _ => .zero,fun _ _ _ => (smul_zero _).symm⟩
  lifts _ := .const _

namespace Camp.Layout

variable (a : p.Layout s)
include a

theorem assemble (h : Leaf d T (plain z)) (r : Rack d s z.harm) :
    (d.venue s).Fit z where
  mean := h.mean
  off hi := h.off (fun k => hi ((a.play _).2 k))
  geo hi := h.geo_off (fun k => hi ((a.pin _).2 k))
  shot := r.shot
  lifts := r.lifts
  harm w := by rw [Dress.pw,Dress.ew]; exact r.harm _
  m i := by rw [Dress.pc]; exact ⟨(h.band i).m,h.m i⟩
  f i := by rw [Dress.pc]; exact ⟨(h.band i).f,h.f i⟩
  u i := by
    rw [Dress.pc,Dress.ec]
    refine ⟨(h.band i).u,?_⟩
    change ∀ j ψ y, _ = s.sign i • _
    by_cases hi : T.Play i
    · rw [a.sign hi]
      exact fun j ψ => Wing.flip_iff.mp (h.u i j ψ)
    · rw [show z.u i = _ from (h.off hi).2.2.1]
      simp

theorem leaf (h : (d.venue s).Fit z) : Leaf d T (plain z) where
  toTwist := by
    refine Tray.twist_of {
      harm := rfl
      off := fun hi => h.off (fun k => hi ((a.play _).1 k))
      geo_off := fun hi => h.geo (fun k => hi ((a.pin _).1 k)) }
      (fun i _ => (h.m i).flip) (fun i _ => (h.f i).flip) ?_ (fun i _ => h.mean i)
    intro i hi j ψ
    rw [Wing.flip_iff,←a.sign hi]
    exact (h.u i).flip j ψ
  band i := by
    have m := h.m i
    have f := h.f i
    have u := h.u i
    rw [Dress.pc] at m f u
    rw [Dress.ec] at u
    exact ⟨m.ribbon, f.ribbon, u.web⟩

end Camp.Layout

theorem fit_rack (h : (d.venue s).Fit z) : Rack d s z.harm where
  shot := h.shot
  lifts := h.lifts
  harm w := by rw [← d.pw s w, ← d.ew s w]; exact h.harm w

theorem Page.fit (h : Page d T z) (a : p.Layout s) : (d.venue s).Fit z :=
  a.assemble (by rw [plain_eq h.harm]; exact h.leaf) (by rw [h.harm]; exact rack_zero)

theorem page_of_fit (h : (d.venue s).Fit z) (a : p.Layout s)
    (g : z.harm = 0) (b : ∀ i, Reel.BandOK z i (beam d.M) (d.band (tag i))) :
    Page d T z where
  toTwist := plain_eq g ▸ (a.leaf h).toTwist
  band := b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
