module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic

/-!
# A pen at one instant

In ADS bchirp the design specifies many waves jointly. Here are
some data for running the pen that writes this packet, and for
distributing the waves in a series expansion. See bchirp *The phases
of a single family*; also the discussion of modulation, power, and
sterility of certain degrees.

* `Snap` puts together the pen hardware and the geometry.
* `Nib`: index of a wave; calculation of degrees via its stamps, also
  given the appointment of stamps in an overall grading.
* `Glyph`: data for the seed of a wave at a point, including where to
  pick up a program factor. These fields are useful to expose the
  dependence of the emissions on the programs.
* We use an exponential series in place of a Blaschke factor for the
  modulation.
* We allow decorations of a wave's writes, e.g. a phase rotation, with
  an eye to proving vanishing at certain degrees.

No choices of clocks, accounting rules, or solver are needed here. Some
rendering predicates are at the end of the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-- Hardware and geometry for a pen. -/
structure Snap (s : Staff) (A : Type) where
  mill : Mill s A
  stave : Stave A
  nom : (Fin 4 → A) → Matrix (Fin 4) (Fin 4) A
  glass : Glass A

/-- An index for a wave emission. -/
structure Nib (s : Staff) where
  lane : s.Lane
  wing : Bool
  i : Fin 24
  neg : Bool
  deriving DecidableEq, Fintype

variable {s : Staff}

namespace Nib

variable (n : Nib s)

def solo : Bool := s.solo n.lane
def batch : Bool × Fin s.size := s.batch n.lane

def leaf : Coin s.size := Coin.leaf n.batch n.i n.neg
def marker (t : Bool) : Coin s.size := Coin.marker n.batch t

/-- Active nibs are those using species within the allocation. -/
def Active : Prop := s.Active n.lane n.i

/-- Allowed marker multiplicities for this wave.
A solo can have zero or one drive, with the same sign as the wave;
in a muted lane we need a drive. For a transaction we can have
arbitrary multiplicities for species zero. -/
def Takes (j : Bool → ℕ) : Prop :=
  n.Active ∧
    (n.i ≠ 0 → j = 0) ∧
    (n.solo = true → j = MI.basis n.neg ∨ (j = 0 ∧ s.muted n.lane = false))

variable {σ : Type} (stamp : Coin s.size → σ)

/-- Degree for these marker multiplicities. -/
def degree (j : Bool → ℕ) : MI σ :=
  MI.basis (stamp n.leaf) + ∑ t, j t • MI.basis (stamp (n.marker t))

/-- Reading off multiplicities. -/
def counts (d : MI σ) (t : Bool) : ℕ :=
  d (stamp (n.marker t))

/-- Is the nib on at this degree? -/
def On (d : MI σ) : Prop :=
  n.degree stamp (n.counts stamp d) = d ∧ n.Takes (n.counts stamp d)

theorem leaf_ne (t : Bool) : n.leaf ≠ n.marker t := by
  unfold leaf marker
  rcases n.batch with ⟨_ | _, _⟩ <;> intro h <;> cases h

theorem marker_injective : Function.Injective n.marker := by
  unfold marker
  rcases n.batch with ⟨_ | _, _⟩ <;> intro _ _ h <;> cases h <;> rfl

theorem basis_le_degree (j : Bool → ℕ) :
    MI.basis (stamp n.leaf) ≤ n.degree stamp j :=
  fun _ => Nat.le_add_right ..

theorem not_on_zero : ¬ n.On stamp 0 :=
  fun h => MI.basis_ne_zero _ <| funext fun t => Nat.eq_zero_of_le_zero
    ((h.1 ▸ n.basis_le_degree stamp (n.counts stamp 0) : MI.basis (stamp n.leaf) ≤ 0) t)

variable {stamp}

theorem counts_degree (hs : Function.Injective stamp) (j : Bool → ℕ) :
    n.counts stamp (n.degree stamp j) = j := by
  funext t
  unfold counts degree
  rw [Pi.add_apply, MI.basis_ne (hs.ne (n.leaf_ne t).symm), zero_add,
    Finset.sum_apply, Finset.sum_eq_single t]
  · rw [Pi.smul_apply, MI.basis_self, smul_eq_mul, mul_one]
  · intro u _ hu
    rw [Pi.smul_apply, MI.basis_ne (hs.ne (n.marker_injective.ne hu.symm)), smul_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem on_degree_iff (hs : Function.Injective stamp) (j : Bool → ℕ) :
    n.On stamp (n.degree stamp j) ↔ n.Takes j := by
  rw [On, counts_degree _ hs]
  exact and_iff_right rfl

theorem on_iff (hs : Function.Injective stamp) (d : MI σ) :
    n.On stamp d ↔ ∃ j, n.Takes j ∧ n.degree stamp j = d :=
  ⟨fun h => ⟨_, h.2, h.1⟩, by rintro ⟨j, hj, rfl⟩; exact (n.on_degree_iff hs j).2 hj⟩

variable (stamp)

theorem degree_weight [Finite σ] {R : Type} [AddCommMonoid R] (w : σ → R) (j : Bool → ℕ) :
    MI.weight w (n.degree stamp j) =
      w (stamp n.leaf) + ∑ t, j t • w (stamp (n.marker t)) := by
  let p : MI σ →+ R := ⟨⟨_, MI.weight_zero w⟩, MI.weight_add w⟩
  rw [degree, MI.weight_add, MI.weight_basis]
  change _ + p _ = _
  simp only [map_sum, map_nsmul]
  simp [p]

theorem degree_size [Finite σ] (j : Bool → ℕ) :
    MI.size (n.degree stamp j) = 1 + MI.size j := by
  have hb : MI.letters Bool = Finset.univ := by ext; simp
  have e := n.degree_weight stamp (fun _ => (1:ℕ)) j
  simp only [MI.weight_const, smul_eq_mul, mul_one] at e
  rw [e, MI.size, hb]

end Nib

/-! ## Glyphs and writing -/

variable [Zoom]

/-- Decorations.

* A rotation of the extra slot angle, per transaction batch.
* A hard character, specified as a linear phase on labels.
* More subtly, we can twist a transaction by a label character using
  a trial program. This character measures the species-0 count
  relative to a chosen species (and can be nonunitary).
-/
structure Fog (s : Staff) where
  ψ : Fin s.size → K
  γ : Bool × Fin s.size → Fin 23 → K
  miss : Fin s.size → Fin 24
  trial : Ink K KC

instance : Zero (Fog s) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Glyph for a wave at a point. Includes hard clock.
`leg` in radians (including chirp frequency); `psi` in turns. -/
structure Glyph where
  base : KM
  take : K × K4
  leg : K
  flare : K
  psi : K

/-- Sign as integer. Index `false` means positive. -/
def sign : Bool → ℤ
  | false => 1
  | true => -1

/-- Label for the wave. -/
def Nib.label (n : Nib s) : Label := Label.single n.i (sign n.neg)

/-- Angle after rotation. -/
def Fog.angle (f : Fog s) (l : s.Lane) (psi : K) : K :=
  psi + f.ψ (s.batch l).2

/-- Rotation factor from the hard character. -/
def Fog.char (f : Fog s) (l : s.Lane) (h : Label) : KC :=
  KC.wave (∑ i, f.γ (s.batch l) i * (h i : K))

/-- Power for the trial part of the character. -/
def Fog.power (f : Fog s) (l : s.Lane) (h : Label) : ℤ :=
  h.canon 0 - h.canon (f.miss (s.batch l).2)

namespace Glyph

variable (g : Glyph)
variable (f : Fog s)

/-- Transaction mark: ink factor with the Legendre and extra-angle
factor, signed. -/
def mark (l : s.Lane) (e : Bool) (p : Ink K KC) (t : Bool) : KC :=
  ((sign t : KC) * KC.phase ((sign t : K) * g.leg) *
    KC.wave ((-(sign t : K)) * f.angle l g.psi) * g.flare) * p l e t g.take

/-- Trial factor. -/
def trial (l : s.Lane) (e : Bool) : KC :=
  1 + ∑ t, g.mark f l e f.trial t

/-- Character factor. -/
def twist (l : s.Lane) (e : Bool) (h : Label) : KC :=
  f.char l h *
    if s.solo l then 1 else g.trial f l e ^ f.power l h

variable (n : Nib s)

/-- Baseline multiplier for writing. -/
def dial (d : Drum KC) : KC :=
  d n.lane n.wing n.i n.neg * g.twist f n.lane n.wing n.label *
    if !n.solo && n.i == 0 then
      KC.wave ((sign n.neg : K) * f.angle n.lane g.psi)
    else 1

/-- Program factor for this sign of wave.
Used only at positive multiplicities allowed by `Nib.Takes`. -/
def spot (p : Ink K KC) (t : Bool) : KC :=
  if n.solo then
    g.flare * p n.lane n.wing t g.take
  else
    (sign n.neg : KC) * g.mark f n.lane n.wing p t

/-- Modulation series coefficient within allowed multiplicities.
This formula works also for solos since the multiplicities for them
are only 0 and 1. -/
def extra (p : Ink K KC) (j : Bool → ℕ) : KC :=
  ∏ t, g.spot f n p t ^ j t / ((j t).factorial : KC)

/-- Write at the given multiplicities. Only used if the nib
takes those multiplicities. -/
def write (d : Drum KC) (p : Ink K KC) (j : Bool → ℕ) : KM :=
  (g.dial f n d * g.extra f n p j) • g.base

end Glyph

open Classical in
/-- Allowed marker multiplicities up to degree `k`. -/
def Nib.jobs (n : Nib s) (k : ℕ) : Finset (Bool → ℕ) :=
  { j ∈ MI.cap k | 1 + MI.size j ≤ k ∧ n.Takes j }

omit [Zoom] in
theorem Nib.mem_jobs {n : Nib s} {j : Bool → ℕ} {k : ℕ} :
    j ∈ n.jobs k ↔ 1 + MI.size j ≤ k ∧ n.Takes j := by
  classical
  rw [jobs, Finset.mem_filter, MI.mem_cap]
  exact ⟨And.right, fun h => ⟨le_trans (Nat.le_add_left ..) h.1, h⟩⟩

/-- Waveform sum at a point depends on the set of glyphs there. -/
abbrev Page (s : Staff) := Nib s → Glyph

namespace Page
variable (a : Page s) (f : Fog s) (d : Drum KC) (p : Ink K KC)

/-- Sum of writes through degree k. -/
def play (k : ℕ) : KM :=
  ∑ n : Nib s, ∑ j ∈ n.jobs k, (a n).write f n d p j

variable {σ : Type} (stamp : Coin s.size → σ)

open Classical in
/-- Emission at a given degree. Assumes an injective stamping. -/
def emit (m : MI σ) : KM :=
  ∑ n : Nib s, if n.On stamp m then
    (a n).write f n d p (n.counts stamp m)
  else 0

theorem emit_zero : a.emit f d p stamp 0 = 0 := by simp [emit, Nib.not_on_zero]

variable {stamp}

/-- Evaluating emissions through degree `k` recovers playback,
independent of where the stamps are in the larger alphabet. -/
theorem sum_emit [Finite σ] (hs : Function.Injective stamp) (k : ℕ) :
    ∑ m ∈ MI.cap k, a.emit f d p stamp m = a.play f d p k := by
  classical
  unfold emit play
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (n.counts stamp) (n.degree stamp) ?_ ?_ ?_ ?_ (fun m _ => rfl)
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨h, he⟩
    apply Nib.mem_jobs.mpr
    refine ⟨?_, he.2⟩
    rwa [← n.degree_size stamp, he.1, ← MI.mem_cap]
  · intro j hj
    rcases Nib.mem_jobs.mp hj with ⟨h, ht⟩
    rw [Finset.mem_filter, MI.mem_cap, n.degree_size, n.on_degree_iff hs]
    exact ⟨h, ht⟩
  · intro m hm; exact (Finset.mem_filter.mp hm).2.1
  · intro j _; exact n.counts_degree hs j

end Page

/-- Working area for a pen. -/
def Snap.area (p : Snap s K) : Set K4 :=
  { x | (∃ e, Stave.Bright ((p.stave.wing e).chart.pad x)) ∨
    Stave.Bright (p.stave.sail.flag x) }

/-! ## Rendering predicates for data -/

structure Glass.Renders (g : Glass K) (r : Hy (Glass ℝ)) : Prop where
  χH : Models g.χH r.χH
  χT : Models g.χT r.χT
  ih (e) : Models (g.ih e) (r.ih e)
  it : Models g.it r.it

structure Dials.Renders (p : Dials K) (r : Hy (Dials ℝ)) : Prop where
  ζ : Reads p.ζ r.ζ
  B : Reads p.B r.B
  τ : Reads p.τ r.τ
  ψ : Reads p.ψ r.ψ
  off : Reads p.off r.off
  slot : Reads p.slot r.slot
  hc : Reads p.hc r.hc
  q : Reads p.q r.q
  n : Reads p.n r.n
  α : Reads p.α r.α
  clip : Reads p.clip r.clip

structure Paint.Renders (p : Paint K) (r : Hy (Paint ℝ)) : Prop where
  t : Reads p.t r.t
  wt : Reads p.wt r.wt
  solve : Reads p.solve r.solve
  D : Reads p.D r.D
  optic : Reads p.optic r.optic
  pol : Ev (p.pol = r.pol)

structure Mill.Renders (p : Mill s K) (r : Hy (Mill s ℝ)) : Prop where
  dials : p.toDials.Renders r.toDials
  paint (l) : (p.paint l).Renders (r.paint l)
  tests : Ev (p.tests = r.tests)

structure Snap.Renders (p : Snap s K) (r : Hy (Snap s ℝ)) : Prop where
  mill : p.mill.Renders r.mill
  stave : p.stave.Renders r.stave
  nom : Models p.nom r.nom
  glass : p.glass.Renders r.glass

def Ink.Renders (p : Ink K KC) (r : Hy (Ink ℝ ℂ)) : Prop :=
  ∀ l e t, Models (p l e t) (r l e t)

def Drum.Renders (d : Drum KC) (r : Hy (Drum ℂ)) : Prop :=
  ∀ l e i t, Reads (d l e i t) (r l e i t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
