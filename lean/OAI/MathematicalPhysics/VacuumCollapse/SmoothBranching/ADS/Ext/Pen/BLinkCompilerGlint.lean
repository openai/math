module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerRims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkCompilerPan

/-!
# Glint of an ordinary pen

In the exterior expansion grammar, hard waves on the chirp slots
and the mask oscillation should support the calibrated kernel
operations on these two axes. Here we give the main wave property
used for this in the pen compiler.

We require an aperture decomposition (with peels) and specify how
certain moves such as ringing can inscribe new waves -- in pose
coordinates and with coefficients from a gilding. This is an interface;
it doesn't itself require the detailed wave constructions as data.

See bchirp, in particular the slotting, running kernel and dormant
waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc DSL
open Score (Cases Gr)

/-- Where to look on the pen. -/
inductive Address (s : Staff)
  | hard (e : Bool) (i : s.Lane) (h : Label)
  | mask (e : Bool)

variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}

def Nib.address (n : Nib s) : Address s := .hard n.wing n.lane n.label

namespace Address

def wing : Address s → Bool
  | hard e _ _ => e
  | mask e => e

def lane : Address s → Option s.Lane
  | hard _ i _ => some i
  | mask _ => none

def Eligible (tests : ℕ) : Address s → Prop
  | hard _ i h => h.Small tests ∧ h ≠ 0 ∧ s.Takes i h
  | mask _ => True

/-- Addresses where a chime should never use the stream. -/
def Virtual : Address s → Prop
  | hard _ _ h => ¬ h.Vertex
  | mask _ => False

variable (r : Rig t σ β ρ s)

def axis : Address s → t.Note
  | hard .. => r.seat.hard
  | mask .. => r.seat.mask

def Lit : Address s → Sheet β t.key ρ → Prop
  | hard e i _, y => ∀ b θ x, y.slice b (θ, x) ≠ 0 →
      (r.snap b).hardFoot e i x (θ r.seat.tile 0) (θ r.seat.mask 0)
  | mask e, y => ∀ b θ x, y.slice b (θ, x) ≠ 0 →
      (r.snap b).maskFoot e x (θ r.seat.tile 0)

/-- Spot at the aperture, fitting the clocks (mod integers). -/
structure Fit (I : Address s) (b : Cases β ρ) (θ : Clocks t.key) (q : Spot) : Prop where
  tile : IntK (θ r.seat.tile 0 - (r.snap b).clkT I.wing q)
  mask : IntK (θ r.seat.mask 0 - (r.snap b).clkM I.wing q)
  face : (r.snap b).GiltFace I.wing I.lane q

/-- Pull back to spots, stripping the hard representative. -/
def pull (I : Address s) (y : Sheet β t.key ρ)
    (b : Cases β ρ) (θ : Clocks t.key) (q : Spot) : KC :=
  match I with
  | hard e i h => y.slice b (θ, (r.snap b).hit e q) / (r.snap b).rep e i h q
  | mask e => y.slice b (θ, (r.snap b).hit e q)

def Only (I : Address s) (y : Sheet β t.key ρ) : Prop :=
  ∀ b, Clocks.Only (I.axis r) (y b)

/-- Wave generation criterion using a ring along each ruling.
All wave variables in this equation are pullbacks. -/
def Ripple (I : Address s) (o : Axis.Use) (B : Cases β ρ × Spot → Bell)
    (x y z : Sheet β t.key ρ) : Prop :=
  ∀ b θ q, I.Fit r b θ q →
    I.pull r z b θ q =
      chime ((r.snap b).wing I.wing) q.l o q.r (fun u => B (b, q.slide u))
        (I.pull r x b θ q) (fun u => I.pull r y b θ (q.slide u))

end Address

namespace Rig

variable (r : Rig t σ β ρ s)

/-- Criterion for an entry of a seed, using drum, veil, ink,
and a scalar ribbon. -/
def Start (n : Nib s) (j : Bool → ℕ) (p : Pigment t β ρ)
    (ribbon : Cases β ρ × Spot → KC) (z : Sheet β t.key ρ) : Prop :=
  ∀ b θ q, n.address.Fit r b θ q →
    z.slice b (θ, (r.snap b).hit n.wing q) =
      let g := (r.snap b).record n.wing n.lane q
      (g.dial (r.veil b θ) n r.drum * g.extra (r.veil b θ) n (p b θ) j) *
        ((r.snap b).baseScalar n.wing n.lane n.label (θ r.seat.hard) q * ribbon (b, q))

/-- Pure hard frequency. -/
def Note (h : Label) (y : Sheet β t.key ρ) : Prop :=
  ∀ b θ (ch : Clock (Fin 23)) x,
    Clocks.focus r.seat.hard (y.slice b) θ (ch, x) =
      waveZ h.band ch * Clocks.focus r.seat.hard (y.slice b) θ (0, x)

/-- Mask periodicity is used for both types of waves. -/
def Repeats (y : Sheet β t.key ρ) : Prop :=
  ∀ b θ, Clock.Periodic (Clocks.focus r.seat.mask (y.slice b) θ)

def maskField (y : Sheet β t.key ρ)
    (b : Cases β ρ) (θ : Clocks t.key) (cm : K) (x : K4) : KC :=
  Clocks.focus r.seat.mask (y.slice b) θ (Clock.flat cm, x)

def turn (y : Sheet β t.key ρ) : Sheet β t.key ρ :=
  fun b => Clocks.pan r.seat.mask (y b)

variable (a : Setup t σ β ρ s) (D : Set (MI σ)) (G : Gr t σ β ρ)

/-- The glint property in degree `d`. `W` describes waves assigned to
individual apertures (in this degree). -/
structure Glints (d : MI σ) (W : Address s → Sheet β t.key ρ → Prop) : Prop where
  eligible {I y} : W I y → I.Eligible a.mill.tests
  grammar {I y} : W I y → G d y
  lit {I y} : W I y → I.Lit r y
  only {I y} : W I y → I.Only r y
  repeats {I y} : W I y → r.Repeats y
  note {e i h y} : W (.hard e i h) y → r.Note h y
  hard {y} : G d y → (∀ b, Clocks.Only r.seat.hard (y b)) →
    ∃ l : List _, (∀ f ∈ l, ∃ e i h, W (.hard e i h) f) ∧ y = l.sum
  mask {y} : G d y → (∀ b, Clocks.Only r.seat.mask (y b)) →
    ∃ l : List _, (∀ f ∈ l, ∃ e, W (.mask e) f) ∧ y = l.sum
  hpeel {e i h y} : W (.hard e i h) y → ∀ b θ,
    (r.snap b).HPeel r.key e i h (θ r.seat.tile 0) (r.maskField y b θ)
  mpeel {e y} : W (.mask e) y → ∀ b θ,
    (r.snap b).MPeel r.key e (θ r.seat.tile 0) (r.maskField y b θ)
  pan {e y} : W (.mask e) y → W (.mask e) (r.turn y)
  ripple {I} : I.Eligible a.mill.tests →
    ∃ P : Gilt r.snap I.wing I.lane,
      ∀ {x y}, W I x → W I y → ∀ o B, P.Hears B →
        (I.Virtual → ∀ u, (B u).echo = 0 ∧ (B u).send = 0) →
        ∀ z, I.Lit r z → I.Only r z → I.Ripple r o B x y z → W I z
  seed {n : Nib s} {j} : n.Takes j → n.degree r.stamp j = d →
    ∃ P : Gilt r.snap n.wing (some n.lane),
      ∀ p, r.Permitted a D p → ∀ ribbon, P.Gold ribbon →
        ∀ z, n.address.Lit r z → r.Start n j p ribbon z → W n.address z

def Glint : Prop :=
  ∀ d ∈ D, ∃ W, r.Glints a D G d W

/-! ## Some helpers -/

theorem focus_turn (y b θ) :
    Clocks.focus r.seat.mask ((r.turn y).slice b) θ =
      Clock.pan (Clocks.focus r.seat.mask (y.slice b) θ) := by
  change Clocks.focus _ (Clocks.pan _ (y.slice b)) θ = _
  exact Clocks.focus_pan ..

variable {r a}

theorem Repeats.turn {y} (hy : r.Repeats y) : r.Repeats (r.turn y) := by
  intro b θ
  rw [r.focus_turn]
  exact (hy b θ).pan

theorem Heard.eligible {i d h} (hh : r.Heard i d h) (hne : h ≠ 0) {tests : ℕ}
    (ht : leaves r.stamp d ≤ tests) (e : Bool) :
    (Address.hard e i h).Eligible tests :=
  ⟨hh.small ht, hne, hh.solo⟩

theorem Sound.nib_eligible {B} (hs : r.Sound a B)
    {n : Nib s} {j} (hn : n.Takes j) (hd : n.degree r.stamp j ∈ B.D) :
    n.address.Eligible a.mill.tests := by
  refine (r.heard_nib _ hn.1 _ (n.basis_le_degree _ _)).eligible
    (Label.Vertex.ne_zero ⟨_, _, ?_, rfl⟩) (hs.tests hd) _
  cases n.neg <;> decide

end Rig

/-- Put a spot at a given mask clock. -/
def Snap.setMask (p : Snap s K) (e : Bool) (q : Spot) (cm : K) : Spot :=
  (q.z, q.a, cm + (p.wing e).mask p.mill.toDials.ratio q.z q.l)

theorem Snap.clkM_setMask (p : Snap s K) (e q cm) :
    p.clkM e (p.setMask e q cm) = cm :=
  add_sub_cancel_right ..

namespace Address

variable {r : Rig t σ β ρ s} {I : Address s} {y : Sheet β t.key ρ}

theorem Lit.fit (h : I.Lit r y) {b θ x} (hy : y.slice b (θ, x) ≠ 0) :
    ∃ q, I.Fit r b θ q ∧ x = (r.snap b).hit I.wing q := by
  cases I with
  | hard =>
    obtain ⟨q, ⟨hx, ht, hm⟩, live⟩ := h _ _ _ hy
    exact ⟨q, ⟨ht, hm, live⟩, hx⟩
  | mask e =>
    obtain ⟨q, hx, ht, hf⟩ := h _ _ _ hy
    refine ⟨(r.snap b).setMask e q (θ r.seat.mask 0), ⟨ht, ?_, hf⟩, hx⟩
    simp only [wing, Snap.clkM_setMask, sub_self]
    exact .zero

theorem Lit.pull_zero (h : I.Lit r y) (hp : ∀ b θ q, I.Fit r b θ q → I.pull r y b θ q = 0) :
    y = 0 := by
  funext b z
  obtain ⟨θ, v, x⟩ := z
  change y.slice (b,v) (θ, x) = 0
  by_contra hn
  obtain ⟨q, hq, rfl⟩ := h.fit hn
  refine hn ?_
  specialize hp _ _ _ hq
  cases I with
  | mask => exact hp
  | hard => exact (div_eq_zero_iff.mp hp).resolve_right (KC.phase_ne_zero _)

theorem pull_zero (r : Rig t σ β ρ s) (I : Address s) (b θ q) :
    I.pull r 0 b θ q = 0 := by
  cases I with
  | mask => rfl
  | hard => exact zero_div _

theorem Ripple.zero {o B} (h : I.Ripple r o B 0 0 y) (l : I.Lit r y) :
    y = 0 := by
  refine l.pull_zero fun b θ q hq => ?_
  simp only [h b θ q hq, pull_zero, chime_zero]

theorem Lit.turn {e} (h : (mask e).Lit r y) : (mask e).Lit r (r.turn y) := by
  intro b θ x hx
  by_contra hn
  apply hx
  refine Clock.pan_zero (f := Clocks.focus r.seat.mask (y.slice b) θ) (fun t => ?_) (θ _)
  by_contra hh
  have hf := h b (Function.update θ r.seat.mask t) x hh
  rw [Function.update_of_ne r.seat.mask_lt_tile.ne'] at hf
  exact hn hf

theorem only_turn [IntegrationTheory] [ChirpPair.CloudTheory] [Finite ρ]
    (l : ∀ b, Lifts (y b))
    (f : ∀ b, Clocks.Free (Set.Iio r.seat.mask) (y b)) (p : r.Repeats y) (e) :
    (mask e).Only r (r.turn y) := by
  intro b
  have : Subsingleton (t.key r.seat.mask) := inferInstanceAs (Subsingleton (Fin 1))
  exact Clocks.only_pan (a := r.seat.mask) (0 : Fin 1) (l b) (f b)
    (fun θ x => p (b, x.1) θ x.2)

end Address

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
