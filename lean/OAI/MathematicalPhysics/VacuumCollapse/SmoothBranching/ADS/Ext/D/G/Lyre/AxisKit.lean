module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Bite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing

/-!
# Transition: vacuum oscillator

Formulas for annular G waves (ADS `dann`, compare F.C2).
Here we work in **all-clock modes**. This includes resolving in
mask harmonics and in the extra clock of the axial reduction.
A kit and a skin here serve both long chords alone and all chord
bands. See Head.Lex and Head.Roll for pitch data.

The response on any mode involving these waves but **not** the
axial-reduction hard clocks:

* velocity, symbolic testers, Jacobian, factors;
* complementary inverse and, in secular cases, choice of TT inversion;
* operator for all-space formulas, by cutting to the anchor chart
  and, for TT propagation, integrating along its ruling with a switch;
* agreement with a boosted-window prescription is treated elsewhere.

Terms:

* kit: basic data, also on the real side;
* tone: hard or mask carrier;
* vertex case = secular case;
* `pure`: TT propagation (others, even secular, use local inversion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head SW.Rosen Axis
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu} {R : Type}

/-- Data for vacuum operators. -/
structure Kit (m : Menu) (R : Type) where
  b : Roll m R
  cut : Vec R → R
  torque : Hue m → Coord R → R
  unit : R
  tiny : R

abbrev Mode [E.Size] (m : Menu) (R : Type) := Fin (dim m) → R
abbrev score [E.Size] (k : Mode m R) := Head.Score.readDial k
abbrev whistle [E.Size] (k : Mode m R) : R := k (dial m (.inr none))

namespace Kit

section Formula

variable [Field R] [LinearOrder R] [Geo.Roots R] [Algebra ℚ R]
variable (k : Kit m R) (s : Head.Score m R) (η : R) (a : Coord R)

abbrev wing : Wing R := k.b.wing s.anchor

def pure : Bool := s.sec && s.driver.isNone && decide (η = 0)

/-- Diagonal boost in Rosen coordinates. -/
def stretch : Vec R := ![(k.b.beta s) ^ 2, k.b.beta s, k.b.beta s, 1]

def jacobian (dpos : Geo.Mat R) : Geo.Mat R := dpos * Matrix.diagonal (k.stretch s)

/-- Inverse scale in the metric pull. -/
def size : R := (k.b.beta s * k.unit) ^ 2

/-- Transported polarization frame (columns). -/
def frame : Sym R := (k.wing s).pol 0 a

def upper : Sym R := k.frame s a * (k.frame s a)ᵀ

def lower : Sym R := clipMat k.tiny (k.upper s a)

def p : Vec R := k.b.model s (k.upper s a)

/-- Lorentz square. -/
def q : R := SW.sq (metric (k.upper s a)) (k.p s a)

/-- In the single-hard half exception we have small longitude and
use a different gauge. -/
def v : Vec R :=
  if s.exc then clipInv k.tiny (k.q s a) • (metric (k.upper s a) *ᵥ k.p s a)
  else gauge (clipInv k.tiny (k.p s a 0))

/-- Velocity used in the TT case. -/
def vel : Two R :=
  let d := s.hard s.anchor
  k.b.vel d.pool d.vertex

/-- Polarizations at the model momentum, in the TT case. -/
def h : Fin 2 → Geo.Mat R := SW.pols (co (k.lower s a) (k.frame s a) (k.vel s))

/-- Fourth root of determinant. -/
def quarter : R := root (root (k.lower s a).det)

/-- Signed model volume. -/
def vol (dpos : Geo.Mat R) : R :=
  let d := (k.jacobian s dpos).det
  clipInv k.tiny d * |d| * k.quarter s a ^ 2

/-- Driving frequency in a local secular case: another color's mask,
or (in the absence of one) the extra clock. -/
def drive : R :=
  if s.driver.isSome then k.b.driver s else η * k.torque s.anchor a

variable {C : Type} [Field C] [Algebra ℚ C]

def pixel (dpos : Geo.Mat R) (ι : R →+* C) (i : C) : Pixel C where
  jac := (k.jacobian s dpos).map ι
  ijac := (clipMat k.tiny (k.jacobian s dpos)).map ι
  scale := ι (clipInv k.tiny (k.size s))
  iscale := ι (k.size s)
  m := (metric (k.lower s a)).map ι
  u := (metric (k.upper s a)).map ι
  p := ι ∘ k.p s a
  v := ι ∘ k.v s a
  iq := ι (clipInv k.tiny (k.q s a))
  h j := (k.h s a j).map ι
  amp := ι (clipInv k.tiny (k.quarter s a))
  iamp := ι (k.quarter s a)
  b := ι (-clipInv k.tiny (k.p s a 0))
  factor := ι ((k.jacobian s dpos).det * clipInv k.tiny (k.vol s a dpos))
  n1 := i * ι (clipInv k.tiny (k.b.base s))
  n2 := ι (clipInv k.tiny (k.b.base s)) ^ 2

def socket (ι : R →+* C) (i : C) : C :=
  -i * ι (clipInv k.tiny (k.drive s η a))

def neutral (dpos : Geo.Mat R) (ι : R →+* C) (i : C) : Pulse C :=
  let p := k.pixel s a dpos ι i
  if pure s η then p.along
  else if s.sec then p.plugged (k.socket s η a ι i)
  else p.virtual

/-- Phase along ruling in the case of TT propagation (radians). -/
def lyric : R :=
  if pure s η then k.b.song s.anchor (s.hard s.anchor) a else 0

end Formula

/-! ## Operators -/

section K

variable [Zoom] (k : Kit m K) (s : Head.Score m K) (η : K)

def cell (a : Coord K) : Pixel KC :=
  k.pixel s a (k.b.jac s.anchor a) (algebraMap K KC) KC.I

def plug (a : Coord K) : KC :=
  k.socket s η a (algebraMap K KC) KC.I

def pulse (a : Coord K) : Pulse KC :=
  let e := KC.phase (k.lyric s η a)
  (k.neutral s η a (k.b.jac s.anchor a) (algebraMap K KC) KC.I).tone e (star e)

/-- Ruling integral segment. -/
def segment (l : Launch K) : Window.Segment where
  wing := k.wing s
  l := l
  pulse t := k.pulse s η (l, t)
  pos t := (k.wing s).chart.pos (l, t)

/-- Root markers before cutting by era. -/
def shade (a : Coord K) : K :=
  K.smoothTransition (8 * (k.wing s).shine a.1 - 4) *
    K.smoothTransition (4 * (k.wing s).canvas a - 2)

/-- Spacetime operator. Tapered on the output, not on the input. -/
def op (o : Use) (y : MF) (x : K4) : KM :=
  let c := (k.wing s).chart
  (k.cut x : KC) • flare 1 (c.pad x) • ∑ j : Branch,
    let a := c.back j x
    (c.share j x : KC) • (k.shade s a : KC) • (k.segment s η a.1).eval o y a.2

/-- TT part, without phase, projected/spatially placed. Used in
the pure secular case. No era cut. -/
def ttOp (x : K4) (y : KM) : KM :=
  let c := (k.wing s).chart
  flare 1 (c.pad x) • ∑ j : Branch,
    let a := c.back j x
    let p := k.cell s a
    (c.share j x : KC) • (k.shade s a : KC) • p.emit (p.label y)

variable [E.Size]

/-- Frequency operators C and T. Formulas total (only intended when
the score plays). -/
def harp : Horn (Fin (dim m)) where
  C i := k.op (score i) (whistle i) .C
  T i := k.op (score i) (whistle i) .T

/-- The TT part to retain (pure case). -/
def buzz : Kernel (Fin (dim m)) :=
  .localOp fun i => if pure (score i) (whistle i) then k.ttOp (score i) else 0

end K

end Kit

variable [Zoom]

/-- A kit on the K side, with range, footprint and extra-clock data. -/
structure Skin (m : Menu) where
  kit : Kit m K
  /-- Frequency exponent for pricing. -/
  f : ℝ
  Λ : Set KC
  wide : Bool
  shutter : Set K4
  /-- Additional shutter for the extra clock. -/
  apron : Set K4
  /-- Extra-clock carrier (complex wave). -/
  xi : K → K4 → KC
  /-- Hinge half-width. -/
  edge : Hue m → K

/-- Reaches 3/4 up to infinitesimals (launch), and 9/10 similarly (along). -/
def Attached (w : Wing K) (a : Coord K) : Prop :=
  (∀ t : ℝ, t < 0.75 → K.real t ≤ w.shine a.1) ∧
  ∀ t : ℝ, t < 0.9 → K.real t ≤ w.canvas a

namespace Skin

variable (s : Skin m)

abbrev fee := s.f * (m.v 244 : ℝ)⁻¹

abbrev cost := s.f * (db m * c 11.9)

abbrev baseWidth := s.f * (db m * 10 ^ 6)

def width (r : Head.Score m K) (η : K) : ℝ :=
  if r.sec ∧ r.driver = none ∧ η ≠ 0 then s.f * (db m * 2.15) else s.baseWidth

abbrev band (η : K) : Prop :=
  Price (-(s.f * (db m * 0.01))) η ∧ (η ≠ 0 → s.wide)

abbrev b := s.kit.b

abbrev enjoys (h : Hue m) : Prop := s.wide ∨ h.band = 0

def footprint (h : Hue m) : Set K4 :=
  {x | ∃ a, Attached (s.b.wing h) a ∧ (s.b.chart h).pos a = x}

section

variable (r : Head.Score m K) (η : K)

/-- Spacetime footprint. -/
def face : Set K4 :=
  {x | x ∈ s.shutter ∧ (η ≠ 0 → x ∈ s.apron) ∧
    ∀ h : Hue m, (r h).play → x ∈ s.footprint h}

/-- Booster domain before the boost itself. -/
def patches : Set (Coord K) :=
  {a | Attached (s.kit.wing r) a ∧ (s.b.chart r.anchor).pos a ∈ s.face r η}

/-- Strip off all carriers. -/
def strip (y : K4 → KC) (x : K4) : KC :=
  star (s.b.tone r true x * s.b.tone r false x * s.xi η x) * y x

/-- The amplitude condition we use. -/
def breadth (y : K4 → KC) : Prop :=
  ∀ x ∈ s.face r η, Hol (s.strip r η y) (disc (s.width r η) x)

/-! ### The oscillator window

The booster itself strips off the leading tone only.
-/

/-- Boost to the ruling chart. -/
def boost (z : K4) : Coord K :=
  let d := s.kit.stretch r
  (fun i => d i.castSucc * z i.castSucc, z 3)

def rail (z : K4) : Rail where
  now := z 3
  curve t := Function.update z 3 t
  left := -s.edge r.anchor
  right := s.edge r.anchor
  switch := (s.kit.wing r).latch (s.boost r z).1
  domain := {t | ((s.boost r z).1, t) ∈ s.patches r η}

def speed : ℝ := -Classical.epsilon (fun d => ExactPrice d (s.b.base r))

abbrev cell (z : K4) := s.kit.cell r (s.boost r z)

abbrev pos (z : K4) := (s.b.chart r.anchor).pos (s.boost r z)

/-- The sole window. -/
def lens : Window where
  secular := r.sec
  fee := s.fee
  rate := if r.leading then s.f * (db m * c 10) else s.f * (db m * c 6)
  speed := s.speed r
  S := (s.boost r) ⁻¹' s.patches r η
  chart := s.pos r
  scale := ((s.kit.size r)⁻¹ : K)
  e z := s.b.tone r r.leading (s.pos r z)
  n := s.b.freq r
  k z i := s.b.boost r (s.boost r z) i
  m z := (s.cell r z).m
  u z := (s.cell r z).u
  p z := (s.cell r z).p
  v z := (s.cell r z).v
  vol z :=
    let a := s.boost r z
    s.kit.vol r a (s.b.jac r.anchor a)
  h z := (s.cell r z).h
  amp z := (s.cell r z).amp
  b z := (s.cell r z).b
  rail z := if Kit.pure r η then some (s.rail r η z) else none
  socket z := s.kit.plug r η (s.boost r z)
  taper z := s.kit.cut (s.pos r z)
  fine _ := (s.b.ratio r ^ 2 : K)
  fineTT _ := s.b.ratio r

end

/-! ### Domain criteria -/

def Open (U : Set K4) : Prop := ∀ x ∈ U, disc s.baseWidth x ⊆ U

/-- Movement criterion for a localized estimate. -/
def Holds (U : Set K4) : Prop :=
  ∀ h, s.enjoys h → ∀ l t,
    Attached (s.b.wing h) (l, t) → (s.b.chart h).pos (l, t) ∈ U ∩ s.shutter →
    ∀ t', (s.b.wing h).Pass l t t' → (s.b.chart h).pos (l, t') ∈ U

/-- Width criterion for a localized estimate. -/
def Wide (U : Set K4) : Prop :=
  s.Open U ∧ (s.wide → ∀ x ∈ U ∩ s.shutter ∩ s.apron, disc (s.f * (db m * 2.15)) x ⊆ U)

variable [E.Size]

/-- Frequency range. The reservoir with only long bands uses the same
definition but wide = false. -/
structure Legal (i : Mode m K) : Prop where
  range : s.b.Range s.f (score i)
  play : (score i).play
  enjoys (h) : (score i h).play → s.enjoys h
  band : s.band (whistle i)
  other (j) : i (dial m (.inr (some j))) = 0

abbrev window (i : Mode m K) := s.lens (score i) (whistle i)

/-- The G-sector plan. -/
def plan : Axis.Plan (Fin (dim m)) where
  Λ := s.Λ
  range := {i | s.Legal i}
  face i := s.face (score i) (whistle i)
  windows i := {s.window i}
  extra y := ∀ i, CartInt i → s.Legal i → s.breadth (score i) (whistle i) (Clock.mode y i)

end Skin

/-! ## Useful pulse formulas -/

namespace Kit

variable (k : Kit m K) (s : Head.Score m K) (η : K) (a : Coord K)

theorem pulse_virtual (h : s.sec = false) :
    k.pulse s η a = (k.cell s a).virtual := by
  simp [pulse, neutral, cell, lyric, pure, h, Pulse.tone_one]

theorem pulse_plugged (h : s.sec) (h' : pure s η = false) :
    k.pulse s η a = (k.cell s a).plugged (k.plug s η a) := by
  simp [pulse, neutral, cell, plug, lyric, h, h', Pulse.tone_one]

theorem pulse_along (h : pure s η) :
    k.pulse s η a =
      let e := k.b.sing s true s.anchor a
      (k.cell s a).along.tone e (star e) := by
  simp only [pulse, neutral, lyric, ite_eq_left h]
  rfl

theorem pulse_emit_zero (h : pure s η = false) :
    (k.pulse s η a).emit = 0 := by
  cases hs : s.sec with
  | false => rw [pulse_virtual _ _ _ _ hs]; rfl
  | true => rw [pulse_plugged _ _ _ _ hs h]; rfl

/-- In a mode without ruling integration the segment evaluation is
just a matrix map applied to the data on-location. -/
theorem segment_local (h : pure s η = false) (o : Use) (y : MF) :
    (k.segment s η a.1).eval o y a.2 =
      (k.pulse s η a).point o (y ((k.b.chart s.anchor).pos a)) :=
  Pulse.eval_local _ _ _ _ (k.pulse_emit_zero _ _ _ h)

theorem linear_pulse : (k.pulse s η a).Linear := by
  apply Pulse.Linear.tone
  unfold neutral
  dsimp only
  split
  · exact Pixel.linear_along _
  split
  · exact Pixel.linear_plugged ..
  · exact Pixel.linear_virtual _

theorem linear_segment (l : Launch K) (o : Use) :
    IsLinearMap KC ((k.segment s η l).eval o) := by
  let g := k.segment s η l
  have h : IsLinearMap KC (fun y : MF => y ∘ g.pos) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact linear_comp (Pulse.eval_linear g.wing g.l o (p := g.pulse)
    (fun t => k.linear_pulse s η (l, t))) h

theorem linear_op (o : Use) : IsLinearMap KC (k.op s η o) where
  map_add x y := by
    funext z
    simp only [op, Pi.add_apply, (k.linear_segment s η _ o).map_add, smul_add,
      Finset.sum_add_distrib]
  map_smul c y := by
    funext z
    simp only [op, Pi.smul_apply, (k.linear_segment s η _ o).map_smul,
      Finset.smul_sum, smul_comm c]

theorem linear_ttOp (x) : IsLinearMap KC (k.ttOp s x) where
  map_add u v := by
    simp only [ttOp, (Pixel.linear_label _).map_add, (Pixel.linear_emit _).map_add, smul_add,
      Finset.sum_add_distrib]
  map_smul c u := by
    simp only [ttOp, (Pixel.linear_label _).map_smul, (Pixel.linear_emit _).map_smul,
      Finset.smul_sum, smul_comm c]

end Kit

/-! ## The emblem on a packet

The polarization and amplitude part, not including the phase or tapers.
-/

namespace Kit

section
variable [Field R] [LinearOrder R] [Geo.Roots R]

/-- Emblem for one hard wave, column j (in the chosen polarization frame).
Uses the α boost. -/
def token (k : Kit m R) (h : Hue m) (v : Two R) (j : Fin 2)
    (a : Coord R) (dpos : Geo.Mat R) : Geo.Mat R :=
  let α := k.b.alpha
  let J := dpos * Matrix.diagonal ![α ^ 2, α, α, 1]
  let L := clipMat k.tiny J
  let P := (k.b.wing h).pol 0 a
  let g := clipMat k.tiny (P * Pᵀ)
  let amp := clipInv k.tiny (root (root g.det))
  let H := SW.pols (co g P v) j
  (α * k.unit) ^ 2 • (Lᵀ * (amp • H) * L)
end

variable (k : Kit m K)

def badge (h : Hue m) (v : Two K) (j : Fin 2) (a : Coord K) : KM :=
  (k.token h v j a (k.b.jac h a)).map (algebraMap K KC)

theorem badge_eq (r : Head.Score m K) (hb : k.b.beta r = k.b.alpha) (j a) :
    k.badge r.anchor (k.vel r) j a = (k.cell r a).emit (Pi.single j 1) := by
  let ι := algebraMap K KC
  have map_scale (t : K) (M : Geo.Mat K) :
      (t • M).map ι = ι t • M.map ι :=
    Matrix.ext fun i j => ι.map_mul _ _
  rw [Pixel.emit, Pixel.back, SW.writeTT, Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
    unfold ι at map_scale
    simp only [badge, token, ← hb, map_scale, Matrix.map_mul]
    rfl
  · intro i hi
    rw [Pi.single_eq_of_ne hi, zero_smul]

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
