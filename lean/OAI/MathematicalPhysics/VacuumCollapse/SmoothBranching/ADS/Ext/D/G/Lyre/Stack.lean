module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Parade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Prelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.DGAxisPixelPair

/-!
# Rotation and parity formulas; linearity of clearance data

These identities need no regime assumptions.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Symbol parity and rotating frames

Momentum and gauge signs reverse in hard cases; in soft cases,
instead the reference frequency reverses.
-/

section

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

open Rotate

section
omit [Request] [Design] [Forecast]

variable {φ : Map}

theorem Axial.ident : Axial .ident := ⟨0, 0, Iso.az_zero.symm⟩

theorem Axial.symm (h : Axial φ) : Axial φ.symm := by
  obtain ⟨t, z, e⟩ := h
  exact ⟨-t, -z, by rw [Map.iso_symm, e, Iso.symm_az]⟩

theorem Axial.det (h : Axial φ) : φ.iso.m.det = 1 := by
  obtain ⟨t, z, e⟩ := h
  rw [e, ← add_halves t, ← add_halves z, Iso.az_add, Iso.m_trans, Matrix.det_mul]
  simpa using congrArg Matrix.det (Iso.az (t / 2) (z / 2)).orth

theorem Axial.clip (h : Axial φ) (δ : K) (J : Geo.Mat K) :
    clipMat δ (φ.iso.m * J) = clipMat δ J * φ.iso.mᵀ := by
  have a : φ.iso.m.adjugate = φ.iso.mᵀ := by
    rw [← mul_one φ.iso.m.adjugate, ← φ.iso.orth', ← mul_assoc, Matrix.adjugate_mul,
      h.det, one_smul, one_mul]
  rw [clipMat, clipMat, Matrix.det_mul, h.det, one_mul, Matrix.adjugate_mul_distrib, a,
    smul_mul_assoc]

theorem fixed (φ : Map) (J : Geo.Mat K) :
    (J.map (algebraMap K KC)).map φ.scalar = J.map (algebraMap K KC) :=
  Matrix.ext fun _ _ => φ.scalar.commutes _

end

def flipSign {X : Type} [Neg X] (b : Bool) (x : X) := bif b then -x else x

abbrev mirror {X : Type} [Neg X] (φ : Map) (x : X) := flipSign φ.star x

section
omit [Request] [Design] [Forecast]

theorem clipSign (b) (δ t : K) : clipInv δ (flipSign b t) = flipSign b (clipInv δ t) := by
  cases b <;> simp [flipSign, clipInv, neg_div]

theorem flipSign_cast (φ : Map) (b) (x : K) :
    ((flipSign b x : K) : KC) = flipSign b 1 * φ.scalar x := by
  rw [Map.scalar_ofK]; cases b <;> simp [flipSign]

theorem flipSign_vec (φ : Map) (b) (x : K4) :
    algebraMap K KC ∘ flipSign b x =
      flipSign b (1 : KC) • (φ.scalar ∘ algebraMap K KC ∘ x) := by
  funext j
  cases b
  · exact flipSign_cast φ false _
  · exact flipSign_cast φ true _

end

variable [E.Size]

theorem mirror_freq (φ : Map) (i : Mode m K) : φ.freq false i = mirror φ i := by
  rw [Map.freq, Bool.xor_false]
  rfl

variable (φ : Map) (i : Mode m K)

local notation "i'" => φ.freq false i
local notation "r" => score i
local notation "r'" => score (φ.freq false i)
local notation "η" => whistle i
local notation "η'" => whistle (φ.freq false i)

theorem score_freq : r' = mirror φ r := by
  rw [mirror_freq]
  unfold mirror
  cases φ.star <;> rfl

theorem whistle_freq : η' = mirror φ η := by
  rw [mirror_freq]
  unfold mirror
  cases φ.star <;> rfl

theorem anchor_freq : (r').anchor = (r).anchor := by
  rw [score_freq, mirror]; cases φ.star; rfl; exact Score.anchor_neg _

theorem sec_freq : (r').sec = (r).sec := by
  rw [score_freq, mirror]; cases φ.star; rfl; exact Score.sec_neg _

theorem pure_freq : Kit.pure r' η' = Kit.pure r η := by
  rw [score_freq, whistle_freq, mirror, mirror]
  cases φ.star
  · rfl
  · simp [flipSign, Kit.pure, Score.sec_neg, Score.driver_neg]

theorem whistle_freq_ne : η' ≠ 0 ↔ η ≠ 0 := by
  rw [whistle_freq, mirror]
  cases φ.star <;> simp [flipSign]

theorem row_neg (h) : ((-r) h).play = (r h).play := by
  simp [Row.play, Hard.play_neg]

theorem hue_freq (h) : (r' h).play = (r h).play := by
  rw [score_freq, mirror]; cases φ.star; rfl; exact row_neg ..

theorem Skin.Legal.neg {s : Skin m} (h : s.Legal i) : s.Legal (-i) where
  range := h.range.neg
  play := (Score.play_neg r).trans h.play
  enjoys u g := h.enjoys u ((row_neg i u).symm.trans g)
  band := ⟨h.band.1.neg, fun n => h.band.2 (neg_ne_zero.mp n)⟩
  other j := by rw [Pi.neg_apply, h.other, neg_zero]

theorem Skin.has_freq (s : Skin m) : s.plan.Has i' ↔ s.plan.Has i := by
  have m (j) (h : s.plan.Has j) : s.plan.Has (φ.freq false j) := by
    refine ⟨φ.cartInt_freq_of false h.1, ?_⟩
    rw [mirror_freq, mirror]
    cases φ.star
    · exact h.2
    · exact Legal.neg j h.2
  exact ⟨fun h => φ.freq_freq false i ▸ m _ h, m i⟩

def oddMomentum : Bool := φ.star && decide ((r).pattern ≠ .soft)

local notation "odd" => oddMomentum φ i
local notation "ε" => flipSign (oddMomentum φ i) (1 : KC)

theorem base_freq (b : Roll m K) : b.base r' = flipSign (odd ^^ φ.star) (b.base r) := by
  rw [score_freq, mirror, oddMomentum]
  cases φ.star
  · rfl
  · simp [flipSign, Roll.base_neg]

theorem beta_freq (b : Roll m K) : b.beta r' = b.beta r := by
  rw [score_freq, mirror]; cases φ.star; rfl; exact Roll.beta_neg ..

namespace Kit

variable (k : Kit m K)

theorem wing_freq : k.wing r' = k.wing r := by rw [wing, wing, anchor_freq]

theorem size_freq : k.size r' = k.size r := by rw [size, size, beta_freq]

theorem vel_freq : k.vel r' = k.vel r := by
  rw [score_freq, mirror]
  cases φ.star
  · rfl
  · simp [vel, flipSign, Score.anchor_neg, Score.hard_neg, Hard.pool_neg, Hard.vertex_neg]

theorem lyric_freq (a) : k.lyric r' η' a = mirror φ (k.lyric r η a) := by
  unfold lyric
  rw [pure_freq, anchor_freq, score_freq]
  unfold mirror
  cases φ.star
  · rfl
  · split <;> simp [flipSign, Score.hard_neg, Roll.song_neg]

theorem plug_freq {a a'} (eq : k.torque (r).anchor a' = k.torque (r).anchor a) :
    k.plug r' η' a' = φ.scalar (k.plug r η a) := by
  have d : k.drive r' η' a' = mirror φ (k.drive r η a) := by
    unfold drive
    rw [anchor_freq, score_freq, whistle_freq, eq]
    unfold mirror
    cases φ.star
    · rfl
    · simp [flipSign, Score.driver_neg, Roll.driver_neg]
      split <;> rfl
  rw [plug, plug, socket, socket, map_mul, map_neg, AlgHom.commutes, Map.scalar_apply,
    d, mirror, clipSign]
  cases φ.star
  · rfl
  · simp [flipSign]

structure Echo (k : Kit m K) (φ : Map) (h : Hue m) (a a' : Coord K) : Prop where
  axial : Axial φ
  jac : k.b.jac h a' = φ.iso.m * k.b.jac h a
  pol : (k.b.wing h).pol 0 a' = (k.b.wing h).pol 0 a
  w : (k.b.wing h).w 0 a' = (k.b.wing h).w 0 a

namespace Echo

variable {φ k} {a a' : Coord K}

section
omit [E.Size]
variable {h} (e : k.Echo φ h a a')
include e

theorem token (v j) :
    k.token h v j a' (k.b.jac h a') =
      φ.iso.m * k.token h v j a (k.b.jac h a) * φ.iso.mᵀ := by
  simp only [Kit.token, e.pol, e.jac, mul_assoc, e.axial.clip, Matrix.transpose_mul,
    Matrix.transpose_transpose, smul_mul_assoc, mul_smul_comm]

theorem badge (v j) : k.badge h v j a' = φ.mat (k.badge h v j a) := by
  rw [Kit.badge, Kit.badge, Map.mat_apply, fixed, e.token, Matrix.map_mul, Matrix.map_mul]
  rfl

end

variable {i} (e : k.Echo φ (score i).anchor a a')
include e

theorem frame : k.frame r' a' = k.frame r a := by
  rw [Kit.frame, wing_freq]
  exact e.pol

theorem upper : k.upper r' a' = k.upper r a := by rw [Kit.upper, e.frame]; rfl

theorem lower : k.lower r' a' = k.lower r a := by rw [Kit.lower, e.upper]; rfl

theorem quarter : k.quarter r' a' = k.quarter r a := by rw [Kit.quarter, e.lower]; rfl

theorem h : k.h r' a' = k.h r a := by rw [Kit.h, e.lower, e.frame, vel_freq]; rfl

theorem p : k.p r' a' = flipSign odd (k.p r a) := by
  rw [Kit.p, Kit.p, e.upper, score_freq, oddMomentum, mirror]
  cases φ.star
  · rfl
  · simp [flipSign, Roll.model_neg]

theorem p0 : k.p r' a' 0 = flipSign odd (k.p r a 0) := by
  rw [e.p]; cases odd <;> rfl

theorem q : k.q r' a' = k.q r a := by
  rw [Kit.q, Kit.q, e.upper, e.p]
  cases odd
  · rfl
  · simp [flipSign, SW.sq, Matrix.mulVec_neg]

omit e [Request] [Design] [Forecast] [E.Size] in
private theorem gauge (t : K) : SW.Rosen.gauge (-t) = -SW.Rosen.gauge t := by
  funext j
  fin_cases j <;> simp [SW.Rosen.gauge, SW.Rosen.vec]

theorem v : k.v r' a' = flipSign odd (k.v r a) := by
  have exc : (r').exc = (r).exc := by
    rw [score_freq, mirror]; cases φ.star; rfl; exact Score.exc_neg _
  rw [Kit.v, Kit.v, e.q, e.upper, e.p0, clipSign, e.p, exc]
  cases odd
  · rfl
  · split <;> simp [flipSign, gauge, Matrix.mulVec_neg]

local notation "J" => k.b.jac (Score.anchor (score i)) a
local notation "J'" => k.b.jac (Score.anchor r') a'

theorem jacobian :
    k.jacobian r' J' = φ.iso.m * k.jacobian r J := by
  rw [Kit.jacobian, Kit.jacobian, stretch, stretch, beta_freq, anchor_freq, e.jac, mul_assoc]

theorem det : (k.jacobian r' J').det = (k.jacobian r J).det := by
  rw [e.jacobian, Matrix.det_mul, e.axial.det, one_mul]

theorem vol : k.vol r' a' J' = k.vol r a J := by rw [Kit.vol, e.det, e.quarter]; rfl

theorem pixel : PixelPair φ ε (k.cell r a) (k.cell r' a') := by
  constructor
  · cases odd <;> simp [flipSign]
  all_goals dsimp only [cell, Kit.pixel]
  · rw [fixed, e.jacobian, Matrix.map_mul]; rfl
  · rw [fixed, e.jacobian, e.axial.clip, Matrix.map_mul]; rfl
  · rw [size_freq, AlgHom.commutes]
  · rw [size_freq, AlgHom.commutes]
  · rw [fixed, e.lower]
  · rw [fixed, e.upper]
  · rw [e.p, flipSign_vec φ]
  · rw [e.v, flipSign_vec φ]
  · rw [e.q, AlgHom.commutes]
  · intro j; rw [fixed, e.h]
  · rw [e.quarter, AlgHom.commutes]
  · rw [e.quarter, AlgHom.commutes]
  · rw [e.p0, clipSign, AlgHom.commutes]
    cases odd <;> simp [flipSign]
  · rw [e.det, e.vol, AlgHom.commutes]
  · rw [base_freq, clipSign, map_mul, AlgHom.commutes, Map.scalar_apply]
    cases odd <;> cases φ.star <;> simp [flipSign]
  · rw [base_freq, clipSign, map_pow, AlgHom.commutes]
    cases odd ^^ φ.star <;> simp [flipSign]

theorem neutral (tor : k.torque (r).anchor a' = k.torque (r).anchor a) :
    PulsePair φ (k.neutral r η a J (algebraMap K KC) KC.I)
      (k.neutral r' η' a' J' (algebraMap K KC) KC.I) := by
  have p := e.pixel
  simp only [Kit.neutral, pure_freq, sec_freq]
  split
  · exact p.along
  split
  · have q := p.plugged (k.plug r η a)
    rw [← plug_freq _ _ _ tor] at q
    exact q
  · exact p.virtual

end Echo

end Kit

section
omit [E.Size]

variable (b : Roll m K) (h : Hue m) (l l' : Launch K) (s t : K)
variable (hs : (b.wing h).w 0 (l', s) = (b.wing h).w 0 (l, s))
  (ht : (b.wing h).w 0 (l', t) = (b.wing h).w 0 (l, t))
include hs ht

private theorem vertex_sub (p j k u) :
    b.vertex h p j k u (l, s) - b.vertex h p j k u (l', s) =
    b.vertex h p j k u (l, t) - b.vertex h p j k u (l', t) := by
  simp only [Roll.vertex, Roll.pen, Roll.packet, hs, ht]
  ring

/-- Comparing ruling songs when the Rosen optical readings agree:
the shift is independent of ruling time. -/
theorem song_sub (d) :
    b.song h d (l, s) - b.song h d (l', s) =
    b.song h d (l, t) - b.song h d (l', t) := by
  simp only [Roll.song, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    vertex_sub _ _ _ _ _ _ hs ht ..

end

section
omit [Request] [Design] [Forecast] [E.Size]

theorem mirror_phase (x : K) : KC.phase (mirror φ x) = φ.scalar (KC.phase x) := by
  rw [Map.scalar_apply, mirror]
  cases φ.star; rfl; exact (KC.conj_phase _).symm

private theorem mirror_star (y) : φ.scalar (star y) = star (φ.scalar y) := by
  rw [Map.scalar_apply, Map.scalar_apply]; cases φ.star <;> rfl

end

namespace Kit.Echo

variable {φ i} {k : Kit m K} {l l' : Launch K} {s t : K}

theorem pulse
    (es : k.Echo φ (r).anchor (l, s) (l', s))
    (et : k.Echo φ (r).anchor (l, t) (l', t))
    (tor : k.torque (r).anchor (l', t) = k.torque (r).anchor (l, t)) :
    let c := KC.phase (k.lyric r' η' (l, s) - k.lyric r' η' (l', s))
    PulsePair φ (k.pulse r η (l, t))
      ((k.pulse r' η' (l', t)).tone c (star c)) := by
  intro c
  have sub : k.lyric r' η' (l, s) - k.lyric r' η' (l', s) =
      k.lyric r' η' (l, t) - k.lyric r' η' (l', t) := by
    simp only [lyric, anchor_freq]
    split
    · exact song_sub _ _ _ _ _ _ es.w et.w _
    · rfl
  have key : c * KC.phase (k.lyric r' η' (l', t)) =
      φ.scalar (KC.phase (k.lyric r η (l, t))) := by
    rw [← mirror_phase, ← lyric_freq]
    unfold c
    rw [sub, ← KC.phase_add, sub_add_cancel]
  have g (p : Pulse KC) (a b) :
      (p.tone a b).tone c (star c) = p.tone (c * a) (star c * b) := by
    simp [Pulse.tone, smul_smul]
  dsimp only [Kit.pulse]
  rw [g, ← star_mul', key, ← mirror_star]
  exact (et.neutral tor).tone ..

end Kit.Echo

end

/-! ## Conjugation symmetry -/

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

open Rotate
open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in section

def conjugator : Map := ⟨.ident, true⟩

theorem scalar_conjugator (z : KC) : conjugator.scalar z = conj z := by rw [Map.scalar_apply]; rfl

theorem mat_conjugator (y : KM) : conjugator.mat y = y.map star := by
  rw [Map.mat_apply, show conjugator.iso = .ident from rfl, Iso.mat_ident]
  exact Matrix.ext fun _ _ => scalar_conjugator _

end

namespace Kit

variable (k : Kit m K) (r : Score m K) (η : K) (a : Coord K)

theorem wing_neg : k.wing (-r) = k.wing r := by simp [wing, Score.anchor_neg]

theorem stretch_neg : k.stretch (-r) = k.stretch r := by simp [stretch, Roll.beta_neg]

theorem pure_neg : pure (-r) (-η) = pure r η := by
  simp [pure, Score.sec_neg, Score.driver_neg]

theorem shade_neg : k.shade (-r) a = k.shade r a := by simp [shade, wing_neg]

theorem sing_neg (b : Roll m K) :
    b.sing (-r) true (-r).anchor a = conjugator.scalar (b.sing r true r.anchor a) := by
  simp [Roll.sing, Score.anchor_neg, Score.hard_neg, Roll.song_neg, scalar_conjugator,
    KC.conj_phase]

theorem echo_neg (h) : k.Echo conjugator h a a where
  axial := ⟨0, 0, Iso.az_zero.symm⟩
  pol := rfl
  w := rfl
  jac := (one_mul _).symm

variable [E.Size]

private theorem cell_neg (i) :
    PixelPair conjugator (flipSign (oddMomentum conjugator i) 1)
      (k.cell (score i) a) (k.cell (-score i) a) :=
  (k.echo_neg a (score i).anchor).pixel

private theorem ttOp_neg (i : Mode m K) (x y) :
    k.ttOp (-score i) x (conjugator.mat y) = conjugator.mat (k.ttOp (score i) x y) := by
  simp only [ttOp, wing_neg, shade_neg, map_sum, Map.mat_smul, flare, Map.scalar_ofK,
    (cell_neg _ _ i).label, (cell_neg _ _ i).emit]

end Kit

variable [E.Size]

theorem score_neg (i : Mode m K) : score (-i) = -score i := rfl

theorem whistle_neg (i : Mode m K) : whistle (-i) = -whistle i := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Kit.buzz_neg (k : Kit m K) (i : Mode m K) (y : MF) (x) :
    k.buzz (-i) (fun z => (y z).map star) x = (k.buzz i y x).map star := by
  simp only [Kit.buzz, Kernel.localOp, score_neg, whistle_neg, Kit.pure_neg, ← mat_conjugator]
  split
  · exact k.ttOp_neg ..
  · exact (map_zero _).symm

namespace Skin

variable {s : Skin m} {i : Mode m K} {x : K4} {y z : MF}

theorem Idle.zero (h : NearZ x {p | s.kit.cut p = 1}) : s.Idle i 0 x where
  full := h
  root _ := rfl
  lane _ _ _ _ := by
    refine ⟨0, NearZ.univ.mono fun u _ => ?_⟩
    simp [(Pixel.linear_emit _).map_zero]

theorem Idle.add (f : s.Idle i y x) (g : s.Idle i z x) : s.Idle i (y + z) x where
  full := f.full
  root h := by rw [Pi.add_apply, f.root h, g.root h, add_zero]
  lane h a ha e := by
    obtain ⟨t, ht⟩ := f.lane h a ha e
    obtain ⟨v, hv⟩ := g.lane h a ha e
    refine ⟨t + v, (ht.inter hv).mono ?_⟩
    rintro u ⟨hu, hv⟩
    rw [Set.mem_ofPred] at hu hv ⊢
    rw [Pi.add_apply, hu, hv, (Pixel.linear_emit _).map_add, smul_add]

theorem Idle.smul (f : s.Idle i y x) (c : KC) : s.Idle i (c • y) x where
  full := f.full
  root h := by rw [Pi.smul_apply, f.root h, smul_zero]
  lane h a ha e := by
    obtain ⟨t, ht⟩ := f.lane h a ha e
    refine ⟨c • t, ht.mono fun u hu => ?_⟩
    rw [Set.mem_ofPred] at hu ⊢
    rw [Pi.smul_apply, hu, (Pixel.linear_emit _).map_smul, smul_comm c]

theorem Idle.conj (f : s.Idle i y x) : s.Idle (-i) (fun z => (y z).map star) x where
  full := f.full
  root h := by
    rw [score_neg, whistle_neg, Kit.pure_neg] at h
    rw [f.root h, ← mat_conjugator, map_zero]
  lane h a ha e := by
    rw [score_neg, whistle_neg, Kit.pure_neg] at h
    rw [score_neg, Kit.wing_neg] at ha
    rw [score_neg, Score.anchor_neg] at e
    obtain ⟨t, ht⟩ := f.lane h a ha e
    refine ⟨conjugator.scalar ∘ t, ht.mono fun u hu => ?_⟩
    simp only [Set.mem_ofPred] at hu ⊢
    rw [score_neg, (Kit.cell_neg _ _ _).emit, Kit.sing_neg, Score.anchor_neg, hu,
      ← mat_conjugator, Map.mat_smul]

/-- Negating the frequency leaves the chart and domain unchanged;
the gauge vector also changes just by a proportionality. -/
theorem double (s : Skin m) (i : Mode m K) :
    let a := s.window i
    let b := s.window (-i)
    b.S = a.S ∧ b.chart = a.chart ∧ ∃ c : KC, ∀ z, b.v z = c • (star ∘ a.v z) := by
  simp only [window, lens, score_neg, whistle_neg]
  have b : s.boost (-score i) = s.boost (score i) := funext fun z => by
    rw [boost, boost, Kit.stretch_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [patches, face, Score.anchor_neg, b, Kit.wing_neg, row_neg, neg_ne_zero]
  · funext z; rw [pos, pos, Score.anchor_neg, b]
  · have e : (conjugator.scalar : KC → KC) = star := funext scalar_conjugator
    simp only [cell, b, ← e]
    exact ⟨_, fun z => (Kit.cell_neg s.kit _ i).v⟩

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
