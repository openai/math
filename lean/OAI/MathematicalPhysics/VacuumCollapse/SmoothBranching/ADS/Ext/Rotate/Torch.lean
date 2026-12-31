module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Pen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Fourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.DGAxisPixelPair

/-!
# Paired pixels of a pen

We compare piloting operations (for vacuum and optics) between two pen
instances. For vacuum on the tile axis we use signed orthogonal
covariance of a symbol inverse; for the optical devices, a multiplier
criterion. On the hard and mask axes we use boosted poses.

We use the **actual pixel formulas** (here in their ideal resolutions
at valid spots), rather than uniqueness of the inverse they implement.
This matters for instance for a phase in the hard secular primitive:
while a secular equation might be gauge-covariant, we need to check
covariance of the specific *solution prescription*, including carriers
and pulse streams along switch motions.

By Fourier criteria, it's enough to show modewise identities.
This file gives pointwise tools for that analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

open Pen Axis

/-! ## Orthogonal rotation of the virtual inverse -/

namespace Heater

variable (φ : Map)

open SW
open Matrix

theorem map_outer (x y : Vec KC) :
    φ.mat (vecMulVec x y) = vecMulVec (φ.vec x) (φ.vec y) := by
  have h : (vecMulVec x y).map φ.scalar =
      vecMulVec (φ.scalar ∘ x) (φ.scalar ∘ y) :=
    Matrix.ext fun i j => _root_.map_mul φ.scalar (x i) (y j)
  rw [Map.mat_apply, h, Iso.mat, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rfl

theorem map_half : φ.scalar EE.half = EE.half := by simp [EE.half, map_ofNat]

theorem map_symm (f : KM) : φ.mat (SW.symm f) = SW.symm (φ.mat f) := by
  rw [SW.symm, SW.symm, Map.mat_smul, map_add, Map.mat_transpose, map_half]

variable {ε : KC} (hs : ε * ε = 1)
include hs

theorem map_proj (p v : Vec KC) :
    proj (ε • φ.vec p) (ε • φ.vec v) = φ.mat (proj p v) := by
  rw [proj, proj, smul_vecMulVec, vecMulVec_smul, smul_smul, hs, one_smul,
    map_sub, map_one, map_outer]

theorem map_cut (p v : Vec KC) (f : KM) :
    cut (ε • φ.vec p) (ε • φ.vec v) (φ.mat f) = φ.mat (cut p v f) := by
  rw [cut, cut, map_proj φ hs, map_mul, map_mul, Map.mat_transpose, map_symm]

theorem map_test (p v : Vec KC) (f : KM) :
    test (ε • φ.vec p) (ε • φ.vec v) (φ.mat f) = φ.mat (test p v f) := by
  rw [test, test, map_proj φ hs, map_mul, map_mul, Map.mat_transpose, map_symm]

omit hs in
theorem map_pair (f g : KM) :
    EE.pair (φ.mat f) (φ.mat g) = φ.scalar (EE.pair f g) :=
  φ.mat_contract f g

theorem map_virtual (g : KM) (p v : Vec KC) (q : KC) (f : KM) :
    SW.virtual (φ.mat g) (ε • φ.vec p) (ε • φ.vec v) (φ.scalar q) (φ.mat f)
      = φ.mat (SW.virtual g p v q f) := by
  rw [SW.virtual, SW.virtual, Map.mat_smul]
  simp only [virtualTop, map_test φ hs, EE.raise, map_pair]
  rw [← map_cut φ hs, map_sub, map_mul, map_mul, Map.mat_smul,
    map_mul, map_half]

end Heater

/-! ## Lifting real pairings -/

variable {φ : Map} {U : Set K4} {flip full : Bool}

namespace Heater
open Matrix

theorem scalar_real (φ : Map) (m : RM) :
    (m.map KC.ofK).map φ.scalar = m.map KC.ofK :=
  Matrix.ext fun _ _ => φ.scalar_ofK _

theorem ofK_mul (m n : RM) :
    (m * n).map KC.ofK = m.map KC.ofK * n.map KC.ofK :=
  _root_.map_mul (algebraMap K KC).mapMatrix m n

theorem mat_of_real (φ : Map) {m m' : RM} (e : m' = φ.iso.m * m * φ.iso.mᵀ) :
    m'.map KC.ofK = φ.mat (m.map KC.ofK) := by
  rw [e, ofK_mul, ofK_mul, Map.mat_apply, scalar_real]
  rfl

theorem vec_of_real (φ : Map) {v v' : K4} {ε : K} (e : v' = ε • (φ.iso.m *ᵥ v)) :
    (fun i => (v' i : KC)) = (ε : KC) • φ.vec (fun i => v i) := by
  rw [e, Map.vec_ofK]
  exact funext fun i => KC.ofK_mul ε ((φ.iso.m *ᵥ v) i)

end Heater

theorem NomMatch.volume {i : Iso} {g g' : K4 → RM} {x}
    (h : NomMatch i U g g') (hx : x ∈ U) :
    Stave.volume (g' (i.pos x)) = Stave.volume (g x) := by
  rw [h hx, Stave.volume, Stave.volume, Matrix.det_mul_comm, ← mul_assoc, i.orth, one_mul]

/-! ## The tile -/

namespace Heater

open Pen.Kiln
open Matrix

variable {k : Key} {s : Staff} {p p' : Snap s K} {x : K4}

theorem signK (b : Bool) : Wing.sign b * (Wing.sign b : K) = 1 := by
  cases b <;> simp [Wing.sign]

theorem signC (b : Bool) :
    ((Wing.sign b : K) : KC) * ((Wing.sign b : K) : KC) = 1 := by
  rw [← KC.ofK_mul, signK, KC.ofK_one]

/-- Sail frequencies match where the vacuum mode is to be tested.
We use the pixel even if uncalibrated on one side. -/
structure Flame (φ : Map) (flip : Bool) (p p' : Snap s K) (x : K4) : Prop where
  mill : p'.mill = p.mill
  momentum : momentum p' (φ.iso.pos x) = (Wing.sign flip : K) • (φ.iso.m *ᵥ momentum p x)
  v : v p' (φ.iso.pos x) = (Wing.sign flip : K) • (φ.iso.m *ᵥ v p x)
  iq : iq p' (φ.iso.pos x) = iq p x
  volume : Stave.volume (p'.nom (φ.iso.pos x)) = Stave.volume (p.nom x)
  metric : p'.nom (φ.iso.pos x) = φ.iso.m * p.nom x * φ.iso.mᵀ

theorem flame (h : SnapMatch φ U flip full k p p') (hx : x ∈ U)
    (b : Bright (p.stave.sail.flag x)) : Flame φ flip p p' x := by
  have em : momentum p' (φ.iso.pos x) = (Wing.sign flip : K) • (φ.iso.m *ᵥ momentum p x) := by
    rw [momentum, momentum, h.mill, h.stave.freq hx b, mulVec_smul, smul_comm]
  have er : raised p' (φ.iso.pos x) = (Wing.sign flip : K) • (φ.iso.m *ᵥ raised p x) := by
    rw [raised, raised, h.nom.inv hx, em, mulVec_smul, mulVec_mulVec, _root_.mul_assoc,
      φ.iso.orth, mul_one, mulVec_mulVec]
  have eq : Kiln.q p' (φ.iso.pos x) = Kiln.q p x := by
    rw [Kiln.q, Kiln.q, er, em, smul_dotProduct, dotProduct_smul,
      smul_smul, signK, one_smul, Iso.dot_m]
  have ei : iq p' (φ.iso.pos x) = iq p x := by rw [iq, iq, eq, h.mill]
  exact ⟨h.mill, em, by rw [v, v, er, ei, mulVec_smul, smul_comm], ei, h.nom.volume hx, h.nom hx⟩

/-- Here: tile kernel needs only pointwise brightness, so the
face (defined using some width) needn't itself transport. -/
theorem flame_of_here (h : SnapMatch φ U flip full k p p') (hx : x ∈ U)
    {a a'} (b : a ∈ (plan k p).here x ∨ a' ∈ (plan k p').here (φ.iso.pos x)) :
    Flame φ flip p p' x := by
  have bright_one : Bright 1 := ⟨1, zero_lt_one, by simp⟩
  apply flame h hx
  rcases b with b | b
  · obtain ⟨_, b⟩ := b.2
    rw [b.flag _ mem_disc_self]
    exact bright_one
  · obtain ⟨_, b⟩ := b.2
    rw [← h.stave.flag hx, b.flag _ mem_disc_self]
    exact bright_one

namespace Flame

variable (F : Flame φ flip p p' x)
include F

theorem slice (f : KM) :
    (pixel p' (φ.iso.pos x)).slice (φ.mat f) = φ.mat ((pixel p x).slice f) := by
  simp only [Pixel.slice, Pixel.back, Pixel.Y, pixel, transpose_one,
    one_mul, mul_one, one_smul]
  rw [vec_of_real φ F.momentum, vec_of_real φ F.v, map_cut φ (signC _)]

theorem invert (f : KM) :
    (pixel p' (φ.iso.pos x)).invert (φ.mat f) = φ.mat ((pixel p x).invert f) := by
  simp only [Pixel.invert, Pixel.back, Pixel.load, pixel, transpose_one,
    one_mul, mul_one, one_smul]
  rw [vec_of_real φ F.momentum, vec_of_real φ F.v, mat_of_real φ F.metric, F.volume,
    F.iq, F.mill, Map.mat_smul]
  simp only [← map_virtual φ (signC flip), Map.mat_smul, Map.scalar_ofK]

end Flame

theorem tile_C (h : SnapMatch φ U flip full k p p') :
    KernelMatch φ U flip (plan k p) (plan k p') (horn p).C (horn p').C := by
  intro a _ f f' _ _ hf x hx here
  simp only [horn, hf hx, (flame_of_here h hx here).slice]

theorem tile_T (h : SnapMatch φ U flip full k p p') :
    KernelMatch φ U flip (plan k p) (plan k p') (horn p).T (horn p').T := by
  intro a _ f f' _ _ hf x hx here
  simp only [horn, hf hx, (flame_of_here h hx here).invert, Map.mat_smul,
    map_pow, map_inv₀, Map.scalar_ofK, Map.freq]
  cases xor φ.star flip <;> simp

/-- Tile optics has a single channel, not indexed by physical wing.
Its reciprocal-speed factor eats the extra flip sign. -/
theorem tile_mu (φ : Map) (flip e : Bool) (a : Clock (Fin 1)) :
    Kiln.mu e (φ.freq flip a) =
      ((Wing.sign flip : K) : KC) * φ.scalar (Kiln.mu e a) := by
  cases e
  · rw [Map.freq, Map.scalar_apply]
    cases φ.star <;> cases flip <;> simp [Wing.sign, Kiln.mu, neg_div, map_ofNat]
  · simp [Kiln.mu]

end Heater

/-! ## Optical device

A single criterion covers all three axes. Using calibrated focuses,
it suffices to compare the spatial multiplier on *present* frequencies.
-/

namespace Heater

variable {k : Key} {s : Staff} {p p' : Snap s K}
  {i : Type} [Finite i] {f f' : Focus i}
  {Y Ω Ω' : Avg.Port} {c : K} {ct ct' : K} {kind : Which} {rev : Bool}

variable (g : GlassMatch φ Y c flip p.glass p'.glass)
include g

theorem cut (kind) {z} (hz : z ∈ Y) :
    p'.cut kind (φ.lift c z) = φ.scalar (p.cut kind z) := by
  rw [Snap.cut, Snap.cut]; split <;> dsimp only
  · rw [g.χT hz, Map.scalar_ofK]
  · rw [g.χH hz, Map.scalar_ofK]

omit g in
theorem traceM (kind) (h : NomMatch φ.iso U p.nom p'.nom)
    {z : K4 × K4} (hx : z.1 ∈ U) :
    Matrix.of (fun i j => p'.traceM kind i j (φ.lift c z)) =
      φ.mat (Matrix.of (fun i j => p.traceM kind i j z)) := by
  rw [Snap.traceM, Snap.traceM]
  split
  · exact mat_of_real φ (h hx)
  · exact (map_zero _).symm

def channel (kind : Which) (flip e : Bool) : Bool :=
  if kind = .tile then e else xor e flip

def orientation (kind : Which) (flip : Bool) : KC :=
  if kind = .tile then ((Wing.sign flip : K) : KC) else 1

theorem fare (kind) {z} (hz : z ∈ Y) (e) :
    (c : KC) * p'.fare kind (channel kind flip e) (φ.lift c z) =
      orientation kind flip * φ.scalar (p.fare kind e z) := by
  unfold channel orientation Snap.fare
  split
  · rw [← KC.ofK_mul, g.it hz, KC.ofK_mul, Map.scalar_ofK]
  · rw [← KC.ofK_mul, g.ih e hz, one_mul, Map.scalar_ofK]

omit g in
private theorem summand {S a a' b b' : KC}
    (ss : S * S = 1)
    (ha : (c : KC) * a' = S * φ.scalar a)
    (hb : b' = S * φ.scalar b) :
    c • (a' * b') = φ.scalar (a * b) := by
  rw [Algebra.smul_def]
  change (c : KC) * _ = _
  rw [← mul_assoc, ha, hb, map_mul, mul_mul_mul_comm, ss, one_mul]

omit g in
private theorem orientation_sq (kind flip) :
    orientation kind flip * orientation kind flip = 1 := by
  unfold orientation; split
  · exact signC _
  · rw [one_mul]

/-- Compare spatial factors through the face. -/
def Faces (φ : Map) (U : Set K4) (kind : Which) (flip rev : Bool)
    (f f' : Focus i) : Prop :=
  ∀ x ∈ U, ∀ a ∈ f.plan.here x, ∀ e,
    f'.μ (channel kind flip e) (φ.freq rev a) (φ.iso.pos x) =
      orientation kind flip * φ.scalar (f.μ e a x)

variable (dom : Domains φ U Y c Ω Ω')
  (hs : Faces φ U kind flip rev f f')
  (l : f.Align k p kind ct) (r : f'.Align k p' kind ct')
include dom hs l r

theorem weight {z} (hz : z ∈ Y) {a} (ha : a = 0 ∨ a ∈ f.plan.here z.1) :
    c • f'.weight (p'.iris k kind) (φ.freq rev a) (φ.lift c z) =
      φ.scalar (f.weight (p.iris k kind) a z) := by
  rcases ha with rfl | ha
  · simp [Focus.weight, l.dc, r.dc]
  rw [Focus.weight, Focus.weight, Finset.smul_sum, map_sum]
  have inv : Function.Involutive (channel kind flip) := by
    intro x; unfold channel; split
    · rfl
    · cases flip <;> cases x <;> rfl
  apply Eq.symm
  refine Fintype.sum_equiv inv.toPerm _ _ fun e => ?_
  exact (summand (orientation_sq kind flip) (fare g kind hz e)
    (hs z.1 (dom.proj hz) a ha e)).symm

variable [IntegrationTheory] [ClockTheory] [FocusTheory]

theorem device (h : NomMatch φ.iso U p.nom p'.nom) :
    DeviceMatch φ Y c rev Ω Ω'
      (f.guard k p kind Ω) (f'.guard k p' kind Ω')
      (f.device k p kind) (f'.device k p' kind) where
  χ _ hz := cut g kind hz
  M _ hz := traceM kind h (dom.proj hz)
  J {u u'} hu hu' hm := by
    have L := fun z (hz : z ∈ Y) => l.signal hu.admit.good (dom.phase.sub hz)
    have R := fun z (hz : z ∈ Y) => r.signal hu'.admit.good (dom.phase.mapsTo hz)
    refine WaveMatch.of_mode
      (fun z hz => (L z hz).periodic_J) (fun z hz => (L z hz).lifts_J)
      (fun z hz => (R z hz).periodic_J) (fun z hz => (R z hz).lifts_J)
      (fun a ha z hz => ?_)
    rw [(L z hz).mode ha, (R z hz).mode (φ.cartInt_freq_of rev ha),
      hm.mode (fun v hv => (L v hv).lifts) ha hz]
    by_cases hu0 : Clock.mode u a z = 0
    · simp [hu0]
    have hhere : a = 0 ∨ a ∈ f.plan.here z.1 := by
      by_cases h0 : a = 0
      · exact .inl h0
      · exact .inr ((L z hz).active ha h0 hu0)
    rw [map_mul, ← weight g dom hs l r hz hhere]
    rw [sq, pow_one, mul_smul_comm, smul_mul_assoc, smul_smul]

end Heater

end

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

open Pen

/-! ## Hard labels -/

namespace Map
variable (φ : Map) (j : Label)

/-- Label in the paired hard frequency. -/
def label : Label :=
  bif φ.star then -j else j

theorem label_label : φ.label (φ.label j) = j := by unfold label; cases φ.star <;> simp

theorem band_label : (φ.label j).band = φ.freq false j.band := by
  rw [label, freq, Bool.xor_false]; cases φ.star
  · rfl
  · exact Label.band_neg _

theorem label_eq_zero : φ.label j = 0 ↔ j = 0 := by
  rw [label]; cases φ.star <;> simp

theorem label_vertex : (φ.label j).Vertex ↔ j.Vertex := by
  rw [label]; cases φ.star
  · rfl
  · exact ⟨fun h => by simpa using h.neg, Label.Vertex.neg⟩

theorem label_half : (φ.label j).Half ↔ j.Half := by
  rw [label]; cases φ.star
  · rfl
  · exact ⟨fun h => by simpa using h.neg, Label.Half.neg⟩

theorem label_small (m) : (φ.label j).Small m ↔ j.Small m := by
  rw [label]; cases φ.star
  · rfl
  · simp [Label.Small]

theorem label_takes (s : Staff) (i) :
    s.Takes i (φ.label j) ↔ s.Takes i j := by
  rw [label]; cases φ.star
  · rfl
  · change s.Takes i (-j) ↔ _
    constructor <;> intro h hs <;> obtain ⟨n, hn⟩ := h hs <;>
      exact ⟨-n, by rw [Label.single_neg, ← hn]; try rw [neg_neg]⟩

theorem nib_label {s : Staff} (flip : Bool) (n : Nib s) :
    (nib φ flip n).label = φ.label n.label := by
  simp only [nib, Nib.label, label]
  cases φ.star
  · simp
  · rw [Bool.cond_true, ← Label.single_neg]
    cases n.neg <;> rfl

theorem rep_label {s : Staff} (p : Snap s K) (e i q) :
    p.rep e i (φ.label j) q = φ.scalar (p.rep e i j q) := by
  rw [label, scalar_apply]; cases φ.star
  · rfl
  · simp [Snap.rep, Label.canon_neg, Snap.copy, Snap.phase]

theorem wave_label (ch) :
    KC.wave ((φ.label j).band ⬝ᵥ ch) = φ.scalar (KC.wave (j.band ⬝ᵥ ch)) := by
  rw [label, scalar_apply]; cases φ.star
  · rfl
  · simp [Label.band_neg]

end Map

variable {φ : Map} {U : Set K4} {flip full : Bool} {k : Key}
  {s : Staff} {p p' : Snap s K} {h : SnapMatch φ U flip full k p p'}
  {e e' : Bool} {q q' : Spot}

namespace SpotPair
variable [SpotTheory] [ArcTheory] (m : SpotPair h e e' q q')
include m

theorem rep_label (i j) :
    p'.rep e' i (φ.label j) q' = φ.scalar (p.rep e i j q) := by
  rw [m.rep, Map.rep_label]

theorem baseScalar (i j ch) :
    p'.baseScalar e' i (φ.label j) ch q' = φ.scalar (p.baseScalar e i j ch q) := by
  simp only [Snap.baseScalar, m.rep_label, Map.wave_label, m.fringe, m.glow, m.badge_glow,
    map_mul, Map.scalar_ofK]

end SpotPair

theorem SnapMatch.hardFace_label [SpotTheory]
    (h : SnapMatch φ U flip full k p p') {x ct ct'} (hx : x ∈ U) (ht : Shift flip ct ct') (j cm) :
    p'.hardFace (φ.label j) (φ.iso.pos x) ct' cm ↔ p.hardFace j x ct cm := by
  rw [h.hardFace hx ht]
  simp only [Snap.hardFace, Map.label_takes]

open Axis Pen.Armor

/-! ## The paired posed pixel

We keep track of a possible reversal of the model momentum, as
well as complex conjugation. They go together on the hard axis;
on the mask, the reversal is in the *frequency factor* instead.
In both cases `J` picks up the motion but the volume factor needs
no sign: it uses the nominal-volume magnitude.
-/

namespace Torch

open SW.Rosen

/-- How the sheet geometry changes. -/
structure Geometry (φ : Map) (d d' : Armor.Sheet) : Prop where
  frame : d'.F = φ.iso.m * d.F
  inv : d'.iF = d.iF * φ.iso.mᵀ
  screen : d'.Γ = d.Γ
  g : d'.G = d.G
  pol : d'.pol = d.pol
  area : d'.area = d.area
  amp : d'.amp = d.amp
  volume : d'.ivol = d.ivol

theorem geometry [SpotTheory] [ArcTheory] (a : SpotPair h e e' q q') :
    Geometry φ (sheet p 0 e q) (sheet p' 0 e' q') := by
  have ip : (φ.iso.m)⁻¹ = φ.iso.mᵀ := Matrix.inv_eq_left_inv φ.iso.orth
  have po : (p'.wing e').pol q'.z q'.a = (p.wing e).pol q.z q.a := by
    rw [a.z, a.patch.pol]
  constructor <;>
    simp only [sheet, Wing.area, a.frame, a.screen, po, a.hit, h.nom.volume a.mem,
      clipMat_zero_floor, Matrix.mul_inv_rev, ip]

/-- Parity of moments. -/
structure Weigh (b : Bool) (m m' : Armor.Moment) : Prop where
  a : m'.a = Wing.sign b * m.a
  T : m'.T = (Wing.sign b : K) • m.T
  L : m'.L = (Wing.sign b : K) • m.L

theorem Weigh.refl (m : Armor.Moment) : Weigh false m m := by
  constructor <;> simp [Wing.sign]

theorem weigh (φ : Map) (t wt j) :
    Weigh φ.star (moments t wt j) (moments t wt (φ.label j)) := by
  rw [Map.label]
  cases φ.star
  · exact .refl _
  rw [Bool.cond_true]
  constructor
  · simp [moments, Label.canon_neg, momentA, counts, Wing.sign]
  · funext i
    simp [moments, Label.canon_neg, momentT, counts, Wing.sign]
  · apply Matrix.ext
    intro i j
    simp [moments, Label.canon_neg, momentL, counts, Wing.sign]

theorem press_neg (G a T L) :
    R.press G (-a : K) (-T) (-L) = -R.press G a T L := by
  unfold R.press
  funext i
  have hn : EE.pair G (-L) = -EE.pair G L := by
    simp only [EE.pair, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  fin_cases i <;> simp [vec, hn]

theorem gauge_neg (x : K) : gauge (-x) = -gauge x := by
  funext i
  fin_cases i <;> simp [gauge, vec]

namespace Geometry

variable {d d' : Armor.Sheet} (g : Geometry φ d d')
variable {m m' : Armor.Moment} {b : Bool} (w : Weigh b m m')

include g w

theorem pressure : d'.p m' = (Wing.sign b : K) • d.p m := by
  rw [Armor.Sheet.p, Armor.Sheet.p, g.g, w.a, w.T, w.L]
  cases b <;> simp [Wing.sign, press_neg]

theorem iq : d'.iq 0 m' = d.iq 0 m := by
  rw [Armor.Sheet.iq, Armor.Sheet.iq, SW.sq, SW.sq, g.g, g.pressure w, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_smul, Heater.signK, one_smul]

theorem v (shadow) :
    d'.v 0 m' shadow = (Wing.sign b : K) • d.v 0 m shadow := by
  rw [Armor.Sheet.v, Armor.Sheet.v]
  split
  · rw [g.iq w, g.g, g.pressure w, Matrix.mulVec_smul, smul_comm]
  · rw [w.a]
    cases b <;> simp [Wing.sign, gauge_neg]

omit g in
theorem b_eq (shadow) :
    Armor.Sheet.b 0 m' shadow = Wing.sign b * Armor.Sheet.b 0 m shadow := by
  rw [Armor.Sheet.b, Armor.Sheet.b]
  split
  · simp
  · rw [w.a]; cases b <;> simp [Wing.sign]

end Geometry

theorem cmat (φ : Map) (m : RM) : (KC.cmat m).map φ.scalar = KC.cmat m :=
  Heater.scalar_real φ m

theorem cvec (φ : Map) {x y : K4} {c : K} (e : y = c • x) :
    KC.cvec y = (c : KC) • (φ.scalar ∘ KC.cvec x) := by
  rw [e]
  funext i
  change ((c * x i : K) : KC) = c * φ.scalar (x i)
  rw [Map.scalar_ofK, KC.ofK_mul]

theorem n1 (φ : Map) (b : Bool) {ν ν' : K}
    (eq : ν' = Wing.sign (xor φ.star b) * ν) :
    KC.I / KC.ofK ν' = ((Wing.sign b : K) : KC) * φ.scalar (KC.I / KC.ofK ν) := by
  rw [eq, Map.scalar_apply]
  cases φ.star <;> cases b <;> simp [Wing.sign, neg_div, div_neg]

theorem n2 (φ : Map) (b : Bool) {ν ν' : K}
    (eq : ν' = Wing.sign (xor φ.star b) * ν) :
    ((KC.ofK ν') ^ 2)⁻¹ = φ.scalar (((KC.ofK ν) ^ 2)⁻¹) := by
  rw [eq]
  cases xor φ.star b <;> simp [Wing.sign]

theorem Geometry.pixel {d d' : Armor.Sheet} (g : Geometry φ d d')
    {m m'} {b : Bool} (w : Weigh b m m') {ν ν' : K}
    (eq : ν' = Wing.sign (xor φ.star b) * ν) (β vel shadow) :
    PixelPair φ (Wing.sign b : K)
      (d.pixel 0 β ν vel m shadow) (d'.pixel 0 β ν' vel m' shadow) := by
  have eh : d'.h vel = d.h vel := by
    rw [Armor.Sheet.h, Armor.Sheet.h, g.pol, g.screen]
  constructor
  · exact Heater.signC _
  · dsimp only [Armor.Sheet.pixel]
    rw [cmat, g.frame, mul_assoc]
    exact Heater.ofK_mul _ _
  · dsimp only [Armor.Sheet.pixel]
    rw [cmat, g.inv, ← mul_assoc]
    exact Heater.ofK_mul _ _
  · exact (Map.scalar_ofK ..).symm
  · exact (Map.scalar_ofK ..).symm
  · simp only [Armor.Sheet.pixel, cmat, g.screen]
  · simp only [Armor.Sheet.pixel, cmat, g.g]
  · exact cvec φ (g.pressure w)
  · exact cvec φ (g.v w shadow)
  · simp only [Armor.Sheet.pixel, Map.scalar_ofK, g.iq w]
  · intro j; simp only [Armor.Sheet.pixel, eh, cmat]
  · simp only [Armor.Sheet.pixel, Map.scalar_ofK, g.amp]
  · simp only [Armor.Sheet.pixel, Map.scalar_ofK, g.area]
  · dsimp only [Armor.Sheet.pixel]
    rw [Map.scalar_ofK, Geometry.b_eq w, KC.ofK_mul]
  · simp only [Armor.Sheet.pixel, Map.scalar_ofK, g.volume]
  · exact n1 _ _ eq
  · exact n2 _ _ eq

end Torch

/-! ## Hard pixel -/

open Torch

theorem Map.column_label (φ : Map) (j) :
    Flavor.column (φ.label j) = Flavor.column j := by
  rw [Map.label]; cases φ.star
  · rfl
  · exact Flavor.column_neg _

theorem weigh_conserved (φ : Map) (m : Mill s K) (i j) :
    Weigh φ.star ((Flavor.hard i j).conserved m)
      ((Flavor.hard i (φ.label j)).conserved m) :=
  weigh ..

namespace SpotPair
variable [SpotTheory] [ArcTheory] (a : SpotPair h e e' q q')
include a

theorem weigh_model (i j) :
    Weigh φ.star ((Flavor.hard i j).model p e q)
      ((Flavor.hard i (φ.label j)).model p' e' q') := by
  unfold Flavor.model
  by_cases hv : j.Vertex <;> simp only [Flavor.secular, Map.label_vertex, hv, ↓reduceIte]
  · simp only [Flavor.adjusted, h.mill, a.weights]
    exact weigh ..
  · rw [h.mill]
    exact weigh_conserved ..

theorem hPixelPair (i j) :
    PixelPair φ (Wing.sign φ.star : K)
      (hPixel p e i j q) (hPixel p' e' i (φ.label j) q') := by
  simp only [hPixel, Flavor.pixel, Flavor.β, Flavor.ν, Flavor.vel, Flavor.shadow, h.mill,
    Map.label_half, Map.column_label]
  exact (geometry a).pixel (a.weigh_model i j) (by simp [Wing.sign]) _ _ _

theorem oscillatePair (i j) :
    PulsePair φ
      (oscillate (hPixel p e i j q) j (p.rep e i j q))
      (oscillate (hPixel p' e' i (φ.label j) q') (φ.label j) (p'.rep e' i (φ.label j) q')) := by
  unfold oscillate
  by_cases hv : j.Vertex <;>
    simp only [Map.label_vertex, a.rep_label, ← map_inv₀, hv, ↓reduceIte]
  · exact (a.hPixelPair i j).along.tone _ _
  · exact (a.hPixelPair i j).virtual

end SpotPair

theorem Map.hLamp_label (φ : Map) (m : Mill s K) (i j) :
    hLamp m i (φ.label j) = φ.scalar (hLamp m i j) := by
  rw [hLamp, hLamp, lamp, lamp, (weigh_conserved φ m i j).a]
  -- Both frequency factors fixed here
  simp only [Flavor.ν, Flavor.β, Map.scalar_apply]
  cases φ.star <;> simp [Wing.sign, map_ofNat]

/-! ## Mask unit pixel and frequency -/

theorem Map.mask_freq (φ : Map) (a : Clock (Fin 1)) :
    φ.freq false a 0 = Wing.sign φ.star * a 0 := by
  rw [Map.freq, Bool.xor_false]
  cases φ.star <;> simp [Wing.sign]

theorem Map.mLamp_freq (φ : Map) (m : Mill s K) (a : Clock (Fin 1)) :
    mLamp m / KC.ofK (φ.freq false a 0) = φ.scalar (mLamp m / KC.ofK (a 0)) := by
  rw [mLamp, lamp, Map.mask_freq, Map.scalar_apply]
  cases φ.star <;> simp [Wing.sign, map_ofNat, neg_div, div_neg]

namespace Torch

theorem shift (d : Armor.Sheet) (β ν j vel m shadow) :
    (d.pixel 0 β ν vel m shadow).shift (KC.ofK j)⁻¹ =
      d.pixel 0 β (j * ν) vel m shadow := by
  simp only [Pixel.shift, Armor.Sheet.pixel, KC.ofK_mul]
  congr 1
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_left_comm]
  · rw [mul_pow, mul_inv, inv_pow]

end Torch

namespace SpotPair
variable [SpotTheory] [ArcTheory] (a : SpotPair h e e' q q')
include a

theorem maskPair (j : Clock (Fin 1)) :
    PulsePair φ
      ((mPixel p e q).along.shift (KC.ofK (j 0))⁻¹)
      ((mPixel p' e' q').along.shift (KC.ofK (φ.freq false j 0))⁻¹) := by
  rw [← Pixel.shift_along, ← Pixel.shift_along]
  simp only [mPixel, Flavor.pixel, Flavor.model_mask, h.mill, Torch.shift]
  exact ((geometry a).pixel (.refl _) (by rw [Map.mask_freq, Bool.xor_false, mul_assoc])
    _ _ _).along

end SpotPair

/-! ## Bases -/

theorem PixelPair.thread {d d'} {ε} (w : PixelPair φ ε d d') (i) :
    thread d' i = φ.mat (thread d i) := by
  rw [Armor.thread, Armor.thread, w.amp, w.h, PixelPair.map_smul_mat, w.back]

theorem SpotPair.ribbon [SpotTheory] [ArcTheory] {n : Nib s}
    (a : SpotPair h n.wing (xor n.wing flip) q q') :
    ribbon p' (nib φ flip n) q' = φ.mat (ribbon p n q) := by
  rw [Armor.ribbon, Armor.ribbon, weave, weave, Map.nib_label, h.mill]
  exact (a.hPixelPair n.lane n.label).thread _

namespace Torch

/-- Pointwise spot equations used for the hard seeds. -/
structure PageRule (p : Snap s K) (x : K4) (ct cm : K) (ch : Clock (Fin 23)) (r : Page s) :
    Prop where
  zero (n : Nib s) : n.Active → ¬p.hardFoot n.wing n.lane x ct cm → (r n).base = 0
  here (n : Nib s) : n.Active → ∀ q, p.fit n.wing x ct cm q → p.live n.wing n.lane q →
    (r n).base = p.baseScalar n.wing n.lane n.label ch q • ribbon p n q ∧
    (r n).Matches (p.record n.wing n.lane q)

variable [SpotTheory] [ArcTheory] {r r' : Page s}
  {f f' : Ink K KC} {x : K4} {ct ct' cm : K} {ch : Clock (Fin 23)}

variable (h) (hx : x ∈ U) (ht : Shift flip ct ct')
  (hl : PageRule p x ct cm ch r)
  (hr : PageRule p' (φ.iso.pos x) ct' cm ch r')
  (hf : p.Periodic f) (hf' : p'.Periodic f')
  (hi : InkMatch φ U (k.w 20000) flip full p.stave p'.stave s f f')
include h hx ht hl hr hf hf' hi

theorem page_nib (n : Nib s) (hn : n.Active) :
    (r' (nib φ flip n)).base = φ.mat (r n).base ∧
    ((r n).base ≠ 0 →
      SamplePair φ f f' n.wing (xor n.wing flip) n.lane (r n) (r' (nib φ flip n))) := by
  by_cases hs : p.hardFoot n.wing n.lane x ct cm
  · obtain ⟨q, e, m⟩ := hs
    obtain ⟨q', a⟩ := h.root_left rfl m.1 (by rwa [← e.1])
    obtain ⟨bl, gl⟩ := hl.here n hn q e m
    obtain ⟨br, gr⟩ := hr.here (nib φ flip n) hn q'
      ((a.fit_iff ht ..).mpr e) ((a.live_iff _).mpr m)
    constructor
    · rw [br, bl, a.ribbon, Map.nib_label, Map.mat_smul, ← a.baseScalar]
      rfl
    · exact fun _ => (a.record_pair hi n.lane).congr hf hf' gl gr
  · rw [hl.zero n hn hs, hr.zero (nib φ flip n) hn
      ((h.hardFoot rfl hx ht n.lane cm).not.mpr hs), map_zero]
    exact ⟨rfl, fun h => (h rfl).elim⟩

theorem emission {σ : Type} {w w' : Coin s.size → σ} {π : Equiv.Perm σ} {d d' : Drum KC}
    (hs : StampMatch φ π w w') (hd : DrumMatch φ flip d d') (j) :
    r'.emit 0 d' f' w' (perm π j) = φ.mat (r.emit 0 d f w j) :=
  emit_pair hs hd
    (fun n hn => (page_nib h hx ht hl hr hf hf' hi n hn).1)
    (fun n hn => (page_nib h hx ht hl hr hf hf' hi n hn).2) _

end Torch

/-! ## Finding paired roots -/

theorem Map.active_label (φ : Map) (tests) (j) :
    Active tests (φ.label j) ↔ Active tests j := by
  simp only [Active, Ne, Map.label_eq_zero, Map.label_small]

theorem Map.alive_freq (φ : Map) (k) (j : Clock (Fin 1)) :
    Alive k (φ.freq false j 0) ↔ Alive k (j 0) := by
  rw [freq, Bool.xor_false]; cases φ.star
  · rfl
  · have hn : IntK (-(j 0)) ↔ IntK (j 0) := ⟨fun h => by simpa using h.neg, IntK.neg⟩
    simp [Alive, hn]

namespace Torch

/-- A spot to use with a hard frequency. -/
structure HSpot (p : Snap s K) (ct cm : K) (e : Bool) (q : Spot)
    (i : s.Lane) (j : Label) : Prop where
  active : Active p.mill.tests j
  takes : s.Takes i j
  live : p.live e i q
  tile : IntK (ct - p.clkT e q)
  mask : IntK (cm - p.clkM e q)

/-- A spot to use with a mask frequency. -/
structure MSpot (p : Snap s K) (ct : K) (e : Bool) (q : Spot) : Prop where
  face : p.face e q
  tile : IntK (ct - p.clkT e q)

variable {ct ct' cm : K}
variable (h)

theorem HSpot.partner (ht : Shift flip ct ct') {i j}
    (a : SpotPair h e e' q q') (z : HSpot p ct cm e q i j) :
    HSpot p' ct' cm e' q' i (φ.label j) :=
  ⟨by rw [Map.active_label, h.mill]; exact z.active,
    (Map.label_takes ..).mpr z.takes, (a.live_iff _).mpr z.live,
    (a.clkT_iff ht).mpr z.tile, (a.clkM_iff cm).mpr z.mask⟩

theorem MSpot.partner (ht : Shift flip ct ct')
    (a : SpotPair h e e' q q') (z : MSpot p ct e q) :
    MSpot p' ct' e' q' :=
  ⟨a.face_iff.mpr z.face, (a.clkT_iff ht).mpr z.tile⟩

theorem h_here (k : Key) (p : Snap s K) (ct cm) (x) (c) :
    c ∈ (hPlan k p ct cm).here x ↔
      ∃ j, Active p.mill.tests j ∧ c = j.band ∧ p.hardFace j x ct cm := by
  change (Axis.Plan.Has _ _ ∧ _) ↔ _
  rw [hPlan_has]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, g⟩
    rw [hPlan_face] at g
    exact ⟨j, hj, rfl, g⟩
  · rintro ⟨j, hj, rfl, g⟩
    rw [hPlan_face]
    exact ⟨⟨j, hj, rfl⟩, g⟩

theorem m_here (k : Key) (p : Snap s K) (ct) (x) (c) :
    c ∈ (mPlan k p ct).here x ↔ Alive k (c 0) ∧ p.maskFace x ct := by
  change (Axis.Plan.Has _ _ ∧ _) ↔ _
  rw [mPlan_has]
  rfl

variable [SpotTheory] (ht : Shift flip ct ct') {x : K4} (hx : x ∈ U)
include h ht hx

theorem h_roots {c} (a : c ∈ (hPlan k p ct cm).here x ∨
      φ.freq false c ∈ (hPlan k p' ct' cm).here (φ.iso.pos x)) :
    ∃ j : Label, ∃ e i q q', RootPair h e (xor e flip) q q' ∧
      c = j.band ∧ x = p.hit e q ∧ HSpot p ct cm e q i j := by
  have l : c ∈ (hPlan k p ct cm).here x := by
    rcases a with a | a
    · exact a
    rw [h_here] at a ⊢
    obtain ⟨j, ha, he, hf⟩ := a
    rw [h.mill] at ha
    refine ⟨φ.label j, (φ.active_label ..).mpr ha, ?_, ?_⟩
    · rw [Map.band_label, ← he, Map.freq_freq]
    · rwa [← h.hardFace_label hx ht, Map.label_label]
  rw [h_here] at l
  obtain ⟨j, ha, he, e, i, hi, q, ⟨rfl, hb, hc⟩, hl⟩ := l
  obtain ⟨q', a⟩ := h.root_left rfl hl.1 hx
  exact ⟨j, e, i, q, q', a, he, rfl, ha, hi, hl, hb, hc⟩

theorem m_roots {c} (a : c ∈ (mPlan k p ct).here x ∨
      φ.freq false c ∈ (mPlan k p' ct').here (φ.iso.pos x)) :
    ∃ e q q', RootPair h e (xor e flip) q q' ∧
      Alive k (c 0) ∧ x = p.hit e q ∧ MSpot p ct e q := by
  rw [m_here, m_here, h.maskFace hx ht, Map.alive_freq, or_self] at a
  obtain ⟨al, e, q, rfl, hb, hf⟩ := a
  obtain ⟨q', a⟩ := h.root_left rfl hf hx
  exact ⟨e, q, q', a, al, rfl, hf, hb⟩

end Torch

/-! ## Responses at paired roots -/

namespace Torch

/-- Pointwise calibration used here; `P` is the ideal pulse. -/
structure Response (p : Snap s K) (e : Bool) (q : Spot) (b : Button) (P : Pulse KC) : Prop where
  send (o) {y : MF} : Lifts y →
    Lifts (fun t => (b.pulse e q.z (q.slide t).a).send o (y (p.hit e (q.slide t))))
  op (o) {y : MF} : Lifts y →
    b.op o y (p.hit e q) =
      ((p.wing e).fringe q.a : KC) •
      Pulse.eval (fun t => b.pulse e q.z (q.slide t).a) (p.wing e) q.l o
        (fun t => y (p.hit e (q.slide t))) q.r
  pulse : b.pulse e q.z q.a = P

theorem Response.of_button {b : Button} {cut} {P}
    (w : b.stave.wing e = p.wing e) (law : b.Law) (onBox : b.On cut)
    (allowed : b.stave.Allows b.clk cut e q.z q.a) (pulse : b.pulse e q.z q.a = P) :
    Response p e q b P where
  send o _ hy := by unfold Snap.hit; rw [← w]; exact law.send _ _ _ o hy
  op o _ hy := by unfold Snap.hit; rw [← w]; exact law.formula onBox allowed hy o
  pulse := pulse

/-- Pixel and light equations used here. -/
structure Rule (k : Key) (p : Snap s K) : Prop where
  hard {ct cm e q i j} : HSpot p ct cm e q i j →
    Response p e q (hButton p ct cm j.band)
      (oscillate (hPixel p e i j q) j (p.rep e i j q))
  mask {ct e q} {c : Clock (Fin 1)} : MSpot p ct e q → Alive k (c 0) →
    Response p e q (mButton p ct c) ((mPixel p e q).along.shift (KC.ofK (c 0))⁻¹)
  hard_light {ct cm e q i j} : HSpot p ct cm e q i j → ∀ o,
    hLight p ct cm o j.band (p.hit e q) = if o = e then hLamp p.mill i j else 0
  mask_light {ct e q} {c : Clock (Fin 1)} : MSpot p ct e q → Alive k (c 0) → ∀ o,
    mLight p ct o c (p.hit e q) = if o = e then mLamp p.mill / KC.ofK (c 0) else 0

end Torch

namespace RootPair
variable [SpotTheory] (a : RootPair h e e' q q')
include a

theorem latch : (p'.wing e').latch q'.l = (p.wing e).latch q.l :=
  funext fun t => a.hinge_slide t

theorem spot_pass {t} (ht : (p.wing e).Pass q.l q.r t) :
    SpotPair h e e' (q.slide t) (q'.slide t) := by
  rcases ht with rfl | ht
  · have he : q'.slide q.r = q' := by rw [← a.ruling]; rfl
    rw [he]
    exact a.toSpotPair
  · apply a.slide (.inl ?_)
    have b := hinge_mem h.left e (q.slide t).a
    rcases ht with ht | ht
    · exact .inr ⟨ht.1.le, lt_of_le_of_ne b.1 ht.2.symm⟩
    · exact .inl ⟨ht.1.le, lt_of_le_of_ne b.2 ht.2⟩

variable [ShadeTheory]

theorem face_pass {t} (ht : (p.wing e).Pass q.l q.r t) :
    p.face e (q.slide t) := by
  obtain ⟨_, api⟩ := hasSpotAPI h.left
  exact api.rich.face_pass a.face ht

omit a in
theorem channel (hp : p.Ready k) (hf : p.face e q) :
    (p.wing e).Channel q.l := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  apply (api.rich.pen e).channel
  exact lt_of_lt_of_le (by norm_num) (Flash.of_face hf).shine

open Torch
variable [RingTheory]

/-- The motion stays in the paired aperture; we can use pointwise pulse
equations for both the root response and the stream along the whole
pass. In particular this handles any endpoints in the oscillator
primitive without having to project one wing's integration bounds onto
another. -/
theorem op {P P' : Pulse KC} {b b' : Button}
    (l : Response p e q b P) (r : Response p' e' q' b' P')
    (pairs : ∀ t, p.face e (q.slide t) → SpotPair h e e' (q.slide t) (q'.slide t) →
      PulsePair φ (b.pulse e q.z (q.slide t).a) (b'.pulse e' q'.z (q'.slide t).a))
    {y y' : MF} (ly : Lifts y) (ly' : Lifts y') (hy : FieldMatch φ U y y') (o) :
    b'.op o y' (φ.iso.pos (p.hit e q)) = φ.mat (b.op o y (p.hit e q)) := by
  rw [← a.hit, r.op o ly', l.op o ly, a.fringe, a.ruling, Map.mat_smul, Map.scalar_ofK]
  refine congrArg (_ • ·) ?_
  apply PulsePair.eval (channel h.left a.face) (channel h.right a.face')
  · exact l.send o ly
  · exact r.send o ly'
  intro t ht
  have hp : (p.wing e).Pass q.l q.r t := by
    rcases ht with ht | ht
    · exact ht
    · rwa [Wing.Pass, a.latch] at ht
  have m := a.spot_pass hp
  refine ⟨(congrFun a.latch t).symm, ?_, ?_, pairs t (a.face_pass hp) m⟩
  · rw [Wing.tick, Wing.tick, a.latch]
  · rw [m.hit]
    exact hy m.mem

end RootPair

namespace Torch

theorem HSpot.move {ct cm i j} (z : HSpot p ct cm e q i j) {t}
    (hf : p.face e (q.slide t)) :
    HSpot p ct cm e (q.slide t) i j :=
  ⟨z.active, z.takes, ⟨hf, z.live.2⟩, z.tile, z.mask⟩

variable [SpotTheory] (h) (l : Rule k p) (r : Rule k p')
  {ct ct' : K} (ht : Shift flip ct ct')
include h l r ht

section
variable [ArcTheory] [ShadeTheory] [RingTheory]

theorem hard_kernel (cm) (o) :
    KernelMatch φ U false (hPlan k p ct cm) (hPlan k p' ct' cm)
      (fun c => (hButton p ct cm c).op o)
      (fun c => (hButton p' ct' cm c).op o) := by
  intro c _ y y' ly ly' hy x hx here
  obtain ⟨j, e, i, q, q', a, rfl, rfl, z⟩ := h_roots h ht hx here
  rw [← Map.band_label]
  refine a.op (l.hard z) (r.hard (z.partner h ht a.toSpotPair)) ?_ ly.lifts ly'.lifts hy _
  intro t hf m
  have zl := z.move hf
  have zr := zl.partner h ht m
  rw [show q.z = (q.slide t).z from rfl, show q'.z = (q'.slide t).z from rfl,
    (l.hard zl).pulse, (r.hard zr).pulse]
  exact m.oscillatePair i j

theorem mask_kernel (o) :
    KernelMatch φ U false (mPlan k p ct) (mPlan k p' ct')
      (fun c => (mButton p ct c).op o)
      (fun c => (mButton p' ct' c).op o) := by
  intro c _ y y' ly ly' hy x hx here
  obtain ⟨e, q, q', a, al, rfl, z⟩ := m_roots h ht hx here
  have al' := (φ.alive_freq ..).mpr al
  refine a.op (l.mask z al) (r.mask (z.partner h ht a.toSpotPair) al') ?_ ly.lifts ly'.lifts hy _
  intro t hf m
  have zl : MSpot p ct e (q.slide t) := ⟨hf, z.tile⟩
  have zr := zl.partner h ht m
  rw [show q.z = (q.slide t).z from rfl, show q'.z = (q'.slide t).z from rfl,
    (l.mask zl al).pulse, (r.mask zr al').pulse]
  exact m.maskPair c

end

theorem hard_light (cm) {x c} (hx : x ∈ U)
    (here : c ∈ (hPlan k p ct cm).here x ∨
      φ.freq false c ∈ (hPlan k p' ct' cm).here (φ.iso.pos x)) (o) :
    hLight p' ct' cm (xor o flip) (φ.freq false c) (φ.iso.pos x) =
      φ.scalar (hLight p ct cm o c x) := by
  obtain ⟨j, e, i, q, q', a, rfl, rfl, z⟩ := h_roots h ht hx here
  have same : xor o flip = xor e flip ↔ o = e := by cases o <;> cases e <;> cases flip <;> decide
  rw [← Map.band_label, ← a.hit, r.hard_light (z.partner h ht a.toSpotPair),
    l.hard_light z, h.mill]
  simp only [same]
  split
  · exact Map.hLamp_label ..
  · exact (map_zero _).symm

theorem mask_light {x c} (hx : x ∈ U)
    (here : c ∈ (mPlan k p ct).here x ∨
      φ.freq false c ∈ (mPlan k p' ct').here (φ.iso.pos x)) (o) :
    mLight p' ct' (xor o flip) (φ.freq false c) (φ.iso.pos x) =
      φ.scalar (mLight p ct o c x) := by
  obtain ⟨e, q, q', a, al, rfl, z⟩ := m_roots h ht hx here
  have same : xor o flip = xor e flip ↔ o = e := by cases o <;> cases e <;> cases flip <;> decide
  rw [← a.hit, r.mask_light (z.partner h ht a.toSpotPair) ((φ.alive_freq ..).mpr al),
    l.mask_light z al, h.mill]
  simp only [same]
  split
  · exact Map.mLamp_freq ..
  · exact (map_zero _).symm

end Torch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
