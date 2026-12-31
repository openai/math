module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Spike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet.SecondCircleJet

/-!
# Exterior WKB: circle operator, evaluation and transports

For slow metric b and profile V(x, θ) at phase kφ(x), package just the
necessary jets in a finite-dimensional `Rake`. Evaluate reduced residual F.
Subtract the singular principal term (Eik(b) times k, normalizer and Vθθ).
By the inverse-difference formula, result `strike` is an elementary smooth
function of this jet and 1/k.

`impact`, `live_F`, `Neat.shifted`: evaluation to space-time. `diagonal`:
linearizing strike gives slow PDE + transport on the θ derivative.
Codenames around the two defect
operators: `song` (circle after subtraction) is the wave part we want to
improve; it drives oscillatory transport syntactically just like the forcing
in a music/drum metaphor. `stem` (eikonal) controls the phase. Angle "jets"
here mean the pair of phase derivatives. A "rake" gathers up all the jet data;
a "note" jet is for the oscillating part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Extensions

open Set _root_.Filter
open scoped Topology

open Cyl ER Robust.Train

abbrev PhaseJet := X 4 × Mat 4

def angleJet (φ : ScalF) (x : X 4) : PhaseJet :=
  (grad4 φ x, hes4 φ x)

abbrev Harm := Ten ℝ × Four (Ten ℝ)

/-- Profile jets: slow derivatives, θ and mixed derivatives, and two θ derivatives. -/
abbrev NoteJet := (Inp ℝ × Harm) × Ten ℝ

/-- ((background+settings jet, phase derivatives), 1/k, profile jet). -/
abbrev Rake := (Inp ℝ × PhaseJet) × (ℝ × NoteJet)

def uu (g : Ten ℝ) : Mat 4 := Mat.inv (unpack g)

namespace Rake

/-- Cross terms from differentiating the phase. -/
def kick (h : PhaseJet) (y : Harm) : Inp ℝ :=
  Inp.mk 0 (fun i => h.1 i • y.1) (fun i j =>
    h.2 i j • y.1 + h.1 i • y.2 j + h.1 j • y.2 i) 0

/-- All contributions except the twice-fast Hessian. -/
def reduced (p : Rake) : Inp ℝ :=
  p.1.1 + p.2.1 • p.2.2.1.1 + kick p.1.2 p.2.2.1.2

def tail (p : Rake) : ℝ :=
  normalizer p.reduced.g *
    Mat.bil ((uu p.reduced.g).mm
      (Mat.mm (unpack p.2.2.1.1.g) (uu p.1.1.g)))
      p.1.2.1 p.1.2.1

/-- Circle operator after subtracting a pure eikonal residual. -/
def strike (p : Rake) : Ten ℝ :=
  p.reduced.localF - p.tail • p.2.2.2

lemma kick_zero (h : PhaseJet) : kick h 0 = 0 := by
  ext i; cases i <;> simp [kick, Inp.mk]

lemma kick_smul (h : PhaseJet) (a : ℝ) (y : Harm) :
    kick h (a • y) = a • kick h y := by
  ext i; cases i <;> simp [kick, Inp.mk] <;> ring

lemma strike_null (p : Rake) (hy : p.2.2.1.2 = 0) (hz : p.2.2.1.1 = 0) :
    p.strike = p.1.1.localF := by
  have h0 : (unpack (Inp.g 0) : Mat 4) = 0 := rfl
  simp [strike, tail, reduced, hz, hy, kick_zero, h0, Mat.zero_mm, Mat.mm_zero, Mat.bil]

def mute (j : Inp ℝ) (h : PhaseJet) : Rake := ((j, h), 0)

/-- Differential at quiet jet (where `k⁻¹` is set to 0 and there is no profile).
Split direction into two parts a,b so tails vanish identically on either line:
in a, keep the final argument (two-θ) zero; in b, profile value zero. -/
lemma strike_deriv {j : Inp ℝ} {h : PhaseJet} (ht : Temporal (unpack j.g))
    (hf : DifferentiableAt ℝ strike (mute j h)) (e : Rake) :
    fderiv ℝ strike (mute j h) e =
      j.linF j.u j.r e.1.1 + j.linF j.u j.r (kick h e.2.2.1.2) := by
  let m := mute j h
  let a : Rake := ((e.1.1, 0), (0, (e.2.2.1, 0)))
  let b : Rake := ((0, e.1.2), (e.2.1, (0, e.2.2.2)))
  let i := e.1.1 + kick h e.2.2.1.2
  have ga : (fun t : ℝ => strike (m+t • a)) = (fun t => (j+t • i).localF) := by
    ext1 t
    simp [strike, reduced, m, a, mute, i, kick_smul, smul_add, add_assoc]
  have gb : (fun t : ℝ => strike (m+t • b)) = (fun _ => j.localF) := by
    ext1 t
    rw [strike_null] <;> simp [m, b, mute]
  have hg := Inp.good_of_temporal (j := j) ht
  have hd := (Inp.localF_cAt hg).differentiableAt (by simp)
  have he : a + b = e := by simp [a, b]
  conv_lhs => rw [← he, map_add, ← (hf.along_line a).deriv, ← (hf.along_line b).deriv]
  change deriv (fun t => strike (m+t • a)) (0:ℝ) +
    deriv (fun t => strike (m+t • b)) (0:ℝ) = _
  rw [ga, gb, (hd.along_line _).deriv, deriv_const, add_zero]
  rw [← Inp.fderiv_localF hg, ← Inp.fderiv_localF hg, ← map_add]

lemma reduced_g (p : Rake) :
    p.reduced.g = p.1.1.g + p.2.1 • p.2.2.1.1.g := by
  unfold reduced
  exact add_zero _

def addH (j : Inp ℝ) (u : X 4) (B : Ten ℝ) (k : ℝ) : Inp ℝ :=
  Inp.mk j.g j.p (fun i a => j.q i a + (k*u i*u a) • B) j.data

private lemma addH_kick (j : Inp ℝ) (u : X 4) (B : Ten ℝ) (k : ℝ) :
    addH j u B k = Spike.kick j u (k • B) := by
  funext n
  cases n with
  | q i a n =>
    change (j.q i a + _) n = (j.q i a + (u i*u a) • k • B) n
    rw [smul_smul, mul_comm _ k, mul_assoc]
  | _ => exact (add_zero _).symm

lemma inverse_change {a b v : Ten ℝ} {k : ℝ} (hk : 0 < k)
    (ha : Mat.det (unpack a) ≠ 0) (hb : Mat.det (unpack b) ≠ 0)
    (he : b = a + k⁻¹ • v) (u : X 4) :
    ((uu b).mm (Mat.mm (unpack v) (uu a))).bil u u =
      k * ((uu a).bil u u - (uu b).bil u u) := by
  have hv : v = k • (b-a) := by rw [he, add_sub_cancel_left, smul_smul,
    mul_inv_cancel₀ hk.ne', one_smul]
  have hv' : unpack v = k • (unpack b - unpack a) := by rw [hv]; rfl
  unfold uu
  rw [hv', Mat.smul_mm, Mat.sub_mm, Mat.mm_smul, Mat.mm_sub, Mat.mm_inv ha,
    ← Mat.mm_assoc, Mat.inv_mm_self hb]
  simp [Mat.sub_bil]

def shell (p : Rake) : ℝ :=
  (uu p.1.1.g).bil p.1.2.1 p.1.2.1

def beat (p : Rake) : Ten ℝ :=
  normalizer p.reduced.g • p.2.2.2

lemma impact (p : Rake) {k : ℝ} (hk : 0 < k) (h : p.2.1 = k⁻¹)
    (ha : Temporal (unpack p.1.1.g))
    (hb : Temporal (unpack p.reduced.g)) :
    (addH p.reduced p.1.2.1 p.2.2.2 k).localF =
      p.strike + (k * p.shell) • p.beat := by
  rw [addH_kick, Spike.kick_F hb, show Spike.sympat p.reduced.g =
    normalizer p.reduced.g • uu p.reduced.g from Spike.sympat_norm hb, Mat.smul_bil, smul_eq_mul]
  have e := p.reduced_g
  rw [h] at e
  unfold strike beat tail shell
  rw [inverse_change hk
    (Inp.good_of_temporal (j := p.1.1) ha).1
    (Inp.good_of_temporal (j := p.reduced) hb).1 e]
  module

end Rake

/-! ## The equation on the circle -/

def xword (i : Fin 4) : Fin 4 ⊕ Unit := Sum.inl i
def θword : Fin 4 ⊕ Unit := Sum.inr ()

def notes (V : X 4 × ℝ → Ten ℝ) (z : X 4 × ℝ) : NoteJet :=
  ((Inp.mk (V z)
    (fun i => pd (xword i) V z)
    (fun i j => pd (xword i) (pd (xword j) V) z) 0,
    pd θword V z,
    fun i => pd (xword i) (pd θword V) z),
  pd θword (pd θword V) z)

namespace Field

abbrev Air := X 4 × ℝ → Ten ℝ

def rake (s : Frozen) (k : ℝ) (b : TenF) (φ : ScalF) (V : Air)
    (z : X 4 × ℝ) : Rake :=
  ((s.input b z.1, angleJet φ z.1), k⁻¹, notes V z)

open CircleJet

private lemma live_F (s : Frozen) {b : TenF} {φ : ScalF} {V : Air} {k δ : ℝ} {x : X 4}
    (hk : 0 < k) (hb : CAt 2 b x)
    (hp : CAt 2 φ x) (hv : CAt 2 V (turned k φ δ x))
    (ha : Temporal (tensor b x)) (ht : Temporal (tensor (live b k⁻¹ k φ V δ) x)) :
    let p := rake s k b φ V (turned k φ δ x)
    s.F (live b k⁻¹ k φ V δ) x = p.strike + (k * p.shell) • p.beat := by
  intro p
  change (s.input (live b k⁻¹ k φ V δ) x).localF = _
  have eq : p.reduced.g = live b k⁻¹ k φ V δ x := p.reduced_g
  rw [← p.impact hk rfl ha (by rw [eq]; exact ht)]
  congr 1
  have e0 : p.reduced.data = s.data x := by
    change s.data x + k⁻¹ • (0 : Data ℝ) + 0 = _
    simp
  have h := inv_mul_cancel₀ hk.ne'
  have e1 := live_first h (hb.lower (by decide)) (hp.lower (by decide)) (hv.lower (by decide))
  have e2 := live_second h hb hp hv
  funext slot
  cases slot with
  | g i => exact congrFun eq.symm i
  | p j i => exact congrFun (e1 j) i
  | q j k i => exact congrFun (e2 j k) i
  | data i => exact congrFun e0.symm i

end Field

namespace Loom

def rake (l : Loom) (k : ℝ) (c : Cloth) (t : Tube) :=
  Field.rake (l.frozen c.b) k c.b (c.φ t) (c.V t)

/-- Graft of `strike` using the WKB pattern's actual jets; takes a circle argument. -/
def song (l : Loom) (k : ℝ) (c : Cloth) : X 4 × ℝ → Ten ℝ :=
  Function.uncurry <| l.graft (fun x _ => l.law.F c.b x)
    (fun t x z => (l.rake k c t (x, z)).strike)

end Loom

lemma notes_congr {U V : Field.Air} {z} (h : U =ᶠ[𝓝 z] V) :
    notes U z = notes V z := by
  simp only [notes, h.eq_of_nhds, pd_congr _ h, pd_congr _ (pd_congr_ev _ h)]
lemma Dark.notes {V : Field.Air} {x : X 4} (h : Dark V x) (z : ℝ) :
    notes V (x, z) = 0 := by
  have hg : V =ᶠ[𝓝 (x, z)] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually h] with y hy
    exact hy y.2
  rw [notes_congr hg]
  have hc i : pd i (fun _ : X 4 × ℝ => (0 : Ten ℝ)) = fun _ => 0 :=
    funext fun _ => pd_const ..
  simp only [Weaving.notes, hc]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i; cases i <;> rfl

lemma Dark.strike {V : Field.Air} {x : X 4} (h : Dark V x) (z : ℝ) (s k b φ) :
    (Field.rake s k b φ V (x, z)).strike = s.F b x := by
  rw [Rake.strike_null]
  · rfl
  all_goals simp [Field.rake, h.notes]

lemma Loops.pd {V : Field.Air} (h : Loops V) (i) : Loops (pd i V) := by
  have hp : Function.Periodic V ((0, τ)) := by
    rintro ⟨x, z⟩
    simpa using h x z
  intro x z
  simpa using hp.pd i (x, z)

lemma Loops.notes {V : Field.Air} (h : Loops V) : Loops (notes V) := by
  intro x z
  simp only [Weaving.notes, h x z, h.pd _ x z, (h.pd _).pd _ x z]

namespace Loom

variable {l : Loom} {t : Tube} {c : Cloth} {k : ℝ} {x : X 4}

lemma Standard.F_per (a : l.Standard) {b : TenF} (h : Periodic b l.L) :
    Periodic (l.law.F b) l.L :=
  fun x => Frozen.F_eq_of_input <| Frozen.input_eq_of_jets
    (fun w _ => Function.Periodic.pds h w x) (a.freq b h x)

namespace Neat

variable (h : l.Neat c)
include h

lemma song_per (a : l.Standard) (k : ℝ) :
    Periodic (Function.curry (l.song k c)) l.L := by
  refine a.graft_per (v := fun t x z => (l.rake k c t (x, z)).strike)
    (f := fun x _ => l.law.F c.b x) ?_
  intro x
  exact funext fun _ => a.F_per h.periodic x

lemma song_tile (a : l.Board) (ht : t ∈ l.tiles) (hx : x ∈ t.image) :
    ∀ᶠ y in 𝓝 x, ∀ z, l.song k c (y, z) = (l.rake k c t (y, z)).strike := by
  let v (t) (y) (z) := (l.rake k c t (y, z)).strike
  let f y (_ : ℝ) := l.law.F c.b y
  refine (a.graft_tile (v := v) (f := f) ht hx ?_).mono (fun y hy z => congrFun hy z)
  intro hm
  filter_upwards [(h.dark _ ht _ hx hm).eventually_nhds] with y hy
  exact funext fun z => Dark.strike hy z (l.frozen c.b) k c.b (c.φ t)

lemma song_tile_germ (a : l.Board) (ht : t ∈ l.tiles) (hx : x ∈ t.image) (z) :
    l.song k c =ᶠ[𝓝 (x, z)] fun y => (l.rake k c t y).strike :=
  (continuous_fst.continuousAt.eventually (h.song_tile a ht hx)).mono (fun _ hy => hy _)

lemma song_loops : Loops (l.song k c) := by
  intro y z
  simp only [song, Function.uncurry, graft]
  split
  case isTrue hp =>
    unfold rake Field.rake
    dsimp only
    rw [(h.loops _ hp.choose_spec.1).notes _ z]
  · rfl

end Neat

lemma song_default (hx : x ∉ l.lit) (z) :
    l.song k c (x, z) = l.law.F c.b x :=
  congrFun (Board.graft_default
    (v := fun t y z => (l.rake k c t (y, z)).strike)
    (f := fun y _ => l.law.F c.b y) hx) z

lemma song_dark (a : l.Board) (hx : x ∉ l.lit) (z) :
    l.song k c =ᶠ[𝓝 (x, z)] fun y => l.law.F c.b y.1 :=
  (continuous_fst.continuousAt.eventually (a.near_dark hx)).mono
    (fun y hy => song_default hy y.2)

lemma Standard.freeze_emit (a : l.Standard) (k : ℝ) (c : Cloth) :
    l.frozen (l.emit k c) = l.frozen c.b :=
  a.blind _ _ (fun _ hx => (l.emit_dark a.toBoard hx k c).eq_of_nhds)

lemma Standard.F_emit (a : l.Standard) {b : TenF} (h : l.emit k c =ᶠ[𝓝 x] b) :
    l.law.F (l.emit k c) x = (l.frozen c.b).F b x := by
  change (l.frozen (l.emit k c)).F _ _ = _
  rw [a.freeze_emit]
  exact Frozen.F_congr_at h rfl

lemma Standard.F_emit_dark (a : l.Standard) (hx : x ∉ l.lit) :
    l.law.F (l.emit k c) x = l.law.F c.b x :=
  a.F_emit (l.emit_dark a.toBoard hx k c)

def stem (c : Cloth) (t : Tube) : ScalF :=
  (c.packet t).eik

def fringe (l : Loom) (k : ℝ) (c : Cloth) (t : Tube) : Field.Air :=
  fun y => (l.rake k c t y).beat

lemma Neat.shifted (h : l.Neat c) (a : l.Standard)
    (ht : t ∈ l.tiles) (hx : x ∈ t.image) (hk : 0 < k)
    (δ : ℝ) (hb : CAt 2 c.b x) (hp : CAt 2 (c.φ t) x)
    (hv : CAt 2 (c.V t) (x, k*c.φ t x+δ))
    (ha : Temporal (tensor c.b x)) (hc : Temporal (tensor ((c.packet t).wave k δ) x)) :
    (l.frozen (l.emit k c)).F ((c.packet t).wave k δ) x =
      l.song k c (x, k*c.φ t x+δ) +
        (k * stem c t x) • l.fringe k c t (x, k*c.φ t x+δ) := by
  rw [a.freeze_emit, (h.song_tile_germ a.toBoard ht hx _).eq_of_nhds]
  exact Field.live_F (δ := δ) (l.frozen c.b) hk hb hp hv ha hc

/-- Agreement as germs; uniform in the circle argument. -/
structure Fixed (l : Loom) (c d : Cloth) : Prop where
  slow (x : X 4) : l.stop < rad x → c.b x = d.b x
  phase : ∀ t ∈ l.tiles, ∀ x ∈ t.image, l.stop < rad x → c.φ t =ᶠ[𝓝 x] d.φ t
  fast : ∀ t ∈ l.tiles, ∀ x ∈ t.image, l.stop < rad x →
    ∀ᶠ y in 𝓝 x, ∀ z, c.V t (y, z) = d.V t (y, z)

namespace Fixed

lemma refl (l : Loom) (c : Cloth) : l.Fixed c c :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => .rfl, fun _ _ _ _ _ =>
    Eventually.of_forall fun _ _ => rfl⟩

variable {d : Cloth} (h : l.Fixed c d)
include h

lemma slow_germ (hr : l.stop < rad x) : c.b =ᶠ[𝓝 x] d.b :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hr)).mono h.slow

lemma inputs (a : l.Standard) (hr : l.stop < rad x) :
    (l.frozen c.b).input c.b x = (l.frozen d.b).input d.b x :=
  Frozen.input_congr_at (h.slow_germ hr)
    ((a.quiet _ _ (a.stop_one.trans hr)).trans
      (a.quiet _ _ (a.stop_one.trans hr)).symm)

lemma rakes (a : l.Standard) (ht : t ∈ l.tiles) (hx : x ∈ t.image)
    (hr : l.stop < rad x) (z) :
    l.rake k c t (x, z) = l.rake k d t (x, z) := by
  have hp := h.phase t ht x hx hr
  have hv : c.V t =ᶠ[𝓝 (x, z)] d.V t :=
    (continuous_fst.continuousAt.eventually (h.fast t ht x hx hr)).mono
      (fun _ hy => hy _)
  unfold rake Field.rake angleJet
  rw [h.inputs a hr, grad4_congr hp, hes4_congr hp, notes_congr hv]

lemma stems (ht : t ∈ l.tiles) (hx : x ∈ t.image) (hr : l.stop < rad x) :
    stem c t =ᶠ[𝓝 x] stem d t := by
  filter_upwards [h.slow_germ hr, (h.phase _ ht _ hx hr).eventuallyEq_nhds] with y hb hp
  simp only [stem, Packet.eik, Cloth.packet, tensor, hb, grad4_congr hp]

lemma songs (a : l.Standard) (hr : l.stop < rad x) (z) :
    l.song k c (x, z) = l.song k d (x, z) := by
  simp only [song, Function.uncurry, graft]
  split
  case isTrue hp =>
    exact congrArg Rake.strike (h.rakes a hp.choose_spec.1 hp.choose_spec.2
      (by rwa [rad_echo]) _)
  · exact Frozen.F_eq_of_input (h.inputs a hr)

lemma emits (hr : l.stop < rad x) (k) :
    l.emit k c x = l.emit k d x := by
  unfold emit graft
  split
  case isTrue hp =>
    have ht := hp.choose_spec.1
    have hx := hp.choose_spec.2
    have hy : l.stop < rad (l.echo hp.choose.2 x) := by rwa [rad_echo]
    simp only [Cloth.packet, Packet.wave, h.slow _ hy,
      (h.fast _ ht _ hx hy).self_of_nhds,
      (h.phase _ ht _ hx hy).eq_of_nhds]
  · exact h.slow _ hr

end Fixed

end Loom

/-! ## Transport diagonal -/

open scoped Matrix

/-- Principal coefficients (normalized). -/
def optic (j : Inp ℝ) : Mat 4 :=
  (wp j.g).ell

def weight (j : Inp ℝ) (h : PhaseJet) : Matrix IdS IdS ℝ :=
  (∑ i, ∑ a, optic j i a * h.2 i a) • 1 - ∑ i, h.1 i • j.eCoeff.b i

/-- Local transport operator on one profile jet (`y`: profile and slow derivatives). -/
def lead (j : Inp ℝ) (h : PhaseJet) (y : Harm) : Ten ℝ :=
  (2:ℝ) • (∑ i, (optic j).mv h.1 i • y.2 i) + weight j h *ᵥ y.1

lemma optic_eq {j : Inp ℝ} (ht : Temporal (unpack j.g)) :
    optic j = normalizer j.g • uu j.g :=
  Spike.sympat_norm ht

private lemma kick_lower (j : Inp ℝ) (h : PhaseJet) (y : Harm) :
    j.eCoeff.lower (lo 0 (fun i => h.1 i • y.1)) =
      (∑ i, h.1 i • j.eCoeff.b i) *ᵥ y.1 := by
  rw [Matrix.sum_mulVec]
  ext a
  simp only [Wave.Coeff.lower, lo, Fintype.sum_option, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul, zero_add, Wave.Coeff.b,
    Matrix.smul_of, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma kick_eq_lead {j : Inp ℝ} (ht : Temporal (unpack j.g)) (h : PhaseJet) (y : Harm) :
    j.linF j.u j.r (Rake.kick h y) = lead j h y := by
  rw [Spike.linF_eq ht _ rfl]
  change (∑ i, ∑ a, optic j i a • (h.2 i a • y.1 + h.1 i • y.2 a + h.1 a • y.2 i)) -
    j.eCoeff.lower (lo 0 (fun i => h.1 i • y.1)) = _
  unfold lead weight
  rw [kick_lower, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e : ∀ i a, optic j i a = optic j a i := by
    rw [optic_eq ht]
    intro i a
    change normalizer j.g • Mat.inv (unpack j.g) i a = normalizer j.g • Mat.inv (unpack j.g) a i
    rw [(unpack_symm j.g).inv i a]
  have e' : (∑ i, ∑ a, (optic j i a * h.1 i) • y.2 a) =
      ∑ i, ∑ a, (optic j i a * h.1 a) • y.2 i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [e]
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, Mat.mv, Finset.sum_smul]
  rw [e', two_smul]
  abel

namespace Loom

def raw (l : Loom) (b : TenF) :=
  (l.frozen b).input b

def rawLin (l : Loom) (β : TenF) :=
  (l.law.varFreeze l.g β).input β

/-- Eikonal diagonal in the phase variation. -/
def light (l : Loom) (t : Tube) (η : ScalF) (x : X 4) : ℝ :=
  2 * (uu (l.g x)).bil (grad4 η x) (grad4 (t.lab 0) x)

/-- Circle diagonal acts on the θ derivative of the profile variation. -/
def carry (l : Loom) (t : Tube) (V : Field.Air) (z : X 4 × ℝ) : Ten ℝ :=
  lead (l.raw l.g z.1) (angleJet (t.lab 0) z.1)
    (V z, fun i => pd (xword i) V z)

def tuning (l : Loom) (t : Tube) (x : X 4) : Rake :=
  Rake.mute (l.raw l.g x) (angleJet (t.lab 0) x)

/-- Rake variation based on a slow variation β (settings varying by feedback). -/
def delta (l : Loom) (s : ℝ) (β : TenF) (η : ScalF) (V : Field.Air)
    (z : X 4 × ℝ) : Rake :=
  ((l.rawLin β z.1, angleJet η z.1), s, notes V z)

lemma diagonal (l : Loom) (t : Tube) (s β η V z)
    (ht : Temporal (tensor l.g z.1))
    (hd : DifferentiableAt ℝ Rake.strike (l.tuning t z.1)) :
    fderiv ℝ Rake.strike (l.tuning t z.1) (l.delta s β η V z) =
      l.law.linF l.g β z.1 + l.carry t (pd θword V) z := by
  unfold tuning
  change Temporal (unpack (l.raw l.g z.1).g) at ht
  rw [Rake.strike_deriv ht hd, kick_eq_lead ht]
  rfl

private def leadMap (j : Inp ℝ) (h : PhaseJet) : Harm →ₗ[ℝ] Ten ℝ where
  toFun := lead j h
  map_add' a b := by simp [lead, smul_add, Finset.sum_add_distrib, Matrix.mulVec_add]; abel
  map_smul' r a := by
    simp only [lead, Prod.smul_snd, Pi.smul_apply, Finset.smul_sum, Prod.smul_fst,
      Matrix.mulVec_smul, RingHom.id_apply, smul_add, add_left_inj]
    exact Finset.sum_congr rfl (fun i _ => by module)

lemma carry_θ (l : Loom) (t : Tube) {V : Field.Air} {x : X 4} {z : ℝ}
    (h : CAt 2 V (x, z)) :
    deriv (fun u => l.carry t V (x, u)) z =
      l.carry t (pd θword V) (x, z) := by
  let L := (leadMap (l.raw l.g x) (angleJet (t.lab 0) x)).toContinuousLinearMap
  let f (y : X 4 × ℝ) := (V y, fun i => pd (xword i) V y)
  have hv := h.diff (by decide)
  have hi (i) := (h.pd (xword i) (l := 1) (by decide)).diff1
  have dh := differentiableAt_pi.mpr hi
  have df : DifferentiableAt ℝ f (x, z) := hv.prodMk dh
  have dl : DifferentiableAt ℝ (fun y => L (f y)) (x, z) :=
    L.differentiableAt.comp _ df
  change pd () (fun u => L (f (x, u))) z = _
  rw [← pd_inr _ dl, pd_clm _ L df]
  unfold f
  rw [pd_prod _ hv dh, pd_pi _ hi]
  simp only [pd_comm (Sum.inr ()) (xword _) h]
  rfl

lemma angleJet_sub {u v : ScalF} {x} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    angleJet (u-v) x = angleJet u x - angleJet v x := by
  refine Prod.ext (funext fun _ => ?_) (funext fun i => funext fun j => pds_sub [i, j] hu hv)
  exact pd_sub _ (hu.diff (by decide)) (hv.diff (by decide))

lemma notes_sub {U V : Field.Air} {z} (hu : CAt 2 U z) (hv : CAt 2 V z) :
    notes (U-V) z = notes U z - notes V z := by
  have e i := pd_sub i (hu.diff (by decide)) (hv.diff (by decide))
  refine Prod.ext (Prod.ext ?_ (Prod.ext (e _) (funext fun _ => pds_sub [_, _] hu hv)))
    (pds_sub [_, _] hu hv)
  funext slot
  cases slot with
  | g i => rfl
  | p j i => exact congrFun (e _) i
  | q j k i => exact congrFun (pds_sub [_, _] hu hv) i
  | data i => exact (sub_zero _).symm

variable {l : Loom} {t : Tube} {c d : Cloth} {z : X 4 × ℝ} {x : X 4} {b b' : TenF}

lemma Standard.raw_sub (a : l.Standard) (hc : ContinuousOn b l.ball)
    (hc' : ContinuousOn b' l.ball) (hd : CAt 2 b x) (hd' : CAt 2 b' x) :
    l.raw b x - l.raw b' x = l.rawLin (b-b') x := by
  funext i
  cases i with
  | g i => rfl
  | p j i => exact congrFun (pd_sub _ (hd.diff (by decide)) (hd'.diff (by decide))).symm _
  | q j k i => exact congrFun (pds_sub [j, k] hd hd').symm _
  | data i => exact congrFun (congrFun (a.affine b b' hc hc') x) i

lemma Standard.rake_sub (a : l.Standard) (hc : ContinuousOn c.b l.ball)
    (hd : ContinuousOn d.b l.ball) (hb : CAt 2 c.b z.1) (hb' : CAt 2 d.b z.1)
    (hp : CAt 2 (c.φ t) z.1) (hp' : CAt 2 (d.φ t) z.1)
    (hv : CAt 2 (c.V t) z) (hv' : CAt 2 (d.V t) z) (k) :
    l.rake k c t z - l.rake k d t z =
      l.delta 0 (c.b-d.b) (c.φ t-d.φ t) (c.V t-d.V t) z :=
  Prod.ext (Prod.ext (a.raw_sub hc hd hb hb') (angleJet_sub hp hp').symm)
    (Prod.ext (sub_self _) (notes_sub hv hv').symm)

end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
