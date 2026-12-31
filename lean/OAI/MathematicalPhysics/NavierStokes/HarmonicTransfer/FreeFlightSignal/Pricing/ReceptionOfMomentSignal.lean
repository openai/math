module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ChargingIntegralsThroughAllLayers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Broadcast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol

/-!
# Reception of the moment signal

We priced lifted broadcasts and obtained plain sources from them. Now
we show the signal as defined (by observing sampled fields) can use
these plain sources instead, by an endpoint cancellation over each
complete strip. Collecting, we prove the signal estimates (except for
comparison). This is for the A6.7 quiet period.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set LayerCharging
open scoped FastPack

-- Work in common ambient play contexts throughout the signal proof.

namespace Pricing

open MovingLoop Function Topology Filter

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]

/-! ## Strip observation -/

section

variable (a : FreeFlightSignal.Site)

/-! Volume and edge contributions to signal, normalized per unit
reference arc. -/

def crumb (σ : 𝓡) (k : ℕ) :=
  a.read a.reel.note.D * bulk k a.pos a.vel (σ * a.threadSq)

def rind (k : ℕ) := edge k a.pos a.vel a.vector

omit [Meter] in
lemma content_eq (σ k) : a.content σ k = g a.p * crumb a σ k := mul_assoc ..
omit [Protocol] [Meter] in
lemma rind_eq (k) : a.rind k = g a.p * rind a k := edge_smul ..

abbrev dialOf := dial a.block a.strip
abbrev here : EchoPt := (a.x, (dialOf a).angle a.reel.note.phase a.x)
abbrev target := aim a.p (a.read a.reel.y) (a.read a.reel.z)

/-- Evaluate at the sampled angle with all carriers turned on. -/
def hear : Echo →ₐ[𝓡] 𝓒 :=
  (Packet.eval (here a) 0).restrictScalars 𝓡

open Pack

section

omit [MovingLoop] [Wind] [Protocol] [Meter]

lemma hear_sector (f : Echo) : hear a f = sector 0 f (here a) := by
  change Packet.angle 0 f (here a) = _
  rw [Packet.angle_zero, sector_zero]

lemma hear_ev (f : Echo) : hear a f = sector 0 (Packet.ev (here a) f) := by
  rw [hear_sector, Packet.sector_apply]

lemma hear_cost {f : Echo} {A : ℝ} (h : (dialOf a).At f a.x A) : ‖hear a f‖ ≤ A := by
  rw [hear_ev]
  exact (norm_sector_le ..).trans (h.ev _)

lemma hear_call (hx : a.x ∈ plain.dom) (f : Plain) : hear a (call f) = f a.x := by
  rw [hear_ev, call_apply _ ⟨hx, trivial⟩, sector_embed]

lemma hear_sing (hx : a.x ∈ plain.dom) (f : Skin) : hear a (sing f) = f a.p := by
  rw [hear_ev, sing_apply _ hx, sector_embed]
  rfl

end

omit [Protocol] [Meter] in
lemma hear_off [Room] {s f} (hf : ClearEcho s (dialOf a) f)
    (hx : a.x ∈ plain.dom) (ho : a.x.2 ∉ (dialOf a).ang) :
    hear a f = (dialOf a).avg f a.x := by
  rw [hear_ev, hf.off hx ho, sector_embed]

/-- Broadcast after sampling controlled through the solution,
at all virtual points of a strip. -/
def heard (b : Block) (i : Strip) (w : Reel) (f : Echo) : TrigonometricField mike :=
  sector 0 ((dial b i).sample w.note.phase f)

variable [MovingLoop.Room] [MeterLaw] [Play] [Riff] [PlayPrice]
variable {s : Bool} {l : Load} {u : Trace} {d : LayerCharging.Log} {b : Block} {i : Strip}

structure Receives (s : Bool) (l : Load) (u : Trace)
    (d : LayerCharging.Log) (a : FreeFlightSignal.Site) : Prop where
  work : Reel.Work s false l u d a.block a.strip a.reel
  mem : a.x ∈ plain.dom

abbrev transv := (r a.p)⁻¹ * a.read a.reel.g

section

omit [Protocol] [Meter] [MeterLaw] [Play] [Riff] [PlayPrice]

lemma area : offY (target a) = (a.p, a.read a.reel.y) :=
  Prod.ext rfl (mul_div_cancel₀ _ (pow_ne_zero _ (Room.r_pos _).ne'))

lemma chart : chartY (offY (target a)) = a.pos := congrArg chartY (area a)

lemma vel_eq : a.vel = a.read a.reel.v • a.vector + transv a • vectHat (target a) := by
  have e : transv a * r (target a).1 = a.read a.reel.g := by
    rw [mul_comm, transv, show (target a).1 = a.p from rfl, mul_inv_cancel_left₀ (Room.r_pos _).ne']
  rw [vectHat, area, smul_smul, e, Site.vel]

end

/-! At a site of an actual play (or trial) our evaluations at
the sampled angle turn lifted fields (broadcasts) into
the integrands of the signal. -/

namespace Receives

variable {a} (h : Receives s l u d a)
include h

section

omit [Room] [MeterLaw] [PlayPrice]

lemma play (f) : heard a.block a.strip a.reel f a.x = hear a f := by
  rw [heard, Packet.sector_apply, Dial.sample_apply _ h.work.price.phase_le _ h.mem, hear_ev]

lemma read (f) : a.read f = cre (hear a f) := by
  rw [← h.play, heard, Site.read,
    sector_zero, ← Packet.angle_zero, Packet.angle_apply]

lemma value {f} (hf : Voice s (dialOf a) f) :
    hear a f = (a.read f : 𝓒) := by
  rw [h.read]
  have e := Packet.eval_star (here a) 0 f
  rw [hf.real] at e
  exact (ofReal_cre e.symm).symm

lemma aim_eq :
    aimSector 0 a.reel.y a.reel.z (here a) = target a := by
  rw [aimSector, ← hear_sector, ← hear_sector, ← h.read, ← h.read]
  rfl

end

omit [Room] [PlayPrice] in
lemma tube : target a ∈ offTube :=
  h.aim_eq ▸ h.work.spot.aimSector_mem 0 _ ⟨h.mem, trivial⟩

omit [Room] [PlayPrice] in
lemma geometry {f} (hf : Symbol f) :
    hear a (a.reel.read f) = (f (target a) : 𝓒) := by
  rw [hear_sector, Reel.read, h.work.spot.sector_meter hf _ _ ⟨h.mem, trivial⟩, h.aim_eq]

section

omit [PlayPrice]

lemma at_loc :
    hear a (location a.reel).1 = (a.pos.1 : 𝓒) ∧ hear a (location a.reel).2 = (a.pos.2 : 𝓒) := by
  rw [← chart]
  exact ⟨h.geometry symbol_chartY.1, h.geometry symbol_chartY.2⟩

lemma at_vector :
    hear a (vector a.reel).1 = (a.vector.1 : 𝓒) ∧ hear a (vector a.reel).2 = (a.vector.2 : 𝓒) :=
  ⟨h.geometry symbol_lHat.1, h.geometry symbol_lHat.2⟩

lemma at_lift {f} (hf : Symbol f) :
    hear a (liftV a.reel f) = ((transv a * f (target a) : 𝓡) : 𝓒) := by
  rw [liftV, map_mul, map_mul, h.geometry hf, hear_sing a h.mem, invR_apply h.mem.1.1,
    h.value h.work.g, transv, map_mul, map_mul, mul_assoc, mul_comm]
  rfl

lemma at_vel :
    hear a (velocity a.reel).1 = (a.vel.1 : 𝓒) ∧ hear a (velocity a.reel).2 = (a.vel.2 : 𝓒) := by
  have eq {v w : Echo} {x y : 𝓡} (h₁ : hear a v = (x : 𝓒)) (h₂ : hear a w = (y : 𝓒)) :
      hear a (a.reel.v * v + w) = ((a.read a.reel.v * x + y : 𝓡) : 𝓒) := by
    rw [map_add, map_mul, h.value h.work.v, h₁, h₂, map_add, map_mul]
  rw [vel_eq]
  exact ⟨eq h.at_vector.1 (h.at_lift symbol_vectHat.1),
    eq h.at_vector.2 (h.at_lift symbol_vectHat.2)⟩

end

omit [Room] [MeterLaw] in
lemma at_stress (σ : 𝓡) :
    hear a (stress a.block a.strip σ) = ((σ * a.threadSq : 𝓡) : 𝓒) := by
  rw [stress, map_smul, hear_call a h.mem, Algebra.smul_def, map_mul, Site.threadSq]
  congr 1
  refine (ofReal_cre ?_).symm
  rw [← TrigonometricField.star_apply, (PlayPrice.thread_clear s ..).real]

omit [PlayPrice] in
lemma at_surface (k) :
    hear a (surface a.reel k) = (rind a k : 𝓒) := by
  rw [surface, edge_map, h.at_loc.1, h.at_loc.2, h.at_vector.1, h.at_vector.2,
    h.at_vel.1, h.at_vel.2]
  exact (edge_map (Algebra.ofId 𝓡 𝓒)).symm

lemma at_volume (σ k) :
    hear a (volume a.block a.strip a.reel σ k) = (crumb a σ k : 𝓒) := by
  rw [volume, crumb, map_mul, h.value h.work.price.D, bulk_map, h.at_loc.1, h.at_loc.2,
    h.at_vel.1, h.at_vel.2, h.at_stress, map_mul _ (a.read _)]
  exact congrArg _ (bulk_map (Algebra.ofId 𝓡 𝓒)).symm

lemma played_volume (σ k) :
    cre (heard a.block a.strip a.reel (volume a.block a.strip a.reel σ k) a.x) = crumb a σ k := by
  rw [h.play, h.at_volume, cre_ofReal]

omit [PlayPrice] in
lemma rim_value (ho : a.x.2 ∉ (dialOf a).ang) (k) :
    cre (rim a.block a.strip a.reel k a.x) = rind a k := by
  have eq := hear_off a (surfaceVoice (k := k) h.work).toClearEcho h.mem ho
  rw [h.at_surface] at eq
  exact (congrArg cre eq.symm).trans (cre_ofReal _)

omit [Room] [MeterLaw] [PlayPrice] in
lemma read_cost {f : Echo} {A} (ha : (dialOf a).At f a.x A) :
    ‖a.read f‖ ≤ A := by
  rw [h.read]
  exact (norm_cre_le _).trans (hear_cost a ha)

omit [PlayPrice] in
lemma speed : ‖a.vel‖ ≤ vmax := by
  have bound {f x} (hf : Token (dialOf a) a.x f veer vmax) (e : hear a f = ((x : 𝓡) : 𝓒)) :
      ‖x‖ ≤ vmax := by
    simpa only [e, norm_algebraMap'] using hear_cost a (hf.at_small veer_small)
  obtain ⟨f, g⟩ := max_vel h.work h.mem
  exact max_le (bound f h.at_vel.1) (bound g h.at_vel.2)

end Receives

/-! ### Cancellation over a whole strip -/

omit [Wind] [Meter] [Room] [MeterLaw] in
lemma ends_off (b : Block) (i : Strip) :
    qBand.lo ∉ (dial b i).ang ∧ qBand.hi ∉ (dial b i).ang := by
  have h (t : Bool) := PlayPrice.face_off ⟨b, i, 0, t⟩ Face.center_mem
  simp only [Face.atQ_zero] at h
  have both : i.start ∉ (dial b i).ang ∧ i.stop ∉ (dial b i).ang := ⟨h false, h true⟩
  unfold Strip.start Strip.stop at both
  split at both
  · exact both.symm
  exact both

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol]
  [Meter] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma qderiv {m : Tile PlainPt} (f : TrigonometricField m) {z q} (hx : (z, q) ∈ m.dom) :
    HasDerivAt (fun q => cre (f (z, q))) (cre (TrigonometricField.pd (0, 1) f (z, q))) q := by
  rw [TrigonometricField.pd_apply _ _ hx]
  exact cre.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_dirDerivWithin_right (f.jet hx).reg.diff)

abbrev qI := uIcc qBand.lo qBand.hi
abbrev qci := intervalIntegral (Y := 𝓡) qBand.lo qBand.hi
abbrev seat := skin.prod yBand.tile

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma qNI {m : Tile PlainPt} (f : TrigonometricField m)
    (e : plain.dom ⊆ m.dom) {z} (hz : z ∈ seat.dom) :
    NearlyInternalOn (fun q => cre (f (z, q))) qI :=
  (f.reg.ni.comp ((NearlyInternalOn.const z).prod .id) (fun _ hq => e ⟨hz, qBand.uIcc_dom hq⟩)).cre

section
variable {w : Reel} (hw : Reel.Work s false l u d b i w) {z : SkinPt × 𝓡}

include hw

lemma crumb_ni (k) (hz : z ∈ seat.dom) :
    NearlyInternalOn (fun q => crumb ⟨b, i, w, (z, q)⟩ l.1 k) qI :=
  (qNI (heard b i w (volume b i w l.1 k)) (fun _ => to_mike) hz).congr
    (fun q hq => ((show Receives _ _ _ _ ⟨b, i, w, (z, q)⟩ from
      ⟨hw, hz, qBand.uIcc_dom hq⟩).played_volume ..).symm)

variable [RiffLaw]

/-- For the volume integrand, "sample" vs. "extract plain source".
Difference is the derivative of a primitive that now has both
endpoints zero thanks to angle-independence there. -/
theorem cancellation (k) (hz : z ∈ seat.dom) :
    qci (fun q => crumb ⟨b, i, w, (z, q)⟩ l.1 k) =
    qci (fun q => cre (chorusPart b i w l.1 k (z, q))) := by
  let p := interlude b i w l.1 k
  have hp : Refrain s b i w.note.phase (volume b i w l.1 k) p := interlude_ok hw
  have h q (hq : q ∈ qI) : Receives s l u d ⟨b, i, w, (z, q)⟩ :=
    ⟨hw, hz, qBand.uIcc_dom hq⟩
  let parity := fun q => cre (heard b i w p.1 (z, q))
  have endpt q (hq : q ∈ qI) (ho : q ∉ (dial b i).ang) : parity q = 0 := by
    have e := (h q hq).play p.1
    rw [hear_off _ hp.clear (h q hq).mem ho] at e
    change heard b i w p.1 (z, q) = (dial b i).avg p.1 (z, q) at e
    unfold parity
    rw [e, hp.mean, TrigonometricField.zero_apply, map_zero]
  have deriv (q) (hq : q ∈ qI) :
      HasDerivAt parity (crumb ⟨b, i, w, (z, q)⟩ l.1 k - cre (p.2 (z, q))) q := by
    have pd : TrigonometricField.pd (0, 1) (heard b i w p.1) =
        heard b i w (volume b i w l.1 k) - sector 0 (audible p.2) := by
      rw [heard, heard, ← Packet.sector_pd, ← dqS, hp.deriv hw.price.tuned, map_sub]
    have m : (z, q) ∈ plain.dom := (h q hq).mem
    have read : cre (heard b i w (volume b i w l.1 k) (z, q)) = crumb ⟨b, i, w, (z, q)⟩ l.1 k :=
      (h q hq).played_volume ..
    have result := qderiv (heard b i w p.1) (to_mike m)
    rw [pd, TrigonometricField.sub_apply, map_sub, read, Packet.sector_apply, audible_apply _ m,
      sector_embed] at result
    exact result
  refine sub_eq_zero.mp ?_
  rw [qci, ← intervalIntegral_sub (crumb_ni hw k hz) (qNI (chorusPart b i w l.1 k) subset_rfl hz),
      intervalIntegral_eq_sub (F := parity) (qNI (heard b i w p.1) (fun _ => to_mike) hz)
        (fun q hq => (deriv q hq).hasDerivWithinAt),
      endpt _ right_mem_uIcc (ends_off b i).2, endpt _ left_mem_uIcc (ends_off b i).1,
      sub_self]

end

end

/-!
## Collecting the signal

We gather plain sources, in particular using arclength on the stationary
portion to preserve the sharp bounds. This proves our overall estimates
for the signal in the quiet phase.
-/

variable [MovingLoop.Room] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw]
  [Engine] [EngineSpec]
variable {s : Bool} {l : Load} {u : Trace} {d : LayerCharging.Log} {b : Block} {i : Strip} {k : ℕ}

abbrev track (d : LayerCharging.Log) (σ : 𝓡) (k : ℕ) (b : Block) (i : Strip) : Plain :=
  chorusPart b i (d.reel b i) σ k

def band (d : LayerCharging.Log) (σ : 𝓡) (k : ℕ) (p : SkinPt) (b : Block) (i : Strip) (y : 𝓡) :=
  qci (fun q => cre (track d σ k b i ((p, y), q)))

def rimEnd (d : LayerCharging.Log) (k : ℕ) (F : Face) : Skin :=
  TrigonometricField.slice F.y
    (TrigonometricField.slice (F.atQ 0) (rim F.block F.strip (d.atFace F) k))

def rimAt (d : LayerCharging.Log) (k : ℕ) (p : SkinPt) (F : Face) :=
  cre (rimEnd d k F p)

/-- Everything collected into one skin field.
Normalized per reference arclength. -/
def reception (d : LayerCharging.Log) (σ : 𝓡) (k : ℕ) : Skin :=
  totalF (track d σ k) + rimEnd d k .last - rimEnd d k .first

def bar (d : LayerCharging.Log) (σ : 𝓡) (k : ℕ) (p : SkinPt) :=
  cre (reception d σ k p)

def edgeSite (d : LayerCharging.Log) (p : SkinPt) (F : Face) : FreeFlightSignal.Site :=
  ⟨F.block, F.strip, d.atFace F, F.pt p 0⟩

variable {F : Face} {p : SkinPt} {σ t : 𝓡}

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma q_face (F : Face) : F.atQ 0 ∈ qBand.dom :=
  F.atQ_mem Face.center_mem

omit [Protocol] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma rim_end (hF : F.End) (hp : p ∈ skin.dom) :
    rimEnd d k F p = rim F.block F.strip (d.atFace F) k (F.pt p 0) := by
  rw [rimEnd, TrigonometricField.slice_apply _ (y_face hF) hp]
  exact TrigonometricField.slice_apply _ (q_face _) ⟨hp, y_face hF⟩

section
variable (h : Lit s false l u d)
include h

omit [PlayPrice] [RiffLaw] in
lemma silk_end (hF : F.End) : Silk s (rimEnd d k F) :=
  ((rim_clear (h.work ..)).toSilk.slice (q_face _)).slice (y_face hF)

lemma silk : Silk s (reception d l.1 k) :=
  ((clean_totalF (fun b i => (interlude_ok (h.work b i)).plain.toClean)).toSilk.add
    (silk_end h (.inr rfl))).sub (silk_end h (.inl rfl))

lemma price (hp : p ∈ skin.dom) : ‖reception d l.1 k p‖ ≤ signalCost := by
  have hm {F : Face} (hF : F.End) : ‖rimEnd d k F p‖ ≤ signalCost := by
    rw [rim_end hF hp]
    exact rim_cost (h.work ..) hF hp
  rw [reception, TrigonometricField.sub_apply, TrigonometricField.add_apply]
  refine um_sub (um_add ?_ (hm (.inr rfl))) (hm (.inl rfl))
  exact point_totalF _ hp (fun b i _ _ _ _ =>
    (TrigonometricField.norm_apply_le ..).trans (chorus_cost (h.work b i)))

end

lemma reception_disc {l : 𝓡 → Load} {u : 𝓡 → Trace} {d : 𝓡 → LayerCharging.Log}
    (dl : Disc l) (dd : Log.Disc d)
    (h : ∀ z, ‖z‖ < 1 → Lit s false (l z) (u z) (d z)) :
    Disc (fun z => reception (d z) (l z).1 k) := by
  have w b i := analytic dl (dd.reel b i) (fun z hz => (h z hz).work b i) k
  have tr : Disc (fun z => track (d z) (l z).1 k) :=
    Disc.pi fun b => Disc.pi fun i => (w b i).1
  have re (F : Face) : Disc (fun z => rimEnd (d z) k F) :=
    ((w F.block F.strip).2.map ((TrigonometricField.slice _).restrictScalars 𝓡)).map
      ((TrigonometricField.slice _).restrictScalars 𝓡)
  exact ((tr.map (totalF.restrictScalars 𝓡)).add (re _)).sub (re _)

/-! ### Agreement with the observed stack sum -/

omit [Choir] [Room] [MeterLaw] [Play] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
/-- We can compute the stack contribution using a total
(Euler–Maclaurin primitive difference at the step `eta`). -/
lemma volume_pay (hp : p ∈ skin.dom) :
    Pile.Pays (band d σ k p) (cre (totalF (track d σ k) p)) := by
  let w : skin.FVol := track d σ k
  refine ⟨fun b y => cre (yBand.prim (StackParts.corrected w b) (p, y)),
    fun b => ((yBand.prim (StackParts.corrected w b)).reg.ni.holdLeft hp).cre,
    fun b j hj => ?_, ?_⟩
  · have hy := Pile.grid (Pile.here hj)
    rw [← map_sub, StackParts.corrected, yBand.prim_em_step eta_short _ hp hy,
      StackParts.line, map_smul, TrigonometricField.sum_apply, map_sum]
    refine congrArg (eta * ·) (Finset.sum_congr rfl fun i _ => ?_)
    have hpy : (p, eta * j) ∈ skin.ySlab.dom := ⟨hp, hy⟩
    rw [skin.qBand.total_apply _ hpy]
    exact (intervalIntegral_clm
      (skin.qBand.ni_interval _ hpy skin.qBand.lo_mem skin.qBand.hi_mem) cre).symm
  · change _ = cre (totalF w p)
    rw [StackParts.total_eq, TrigonometricField.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [yBand.prim_apply _ hp b.len_mem, yBand.prim_apply _ hp zero_mem_yBand,
      StackParts.full, yBand.integ_apply _ zero_mem_yBand b.len_mem hp]
    rw [show yBand.lo = 0 from rfl, intervalIntegral_same, map_zero, sub_zero]

omit [Room] [MeterLaw] [Play] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma bar_eq :
    bar d σ k p =
      cre (totalF (track d σ k) p) + rimAt d k p .last - rimAt d k p .first := by
  rw [bar, reception, TrigonometricField.sub_apply, TrigonometricField.add_apply, map_sub, map_add]
  rfl

omit [Wind] [Meter] [Room] [MeterLaw] [RiffLaw] [Engine] [EngineSpec] in
lemma edgeOff (F : Face) : F.atQ 0 ∉ F.dial.ang :=
  PlayPrice.face_off _ Face.center_mem

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw]
  [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma first_eq (d : LayerCharging.Log) (p : SkinPt) : first d p = edgeSite d p .first := by
  rw [edgeSite, Face.pt, Face.atQ_zero]
  rfl

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw]
  [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma last_eq (d : LayerCharging.Log) (p : SkinPt) : last d p = edgeSite d p .last := by
  rw [edgeSite, Face.pt, Face.atQ_zero]
  rfl

section
variable (h : Lit s false l u d)
include h

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] in
lemma edgeReceives (hF : F.End) (hp : p ∈ skin.dom) :
    Receives s l u d (edgeSite d p F) :=
  ⟨h.work .., faceDom hF hp⟩

omit [RiffLaw] in
lemma rim_eq (hF : F.End) (hp : p ∈ skin.dom) :
    rimAt d k p F = rind (edgeSite d p F) k := by
  rw [rimAt, rim_end hF hp]
  exact (edgeReceives h hF hp).rim_value (edgeOff F) _

lemma band_eq (hp : p ∈ skin.dom) {y} (hy : y ∈ yBand.dom) :
    band d l.1 k p b i y = qci (fun q => crumb (site d p b i y q) l.1 k) :=
  (cancellation (z := (p, y)) (h.work b i) k ⟨hp, hy⟩).symm

lemma one_strip (hp : p ∈ skin.dom) {y} (hy : y ∈ yBand.dom) :
    qci (fun q => (site d p b i y q).content l.1 k) = g p * band d l.1 k p b i y := by
  rw [band_eq h hp hy]
  exact (intervalIntegral_congr (fun q _ => content_eq ..)).trans
    (intervalIntegral_smul (crumb_ni (z := (p, y)) (h.work b i) k ⟨hp, hy⟩) (g p))

lemma observation (hp : p ∈ skin.dom) :
    sectionTest d l.1 k p = g p * bar d l.1 k p := by
  rw [bar_eq, mul_sub, mul_add, sectionTest, first_eq, last_eq, rind_eq, rind_eq,
    ← rim_eq h (.inr rfl) hp, ← rim_eq h (.inl rfl) hp]
  exact congrArg (fun z => z + _ - _) (((volume_pay hp).scale (g p)
    (fun _ _ _ hy => one_strip h hp hy)).total)

lemma reg_signal : RegularOn (signal d l.1 k) hours.dom :=
  let hb : RegularOn (bar d l.1 k) skin.dom := (reception d l.1 k).reg.cre
  let hs : RegularOn (sectionTest d l.1 k) skin.dom :=
    ((regular_g.mono (subset_univ _)).mul hb).congr (fun _ hp => observation h hp)
  RegularOn.intervalIntegral_const_open (hs.mono (fun _ hx => ⟨hx.1, trivial⟩)) hours.isOpen_dom

end

/-! ### Using the reference arclength -/

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw]
  [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma point (ht : t ∈ hours.dom) (ξ : 𝓡) : (t, ξ) ∈ skin.dom := ⟨ht, trivial⟩

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma paused (h : ChargingGeometry.calm ≤ t) : Paused t ChargingGeometry.calm :=
  .inr (.inr ⟨ChargingGeometry.after_calm h, ChargingGeometry.after_calm le_rfl⟩)

def hook (d : LayerCharging.Log) (σ : 𝓡) (k : ℕ) (t z : 𝓡) :=
  bar d σ k (t, label (ChargingGeometry.calm, z))

omit [Room] [MeterLaw] [Play] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma reg_hook : RegularOn (uncurry (hook d σ k)) (hours.dom ×ˢ univ) :=
  (reception d σ k).reg.cre.comp (RegularOn.id.fst.prod (regular_label.comp
    ((RegularOn.const ChargingGeometry.calm).prod RegularOn.id.snd) (mapsTo_univ ..)))
    (fun _ hx => point hx.1 _)

omit [Room] [MeterLaw] [Play] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma hook_ni (ht : t ∈ hours.dom) : NearlyInternal (hook d σ k t) :=
  reg_hook.ni.holdLeft ht

lemma signal_arc (h : Lit s false l u d) (ht : t ∈ hours.dom) (hc : ChargingGeometry.calm ≤ t) :
    signal d l.1 k t = intervalIntegral 0 (len ChargingGeometry.calm) (hook d l.1 k t) := by
  have ch := intervalIntegral_substitution (a := 0) (b := 1) ordConnected_univ
    (hook_ni (d := d) (σ := l.1) (k := k) ht)
    ((stretch_arc ChargingGeometry.calm).reg.ni.mono (subset_univ _))
    (mapsTo_univ ..) (fun ξ _ => ((stretch_arc ChargingGeometry.calm).hd ξ).hasDerivWithinAt)
  rw [arc_zero] at ch
  refine (intervalIntegral_congr ?_).trans ch
  intro ξ _
  dsimp only
  rw [observation h (point ht _), hook, label_arc, (Paused.rest (paused hc)).g, smul_eq_mul]

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma before_beat (ht : 13 / 20 ≤ t) : ChargingGeometry.calm < t :=
  lt_of_lt_of_le (by norm_num [ChargingGeometry.calm]) ht

lemma signal_disc {l : 𝓡 → Load} {u : 𝓡 → Trace} {d : 𝓡 → LayerCharging.Log}
    (dl : Disc l) (dd : Log.Disc d)
    (h : ∀ z, ‖z‖ < 1 → Lit s false (l z) (u z) (d z)) (k)
    (t : 𝓡) (ht : t ∈ hours.dom) (hc : 13 / 20 ≤ t) :
    BDisc (fun z => signal (d z) (l z).1 k t) signalCost := by
  have dh (p) (hp : p ∈ skin.dom) :
      BDisc (fun z => bar (d z) (l z).1 k p) signalCost := by
    have df := TrigonometricField.disc_iff.mp (reception_disc (k := k) dl dd h) p hp
    exact (df.map cre).bdisc fun _ hz => (norm_cre_le _).trans (price (h _ hz) hp)
  have disc : BDisc (fun z => intervalIntegral 0 (len ChargingGeometry.calm)
    (hook (d z) (l z).1 k t)) signalCost :=
    (BDisc.ci (fun _ _ => dh _ (point ht _)) (fun _ _ =>
      (hook_ni ht).mono (subset_univ _))).weaken
      (by rw [sub_zero, Room.len_neck ChargingGeometry.join_lt_calm.le, one_mul])
  exact disc.congr (fun z hz => (signal_arc (h z hz) ht (before_beat hc).le).symm)

lemma signal_jet (h : Lit s false l u d)
    (k) (t : 𝓡) (ht : t ∈ hours.dom) (hc : 13 / 20 ≤ t) :
    JetBound {v | ‖v‖ ≤ (tempo s t)⁻¹} (signal d l.1 k) t signalCost := by
  have u ξ : JetBound {v | ‖v‖ ≤ (tempo s t)⁻¹} (fun v => bar d l.1 k (v, ξ)) t signalCost := by
    have j := (silk (k := k) h).jet_skin (point ht ξ) (fun _ hp _ => price h hp)
    exact j.cre.left (fun v hv => ⟨hv, show ‖(0 : 𝓡)‖ ≤ ‖g (t, ξ)‖⁻¹ by
      rw [norm_zero]; positivity⟩)
  have j := JetBound.ci (f := hook d l.1 k) (a := 0) (b := len ChargingGeometry.calm)
    (reg_hook.mono (fun _ hx => ⟨hx.1, trivial⟩))
    hours.isOpen_dom ht (fun _ _ => u _)
  rw [sub_zero, Room.len_neck ChargingGeometry.join_lt_calm.le, one_mul] at j
  refine j.congr ?_
  filter_upwards [hours.isOpen_dom.mem_nhds ht, isOpen_Ioi.mem_nhds (before_beat hc)]
    with t' h' c using signal_arc h h' c.le

end Pricing
end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
