module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Quote
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.CoefficientOperator
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gimbal
import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Rotor: the drive stage

Here we implement the *gate*, activation criterion shared by a whole fleet
of riders. Each passenger gets a port and hence a motor: the drift and
diffusion coefficients that should apply along his route.

* Descend coefficients with a chord estimate.
* Each port gets a copy of climate parameters and a selection from the walls.
* Build shared activation gate; prices and representation.
* Replay and refill freedoms; exact leftover term from the near wall.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector FastWire

variable [Scale] [p : Params]

namespace Rotor
open Budget MemoryGeometry
open scoped Arrow.RawVS

abbrev Pond := Forecast ×ₚ VS.of (Col Lane) ×ₚ Fax
abbrev Dry := Col (Breeze Raw.high)
abbrev Throttle := VS.of Motor ×ₚ VS.of Dry

def Ok (l : Leg) (x : Pond.X) : Prop := ‖x‖ ≤ breezeCap ∧ Warm l x.1.1

def rotate (l : Leg) (r : RepresentativeSequence PacketTravel.Pod) : Pond ⇝ Throttle :=
  Arrow.rising _ _ (Ok l) fun i => Raw.throttle l (r i)

abbrev price := fee 929.32

variable [HarmonicTransfer.FarApart] {l : Leg}

section Rotation
-- Cache instance dictionaries through the large product.
set_option synthInstance.maxSize 2048
private local instance (i) : SeminormedAddCommGroup (Pond.raw i) := inferInstance
private local instance (i) : NormedSpace ℝ (Pond.raw i) := inferInstance
private local instance : ModelNorm Pond.X Pond.raw := inferInstance

private local instance (i) : SeminormedAddCommGroup (Throttle.raw i) := inferInstance
private local instance (i) : NormedSpace ℝ (Throttle.raw i) := inferInstance
private local instance : ModelNorm Throttle.X Throttle.raw := inferInstance

private lemma Ok.move {x y} (h : Ok l x) (hy : ‖y - x‖ ≤ price⁻¹) : Ok l y := by
  obtain ⟨c, _⟩ := max_le_iff.mp hy
  exact ⟨um_transfer h.1 hy (by trop),
    h.2.move ((max_le_iff.mp c).1.trans (by trop))⟩

lemma Ok.at_raw {x} (h : Ok l x) {X} (hx : Represents X x) :
    Ev i, Raw.Fueled.At l (X i) := by
  have d : ‖x‖ < fee 929.31 := h.1.trans_lt (by trop)
  filter_upwards [hx.eventually_lt d, h.2.ev hx.1.1 (by norm_num : (0 : ℝ) < 1/2)] with i b e
  exact ⟨b.le, e⟩

private lemma rotation {r : RepresentativeSequence PacketTravel.Pod}
    (hr : Ev i, Raw.Fueled.Prices l (r i) i) :
    (rotate l r).Reg price ∧ ∀ {x X}, Ok l x → Represents X x →
      Represents (fun i => Raw.throttle l (r i) (X i)) ((rotate l r).out x) := by
  have c : Arrow.ChordOK Pond Throttle (Ok l) (fun i => Raw.throttle l (r i)) (vp 929.32) := {
    nonneg := zero_le_one.trans (one_le_vp _)
    safe := Ok.move
    poly h hx := by
      refine ⟨vp 929.32, Growth.of_le_scalePower ?_⟩
      filter_upwards [hr, h.at_raw hx] with i hi u using hi.bound u
    chord h e hx hy := by
      filter_upwards [hr, h.at_raw hx, (h.move e).at_raw hy] with i hi u v
      exact ⟨hi.lip u v, fun _ => hi.chord u v⟩ }
  exact ⟨c.reg, fun h => c.rep h⟩

end Rotation

/-! ## Inlet: prepare a port from the exterior -/

omit p [HarmonicTransfer.FarApart] in
lemma lin_get {ι E : RepresentativeSequence Type} [∀ i, Fintype (ι i)]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (j : Ultra ι) :
    Arrow.Lin (VS.of (ColArray ι E)) (VS.of (DCol E)) (fun x => cget x j) 1 where
  one := le_rfl
  ni := ⟨fun i x => x (reprSeq j i), fun _ _ _ hx => hx.cget (represents_reprSeq j)⟩
  bound x := (norm_cget_le x j).trans_eq (one_mul _).symm
  add x y := cget_add x y j
  smul r x := cget_smul r x j

variable [Width]

/-- Landing gain as a stage. -/
def collect (l) : Air l ⇝ VS.r :=
  .aff fun x => (prepare x.1 l x.2.1).2.2.1

omit [HarmonicTransfer.FarApart] in
lemma collect_reg (l) : (collect l).Reg 1 :=
  let i := Arrow.Lin.wire (VS.r ×ₚ Air l)
  (((i.fst.pair i.snd.fst).through (prepare_lin l)).snd.snd.fst).reg_aff

structure Door (x : (Air l).X) : Prop where
  sky : ‖x.1‖ ≤ breezeCap
  water : ‖x.2‖ ≤ waterLimit
  warm : Warm l ((steam l).out x.1)
  rate : ‖(collect l).out x - 1‖ ≤ margin

lemma Door.gain {x : (Air l).X} (h : Door x) : ‖(collect l).out x‖ ≤ 1 :=
  um_transfer norm_one.le h.rate (by trop)

lemma Door.move {x y : (Air l).X} (h : Door x) (hy : ‖y - x‖ ≤ price⁻¹) : Door y := by
  obtain ⟨c, w⟩ := max_le_iff.mp hy
  have m : price⁻¹ ≤ margin := by trop
  have p := prepare_lin l
  exact ⟨um_transfer h.sky c (by trop), um_transfer h.water w (by trop),
    h.warm.move ((p.fst.lip_aff ..).trans (c.trans m)),
    um_trans ((p.snd.snd.fst.lip_aff ..).trans (c.trans m)) h.rate⟩

def soak (j : PortAt l) (c : 𝓡) (x : (Air l).X) : Pond.X :=
  (prepare c l x.1, cget x.2.1 j, x.2.2)

omit [HarmonicTransfer.FarApart] in
private lemma soak_lin (j : PortAt l) : Arrow.Lin (VS.r ×ₚ Air l) Pond (fun x => soak j x.1 x.2) 1 :=
  let i := Arrow.Lin.wire (VS.r ×ₚ Air l)
  .pair ((i.fst.pair i.snd.fst).through (prepare_lin l))
    (.pair (i.snd.snd.fst.through (lin_get j)) i.snd.snd.snd)

lemma Door.ok {x : (Air l).X} (h : Door x) (j) : Ok l (soak j 1 x) :=
  ⟨((soak_lin j).le (1, x)).trans (max_le (norm_one.le.trans (by trop))
    (max_le h.sky (h.water.trans (by trop)))), h.warm⟩

omit [HarmonicTransfer.FarApart] in
lemma soak_represents {x X j J} (hx : Represents X x) (hj : Represents J (j : PortAt l)) :
    Represents (fun i => Raw.pond (X i) (J i)) (soak j 1 x) :=
  ⟨forecast_represents hx.1, hx.2.1.cget hj, hx.2.2⟩

variable [Roster]

def spin (a : Atlas l) (j : PortAt l) : Air l ⇝ Throttle :=
  { (rotate l (fun i => a.pod i (reprSeq j i))).comp (.aff fun x => soak j x.1 x.2) with
    Ok := Door }

variable {a : Atlas l}

/-- All we need of the booking at this stage. -/
def Turns (a : Atlas l) : Prop :=
  Ev i, ∀ j, Raw.Fueled.Prices l (a.pod i j) i

omit [HarmonicTransfer.FarApart] in
lemma turns [Roster.Sound] [PacketTravel.PodLaw] [Raw.ThrottleLaw] (ha : a.Ok) : Turns a := by
  filter_upwards [Raw.ThrottleLaw.prices, Atlas.sound ha] with i p s
  exact fun j => p _ _ (s j)

omit [HarmonicTransfer.FarApart] in
lemma Turns.prices (h : Turns a) (J : ∀ i, Cell (route l) i) :
    Ev i, Raw.Fueled.Prices l (a.pod i (J i)) i := h.mono fun i u => u (J i)

private lemma Turns.spin_reg (h : Turns a) (j) : (spin a j).Reg price :=
  (((rotation (h.prices _)).1.comp (soak_lin j).reg_aff).mono (mul_one _).le).withGate _
    (fun u => ⟨trivial, u.ok j⟩) Door.move

lemma Turns.rep (h : Turns a) {j J} (hj : Represents J (j : PortAt l)) {x}
    (d : Door x) {X} (hx : Represents X (soak j 1 x)) :
    Represents (fun i => Raw.throttle l (a.pod i (J i)) (X i)) ((spin a j).out x) :=
  ((rotation (h.prices (reprSeq j))).2 (d.ok j) hx).congr
    ((Ultra.ev_eq (represents_reprSeq j) hj).mono fun i e => by rw [e])

/-! ## Gate -/

abbrev still := Expo.visc * (-0.26)
abbrev hum := Expo.visc * (-0.51)

def Fit (z : Dry) : Prop := ‖z‖ ≤ Real.exp still ∧
  ∃ Z, Represents Z z ∧ (fun i => (Z i).gusts) ≼ scalePower hum

section
omit [Width] [Roster] [HarmonicTransfer.FarApart]

private lemma fit_of_near {x y : Dry} {X Y}
    (hx : Represents X x) (hy : Represents Y y) (e : ‖y - x‖ ≤ Real.exp hum)
    (h : (fun i => (X i).gusts) ≼ scalePower hum) :
    (fun i => (Y i).gusts) ≼ scalePower hum := by
  have d := Breeze.growth_gusts ((hy.sub hx).norm_le_exp_iff.mp e)
  apply (d.add h).congr
  exact holds_of_all fun i => Breeze.ext fun t =>
    show Sm.swing (Y i t - X i t) + Sm.swing (X i t) = Sm.swing (Y i t) by
      rw [map_sub, sub_add_cancel]

lemma Fit.osc {x : Dry} (h : Fit x) {X} (hx : Represents X x) :
    (fun i => (X i).gusts) ≼ scalePower hum :=
  let ⟨_, r, c⟩ := h.2
  fit_of_near r hx (by rw [sub_self, norm_zero]; positivity) c

end

omit [Width] [Roster] in
private lemma Fit.move {x y : Dry} (h : Fit x) (e : ‖y - x‖ ≤ Real.exp hum) : Fit y := by
  obtain ⟨_, hy⟩ := exists_represents y
  obtain ⟨_, r, c⟩ := h.2
  exact ⟨um_transfer h.1 e (by trop), _, hy, fit_of_near r hy e c⟩

/-- The gate: alongside sky, water and pose conditions we check
stillness of the *dry* drift (including the remote wall but before
adding local water into the cradle). -/
structure Open (a : Atlas l) (x : (Air l).X) : Prop where
  door : Door x
  dry (j) : Fit ((spin a j).out x).2

def motor (a : Atlas l) (j : PortAt l) : Air l ⇝ VS.of Motor :=
  { Arrow.fst.comp (spin a j) with Ok := Open a }

def raw (a : Atlas l) (i) (j) (x) :=
  (Raw.throttle l (a.pod i j) (Raw.pond x j)).1

abbrev toll := fee 929.34

namespace Turns
variable (h : Turns a)
include h

lemma safe {x y} (hx : Open a x) (hy : ‖y - x‖ ≤ toll⁻¹) : Open a y := by
  have e : ‖y - x‖ ≤ price⁻¹ := hy.trans (by trop)
  refine ⟨hx.door.move e, fun j => (hx.dry j).move ?_⟩
  have g := h.spin_reg j
  exact ((le_max_right ..).trans (g.lip hx.door e)).trans
    ((mul_le_mul_of_nonneg_left hy g.nonneg).trans (by trop))

lemma reg (j) : (motor a j).Reg toll :=
  ((h.spin_reg j).fst.mono (by trop)).withGate _ (fun u => ⟨u.door, trivial⟩) h.safe

lemma motor_represents {x X j J} (d : Door x) (hx : Represents X x) (hj : Represents J j) :
    Represents (fun i => raw a i (J i) (X i)) ((motor a j).out x) :=
  (h.rep hj d (soak_represents hx hj)).1

lemma ni_run : NearlyInternalOn (fun p : Dot (Air l).X × PortAt l => (motor a p.2).run p.1)
    {p | Open a p.1.val} :=
  Arrow.ni_run_family h.reg
    ⟨fun i p => raw a i p.2 p.1, fun _ _ g r => h.motor_represents g.door r.1 r.2⟩

end Turns

/-! ## Replay and refill -/

lemma Turns.fuel (h : Turns a) {j : PortAt l} (J : ∀ i, Cell (route l) i) {x}
    (d : Door x) {X} (hx : Represents X (soak j 1 x)) :
    Ev i, Raw.Fueled l (a.pod i (J i)) (X i) (Raw.throttle l (a.pod i (J i)) (X i)) := by
  filter_upwards [h.prices J, (d.ok j).at_raw hx] with i p b using p.runs b

omit [Width] [Roster] [HarmonicTransfer.FarApart] in
open Raw in
private lemma same {i} {x y : Raw.Pond i} (r)
    (e : ∀ t ∈ Ico l.start l.stop, dial x t = dial y t) :
    throttle l r x = throttle l r y := by
  have aux {a b : Raw.Pond i} {z} (g : ∀ t ∈ Ico l.start l.stop, dial a t = dial b t)
      (f : Fueled l r a z) : Fueled l r b z :=
    ⟨fun h => (g _ h) ▸ f.dry h,
     fun h => (g _ h) ▸ f.drift h,
     fun h => (g _ h) ▸ f.diffusion h, f.off⟩
  exact congrArg Classical.epsilon (funext fun _ =>
    propext ⟨aux e, aux fun t h => (e t h).symm⟩)

lemma Turns.tie {a : Atlas .issue} (h : Turns a) {x y : (Air .issue).X}
    (dx : Door x) (dy : Door y) (e : Tie x y) (j) :
    (motor a j).out x = (motor a j).out y := by
  obtain ⟨X, hx⟩ := exists_represents x.1.2
  obtain ⟨Y, hy, xy⟩ := SmTime.patch 0 1 hx (y := y.1.2) (fun _ h => e.fax h)
  obtain ⟨S, hs⟩ := exists_represents x.1.1
  obtain ⟨W, hw⟩ := exists_represents x.2
  have rx : Represents (fun i => ((S i, X i), W i)) x := ⟨⟨hs, hx⟩, hw⟩
  have ry : Represents (fun i => ((S i, Y i), W i)) y :=
    ⟨⟨by rw [← e.climate]; exact hs, hy⟩, by rw [← e.water]; exact hw⟩
  obtain ⟨J, hj⟩ := exists_represents j
  refine ((h.motor_represents dx rx hj).congr ?_).eq (h.motor_represents dy ry hj)
  refine holds_of_all fun i => congrArg Prod.fst (same _ (fun t ht => ?_))
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (xy i ⟨(by norm_num [Leg.start] :
    (0 : ℝ) ≤ Leg.issue.start).trans ht.1, ht.2⟩) rfl))

def fill (x : (Air l).X) (n : (Near (route l)).X) : (Air l).X := (x.1, n, x.2.2)

omit [Roster] [HarmonicTransfer.FarApart] in
private lemma Door.refill {x : (Air l).X} (h : Door x)
    {n} (hn : ‖n‖ ≤ waterLimit) : Door (fill x n) :=
  ⟨h.sky, max_le hn ((le_max_right ..).trans h.water), h.warm, h.rate⟩

omit [Roster] [HarmonicTransfer.FarApart] in
private lemma Door.clear {x : (Air l).X} (h : Door x) : Door (fill x 0) :=
  h.refill (by rw [norm_zero]; positivity)

end Rotor
end StableCascade.CascadeTransport

/-!
## Near-wall injection

Holding poses fixed, the dependence of the motor on near water
is particularly simple: only a drift summand, the near field
weighted by a power factor. We also linearize this law,
including when poses move, by differentiating along a beam.
-/

namespace StableCascade
open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution CascadeTransport Set
open Filter
open scoped FastCol FastVector Topology

variable [Scale]

namespace CapsuleExposure.Shows

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]

lemma l {f} {x : Dot (E × F)} (h : Shows f x) : Shows (fun t => (f t).1) x.l :=
  h.clm (.fst ..)

lemma r {f} {x : Dot (E × F)} (h : Shows f x) : Shows (fun t => (f t).2) x.r :=
  h.clm (.snd ..)

lemma add {f g} {x y : Dot E} (h : Shows f x) (k : Shows g y) :
    Shows (fun t => f t + g t) (x + y) :=
  ⟨congrArg₂ (· + ·) h.val k.val, h.vel.add k.vel⟩

private lemma packetScale {a : Dot 𝓡} {x : Dot E} {f g} (h : Shows f a) (k : Shows g x) :
    Shows (fun t => f t • g t) (dscale a x) := by
  refine ⟨congrArg₂ (· • ·) h.val k.val, ?_⟩
  have q := h.vel.smul k.vel
  rw [h.val, k.val] at q
  exact q

end

lemma run {A B : VS} {f : A ⇝ B} {g x} (h : Shows g x) {L}
    (hf : f.Reg L) (ok : f.Ok x.val) :
    Shows (fun t => f.out (g t)) (f.run x) :=
  Stable.through ⟨_, hf⟩ h ⟨ok, rfl⟩

lemma slice {f} {x : Dot (Col Lane)} (h : Shows f x) (t) :
    Shows (fun s => Breeze.trace (f s) t) (CascadeTransport.slice x t) :=
  (h.clm Breeze.trace).clm (MCad.eval t)

lemma dget {ι E : RepresentativeSequence Type} [∀ i, Fintype (ι i)]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f} {x : Dot (ColArray ι E)} (h : Shows f x) (j) :
    Shows (fun s => cget (f s) j) (CascadeTransport.dget x j) := by
  simpa only [cgetL_apply, CascadeTransport.dget] using h.clm (cgetL j)

private lemma pressure {a m : Dot 𝓡} {f g} (h : Shows f a) (k : Shows g m) (e : m.val ≠ 0) :
    Shows (fun t => (1 + f t) / g t ^ 2)
      ((1 + a.val) / m.val ^ 2, a.vel / m.val ^ 2 - 2 * (1 + a.val) * m.vel / m.val ^ 3) := by
  refine ⟨by rw [h.val, k.val], ?_⟩
  have q := (h.vel.const_add 1).div (k.vel.pow 2) (by simp [k.val, e])
  convert! q using 1
  simp only [Dot.vel, Pi.pow_apply, h.val, k.val]
  norm_num
  field_simp

end CapsuleExposure.Shows

namespace CascadeTransport.Rotor

variable [Params] [Width] {l : Leg}

private def datum (x : (Air l).X) (t) := vapor ((steam l).out x.1) t

private def watt (x : (Air l).X) (t : Hyper ℝ) : 𝓡 :=
  if t ∈ l.active then (1 + (datum x t).1) / (datum x t).2.1.2.1 ^ 2 else 0

private lemma voltage {x : (Air l).X} (d : Door x) {t} (ht : t ∈ l.active) :
    (datum x t).2.1.2.1 ≠ 0 :=
  (one_half_pos.trans_le (d.warm.half_le ht)).ne'

private lemma showPower {f} {x : Dot (Air l).X} (h : Shows f x) (d : Door x.val) (t) :
    Shows (fun s => watt (f s) t) (power x t) := by
  by_cases ht : t ∈ l.active
  · simp only [power, watt, ite_eq_left ht]
    have p := h.l.run (steam_reg l) trivial
    exact (p.l.clm (MCad.eval t)).pressure (p.r.l.r.l.clm (MCad.eval t)) (voltage d ht)
  · simp only [power, watt, ite_eq_right ht]
    exact Shows.zero

private def wattRaw (l : Leg) {i} (x : Raw.Pond i) (t : ℝ) :=
  if t ∈ Ico l.start l.stop then (Raw.dial x t).power else 0

private lemma watt_represents {x : (Air l).X} (d : Door x)
    {X} (hx : Represents X x) {T t} (ht : Represents T t)
    (J : ∀ i, Cell (route l) i) :
    Represents (fun i => wattRaw l (Raw.pond (X i) (J i)) (T i)) (watt x t) := by
  have e : t ∈ l.active ↔ Ev i, T i ∈ Ico l.start l.stop :=
    (show Hyper.mk T = t from ht) ▸ Leg.mk_active l T
  change Hyper.mk T = t at ht
  subst t
  by_cases g : Hyper.mk T ∈ l.active
  · rw [watt, ite_eq_left g]
    have u := vaporReads.rep (forecast_represents hx.fst).fst T
    exact ((Represents.one.add u.fst).div (u.snd.fst.snd.fst.pow _)
      (pow_ne_zero _ (voltage d g))).congr
      ((e.mp g).mono fun _ h => (ite_eq_left h).symm)
  · rw [watt, ite_eq_right g]
    exact Represents.zero.congr ((holds_not.mpr (e.not.mp g)).mono fun _ h => (ite_eq_right h).symm)

omit [Width] in
open Raw in
lemma blend {i} {x : Raw.Pond i} {r y} (h : Fueled l r x y) {t} (ht : t ∈ Ico l.start l.stop) :
    y.1.1 t = (y.2 t).atOrder grade + (dial x t).power • x.2.1 t :=
  Sm.ext fun u => (h.drift ht u).trans
    (congrArg (· + _) (h.dry ht u).symm)

omit [Width] in
open Raw in
private lemma addWet {i} {x : Raw.Pond i} {r a b} (hx : Fueled l r x a)
    (hy : Fueled l r (x.1, 0, x.2.2) b) (t) :
    a.1.2 t = b.1.2 t ∧ a.2 t = b.2 t ∧
    a.1.1 t = b.1.1 t + wattRaw l x t • x.2.1 t := by
  by_cases ht : t ∈ Ico l.start l.stop
  · have e : a.2 t = b.2 t :=
      Sm.ext fun u => (hx.dry ht u).trans (hy.dry ht u).symm
    refine ⟨(hx.diffusion ht).trans (hy.diffusion ht).symm, e, ?_⟩
    rw [blend hx ht, blend hy ht, e, wattRaw, ite_eq_left ht]
    rw [show (0 : Lane) t = 0 from rfl, smul_zero, add_zero]
  · obtain ⟨u, v, w⟩ := hx.off ht
    obtain ⟨u', v', w'⟩ := hy.off ht
    rw [wattRaw, ite_eq_right ht, zero_smul, add_zero]
    exact ⟨v.trans v'.symm, w.trans w'.symm, u.trans u'.symm⟩

variable [HarmonicTransfer.FarApart] [MemoryGeometry.Roster] {a : Atlas l}

private lemma Turns.wet (h : Turns a) {x} (d : Door x) (j) :
    let y := (spin a j).out x
    let z := (spin a j).out (fill x 0)
    y.1.2 = z.1.2 ∧ y.2 = z.2 ∧ ∀ t,
      Breeze.trace y.1.1 t = Breeze.trace z.1.1 t +
        watt x t • Breeze.trace (cget x.2.1 j) t := by
  obtain ⟨J, hj⟩ := exists_represents j
  obtain ⟨X, hx⟩ := exists_represents x
  have hy : Represents (fun i => ((X i).1, 0, (X i).2.2))
    (fill x 0) := ⟨hx.1, Represents.zero, hx.2.2⟩
  have u := soak_represents hx hj
  have v := soak_represents hy hj
  have r := h.rep hj d u
  have s := h.rep hj d.clear v
  have e := ((h.fuel J d u).and (h.fuel J d.clear v)).mono fun _ f => addWet f.1 f.2
  refine ⟨(r.fst.snd.congr (e.mono fun _ f => Cad.ext fun t => (f t).1)).eq s.fst.snd,
    (r.snd.congr (e.mono fun _ f => Breeze.ext fun t => (f t).2.1)).eq s.snd, fun t => ?_⟩
  obtain ⟨T, ht⟩ := exists_represents t
  have m := Breeze.trace_represents (hx.snd.fst.cget hj) ht
  exact ((Breeze.trace_represents r.fst.fst ht).congr (e.mono fun i f => (f (T i)).2.2)).eq
    ((Breeze.trace_represents s.fst.fst ht).add ((watt_represents d hx ht J).smul m))

lemma Turns.refill (h : Turns a) {x} (dx : Open a x) {n} (hn : ‖n‖ ≤ waterLimit) :
    Open a (fill x n) := by
  have dy := dx.door.refill hn
  refine ⟨dy, fun j => ?_⟩
  have e := (h.wet dy j).2.1.trans (h.wet dx.door j).2.1.symm
  exact e.symm ▸ dx.dry j

theorem Turns.near (h : Turns a) {x : Dot (Air l).X} (dx : Open a x.val) (j) :
    let w := (motor a j).run x
    let y := (motor a j).run (dry x)
    w.r = y.r ∧ ∀ t, slice w.l t = slice y.l t + dscale (power x t) (slice (dget x.r.l j) t) := by
  have dy := h.refill dx (n := 0) (by rw [norm_zero]; positivity)
  have p := shows_beam x
  have q : Shows (fun s => fill (beam x s) 0) (dry x) :=
    p.l.pair (Shows.zero.pair p.r.r)
  have u := p.run (h.reg j) dx
  have v := q.run (h.reg j) dy
  have e : ∀ᶠ s in 𝓝 0, Open a (beam x s) := Stable.near ⟨_, h.reg j⟩ dx
  refine ⟨u.r.eq v.r ?_, fun t => ?_⟩
  · exact e.mono fun s ds => (h.wet ds.door j).1
  · have w := (showPower p dx.door t).packetScale ((p.r.l.dget j).slice t)
    exact (u.l.slice t).eq ((v.l.slice t).add w) (e.mono fun s ds => (h.wet ds.door j).2.2 t)

end CascadeTransport.Rotor
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
