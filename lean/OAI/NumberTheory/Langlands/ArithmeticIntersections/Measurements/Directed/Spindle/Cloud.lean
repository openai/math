module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WireLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink.Display
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Haze
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Sun
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool.SpoolStar

/-! Clouds: deck construction out of motor, with horizontal star-motion/opposition bridge. -/

open OAI.CategoryTheory.Langlands OAI.Probability.Langlands

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac NNReal
open ProbabilityTheory Filter
variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}

theorem panel_size (X : PureWire c) (m : ∀ i, Box.Model (X.idx i))
    (h : ∀ᶠ i in c.U.f, Nat.card (X.idx i) * Real.exp (-X.energy i) = 1) :
    WireSize c.timer (fun i ↦ (m i).box) X.energy := by
  obtain ⟨L, hL⟩ := X.bounded_energy
  refine ⟨size_iff.mpr ⟨1, 1, one_pos, h.mono ?_⟩, L, hL.mono (fun i hi ↦ hi.2)⟩
  intro i hi
  rw [Nat.card_congr (m i).index, hi]
  exact ⟨le_rfl, le_rfl⟩

theorem bit_size (c : Clock I) :
    WireSize c.timer (fun i ↦ (c.timer.bit i).box) c.timer.bitEnergy :=
  panel_size c.bit c.timer.bit (.of_forall fun _ ↦ Clock.bitMass _)

abbrev bitPanel (c : Clock I) (k : Kit C) :=
  Panel.leaf k c.bit c.timer.bit (bit_size c)

abbrev starPanel (c : Clock I) (k : Kit C) :=
  (bitPanel c k).pair ((bitPanel c k).pair (bitPanel c k))

variable [QLinear C]

theorem star_gate :
    (starPanel c k).gate (starPanel c k) c.timer.starMatrix =
      (fun i ↦ (c.timer.starBit i).mat C (c.timer.starBit i) (c.timer.starMatrix i)) := by
  funext i
  change aid _ ⊗ₐ (aid _ ⊗ₐ aid _) ≫ₐ _ ≫ₐ (aid _ ⊗ₐ (aid _ ⊗ₐ aid _)) = _
  simp
  rfl

variable {H : Type} [Zero H] (d : Ink M H)

omit [QLinear C] in
theorem star_valid (x y : H) : (c.timer.starRack x y).Valid c.timer k :=
  let h : ∀ (z : H), (c.timer.bitRack z).Valid c.timer k := Rack.valid_hor k (bit_size c)
  (h _).pair ((h _).pair (h _))

theorem star_display (h : F.Valid) (l : M.Law) (x y : H)
    (hz : d.hor 0 = 0) (hx : (d.hor x).Charge) (hy : (d.hor y).Charge) :
    d.display h.toLaw l _ (star_valid x y) (starPanel c k) =
      F.right _ _ (F.pack _ _ ((d.hor x).flag c.bit) ((d.hor y).flag c.bit)) := by
  let hb : ∀ (z : H), (c.timer.bitRack z).Valid c.timer k := Rack.valid_hor k (bit_size c)
  erw [d.display_pair (ha := hb 0) (hb := (hb x).pair (hb y)) h.toLaw l (bitPanel c k)
          ((bitPanel c k).pair (bitPanel c k)),
      d.display_pair (ha := hb x) (hb := hb y) h.toLaw l (bitPanel c k) (bitPanel c k),
      d.display_leaf h.toLaw l (X := c.bit) c.timer.bit (bit_size c) x hx,
      d.display_leaf h.toLaw l (X := c.bit) c.timer.bit (bit_size c) y hy,
      d.display_leaf h.toLaw l (X := c.bit) c.timer.bit (bit_size c) 0
        (hz ▸ (Spool.zero_gaussian h).toCharge),
      hz, Assignment.flag_zero, Frame.zero_pack]

def starV (h : F.Law) (x y : Assignment F) : ℝ :=
  motion h ((Control.add c).both (Control.add c))
    (F.pack _ _ (x.flag c.bit) (y.flag c.bit))

omit [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D] in
private theorem star_hom (h : F.Law) :
    (h.control (Spool.star c)).hom = F.map _ _ c.timer.starMatrix := by
  classical
  rw [Spool.gate_power, Spool.power_fork]
  apply congrArg
  funext i
  ext a b
  erw [moveMatrix_apply, Timer.starMatrix, Matrix.of_apply]
  congr! 2

theorem star_call [SingAPI D] (o : Observation I C)
    (h : F.Valid) (l : M.Law) (x y : H) {u v}
    (hz : d.hor 0 = 0) (hx : (d.hor x).Gaussian u) (hy : (d.hor y).Gaussian v) :
    (d.deck o).call (c.timer.starRack x y) (c.timer.starRack x y)
      (fun i ↦ (c.timer.starBit i).mat C (c.timer.starBit i) (c.timer.starMatrix i)) =
      callPayoff (gaussianReal 0 (starV h.toLaw (d.hor x) (d.hor y)).toNNReal) := by
  erw [← star_gate (c := c) (k := k),
        d.call_iso h.toLaw l o (ha := star_valid x y) (hb := star_valid x y) (starPanel c k)
          (starPanel c k) rfl _ _ (star_hom h.toLaw),
        star_display d h l x y hz hx.toCharge hy.toCharge]
  exact congrArg _ (Spool.star_law h hx hy)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac NNReal
open ProbabilityTheory Filter
variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}

structure Cloud (k : Kit C) (h : F.Valid) where
  engine : Motor k F
  pigment : Pigment engine
  obs : Observation I C

variable {h : F.Valid} (d : Cloud k h)

namespace Cloud

def ink : Ink d.engine (Vapor h) := haze h d.pigment

def deck : Deck I C (Vapor h) := d.ink.deck d.obs

variable [QLinear C]

structure Valid : Prop where
  engine : d.engine.Law
  mass : ∀ X, len D (d.engine.obj X) = X.mass
  obs : d.obs.Law c.timer k
  scan : d.ink.Scan d.obs

variable [PairAPI.{0}] [SingAPI D]

omit [PairAPI.{0}] in
theorem law (l : d.Valid) : d.deck.Law c.timer k :=
  haze_law h d.pigment d.obs l.engine l.mass l.obs l.scan

theorem wire (l : d.Valid) : d.deck.WireLaw c.timer k (Vapor.gap h).d :=
  haze_wire h d.pigment d.obs l.engine

variable {x y : Assignment F}

theorem star (l : d.Valid) {u v} (hx : x.Gaussian u) (hy : y.Gaussian v) :
    let a := Vapor.encode h x
    let b := Vapor.encode h y
    d.deck.call (c.timer.starRack a b) (c.timer.starRack a b)
      (fun i ↦ (c.timer.starBit i).mat C (c.timer.starBit i) (c.timer.starMatrix i)) =
      callPayoff (gaussianReal 0 (starV h.toLaw x y).toNNReal) := by
  intro a b
  have e : d.ink.hor a = x := Vapor.read_encode h hx
  have f : d.ink.hor b = y := Vapor.read_encode h hy
  have E := star_call d.ink d.obs h l.engine a b (Vapor.read_zero h)
                 (show (d.ink.hor a).Gaussian u from e.symm ▸ hx)
                 (show (d.ink.hor b).Gaussian v from f.symm ▸ hy)
  rwa [e, f] at E

def Contra : Prop :=
  ∀ {S : Set ℂ} {put : ℂ → Vapor h}
     (_ : Eucone (Vapor.gap h).d S put) {a b : ℂ},
    a ∈ S → b ∈ S → ‖a‖ = 1 → ‖b‖ = 1 → d.deck.Star c.timer (put a) (put b) → a+b = 0

theorem opposed (l : d.Valid) (op : d.Contra) (hx : x.Gaussian 1) (hy : y.Gaussian 1)
    (lb : 2 * Real.log 2 ≤ starV h.toLaw x y) : x + y = 0 := by
  obtain ⟨p⟩ := (PairAPI.pair h hx hy).wedge
  rw [opposed_iff p]
  apply op (haze_cone h p) p.u_mem p.v_mem
  · nlinarith [p.norm_u h hx, norm_nonneg p.u]
  · nlinarith [p.norm_v h hy, norm_nonneg p.v]
  · rw [Function.comp_apply, Function.comp_apply, p.put_u, p.put_v]
    exact ⟨_, lb, d.star l hx hy⟩

theorem recovered (l : d.Valid) (op : d.Contra) {m : ℕ}
    {r : Fin m → Assignment F} (hr : Recovered h.toLaw r)
    {i j} (ne : i ≠ j) : r i + r j = 0 := by
  rcases lt_or_gt_of_ne ne with e | e
  · exact d.opposed l op (hr.gaussian i) (hr.gaussian j) (hr.two e)
  exact opposed_symm (d.opposed l op (hr.gaussian j) (hr.gaussian i) (hr.two e))

end Cloud

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
