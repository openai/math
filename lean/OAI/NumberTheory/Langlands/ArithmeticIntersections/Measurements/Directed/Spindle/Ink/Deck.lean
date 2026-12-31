module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink
public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Generic deck laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac NNReal
open Filter

variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}
variable {H K : Type}


namespace Ink

open CategoryTheory.Langlands Probability.Langlands

variable (d : Ink M H) {o : Observation I C}
variable {A B Z W : Rack I C H}

open scoped _root_.Topology

/-- Input to the deck construction: calls agree at flat racks with
the vertical observation in scaled ultralimit. -/
@[expose] public def Scan [Zero H] (o : Observation I C) : Prop :=
  ∀ {A B f}, Safe c.timer k A B f → A.Flat → B.Flat → ∀ x,
    Tendsto (fun j ↦
      let i := o.proj j
      Real.exp (-A.energy i) / c.timer.N i *
        callPayoff ((o.read j).law (A.dress i) (B.dress i) (f i)) (c.timer.N i * x))
      o.fl (𝓝 ((d.deck o).call A B f x))

/-- Vanishing formulation, proof-directed. -/
@[expose] public def Vanishes {A B : Rack I C H} (ha : A.Valid c.timer k) (hb : B.Valid c.timer k)
    (f : Arr A.obj B.obj) (s : ℝ) : Prop :=
  (M.send (node A ha) (node B hb) f).ScoreCost (d.paint A ha).toScore (d.paint B hb).toScore s

section

variable [SingAPI D]

public lemma call_zero_iff (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f) (s) :
    (d.deck o).call A B f s = 0 ↔ d.Vanishes ha hb f s := by
  rw [d.call ha hb]
  exact singCall_eq_zero_iff (d.paint A ha).l2.l1 (d.paint B hb).l2.l1 ..

public lemma place_zero_iff {A B : Rack I C K} (p : ℝ≥0 → ℝ≥0) (u : K → H)
    (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f) (s) :
    (d.deck o).call (A.place p u) (B.place p u) f s = 0 ↔
      (d.pull p u).Vanishes ha hb f s := by
  rw [d.call_place p u ha hb]
  exact singCall_eq_zero_iff ((d.pull p u).paint A ha).l2.l1 ((d.pull p u).paint B hb).l2.l1 ..

instance finite (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f : Arr A.obj B.obj) :
    MeasureTheory.IsFiniteMeasure (d.law A B ha hb f) := by
  unfold law; infer_instance

lemma int (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f : Arr A.obj B.obj) :
    MeasureTheory.Integrable id (d.law A B ha hb f) :=
  singLaw_integrable (d.paint A ha).l2.l1 (d.paint B hb).l2.l1 ..

lemma iso (ha : A.Valid c.timer k) (hb : B.Valid c.timer k)
    (g : ∀ i, IsoA (A.obj i) (B.obj i))
    (e : IsoA (M.obj (node A ha)) (M.obj (node B hb)))
    (he : M.send (node A ha) (node B hb) (fun i ↦ (g i).hom) = e.hom)
    (he' : M.send (node B hb) (node A ha) (fun i ↦ (g i).inv) = e.inv)
    (hs : e.score (d.paint A ha).toScore = (d.paint B hb).toScore) :
    (d.deck o).isometry A B g := by
  rw [Deck.isometry, Deck.clean, Deck.clean, d.call_zero_iff ha hb, d.call_zero_iff hb ha,
    Vanishes, Vanishes, he, he']
  exact Mor.scoreCost_iso hs

end

section

variable [SingAPI D] [QLinear C] (l : M.Law)

include l

lemma assoc (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (hz : Z.Valid c.timer k) :
    (d.deck o).isometry ((A.pair B).pair Z) (A.pair (B.pair Z))
      (fun _ ↦ tAssoc _ _ _) := by
  refine d.iso ((ha.pair hb).pair hz) (ha.pair (hb.pair hz)) _ _
    (l.assoc (node A ha) (node B hb) (node Z hz))
    (l.assoc_inv (node A ha) (node B hb) (node Z hz)) ?_
  exact IsoA.score_tAssoc (d.paint A ha).toScore (d.paint B hb).toScore (d.paint Z hz).toScore

lemma braid (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) :
    (d.deck o).isometry (A.pair B) (B.pair A) (fun _ ↦ tBraid _ _) :=
  d.iso (ha.pair hb) (hb.pair ha) _ _
    (l.braid (node A ha) (node B hb)) (l.braid_inv (node A ha) (node B hb))
    (IsoA.score_tBraid (d.paint A ha).toScore (d.paint B hb).toScore)

lemma lunit (ha : A.Valid c.timer k) :
    (d.deck o).isometry (.pair .one A) A (fun _ ↦ tLUnit _) :=
  d.iso ((Rack.valid_one ..).pair ha) ha _ _
    (l.lunit (node A ha)) (l.lunit_inv (node A ha))
    (IsoA.score_tLUnit (d.paint A ha).toScore)

lemma runit (ha : A.Valid c.timer k) :
    (d.deck o).isometry (.pair A .one) A (fun _ ↦ tRUnit _) :=
  d.iso (ha.pair (Rack.valid_one ..)) ha _ _ (l.runit (node A ha))
    (l.runit_inv (node A ha)) (IsoA.score_tRUnit (d.paint A ha).toScore)

lemma fuse {a b : I → Box} {x y : I → ℝ} (ha : WireSize c.timer a x)
    (hb : WireSize c.timer b y) (z : H) (hz : (d.hor z).Charge) :
    (d.deck o).isometry (.pair (.hor a x z) (.hor b y z))
      (.hor (fun i ↦ (a i).prod (b i)) (x+y) z) (fun _ ↦ .refl _) := by
  let u : Cable c := ⟨_, _, ha⟩
  let v : Cable c := ⟨_, _, hb⟩
  refine d.iso ((Rack.valid_hor _ ha z).pair (Rack.valid_hor _ hb z))
    (Rack.valid_hor _ (ha.prod hb) z) _ (F.mul u.wire v.wire) (l.fuse u v) (l.fuse_inv u v) ?_
  exact congrArg Score2.toScore (hz.tensor u.wire v.wire).symm

lemma call_seq {f g} (h : Safe c.timer k A B f) (j : Safe c.timer k B Z g) (x y) :
    (d.deck o).call A Z (fun i ↦ f i ≫ₐ g i) (x+y) ≤
      (d.deck o).call A B f x + (d.deck o).call B Z g y := by
  rw [d.call h.src j.tgt, d.call h.src h.tgt, d.call j.src j.tgt]
  unfold law
  rw [l.seq (okNode h) (okNode j)]
  exact singCall_seq (d.paint A h.src).l2.l1 (d.paint B h.tgt).l2.l1 (d.paint Z j.tgt).l2.l1 ..

lemma call_tensor {f g} (h : Safe c.timer k A B f) (j : Safe c.timer k Z W g)
    {x y} (hf : 0 < (d.deck o).call A B f x) (hg : 0 < (d.deck o).call Z W g y) :
    0 < (d.deck o).call (A.pair Z) (B.pair W) (fun i ↦ f i ⊗ₐ g i) (x+y) := by
  rw [d.call h.src h.tgt] at hf
  rw [d.call j.src j.tgt] at hg
  rw [d.call (h.src.pair j.src) (h.tgt.pair j.tgt)]
  unfold law
  rw [l.tensor (okNode h) (okNode j)]
  exact singCall_tensor
    (d.paint A h.src).l2.l1 (d.paint B h.tgt).l2.l1
    (d.paint Z j.src).l2.l1 (d.paint W j.tgt).l2.l1 hf hg

variable (mass : ∀ X, len D (M.obj X) = X.mass)

include mass

lemma spectator {f} (h : Safe c.timer k A B f) (hz : Z.Valid c.timer k) (x) :
    (d.deck o).call (A.pair Z) (B.pair Z) (fun i ↦ f i ▷ₐ Z.obj i) x =
      Z.mass c.timer k * (d.deck o).call A B f x := by
  rw [d.call (h.src.pair hz) (h.tgt.pair hz), d.call h.src h.tgt]
  unfold law
  rw [l.tensor (okNode h) (safeId (node Z hz)), l.id, ← Node.mass_node Z hz, ← mass]
  exact singCall_spectator
    (d.paint A h.src).toScore (d.paint B h.tgt).toScore (d.paint Z hz).toScore ..

public theorem deck_law [Zero H] (obs : o.Law c.timer k)
    (hor : ∀ x, (d.hor x).Charge) (scan : d.Scan o) : (d.deck o).Law c.timer k where
  observation := obs
  nonneg h x := by rw [d.call h.src h.tgt]; exact callPayoff_nonneg ..
  anti h := by rw [d.call h.src h.tgt]; exact antitone_callPayoff (d.int ..)
  continuous h := by rw [d.call h.src h.tgt]; exact continuous_callPayoff (d.int ..)
  tendsto h := by rw [d.call h.src h.tgt]; exact tendsto_callPayoff_atTop (d.int ..)
  convex h := by rw [d.call h.src h.tgt]; exact convexOn_callPayoff (d.int ..)
  cong h h' he := by
    rw [d.call h.src h.tgt, d.call h'.src h'.tgt]
    unfold law
    rw [l.cong (okNode h) he]
  add {A B _ _} h h' _ := by
    rw [d.call h.src h.tgt, d.call h.src h.tgt, d.call h.src h.tgt]
    unfold law
    rw [l.add (okNode h) (okNode h')]
    exact singCall_add (d.paint A h.src).l2.l1 (d.paint B h.tgt).l2.l1 ..
  seq h := d.call_seq l h
  zero h _ := by
    rw [d.call_zero_iff h.src h.tgt, Vanishes, l.zero (okNode h)]
    exact Mor.zero_scoreCost _ _ _
  neg h := by
    rw [d.call h.src h.tgt, d.call h.src h.tgt]
    unfold law
    rw [l.neg (okNode h), singLaw_neg]
  id {A} ha x := by
    rw [d.call ha ha, law, l.id, singLaw_aid,
      callPayoff_smul_measure, callPayoff_dirac, zero_sub,
      ENNReal.toReal_ofReal ((len _).nonneg _), mass, Node.mass_node]
  spectator h := d.spectator l mass h
  tensor h j _ _ := d.call_tensor l h j
  assoc ha := d.assoc l ha
  braid ha := d.braid l ha
  lunit ha := d.lunit l ha
  runit ha := d.runit l ha
  fuse_wire ha hb z := d.fuse l ha hb z (hor z)
  scan := scan

end


namespace Vanishes

variable {d e : Ink M H} {ha : A.Valid c.timer k} {hb : B.Valid c.timer k}
    {f : Arr A.obj B.obj} {s t : ℝ}

public lemma add (h : d.Vanishes ha hb f s) (j : e.Vanishes ha hb f t) :
    (d+e).Vanishes ha hb f (s+t) := by
  rw [Vanishes, paint_add, paint_add]
  exact Mor.ScoreCost.add_score h j

public lemma scale (h : d.Vanishes ha hb f s) (ht : 0 ≤ t) :
    (d.scale t).Vanishes ha hb f (t*s) := by
  rw [Vanishes, paint_scale, paint_scale]
  exact Mor.ScoreCost.scale h ht

public lemma bare (h : d.Vanishes ha hb f s) (a : A.Bare) (b : B.Bare) (eq : d.hor = e.hor) :
    e.Vanishes ha hb f s := by
  rw [Vanishes, e.paint_bare d eq.symm _ ha a, e.paint_bare d eq.symm _ hb b]
  exact h

end Vanishes

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
