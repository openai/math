module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Batch

/-!
# Queries of a campaign result

Apply pressure laws on passive pads. Swap with fresh, receive
at the high end.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab FinLaw

section Comm
variable {a : Type}

def knob (g : Equiv.Perm a) : Bool → Equiv.Perm a
  | false => g
  | true => g.symm

def twistComm (g h : Equiv.Perm a) (σ : Bool) :=
  ((knob g σ).trans h).trans (h.trans (knob g σ)).symm

lemma twistComm_nil {g h : Equiv.Perm a} (e : ∀ i, g (h i) = h (g i)) (σ) :
    twistComm g h σ = .refl _ := by
  have r (i) : knob g σ (h i) = h (knob g σ i) := by
    cases σ
    · exact e _
    · symm
      apply (g.eq_symm_apply).mpr
      simp [knob,e]
  refine Equiv.ext fun i => ?_
  rw [twistComm,Equiv.trans_apply,Equiv.trans_apply,←r]
  exact (h.trans _).symm_apply_apply _

variable [Finite a] [Nonempty a] {Y : Geo finiteKit} (d : Fog Y)
  (x : Node Y a) (g h : Equiv.Perm a)

lemma knob_gate (σ) :
    commGate (signGate (regate g) σ) (regate h) = regate (twistComm g h σ) := by
  cases σ <;> rfl

lemma knob_cost (σ) : cost d x (knob g σ) = cost d x g := by
  cases σ
  · rfl
  · exact cost_symm ..

lemma twistComm_cost (σ) :
    cost d x (twistComm g h σ) ≤ 2 * (cost d x g + cost d x h) := by
  refine (cost_trans ..).trans ?_
  rw [cost_symm]
  refine (add_le_add (cost_trans ..) (cost_trans ..)).trans ?_
  rw [knob_cost]
  linarith only

end Comm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {P : Spool B}
  {D A : Bus} {I : Type} [Fintype I] [Nonempty I] (T : Tract P D A I)

/-- Cheap passive pad. -/
abbrev LightPad (P : Spool B) (s : Scale) {a : Type} [Finite a] [Nonempty a]
    (z : Node P.Y a) :=
  P.Fine z (s 1) ∧ P.fee z ≤ s (-2000)

namespace Tract

variable {a : Type} [Finite a] [Nonempty a]

abbrev blow {i} (t : T.Slot) (m : ℕ) (c : (T.band i).Cell) (g : Equiv.Perm (T.Wire × a)) :=
  twistComm ((T.hit i t m c).prodCongr (.refl _)) g

abbrev noise (y : T.Frame) (z : Node P.Y a) (g : Equiv.Perm (T.Wire × a)) (σ i t m) :=
  (T.band i).p.expect fun c =>
    cost (P.window (T.band i) c) (tandem y z) (T.blow t m c g σ)

abbrev bill (y : T.Frame) (z : Node P.Y a) {b : Band B} (i : I) (w : Belt (T.band i) b)
    (g : b.Cell → Equiv.Perm (T.Wire × a)) (σ t m) :=
  P.ticket T.s w (tandem y z)
    (fun j => regate (T.blow t m (w.l j) (g (w.r j)) σ))

variable {T} {w δ : ℝ} {u : ℕ} {y : T.Frame} (h : T.Result w u δ y)
include h

lemma Result.generic {z : Node P.Y a} (p : LightPad P T.s z) (g) {M}
    (m : ∀ σ i, (unif T.Slot).expect (fun t =>
      (unif (Burst u)).expect fun r => T.noise y z g σ i t r) ≤ M) :
    cost (clearFog _) (tandem y z) g ≤
      cost (clearFog _) (tandem T.center z) g + M / δ + T.s (-1) := by
  refine (h.rules.atShot (h.solid.pad p.1 p.2)).generic (regate g) fun σ => ?_
  simp only [Patrol.pad]
  erw [T.patrol_mean]
  refine expect_le _ fun i _ => ?_
  cases σ
  · exact m false i
  · exact m true i

lemma Result.crossed {z : Node P.Y a} (p : LightPad P T.s z)
    {b : Band B} (hot : b.Hot T.s true) (v : ∀ i, Belt (T.band i) b)
    (hv : ∀ i, (v i).Valid T.s ∧ (v i).low = false)
    (g) {M} (m : ∀ σ i t (r : Burst u), T.bill y z i (v i) g σ t r ≤ M) :
    buzz P b (tandem y z) g ≤ buzz P b (tandem T.center z) g + M/δ + T.s (-1) := by
  refine (h.rules.atShot (h.solid.pad p.1 p.2)).crossed hot (fun j => v j.1)
    (fun j => (hv j.1).1) (fun j => (hv j.1).2) (fun i => regate (g i)) fun σ => ?_
  refine expect_le _ fun j _ => ?_
  cases σ
  · exact m false j.1 j.2.1 j.2.2
  · exact m true j.1 j.2.1 j.2.2


omit h [Fintype I] [Nonempty I] in section

lemma noise_zero (z : Node P.Y a) (g : Equiv.Perm (T.Wire × a)) (σ i t m)
    (e : ∀ c j, ((T.hit i t m c).prodCongr (.refl _)) (g j) =
      g (((T.hit i t m c).prodCongr (.refl _)) j)) :
    T.noise y z g σ i t m ≤ 0 := by
  refine expect_le _ fun c _ => ?_
  rw [blow,twistComm_nil (e c),cost_nil]

variable (T)

lemma flip_free (d : Fog P.Y) (t : T.Slot) (q : Node P.Y A) :
    cost d (tandem (T.x.base T.N q) T.x.node) (T.x.flip A t) = 0 := by
  rw [cost,T.x.flip_base,d.self]

abbrev pulse (y : T.Frame) := 4 * sendLow T.x + 2 * dist y T.rival

lemma noise_flip (σ i t m) :
    T.noise y T.x.node (T.x.flip A t) σ i t m ≤ T.pulse y := by
  refine expect_le _ fun c _ => ?_
  refine (cost_pay _ _ _ (tandem T.rival T.x.node)).trans ?_
  rw [dist_pair_l]
  refine add_le_add ((twistComm_cost ..).trans ?_) le_rfl
  rw [cost_pad,rival,T.flip_free,add_zero]
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.x.cost_rival ..) (by norm_num)

/-- Cost cap for a fresh exchange. -/
abbrev swap (y : T.Frame) (δ : ℝ) := T.pulse y / T.N / δ + T.s (-1)

end

lemma Result.swap (p : LightPad P T.s T.x.node) (t : T.Slot) :
    T.x.swapCost y t ≤ T.swap y δ := by
  refine (h.generic p _ (M := T.pulse y / T.N) (fun σ i => ?_)).trans ?_
  · refine (sparseMass (b := T.pulse y) t
      (expect_le _ fun _ _ => T.noise_flip ..)
      (fun j ne => expect_le _ fun _ _ => noise_zero _ _ _ _ _ _ fun _ => T.x.flip_other ne _)
      ).trans ?_
    simp [Slot]
  · rw [center,T.flip_free,zero_add]

omit h [Fintype I] [Nonempty I] in section

variable (T)
abbrev centerBag := Bag.bare A T.p
abbrev inlet : Equiv.Perm (T.Wire × A) :=
  upperWire fun i => (i,0)

lemma inlet_apply (j) : T.inlet j = ((j.1.1+j.2,j.1.2),j.2) := by
  change ((_,_+0),_) = _
  rw [add_zero]
  rfl

lemma cost_inlet (d : Fog P.Y) (y : T.Frame) :
    cost d (tandem y T.p) T.inlet = T.centerBag.give (T.bag y) d (.id _) := by
  change _ = (Bag.pack A (wire Unit) _ _).give _ _ _
  rw [Bag.give_pack_l,cost_shakes]
  exact d.shakes_upper ..

lemma inlet_noise (σ i t m) :
    T.noise y T.p T.inlet σ i t m ≤ 0 := by
  refine noise_zero _ _ _ _ _ _ fun c j => ?_
  rw [inlet_apply,inlet_apply]
  simp [hit,T.x.tap_apply t,add_right_comm]

lemma give_center {C : Bus} (v : Bag P.Y C) (d : Fog P.Y) (f : A →+ C) :
    (T.bag T.center).give v d f = T.centerBag.give v d f :=
  (Bag.give_pack_l (C := T.x.cells T.N) ..).trans (Bag.give_pack_l (C := wire Unit) ..).symm

lemma given_center {C : Bus} (v : Bag P.Y C) (d : Fog P.Y) (f : C →+ A) :
    v.give (T.bag T.center) d f = v.give T.centerBag d f :=
  (Bag.give_pack_r (C := T.x.cells T.N) ..).trans (Bag.give_pack_r (C := wire Unit) ..).symm

end

variable {X : Geo finiteKit} (e : P.Y.Embed X) (r : ℝ)

/-- Fee to send from center to a target. -/
abbrev receive (T : Tract P D A I) (e : P.Y.Embed X) (r : ℝ) {C : Bus} (v : Bag P.Y C) :=
  2 * getHigh (v.embed e) r + 2 * dist (e T.p) (temp X A r)

lemma Result.high (p : LightPad P T.s T.p) :
    getHigh ((T.bag y).embed e) r ≤
      T.receive e r T.centerBag + T.s (-1) + 2 * dist (e T.p) (temp X A r) := by
  refine (high_test _ _ _ T.p).trans (add_le_add ?_ le_rfl)
  rw [← centerBag, ←cost_inlet]
  refine (h.generic p _ (M := 0) (fun _ _ =>
    expect_le _ fun _ _ => expect_le _ fun _ _ => T.inlet_noise ..)).trans ?_
  rw [zero_div,add_zero,cost_inlet,given_center]
  exact add_le_add (high_in ..) le_rfl

end Tract

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
