module
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.CAT0ParallelSet

public import OAI.NumberTheory.Langlands.BlochKato.Ramp
public import OAI.NumberTheory.Langlands.BlochKato.Kiln
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore
import OAI.NumberTheory.Langlands.Mark.Carries

/-!
# Mask driver

Warming the hidden quotient erases a carried bare heater even
when trimmed (asymptotic grading).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter _root_.Topology Section Mark ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A U V : Lab finiteKit}
  {Y Z : ALab finiteKit}

/-- Gate over the hidden label. -/
structure Driver (U V : Lab finiteKit) where
  gate : Gate (U.prod V) (U.prod V)
  over (a) : (gate a).1 = a.1

/-- Carrier circuit (by pullback). -/
def Driver.run (e : Driver U V) (p : Place (U.prod V)) : Circuit :=
  p.gate e.gate.toEquiv.symm

theorem wireApart {X Y : Type*} [SMul Sym X] [SMul Sym Y]
    {x : X} {y : Y} {A B : Type} {p : Place A} {q : Place B}
    (d : Disjoint p.wires q.wires) (hx : Supports p.wires x) (hy : Supports q.wires y) :
    Apart x y :=
  ⟨_, _, Local.of_finite p.finite, Local.of_finite q.finite, hx, hy, d⟩

namespace Cart

def motor (C : Cart F) (p : Place U) (a : ℝ) : Score2 C.Ext :=
  C.temp p (Tone.full _ a)

/-- Asymptotic erasure at a warm grading. -/
structure Yaws (C : Cart F) (p : Place U) (x y : Score2 C.Ext) : Prop where
  parallel : ConeParallel (C.motor p 1) (C.motor p (-1)) y
  warm : Tendsto (fun t => dist (x + (C.motor p 1).scale t) (y + (C.motor p 1).scale t))
    atTop (𝓝 0)

namespace Valid

variable {C : Cart F} [StabilizeAPI] (h : C.Valid)
include h

lemma motor_supp (p : Place U) (a) : Supports p.wires (C.motor p a) := h.temp_supports p _

lemma motor_line (p : Place U) (a) : C.motor p a = (C.heat.line p.wires a).val := by
  rw [motor, temp, Tone.state_full, h.stabHeat.anchor]
  rfl

lemma motor_left (p : Place U) (q : Place V) (d) (a) :
    C.motor p a = C.temp (p.prod q d) (heater U V a) := by
  rw [heater, h.temp_product p q _ (Tone.good_full _ _) Tone.good_zero,
    h.temp_zero, motor]
  simp

lemma motor_right (p : Place U) (q : Place V) (d) (a) :
    C.motor q a = C.temp (p.prod q d) ((0:Tone U).product (Tone.full V a)) := by
  rw [h.temp_product p q _ Tone.good_zero (Tone.good_full _ _), h.temp_zero, motor]
  simp

lemma run_temp (p : Place (U.prod V)) (e : Driver U V)
    {t : Tone (U.prod V)} (ht : t.Good) :
    e.run p • C.temp p t = C.temp p (t.pull e.gate) := by
  rw [h.temp_pull _ e.gate ht, ← h.temp_sends (p.sends_gate e.gate.toEquiv) t,
    Driver.run, ← mul_smul, ← map_mul]
  rw [show e.gate.toEquiv.symm * e.gate.toEquiv = 1 from inv_mul_cancel _, map_one, one_smul]

lemma run_zero (e : Driver U V) (p : Place U) (q : Place V) (d) :
    e.run (p.prod q d) • C.motor p 1 = C.motor p 1 := by
  rw [h.motor_left p q d, h.run_temp _ _ (heater_good 1),
     temp, temp, Tone.state_pull _ _ (heater_good 1), heater_state]
  have ie a : (e.gate.symm a).1 = a.1 := by simpa using (e.over (e.gate.symm a)).symm
  rw [← anchor_zero _ V, push_anchor_control _ _ ie zero_le_one]

lemma run_one (e : Driver U V) (p : Place U) (q : Place V) (d) :
    e.run (p.prod q d) • (C.motor p 1 + C.motor q 1) = C.motor p 1 + C.motor q 1 := by
  have u := Tone.good_full U 1
  have v := Tone.good_full V 1
  rw [motor, motor, ← h.temp_product p q d u v, h.run_temp _ _ (u.product v), temp, temp,
    Tone.state_pull _ _ (u.product v), Tone.state_product _ u v, Tone.state_full,
    Tone.state_full, ← anchor_prod, push_anchor]

lemma run_supports (e : Driver U V) (p : Place U) (q : Place V) (d)
    {y} (r : Ramp.Reads (C.motor q 1) y) :
    Supports (p.prod q d).wires (e.run (p.prod q d) • y) := by
  apply (r.smul _).supp
  rw [h.motor_right p q d, h.run_temp _ _ (Tone.good_zero.product (Tone.good_full _ _))]
  exact h.temp_supports (U:=U.prod V) (p.prod q d) _

variable [Fam.SweepAPI]

lemma motor_parallel (p : Place U) (q : Place V)
    (d : Disjoint p.wires q.wires) {x : Score2 C.Ext} (hx : Supports q.wires x) :
    ConeParallel (C.motor p 1) (C.motor p (-1)) x := by
  have z a : pairing x (C.motor p a) = 0 := by
    rw [Score2.pairing_eq, h.bare.pair2_eq (wireApart d.symm hx (h.motor_supp p a)),
      motor, mean_temp, mul_zero]
  exact ⟨h.temp_full_poles _, by rw [z, z, add_zero]⟩

lemma wipe_lane (p : Place U) (q : Place V) (d)
    (e : Driver U V) {y} (r : Ramp.Reads (C.motor q 1) y)
    (a : Place A) (da : Disjoint a.wires (p.prod q d).wires)
    {x : Score2 C.Ext} (hx : Supports a.wires x) :
    C.Yaws p (x + e.run (p.prod q d) • y) (x + y) := by
  have jp : p.wires ⊆ (p.prod q d).wires := Set.subset_union_left
  have jq : q.wires ⊆ (p.prod q d).wires := Set.subset_union_right
  have hy := r.supp (h.motor_supp q 1)
  constructor
  · rw [← Score2.coneAdd_eq]
    exact (h.motor_parallel p a (da.mono_right jp).symm hx).add (h.motor_parallel p q d hy)
  have w := Ramp.wipe (e.run (p.prod q d)) h.bare (wireApart d (h.motor_supp p 1)
    (h.motor_supp q 1)) (h.run_zero e p q d) (h.run_one e p q d) r
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) w
  let z := (C.motor p 1).scale t
  have hz : Supports (p.prod q d).wires z :=
    ((h.motor_supp p 1).map (fun x => x.scale t) (fun g => (Ramp.carry_scale g _ _).symm)).mono jp
  rw [h.bare.assoc (wireApart da hx ((h.run_supports e p q d r).prod hz)),
      h.bare.assoc (wireApart da hx ((hy.mono jq).prod hz))]
  simp only [← Score2.coneAdd_eq]
  apply (dist_coneAdd_le ..).trans
  rw [dist_self, zero_add, coneAdd_comm _ z, coneAdd_comm y z]

end Valid
end Cart

namespace Cart.Kiln

variable [Fam.SweepAPI] [StabilizeAPI] {C : Cart F} {m : F.Glint} {S : C.Site m.R}
    (k : Kiln m S)
include k

lemma j_right (p : Place U) (q : Place V) (d) (x : State S.H U) (y : State S.H V)
    {u : Tone V} (hu : u.Good) :
    m.R.J (C.hom.mapScore2 (C.temp q u))
      (S.hall (p.prod q d) (x ⊗ₑ y)) = S.J (u.state C.X) y := by
  have i := k.cart.temp_product p q d Tone.good_zero hu
  rw [k.cart.temp_zero] at i
  simp only [zero_add] at i
  rw [← i, k.interaction, Tone.state_product _ Tone.good_zero hu,
    Tone.state_zero, ← k.law.push_both (.swap U V), push_swap, push_swap, k.law.passive_right]

lemma j_motor (p : Place U) (q : Place V) (d) (x : State S.H U) (y : State S.H V) (r) :
    m.R.J (C.hom.mapScore2 (C.motor q r))
      (S.hall (p.prod q d) (x ⊗ₑ y)) = r * lon y := by
  rw [motor, k.j_right _ _ _ _ _ (Tone.good_full _ _), Tone.state_full,
    anchor, k.law.warm_left, k.law.zero_left, zero_add]

lemma motor_still (p : Place U) (q : Place V) (d) (x : State S.H U) (y : State S.H V) :
    let z := S.hall (p.prod q d) (x ⊗ₑ y)
    C.Warms m (C.motor q 1) (C.motor q (-1)) z z :=
  ⟨by simp [Gloss, k.j_motor], by simp⟩

end Cart.Kiln

namespace Cart

variable [F.Sound] [Fam.OrdinaryAPI] [Scope.SunAPI] {C : Cart F}

lemma Yaws.image {p : Place U} {x y : Score2 C.Ext} (u : C.Yaws p x y)
    (m : F.Glint) (iso : Isometry (C.image m)) :
    C.Warms m (C.motor p 1) (C.motor p (-1)) (C.image m x) (C.image m y) := by
  have z : C.image m 0 = 0 := by
    have e : C.hom.mapScore2 0 = 0 := by apply Score2.toScore_injective; simp
    rw [Cart.image, e, m.valid.sf.sun_zero]
  have e (a) : C.tip m a = titsMap (C.image m) (radialEnd a) := by
    apply Tits.unique (C.image m 0)
    intro t ht
    have sc : C.hom.mapScore2 (dilate t a) = dilate t (C.hom.mapScore2 a) := by
      rw [Score2.dilate_eq, Score2.dilate_eq]
      exact Score2.toScore_injective (C.hom.mapScore_scale a t)
    rw [titsMap_ray iso, z, radialEnd_ray_zero, tip, m.valid.sf.dir_ray, Cart.image, sc]
  constructor
  · have b (a) :
        m.R.J (C.hom.mapScore2 a) (C.image m y) = pairing y a := by
      rw [m.valid.sf.J_eq, ← z, ← tip, e, titsMap_busemann iso,
        radialEnd_busemann_zero, neg_neg]
    rw [Gloss, b, b, u.parallel.eq]
  · simp_rw [e, titsMap_ray iso, radialEnd_ray, iso.dist_eq, Score2.coneAdd_eq, Score2.dilate_eq]
    exact u.warm

end Cart
end OAI.NumberTheory.Langlands.BlochKato
