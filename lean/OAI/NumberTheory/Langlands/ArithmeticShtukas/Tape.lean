module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.StampDD
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Shingles

/-!
# Jacket to jacket by courier

Annual identities used for forwarding notes through repaints.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open PIT Icarus
open scoped Ac

namespace Icarus
open Supply Carrier

/-- Send the prescribed endomorphism to the second slot. -/
abbrev emboss {K N : Ac.{0}} [Tensor K] [Tensor N] (F : TFun K N)
    (X Y Z : K) (d : Mor (F Z) (F Z)) :
    Mor (F (bip X (Y ⊗ₒ Z))) (F (Y ⊗ₒ Z)) :=
  F.map bip.snd ≫ₐ (F.mul Y Z).inv ≫ₐ (F Y ◁ₐ d) ≫ₐ (F.mul Y Z).hom

abbrev stampMark {N : Ac.{0}} [Tensor N] {R : Graded N Grade}
    (c : Coat R) (g : Grade) : Mor (c.B.v g) (c.B.v g) :=
  (c.blazon g).proj - (c.signet g).proj

namespace Leg

variable {N C : Ac} {B A V : N} (g : Leg B A V)

private abbrev stripe := g.stop ≫ₐ g.σ

private lemma stripe_map (F : AF N C) : (g.map F).stripe = F.map g.stripe := by
  rw [stripe, ← map_stop, stripe, F.map_seq]
  rfl

private lemma stripe_pre {B'} (e : IsoA B' B) :
    (g.pre e).stripe = e.hom ≫ₐ g.stripe ≫ₐ e.inv := by
  rw [stripe, pre_stop, Mor.seq_assoc, stripe, Mor.seq_assoc g.stop]

end Leg

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {a : S.Record} {T : Tray} (j : x.Jacket a T)

private lemma stripe_mark (g) :
    ((hang j).leg g).stripe = stampMark j.coat g := by
  erw [Leg.stripe, Leg.stop, hang.π_eq, hang.σ_eq, Mor.seq_sub, Mor.sub_seq,
    Mor.seq_aid, ← Mor.seq_assoc _ ((hang j).leg g).ρ, Mor.seq_assoc _ ((hang j).leg g).i]
  rfl

lemma shingle_mark (u w : Bead K) :
    (hang j).shingle u w = x.B.F.map (emboss x.wire u.aux w.aux
      ((sky E T).v (gain u w)) (stampMark j.coat (gain u w))) := by
  rw [shingle, tile, Carrier.stop, Mor.seq_assoc]
  have h : ((hang j).slot w.aux (gain u w)).stripe =
      (x.wire.mul ..).inv ≫ₐ (x.wire w.aux ◁ₐ stampMark j.coat (gain u w)) ≫ₐ
        (x.wire.mul ..).hom := by
    erw [slot, Leg.stripe_pre, Leg.stripe_map, stripe_mark]
    rfl
  unfold Leg.stripe at h
  erw [h]
  rfl

/-- Carrier rep suffices to verify hood. -/
lemma hood_of_rep {u w : Bead K} (m : ParcelNote x a T u w)
    (h : j.coat.Rep m.num m.numLift) : (hang j).Hood m.num m.bud := by
  rw [hood_rep, m.move_car j]
  exact h

end Icarus

namespace Yard.Courier

variable [Wires.ExtensionKit.{0,0}] (q : Courier)

lemma F_mark (g) : q.F.map (stampMark q.left g) = stampMark q.right g :=
  (q.F.map_sub ..).trans (congrArg₂ (· - ·) (q.pigment_proj g) (q.gear_proj g))

lemma emboss_mark (X Y : q.K.op) (g) :
    q.send (q.through.map
      (emboss q.spine X Y (q.ambient.v g) (stampMark q.left g))) =
    q.through'.map
      (emboss q.spine' X Y (q.ambient.v g) (stampMark q.right g)) := by
  erw [Passage.send_map, emboss, q.F.map_seq, q.F_spine, q.F.map_seq,
    q.F_spine_mul_inv, q.F.map_seq, q.F_spine_mul, q.F_wl, q.F_mark]
  rfl

variable {g h : Grade} {X Y Z : q.K.op}

abbrev plane (X Y : q.K.op) := q.D.B.Arr (q.spine X) (q.spine Y)

lemma fuse (f : q.plane X Y) (g : q.plane X Z) :
    q.send (f ≫ₐ q.through.map (q.spine.map (bip.inl (Y := Z))) +
        g ≫ₐ q.through.map (q.spine.map bip.inr)) =
      q.send f ≫ₐ q.through'.map (q.spine'.map bip.inl) +
        q.send g ≫ₐ q.through'.map (q.spine'.map bip.inr) := by
  erw [q.send_add, q.send_seq, q.send_seq, q.send_map, q.send_map, q.F_spine, q.F_spine]
  rfl

lemma raft (f : q.plane X (Y ⊗ₒ q.ambient.v g)) :
    q.baseCar (.mk (f ≫ₐ q.through.map (q.spine.mul ..).inv) :
      q.BC g (q.spine X) (q.spine Y)) =
      .mk (q.send f ≫ₐ q.through'.map (q.spine'.mul ..).inv) := by
  apply Car.ext
  change q.send (f ≫ₐ _) = q.send f ≫ₐ _
  erw [q.send_seq, q.send_map, q.F_spine_mul_inv]
  rfl

variable {a b : Grade}

lemma car_rg {X Y : q.N} (f : q.C g X Y) (e : g = h) :
    q.car (f.regrade e) = (q.car f).regrade e := by subst h; rfl

lemma car_nail {X Y : q.N} (f : q.D.B.Arr X Y) (e : 0 = g) :
    q.car ((Car.pure _ _ f).regrade e) = (Car.pure _ _ (q.send f)).regrade e := by
  rw [car_rg, car_pure]

private lemma unitInv : q.F.map q.spine.unit.inv = q.spine'.unit.inv :=
  congrArg IsoA.inv (show q.F.iso q.spine.unit = q.spine'.unit from
    IsoA.ext q.F_spine_unit)

lemma car_thread (f : q.C g (q.spine (tUnit _)) (q.spine (tUnit _)))
    (e : 0 = a) (d : 0 = b) (e' : a + g = g) (d' : g + b = g) :
    q.car (((Car.pure _ _ (q.through.map q.spine.unit.hom)).regrade e).thenTo
      (f.thenTo ((Car.pure _ _ (q.through.map q.spine.unit.inv)).regrade d) d') e') =
    ((Car.pure _ _ (q.through'.map q.spine'.unit.hom)).regrade e).thenTo
      ((q.car f).thenTo ((Car.pure _ _ (q.through'.map q.spine'.unit.inv)).regrade d) d') e' := by
  erw [car_thenTo, car_thenTo, car_nail, car_nail, q.send_map, q.send_map,
    q.F_spine_unit, q.unitInv]
  rfl

end Yard.Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas
