module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Visibility
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import Mathlib.Tactic.Linarith

/-!
# Straight trace

A straight family intersects a vertical slot with exact scaled rank
(in slot orientation).
We use promotion under the slot cut and under an auxiliary complementary
slot cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}

variable {V : Viewer A F} {i : Bool} {J : Set F} {q : Chart G ι}
  {x : Cut S} {X : MP G ι}

private theorem ell_toReal {P : Post G ι} {t : F} (ht : t ≤ F.scalar 0) (dt : Apart P t) :
    (F.ell P.w t ⊥).toReal = (P.box A).hi.gap (V.eval P t) := by
  rw [V.ell dt (d_bot P.supported) ht bot_le, V.eval_bot,
    ENNReal.toReal_ofReal (Cut.gap_nonneg ..)]

namespace Room

open Langlands

variable (r : Room A i q)

theorem seen_has (hx : Seen V J r.P x) : r.I.Has x :=
  r.box ▸ hx.has

local notation "slot" => r.P.slot A (!i)

private theorem size_slot (hX : X.mass ≤ 1) :
    r.I.size (slot X) = X.mass * r.I.rk := by
  rw [← r.box, Post.size_slot r.P r.seams, r.P.rk_box r.seams, r.width,
    Bool.not_not, wp_not, wp_self, vol_wp,
    max_eq_left zero_le_one, min_eq_right hX, mul_one]

theorem has_slot (X) : r.I.Has (slot X) :=
  r.box ▸ r.P.has_slot r.seams (!i) X

theorem meet_slot {Y : MP G ι} (s : (X ⊔ Y).mass ≤ 1)
    (d : (X ⊔ Y).mass = X.mass + Y.mass) :
    slot X ⊓ slot Y = r.I.lo := by
  have e := r.I.size_sup_add_size_inf (slot X) (slot Y)
  rw [← Post.slot_sup _ r.seams, r.size_slot s,
    r.size_slot ((MP.mass_le_mass le_sup_left).trans s),
    r.size_slot ((MP.mass_le_mass le_sup_right).trans s), d, add_mul] at e
  apply ((r.has_slot X).inf (r.has_slot Y)).size_eq_zero.mp
  linarith only [e]

private theorem trace_lower (H : Straight V i J)
    (hx : Seen V J r.P x) (hX : X.mass ≤ 1) :
    r.I.size x * X.mass ≤ r.I.size (x ⊓ slot X) := by
  have hx' := r.seen_has hx
  suffices (1 - X.mass) * (r.I.hi.gap x) ≤ r.I.hi.gap (x ⊔ slot X) by
    rw [Ivl.gap_hi_eq hx', Ivl.gap_hi_eq (hx'.sup (r.has_slot X))] at this
    have e := r.I.size_sup_add_size_inf x (slot X)
    rw [r.size_slot hX] at e
    linarith only [e, this]
  let f : Bool → MP G ι := Pi.single (!i) X
  have w : (r.P.cut f).w = wp i r.H.width (1 - X.mass) := by
    rw [Post.w_cut, r.width]
    apply width_ext i <;> simp [weight, f]
  obtain ⟨t, ht, dt, rfl⟩ := hx
  have ht' := H.int ht
  have d' : Apart (r.P.cut f) t := (r.P.cut_apart f).mpr dt
  have e : (1 - X.mass) * ((r.P.box A).hi.gap (V.eval r.P t)) =
      ((r.P.cut f).box A).hi.gap (V.eval (r.P.cut f) t) := by
    rw [← ell_toReal ht' dt, ← ell_toReal ht' d', r.width, w]
    rw [H.mul ht _ (1 - X.mass), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hX)]
  rw [← r.box, e]
  apply Cut.gap_anti_right
  apply sup_le (V.promote dt f)
  rw [← r.P.kernel_single r.seams]
  exact (V.has ..).1

/-- A vertically straight lattice has exact scaled trace on vertical slots. -/
theorem traces [Infinite ι] [T2Space G] (H : Straight V i J)
    (hx : Seen V J r.P x) (hX : X.mass ≤ 1) :
    Traces r.I (slot X) X.mass x := by
  apply le_antisymm _ (trace_lower r H hx hX)
  obtain ⟨u, a, -⟩ := MP.allot (G := G) Set.infinite_univ (fun _ : Unit => X.support)
    (fun _ => 1 - X.mass) (fun _ => sub_nonneg.mpr hX)
  let Y := u ()
  have wy : Y.mass = 1 - X.mass := (a ()).1
  have d : (X ⊔ Y).mass = X.mass + Y.mass := MP.mass_sup_epochs (a ()).2.2.2.symm
  have g := r.meet_slot (by rw [d, wy, add_sub_cancel]) d
  have sum : r.I.size (x ⊓ slot X) + r.I.size (x ⊓ slot Y) ≤ r.I.size x := by
    rw [← r.I.size_sup_add_size_inf, inf_inf_inf_comm, inf_idem, g,
      inf_of_le_right (r.seen_has hx).1, Ivl.size_lo, add_zero]
    exact r.I.size_mono (sup_le inf_le_left inf_le_left)
  have y1 : Y.mass ≤ 1 := by
    rw [wy]
    exact sub_le_self _ (MP.mass_nonneg _)
  have lo := trace_lower r H hx y1
  rw [wy] at lo
  linarith only [sum, lo]

theorem strip [Infinite ι] [T2Space G] (H : Straight V i J)
    (hx : Seen V J r.P x) {y} (hy : Seen V J r.P y)
    {Y : MP G ι} (s : (X ⊔ Y).mass ≤ 1)
    (d : (X ⊔ Y).mass = X.mass + Y.mass) :
    (x ⊓ slot X).gap (y ⊔ slot Y) = x.gap y * X.mass := by
  have hX : X.mass ≤ 1 := (MP.mass_le_mass le_sup_left).trans s
  have hY : Y.mass ≤ 1 := (MP.mass_le_mass le_sup_right).trans s
  refine (r.traces H hy hX).gap_strip (r.traces H hy hY) ?_ (r.meet_slot s d)
    (r.seen_has hy).1 (r.traces H hx hX) (r.traces H (Seen.inf H hx hy) hX)
  rw [← d, ← r.P.slot_sup r.seams]
  exact r.traces H hy s

theorem distribute [Infinite ι] [T2Space G] (H : Straight V i J)
    (hx : Seen V J r.P x) {y} (hy : Seen V J r.P y) (hX : X.mass ≤ 1) :
    (x ⊓ y) ⊔ slot X = (x ⊔ slot X) ⊓ (y ⊔ slot X) :=
  (r.traces H hx hX).sup_inf_distrib (r.traces H hy hX)
    (r.traces H (Seen.sup H hx hy) hX) (r.traces H (Seen.inf H hx hy) hX)

end Room

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
