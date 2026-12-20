module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Panel
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C : W.C.Ob}

namespace Comm
variable (h : W.Comm A B)
include h

theorem meet_meet_of_below (k : W.Below C B) :
    W.meet (W.meet A B) C = W.meet A C := by
  have x := h.meet_right.comm_left k
  have y := h.trans k.comm.symm
  exact ((x.meet_left.trans h.meet_left).meet x.meet_right).antisymm
    ((y.meet_left.meet (y.meet_right.trans k)).meet y.meet_right)

theorem join_join_of_below (k : W.Below B C) :
    W.join (W.join A B) C = W.join A C := by
  have x := h.join_right.comm_right k
  have y := h.trans k.comm
  exact ((y.join_left.join (k.trans y.join_right)).join y.join_right).antisymm
    ((h.join_left.trans x.join_left).join x.join_right)

theorem gap_join_of_below (k : W.Below B C) :
    W.formGap (W.join A B) C = W.formGap A C := by
  rw [(h.join_right.comm_right k).gap_join, h.join_join_of_below k, (h.trans k.comm).gap_join]

theorem gap_meet_of_below (k : W.Below C B) :
    W.formGap (W.meet A B) C = W.formGap A C - W.formGap A B := by
  rw [(h.meet_right.comm_left k).gap_meet, h.meet_meet_of_below k,
    (h.trans k.comm.symm).gap_meet, h.gap_meet]
  ring

end Comm

namespace Place

variable {v : W.Place} {X Y : W.G.Cut} {l u l' u' : ℝ}

namespace Dom

variable (x : v.Dom A X)
include x

private noncomputable def fee (v : W.Place) (l u : ℝ) (A B : W.C.Ob) (X : W.G.Cut) :=
  v.weight * u * len X - W.formGap (v.panel l u A X) B

private theorem fee_meet (b : v.Bound l u A B) :
    fee v l u A B X = v.weight * l * len X +
      (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [fee, ((x.hi_panel b.le).comm_left b.hi).gap_meet,
    x.d_panel b.le]
  ring

private theorem fee_lower (b : v.Bound l u A B) (p : l' ≤ l) :
    fee v l' u A B X = fee v l u A B X := by
  rw [fee, fee, ← x.panel_join p b.le, (x.comm_panel_shift (p.trans b.le) l).gap_join_of_below b.lo]

private theorem fee_upper (b : v.Bound l u A B) (p : u ≤ u') :
    fee v l u' A B X = fee v l u A B X := by
  rw [x.fee_meet (b.widen le_rfl p), x.fee_meet b, ← x.panel_meet b.le p,
    (x.comm_panel_shift (b.le.trans p) u).meet_meet_of_below b.hi]

private theorem fee_widen (b : v.Bound l u A B) (p : l' ≤ l) (q : u ≤ u') :
    fee v l' u' A B X = fee v l u A B X :=
  (x.fee_upper (b.widen p le_rfl) q).trans (x.fee_lower b p)

private theorem fee_indep (b : v.Bound l u A B) (b' : v.Bound l' u' A B) :
    fee v l u A B X = fee v l' u' A B X :=
  (x.fee_widen b (min_le_left ..) (le_max_left ..)).symm.trans
    (x.fee_widen b' (min_le_right ..) (le_max_right ..))

private theorem fee_formula (b : v.Bound l u A B) :
    fee v l u A B X / v.weight = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight := by
  rw [fee, ← (x.bound_panel b.le).gap_latticeCut b, x.latticeCut_panel b.le,
    Charge.gap, x.charge_winSpec b.le]
  have := v.pos
  field_simp
  ring

theorem J_eq (b : v.Bound l u A B) :
    v.J A B X = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight :=
  Classical.epsilon_spec (show ∃ r : ℝ, ∀ ⦃l u⦄, v.Bound l u A B →
      r = l * len X +
        W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight from
    ⟨fee v l u A B X / v.weight, fun _ _ b' => by
        rw [x.fee_indep b b', x.fee_formula b']⟩) b

private theorem weight_J (b : v.Bound l u A B) :
    v.weight * v.J A B X = fee v l u A B X := by
  rw [x.J_eq b, ← x.fee_formula b, mul_div_cancel₀ _ v.pos.ne']

theorem J_gap (b : v.Bound l u A B) :
    v.weight * v.J A B X = v.weight * u * len X - W.formGap (v.panel l u A X) B :=
  x.weight_J b

theorem J_meet (b : v.Bound l u A B) :
    v.weight * v.J A B X =
      v.weight * l * len X + (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) :=
  (x.weight_J b).trans (x.fee_meet b)

theorem J_self : v.J A A X = 0 := by
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (v.bound_refl x.bundle), x.panel_point, shift_zero, x.bundle.formGap_self]
  ring

theorem J_shift_right (b : v.Lat A B) (t) :
    v.J A (v.shift t B) X = v.J A B X + t * len X := by
  obtain ⟨l,u,b⟩ := b
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (b.shift_right t), ← v.shift_panel,
    v.formGap_shift t ((x.hi_panel b.le).comm_left b.hi),
    mul_add _ (v.J ..), x.J_gap b]
  ring

theorem J_shift (t) : v.J A (v.shift t A) X = t * len X := by
  rw [x.J_shift_right (v.lat_refl x.bundle), x.J_self, zero_add]

theorem J_gap_le (b : v.Lat A B) (c : v.Lat A C) :
    v.weight * (v.J A B X - v.J A C X) ≤ W.formGap B C := by
  obtain ⟨l,u,b,c⟩ := b.common c
  rw [mul_sub, x.J_gap b, x.J_gap c]
  linarith only [((x.hi_panel b.le).comm_left b.hi).gap_triangle (b.hi.comm_left c.hi)]

theorem J_mono (b : v.Lat A B) (c : v.Lat A C) (h : W.Below B C) :
    v.J A B X ≤ v.J A C X := by
  have k := x.J_gap_le b c
  rwa [h.formGap, ← mul_zero v.weight, mul_le_mul_iff_right₀ v.pos, sub_nonpos] at k

theorem J_between (b : v.Bound l u A B) :
    l * len X ≤ v.J A B X ∧ v.J A B X ≤ u * len X := by
  rw [← x.J_shift, ← x.J_shift]
  exact ⟨x.J_mono (v.lat_shift x.bundle l) b.lat b.lo,
    x.J_mono b.lat (v.lat_shift x.bundle u) b.hi⟩

theorem J_sub_le (y : v.Dom A Y) (b : v.Bound l u A B) :
    v.J A B X - v.J A B Y ≤ u * gap X Y - l * gap Y X := by
  apply (mul_le_mul_iff_right₀ v.pos).mp
  rw [mul_sub, x.J_gap b, y.J_gap b]
  have e : len X = gap X Y - gap Y X + len Y := by
    rw [gap, gap, inf_comm]; ring
  rw [e]
  have c := (y.hi_panel b.le).comm_left (x.hi_panel b.le)
  linarith only [c.gap_triangle ((x.hi_panel b.le).comm_left b.hi), y.gap_panel_le b.le x]

theorem J_inc (y : v.Dom A Y) (b : v.Bound l u A B) (le : X ≤ Y) :
    l * (len Y - len X) ≤ v.J A B Y - v.J A B X ∧
    v.J A B Y - v.J A B X ≤ u * (len Y - len X) := by
  have e : gap X Y = 0 := by rw [gap, inf_of_le_left le, sub_self]
  have f : gap Y X = len Y - len X := by rw [gap, inf_of_le_right le]
  have h := x.J_sub_le y b
  have k := y.J_sub_le x b
  rw [e, f] at h k
  constructor <;> linarith only [h, k]

/-! ## Change of lattice -/

theorem lat (b : v.Lat A B) : v.Dom B X := b.comm.dom_iff.mp x

variable {s t : ℝ}

/-- Change-of-lattice law for specialization:
restrict by intersection, then pass to quotient.
For inclusion, first use the arrow rule at equal widths from the
same upper endpoints. For equality, compare degrees via `J`. -/
theorem panel_change (b : v.Lat A B) (p : l ≤ u) (q : s ≤ t)
    (lo : W.Below (v.shift l A) (v.shift s B))
    (hi : W.Below (v.shift t B) (v.shift u A)) :
    v.panel s t B X =
      W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B) := by
  have y := x.lat b
  have st := v.shift_mono q y.bundle
  have bs : v.Bound l u A (v.shift s B) := ⟨p, x.bundle, lo, st.trans hi⟩
  have bt : v.Bound l u A (v.shift t B) := ⟨p, x.bundle, lo.trans st, hi⟩
  have c := (x.hi_panel p).comm_left hi
  have d := c.meet_right.comm_left st
  have le : W.Below (v.panel s t B X)
      (W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B)) := by
    have e : t - (u-l) ≤ t := sub_le_self t (sub_nonneg.mpr p)
    have k := (y.below_panel_eq_width e (sub_sub_cancel _ _).symm x hi le_rfl).meet
      (y.hi_panel e)
    rcases le_total s (t-(u-l)) with h | h
    · exact ((y.panel_lower h e).trans k).trans d.join_left
    · rw [← y.panel_join h q]
      exact (k.trans d.join_left).join d.join_right
  apply le.eq_of_d
  rw [d.d_join, d.gap_meet, c.meet_meet_of_below st, y.d_panel q]
  have e := x.J_meet bs
  have f := x.J_meet bt
  rw [x.J_shift_right b] at e f
  linarith only [e, f]

theorem J_cocycle (b : v.Lat A B) (c : v.Lat B C) :
    v.J A C X = v.J A B X + v.J B C X := by
  obtain ⟨s,t,c⟩ := c
  obtain ⟨l,u,bs,bt⟩ := (b.shift_right s).common (b.shift_right t)
  have ac : v.Bound l u A C :=
    ⟨bs.le, x.bundle, bs.lo.trans c.lo, c.hi.trans bt.hi⟩
  have e := (x.hi_panel bt.le).comm_left bt.hi
  have d := e.meet_right.comm_left (c.lo.trans c.hi)
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap ac, mul_add, (x.lat b).J_gap c,
      x.panel_change b bs.le c.le bs.lo bt.hi,
      d.gap_join_of_below c.lo, e.gap_meet_of_below c.hi]
  have eq := x.J_gap bt
  rw [x.J_shift_right b] at eq
  linarith only [eq]

theorem J_symm (b : v.Lat A B) : v.J B A X = -v.J A B X :=
  eq_neg_of_add_eq_zero_right ((x.J_cocycle b b.symm).symm.trans x.J_self)

end Dom
end Place

namespace Reg
variable {v : W.Place} {X : W.G.Cut} {l u : ℝ} (x : W.Reg A X)
include x

theorem deg_lat (b : v.Lat A B) : W.deg B X = W.deg A X + v.weight * v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have y := x.shift v u
  have e : W.sat B X =
      (W.incl B (v.shift u A)).comap (W.sat (v.shift u A) X) := by
    rw [← y.sat_comap (W.incl_bundle_on ..), b.hi.eta_incl,
        comap_id, b.hi.eta, inf_of_le_left y.le]
  rwₒ [(x.dom v).J_gap b,
    ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, x.winSpec_eq_proj v b.le,
    W.charge.gap_map, b.comap_latticeCut, Charge.gap, charge_sat,
    v.deg_shift u x, inf_comm,
    ← W.charge.comap_mono_arr b.hi.mono_incl, ← e, charge_sat]
  ring

theorem deg_bound (b : v.Bound l u A B) :
    W.deg B X - W.deg A X =
      v.weight * l * len X +
        (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [x.deg_lat b.lat, add_sub_cancel_left, (x.dom v).J_meet b]

theorem deg_modif {h} {U} (p : 0 ≤ h) (u : U ≤ (v.red h A).full) :
    W.deg (v.modif h A U) X =
      W.deg A X - W.charge.gap (v.spec h A X) U := by
  have b := v.bound_modif p x.bundle U
  rw [x.deg_lat b.lat, (x.dom v).J_gap b, ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, v.winSpec_neg_zero, v.latticeCut_neg_zero,
    v.modifCut_modif p x.bundle u]
  ring

end Reg

namespace Place.Lat

variable {v : W.Place} (b : v.Lat A B)
include b

theorem J_bot : v.J A B ⊥ = 0 := by
  have e := b.left.reg_bot.deg_lat b
  rw [b.left.deg_bot, b.right.deg_bot, zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left v.pos.ne'

theorem J_full : v.J A B (W.η.ob A).full = v.val A B := by
  unfold val
  rw [eq_div_iff v.pos.ne', mul_comm]
  have e := b.left.reg_full.deg_lat b
  rw [deg_full, b.comm.eta, deg_full, ← b.comm.eta] at e
  exact (eq_sub_iff_add_eq').mpr e.symm

end Place.Lat

namespace Map
variable {V : Coh} [V.Strict] {F : W.Map V} {v : W.Place} {w : V.Place} {X : W.G.Cut}

theorem Places.panel_reg (p : F.Places v w) (x : W.Reg A X) {l u} (e : l ≤ u) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  rw [p.latticeOf ((x.dom v).winSpec_le e), p.winSpec_reg e x]

theorem Places.J_reg (p : F.Places v w) (x : W.Reg A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  have e := (F.reg x).deg_lat (p.lat b)
  rw [F.deg x, F.deg (b.comm.reg_iff.mp x), p.weight, x.deg_lat b] at e
  exact mul_left_cancel₀ v.pos.ne' (add_left_cancel e.symm)

theorem SpecPlaces.J (p : F.SpecPlaces v w) (x : W.Host A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have d := p.left.dom x
  apply mul_left_cancel₀ w.pos.ne'
  rw [(p.dom d).J_gap (p.bound b), p.weight, d.J_gap b, F.len_cut x.le, ← p.panel b.le x,
      F.formGap ((d.hi_panel b.le).comm_left b.hi)]

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
