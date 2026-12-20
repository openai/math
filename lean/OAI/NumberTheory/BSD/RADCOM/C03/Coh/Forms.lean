module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Codomain

/-!
# Lattice of forms

In the strict category, forms are simply bundles, and their order
is `W.Below`. Commensurability (`W.Comm`) is rationality of the
generic identity, or equivalently existence of a common subform.

Meets and joins exist for commensurable forms, as domain and codomain
of the identity between them. Degree is a strictly increasing valuation
on each lattice component, inducing metric `W.formDist`.

We work unpacked throughout.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r,Coh.r,h.eta]

theorem formDist_comm (W : Coh) (A B) : W.formDist A B = W.formDist B A :=
  add_comm _ _

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := a.below.comm

@[simp] theorem comm_self : W.Comm A A ↔ W.Bundle A := ⟨fun h => h.left, Bundle.comm⟩

private theorem inv_id {S : Sheet} [S.Ab] (Z : S.Ob) : Z.id.inv = Z.id :=
  Z.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)

namespace Comm

variable (h : W.Comm A B)
include h

theorem symm : W.Comm B A := by
  have k := h.inv (by wt)
  rw [inv_id, h.eta] at k
  exact ⟨k⟩

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_nonneg : 0 ≤ W.formGap A B := h.pole_nonneg

theorem gap_le_iff : W.formGap A B ≤ 0 ↔ W.Below A B :=
  h.pole_le_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_zero_iff : W.formGap A B = 0 ↔ W.Below A B :=
  h.pole_zero_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

theorem gap_symm :
    W.formGap B A = W.formGap A B + (W.d B - W.d A) := by
  rw [formGap, formGap, ← h.pole_inv (by wt), inv_id, h.eta]

theorem d_le_gap : W.d A - W.d B ≤ W.formGap A B := by
  linarith [h.gap_symm, h.symm.gap_nonneg]

theorem dist_nonneg : 0 ≤ W.formDist A B :=
  add_nonneg h.gap_nonneg h.symm.gap_nonneg

theorem gap_le_dist : W.formGap A B ≤ W.formDist A B :=
  le_add_of_nonneg_right h.symm.gap_nonneg

theorem d_le_dist : |W.d A - W.d B| ≤ W.formDist A B := by
  have l := h.d_le_gap.trans h.gap_le_dist
  have r := h.symm.d_le_gap.trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith, l⟩

theorem dist_triangle (k : W.Comm B C) :
    W.formDist A C ≤ W.formDist A B + W.formDist B C := by
  unfold formDist
  linarith [h.gap_triangle k, k.symm.gap_triangle h.symm]

end Comm

theorem Below.formGap (h : W.Below A B) : W.formGap A B = 0 := h.comm.gap_zero_iff.mpr h

theorem Below.formGap_symm (h : W.Below A B) : W.formGap B A = W.d B - W.d A := by
  rw [h.comm.gap_symm,h.formGap,zero_add]

theorem Below.formDist (h : W.Below A B) : W.formDist A B = W.d B - W.d A := by
  rw [Coh.formDist,h.formGap,h.formGap_symm,zero_add]

theorem Bundle.formGap_self (a : W.Bundle A) : W.formGap A A = 0 := a.below.formGap

theorem Bundle.formDist_self (a : W.Bundle A) : W.formDist A A = 0 := by
  rw [a.below.formDist,sub_self]

theorem Comm.eq_of_dist_le (h : W.Comm A B) (le : W.formDist A B ≤ 0) : A = B := by
  have k := h.gap_le_iff.mp (h.gap_le_dist.trans le)
  rw [W.formDist_comm] at le
  exact k.antisymm (h.symm.gap_le_iff.mp (h.symm.gap_le_dist.trans le))

theorem Comm.dist_zero_iff (h : W.Comm A B) : W.formDist A B = 0 ↔ A = B :=
  ⟨fun e => h.eq_of_dist_le e.le, by rintro rfl; exact h.left.formDist_self⟩

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B :=
  h.comm.symm.trans k.comm

/-! ## Meets and joins -/

namespace Comm

variable (h : W.Comm A B)
include h

private theorem glb :
    let M := W.domain A B (W.η.ob A).id
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M) := by
  have b := h.toRational.below
  refine ⟨b, ⟨?_⟩, fun D d e => (h.integral_iff d).mp ?_⟩
  · rw [b.eta]
    exact h.toRational.integral
  · rw [← d.eta]
    exact e.toIntegral

private theorem lub :
    let M := W.codomain A B (W.η.ob A).id
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D) :=
  ⟨⟨h.integral_codomain⟩, h.below_codomain, fun _ d e =>
    (h.integral_codomain_iff e).mp d.toIntegral⟩

private theorem meet_spec :
    W.Below (W.meet A B) A ∧ W.Below (W.meet A B) B ∧
      (∀ D, W.Below D A → W.Below D B → W.Below D (W.meet A B)) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M)) ⟨_,h.glb⟩

private theorem join_spec :
    W.Below A (W.join A B) ∧ W.Below B (W.join A B) ∧
      (∀ D, W.Below A D → W.Below B D → W.Below (W.join A B) D) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D)) ⟨_,h.lub⟩

theorem meet_left : W.Below (W.meet A B) A := h.meet_spec.1

theorem meet_right : W.Below (W.meet A B) B := h.meet_spec.2.1

theorem join_left : W.Below A (W.join A B) := h.join_spec.1

theorem join_right : W.Below B (W.join A B) := h.join_spec.2.1

end Comm

theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) :=
  (h.comm_right k).meet_spec.2.2 _ h k

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  (h.comm_left k).join_spec.2.2 _ h k

namespace Comm

variable (h : W.Comm A B)
include h

theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem join_below : W.Below (W.join A B) C ↔ W.Below A C ∧ W.Below B C :=
  ⟨fun x => ⟨h.join_left.trans x, h.join_right.trans x⟩, fun x => x.1.join x.2⟩

theorem meet_comm : W.meet A B = W.meet B A :=
  (h.meet_right.meet h.meet_left).antisymm (h.symm.meet_right.meet h.symm.meet_left)

theorem join_comm : W.join A B = W.join B A :=
  (h.symm.join_right.join h.symm.join_left).antisymm (h.join_right.join h.join_left)

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  (h.glb.1.meet h.glb.2.1).antisymm (h.glb.2.2 _ h.meet_left h.meet_right)

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  (h.lub.2.2 _ h.join_left h.join_right).antisymm (h.lub.1.join h.lub.2.1)

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) := by
  rw [formGap,h.pole_eq,h.domain_eq]

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [formGap, ← h.codomain_eq, h.d_codomain, add_sub_cancel_left]

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B := by
  rw [h.gap_join, add_sub_cancel]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem dist_eq : W.formDist A B = W.d (W.join A B) - W.d (W.meet A B) := by
  rw [formDist,h.gap_join,h.symm.gap_meet,← h.meet_comm]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi := by
  rw [← h.codomain_eq]
  exact h.epi_lift_copair

theorem im_meet :
    ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im =
      W.sat (A ⊞ B) (W.η.ob A).id.graph := by
  rw [h.sat_graph, h.domain_eq, incl, incl, h.meet_left.eta]

theorem saturated_meet :
    W.Saturated (A ⊞ B) ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im := by
  rw [h.im_meet]
  exact h.graph.saturated

theorem meet_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.meet A B) (W.meet C D) :=
  (h.meet_left.trans x).meet (h.meet_right.trans y)

theorem join_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.join A B) (W.join C D) :=
  have k := x.comm.symm.trans (h.trans y.comm)
  (x.trans k.join_left).join (y.trans k.join_right)

end Comm

/-! ## Forms in a common ambient form -/

namespace Below

variable (h : W.Below A C) (k : W.Below B C)
include h k

theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  rwₒ [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by wt),
    Arr.comp_copair, j.incl_incl m.join_left, j.incl_incl m.join_right, Arr.im_copair]

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

theorem d1_im :
    W.charge.d1 (W.incl A C).im (W.incl B C).im = W.formDist A B := by
  rw [Charge.d1, h.gap_im k, k.gap_im h, Coh.formDist]

end Below

/-- Pole of an integral map with respect to smaller forms. -/
theorem Below.pole_between (h : W.Below A C) (k : W.Below B D) (i : W.Integral C D f) :
    W.pole A B f = W.charge.gap ((W.lift C D f).map (W.incl A C).im) (W.incl B D).im := by
  have b := k.comm.symm
  have j := i.shrink h
  have eq := b.pole_precomp j
  have meet : W.meet D B = B := b.meet_right.antisymm (k.meet k.left.below)
  rwa [Arr.id_comp j.on.tgt, b.domain_eq, meet, ← i.lift_incl h, Arr.im_comp] at eq

namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k

theorem comm : W.Comm (A.sub U) (A.sub V) := h.below.comm_left k.below

theorem meet_sub : W.meet (A.sub U) (A.sub V) = A.sub (U ⊓ V) := by
  rw [← (h.below.meet_below k.below).im_inj (h.inf k).below, h.below.im_meet k.below,
    h.im_incl, k.im_incl, (h.inf k).im_incl]

theorem join_sub : W.join (A.sub U) (A.sub V) = A.sub (U ⊔ V) := by
  rw [← (h.below.join k.below).im_inj (h.sup k).below, h.below.im_join k.below,
    h.im_incl, k.im_incl, (h.sup k).im_incl]

theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

theorem formDist : W.formDist (A.sub U) (A.sub V) = W.charge.d1 U V := by
  rw [← h.below.d1_im k.below, h.im_incl, k.im_incl]

end FullCut

namespace Below

variable (h : W.Below A B)
include h

theorem meet_left : W.meet A B = A :=
  h.comm.meet_left.antisymm (h.left.below.meet h)

theorem meet_right : W.meet B A = A :=
  h.comm.meet_comm.symm.trans h.meet_left

theorem join_right : W.join A B = B :=
  (h.join h.right.below).antisymm h.comm.join_right

theorem join_left : W.join B A = B :=
  h.comm.join_comm.symm.trans h.join_right

end Below

theorem comm_iff_lower :
    W.Comm A B ↔ ∃ C, W.Below C A ∧ W.Below C B :=
  ⟨fun h => ⟨_, h.meet_left, h.meet_right⟩, fun ⟨_,h,k⟩ => h.comm_right k⟩

theorem comm_iff_upper :
    W.Comm A B ↔ ∃ C, W.Below A C ∧ W.Below B C :=
  ⟨fun h => ⟨_, h.join_left, h.join_right⟩, fun ⟨_,h,k⟩ => h.comm_left k⟩

/-! ## Changing forms -/

namespace Rational

variable (r : W.Rational A B f)
include r

theorem change_left (h : W.Comm A C) : W.Rational C B f := by
  have k := r.comp h.symm.toRational
  rwa [Arr.comp_id (r.on.src.trans h.eta)] at k

theorem change_right (h : W.Comm B C) : W.Rational A C f := by
  have k := h.toRational.comp r
  rwa [Arr.id_comp r.on.tgt] at k

theorem change (h : W.Comm A C) (k : W.Comm B D) : W.Rational C D f :=
  (r.change_left h).change_right k

theorem pole_left (h : W.Comm A C) :
    W.pole C B f ≤ W.pole A B f + W.formGap C A := by
  have le := r.pole_comp h.symm.toRational
  rw [Arr.comp_id (r.on.src.trans h.eta)] at le
  exact le

theorem pole_right (h : W.Comm B C) :
    W.pole A C f ≤ W.pole A B f + W.formGap B C := by
  have le := h.pole_comp r
  rw [Arr.id_comp r.on.tgt, add_comm] at le
  exact le

theorem pole_change (h : W.Comm A C) (k : W.Comm B D) :
    W.pole C D f ≤ W.pole A B f + W.formGap C A + W.formGap B D :=
  ((r.change_left h).pole_right k).trans (add_le_add (r.pole_left h) le_rfl)

end Rational

namespace Comm

variable (h : W.Comm A B)
include h

theorem host_iff : W.Host A X ↔ W.Host B X :=
  h.meet_left.host_iff.symm.trans h.meet_right.host_iff

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

theorem visible_iff : W.Visible A X ↔ W.Visible B X :=
  h.meet_left.visible_iff.symm.trans h.meet_right.visible_iff

theorem rational_iff (k : W.Comm C D) : W.Rational A C f ↔ W.Rational B D f :=
  ⟨fun r => r.change h k, fun r => r.change h.symm k.symm⟩

variable (x : W.Reg A X)
include x

theorem deg_le_gap : W.deg A X - W.deg B X ≤ W.formGap A B := by
  rw [h.gap_meet]
  have y := h.meet_left.reg_iff.mpr x
  linarith [h.meet_left.deg_diff_le y, h.meet_right.deg_le y]

theorem deg_le_dist : |W.deg A X - W.deg B X| ≤ W.formDist A B := by
  have l := (h.deg_le_gap x).trans h.gap_le_dist
  have r := (h.symm.deg_le_gap (h.reg_iff.mp x)).trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith,l⟩

end Comm
end OAI.NumberTheory.BSD.RADCOM.Coh
