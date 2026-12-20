module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Forms
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Forms: compatibility with sum, product, transport and intervals
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

namespace Below

theorem meet_eq (h : W.Below C A) (k : W.Below C B)
    (le : W.d A - W.formGap A B ≤ W.d C) : W.meet A B = C :=
  Eq.symm ((h.meet k).eq_of_d (by rwa [(h.comm_right k).d_meet]))

theorem join_eq (h : W.Below A C) (k : W.Below B C)
    (le : W.d C ≤ W.d B + W.formGap A B) : W.join A B = C :=
  (h.join k).eq_of_d (by rwa [(h.comm_left k).d_join])

end Below

namespace Comm

variable (h : W.Comm A B)
include h

/-! ## Biproducts -/

section
variable (k : W.Comm C D)
include k

theorem plus : W.Comm (A ⊞ C) (B ⊞ D) := by
  constructor
  rw [W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.toRational.plus k.toRational

theorem gap_plus : W.formGap (A ⊞ C) (B ⊞ D) = W.formGap A B + W.formGap C D := by
  rw [formGap,W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.pole_plus k.toRational

theorem dist_plus : W.formDist (A ⊞ C) (B ⊞ D) = W.formDist A B + W.formDist C D := by
  unfold formDist
  rw [h.gap_plus k, h.symm.gap_plus k.symm]
  ring

theorem meet_plus :
    W.meet (A ⊞ C) (B ⊞ D) = W.meet A B ⊞ W.meet C D := by
  rw [← (h.plus k).domain_eq, W.η.ob_plusT, ← Arr.id_plus_id, h.domain_plus k.toRational,
    h.domain_eq, k.domain_eq]

theorem join_plus :
    W.join (A ⊞ C) (B ⊞ D) = W.join A B ⊞ W.join C D := by
  apply (h.join_left.plus k.join_left).join_eq (h.join_right.plus k.join_right)
  rw [W.d_plus, W.d_plus, h.d_join, k.d_join, h.gap_plus k]
  exact le_of_eq (by ring)

/-! ## Products -/

theorem mul : W.Comm (A * C) (B * D) := by
  constructor
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toRational.mul k.toRational

theorem gap_mul_le :
    W.formGap (A * C) (B * D) ≤ W.r A * W.formGap C D + W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul k.toRational

theorem dist_mul_le :
    W.formDist (A * C) (B * D) ≤ W.r A * W.formDist C D + W.formDist A B * W.r C :=
  (add_le_add (h.gap_mul_le k) (h.symm.gap_mul_le k.symm)).trans_eq (by
    rw [h.r, k.r]; unfold formDist; ring)

end

section
variable (c : W.Bundle C)
include c

theorem gap_mul_right :
    W.formGap (A * C) (B * C) = W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul_id c

theorem gap_mul_left :
    W.formGap (C * A) (C * B) = W.r C * W.formGap A B := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_id_mul c

theorem dist_mul_right :
    W.formDist (A * C) (B * C) = W.formDist A B * W.r C := by
  rw [formDist, h.gap_mul_right c, h.symm.gap_mul_right c, ← add_mul, formDist]

theorem dist_mul_left :
    W.formDist (C * A) (C * B) = W.r C * W.formDist A B := by
  rw [formDist, h.gap_mul_left c, h.symm.gap_mul_left c, ← mul_add, formDist]

theorem meet_mul :
    W.meet (A * C) (B * C) = W.meet A B * C := by
  rw [← (h.mul c.comm).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_mul_id c, h.domain_eq]

theorem mul_meet :
    W.meet (C * A) (C * B) = C * W.meet A B := by
  rw [← (c.comm.mul h).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_id_mul c, h.domain_eq]

theorem join_mul :
    W.join (A * C) (B * C) = W.join A B * C := by
  apply (h.join_left.mul c.below).join_eq (h.join_right.mul c.below)
  rw [W.d_mul h.join_left.right, W.d_mul h.right, h.join_right.r, h.d_join, h.gap_mul_right c]
  exact le_of_eq (by ring)

theorem mul_join :
    W.join (C * A) (C * B) = C * W.join A B := by
  apply (c.below.mul h.join_left).join_eq (c.below.mul h.join_right)
  rw [W.d_mul c, W.d_mul c, h.join_right.r, h.d_join, h.gap_mul_left c]
  exact le_of_eq (by ring)

theorem mul_below_right (ne : W.r C ≠ 0) :
    W.Below (A * C) (B * C) ↔ W.Below A B := by
  rw [← (h.mul c.comm).gap_zero_iff, h.gap_mul_right c, mul_eq_zero, or_iff_left ne, h.gap_zero_iff]

theorem mul_below_left (ne : W.r C ≠ 0) :
    W.Below (C * A) (C * B) ↔ W.Below A B := by
  rw [← (c.comm.mul h).gap_zero_iff, h.gap_mul_left c, mul_eq_zero, or_iff_right ne, h.gap_zero_iff]

end
end Comm

/-! ## Transport -/

namespace Isom
variable (i : W.Isom A B f)
include i

theorem rational_left_iff :
    W.Rational C B f ↔ W.Comm C A := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_left h.symm⟩
  have k := i.inv.toIntegral.rational.comp r
  rw [i.iso.inv_comp, r.on.src] at k
  exact ⟨k⟩

theorem rational_right_iff :
    W.Rational A D f ↔ W.Comm B D := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_right h⟩
  have k := r.comp i.inv.toIntegral.rational
  rw [i.iso.comp_inv, i.on.tgt] at k
  exact ⟨k⟩

theorem pole_left (h : W.Comm C A) :
    W.pole C B f = W.formGap C A := by
  rw [formGap, ← h.pole_postcomp_isom i, Arr.comp_id (i.on.src.trans h.eta.symm)]

theorem pole_right (h : W.Comm B D) :
    W.pole A D f = W.formGap B D := by
  rw [formGap, ← h.pole_precomp_epi i.toIntegral i.iso_lift.epi, Arr.id_comp i.on.tgt]

variable (j : W.Isom C D f)
include j

theorem comm_congr : W.Comm A C ↔ W.Comm B D :=
  j.rational_left_iff.symm.trans i.rational_right_iff

variable (h : W.Comm A C)
include h

theorem gap_congr :
    W.formGap A C = W.formGap B D := by
  rw [← j.pole_left h, i.pole_right ((i.comm_congr j).mp h)]

theorem dist_congr :
    W.formDist A C = W.formDist B D := by
  rw [formDist, formDist, i.gap_congr j h, j.gap_congr i h.symm]

theorem meet : W.Isom (W.meet A C) (W.meet B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (k.integral_meet.mpr ⟨i.shrink h.meet_left, j.shrink h.meet_right⟩)
    i.iso ?_
  rw [h.d_meet, k.d_meet, i.d, i.gap_congr j h]

theorem join : W.Isom (W.join A C) (W.join B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (h.integral_join.mpr ⟨i.grow k.join_left, j.grow k.join_right⟩)
    i.iso ?_
  rw [h.d_join, k.d_join, j.d, i.gap_congr j h]

end Isom

/-! ## Pre and post on forms -/

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre : W.Comm (W.pre A X) (W.pre B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.pre m).comm_right (h.meet_right.pre m)

theorem post : W.Comm (W.post A X) (W.post B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.post m).comm_right (h.meet_right.post m)

end Comm

theorem Reg.below_pre (x : W.Reg A X) :
    W.Below B (W.pre A X) ↔ W.Integral B A ((W.η.ob A).incl X) := by
  refine ⟨fun b => x.integral_incl.shrink b, fun i => ⟨?_⟩⟩
  rw [← x.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

theorem Reg.post_below (x : W.Reg A X) :
    W.Below (W.post A X) B ↔ W.Integral A B ((W.η.ob A).proj X) := by
  refine ⟨fun b => x.integral_proj.grow b, fun i => ⟨?_⟩⟩
  rw [x.eta_post, ← x.integral_comp_proj (by wt), Arr.id_comp (by wt)]
  exact i

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre_meet :
    W.pre (W.meet A B) X = W.meet (W.pre A X) (W.pre B X) := by
  have m := h.meet_left.reg_iff.mpr x
  apply ((h.meet_left.pre m).meet (h.meet_right.pre m)).antisymm
  rw [m.below_pre,h.integral_meet]
  constructor
  · rw [h.meet_left.eta, ← x.below_pre]; exact (h.pre x).meet_left
  · rw [h.meet_right.eta, ← (h.reg_iff.mp x).below_pre]; exact (h.pre x).meet_right

theorem post_join :
    W.post (W.join A B) X = W.join (W.post A X) (W.post B X) := by
  have y := h.reg_iff.mp x
  refine Below.antisymm ?_ ((h.join_left.post x).join (h.join_right.post y))
  rw [(h.join_left.reg_iff.mp x).post_below,h.integral_join]
  constructor
  · rw [← h.join_left.eta, ← x.post_below]; exact (h.post x).join_left
  · rw [← h.join_right.eta, ← y.post_below]; exact (h.post x).join_right

theorem deg_meet : W.deg (W.meet A B) X = W.deg A X - W.formGap (W.pre A X) (W.pre B X) := by
  rw [← (h.meet_left.reg_iff.mpr x).d_pre, h.pre_meet x, (h.pre x).d_meet, x.d_pre]

/-- Degree is supermodular in forms too. -/
theorem deg_supermod :
    W.deg A X + W.deg B X ≤ W.deg (W.meet A B) X + W.deg (W.join A B) X := by
  have y := h.reg_iff.mp x
  have le := ((h.join_left.pre x).join (h.join_right.pre y)).d_le
  rw [(h.pre x).d_join, y.d_pre, (h.join_left.reg_iff.mp x).d_pre] at le
  rw [h.deg_meet x]
  linarith

theorem gap_pre_post :
    W.formGap (W.pre A X) (W.pre B X) + W.formGap (W.post A X) (W.post B X) ≤
      W.formGap A B := by
  rw [(h.post x).gap_join, ← h.post_join x, (h.join_left.reg_iff.mp x).d_post,
    (h.reg_iff.mp x).d_post, h.d_join]
  linarith [h.deg_supermod x, h.deg_meet x]

theorem gap_pre : W.formGap (W.pre A X) (W.pre B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_right (h.post x).gap_nonneg) (h.gap_pre_post x)

theorem gap_post : W.formGap (W.post A X) (W.post B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_left (h.pre x).gap_nonneg) (h.gap_pre_post x)

theorem dist_pre : W.formDist (W.pre A X) (W.pre B X) ≤ W.formDist A B :=
  add_le_add (h.gap_pre x) (h.symm.gap_pre (h.reg_iff.mp x))

theorem dist_post : W.formDist (W.post A X) (W.post B X) ≤ W.formDist A B :=
  add_le_add (h.gap_post x) (h.symm.gap_post (h.reg_iff.mp x))

end Comm
end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {A B C : W.C.Ob} {f : W.G.Arr} {U : W.C.Cut}

theorem integral_of_rational (h : W.Rational A B f) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr f) ↔ W.Integral A B f := by
  rw [← (F.rational h).pole_zero_iff, F.pole h, h.pole_zero_iff]

theorem below_of_comm (h : W.Comm A B) :
    V.Below (F.c.ob A) (F.c.ob B) ↔ W.Below A B := by
  rw [← (F.comm h).gap_zero_iff, F.formGap h, h.gap_zero_iff]

theorem formDist (h : W.Comm A B) :
    V.formDist (F.c.ob A) (F.c.ob B) = W.formDist A B := by
  rw [Coh.formDist, Coh.formDist, F.formGap h, F.formGap h.symm]

theorem ob_inj_of_comm (h : W.Comm A B) :
    F.c.ob A = F.c.ob B ↔ A = B := by
  rw [← (F.comm h).dist_zero_iff,F.formDist h,h.dist_zero_iff]

theorem ob_meet (h : W.Comm A B) :
    F.c.ob (W.meet A B) = V.meet (F.c.ob A) (F.c.ob B) := by
  rw [← h.domain_eq,F.ob_domain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).domain_eq]

theorem ob_codomain (h : W.Rational A B f) :
    F.c.ob (W.codomain A B f) = V.codomain (F.c.ob A) (F.c.ob B) (F.g.arr f) := by
  have k := F.rational h
  have b := (k.integral_codomain_iff (F.below h.below_codomain)).mp
    (F.integral h.integral_codomain)
  exact Eq.symm (b.eq_of_d (by rw [F.d,k.d_codomain,F.pole h,F.d,h.d_codomain]))

theorem ob_join (h : W.Comm A B) :
    F.c.ob (W.join A B) = V.join (F.c.ob A) (F.c.ob B) := by
  rw [← h.codomain_eq,F.ob_codomain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).codomain_eq]

@[wt] theorem fullCut (h : W.FullCut A U) : V.FullCut (F.c.ob A) (F.c.cut U) :=
  ⟨F.bundle h.bundle, F.c.cut_le_fullT h.le, by rw [F.eta_cut,h.eta,F.g.cut_fullT,F.eta_ob]⟩

theorem cut_im_incl (h : W.Below A B) :
    F.c.cut (W.incl A B).im = (V.incl (F.c.ob A) (F.c.ob B)).im := by
  rw [F.c.cut_imT,F.arr_incl h]

theorem cut_bandCut (h : W.Below A B) (k : W.Below C B) :
    F.c.cut (W.bandCut A B C) = V.bandCut (F.c.ob A) (F.c.ob B) (F.c.ob C) := by
  rwₒ [bandCut,F.c.cut_mapT,F.arr_bandProj h,F.cut_im_incl k,bandCut]

theorem ob_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    F.c.ob (W.bandForm A B U) = V.bandForm (F.c.ob A) (F.c.ob B) (F.c.cut U) := by
  rwₒ [bandForm,F.c.ob_subT,F.c.cut_comapT,F.arr_bandProj h,bandForm]

end OAI.NumberTheory.BSD.RADCOM.Coh.Map
