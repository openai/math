module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagMod
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.J
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Strict] [W.Metric] {X Y : W.G.Ob}
    {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}

namespace RFlag

variable (h : W.RFlag A x) (k : W.RFlag B y) (v : W.Place)
include h

omit [W.Strict] in
lemma rk : X.rk = W.r A := by rw [← h.eta]; rfl

lemma score_shift (t : ℝ) :
    v.flagMod A (OAI.NumberTheory.HeckeWeil.AR.shift x t) = v.shift t (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  symm
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure v g.lo_le_hi hg.cap
      (P := fun C => W.Below (v.shift t C) _) ?_ ?_
    · intro s hs _
      rw [v.shift_panel]
      simpa only [atCut_shift, add_sub_cancel_right] using
        (h.shift t).contains v (hg.cap.shift t).1 (show g.lo+t ≤ s+t from by gcongr)
    · intro C D c b b'
      rw [← v.join_shift t c]
      exact b.join b'
  · rw [(h.shift t).d, v.d_shift, h.d, len_shift, X.rate_flag, h.rk, ← (h.lattice v).comm.r]
    exact (by ring : _ = _).le

include k

omit [W.Strict] in
private lemma caps : ∃ l u, l ≤ u ∧ InCap l u x ∧ InCap l u y := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨g',hg'⟩ := k.simple.levels
  exact ⟨_, _, (min_le_left ..).trans (g.lo_le_hi.trans (le_max_left ..)),
    hg.cap.mono (min_le_left ..) (le_max_left ..),
    hg'.cap.mono (min_le_right ..) (le_max_right ..)⟩

lemma integral {f} (hf : W.Integral A B f)
    (le : ∀ t, f.map (x.atCut t) ≤ y.atCut t) :
    W.Integral (v.flagMod A x) (v.flagMod B y) f := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Integral C _ f) ?_
    (fun _ _ c i j => c.integral_join.mpr ⟨i,j⟩)
  intro t ht _
  exact (((h.reg t).dom v).integral_panel ht ((k.reg t).dom v) hf (le t)).grow
    (k.contains v cy.1 ht)

lemma below (b : W.Below A B) (le : ∀ t, x.atCut t ≤ y.atCut t) :
    W.Below (v.flagMod A x) (v.flagMod B y) := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Below C _) ?_
    (fun _ _ _ => Below.join)
  intro t ht _
  exact (((h.reg t).dom v).below_panel ht ((k.reg t).dom v) b (le t)).trans
    (k.contains v cy.1 ht)

lemma flagMod_tensor :
    v.flagMod (A * B) (X.tensorFlag Y x y) = v.flagMod A x * v.flagMod B y := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  have cz : anchor (l+l) ≤ X.tensorFlag Y x y := by
    refine anchor_le_iff.mpr (top_unique ?_)
    change (X * Y).full ≤ (X.tensorFlag Y x y).atCut _
    have ex : x.atCut l = X.full := congrArg Subtype.val (cx.cut_top le_rfl)
    have ey : y.atCut l = Y.full := congrArg Subtype.val (cy.cut_top le_rfl)
    conv_lhs => rw [Ob.full_mul, ← ex, ← ey]
    exact X.mul_le_tensorFlag ..
  symm
  let w := (u-l) + (u-l)
  have hw : u-l ≤ w := by unfold w; linarith
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure_width v e cx hw (P := fun C => W.Below (C * _) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.join_mul (k.lattice v).right]
      exact p.join q
    intro s _ hs
    have e' : s-w ≤ s := by linarith
    have dx := (h.reg s).dom v
    refine k.join_closure_width v e cy hw (P := fun C => W.Below (_ * C) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.mul_join (dx.bound_panel e').right]
      exact p.join q
    intro t _ ht
    have dy := (k.reg t).dom v
    have dz := ((h.tensor k).reg (s+t)).dom v
    have e'' : s-w+t ≤ s+t := by linarith
    refine (dx.mul_panel e' (by ring) dy).trans ?_
    refine ((dx.mul dy).panel_mono e'' dz (X.mul_le_tensorFlag ..)).trans ?_
    exact (h.tensor k).contains v
      ((anchor_mono (by unfold w; linarith : s-w+t ≤ l+l)).trans cz) e''
  · rw [(h.tensor k).d, X.len_tensorFlag, h.rk, k.rk,
      W.d_mul h.bundle, W.d_mul (h.lattice v).right, h.d, k.d,
      ← (h.lattice v).comm.r, ← (k.lattice v).comm.r]
    exact (by ring : _ = _).le

end RFlag

lemma Place.flagMod_zero (v : W.Place) (a : W.Bundle A) (he : W.η.ob A = X) :
    v.flagMod A (0 : X.Flag) = A := by
  have h := (a.rFlag_zero he).bound v le_rfl ⟨anchor_zero.le, anchor_zero.ge⟩
  exact (h.hi.antisymm h.lo).trans (v.shift_zero A)

omit [W.Strict] in
private lemma line_cut (x : X.Flag) (t : ℝ) :
    (Ob.tensorFlag 1 X 0 x).atCut t = x.atCut t := by
  rw [Ob.zero_tensorFlag, Ob.atCut_rFlag, Ob.full_one, one_mul]

lemma RFlag.line (h : W.RFlag A x) {L} (hl : W.Line L) : W.RFlag (L * A) x where
  bundle := hl.bundle.mul h.bundle
  eta := by rw [W.η.ob_mulT, hl.eta, one_mul, h.eta]
  simple := h.simple
  reg t := by
    have p := ((hl.bundle.rFlag_zero hl.eta).tensor h).reg t
    rwa [line_cut] at p

lemma RFlag.flagMod_line (h : W.RFlag A x) (v : W.Place) {L} (hl : W.Line L) :
    v.flagMod (L * A) x = L * v.flagMod A x := by
  have z := hl.bundle.rFlag_zero hl.eta
  have e := z.flagMod_tensor h v
  rw [v.flagMod_zero hl.bundle hl.eta] at e
  have l := h.line hl
  exact ((l.below (z.tensor h) v l.bundle.below (fun t => (line_cut x t).ge)).antisymm
    ((z.tensor h).below l v l.bundle.below (fun t => (line_cut x t).le))).trans e

lemma Place.flagMod_indic (v : W.Place) (U : Set.Iic X.full) (h : W.Reg A U.val)
    (e : W.η.ob A = X) {t : ℝ} (ht : 0 ≤ t) :
    v.flagMod A (dil t (indic U)) = v.panel 0 t A U.val := by
  have z := h.dom v
  rcases ht.eq_or_lt with eq | pos
  · subst t
    simpa [z.panel_point, Place.shift_zero] using v.flagMod_zero h.bundle e
  have r := (rFlag_indic U h e).dil ht
  have low : anchor 0 ≤ dil t (indic U) := by
    apply anchor_le_iff.mpr
    apply Subtype.ext
    change (dil t (indic U)).atCut 0 = X.full
    rw [atCut_dil pos, zero_div, atCut_indic, ite_eq_left le_rfl]
  have b := r.contains v low ht
  rw [atCut_dil pos, div_self pos.ne', atCut_indic, ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_left le_rfl] at b
  symm
  apply b.eq_of_d
  have lenU : len (indic U) = len U.val := len_ind (X := X.Flag) U
  rw [r.d, len_dil ht, lenU, z.d_panel ht, v.shift_zero]
  exact (by ring : _ = _).le

theorem prove_flagLattice : FlagLattice where
  api W := {
    bound := fun h v _ _ le lo hi => h.bound v le ⟨lo,hi⟩
    lattice := RFlag.lattice
    d := RFlag.d
    integral := fun h k => RFlag.integral h k
    mono := fun h k v le => h.below k v h.bundle.below (le_iff_atCut.mp le)
    rTensor := RFlag.tensor
    tensor := RFlag.flagMod_tensor
    rLine := RFlag.line
    line := RFlag.flagMod_line
    rDil := RFlag.dil
    rShift := RFlag.shift
    scoreShift := RFlag.score_shift
    rInd := rFlag_indic
    posInd U h e v t ht := by
      rw [v.flagMod_indic U h e ht, ← v.panel_neg_zero, v.shift_panel,
          neg_add_cancel, zero_add]
  }

namespace Map
variable {V : Coh} [V.Strict] [V.Metric]

lemma rFlag (F : W.Map V) (h : W.RFlag A x) :
    V.RFlag (F.c.ob A) (F.g.flag X x) := by
  have via := F.g.via_flag (Sheet.Map.Total.all X)
  exact {
    bundle := F.bundle h.bundle
    eta := by rw [F.eta_ob, h.eta]
    simple := via.simple h.simple
    reg := fun t => by rw [via.cut]; exact F.reg (h.reg t)
  }

lemma Places.flagMod {F : W.Map V} {v : W.Place} {w : V.Place}
    (p : F.Places v w) (h : W.RFlag A x) :
    F.c.ob (v.flagMod A x) = w.flagMod (F.c.ob A) (F.g.flag X x) := by
  have via := F.g.via_flag (Sheet.Map.Total.all X)
  have k := F.rFlag h
  obtain ⟨g,hg⟩ := h.simple.levels
  symm
  refine Below.eq_of_d ?_ ?_
  · refine k.join_closure w g.lo_le_hi (via.inCap hg.cap)
      (P := fun C => V.Below C (F.c.ob (v.flagMod A x))) ?_ (fun _ _ _ => Below.join)
    intro t lo _
    rw [via.cut, ← p.panel_reg (h.reg _) lo]
    exact F.below (h.contains v hg.cap.1 lo)
  · rw [F.d, h.d, k.d, F.d, p.weight, via.len_map, one_mul]

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
