module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Window
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat

/-!
# Specialization on windows

Subdivision: the spec on a reduction/window induces both shorter
suffix spec (image) and shorter prefix spec (preimage). To see prefix
compatibility, apply suffix compatibility also with the prefix length:
the composite of that suffix projection (shifted) and the prefix
inclusion is induced by transition, hence carries spec into spec.
This gives one inclusion; dimensions give equality.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

namespace Place.Dom

variable {W : Coh} [W.Strict] {v : W.Place}
  {A B : W.C.Ob} {X Y : W.G.Cut}

theorem up_spec {h k} (x : v.Dom A X) (p : 0 ≤ h) (s : h ≤ k) :
    (v.up h k A).comap (v.spec k A X) = v.shiftCut (h-k) (v.spec h A X) := by
  have q := p.trans s
  have p' := sub_nonneg.mpr s
  have le : v.shiftCut (h-k) (v.spec h A X) ≤ (v.up h k A).comap (v.spec k A X) := by
    have t := (x.shift v (-(k-h))).map_spec q x (v.incoming_on (k-h) A)
      (by rw [v.eta_incoming p', map_id]; exact inf_le_left)
    rw [redArr_incoming, x.spec_shift q, ← v.up_down p s, neg_sub,
      map_comp, ← shiftCut_map, x.down_spec p s] at t
    rwₒ [map_le_iff_le_comap] at t
    exact t
  symm
  by_contra ne
  have tor := v.tor_red p A
  have t := (tor.shift v (h-k)).strict.mono_lt (by wt) (le.lt_of_ne ne)
  rw [tor.charge_shiftCut v _ (x.spec_le p), x.charge_spec p,
      W.charge.comap_mono_arr (v.mono_up p s x.bundle),
      (v.exact_up_down p s A).eq, inf_comm] at t
  have e := W.charge.map (v.down k (k-h) A) (U := v.spec k A X) (by wt)
  rw [x.down_spec p' (sub_le_self _ p), x.charge_spec p', x.charge_spec q] at e
  linarith only [t, e]

variable {l m u : ℝ} (x : v.Dom A X)
include x

theorem winSpec_eq_spec (p : l ≤ u) :
    v.winSpec l u A X = v.spec (u-l) (v.shift u A) X :=
  (x.spec_shift (sub_nonneg.mpr p) v u).symm

@[wt] theorem winSpec_le (p : l ≤ u) :
    v.winSpec l u A X ≤ (v.win l u A).full :=
  v.shiftCut_le_full u (x.spec_le (sub_nonneg.mpr p))

theorem charge_winSpec (p : l ≤ u) :
    W.charge (v.winSpec l u A X) = v.weight * (u-l) * len X := by
  rw [x.winSpec_eq_spec p, (x.shift v u).charge_spec (sub_nonneg.mpr p)]

theorem winDown_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winDown l m u A).map (v.winSpec l u A X) = v.winSpec m u A X := by
  rw [winDown_eq_down, x.winSpec_eq_spec (p.trans q), x.winSpec_eq_spec q]
  exact (x.shift v u).down_spec (sub_nonneg.mpr q) (sub_le_sub_left p u)

theorem winUp_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winUp l m u A).comap (v.winSpec l u A X) = v.winSpec l m A X := by
  unfold winUp winSpec
  rw [← shiftCut_comap, x.up_spec (sub_nonneg.mpr p) (sub_le_sub_right q l),
      ← shiftCut_add, show u + (m - l - (u - l)) = m by ring]

theorem winSpec_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    v.winSpec l u A X ≤ v.winSpec l u A Y :=
  v.shiftCut_mono u (x.mono (sub_nonneg.mpr p) y le)

theorem map_winSpec (p : l ≤ u) (y : v.Dom B Y) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (le : (W.η.arr f).map X ≤ Y) :
    (v.winArr l u f).map (v.winSpec l u A X) ≤ v.winSpec l u B Y := by
  unfold winArr winSpec
  rw [← shiftCut_map]
  exact v.shiftCut_mono u (x.map_spec (sub_nonneg.mpr p) y hf le)

theorem winSpec_shift (p : l ≤ u) (w : W.Place) (t) :
    v.winSpec l u (w.shift t A) X = w.shiftCut t (v.winSpec l u A X) := by
  unfold winSpec
  rw [x.spec_shift (sub_nonneg.mpr p), shiftCut_comm]

theorem winSpec_mul_winSpec (p : l ≤ u) (y : v.Dom B Y)
    {l' u'} (e : u'-l' = u-l) :
    v.winSpec l u A X * v.winSpec l' u' B Y =
      v.winSpec (l+u') (u+u') (A * B) (X * Y) := by
  unfold winSpec
  rw [shiftCut_mul_shiftCut, e, add_sub_add_right_eq_sub, x.spec_mul (sub_nonneg.mpr p) y]

theorem winSpec_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (A * B) (X * (W.η.ob B).full) = v.winSpec l u A X * B.full := by
  unfold winSpec
  rw [x.spec_mul_full (sub_nonneg.mpr p) b, shiftCut_mul]

theorem winSpec_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (B * A) ((W.η.ob B).full * X) = B.full * v.winSpec l u A X := by
  unfold winSpec
  rw [x.spec_full_mul (sub_nonneg.mpr p) b, mul_shiftCut]

theorem gap_winSpec_le (p : l ≤ u) (y : v.Dom A Y) :
    W.charge.gap (v.winSpec l u A X) (v.winSpec l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [x.winSpec_eq_spec p, y.winSpec_eq_spec p]
  exact (x.shift v u).gap_spec_le (sub_nonneg.mpr p) (y.shift v u)

end Place.Dom

namespace Place

variable {W : Coh} (v : W.Place) {l u : ℝ}

theorem shiftCut_winSpec (l u t) (A X) :
    v.shiftCut t (v.winSpec l u A X) = v.winSpec (l+t) (u+t) A X := by
  unfold winSpec
  rw [← shiftCut_add, add_sub_add_right_eq_sub, add_comm t u]

theorem winSpec_neg_zero (h) (A X) :
    v.winSpec (-h) 0 A X = v.spec h A X := by
  simp [winSpec]

variable [W.Strict] {A : W.C.Ob}

theorem winSpec_bot (p : l ≤ u) (a : W.Bundle A) : v.winSpec l u A ⊥ = ⊥ := by
  rw [winSpec, spec_bot v (sub_nonneg.mpr p) a, shiftCut_bot]

theorem winSpec_full (p : l ≤ u) (a : W.Bundle A) :
    v.winSpec l u A (W.η.ob A).full = (v.win l u A).full := by
  rw [winSpec, spec_full v (sub_nonneg.mpr p) a, shiftCut_full, win]

end Place

namespace Reg

variable {W : Coh} [W.Strict] {A : W.C.Ob} {X : W.G.Cut}
variable (x : W.Reg A X) (v : W.Place) {l u : ℝ}
include x

theorem winSpec_eq_proj (p : l ≤ u) :
    v.winSpec l u A X = (v.winProj l u A).map (W.sat (v.shift u A) X) := by
  rw [(x.dom v).winSpec_eq_spec p, v.winProj_eq_reduce]
  exact (x.shift v u).spec_eq_reduce v (sub_nonneg.mpr p)

theorem shortExact_win (l u) :
    ShortExact (v.winArr l u (W.inc A X)) (v.winArr l u (W.proj A X)) :=
  (v.shortExact_shiftArr u).mpr (x.shortExact_red v _)

@[wt] theorem mono_win_inc (l u) : (v.winArr l u (W.inc A X)).Mono :=
  (x.shortExact_win v l u).mono

theorem im_win_inc (p : l ≤ u) :
    (v.winArr l u (W.inc A X)).im = v.winSpec l u A X := by
  rw [Place.winArr, ← v.shiftCut_im, x.im_red_inc v (sub_nonneg.mpr p), Place.winSpec]

theorem ker_win_proj (p : l ≤ u) :
    (v.winArr l u (W.proj A X)).ker = v.winSpec l u A X :=
  (x.shortExact_win v l u).eq.symm.trans (x.im_win_inc v p)

end Reg
end OAI.NumberTheory.BSD.RADCOM.Coh
