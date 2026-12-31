module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Tent
import Mathlib.Tactic.LinearCombination

/-!
# Casting the windows onto the tunnel

Compare upgrades within a sill width d. We measure displayed pairs
from the corresponding sill in the tunnel, against the puff (wind
difference) paid for with some load. We use three windows:

* Principal left/right. Load from opposite profile. Here a sharp lower
  bound for increasing pairs follows from jet contact: joins with base
  only involve the opposite sill, and that sill intersects an
  upgrade in its opposite down-twist. The lower bound is near saturated
  on the whole interval, so we get an upper bound with excess α.
* Third. The footprint reaches; load from summed profile.
  The sill is thus under the tent in the jets. And we can pay the tent
  instead of base and apply the triangle contact upper bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)
  {s : Scale} {b a o : Band B} (w : Belt b a)

open _root_.Filter hiding map_sup map_inf map_top
open scoped ENNReal

section

def gliss (d : B.D) (k) (M N : F.Model) :=
  (D.tunnel w k).d (D.display w d M) (D.display w d N)

structure Cast (d e : B.D) : Prop where
  nn : 0 ≤ d
  compact : (B.age d).Compact
  sill : ∀ᶠ k in w.weather, ∀ x,
    (D.tunnel w k).d (D.sill w d).val x ≤ D.alpha w k
  upper {M N} (m : D.Gust d M N) :
    ∀ᶠ k in w.weather,
      D.gliss w d k M N ≤ w.load e k * D.puff w.toMatches M N k + D.alpha w k

def CastBack (d e : B.D) : Prop :=
  ∀ ⦃M N⦄, D.Gust d M N → ∀ᶠ k in w.weather,
    w.load e k * D.puff w.toMatches M N k ≤ D.gliss w d k M N

variable [F.Sound] [VentAPI]
  {D w} {d e : B.D} {M N : F.Model}

omit [F.Sound] [VentAPI] in
lemma Valid.tame_show (h : D.Valid) (V : w.Valid s)
    (c : (B.age d).Compact) (m : M.Tame) :
    (D.showAt w d M).Tame := h.tw m (sill_compact V c)

lemma puff_show {k} (v : D.Vent w.toMatches k d)
    (q : D.Vent w.toMatches k (sillProfile w d)) (m : D.Gust d M N) :
    D.puff w.toMatches (D.showAt w d M) (D.showAt w d N) k =
      D.puff w.toMatches M N k := by
  rw [puff, showAt, v.tw q m.hi, v.tw q m.lo, add_sub_add_right_eq_sub]
  rfl

lemma Filled.horizontal {A : F.Model} (hi : A ≤ D.roof w)
    (lo : D.sill w d ≤ A) (he : 0 ≤ e) (apart : d ⊓ e = 0) :
    A ⊓ D.sill w e = twist (-D.phys e) A := by
  refine le_antisymm ?_ (le_inf ?_ ?_)

  · have l := (D.tw d).monotone lo
    rw [sill, D.tw_line, sillProfile, add_sub_cancel] at l
    rw [← twist_le_iff]
    change D.tw e (A ⊓ _) ≤ A
    rw [map_inf, sill, D.tw_line, sillProfile, add_sub_cancel, inf_comm]
    refine (inf_le_inf_right _ l).trans_eq ?_
    rw [← D.tw_inf, apart, tw_zero]
  · rw [twist_le_iff, neg_neg]
    exact D.le_tw he _
  · rw [←lower_roof]; exact (twist _).monotone hi

variable [SecondCountableTopology G]

private lemma back (h : D.Valid) (V : w.Valid s)
    (cd : (B.age d).Compact) (he : 0 ≤ e) (ce : (B.age e).Compact)
    (apart : d ⊓ e = 0)
    (eq : D.base w = (D.sill w d).val ⊔ (D.sill w e).val) :
    D.CastBack w d e := by
  intro M N m
  filter_upwards [h.slide V he ce (h.tame_show V cd m.mt) (h.tame_show V cd m.nt)
    ((D.showAt w d).monotone m.le), h.vent V.ok cd, h.vent V.ok (sill_compact V cd),
    h.sunny V] with k l v q f
  rw [gliss, ← ENNReal.ofReal_le_ofReal_iff (Tunnel.nn ..),
    f.d_ofReal (m.hi.display_le w), ← puff_show v q m]
  refine l.trans_eq ?_
  change _ = D.jet k (D.display w d M) (D.display w d N ⊔ D.base w)
  rw [eq, ←sup_assoc, sup_eq_left.mpr (m.lo.le_display w)]
  symm
  rw [← (D.jet k).inf, inf_comm, sup_inf_assoc_of_le _ (D.display_mono w d m.le),
    inf_comm, display, ←Model.val_inf,
    Filled.horizontal (m.hi.show_le w) (m.hi.le_display w) he apart]
  rfl

private lemma forth (h : D.Valid) (V : w.Valid s)
    (hd : 0 ≤ d) (cd : (B.age d).Compact)
    (roof : ∀ k, w.load e k * w.foot d k = w.rho k)
    (low : D.CastBack w d e) :
    D.Cast w d e := by
  refine ⟨hd, cd, ?_, ?_⟩
  · -- Also follows by the full upgrade bound.
    have m : D.Gust d (D.line d) F.free :=
      ⟨D.filled_line hd, D.filled_free hd, D.le_line hd, h.line cd, h.free⟩
    filter_upwards [low m, h.vent V.ok cd, h.sunny V] with k l v f x
    rw [puff, v.line, v.free, sub_zero, roof] at l
    refine (f.mono le_rfl bot_le).trans (le_sub_iff_add_le'.mpr ?_)
    rw [gliss, display_free] at l
    refine (add_le_add_left l _).trans ?_
    rw [f.add (by rw [← D.display_free w d]; exact D.display_mono w d (D.le_line hd)) bot_le]
    exact f.bound ..
  · intro M N m
    have m1 : D.Gust d (D.line d) M := ⟨D.filled_line hd, m.hi, m.hi.hi, h.line cd, m.mt⟩
    have m2 : D.Gust d N F.free := ⟨m.lo, D.filled_free hd, m.lo.lo, m.nt, h.free⟩
    filter_upwards [low m1, low m2, h.vent V.ok cd, h.sunny V] with k l r v f
    have cap : D.gliss w d k (D.line d) M + D.gliss w d k M N +
        D.gliss w d k N F.free ≤ D.span w k := by
      unfold gliss
      rw [f.add (D.display_mono w d m1.le) (D.display_mono w d m.le),

        f.add (D.display_mono w d m.lo.hi) (D.display_mono w d m2.le)]
      exact f.bound ..
    rw [puff, v.line] at l
    rw [puff, v.free] at r
    rw [puff, alpha, ←roof]
    linear_combination l + r + cap

lemma Valid.castBack (h : D.Valid) (V : w.Valid s) :
    D.CastBack w b.D a.D :=
  back h V V.left.compactD V.right.nnD V.right.compactD V.apart rfl

lemma Valid.cast_l (h : D.Valid) (V : w.Valid s) :
    D.Cast w b.D a.D :=
  forth h V V.left.nnD V.left.compactD (fun _ => rfl) (h.castBack V)

lemma Valid.cast_r (h : D.Valid) (V : w.Valid s) :
    D.Cast w a.D b.D :=
  forth h V V.right.nnD V.right.compactD (fun _ => (w.rho_right _).symm)
    (back h V V.right.compactD V.left.nnD V.left.compactD
      ((inf_comm ..).trans V.apart) (sup_comm ..))

lemma Valid.cast_third (h : D.Valid) (V : w.Valid s) {c C} (t : w.Third o c C) :
    D.Cast w o.D (b.D + a.D) := by
  have hd := t.good.nnD
  have cd := t.good.compactD
  refine ⟨hd, cd, ?_, ?_⟩
  · filter_upwards [V.ok.live, h.reach_sill V hd cd] with k hk f
    exact f (t.reaches hk)
  · intro M N m
    filter_upwards [h.angle V (h.tame_show V cd m.mt) (h.tame_show V cd m.nt)
      ((D.showAt w _).monotone m.le), h.vent V.ok cd, h.vent V.ok (sill_compact V cd),
      h.sunny V] with k l v q f
    have ft : w.foot (b.D+a.D) k = reach w k :=
      B.foot_add _ _ V.left.compactD V.right.compactD
    rw [puff_show v q m] at l
    refine (f.tri _ (D.tent w k ⊔ D.display w o.D N) _).trans (add_le_add ?_ ?_)
    · rw [← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (V.load_nn (add_nonneg V.left.nnD V.right.nnD) _) (m.puff v).1),
        Belt.load, ft, sup_comm (D.tent w k)]
      exact ((f.d_le ..).trans ((D.jet k).anti_right
        (sup_le_sup le_rfl (D.awning_mono w k _ (m.hi.display_le w))))).trans l
    · rw [f.trim (D.tent_le w k) (m.lo.display_le w)]
      exact f.tent _

end

/-!
## Contact gap at a hit cell

At a belt, consider a band hit at some cell. Its full aggregate
profile gives a cast and we ask how well the cell represents tiles.
Upward (tile to displayed cell cup) we pay α, since the cell at the
hit has full footprint. Downward we pay α and the soot of the cut
at that sill. Consequently, for a gap of two tiles:

* upper bound: via shear (wind difference of cup and meet of cups);
* also lower in the left window in low mode, via the same shear now
  measured through a join difference. Here we pay dross, but for
  the **whole** pair of fused activations, not per cell.
-/

def smoke (d : B.D) (x : F.Generic) (k) :=
  (D.soot (sillProfile w d) x k).toReal

variable [F.Sound] [VentAPI] [SecondCountableTopology G] {D w}
  {d e q : B.D} {x y : F.Generic} {r : ℝ}

lemma Cast.up (cast : D.Cast w d e) (h : D.Valid) (V : w.Valid s)
    (hq : 0 ≤ q) (cq : (B.age q).Compact) (le : q ≤ d) (hx : F.Regular x) :
    ∀ᶠ k in w.weather, w.foot q k = w.foot d k →
      (D.tunnel w k).d (D.tile w x) (D.display w d (D.cup q x)) ≤ D.alpha w k := by

  have g : D.Gust d (D.cup d x) (D.cup q x) :=
    ⟨D.filled_cup cast.nn x, (D.filled_cup hq x).mono le, D.cup_mono le le_rfl,
      h.cup cast.nn cast.compact hx, h.cup hq cq hx⟩
  filter_upwards [cast.upper g, h.vent V.ok cast.compact, h.vent V.ok cq, h.sunny V]
    with k l v p f eq
  rw [puff, v.cup cast.nn (real_cut hx), p.cup hq (real_cut hx), eq, sub_self,
    mul_zero, zero_add] at l
  exact (f.mono (D.tile_le_display w d x) le_rfl).trans l

lemma Cast.down (cast : D.Cast w d e) (h : D.Valid) (V : w.Valid s)
    (le : q ≤ d) (hx : D.Safe x r) :
    ∀ᶠ k in w.weather,
      (D.tunnel w k).d (D.display w d (D.cup q x)) (D.tile w x) ≤
        D.smoke w d x k + D.alpha w k := by
  filter_upwards [cast.sill, h.sunny V, (h.price_soot V (sillProfile w d) hx).fin]
    with k l f n
  refine (f.mono (D.display_mono _ _ (D.cup_mono le le_rfl)) le_rfl).trans ?_
  refine (f.tri _ ((D.sill w d).val ⊔ D.tile w x) _).trans (add_le_add ?_ ?_)
  · rw [smoke, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal n]
    exact (f.d_le ..).trans (D.jet_display w cast.nn ..)
  · rw [f.trim (D.sill_le w cast.nn) (D.tile_le w x)]
    exact l _

lemma Cast.gap (cast : D.Cast w d e) (h : D.Valid) (V : w.Valid s)
    (hq : 0 ≤ q) (cq : (B.age q).Compact) (le : q ≤ d)
    (hx : D.Safe x r) (hy : D.Safe y r) :
    ∀ᶠ k in w.weather, w.foot q k = w.foot d k →
      (D.tunnel w k).d (D.tile w x) (D.tile w y) ≤
        w.load e k * D.shear w q x y k +
        (D.smoke w d y k + 3 * D.alpha w k) := by
  have m := (D.filled_cup hq x).mono le
  have t := h.cup hq cq hx.regular
  have g : D.Gust d (D.cup q x) (D.cup q x ⊓ D.cup q y) :=
    ⟨m, m.inf (D.filled_cup hq y), inf_le_left, t, h.inf t (h.cup hq cq hy.regular)⟩
  filter_upwards [cast.up h V hq cq le hx.regular, cast.down h V le hy,
    cast.upper g, h.sunny V] with k up down mid f eq
  refine (f.tri _ _ _).trans ((add_le_add (up eq) ((f.tri _ _ _).trans
    (add_le_add ((f.mono le_rfl (D.display_mono _ _ inf_le_right)).trans mid)
      down))).trans_eq ?_)
  rw [shear]
  ring

section

omit [SecondCountableTopology G] [F.Sound] [VentAPI] in
lemma display_low (low : w.low = true) (D : Deck F) (M) : D.display w b.D M = M.val := by
  simp [display, showAt, sillProfile, roofProfile, low]

private lemma gliss_join (h : D.Valid) (V : w.Valid s) (low : w.low = true)
    {M N : F.Model} (m : D.Filled b.D M) (n : D.Filled b.D N)
    (t : M.Tame) (u : N.Tame) :
    ∀ᶠ k in w.weather,
      D.gliss w b.D k (M ⊔ N) N ≤
        (D.dross M N k).toReal + D.gliss w b.D k M N := by
  filter_upwards [h.sunny V, (h.price_dross V t u).fin] with k f fin
  refine (f.tri _ (D.display w b.D M ⊔ D.display w b.D N) _).trans (add_le_add ?_ ?_)
  · rw [←ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin,
      display_low low, display_low low, display_low low]
    exact f.d_le ..
  · exact (f.trim (m.display_le w) (n.display_le w)).le

/-- On a hit, fusing all the cells doesn't cost extra wind. -/
private lemma Valid.ripple (h : D.Valid) (V : w.Valid s)
    {f} (hf : D.Coals s x f) :
    ∀ᶠ k in w.weather,
      D.wind w.toMatches k (D.fuse b f) ≤ D.wind w.toMatches k (D.cup (b.d (w.l k)) (f (w.l k))) := by
  filter_upwards [V.ok.live, h.vent V.ok V.left.compactD,
    eventually_all.mpr fun j => h.vent V.ok (V.left.compact j)] with k hk v r
  let g := D.wind w.toMatches k
  let m j := D.cup (b.d j) (f j)
  have sum t : D.Filled b.D (D.embers b f t) ∧ g (D.embers b f t) ≤ ∑ j ∈ t, g (m j) := by
    classical
    induction t using Finset.induction with
    | empty =>
      rw [Deck.embers, Finset.fold_empty, Finset.sum_empty]
      exact ⟨D.filled_free V.left.nnD, v.free.le⟩
    | @insert j t fresh ih =>
      rw [Deck.embers, Finset.fold_insert fresh, ← Deck.embers, Finset.sum_insert fresh]
      have c := (D.filled_cup (V.left.nn j) (f j)).mono (V.left.le j)
      refine ⟨c.sup ih.1, le_trans ?_ (add_le_add le_rfl ih.2)⟩
      exact (le_add_of_nonneg_right (v.nonneg (c.inf ih.1))).trans_eq (v.modular c ih.1)
  refine (sum _).2.trans_eq (Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) ?_)
  intro j _ miss
  unfold m g
  rw [(r j).cup (V.left.nn j) (real_cut (hf.each j).regular), V.l.miss hk j miss, mul_zero]

/-- Reverse comparison. Sweep the shear into the dross term for the two
*whole* modifications. Thus able to pay even though which cell is hit
can vary arbitrarily in the prime tests. -/
lemma Valid.back_gap (h : D.Valid) (V : w.Valid s) (low : w.low = true)
    {f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    ∀ᶠ k in w.weather,
      D.drag w b w.l a.D f g k ≤
        (D.tunnel w k).d (D.tile w (f (w.l k))) (D.tile w (g (w.l k))) +
          (D.dross (D.fuse b f) (D.fuse b g) k).toReal +
          (D.smoke w b.D (f (w.l k)) k + 3 * D.alpha w k) := by
  let M := D.fuse b f
  let N := D.fuse b g
  let m j := D.cup (b.d j) (f j)
  let n j := D.cup (b.d j) (g j)
  have l := V.left
  have a₁ := h.fused l hf
  have a₂ := h.fused l hg
  have z j : D.Gust b.D M (m j) :=
    ⟨a₁.filled, (D.filled_cup (l.nn j) _).mono (l.le j), a₁.le j,
      a₁.tame, h.cup (l.nn j) (l.compact j) (hf.each j).regular⟩
  have q : D.Gust b.D (M ⊔ N) N :=
    ⟨a₁.filled.sup a₂.filled, a₂.filled, le_sup_right, h.sup a₁.tame a₂.tame, a₂.tame⟩
  have c := h.cast_l V
  filter_upwards [h.sunny V, h.vent V.ok l.compactD, h.castBack V q,
    gliss_join h V low a₁.filled a₂.filled a₁.tame a₂.tame, h.ripple V hf, h.ripple V hg,
    eventually_all.mpr fun j => c.upper (z j),
    eventually_all.mpr fun j => c.up h V (l.nn j) (l.compact j) (l.le j) (hg.each j).regular,
    eventually_all.mpr fun j => c.down h V (l.le j) (hf.each j)]
    with k day v back jump windM windN cast up down
  let j := w.l k
  -- Right tile to N paid by alpha
  have right := (day.mono le_rfl (D.display_mono w _ (a₂.le j))).trans
    (up j (V.l.foot l day.live))
  have nn := V.load_nn V.right.nnD k
  -- M to its hit cup paid by alpha since no extra wind
  have left : D.gliss w b.D k M (m j) ≤ D.alpha w k :=
    (cast j).trans ((add_le_add (mul_nonpos_of_nonneg_of_nonpos nn
      (sub_nonpos.mpr windM)) le_rfl).trans_eq (zero_add _))
  -- Cast back (back), then through raw join (+ dross; jump)
  refine le_trans ?_ ((back.trans jump).trans ?_)
  · refine mul_le_mul_of_nonneg_left ?_ nn
    have u := (z j).lo
    have e := (D.filled_cup (l.nn j) (g j)).mono (l.le j)
    calc
      _ = D.puff w.toMatches (m j ⊔ n j) (n j) k := by
        rw [shear, puff, puff]
        linear_combination -(v.modular u e)
      _ ≤ _ := sub_le_sub (v.mono (u.sup e) q.hi (sup_le_sup (a₁.le j) (a₂.le j))) windN
  · -- After dross, pay M to N via hit cup, left tile, right tile
    refine (add_le_add le_rfl ((day.tri _ _ _).trans (add_le_add left
        ((day.tri _ _ _).trans (add_le_add (down j)
          ((day.tri _ _ _).trans (add_le_add le_rfl right))))))).trans_eq ?_
    ring

end

lemma Valid.generic_gap (h : D.Valid) (V : w.Valid s)
    (hx : D.Safe x r) (hy : D.Safe y r) :
    ∀ᶠ k in w.weather,
      (D.tunnel w k).d (D.tile w x) (D.tile w y) ≤
        D.span w k * gap x y + (D.smoke w b.D y k + 3 * D.alpha w k) := by
  filter_upwards [(h.cast_l V).gap h V V.left.nnD V.left.compactD le_rfl hx hy,
    h.vent V.ok V.left.compactD, h.sunny V] with k l v f
  refine (l rfl).trans (add_le_add ?_ le_rfl)
  have g := v.shear_le V.left.nnD (real_cut hx.regular) (real_cut hy.regular)
  refine (mul_le_mul_of_nonneg_left g (V.load_nn V.right.nnD k)).trans ?_
  rw [mul_comm (gap x y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp f.alpha_nn) (gap_nonneg ..)

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
