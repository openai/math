module

public import OAI.NumberTheory.BSD.C02.Tape.HubOps
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Tape radix projections and their kernels
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Hub

open HeckeWeil.AR hiding len_top
open ShaFiniteness ShaFiniteness.Stage.Obj

private lemma onto_of_disjoint {C : Stage} [C.Full] {X Y Z : C.Obj}
    (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (h : f.ker ⊓ g.ker = ⊥)
    (hv : X.vol = Y.vol + Z.vol) : Function.Surjective f := by
  rw [← Hom.range_eq_top]
  apply eq_of_len le_top
  change Y.vol ≤ len (f.map ⊤)
  have r := g.rank f.ker
  rw [h, Cut.len_bot] at r
  have s := f.rank ⊤
  rw [top_inf_eq, len_top] at s
  cash [(g.map f.ker).len_le_vol]

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
  (v : K.Pl) (d : ℝ) (X : Coord s) {w u w' u' : ℝ}

lemma rad_surjective (p : Nat.Primes) (hw : u ≤ w) :
    Function.Surjective (H.rad X w u p) := by
  rcases le_total u 0 with h|h
  · rw [← Hom.range_eq_top]
    apply eq_of_len le_top
    rw [len_top, H.vol_T, max_eq_right h, mul_zero]
    exact Cut.len_nonneg _
  · obtain ⟨q,hq⟩ := exists_ne p
    apply onto_of_disjoint _ (H.rad X w (w-u) q)
      (H.rad_crt X hq.symm h (sub_nonneg.mpr hw) (by ring))
    rw [H.vol_T, H.vol_T, H.vol_T]
    cash

lemma rad_same (w : ℝ) (p : Nat.Primes) :
    H.rad X w w p = (H.T X w).id := by
  rw [Faceplate.rad, sub_self, Tbl.radix_zero, H.act_ident]

lemma rad_rad (p : Nat.Primes) (hw : u ≤ w) (hu : u' ≤ u) :
    (H.rad X u u' p).comp (H.rad X w u p) = H.rad X w u' p := by
  unfold Faceplate.rad
  rw [← H.act_mul w (Tbl.intg_radix _ _ _ _)
      (Tbl.price_radix _ _ _ (sub_nonneg.mpr hu))]
  symm
  apply H.act_congr
  rw [show w - u' = (w-u) + (u-u') by ring]
  exact Tbl.radix_add _ _ _ (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)

lemma rad_act {X Y : Coord s} {a : Tbl X Y ℂ}
    (p : Nat.Primes) (hw : u ≤ w) (heq : w - u = w' - u') (ha : a.Price K (w - w')) :
    (H.rad Y w' u' p).comp (H.act w w' a) =
      (H.act u u' a).comp (H.rad X w u p) := by
  have h' : a.Price K (u - u') := ha.mono (by cash)
  unfold Faceplate.rad
  rw [← H.act_mul w ha.intg
      (Tbl.price_radix _ _ _ (by cash : 0 ≤ w' - u')),
    ← H.act_mul w (Tbl.intg_radix _ _ _ _) h', heq, Tbl.radix_mul]

lemma rad_comm (p q : Nat.Primes) (hw : u ≤ w) (hw' : w' ≤ w) (heq : w - u = w' - u') :
    (H.rad X w' u' p).comp (H.rad X w w' q) =
      (H.rad X u u' q).comp (H.rad X w u p) := by
  refine (H.rad_act p hw heq (Tbl.price_radix _ X q (sub_nonneg.mpr hw'))).trans ?_
  rw [show w - w' = u - u' by cash]

lemma radL_same (w : ℝ) (p : Nat.Primes) :
    H.radL v d X w w p = (H.TL v d X w).id := by
  rw [Faceplate.radL, sub_self, Tbl.radix_zero, H.actL_ident]

lemma radL_radL (p : Nat.Primes) (hw : u ≤ w) (hu : u' ≤ u) :
    (H.radL v d X u u' p).comp (H.radL v d X w u p) = H.radL v d X w u' p := by
  unfold Faceplate.radL
  rw [← H.actL_mul v d w (Tbl.intg_radix _ _ _ _)
      (Tbl.price_radix _ _ _ (sub_nonneg.mpr hu))]
  symm
  apply H.actL_congr
  rw [show w - u' = (w-u) + (u-u') by ring]
  exact Tbl.radix_add _ _ _ (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)

lemma radL_actL {X Y : Coord s} {a : Tbl X Y ℂ}
    (p : Nat.Primes) (hw : u ≤ w) (heq : w - u = w' - u') (ha : a.Price K (w - w')) :
    (H.radL v d Y w' u' p).comp (H.actL v d w w' a) =
      (H.actL v d u u' a).comp (H.radL v d X w u p) := by
  have h' : a.Price K (u - u') := ha.mono (by cash)
  unfold Faceplate.radL
  rw [← H.actL_mul v d w ha.intg
      (Tbl.price_radix _ _ _ (by cash : 0 ≤ w' - u')),
    ← H.actL_mul v d w (Tbl.intg_radix _ _ _ _) h', heq, Tbl.radix_mul]

lemma radL_comm (p q : Nat.Primes) (hw : u ≤ w) (hw' : w' ≤ w) (heq : w - u = w' - u') :
    (H.radL v d X w' u' p).comp (H.radL v d X w w' q) =
      (H.radL v d X u u' q).comp (H.radL v d X w u p) := by
  refine (H.radL_actL v d p hw heq (Tbl.price_radix _ X q (sub_nonneg.mpr hw'))).trans ?_
  rw [show w - w' = u - u' by cash]

lemma radL_surjective (p : Nat.Primes) (hw : u ≤ w) :
    Function.Surjective (H.radL v d X w u p) :=
  H.spec_surjective_of_surjective d (K.wt_pos v) (H.rad_surjective X p hw)

lemma len_prim (w : ℝ) (p : Nat.Primes) (t : ℝ) :
    len (H.prim X w p t) = X.vol K * max (min t w) 0 := by
  unfold Faceplate.prim
  have r := (H.rad X w (w - max t 0) p).rank ⊤
  have hw : w - max t 0 ≤ w := by cash
  have h : (H.rad X w (w - max t 0) p).map ⊤ = ⊤ :=
    Hom.range_eq_top.mpr (H.rad_surjective X p hw)
  rw [h, len_top, len_top, H.vol_T, H.vol_T, top_inf_eq] at r
  rw [show max (min t w) 0 = max w 0 - max (w - max t 0) 0 by cash, mul_sub]
  exact eq_sub_of_add_eq' r

lemma cost_prim (w : ℝ) (p : Nat.Primes) (t : ℝ) :
    H.cost (H.prim X w p t) = 0 :=
  le_antisymm ((H.cost_comap_le _ ⊥).trans (H.cost_bot _).le) (H.cost_nonneg _)

lemma spec_prim (w : ℝ) (p : Nat.Primes) (t : ℝ) :
    H.spec v d (H.prim X w p t) = (H.radL v d X w (w - max t 0) p).ker :=
  H.spec_ker d (K.wt_pos v) _

lemma ker_rad (p : Nat.Primes) (hw : u ≤ w) :
    (H.rad X w u p).ker = H.prim X w p (w - u) := by
  rw [Faceplate.prim, max_eq_left (sub_nonneg.mpr hw), sub_sub_cancel]

lemma prim_mono (w : ℝ) (p : Nat.Primes) : Monotone (H.prim X w p) := by
  intro t u h
  unfold Faceplate.prim
  rw [← H.rad_rad X p (u := w - max t 0) (u' := w - max u 0) (by cash) (by cash)]
  intro x hx
  rw [Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]

lemma prim_eq_top (p : Nat.Primes) {t : ℝ} (h : w ≤ t) :
    H.prim X w p t = ⊤ := by
  apply eq_of_len_eq le_top
  rw [H.len_prim, len_top, H.vol_T, min_eq_right h]

lemma prim_eq_bot (w : ℝ) (p : Nat.Primes) {t : ℝ} (h : t ≤ 0) :
    H.prim X w p t = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [H.len_prim, max_eq_right ((min_le_left _ _).trans h), Cut.len_bot, mul_zero]

lemma prim_isCompl {p q : Nat.Primes} (hp : p ≠ q) (w t : ℝ) :
    IsCompl (H.prim X w p t) (H.prim X w q (w - t)) := by
  have hd : H.prim X w p t ⊓ H.prim X w q (w - t) = ⊥ := by
    rcases le_total t 0 with ht|ht
    · rw [H.prim_eq_bot _ _ _ ht, bot_inf_eq]
    rcases le_total (w-t) 0 with ht'|ht'
    · rw [H.prim_eq_bot _ _ _ ht', inf_bot_eq]
    rw [Faceplate.prim, Faceplate.prim, max_eq_left ht, max_eq_left ht', sub_sub_cancel]
    exact H.rad_crt X hp ht' ht (by ring)
  refine ⟨disjoint_iff.mpr hd, codisjoint_iff.mpr (eq_of_len_eq le_top ?_)⟩
  have hv := len_val (H.prim X w p t) (H.prim X w q (w - t))
  rw [hd, Cut.len_bot, zero_add, H.len_prim, H.len_prim, ← mul_add] at hv
  rw [hv, len_top, H.vol_T]
  congr 1
  cash

lemma prim_disjoint {p q : Nat.Primes} {t : ℝ} (hp : p ≠ q) (h : t + u ≤ w) :
    Disjoint (H.prim X w p t) (H.prim X w q u) :=
  (H.prim_isCompl X hp w t).disjoint.mono_right (H.prim_mono _ _ _ (by cash))

lemma prim_exists_compl (w : ℝ) (p : Nat.Primes) (t : ℝ) :
    ∃ V, IsCompl (H.prim X w p t) V ∧ H.cost V = 0 := by
  obtain ⟨q,hq⟩ := exists_ne p
  exact ⟨_, H.prim_isCompl X hq.symm w t, H.cost_prim ..⟩

lemma act_map_prim {X Y : Coord s} {a : Tbl X Y ℂ} (p : Nat.Primes) (t : ℝ)
    (ha : a.Price K (w - w')) :
    (H.act w w' a).map (H.prim X w p t) ≤ H.prim Y w' p t := by
  have h : w - (w - max t 0) = w' - (w' - max t 0) := by ring
  unfold Faceplate.prim
  rw [Hom.map_le]
  intro x hx
  rw [Hom.mem_ker, ← Hom.comp_apply, H.rad_act p (by cash) h ha,
    Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]

lemma rad_comap_prim (p : Nat.Primes) (hw : u ≤ w) (t : ℝ) :
    (H.rad X w u p).comap (H.prim X u p t) = H.prim X w p (w - u + max t 0) := by
  unfold Faceplate.prim
  rw [max_eq_left (by cash : 0 ≤ w - u + max t 0),
    show w - (w - u + max t 0) = u - max t 0 by ring,
    ← H.rad_rad _ _ hw (by cash : u - max t 0 ≤ u)]
  rfl

lemma rad_map_prim_same (p : Nat.Primes) (hw : u ≤ w) (t : ℝ) :
    (H.rad X w u p).map (H.prim X w p t) = H.prim X u p (t - (w - u)) := by
  rcases le_total (w-u) t with h|h
  · have e := H.rad_comap_prim X p hw (t - (w-u))
    rw [max_eq_left (sub_nonneg.mpr h), add_sub_cancel] at e
    rw [← e, Hom.map_comap_of_surjective (H.rad_surjective _ _ hw)]
  · rw [H.prim_eq_bot _ _ _ (sub_nonpos.mpr h), ← le_bot_iff, Hom.map_le]
    change _ ≤ (H.rad X w u p).ker
    rw [H.ker_rad _ _ hw]
    exact H.prim_mono _ _ _ h

lemma rad_map_prim_ne {p q : Nat.Primes} (hp : p ≠ q) (hw : u ≤ w) (t : ℝ) :
    (H.rad X w u p).map (H.prim X w q t) = H.prim X u q t := by
  apply eq_of_len
  · exact H.act_map_prim q t (Tbl.price_radix _ _ _ (sub_nonneg.mpr hw))
  · apply le_trans _ (len_mono ((H.rad X w u p).map_mono
      (H.prim_mono X w q (min_le_left t u))))
    have hr := (H.rad X w u p).rank (H.prim X w q (min t u))
    rw [H.ker_rad _ _ hw, (H.prim_disjoint X hp.symm (by cash)).eq_bot, Cut.len_bot, add_zero] at hr
    rw [hr, H.len_prim, H.len_prim, min_eq_left ((min_le_right t u).trans hw)]

lemma rad_map_prim (p q : Nat.Primes) (hw : u ≤ w) (t : ℝ) :
    (H.rad X w u p).map (H.prim X w q t) =
      H.prim X u q (if p = q then t - (w - u) else t) := by
  split
  · subst q; exact H.rad_map_prim_same X p hw t
  · exact H.rad_map_prim_ne X ‹_› hw t

lemma radL_send (k : ℕ) (X : Coord s) (p : Nat.Primes) (hw : u ≤ w) :
    (H.radL v d X w u p).comp (H.send v d k X w) =
      (H.send v d k X u).comp (H.onD v d k (Tbl.radix X ℂ p (w-u))) :=
  (H.send_comp_onD _ _ _ (Tbl.price_radix _ _ _ (sub_nonneg.mpr hw))).symm

lemma send_slot_le_spec_prim {v : K.Pl} {d : ℝ} {k : ℕ} {B : Box}
    (w : ℝ) (A : Finset K.Gal) {t : ℝ}
    (he : Enough v.1 k B d)
    (hd : d < (t - B.h * logp v.1) * B.band.lower) :
    (H.send v d k X w).map (H.slot v d k X B A) ≤ H.spec v d (H.prim X w v.1 t) := by
  rw [H.spec_prim, Hom.map_le]
  intro x hx
  have hd' : d < (max t 0 - B.h * logp v.1) * B.band.lower :=
    hd.trans_le (mul_le_mul_of_nonneg_right (by cash) B.band.lower_pos.le)
  rw [Hom.mem_ker, ← Hom.comp_apply, H.radL_send _ _ _ _ _ (by cash), sub_sub_cancel,
    Hom.comp_apply, Hom.mem_ker.mp (H.slot_radix_null X A he hd' hx), map_zero]

end OAI.NumberTheory.BSD.C02.Hub
