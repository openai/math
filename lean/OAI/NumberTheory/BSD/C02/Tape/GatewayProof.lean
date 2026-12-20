module

public import OAI.NumberTheory.BSD.C02.Tape.Gateway
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.BSD.C02.Model.LatBasic
import OAI.NumberTheory.RankCircuits.Place.Weak
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.C02.Tape.Expand
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
public import OAI.NumberTheory.BSD.C02.Entropy.ActiveAPI
public import OAI.NumberTheory.BSD.C02.Model.CrossFacts
public import OAI.NumberTheory.BSD.C02.Model.MatrixFacts
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02

open Filter Classical RankCircuits

variable {s : Scale} {K : NF} {X Y Z : Coord s}

namespace Tbl

def tol (v : K.Pl) (k : ℕ) (n : ℕ+) : ℝ :=
  ((v.1.val : ℝ) ^ (n.val * k))⁻¹

lemma tol_pos (v : K.Pl) (k : ℕ) (n : ℕ+) : 0 < tol v k n := by
  unfold tol
  have := v.1.property.pos
  positivity

lemma padAV_apply {p : Nat.Primes} (w : FinEmb K p) (a : K) : padAV w a = ‖w a‖ :=
  Place.fin_abs _ _

lemma weak_one (p : Nat.Primes) (a : K) {r : ℝ} (hr : 0 < r) :
    ∃ x : K, IsIntegral ℤ x ∧ ∀ w : FinEmb K p, ‖w a‖ ≤ 1 → ‖w x - w a‖ ≤ r := by
  obtain ⟨x,hx⟩ := weak_int (fun w : FinEmb K p => if ‖w a‖ ≤ 1 then a else 0)
    (fun _ _ h => by rw [← padAV_apply, ← padAV_apply, h])
    (fun _ => by split; assumption; simp)
    (fun _ => r) (fun _ => hr)
  exact ⟨x, x.property, fun w h => by simpa only [ite_eq_left h] using (hx w).le⟩

lemma approx_entry (v : K.Pl) (k : ℕ) (n : ℕ+) (z : ℂ) :
    ∃ x : ℂ, (x ∈ K.field ∧ IsIntegral ℤ x) ∧
      (z ∈ K.field → IsIntegral ℤ z → x = z) ∧
      ∀ g : K.Gal, z ∈ K.field → ‖(v.twist g).lift z‖ ≤ 1 →
        ‖(v.twist g).lift (x - z)‖ ≤ tol v k n := by
  by_cases hz : z ∈ K.field
  swap
  · exact ⟨0, ⟨zero_mem _, isIntegral_zero⟩, by simp [hz], by simp [hz]⟩
  by_cases hi : IsIntegral ℤ z
  · exact ⟨z, ⟨hz,hi⟩, fun _ _ => rfl, by simp [(tol_pos v k n).le]⟩
  let a : K := ⟨z,hz⟩
  obtain ⟨x,hxi,hx⟩ := weak_one v.1 a (tol_pos v k n)
  refine ⟨x, ⟨x.property, (K.isIntegral_coe x).mpr hxi⟩, by simp [hi],
    fun g _ hb => ?_⟩
  change ‖(v.twist g).lift a‖ ≤ 1 at hb
  change ‖(v.twist g).lift ((x : K) - (a : ℂ))‖ ≤ _
  rw [map_sub, (v.twist g).lift_coe, (v.twist g).lift_coe]
  rw [(v.twist g).lift_coe] at hb
  exact hx (v.twist g).2 hb

def fixup (v : K.Pl) (k : ℕ) (a : Tbl X Y ℂ) : Tbl X Y ℂ :=
  fun n => (a n).map fun z => (approx_entry v k n z).choose

lemma intg_fixup (v : K.Pl) (k : ℕ) (a : Tbl X Y ℂ) : (a.fixup v k).Intg K :=
  ⟨.of_forall fun n i j => (approx_entry v k n (a n i j)).choose_spec.1.1,
   .of_forall fun n i j => (approx_entry v k n (a n i j)).choose_spec.1.2⟩

lemma fixup_eq (v : K.Pl) (k : ℕ) {a : Tbl X Y ℂ} (ha : a.Intg K) :
    ∀ᶠ n in divF, a.fixup v k n = a n := by
  filter_upwards [ha.based, ha.isIntegral] with n h h'
  exact Matrix.ext fun i j =>
    (approx_entry v k n (a n i j)).choose_spec.2.1 (h i j) (h' i j)

def Close (v : K.Pl) (k : ℕ) (a b : Tbl X Y ℂ) : Prop :=
  ∀ᶠ n in divF, ∀ i j, ‖v.lift (a n i j - b n i j)‖ ≤ tol v k n

variable {v : K.Pl} {k : ℕ} {a b c : Tbl X Y ℂ}

lemma close_fixup (k : ℕ) {g : K.Gal} (ha : a.Local (v.twist g)) :
    Close (v.twist g) k (a.fixup v k) a := by
  filter_upwards [ha.based, ha.bound] with n h h' i j
  exact (approx_entry v k n (a n i j)).choose_spec.2.2 g (h i j) (h' i j)

lemma Close.tri (ha : Close v k a c) (hb : Close v k b c) : Close v k a b := by
  filter_upwards [ha,hb] with n ha hb i j
  rw [← sub_sub_sub_cancel_right _ _ (c n i j), map_sub, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  exact max_le (ha i j) (by rw [norm_neg]; exact hb i j)

lemma Close.add {a' b' : Tbl X Y ℂ} (ha : Close v k a a') (hb : Close v k b b') :
    Close v k (a+b) (a'+b') := by
  filter_upwards [ha,hb] with n ha hb i j
  simp only [Pi.add_apply, Matrix.add_apply]
  rw [add_sub_add_comm, map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ha i j) (hb i j))

lemma Close.mul {a' : Tbl X Y ℂ} {b b' : Tbl Y Z ℂ}
    (ha : Close v k a a') (hb : Close v k b b') (ha' : a.Local v) (hb' : b'.Local v) :
    Close v k (a.mul b) (a'.mul b') := by
  filter_upwards [ha,hb,ha'.bound,hb'.bound] with n ha hb ha' hb' i j
  simp only [mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, map_sum]
  induction Finset.univ (α := Y n) using Finset.induction_on with
  | empty => simp [(tol_pos v k n).le]
  | @insert z _ hz ih =>
    rw [Finset.sum_insert hz]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ih)
    rw [← sub_add_sub_cancel _ (a n i z * b' n z j), ← _root_.mul_sub,
      ← _root_.sub_mul, map_add, map_mul, map_mul]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ha' i z)).trans (hb z j)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hb' z j)).trans (ha i z)

end Tbl

open ShaFiniteness HeckeWeil.AR

namespace Atlas

variable {C : ℝ} (P : Atlas C s K)

abbrev digi (v : K.Pl) (d : ℝ) (k : ℕ) (a : Tbl X Y ℂ) :=
  (P.L v d).map ((a.expand K K).dmap (.digit v.1 k))

abbrev plate : Faceplate s K where
  toFullPages := P.toFullPages
  slot v d k X B A := (P.stencil v).cut d ((P.tower v).slot le_rfl X k B A d)
  onD v d k _ _ a := P.digi v d k (a.fixup v k)

variable (v : K.Pl) (d : ℝ) (k : ℕ) {a b : Tbl X Y ℂ}

lemma digi_congr (h : ∀ᶠ n in divF, a n = b n) :
    P.digi v d k a = P.digi v d k b :=
  (P.L v d).map_congr (Tbl.dmap_congr _ (Tbl.expand_congr K K h))

lemma onD_congr (h : ∀ᶠ n in divF, a n = b n) :
    P.plate.onD v d k a = P.plate.onD v d k b :=
  P.digi_congr v d k (h.mono fun _ he => by simp only [Tbl.fixup, he])

lemma onD_intg (ha : a.Intg K) : P.plate.onD v d k a = P.digi v d k a :=
  P.digi_congr v d k (Tbl.fixup_eq v k ha)

lemma digi_add (ha : a.Intg K) (hb : b.Intg K) :
    P.digi v d k (a + b) = P.digi v d k a + P.digi v d k b :=
  ((P.L v d).map_congr (Tbl.dmap_congr (b := a.expand K K + b.expand K K) _
    (Tbl.expand_add ha hb le_rfl))).trans <| by
    rw [Tbl.dmap_add, (P.L v d).map_add (Tbl.quasi_dmap ..) (Tbl.quasi_dmap ..)]

lemma digi_mul {b : Tbl Y Z ℂ} (ha : a.Intg K) (hb : b.Intg K) :
    P.digi v d k (a.mul b) = (P.digi v d k b).comp (P.digi v d k a) :=
  ((P.L v d).map_congr (Tbl.dmap_congr (b := (a.expand K K).mul (b.expand K K)) _
    (Tbl.expand_mul ha hb))).trans <| by
    rw [Tbl.dmap_mul, (P.L v d).map_comp (Tbl.quasi_dmap ..) (Tbl.quasi_dmap ..)]

lemma onD_ident (X : Coord s) :
    P.plate.onD v d k (Tbl.ident X ℂ) = (P.plate.D v d k X).id := by
  rw [P.onD_intg v d k (Tbl.intg_ident ..)]
  exact ((P.L v d).map_congr (Tbl.dmap_congr _ (Tbl.expand_ident K X))).trans <| by
    rw [Tbl.dmap_ident, (P.L v d).map_id]

lemma onD_radix (X : Coord s) (p : Nat.Primes) (t : ℝ) :
    P.plate.onD v d k (Tbl.radix X ℂ p t) =
      (P.L v d).map ((Tbl.radix (X.base K) ℤ p t).dmap (.digit v.1 k)) := by
  rw [P.onD_intg v d k (Tbl.intg_radix ..)]
  exact (P.L v d).map_congr (Tbl.dmap_congr _ (Tbl.expand_radix K X p t))

variable {v}

lemma onD_radix_inj (X : Coord s) {p : Nat.Primes} (hp : p ≠ v.1) (t : ℝ) :
    Function.Injective (P.plate.onD v d k (Tbl.radix X ℂ p t)) := by
  rw [onD_radix]
  apply (P.L v d).map_injective
  exact (Tbl.quasi_dmap ..).onto (fun n =>
    Tbl.dmap_radix_surjective _ _ _ _ n ((primes_coprime hp).pow_right _))

open ShaFiniteness.Stage.Obj

variable {d k} {B : Box}

lemma slot_def (v d k X B A) :
    P.plate.slot v d k X B A =
      (P.stencil v).cut d ((P.tower v).slot le_rfl X k B A d) := rfl

lemma len_neg (h : d ≤ 0) {U : HeckeWeil.Ent.Reg s.ent} (X : (P.L v d).Cut U) :
    len X = 0 := by
  have h' := len_mono (le_top (a := X))
  rw [len_top, P.vol_L, max_eq_right h, zero_mul] at h'
  exact le_antisymm h' (len_nonneg _)

lemma eq_neg (h : d ≤ 0) {U : HeckeWeil.Ent.Reg s.ent} {X Y : (P.L v d).Cut U} : X = Y :=
  (eq_of_len_eq le_top (by rw [P.len_neg h X, P.len_neg h])).trans
    (eq_of_len_eq le_top (by rw [P.len_neg h Y, P.len_neg h])).symm

lemma len_slot [SlotFacts] (X) (A) (he : Enough v.1 k B d) :
    len (P.plate.slot v d k X B A) = max d 0 * (X.mult * A.card * B.m) := by
  rcases le_total d 0 with h|h
  · rw [P.len_neg h, max_eq_right h, zero_mul]
  · rw [slot_def, max_eq_left h]
    rw [(P.stencil v).len_cut ((P.tower v).anchor_le_slot ..),
      (P.tower v).col_slot le_rfl X A h he]
    ring

lemma send_slot_inj [ActiveAPI] [SlotFacts] (X) (A) {w : ℝ}
    (he : Enough v.1 k B d)
    (ha : B.h * logp v.1 ≤ w) :
    P.plate.slot v d k X B A ⊓ (P.plate.send v d k X w).ker = ⊥ := by
  rcases le_total d 0 with h|h
  · exact P.eq_neg h
  have e : len ((P.plate.send v d k X w).map (P.plate.slot v d k X B A)) =
      d * X.mult * A.card * B.m :=
    (P.stencil v).active le_rfl X (.standard w) h _ A he
      (by rw [Modulus.standard_w]; exact le_max_of_le_left ha)
  rw [Hom.len_map, gap, P.len_slot _ _ he, max_eq_left h] at e
  symm
  refine eq_of_len_eq bot_le ?_
  rw [len_bot]
  linear_combination e

lemma parts_apart {u : Finset Band} {x t : ℝ}
    (ht : 0 < t) (hp : Band.Parts u x (x + t))
    (i : Band) (hi : i ∈ u) (j : Band) (hj : j ∈ u) (hne : i ≠ j) (m : ℤ) :
    i.Apart (j.shift (m*t)) := by
  rcases lt_trichotomy m 0 with hm|hm|hm
  · right
    rw [Band.shift_hi]
    have hl : (m : ℝ) * t ≤ -1 * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ -1 by omega)) ht.le
    cash only [hl, (hp.bounds hj).2, (hp.bounds hi).1]
  · subst m; simpa using hp.apart hi hj hne
  · left
    rw [Band.shift_lo]
    have hl : 1 * t ≤ (m : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ m by omega)) ht.le
    cash only [hl, (hp.bounds hj).1, (hp.bounds hi).2]

lemma send_period [ActiveAPI] [SlotFacts] (X) {u : Finset Band} {x h w : ℝ}
    (hp : Band.Parts u x (x + logp v.1))
    (hh : 0 < h) (hw : h * logp v.1 = w)
    (he : ∀ I ∈ u, Enough v.1 k ⟨I,h,hh⟩ d) :
    (⨆ I ∈ u, (P.plate.send v d k X w).map
      (P.plate.slot v d k X ⟨I,h,hh⟩ Finset.univ)) = ⊤ := by
  rcases le_total d 0 with hd|hd
  · exact P.eq_neg hd
  rw [← Finset.sup_eq_iSup]
  apply eq_of_len_eq le_top
  have hw' : 0 ≤ w := hw ▸ (mul_pos hh (logp_pos _)).le
  refine ((P.stencil v).active_family le_rfl X (.standard w) hd u
      (fun I => ⟨I,h,hh⟩) (fun _ => Finset.univ) he (fun _ _ => ?_)
      ((P.tower v).col_inf_slot le_rfl X k u (fun I => ⟨I,h,hh⟩)
        (fun _ => Finset.univ) d (parts_apart (logp_pos _) hp))).trans ?_
  · rw [Modulus.standard_w]
    exact le_max_of_le_left hw.le
  · rw [← Finset.mul_sum, hp.sum_m, add_sub_cancel_left, hw, Finset.card_univ, K.card_gal]
    rw [len_top, P.vol_L, X.tape_rate, max_eq_left hw', max_eq_left hd]
    ring

lemma slot_split [CrossFacts] (X) {F : NF}
    (hF : F ≤ K) (hu : Unram F v.1) :
    P.plate.slot v d k X B Finset.univ =
      ⨆ g : F.Gal, P.plate.slot v d k X B ((Tint.mk F g).colors hF) := by
  simp only
  rw [(P.tower v).slot_split_tint hF hu, (P.stencil v).cut_finset_inf _
    (fun _ _ => (P.tower v).anchor_le_slot ..), Finset.sup_eq_iSup]
  simp

lemma slot_cross [CrossFacts] (X) {B' : Box} {F : NF}
    (hF : F ≤ K) (hu : Unram F v.1)
    (g : F.Gal) (i : ℤ)
    (hb : B'.band = B.band.shift (i * logp v.1))
    (hd : d ≤ logp v.1 * min B.band.lower B'.band.lower * (B'.h - B.h)) :
    P.plate.slot v d k X B ((Tint.mk F g).colors hF) ≤
      P.plate.slot v d k X B'
        ((Tint.mk F (frobeniusAt (v.restrict hF).2 ^ (-i) * g)).colors hF) :=
  (P.stencil v).cut_antitone d ((P.tower v).slot_cross_tint hF hu X k g B B' d i hb
    (by rw [mul_assoc, mul_comm]; exact hd))

variable {A : Finset K.Gal}

lemma map_slot {Z : Coord s} (f : Tbl (X.base K) Z ℤ) :
    ((P.L v d).map (f.dmap (.digit v.1 k))).map (P.plate.slot v d k X B A) =
      (P.stencil v).cut d (((P.tower v).slot le_rfl X k B A d).comap f) := by
  rcases le_total d 0 with hd|hd
  · exact P.eq_neg hd
  exact (P.stencil v).map_cut hd f _ ((P.tower v).anchor_le_slot ..)

section

variable [MatrixFacts]

lemma maps_slot (a : Tbl X Y ℂ) :
    (P.plate.onD v d k a).map (P.plate.slot v d k X B A) ≤ P.plate.slot v d k Y B A :=
  (P.map_slot ((a.fixup v k).expand K K)).trans_le <|
    (P.stencil v).cut_antitone d
      ((P.tower v).slot_expand_self k B d A (Tbl.intg_fixup ..))

lemma digi_close (ha : a.Intg K) (hb : b.Intg K)
    (h : ∀ g ∈ A, Tbl.Close (v.twist g) k a b)
    {x} (hx : x ∈ P.plate.slot v d k X B A) :
    P.digi v d k a x = P.digi v d k b x := by
  have hz : (P.digi v d k (a - b)).map (P.plate.slot v d k X B A) = ⊥ :=
    (P.map_slot (Tbl.expand K K (a - b))).trans <| by
      rw [(P.tower v).slot_expand_killed k B d (A := A) (ha.sub hb) h,
        (P.stencil v).cut_top]
  have e : P.digi v d k (a - b) x = 0 :=
    (Hom.gc _ _ _).mp hz.le hx
  calc
    _ = P.digi v d k (a - b + b) x := by rw [sub_add_cancel]
    _ = _ := by rw [P.digi_add v d k (ha.sub hb) hb, Hom.add_apply, e, zero_add]

lemma onD_add_slot (ha : a.DefinedAt v A) (hb : b.DefinedAt v A)
    {x} (hx : x ∈ P.plate.slot v d k X B A) :
    P.plate.onD v d k (a + b) x = P.plate.onD v d k a x + P.plate.onD v d k b x := by
  have ha' := a.intg_fixup v k
  have hb' := b.intg_fixup v k
  refine (P.digi_close (Tbl.intg_fixup ..) (ha'.add hb') (fun g hg => ?_) hx).trans ?_
  · exact (Tbl.close_fixup k ((ha g hg).add (hb g hg))).tri
      ((Tbl.close_fixup k (ha g hg)).add (Tbl.close_fixup k (hb g hg)))
  · rw [P.digi_add v d k ha' hb']
    rfl

lemma onD_mul_slot {b : Tbl Y Z ℂ} (ha : a.DefinedAt v A) (hb : b.DefinedAt v A)
    {x} (hx : x ∈ P.plate.slot v d k X B A) :
    P.plate.onD v d k (a.mul b) x = P.plate.onD v d k b (P.plate.onD v d k a x) := by
  have ha' := a.intg_fixup v k
  have hb' := b.intg_fixup v k
  refine (P.digi_close (Tbl.intg_fixup ..) (ha'.mul hb') (fun g hg => ?_) hx).trans ?_
  · exact (Tbl.close_fixup k ((ha g hg).mul (hb g hg))).tri
      ((Tbl.close_fixup k (ha g hg)).mul (Tbl.close_fixup k (hb g hg))
        (ha'.localAt _) (hb g hg))
  · rw [P.digi_mul v d k ha' hb']
    rfl

/-- The transfer carries a color-slot into the specialization constraint
for a subfield target. -/
lemma transfer_slot {c : Tint} (hc : c.F ≤ K) (ha : a.Price K 0) (w : ℝ) :
    ((P.L v d).map ((a.expand K c.F).run (.standard w) (.standard w))).map
        ((P.plate.send v d k X w).map (P.plate.slot v d k X B (c.colors hc))) ≤
      (P.stencil v).send d (.standard w) ((P.tower v).slot hc Y k B {c.g} d) := by
  have ha' : a.Price K (w-w) := by simpa
  rw [← Hom.comp_map, ← (P.L v d).send_dmap hc _ ha', Hom.comp_map, P.map_slot]
  refine Hom.map_mono _ ((P.stencil v).cut_antitone d ?_)
  exact (P.tower v).slot_expand hc k B d ha.intg (by simp)

lemma exists_cell (X : Coord s) {w : ℝ} {c : Tint}
    (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    ∃ U : (P.plate.T X w).Cut, len U = X.mass K B c ∧
      P.cost U ≤ ((X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) : WithTop ℝ) ∧
      ∀ (v : K.Pl) d k, Enough v.1 k B d →
        (P.plate.send v d k X w).map (P.plate.slot v d k X B (c.colors hc)) ≤ P.spec v d U := by
  obtain ⟨Y,a,ha,hm,ho⟩ := Tbl.exists_transfer hc X
  have hw0 := (mul_pos B.pos (Real.log_pos (by norm_num : (1:ℝ) < 2))).trans hw
  have ew : (Modulus.standard w).w = w := by rw [Modulus.standard_w, max_eq_left hw0.le]
  obtain ⟨V,hlen,hcost,hfit⟩ := P.packet ⟨c.F,hc,c.g,Y,B⟩ (.standard w) (by rw [ew]; exact hw)
  let f : HeckeWeil.Ent.Value (Y.tape c.F w) (X.tape K w) :=
    (a.expand K c.F).run (.standard w) (.standard w)
  have hi : Function.Injective (P.G.map f) := P.G.map_injective (ho _)
  have hs := Hom.surjective_of_injective hi (by
    rw [P.vol, P.vol, Coord.tape_rate, Coord.tape_rate, hm])
  have em : X.mass K B c = Y.mult * B.m := by
    rw [Coord.mass, Coord.vol, ← hm,
      mul_div_cancel_right₀ _ (by exact_mod_cast c.F.deg_pos.ne')]
  refine ⟨(P.G.map f).comap V, ?_, (P.cost_comap_le _ _).trans ?_, fun v d k he => ?_⟩
  · rw [← Hom.len_map_of_injective hi, Hom.map_comap_of_surjective hs, em]
    exact hlen
  · rw [em, mul_assoc Y.mult, B.m_mul_avg]
    rw [ew] at hcost
    exact hcost
  · rcases lt_or_ge 0 d with hd|hd
    · rw [P.spec_comap_of_surjective d (K.wt_pos v) hs]
      exact (Hom.gc _ _ _).mp ((P.transfer_slot hc ha w).trans (hfit v d hd k he))
    · exact (P.eq_neg hd).le

end

open Topology

variable (X A)

lemma radix_effect (v : K.Pl) (d : ℝ) (k : ℕ) (X : Coord s) (B : Box)
    (A : Finset K.Gal) (t : ℝ) :
    ∃ e : ℕ+ → ℕ, Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 (max t 0)) ∧
      (P.plate.onD v d k (Tbl.radix X ℂ v.1 t)).map (P.plate.slot v d k X B A) =
        (P.stencil v).cut d (((P.tower v).slot le_rfl X k B A d).comap
          (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n))) := by
  refine ⟨hrnd (t / logp v.1), ?_, ?_⟩
  · simpa only [Modulus.radix_val, Modulus.radix_w, Nat.cast_pow, Real.log_pow] using
      (Modulus.radix v.1 t).tendsto
  · rw [P.onD_radix, P.map_slot]
    simp only [Tbl.radix, Modulus.radix_val, Nat.cast_pow]

lemma slot_radix_null [SlotFacts] {t : ℝ}
    (hd : d < (t - B.h * logp v.1) * B.band.lower) :
    P.plate.slot v d k X B A ≤ (P.plate.onD v d k (Tbl.radix X ℂ v.1 t)).ker := by
  obtain ⟨e,h,effect⟩ := P.radix_effect v d k X B A t
  apply (Hom.gc _ _ _).mp
  rw [effect, (P.tower v).slot_killed le_rfl X k B A e h, (P.stencil v).cut_top]
  exact hd.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub (le_max_left ..) le_rfl) B.band.lower_pos.le)

lemma slot_radix_le [MatrixFacts] {B' : Box} {t : ℝ}
    (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
    (hd : d < (t - (B.h - B'.h) * logp v.1) * B.band.lower) :
    (P.plate.onD v d k (Tbl.radix X ℂ v.1 t)).map (P.plate.slot v d k X B A) ≤
      P.plate.slot v d k X B' A := by
  obtain ⟨e,h,effect⟩ := P.radix_effect v d k X B A t
  refine effect.trans_le ((P.stencil v).cut_antitone d
    ((P.tower v).slot_radix_le le_rfl X k A e h hb hh ?_))
  exact hd.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub (le_max_left ..) le_rfl) B.band.lower_pos.le)

lemma loss [SlotFacts] {t : ℝ} (he : Enough v.1 k B d) (ht : 0 ≤ t)
    (hd : (t + B.h * logp v.1) * B.band.upper < d) :
    len (P.plate.slot v d k X B A ⊓ (P.plate.onD v d k (Tbl.radix X ℂ v.1 t)).ker) =
      X.mult * A.card * B.M * t := by
  have hd' : 0 ≤ d := le_trans (mul_nonneg
    (add_nonneg ht (mul_nonneg B.pos.le (logp_pos _).le)) B.band.upper_pos.le) hd.le
  obtain ⟨e,h,effect⟩ := P.radix_effect v d k X B A t
  rw [max_eq_left ht] at h
  have hl := congrArg len effect
  have hanc := (P.tower v).anchor_le_slot le_rfl X k B A d
  rw [Hom.len_map, gap, (P.stencil v).len_cut (hanc.trans (Tower.Lat.le_comap_scalar ..)),
    (P.tower v).col_comap_slot le_rfl X A hd' he e h hd] at hl
  have heq : len (P.plate.slot v d k X B A) = _ := (P.stencil v).len_cut hanc
  rw [heq, sub_right_inj] at hl
  rw [hl]
  ring

def makeHub [SlotFacts] [CrossFacts] [MatrixFacts] [ActiveAPI] : Hub C s K where
  toFaceplate := P.plate
  quasi_write := fun _ _ {_ _} _ => Tbl.quasi_run ..
  act_ident := P.G.write_ident K
  act_congr w w' := P.G.write_congr K w w'
  act_add w w' := P.G.write_add w w'
  act_mul w := P.G.write_mul w
  rad_crt := P.G.write_crt K
  actL_ident v d := (P.L v d).write_ident K
  actL_congr v d w w' := (P.L v d).write_congr K w w'
  actL_add v d w w' := (P.L v d).write_add w w'
  actL_mul v d w := (P.L v d).write_mul w
  radL_crt v d := (P.L v d).write_crt K
  onD_ident := P.onD_ident
  onD_congr v d k := P.onD_congr v d k
  onD_add := fun v d k {_ _ _ _} ha hb => by
    rw [P.onD_intg v d k (ha.add hb), P.onD_intg v d k ha, P.onD_intg v d k hb]
    exact P.digi_add v d k ha hb
  onD_mul := fun v d k {_ _ _ _ _} ha hb => by
    rw [P.onD_intg v d k (ha.mul hb), P.onD_intg v d k ha, P.onD_intg v d k hb]
    exact P.digi_mul v d k ha hb
  onD_radix_inj := P.onD_radix_inj
  send_comp_onD := fun v d k {_ _ _ _ _} h => by
    rw [P.onD_intg v d k h.intg]
    exact (P.L v d).send_dmap le_rfl _ h
  len_slot := fun X _ A he => P.len_slot X A he
  slot_mono {v d k} X {_ _ _ _} _ hB hA :=
    (P.stencil v).cut_antitone d ((P.tower v).slot_anti le_rfl X k hB hA le_rfl)
  maps_slot := fun _ a _ => P.maps_slot a
  onD_add_slot := fun _ ha hb _ hx => P.onD_add_slot ha hb hx
  onD_mul_slot := fun _ ha hb _ hx => P.onD_mul_slot ha hb hx
  slot_split := fun X _ _ _ => P.slot_split X
  slot_cross := fun X _ _ _ _ _ => P.slot_cross X
  slot_radix_null := fun X _ A _ _ => P.slot_radix_null X A
  slot_radix_le := fun X _ _ A _ _ => P.slot_radix_le X A
  len_slot_radix_loss := fun X _ A => P.loss X A
  send_slot_inj := fun X _ A _ he => P.send_slot_inj X A he
  send_period := P.send_period
  exists_cell := fun X {_ _ _} hc hw => P.exists_cell X hc hw

end Atlas

public theorem hubAPI [SlotFacts] [CrossFacts] [MatrixFacts] [ActiveAPI] : HubAPI where
  hub A := ⟨A.makeHub, rfl⟩

end OAI.NumberTheory.BSD.C02
