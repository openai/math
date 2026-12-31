module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Seats
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Offset
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Cards
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowGrowth

/-!
# Purse geometry of stamps; low-degree vanishing by cold axes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

open Fabric
open scoped Classical

lemma hbc_mono : Monotone (HB.const I) :=
  fun _ _ h => ((HB.draw_const ..).le (HB.draw_const ..)).mpr
    (Filter.Eventually.of_forall fun _ _ => h)

lemma hbc_le (a : ℝ) (n : ℕ) :
    HB.const I a ≤ HB.natScale ^ (n+1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt a
  apply (hbc_mono hk.le).trans
  rw [map_natCast]
  calc
    _ ≤ HB.natScale := by simpa using (HB.one_pico_natScale (I:=I)).bound k
    _ ≤ _ := by simpa using pow_le_pow_right₀ (HB.natScale_ge_one (I:=I)) (show 1 ≤ n+1 by omega)

structure Purse (p : Panel K) (v : Poles K) (x : ℕ) (d : HD I K) : Prop where
  flat : d.2 = 0
  side (y) : y ≠ x → (p.bed I).w d y = HB.const I (width p.b v y)
  broke : (p.bed I).w d x ≤ 0

variable {p : Panel K} {v : Poles K} {x : ℕ}

lemma w_charge (p : Panel K) (v : Poles K) (i) :
    (p.bed I).w (charge I v) i = HB.const I (width p.b v i) := by
  rw [width, map_add]
  unfold charge
  rw [AddMonoidHom.coe_comp, Function.comp_apply, Bed.w_rect]
  exact congrArg (HB.const I (p.b i) + ·) (HP.width_const _)

lemma w_stamp (p : Panel K) (v : Poles K) (x) (a : HB I) (i) :
    (p.bed I).w (offset I v (-pike S x a)) i =
      HB.const I (width p.b v i) - if x = i then S.card * a else 0 := by
  rw [offset_apply, ← sub_eq_add_neg, Bed.w_sub, w_charge, pike,
    Bed.shift_mark, Finsupp.single_apply, ← HP.width_stamp (K:=K)]
  rfl

private lemma available (hs : S.Nonempty) {a : HB I} (ha : 0 ≤ a) :
    a ≤ S.card * a := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 1 ≤ S.card from hs.card_pos)
  rw [hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ha)

lemma purse (hs : S.Nonempty) {a : HB I} (ha : 0 ≤ a)
    (cost : HB.const I (width p.b v x) ≤ a) :
    Purse p v x (offset I v (-pike S x a)) where
  flat := by simp [pike, charge_snd]
  side y h := by rw [w_stamp, ite_eq_right h.symm, sub_zero]
  broke := by
    rw [w_stamp, ite_eq_left rfl]
    exact sub_nonpos.mpr (cost.trans (available hs ha))

lemma purse_nest (hs : S.Nonempty) (n) :
    Purse p v x (nest S (offset I v) x n) :=
  purse hs (pow_nonneg HB.natScale_nonneg _) (hbc_le ..)

lemma purse_nest_head (hs : S.Nonempty) (n) (a) :
    HB.const I a ≤ headroom (p.bed I) false (nest S (offset I v) x n) x := by
  rw [headroom, nest, depth, w_stamp, ite_eq_left rfl]
  change _ ≤ -_ - 0
  rw [sub_zero, AddMonoidHom.id_apply, neg_sub, le_sub_iff_add_le, ← map_add]
  exact (hbc_le ..).trans (available hs (pow_nonneg HB.natScale_nonneg _))

lemma purse_glimpse (hs : (S.erase Arc.archPin).Nonempty) {δ : ℝ} (h0 : 0 ≤ δ)
    (cost : width p.b v x ≤ δ) :
    Purse p v x (glimpse S (offset I v) x δ) := by
  simp only [glimpse, Arc.float, Arc.stock, map_zero, HP.stamp_zero, sub_zero]
  exact purse hs (by simpa using hbc_mono (I:=I) h0) (hbc_mono cost)

end OAI.NumberTheory.Langlands.BlochKato.TP.REC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)}

open Fabric

variable {p : Panel K} {v : Poles K} {x y z : ℕ} {n : ℕ}
  {e f : Seam K} {a d : HD I K} {L : Finset ℕ}

def burden (p : Panel K) (v : Poles K) (y : ℕ) : ℝ :=
  width p.b v y + 1

private def credit (p : Panel K) (v : Poles K) (y : ℕ) : HB I :=
  -HB.const I (width p.b v y)

private abbrev Loss (F : Fabric R (HD I K)) (p : Panel K) (v : Poles K) (x : ℕ)
    (a : HD I K) (L : Finset ℕ) (h : ℝ) :=
  F.Stock (p.bed I) (hRoad I K) false Set.univ (credit p v) x ∅ (-a) L ∅ (HB.const I h)

private lemma bid_card (he : width p.b v y < (turn e).mass) :
    ∃ h : ℝ, Bid (p.bed I) false Set.univ x y
      (-(HS.const I e)) (HB.const I h) (credit p v y) := by
  obtain ⟨a,j⟩ := p.P.allows (turn e) (sub_pos.mpr he)
  have hg : p.P.HAllows (-(HS.const I e)) (HB.const I a)
      (HB.const I ((turn e).mass - width p.b v y)) := by
    simpa only [← HS.turn_const, turn_turn] using j.lift (I:=I.idx) |>.flip.neg
  refine ⟨a - e.mass, _,_,hg.nonneg,hg.flip.nonneg,fun _ _ => ⟨hg,hg.flip⟩,?_,?_⟩
  · simp [Panel.bed, polarity]
  · simp [credit, Panel.bed, polarity, sub_eq_neg_add]

variable (ok : (p.bed I).OK)

include ok in
private lemma cost_card (xy : x ≠ y) (he : width p.b v y < (turn e).mass) :
    ∃ h, Loss F p v x (arc x y e) {y} h := by
  obtain ⟨h,b⟩ := bid_card (p:=p) (x:=x) (I:=I) he
  refine ⟨h,?_⟩
  unfold Loss arc
  rw [← map_neg]
  exact Stock.free ok xy b (fun _ => le_rfl)

private lemma Heavy.spare (he : Heavy (burden p v y) e) : width p.b v y < (turn e).mass :=
  (lt_add_one _).trans_le he.leaf

lemma hdr (p : Panel K) (d : HD I K) (x : ℕ) :
    headroom (p.bed I) false d x = -(p.bed I).w d x := sub_zero _

variable [ForestTheorem] (l : F.Loom (p.bed I) (hRoad I K))

include l

private lemma freeze (w : Purse p v x d) {h : ℝ} (loss : Loss F p v x a L h)
    (price : HB.const I h ≤ headroom (p.bed I) false d x)
    (ix : Finset ℕ)
    (extra : ∀ y ∈ ix, y ≠ x → y ∉ L → width p.b v y = 0)
    {m : ℤ} (hm : m ≤ ix.card) : (F.slot ∅ (d-a)).AtLeast m := by
  rw [sub_eq_add_neg]
  refine loss.lower l.bounds d w.flat ix (Set.subset_univ _) m (by simpa) price ?_ ?_
  · intro i _ hi
    rw [hdr,w.side i (ne_of_mem_of_not_mem hi loss.fresh)]
    exact le_rfl
  · intro i hi h1 h2
    rw [hdr,w.side i h1,extra i hi h1 h2,map_zero,neg_zero]

lemma freeze_zero (w : Purse p v x d) (xz : x ≠ z) (hz : width p.b v z = 0) :
    (F.slot ∅ d).AtLeast 2 := by
  rw [← sub_zero d]
  refine freeze l w (h:=0) (L:=∅) ?_ ?_ {x,z} ?_ (by simp [xz])
  · unfold Loss
    rw [neg_zero,map_zero]
    exact Stock.nil l.ok
  · rw [map_zero,hdr]
    exact neg_nonneg.mpr w.broke
  · simp [hz]

lemma freeze_mass (xy : x ≠ y) (he : width p.b v y < (turn e).mass) (w : Purse p v x d)
    (deep : ∀ a, HB.const I a ≤ headroom (p.bed I) false d x) :
    (F.slot ∅ (d - arc x y e)).AtLeast 2 := by
  obtain ⟨_,u⟩ := cost_card (F:=F) l.ok xy he
  exact freeze l w u (deep _) {x,y} (by simp) (by simp [xy])

lemma freeze_deep (xy : x ≠ y) (he : Heavy (burden p v y) e) (w : Purse p v x d)
    (deep : ∀ a, HB.const I a ≤ headroom (p.bed I) false d x) :
    (F.slot ∅ (d - arc x y e)).AtLeast 2 :=
  freeze_mass l xy he.spare w deep

variable (hs : S.Nonempty)

include hs

lemma freeze_one (xy : x ≠ y) (he : Heavy (burden p v y) e) :
    (F.slot ∅ (nest S (offset I v) x n - arc x y e)).AtLeast 2 :=
  freeze_deep l xy he (purse_nest hs n) (purse_nest_head hs n)

lemma freeze_one_zero (xy : x ≠ y) (he : Heavy (burden p v y) e)
    (xz : x ≠ z) (yz : y ≠ z) (hz : width p.b v z = 0) :
    (F.slot ∅ (nest S (offset I v) x n - arc x y e)).AtLeast 3 := by
  obtain ⟨a,u⟩ := cost_card (F:=F) l.ok xy he.spare
  exact freeze l (purse_nest hs n) u (purse_nest_head hs ..) {x,y,z} (by simp [hz])
    (by simp [xy,xz,yz])

lemma freeze_two (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (he : Heavy (burden p v y) e) (hf : Heavy (burden p v z) f) :
    (F.slot ∅ (nest S (offset I v) x n - arc x y e - arc x z f)).AtLeast 3 := by
  obtain ⟨a,u⟩ := cost_card (F:=F) l.ok xy he.spare
  obtain ⟨b,t⟩ := cost_card (F:=F) l.ok xz hf.spare
  rw [sub_sub]
  refine freeze l (purse_nest hs n) (h:=a+b) (L:={z,y}) ?_
    (purse_nest_head hs ..) {x,y,z} (by simp) (by simp [xy,xz,yz])
  unfold Loss
  rw [neg_add,map_add]
  exact u.add_free t (by simpa using yz.symm)

omit hs
open Filter
open scoped Classical NNReal

lemma freeze_glimpse (hs' : (S.erase Arc.archPin).Nonempty)
    (xy : x ≠ y) (he : Heavy (burden p v y) e) :
    ∀ᶠ δ : ℝ≥0 in atTop,
      (F.slot ∅ (glimpse S (offset I v) x δ - arc x y e)).AtLeast 2 := by
  obtain ⟨a,u⟩ := cost_card (F:=F) l.ok xy he.spare
  filter_upwards [eventually_ge_atTop (width p.b v x).toNNReal,
    eventually_ge_atTop (a + width p.b v x).toNNReal] with δ h k
  rw [Real.toNNReal_le_iff_le_coe] at h k
  refine freeze l (purse_glimpse hs' δ.coe_nonneg h) u ?_ {x,y} (by simp)
    (by simp [xy])
  rw [hdr]
  simp only [glimpse, Arc.float, Arc.stock, map_zero, HP.stamp_zero, sub_zero]
  change _ ≤ -(p.bed I).w (offset I v (-pike (S.erase Arc.archPin) x (HB.const I δ))) x
  rw [w_stamp, ite_eq_left rfl, neg_sub, le_sub_iff_add_le, ← map_add]
  exact (hbc_mono k).trans (available hs' (by simpa using hbc_mono (I:=I) δ.coe_nonneg))

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
