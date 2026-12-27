module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Segment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DartsValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Ready

/-!
# Cohomological profile, intervals as kernels, and prices
-/

/-!
## The two tails

An interval is concentrated above the ceiling and has zero
sections below the floor defined by a safe fee. Spell out the dart
and apply forest concentration high via `Caption`, as for
whole spokes; use darkness of the cell low by a similar reading
through `Film`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes} {w : Offsets}
  {f : ℝ} {o : Ceiling}

abbrev arrow (D : Sheet C) (a : Spokes) (w : Offsets) : Dart :=
  ⟨D.ribbon a,D.ribbon (ground a w),blades a⟩

lemma Safe.high (hf : Safe D f a w) (hi : f ≤ Wide.deg o) :
    ((arrow D a w).data C).High o := by
  change max _ _ + _ ≤ _
  rw [Dart.surcharge_eq_zero _ le_rfl,add_zero]
  exact (max_le hf.ceil hf.ground.ceil).trans hi

namespace PairOK

variable (h : b.PairOK D a w)
include h

lemma validArrow : (arrow D a w).Valid C where
  X := h.shot.valid
  Y := h.groundOK.shot.valid
  trim :=
    ⟨rfl,rfl,rfl,rfl,fun _ => iff_of_eq (or_self _).symm,
      fun i hi => h.le i (mem_blades.mp hi), fun _ p n => (n p).elim⟩
  gap _ hi :=
    let ⟨p,n⟩ := Finset.mem_sdiff.mp hi
    (n p).elim

lemma arrow_cuts {i} (hi : i ∈ blades a) :
    (D.ribbon (residual a w)).cut i = (arrow D a w).cut i := by
  apply Subtype.ext
  rw [h.validArrow.coe_cut hi,h.validArrow.back_mem hi]
  change LegTwist.pair i a.root ((residual a w).spoke i).seam = _
  rw [h.residual_seam (mem_blades.mp hi),map_sub]
  rfl

lemma arrow_title :
    b.title (b.pair D a w o) = ((arrow D a w).data C).cellE o := by
  refine TCell.ext rfl (h.residualOK.shot.seams.trans ?_) ?_
  · exact Multiset.map_congr rfl (fun _ hi => h.arrow_cuts hi)
  let d := arrow D a w
  have z : b.engrave.lin (b.sumLow a w) = ∑ i ∈ blades a, d.back i := by
    rw [sumLow,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h.validArrow.back_mem hi,lower_val,engrave_lin,LegTwist.extend_plain,Twist.extend_pair,
      b.k_axis (h.face (mem_blades.mp hi).1), b.k_axis (h.face a.root_mem)]
    rfl
  change b.engrave ((h.shot.upper o).d - b.sumLow a w) =
    d.X.twist - (∑ i ∈ blades a, d.back i) + _
  rw [TMap.sub,h.shot.top,z,add_sub_right_comm]
  rfl

lemma arrow_caption (hf : Safe D f a w) (hi : f ≤ Wide.deg o) :
    b.Caption (b.pair D a w o) ((((arrow D a w).data C).wire C).dressE o) :=
  ⟨h.validArrow.data.valid.validE (hf.high hi),h.groundOK.shot.axes,h.arrow_title⟩

variable (M : FAb)

open Folio

lemma conc (hf : Safe D f a w) (hi : f ≤ Wide.deg o) :
    InZero (cardComplex (b.X M) (b.pair D a w o)) :=
  (h.arrow_caption hf hi).conc _

lemma high_zero (hf : Safe D f a w) (hi : f ≤ Wide.deg o)
    {n : ℤ} (hn : 0 < n) :
    IsZero ((cardComplex (b.X M) (b.pair D a w o)).homology n) := by
  have := (h.conc M hf hi).2
  exact (CochainComplex.exactAt_of_isLE _ 0 _ hn).isZero_homology


end PairOK

open Folio

lemma dark_read {x : Folio b.T} (M : FAb) {s}
    (dark : (b.title x).Dark C s) (hs : s ⊆ b.range) :
    IsZero ((cardComplex (b.X M) x).homology 0) := by
  have z := ((TCell.dark_iff ..).mp dark
    ⟨inferInstanceAs (Subsingleton Unit),hs⟩ (b.frameOf x) (b.addr_frameOf x)).2
  apply IsZero.of_iso _ ((ΓzeroIso (QSlot (b.X M) x.ps)).app x.d)
  exact IsZero.of_iso ((b.audition M.obj).map_isZero z) ((b.film M.obj).val x).symm

lemma Covers.upper_dark (h : b.Covers D a) (M : FAb) (lo : (D.wide a M).Low o) :
    IsZero ((cardComplex (b.X M) (b.upper D a o)).homology 0) := by
  have e : b.title (b.upper D a o) = (h.shot.ribbon.wireData C).cellE o :=
    TCell.ext rfl h.shot.seams (h.shot.top _)
  refine dark_read M ?_ h.shot.axes
  rw [e]
  have v := (Dart.valid_one _ h.shot.valid).data
  rw [Dart.data_one] at v
  exact v.low _ ((D.wide_low ..).mp lo)

namespace PairOK
variable (h : b.PairOK D a w) (M : FAb)
include h

lemma low_zero (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    IsZero ((cardComplex (b.X M) (b.pair D a w o)).homology 0) := by
  refine dark_read M ?_ h.groundOK.shot.axes
  rw [h.arrow_title]
  apply h.validArrow.data.low
  change _ ≤ min _ _ - _
  rw [Dart.surcharge_eq_zero _ le_rfl,sub_zero]
  exact lo.trans (le_min hf.floor hf.ground.floor)

/-- Pin on any interval: the marked slot has no positive cohomology.
Raise both endpoints sufficiently high away from the mark. -/
lemma label_zero (p : Ceiling) (k : Cut Pole) (hk : k.val = Pole.uniform p)
    {n : ℤ} (hn : 0 < n) :
    IsZero ((cardComplex (b.X M) (b.label D a w k o)).homology n) := by
  obtain ⟨f,hf⟩ := (eventually_safe D a w).exists
  obtain ⟨r,hr,hi,ha⟩ := large_rise p (max (f - Wide.deg (o-p)) (f - Wide.deg o))
  obtain ⟨e⟩ := h.label_iso M k o hr (hk.symm ▸ ha)
  apply IsZero.of_iso _ ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((cech _).cochainFunctor.mapIso e))
  have u : k.val = Pole.uniform ((o+r) - ((o-p)+r)) := by simpa
  exact ((b.pair_mark_edge D a w u).card_les _ (h.regular_label M k _)).isZero₃ n
    (h.high_zero M hf (by rw [Wide.deg_add]; linarith [(max_le_iff.mp hi).2]) hn)
    (h.high_zero M hf (by rw [Wide.deg_add]; linarith [(max_le_iff.mp hi).1]) (by lia))

lemma epi (p : Ceiling) (le : o ≤ p) :
    Epi (hres (b.X M) (b.pair_mono D a w le)) := by
  let k : Cut Pole := ⟨Pole.uniform (p-o), by simpa using Pole.uniform_le.mpr (sub_nonneg.mpr le)⟩
  have e := b.pair_mark_edge D a w (k := k) (o := o) (p := p) rfl
  exact (e.card_les _ (h.regular_label M k p)).epi_f 1 (h.label_zero M _ k rfl (by decide))

/-- No higher cohomology on intervals. -/
lemma higher (o : Ceiling) {n : ℤ} (hn : 1 < n) :
    IsZero ((cardComplex (b.X M) (b.pair D a w o)).homology n) := by
  obtain ⟨f,hf⟩ := (eventually_safe D a w).exists
  obtain ⟨r,hr,hi,-⟩ := large_rise 0 (f - Wide.deg o)
  let k : Cut Pole := ⟨Pole.uniform r, by simpa using Pole.uniform_le.mpr hr⟩
  have e := b.pair_mark_edge D a w (k := k) (o := o) (p := o+r) (by rw [add_sub_cancel_left])
  exact (e.card_les _ (h.regular_label M k _)).isZero₁ n
    (h.label_zero M r k rfl (by lia))
    (h.high_zero M hf (by rw [Wide.deg_add]; linarith) (by lia))

end PairOK
end BSD.P3.Raw.Cabin

end

/-!
## Interval restrictions

First cohomology slots are surjective on narrowing an interval.
At sufficient depth the interval inside the whole slot is identified
with the simultaneous kernel.
-/

public section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat P2 P4
open Folio

variable {C : Context} {b : Cabin C} {D : Sheet C} (M : FAb)
  {a a' : Spokes} {w w' : Offsets} {f : ℝ} {o : Ceiling}

lemma Narrow.epi_impl (e : Narrow a w a' w') (h : b.PairOK D a w) (h' : b.PairOK D a' w')
    {o'} (p : o ≤ o') :
    Epi (hres (b.X M) (e.pair_le h h' p)) := by
  rw [← hres_comp _ (b.pair_mono _ _ _ p) (e.pair_le h h' le_rfl)]
  apply epi_comp' (h.epi M _ p)
  refine e.path h h' _ (fun _ k => Epi (hres _ k)) ?_ ?_
  · rw [hres_self]; infer_instance
  intro a a' i s h h' k ih
  have t := s.tail h h' o'
  have les := t.card_les _ (h'.regular M _)
  rw [← hres_comp _ t.right k]
  have : Epi (hres (b.X M) t.right) :=
    les.epi_g 1 ((s.afterOK h h'.toCovers).higher M _ (by decide))
  infer_instance

lemma empty_impl {i} (hi : a.Leaf i) (hz : a.spoke i = 0) (o : Ceiling) :
    IsZero ((b.upper D a o).h1 (b.X M)) :=
  (firstCo ..).map_isZero (empty_page M hi hz o)

namespace PairOK

lemma drop_top (h : b.PairOK D a w) {i} (hi : a.Leaf i) (hz : w i = 0) (o : Ceiling) :
    kernelSubobject (hres (b.X M) (h.drop_le i o)) = ⊤ :=
  kernel_eq_top_iff.mpr ((empty_impl M (a := downOne a w i) hi
    ((setWind_spoke_self ..).trans hz) o).eq_of_tgt _ _)

lemma drop_away (h : b.PairOK D a w) {i j} (ne : j ≠ i) (o : Ceiling) :
    kernelSubobject (hres (b.X M) ((h.clear_ok i).drop_le j o)) =
    kernelSubobject (hres (b.X M) (h.drop_le j o)) := by
  suffices ∀ k : b.upper D a o ≤ b.upper D (a.setWind j (clearOff w i j)) o,
      kernelSubobject (hres (b.X M) k) = kernelSubobject (hres (b.X M) (h.drop_le j o)) from this _
  rw [clearOff_away _ ne]
  exact fun _ => rfl

lemma image_impl (h : b.PairOK D a w) (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    Mono (hres (b.X M) (h.pair_le o)) ∧
    imageSubobject (hres (b.X M) (h.pair_le o)) =
      ⨅ i, ⨅ (_ : a.Leaf i), kernelSubobject (hres (b.X M) (h.drop_le i o)) := by
  induction h using PairOK.clear_induction with
  | base a w h hz =>
    have : IsIso (hres (b.X M) (h.pair_le o)) := by
      suffices ∀ k : b.pair D a w o ≤ b.upper D a o, IsIso (hres (b.X M) k) from this _
      rw [pair_eq_upper hz]
      intro
      rw [hres_self]
      infer_instance
    exact ⟨inferInstance, (image_eq_top_iff.mpr inferInstance).trans
      (iInf_eq_top.mpr fun i => iInf_eq_top.mpr fun hi => h.drop_top M hi (hz _ hi) o).symm⟩
  | step a w h i hi ih id =>
    obtain ⟨ma,ia⟩ := ih (hf.clear i)
    obtain ⟨md,-⟩ := id (hf.down i)
    have e := h.clear_edge hi o
    have les := e.card_les _ ((h.down_ok i).regular M o)
    rw [← hres_comp _ e.left ((h.clear_ok i).pair_le o)]
    constructor
    · exact mono_comp' (les.mono_f 1 ((h.down_ok i).low_zero M (hf.down i) lo)) ma
    have q := les.exact₂ 1
    have im : imageSubobject (hres (b.X M) e.left) = kernelSubobject (hres (b.X M) e.right) :=
      q.sc.exact_iff_image_eq_kernel.mp q.exact
    have v : imageSubobject (hres (b.X M) e.left) =
        pull (hres _ ((h.clear_ok i).pair_le o)) (kernelSubobject (hres _ (h.drop_le i o))) := by
      rw [← kernel_comp,hres_comp,← hres_comp _ e.right ((h.down_ok i).pair_le o),
        kernel_comp,kernel_eq_bot_iff.mpr md,pull_bot,im]
    rw [image_comp,v,push_pull,ia]
    apply le_antisymm
    · refine le_iInf₂ fun j hj => ?_
      obtain rfl|ne := eq_or_ne j i
      · exact inf_le_right
      rw [← h.drop_away M ne]
      exact inf_le_left.trans (iInf₂_le j hj)
    refine le_inf (le_iInf₂ fun j hj => ?_) (iInf₂_le i hi)
    obtain rfl|ne := eq_or_ne j i
    · rw [(h.clear_ok _).drop_top M hi (clearOff_self ..)]
      exact le_top
    rw [h.drop_away M ne]
    exact iInf₂_le j hj

end PairOK
end BSD.P3.Raw.Cabin

end

/-!
## Price variation for intervals

The Euler slope for height variation is charge times product of
interval widths divided by face area. We take the root height difference on
the pre-cut RR price (energy disappears), then differences in the
leaf cuts (Euler price of a cone).

At a low depth the Euler length counts just (minus) H¹. Bound this
by going from there to a high depth.
-/

@[expose] public noncomputable section

namespace BSD.P2.Twig

open SharedCat

variable {I : Type*} [Fintype I] [DecidableEq I]
  {P : Type*} [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [IsOrderedAddMonoid P]

/-- Difference in the root pin first, then in the cuts. -/
lemma slope {b : SlotStat (Twist I P Seam)} {c} (hb : b.Agrees Finset.univ [] c)
    {r : I} (w : I → Cut Seam) (L : List I) (D : Twist I P Seam)
    (hs : D.seam.StarOn (Finset.univ : Finset I) r)
    (nd : (r :: L).Nodup) (p : P) :
    b.euler (L.map (fun i => seamCut i r (w i))) (D + Twist.unary r p) -
      b.euler (L.map (fun i => seamCut i r (w i))) D =
    c * mass p * (value r w L D).fst := by
  induction L generalizing D with
  | nil =>
    rw [List.map_nil,hb.rr_star (Finset.mem_univ r) (by simpa using hs),
      hb.rr_star (Finset.mem_univ _) hs]
    have e : ∏ i ∈ Finset.univ.erase r, leaf (D + Twist.unary r p) r i =
        ∏ i ∈ Finset.univ.erase r, leaf D r i :=
      Finset.prod_congr rfl fun i m => by simp [leaf,(Finset.mem_erase.mp m).1]
    rw [rrStar _ _ _ (Finset.mem_univ _),rrStar _ _ _ (Finset.mem_univ _),e,split,split]
    simp [root,value,chip]
    ring
  | cons i L ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨n,n'⟩,m,nd⟩ := nd
    have nd' := List.nodup_cons.mpr ⟨n',nd⟩
    rw [List.map_cons,hb.isLES.euler_cons,hb.isLES.euler_cons,sub_sub_sub_comm,
      ih D hs nd', add_sub_right_comm, coe_seamCut, ih _ _ nd', ← mul_sub,
      value_cons _ _ _ (Ne.symm n) m]
    · rfl
    intro x hx y hy
    simpa [SeamTuple.pair_apply,show y ≠ r from hy.2, show x ≠ r from hx.2] using hs x hx y hy

end BSD.P2.Twig

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4
open Folio

variable {C : Context} {b : Cabin C} {D : Sheet C} (M : FAb)
  {a : Spokes} {w : Offsets} {o : Ceiling} {f : ℝ}

abbrev fare (x : Folio b.T) :=
  (LocalLen.gauge _).euler (cardComplex (b.X M) x)

def spanProduct (a : Spokes) (w : Offsets) : ℝ :=
  ∏ i ∈ blades a, ((a.spoke i).mass - (w i).mass)

open Coupon Twig

lemma pair_d_star (b : Cabin C) (D a w o) :
    (b.pair D a w o).d.seam.StarOn (Finset.univ : Finset b.I) (hub b a) := by
  intro x hx y hy
  simp [pair,sumLow,lower_val,SeamTuple.pair_apply,
    show x ≠ b.axis a.root from hx.2, show y ≠ b.axis a.root from hy.2]

lemma pair_passive_width (h : b.PairOK D a w) (o) {i} (m : i ∈ extras b a) :
    (b.pair D a w o).d.width i = D.width (b.k i) := by
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp m
  have nr := (Finset.mem_erase.mp m).1
  simp [pair,width,nr,sumLow]
  refine Finset.sum_eq_zero fun j hj => ?_
  have t : b.axis j ∈ todo b a :=
    List.mem_map_of_mem (Finset.mem_toList.mpr hj)
  have n₁ := ne_of_mem_of_not_mem t h.fits.not_shaft
  have n₂ : i ≠ b.axis j := ne_of_mem_of_not_mem ((mem_rows ..).mpr t) n |>.symm
  simp [lower_val,Twist.width_pair n₁,n₂,show i ≠ b.axis a.root from nr]

lemma PairOK.value_fst (h : b.PairOK D a w) (o) :
    (value (hub b a) (seams b (residual a w)) (todo b a) (b.pair D a w o).d).fst =
      passive b a D * spanProduct a w := by
  rw [value,TrivSqZeroExt.fst_mul,root,pack_fst,one_mul,fst_prod,
    ← Finset.prod_sdiff (rows_subset h.fits)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun i m => ?_)) ?_
  · have ni : i ∉ todo b a := mt (mem_rows ..).mpr (Finset.mem_sdiff.mp m).2
    simpa [chip,ni,leaf] using pair_passive_width h o m
  rw [rows_prod h.fits _ (fun j => mass (((residual a w).spoke j).seam))]
  · refine Finset.prod_congr rfl (fun i m => ?_)
    rw [h.residual_seam (mem_blades.mp m),map_sub]
    rfl
  intro i hi
  simp [chip,(mem_rows ..).mp hi,dropCoin,leaf,seams,root]

lemma PairOK.fare_as (h : b.PairOK D a w) (o) :
    fare M (b.pair D a w o) =
      ((LocalLen.gauge _).slotStat (RΓ (b.X M))).euler
        ((todo b a).map (fun i => seamCut i (hub b a) (seams b (residual a w) i)))
        (b.pair D a w o).d := by
  have e : b.spokes (residual a w) =
      (todo b a).map (fun i => seamCut i (hub b a) (seams b (residual a w) i)) :=
    spokes_eq h.residualOK.fits
  rw [← e]
  exact finsum_congr fun n => congrArg (_ * ·)
    ((b.priced M).len_cohom_slot (h.regular M o) _ n)

lemma PairOK.fare_sub (h : b.PairOK D a w) (o p) :
    (fare M (b.pair D a w p) - fare M (b.pair D a w o)) * D.area a =
      D.charge M.obj * (Wide.deg p - Wide.deg o) * spanProduct a w := by
  have e : (b.pair D a w p).d =
      (b.pair D a w o).d + Twist.unary (hub b a) (Pole.uniform (p-o)) := by
    change _ = _ + b.rise a (p-o)
    rw [← pair_d_add,add_sub_cancel]
  rw [h.fare_as,h.fare_as,e,
    Twig.slope (b.priced M).agrees _ _ _ (b.pair_d_star D a w o)
      (List.nodup_cons.mpr ⟨h.fits.not_shaft,h.fits.shaft_nodup⟩),
    h.value_fst,show mass (Pole.uniform (p-o)) = Wide.deg (p-o) from Pole.width_uniform _,
    Wide.deg_sub,h.room.charge,width_prod D h.fits]
  ring

lemma card_ge (x : Folio b.T) :
    (cardComplex (b.X M) x).IsGE 0 := by
  change ((RΓ (QSlot _ x.ps)).obj x.d).IsGE 0
  infer_instance

namespace PairOK
variable (h : b.PairOK D a w)
include h

lemma finite (o n) :
    (LocalLen.gauge _).ok ((cardComplex (b.X M) (b.pair D a w o)).homology n) :=
  (b.priced M).ok_cohom_slot (h.regular M o) _ _

lemma fare_low (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    fare M (b.pair D a w o) = -(elen ((b.pair D a w o).h1 (b.X M))).toReal := by
  rw [fare, LocalLen.euler_supported (n := 1)]
  · rw [zpow_one,neg_one_mul]
    rfl
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  obtain e | rfl | e := lt_trichotomy n 0
  · exact (Kge_iff ..).mp (card_ge M _) n e
  · exact h.low_zero M hf lo
  · exact h.higher M o (by lia)

lemma fare_high (hf : Safe D f a w) (hi : f ≤ Wide.deg o) :
    0 ≤ fare M (b.pair D a w o) := by
  rw [fare, LocalLen.euler_supported (n := 0)]
  · rw [zpow_zero,one_mul]
    exact ENNReal.toReal_nonneg
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  obtain e|e := lt_or_gt_of_ne hn
  · exact (Kge_iff ..).mp (card_ge M _) n e
  · exact h.high_zero M hf hi e

lemma elen_impl (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    elen ((b.pair D a w o).h1 (b.X M)) ≤ ENNReal.ofReal
      (D.charge M.obj * ((f - Wide.deg o) / D.width a.root) *
        ∏ i ∈ blades a, (((a.spoke i).mass - (w i).mass) / D.width i)) := by
  have : elen ((b.pair D a w o).h1 (b.X M)) ≠ ⊤ := h.finite M o 1
  rw [← ENNReal.ofReal_toReal this]
  apply ENNReal.ofReal_le_ofReal
  have area : D.area a = D.width a.root * ∏ i ∈ blades a, D.width i :=
    (Finset.mul_prod_erase _ _ a.root_mem).symm
  rw [Finset.prod_div_distrib, ← mul_div_assoc (D.charge M.obj), div_mul_div_comm, ← area,
    le_div_iff₀ (D.area_pos a)]
  let p : Ceiling := Finsupp.single (Classical.arbitrary _) f
  have hi : Wide.deg p = f := Wide.deg_single ..
  have e := h.fare_sub M o p
  rw [hi,h.fare_low M hf lo,sub_neg_eq_add, spanProduct] at e
  rw [← e]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (h.fare_high M hf hi.ge))
    (D.area_pos a).le

end PairOK
end BSD.P3.Raw.Cabin

end
end OAI.NumberTheory.BirchSwinnertonDyer
