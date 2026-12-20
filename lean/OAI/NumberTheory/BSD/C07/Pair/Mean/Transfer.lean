module
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Bound
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Auction
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
import OAI.NumberTheory.BSD.C14.Dual.Strict

noncomputable section
open MeasureTheory Filter Set
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen ENNReal Topology

namespace OAI.NumberTheory.BSD.C07.Mean.Transfer

variable {R : AC} {B D : R.Bundle}

private structure Setup (C : ℝ → B.DCut) : Prop where
  mono : Monotone C
  nn : ∀ {x}, B.DGood x → 0 ≤ B.fee x

namespace Setup
variable {C : ℝ → B.DCut} (h : Setup C)

private def auction (h : Setup C) : Auction B.DCut :=
  ⟨C, h.mono, B.DGood, B.fee, h.nn⟩

private lemma seed : h.auction.Seed :=
  fun _ => ⟨⊥, B.dgood_bot, bot_le, B.fee_bot⟩

private lemma bill : h.auction.bill = fun t => (B.cost (C t)).toENNReal := by
  funext t
  by_cases ht : B.DGood (C t) <;> simp [Auction.bill, auction, AC.Bundle.cost, ht]

private lemma stable : ∀ᵐ t ∂volume, h.auction.Stable t := by
  have hm : Monotone (fun t => len (C t)) := len_mono.comp h.mono
  have : ∀ᵐ t ∂volume, ContinuousAt (fun r => len (C r)) t :=
    ae_iff.mpr (hm.countable_not_continuousAt.measure_zero _)
  filter_upwards [this] with t ht
  intro c hc
  rw [bill] at hc
  have he := ENNReal.ofReal_toReal (ne_top_of_lt hc)
  have hn : ¬B.cost (C t) ≤ (c.toReal : ℝ) := fun hle => hc.not_ge
    ((WithTop.toENNReal_le_ofReal ENNReal.toReal_nonneg).mpr hle |>.trans he.le)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (B.cost_closed _).isOpen_compl (C t) hn
  have hevent : ∀ᶠ r in 𝓝[<] t, len (C t) - ε < len (C r) :=
    ht.continuousWithinAt.eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨r, hlen, hr⟩ := (hevent.and self_mem_nhdsWithin).exists
  refine ⟨r, hr, ?_⟩
  intro x hx h1 h2
  have hd : dist x (C t) < ε :=
    (dist_rank_of_le h2).trans_lt
      (sub_lt_comm.mp (hlen.trans_le (len_mono h1)))
  rw [← he, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
  exact lt_of_not_ge fun hle => hball hd (AC.Bundle.cost_le_coe.mpr ⟨hx, hle⟩)

end Setup

variable {ι : Type} [Fintype ι]

private def image (f : ι → D ⟶ᵦ B) (x : ι → B.DCut) : D.DCut :=
  ⨆ i, (f i).fiber.dmap (x i)

omit [Fintype ι] in
private lemma mono_image (f : ι → D ⟶ᵦ B) : Monotone (image f) :=
  fun _ _ h => iSup_mono (fun i => (f i).fiber.dmap_mono (h i))

private lemma good_image (f : ι → D ⟶ᵦ B) {x : ι → B.DCut}
    (hx : ∀ i, B.DGood (x i)) :
    D.DGood (image f x) :=
  D.dgood_iSup (fun i => (hx i).dmap (f i))

section

variable [LinearOrder ι]

private def refund (f : ι → D ⟶ᵦ B) (x : ι → B.DCut) (y : D.DCut) (i : ι) :
    B.DCut :=
  x i ⊓ (f i).fiber.dcomap (y ⊔ ⨆ j ∈ Iio i, (f j).fiber.dmap (x j))

/-- Rebate across a finite family of arrows. -/
private lemma rebate (f : ι → D ⟶ᵦ B)
    {x : ι → B.DCut} (hx : ∀ i, B.DGood (x i))
    {y : D.DCut} (hy : D.DGood y) :
    (∀ i, B.DGood (refund f x y i)) ∧
      D.fee (y ⊔ image f x) + (∑ i, B.fee (refund f x y i)) ≤ D.fee y + ∑ i, B.fee (x i) := by
  let Y (s : Set ι) := y ⊔ ⨆ j ∈ s, (f j).fiber.dmap (x j)
  have hg (s) : D.DGood (Y s) := by
    unfold Y
    rw [← iSup_subtype'']
    exact hy.sup (D.dgood_iSup (fun i => (hx i).dmap (f i)))
  refine ⟨fun i => (hx i).inf ((hg (Iio i)).dcomap _), ?_⟩
  have step (i : ι) : D.fee (Y (Iic i)) - D.fee (Y (Iio i)) ≤
      B.fee (x i) - B.fee (refund f x y i) := by
    have h : Y (Iic i) = Y (Iio i) ⊔ (f i).fiber.dmap (x i) := by
      rw [show Iic i = insert i (Iio i) by ext; simp [le_iff_eq_or_lt]]
      unfold Y
      rw [iSup_insert]; ac_rfl
    rw [h, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, add_comm]
    exact (f i).fee_diamond (hx i) (hg (Iio i))
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Blocks.sum_prefix_diff (fun s => D.fee (Y s)), Finset.sum_sub_distrib,
    le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at he
  simpa [Y, image, add_comm] using he

end

private def surcharge (x : ι → B.DCut) : ℝ :=
  ∑ i, B.fee (x i) - B.fee (⨆ i, x i)

section

variable [LinearOrder ι]

private def grade (x : ι → B.DCut) (y : B.DCut) (i : ι) : B.DCut :=
  x i ⊓ (y ⊔ ⨆ j ∈ Iio i, x j)

/-- Cost of splitting an arbitrary cut below a direct sum (this estimate
itself does not need directness). -/
private lemma grade_fee {x : ι → B.DCut} (hx : ∀ i, B.DGood (x i))
    {y : B.DCut} (hy : B.DGood y) (h : y ≤ ⨆ i, x i) :
    (∀ i, B.DGood (grade x y i)) ∧
      ∑ i, B.fee (grade x y i) ≤ B.fee y + surcharge x := by
  rw [surcharge, ← add_sub_assoc, le_sub_iff_add_le, add_comm]
  simpa [refund, image, sup_eq_right.mpr h, grade] using rebate (fun _ => B.id) hx hy

end

private lemma block_inf (G : Blocks B.DCut ι)
    {x : ι → B.DCut} (hx : x ≤ G.block) (i : ι) :
    G.block i ⊓ (⨆ j, x j) = x i := by
  simpa [Blocks.glue, fun j => inf_eq_right.mpr (hx j)] using G.block_inf_glue x i

private lemma surcharge_mono (G : Blocks B.DCut ι)
    {x y : ι → B.DCut}
    (hx : ∀ i, B.DGood (x i)) (hy : ∀ i, B.DGood (y i))
    (h : x ≤ y) (h' : y ≤ G.block) :
    surcharge x ≤ surcharge y := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hg (i) : grade y (⨆ j, x j) i = x i := by
    refine le_antisymm ?_ (le_inf (h i) (le_sup_of_le_left (le_iSup x i)))
    let z j := if j < i then y j else x j
    have hz : z ≤ G.block := by
      intro j; dsimp [z]; split
      · exact h' j
      · exact (h.trans h') j
    have hxz : x ≤ z := by
      intro j; dsimp [z]; split
      · exact h j
      · exact le_rfl
    calc
      _ ≤ G.block i ⊓ ⨆ j, z j :=
        inf_le_inf (h' i) (sup_le (iSup_mono hxz)
          (iSup₂_le fun j hj => le_iSup_of_le j (ite_eq_left (show j < i from hj)).ge))
      _ = x i := (block_inf G hz i).trans (ite_eq_right (lt_irrefl _))
  have hb := (grade_fee hy (B.dgood_iSup hx) (iSup_mono h)).2
  simp_rw [hg] at hb
  exact (sub_le_iff_le_add').mpr hb

/-- A grid on the source, and a system of maps from each block (defined
on the whole object) that approximately carry source cuts to target
cuts, with slack δ (nonnegative). -/
@[expose] public def Match (C : ℝ → B.DCut) (A : ℝ → D.DCut) (X δ P : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : Blocks B.DCut ι) (f : ι → D ⟶ᵦ B),
    (∀ i, B.DGood (G.block i)) ∧
    (∑ i, B.fee (G.block i)) ≤ P ∧
    ∀ t : ℝ, t + δ ≤ X →
      ∃ x : ι → B.DCut, x ≤ G.block ∧ (⨆ i, x i) = C t ∧
        (⨆ i, (f i).fiber.dmap (x i)) ∈ Icc (A (t - δ)) (A (t + δ))

variable {C : ℝ → B.DCut} {A : ℝ → D.DCut} {X δ P : ℝ}

private lemma handoff (hc : Setup C) (ha : Setup A) (hδ : 0 ≤ δ)
    (hg : ∀ t ≤ X, B.DGood (C t))
    (hm : Match C A X δ P) :
    Nonempty (hc.auction.Handoff ha.auction X δ P) := by
  obtain ⟨ι, _, G, f, hgG, hfeeG, matchG⟩ := hm
  let piece t i := G.block i ⊓ C (min t X)
  have cell t : piece t ≤ G.block := fun _ => inf_le_left
  have mono : Monotone piece := fun _ _ h _ => inf_le_inf_left _ (hc.mono (min_le_min_right _ h))
  have good t i : B.DGood (piece t i) :=
    (hgG i).inf (hg _ (min_le_right _ _))
  have key {t} (ht : t + δ ≤ X) : (⨆ i, piece t i) = C t ∧
      image f (piece t) ∈ Icc (A (t - δ)) (A (t + δ)) := by
    obtain ⟨x, hx, he, hh⟩ := matchG t ht
    have : piece t = x := by
      funext i
      unfold piece
      rw [min_eq_left ((le_add_of_nonneg_right hδ).trans ht), ← he, block_inf G hx]
    rw [this]
    exact ⟨he, hh⟩
  refine ⟨⟨fun t => surcharge (piece t), ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ h => surcharge_mono G (good _) (good _) (mono h) (cell _)
  · intro t
    have h0 : surcharge (fun _ : ι => (⊥ : B.DCut)) = 0 := by simp [surcharge]
    rw [← h0]
    exact surcharge_mono G (fun _ => B.dgood_bot) (good t) (fun _ => bot_le) (cell t)
  · intro t
    exact (surcharge_mono G (good t) hgG (cell t) le_rfl).trans
      ((sub_le_self _ (hc.nn (B.dgood_iSup hgG))).trans hfeeG)

  -- The actual handoff
  simp only [Setup.auction]
  intro a b x y hab hb hx hxa hxb hy hyb
  have ha' := (add_le_add_left hab δ).trans hb

  -- Split x along the b-pieces, and use their maps one by one
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let v := grade (piece b) x
  have vlo : piece a ≤ v := fun i =>
    le_inf (mono hab i) (le_sup_of_le_left ((le_iSup (piece a) i).trans
      ((key ha').1.le.trans hxa)))
  have vup : v ≤ piece b := fun _ => inf_le_left
  obtain ⟨vg, h1⟩ := grade_fee (good b) hx (hxb.trans (key hb).1.ge)
  let z := refund f v y
  have zup : z ≤ piece b := fun i => inf_le_of_left_le (vup i)
  obtain ⟨zg, h2⟩ := rebate f vg hy
  have fee : D.fee (y ⊔ image f v) ≤
      D.fee y + B.fee x + surcharge (piece b) - ∑ i, B.fee (z i) := by
    rw [add_assoc, le_sub_iff_add_le]
    exact h2.trans (add_le_add le_rfl h1)

  refine ⟨_, hy.sup (good_image f vg),
    le_sup_of_le_right ((key ha').2.1.trans (mono_image f vlo)),
    sup_le hyb ((mono_image f vup).trans (key hb).2.2),
    fee.trans (sub_le_self _ (Finset.sum_nonneg fun i _ => hc.nn (zg i))), ?_⟩

  -- Improved fee bound
  intro l hla hly
  have hl := (add_le_add_left hla δ).trans ha'
  have zlo : piece l ≤ z := by
    intro i
    refine le_inf ((mono hla i).trans (vlo i)) ?_
    rw [← Stage.Obj.Hom.dmap_le_iff_le_dcomap]
    exact le_sup_of_le_left ((le_iSup _ i).trans ((key hl).2.2.trans hly))
  exact ⟨_, B.dgood_iSup zg, (key hl).1.ge.trans (iSup_mono zlo),
    (iSup_mono zup).trans (key hb).1.le, fee.trans (sub_le_sub_left
      (le_sub_iff_add_le'.mp (surcharge_mono G (good l) zg zlo (zup.trans (cell b)))) _)⟩

/-- Window transfer of a mean cost bound. A match is needed at each
scale; grids at different scales need not be related. -/
public theorem mean {d K F J : ℝ}
    (hd : 0 < d) (hP : 0 ≤ P)
    (hc : Monotone C) (ha : Monotone A)
    (hb : ∀ {x}, B.DGood x → 0 ≤ B.fee x) (hf : ∀ {y}, D.DGood y → 0 ≤ D.fee y)
    (hcost : ∀ t ≤ X, B.cost (C t) ≤ J)
    (hub : 5*J + 28*P ≤ D.rank * K * F)
    (hm : ∀ n, Match C A X (Auction.scale d n / 4) ((8+n)*P)) :
    MeanBound D A X d K F := by
  have sc : Setup C := ⟨hc, hb⟩
  have sa : Setup A := ⟨ha, hf⟩
  have hbd : sc.auction.Bounded X J :=
    fun t ht => AC.Bundle.cost_le_coe.mp (hcost t ht)
  have hJ : 0 ≤ J := (hb (hbd X le_rfl).1).trans (hbd X le_rfl).2
  have h := Auction.average hd hP sa.seed hbd sa.stable
    (fun n => handoff sc sa (div_nonneg (Auction.scale_pos hd n).le (by norm_num))
      (fun t ht => (hbd t ht).1) (hm n))
  rw [sa.bill] at h
  refine ⟨hd, le_trans (by positivity) hub, h.1.restrict, ?_⟩
  apply h.2.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hub hd.le

end OAI.NumberTheory.BSD.C07.Mean.Transfer
