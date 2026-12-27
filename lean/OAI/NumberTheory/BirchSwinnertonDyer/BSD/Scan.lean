module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.FoldPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSector


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Vol BSD.P3.Paired

variable {P : BSD.Probe}

namespace BSD.P3.Vol

variable {X Y : Ban ℂ P}

def RankDeck.bin (D : RankDeck X) (E : RankDeck Y) :
    RankDeck (Ban.bin X Y).pt where
  cut t := (Ban.bin X Y).map (Ban.bin X Y) (D.cut t) (E.cut t)
  zero := by simp

variable [P.Saturated] [ShrinkRank (Ban ℂ P)]
variable {ι : Type*} {X Y A B : ι → Ban ℂ P} {u w : ι → ℝ}
  {D : ∀ i, RankDeck (X i)} {E : ∀ i, RankDeck (Y i)}

lemma LightCuts.bin (h : LightCuts u D) (k : LightCuts u E) :
    LightCuts u (fun i => (D i).bin (E i)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p+q, fun i t => ?_⟩
  rw [Growth.add_apply, ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [RankDeck.bin,BinSum.map,BinSum.mat,BinSum.lift,BinSum.desc]
  rw [Limits.comp_zero,Limits.comp_zero,add_zero,zero_add]
  exact (ShrinkRank.add_le ..).trans (add_le_add
    ((ShrinkRank.comp_left ..).trans ((ShrinkRank.comp_right ..).trans (hp _ _)))
    ((ShrinkRank.comp_left ..).trans ((ShrinkRank.comp_right ..).trans (hq _ _))))

lemma Strong.mat
    {a : ∀ i, A i ⟶ X i} {b : ∀ i, B i ⟶ X i}
    {c : ∀ i, A i ⟶ Y i} {d : ∀ i, B i ⟶ Y i}
    (ha : Strong u w D a) (hb : Strong u w D b)
    (hc : Strong u w E c) (hd : Strong u w E d) :
    Strong u w (fun i => (D i).bin (E i))
      (fun i => (Ban.bin ..).mat (Ban.bin ..) (a i) (b i) (c i) (d i)) := by
  have hl := ha.light.bin hc.light
  unfold BinSum.mat BinSum.lift BinSum.desc
  refine Strong.add ?_ ?_
  · refine Strong.push (.add (ha.weight_zero_comp ?_) (hb.weight_zero_comp ?_)) hl ?_
      (fun _ _ => (BinSum.inl_map ..).symm)
    all_goals exact .of_ocost_zero (by simp)
  · refine Strong.push (.add (hc.weight_zero_comp ?_) (hd.weight_zero_comp ?_)) hl ?_
      (fun _ _ => (BinSum.inr_map ..).symm)
    all_goals exact .of_ocost_zero (by simp)

end BSD.P3.Vol

namespace BSD.P4.Fold

variable [P.Saturated] [ShrinkRank (Ban ℂ P)]

section

variable {ι : Type*} {X : ℤ → Ban ℂ P}

structure BlockScan (u w : ι → ℝ) (D : DeckPile X)
    (b : ι → Blocks X) (f : ι → Blocks (parity X)) : Prop where
  lane : ∀ t, LaneStrong u w D (.tag t) (fun p => (b p.2).get t p.1)
  steps : ∀ a, Steps (pπ X) (b a) (f a)

variable {u w : ι → ℝ} {D : DeckPile X}
    {b : ι → Blocks X} {f : ι → Blocks (parity X)}

namespace BlockScan

lemma fold_lane (h : BlockScan u w D b f) (t : Tag) (i : ZMod 2) :
    Strong u w (fun _ => D.folded (t.dst i)) (fun a => (f a).get t i) :=
  (h.lane t).strong_fold (X := X) (D := D) (k := .tag t) (fun a => (b a).get t)
    (g := fun a => (f a).get t) (fun a => (h.steps a).get t) i

lemma fold_degree (h : BlockScan u w D b f) (i : ZMod 2) :
    Strong u w (fun _ => (D.folded (i+1)).bin (D.folded (i+1+1)))
      (fun a => (f a).block i (Ban.bin ..) (Ban.bin ..)) :=
  Strong.mat (h.fold_lane .a i) (h.fold_lane .p (i+1))
    (h.fold_lane .b i) (h.fold_lane .c (i+1))

/-- Single degree n (using the cast-free block at n-1). -/
lemma degree (h : BlockScan u w D b f) :
    Strong (fun p : ℤ × ι => u p.2) (fun p => w p.2 - 2 * |(p.1 : ℝ)|)
      (fun p => (D.deck (p.1-1+1)).bin (D.deck (p.1-1+1+1)))
      (fun p => (b p.2).block (p.1-1) (Ban.bin ..) (Ban.bin ..)) := by
  have e (t : Tag) :=
    ((h.lane t).reindex (fun p : ℤ × ι => (p.1-1,p.2))).of_le_add
      (w' := fun p => w p.2 - 2 * |(p.1 : ℝ)|)
      (Poly.const _ 2) (fun p => by
        have := abs_add_le ((p.1:ℝ)-1) 1
        rw [sub_add_cancel,abs_one] at this
        push_cast
        linarith)
  have g (t : Tag) :=
    ((h.lane t).reindex (fun p : ℤ × ι => (p.1-1+1,p.2))).of_le
      (w' := fun p => w p.2 - 2 * |(p.1 : ℝ)|) (by simp)
  exact Strong.mat (e .a) (g .p) (e .b) (g .c)

/-- And its extension by zero. -/
lemma degree_extend (h : BlockScan u w D b f) :
    Strong (fun p : ℤ × ι => u p.2) (fun p => w p.2 - 2 * |(p.1 : ℝ)|)
      (fun p =>
        (D.folded ((p.1-1+1:ℤ) : ZMod 2)).bin (D.folded ((p.1-1+1+1:ℤ) : ZMod 2)))
      (fun p =>
        (Ban.bin ..).map (Ban.bin ..) (pπ X (p.1-1) _ rfl) (pπ X (p.1-1+1) _ rfl) ≫
        (b p.2).block (p.1-1) (Ban.bin ..) (Ban.bin ..) ≫
        (Ban.bin ..).map (Ban.bin ..) (pι X _ _ rfl) (pι X _ _ rfl)) := by
  refine Strong.weight_zero_comp ?_ (.of_ocost_zero (by simp [Ban.bin_map]))
  refine h.degree.push ((D.folded_light _).bin (D.folded_light _))
    (.of_ocost_zero (by simp [Ban.bin_map])) (fun p t => ?_)
  simp only [RankDeck.bin,BinSum.map_map]
  rw [← (D.rolls_cut t).pι_rolls, ← (D.rolls_cut t).pι_rolls]

end BlockScan
end

section
variable {X Y : ℤ → Entire (Ban ℂ P)} {D : DeckPile (baseSeq Y)}
  {k : Offset} {f : ∀ n, X n ⟶ Y (k.l n)} {g : ∀ i, parityE X i ⟶ parityE Y (k.p i)}

/-- Recentering preserves lane estimates. -/
lemma LaneEntire.center (h : LaneEntire D k f) (z r : ℂ) :
    LaneEntire D k (fun j => (Entire.center z r).map (f j)) := by
  intro c
  exact center_family (w := fun n : ℤ => 2 * |(n:ℝ)|) (f := fun n => (f n).series)
    (D := fun n => D.deck (k.l n)) h z r c

omit [ShrinkRank (Ban ℂ P)] in
lemma Step.center (h : Step (eπ X) (eπ Y) k f g) (z r : ℂ) :
    Step (eπ X) (eπ Y) k
      (fun n => (Entire.center z r).map (f n)) (fun i => (Entire.center z r).map (g i)) := by
  have e (W : ℤ → Entire (Ban ℂ P)) :
      Shuttle.map (Entire.center z r) (eπ W) = eπ W :=
    funext fun _ => funext fun _ => funext fun _ => Entire.center_const ..
  have h' := h.map (Entire.center z r)
  rw [e,e] at h'
  exact h'

end

section
variable {I : Type*} [AddCommGroup I] [One I] (Q : Pair (Entire (Ban ℂ P)) I)

/-- Disk coefficients and values of the perturbation. -/
def coeffPert (z r : ℂ) (j : ℕ) : Blocks (fun n => (Q.R n).base) :=
  Blocks.of fun t n => ((Entire.center z r).map
    ((Q.blocks - Blocks.basic _).get t n)).series j

def valuePert (z : ℂ) : Blocks (fun n => (Q.R n).base) :=
  Blocks.of fun t n => (Entire.eval z).map ((Q.blocks - Blocks.basic _).get t n)

omit [ShrinkRank (Ban ℂ P)] in
lemma coeffPert_get (z r : ℂ) (j : ℕ) (t : Tag) :
    (coeffPert Q z r j).get t = fun n => ((Entire.center z r).map
      ((Q.blocks - Blocks.basic _).get t n)).series j :=
  funext fun _ => Blocks.of_apply ..

omit [ShrinkRank (Ban ℂ P)] in
lemma valuePert_get (z : ℂ) (t : Tag) :
    (valuePert Q z).get t = fun n => (Entire.eval z).map ((Q.blocks - Blocks.basic _).get t n) :=
  funext fun _ => Blocks.of_apply ..

end

structure PairBounds (Q : Pair (Entire (Ban ℂ P)) ℤ) (D : DeckPile (baseSeq Q.R)) (b : ℝ) : Prop where
  pos : 0 < b
  rapid : LaneRapid Q D
  course : ∀ t, LaneStrong (fun z => ell ‖z‖) (Course b) D (.tag t)
    (fun i => (Entire.eval i.2).map ((Q.blocks - Blocks.basic _).get t i.1))

variable {Q : Pair (Entire (Ban ℂ P)) ℤ} {D : DeckPile (baseSeq Q.R)} {b : ℝ}

lemma LaneRapid.coeff (h : LaneRapid Q D) (z r : ℂ) (c : ℝ) :
    BlockScan (fun j : ℕ => ell j) (fun j => -(c*j)) D
      (coeffPert Q z r) (coeffPert (foldPair Q) z r) where
  lane t := by simp_rw [coeffPert_get]; exact (h t).center z r c
  steps j := by
    apply Steps.of_get
    intro t
    rw [coeffPert_get,coeffPert_get]
    exact (((h.steps.sub (.basic _)).get t).center z r).coeff j

lemma PairBounds.value (h : PairBounds Q D b) :
    BlockScan (fun z => ell ‖z‖) (Course b) D
      (valuePert Q) (valuePert (foldPair Q)) where
  lane t := by simp_rw [valuePert_get]; exact h.course t
  steps z := by
    apply Steps.of_get
    intro t
    rw [valuePert_get,valuePert_get]
    exact ((h.rapid.steps.sub (.basic _)).get t).eval z

lemma PairBounds.of_exists (h : LaneRapid Q D)
    (he : ∀ t, ∃ b > 0, LaneStrong (fun z => ell ‖z‖) (Course b) D (.tag t)
      (fun i => (Entire.eval i.2).map ((Q.blocks - Blocks.basic _).get t i.1))) :
    ∃ b, PairBounds Q D b := by
  choose b hb hw using he
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  exact ⟨b t,hb t,h, fun s => (hw s).of_le (fun i =>
    sub_le_sub (Course.antitone (ht s (Finset.mem_univ _)) _) le_rfl)⟩

end BSD.P4.Fold


open scoped ENNReal

namespace BSD.P4.Fold

variable [P.Saturated]
    {X Y : ℤ → Ban ℂ P}

def CoeffPrices (f : ℕ → ∀ n, X n ⟶ Y n) : Prop :=
  ∀ m : Growth, ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
    ∑' n : ℤ, ∑' j : ℕ,
      ENNReal.ofReal (m (|(n:ℝ)| + j)) * ocost (f j n) (-t - 2 * Real.log (j+1)) ≤
        ENNReal.ofReal (p t)

structure ValuePrices (f : ℂ → ∀ n, X n ⟶ Y n) : Prop where
  growth : ∀ m : Growth, ∃ p : Growth, ∀ z t, 0 ≤ t →
    (∑' n, ocost (f z n) (-t) * ENNReal.ofReal (m |(n:ℝ)|)) ≤ ENNReal.ofReal (p (‖z‖+t))
  east : ∀ {δ : ℝ}, 0 < δ → ∀ q m : Growth, ∃ p : Growth, ∀ z : ℂ, δ * ‖z‖ ≤ z.re →
    ∀ t, 0 ≤ t → (∑' n, ocost (f z n) (-t) * ENNReal.ofReal (m |(n:ℝ)|)) *
      ENNReal.ofReal (q ‖z‖) ≤ ENNReal.ofReal (p t)

lemma CoeffPrices.of_cost {f : ℕ → ∀ n, X n ⟶ Y n} (hf : CoeffPrices f)
    {U V : ℤ → Ban ℂ P} {g : ℕ → ∀ n, U n ⟶ V n}
    (h : ∀ k n t, ocost (g k n) t ≤ ocost (f k n) t) :
    CoeffPrices g := by
  intro m
  obtain ⟨p,hp⟩ := hf m
  refine ⟨p,fun t ht => le_trans ?_ (hp t ht)⟩
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k => mul_le_mul_right (h ..) _

lemma CoeffPrices.origin
    {Q : Pair (Entire (Ban ℂ P)) ℤ} {u : Tag}
    (h : CoeffPrices (fun j => (coeffPert Q 0 1 j).get u)) (n : ℤ) :
    P3.Jensen.NSeries ((Q.blocks - Blocks.basic _).get u n) := by
  obtain ⟨p,hp⟩ := h 1
  refine ⟨p, fun k t ht => ?_⟩
  specialize hp t ht
  simp_rw [coeffPert_get, Entire.center_zero_one, Growth.one_apply, ENNReal.ofReal_one, one_mul] at hp
  refine le_trans ?_ (hp.trans (ENNReal.ofReal_le_ofReal
    (p.mono (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
  refine le_trans ?_ (ENNReal.le_tsum n)
  refine le_trans ?_ (ENNReal.le_tsum k)
  exact ocost_mono _ (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg (by simp))))

lemma CoeffPrices.bound {f : ℕ → ∀ n, X n ⟶ Y n} (hf : CoeffPrices f) :
    ∃ p : Growth, ∀ r : ℝ, 0 ≤ r →
      ∑' n, ∑' k : ℕ, (k+1:ℝ≥0∞) * ocost (f k n) (-r - 2 * Real.log (k+1)) ≤
        ENNReal.ofReal (p r) := by
  obtain ⟨p,hp⟩ := hf (Growth.id + 1)
  refine ⟨p, fun r hr => le_trans ?_ (hp r hr)⟩
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun k => mul_le_mul_left ?_ _))
  rw [Growth.add_apply,Growth.id_apply,Growth.one_apply,max_eq_right (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  gcongr
  exact le_add_self

variable [ShrinkRank (Ban ℂ P)]
private lemma tsum_fee_nat {g : ℕ → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∀ n, g n * ENNReal.ofReal (intFee n) ≤ M) : ∑' n, g n ≤ M := by
  let k (n : ℤ) := g n.natAbs
  have : ∑' n : ℕ, k n ≤ ∑' i, k i := ENNReal.tsum_comp_le_tsum_of_injective Int.ofNat_injective k
  simp only [k,Int.natAbs_natCast] at this
  exact this.trans (tsum_le_of_intFee fun i => by simpa using h i.natAbs)

private lemma coeff_prices {f : ℕ → ∀ n, X n ⟶ Y n}
    {D : ∀ p : ℤ × ℕ, RankDeck (Y p.1)}
    (h : Strong (fun p : ℤ × ℕ => ell p.2) (fun p => -(3*p.2) - 2 * |(p.1:ℝ)|)
      D (fun p => f p.2 p.1)) :
    CoeffPrices f := by
  intro m
  let d (p : ℤ × ℕ) := |(p.1:ℝ)| + p.2
  obtain ⟨p,hp⟩ := Soft.profile (d := d) (u := fun _ => 0)
    (w := fun p => -(2 * Real.log (p.2+1))) (f := fun p => f p.2 p.1)
    (by
      refine (h.soft.mono ?_).of_le (fun i => ?_)
      · refine (Poly.refl _).of_le' (fun i => ?_)
        rw [abs_of_nonneg (ell_nonneg _),abs_zero,zero_add]
        dsimp [d]; rw [ell_le_iff,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_left (abs_nonneg _)
      · dsimp [d]
        rw [abs_of_nonneg (a := |(i.1:ℝ)| + i.2) (by positivity)]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (i.2:ℝ)+1), abs_nonneg (i.1:ℝ)])
    (m * intFee * intFee)
  refine ⟨p, fun t ht => tsum_le_of_intFee (fun n => ?_)⟩
  rw [← ENNReal.tsum_mul_right]
  refine tsum_fee_nat (fun j => ?_)
  specialize hp (n,j) t ht
  dsimp only [d] at hp
  rw [abs_zero,zero_add,Growth.mul_apply,Growth.mul_apply,abs_of_nonneg (by positivity),
      neg_sub_comm] at hp
  refine le_trans ?_ hp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
    mul_comm _ (ocost _ _)]
  gcongr <;> simp

private lemma value_prices {f : ℂ → ∀ n, X n ⟶ Y n} {b : ℝ} (hb : 0 < b)
    {D : ∀ p : ℤ × ℂ, RankDeck (Y p.1)}
    (h : Strong (fun p : ℤ × ℂ => ell ‖p.2‖) (fun p => Course b p.2 - 2 * |(p.1:ℝ)|)
      D (fun p => f p.2 p.1)) :
    ValuePrices f := by
  have g := h.soft.of_le (w' := fun p => Course b p.2 - |(p.1:ℝ)|)
    (fun p => by linarith [abs_nonneg (p.1:ℝ)])
  exact ⟨g.course_growth_weighted hb.le, fun hd => g.course_sector_weighted hb hd⟩

variable {Q : Pair (Entire (Ban ℂ P)) ℤ} {E : DeckPile (baseSeq Q.R)} {b : ℝ}

lemma LaneRapid.lane_prices (h : LaneRapid Q E) (z r : ℂ) (t : Tag) :
    CoeffPrices (fun j => (coeffPert Q z r j).get t) :=
  coeff_prices ((h.coeff z r 3).lane t)

lemma LaneRapid.degree_prices (h : LaneRapid Q E) (z r : ℂ) :
    CoeffPrices (fun j n => (coeffPert Q z r j).block (n-1) (Ban.bin ..) (Ban.bin ..)) :=
  coeff_prices (h.coeff z r 3).degree

lemma PairBounds.value_lane_prices (h : PairBounds Q E b) (t : Tag) :
    ValuePrices (fun z => (valuePert Q z).get t) :=
  value_prices h.pos (h.value.lane t)

lemma PairBounds.value_degree_prices (h : PairBounds Q E b) :
    ValuePrices (fun z n => (valuePert Q z).block (n-1) (Ban.bin ..) (Ban.bin ..)) :=
  value_prices h.pos h.value.degree

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
