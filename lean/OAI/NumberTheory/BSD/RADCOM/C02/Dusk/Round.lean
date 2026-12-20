module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Bill
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Away
import OAI.NumberTheory.RankCircuits.Cash

/-! # Rounding tap books and recipe for a free cut split -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Round

/-- Approximate sandwich from taps P to a new book D. -/
structure Between (P : Finset (Pair E)) (D : Book E) (a b : ℝ) : Prop where
  back (l) : l ∈ P → ∃ m ∈ D.pairs, l.site = m.site ∧ l.score+a ≤ m.score
  front (m) : m ∈ D.pairs → ∃ l ∈ P, l.site = m.site ∧ m.score ≤ l.score+b

section
omit [InnerProductSpace ℝ E] [NormedAddCommGroup E]

lemma exists_between (P : Finset (Pair E)) (h : P.Nonempty) {a b : ℝ} (hab : a < b) :
    ∃ D, Between P D a b := by
  obtain ⟨r,hr,top⟩ := P.exists_max_image Pair.score h
  let f (c : ℝ) (l : Pair E) : Pair E := ⟨l.site,l.score+c⟩
  let D : Book E := {
    row := f b r
    other := P.image (f a)
    strict := by
      intro l hl
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
      exact add_lt_add_of_le_of_lt (top m hm) hab }
  refine ⟨D, ⟨fun l hl => ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl), rfl, le_rfl⟩,
    fun m hm => ?_⟩⟩
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exact ⟨_, hr, rfl, le_rfl⟩
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨_, hl, rfl, add_le_add_right hab.le _⟩

def slice (L : Finset (Line E)) (n : ℕ) : Finset (Pair E) := L.image (· n)

lemma down_web (L : Finset (Line E)) (hL : L.Nonempty) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) :
    ∃ w : Web E, ∀ n, Between (slice L n) (w n) (-d n) 0 :=
  Classical.skolem.mp fun n => exists_between _ (hL.image _) (neg_neg_of_pos (hd n))

lemma row_score {D : Book E} {l} (hl : l ∈ D.pairs) :
    l.score ≤ D.row.score := by
  rcases Finset.mem_insert.mp hl with rfl | h
  · exact le_rfl
  exact (D.strict _ h).le

end

namespace Between
variable {P : Finset (Pair E)} {D : Book E} {a b : ℝ} (h : Between P D a b)
include h

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma score {l} (hl : l ∈ P) : l.score+a ≤ D.row.score :=
  let ⟨_,hm,_,g⟩ := h.back _ hl; g.trans (row_score hm)

lemma profile {l} (hl : l ∈ P) (q) : l.profile q + a ≤ D.profile q := by
  obtain ⟨m,hm,e,g⟩ := h.back _ hl
  refine le_trans ?_ (profile_le hm q)
  rw [Pair.profile, Pair.profile, e, add_right_comm]
  exact add_le_add_left g _

lemma witness (q : E) : ∃ l ∈ P, D.profile q ≤ l.profile q+b := by
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup' D.pairs_nonempty (fun l => l.profile q)

  obtain ⟨l,hl,k,g⟩ := h.front _ hm
  refine ⟨l,hl, le_trans e.le ?_⟩
  rw [Pair.profile, Pair.profile, k, add_right_comm]
  exact add_le_add_left g _

end Between

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma pairs_map {X Y : Type} (D : Book X) (c : X → Y) :
    (D.map c).pairs = D.pairs.image (Pair.map c) := by simp [Book.pairs, Book.map]

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma free_down {r : Asset S p A} {c : E → S.Site} {x : A}
    {L : Finset (Line E)} {w : Web E} {d : ℕ → ℝ}
    (hw : ∀ n, Between (slice L n) (w n) (d n) 0)
    (hx : ∀ l ∈ L, Free (tap p (l.map c) x) r) :
    Free (bank p (w.map c) x) r := by
  refine free_bank _ _ (.of_forall fun n m hm => ?_) hx
  rw [Web.map, pairs_map] at hm
  obtain ⟨m,hm',rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨l,hl,e,g⟩ := (hw n).front _ hm'
  obtain ⟨l',hl',rfl⟩ := Finset.mem_image.mp hl
  rw [add_zero] at g
  exact ⟨l',hl',congrArg c e.symm,g⟩

end Round


open Round

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
lemma bill_zero {f : ℕ → E → ℝ} (h : ∀ᶠ n in atTop, f n = 0) : Bill f 0 where
  bounded := h.mono fun n hn => ⟨0, by simp [hn]⟩
  cheap b hb := h.mono fun n hn => by simpa [hn] using hb

variable {c : E → S.Site} (hc : IsChart c) {r : Asset S p A} {x : A}

include hc

lemma tap_below (L : Finset (Line E)) {l : Line E}
    (hx : ∀ m ∈ L, Free (tap p (m.map c) x) r)
    {d : ℝ} (hd : 0 < d)
    (low : ∀ᶠ n in atTop, ∀ q, ∃ m ∈ L, (l n).profile q + d ≤ (m n).profile q) :
    Free (tap p (l.map c) x) r := by
  have hL : L.Nonempty :=
    let ⟨_,h⟩ := low.exists
    let ⟨_,hm,_⟩ := h 0; ⟨_,hm⟩

  obtain ⟨w,hw⟩ := down_web L hL (fun _ => d/2) (fun _ => half_pos hd)
  refine (free_down hw hx).weaken ?_
  rw [← add_zero (bank ..), ← map_zero cash]
  refine tap_bill hc w x l (low.mono fun n hn => ?_) (bill_zero (low.mono fun n hn => ?_))
  · obtain ⟨m,hm,he⟩ := hn 0
    simp [Pair.profile] at he
    refine lt_of_lt_of_le ?_ ((hw n).score (Finset.mem_image_of_mem _ hm))
    linarith
  · ext q
    obtain ⟨m,hm,he⟩ := hn q
    have := (hw n).profile (Finset.mem_image_of_mem _ hm) q
    exact max_eq_left (by linarith)


lemma tap_below_pair (l₁ l₂ : Line E) {l : Line E}
    (hx : Free (tap p (l₁.map c) x) r) (hy : Free (tap p (l₂.map c) x) r)
    {d : ℝ} (hd : 0 < d)
    (low : ∀ᶠ n in atTop, ∀ q, (l n).profile q + d ≤
      max ((l₁ n).profile q) ((l₂ n).profile q)) :
    Free (tap p (l.map c) x) r :=
  tap_below hc {l₁,l₂} (by simp [hx,hy]) hd (by simpa [le_max_iff] using low)

lemma tap_flat_blend {o z : E} {a b s : ℝ}
    (hx : Free (tap p (flat (c o) a) x) r)
    (hy : Free (tap p (flat (c z) b) x) r)
    (hs : s ∈ Set.Icc (0:ℝ) 1) {e : ℝ} (he : e < (1-s)*a + s*b) :
    Free (tap p (flat (c ((1-s) • o + s • z)) e) x) r := by
  refine tap_below_pair hc (flat o a) (flat z b)
    (l := flat ((1-s) • o + s • z) e) hx hy (sub_pos.mpr he) (.of_forall fun _ q => ?_)
  simp only [flat, Pair.profile, inner_add_left, real_inner_smul_left]
  have ho := mul_le_mul_of_nonneg_left
    (le_max_left (a + ⟪o,q⟫) (b + ⟪z,q⟫)) (sub_nonneg.mpr hs.2)
  have hz := mul_le_mul_of_nonneg_left
    (le_max_right (a + ⟪o,q⟫) (b + ⟪z,q⟫)) hs.1
  linarith


omit hc in
def Fence.atLine (f : Fence E) (o : E) (h : ℝ) : Line E :=
  f.line (o+·) h

omit hc [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Fence.at_profile (f : Fence E) (o : E) (h : ℝ) (n : ℕ) (q : E) :
    (f.atLine o h n).profile q = h + ⟪o,q⟫ + n * (⟪f.u,q⟫-f.b) := by
  simp only [atLine, line, Pair.profile, inner_add_left, real_inner_smul_left]; ring

lemma tap_steep_blend (f : Fence E) {o : E} {a h s : ℝ}
    (hx : Free (tap p (flat (c o) a) x) r)
    (hy : Free (tap p ((f.atLine o h).map c) x) r)
    (hs : 0 ≤ s) {e : ℝ} (he : e < a - s * f.b) :
    Free (tap p (flat (c (o + s • f.u)) e) x) r := by
  obtain ⟨d,hd,g⟩ : ∃ d, 0 < d ∧ e + d < a - s*f.b :=
    ⟨(a - s*f.b - e)/2, by linarith, by linarith⟩
  refine tap_below_pair hc (flat o a) (f.atLine o h)
    (l := flat _ e) hx hy hd ?_
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht' := ht.atTop_mul_const (sub_pos.mpr g)
  filter_upwards [ht.eventually (eventually_gt_atTop s),
    ht'.eventually (eventually_ge_atTop (s*(a-h)))] with n hn hh q
  rw [f.at_profile]
  simp only [flat, Pair.profile, inner_add_left, real_inner_smul_left]
  have h₁ := mul_le_mul_of_nonneg_left
    (le_max_left (a + ⟪o,q⟫) (h + ⟪o,q⟫ + n * (⟪f.u,q⟫-f.b))) (sub_nonneg.mpr hn.le)
  have h₂ := mul_le_mul_of_nonneg_left
    (le_max_right (a + ⟪o,q⟫) (h + ⟪o,q⟫ + n * (⟪f.u,q⟫-f.b))) hs
  apply le_of_mul_le_mul_left _ (hs.trans_lt hn)
  linarith only [hh,h₁,h₂]

omit hc

private structure Recipe (P : Finset (Pair E)) (lo hi : Pair E) (e : ℝ) where
  w : Book E
  tool : Shape E
  d : ℝ
  old : Between P w d 0
  low : tool.low = lo
  low_lt : tool.low.score < w.row.score
  strict : tool.low.score < tool.upper.row.score
  fits : w.Fits tool.upper
  covers (l) : l ∈ insert hi P → ∃ m ∈ tool.upper.pairs, l.Fits m
  bounded : ∃ M, ∀ q, maskFee w tool q ≤ M
  small : (∫ q, maskFee w tool q ∂Λ E) ≤ e

private lemma recipe_exists (P : Finset (Pair E)) (lo hi : Pair E) {b}
    (hb : b ∈ P) (hlo : lo.score + 2 ≤ b.score)
    (hmin : ∀ q, min (lo.profile q) (hi.profile q) ≤ b.profile q)
    {e : ℝ} (he : 0 < e) : Nonempty (Recipe P lo hi e) := by
  let U := {q | b.profile q < lo.profile q + 1}
  have hm : MeasurableSet U := (isOpen_lt
    (by unfold Pair.profile; fun_prop) (by unfold Pair.profile; fun_prop)).measurableSet
  have hf : Λ E U < ⊤ := by
    apply finite_away_zero
    have h := (show Continuous fun q => lo.profile q + 1 by unfold Pair.profile; fun_prop)
    have g := (show Continuous fun q => b.profile q by unfold Pair.profile; fun_prop)
    exact ((h.tendsto 0).eventually_lt (g.tendsto 0) (by simp [Pair.profile]; linarith)).mono
      fun _ h => not_lt.mpr h.le
  obtain ⟨d,hd,hd1,hde⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (Λ E).real U * (2*d) ≤ e := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have p : Tendsto (fun d : ℝ => (Λ E).real U * (2*d)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (t.const_mul 2).const_mul ((Λ E).real U)
    exact (eventually_mem_nhdsWithin.and
      ((t.eventually_le_const zero_lt_one).and (p.eventually_le_const he))).exists
  obtain ⟨w,hw⟩ := exists_between P ⟨_,hb⟩ (neg_neg_of_pos hd)
  obtain ⟨v,hv⟩ := exists_between (insert hi P) (Finset.insert_nonempty ..) hd
  have hlo' : lo.score < v.row.score := by
    linarith [hv.score (Finset.mem_insert_of_mem hb)]
  let s : Shape E := ⟨v,lo,.inl hlo'⟩
  have cov (l) (hl : l ∈ insert hi P) : ∃ m ∈ v.pairs, l.Fits m :=
    let ⟨m,hm,e,h⟩ := hv.back l hl; ⟨m,hm,e,by simpa using h⟩

  have fee (q) : maskFee w s q ≤ 2*d := by
    change max 0 (min (v.profile q) (lo.profile q) - w.profile q) ≤ _
    obtain ⟨l,hl,g⟩ := hv.witness q
    rcases Finset.mem_insert.mp hl with rfl | hl
    · cash [hw.profile hb q, hmin q]
    · cash [hw.profile hl q]
  refine ⟨⟨w,s,-d,hw,rfl,show lo.score < _ by linarith [hw.score hb],
    hlo',?_,cov,⟨_,fee⟩,?_⟩⟩
  · intro m hm
    obtain ⟨l,hl,f,g⟩ := hw.front m hm
    obtain ⟨_,hk,h⟩ := cov l (Finset.mem_insert_of_mem hl)
    exact ⟨_,hk,f.symm.trans h.1, le_trans (by simpa using g) h.2⟩

  · have INT : Integrable (U.indicator fun _ => 2*d) (Λ E) :=
      (integrable_indicator_iff hm).mpr (integrableOn_const hf.ne)
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => le_max_left ..)
      INT (.of_forall fun q => ?_)) ?_
    · by_cases h : q ∈ U
      · rw [Set.indicator_of_mem h]; exact fee q
      rw [Set.indicator_of_notMem h]
      change ¬ b.profile q < lo.profile q + 1 at h
      change max 0 (min (v.profile q) (lo.profile q) - w.profile q) ≤ 0
      cash [hw.profile hb q]
    · rw [integral_indicator_const _ hm, smul_eq_mul]; exact hde


include hc

/-- Free mask which preserves all given taps and splits to two extra
lines. At each steepness n, we round so little that the thermal-limit
fee is at most 1/(n+1). -/
lemma free_tool (L : Finset (Line E)) (lo hi : Line E) {b} (hb : b ∈ L)
    (hlo : ∀ n, (lo n).score + 2 ≤ (b n).score)
    (hmin : ∀ n q, min ((lo n).profile q) ((hi n).profile q) ≤ (b n).profile q) :
    ∃ t : Tool S.Site, t.low = lo.map c ∧
      (∀ l ∈ insert hi L, ∀ n, ∃ m ∈ (t.upper n).pairs, (l.map c n).Fits m) ∧
      ∀ {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
        (x : A) (r : Asset S p A),
        (∀ l ∈ L, Free (tap p (l.map c) x) r) → Free (mask p t x) r := by
  let z (n) : Recipe (slice L n) (lo n) (hi n) (1 / (n+1 : ℝ)) :=
    (recipe_exists _ _ _ (Finset.mem_image_of_mem _ hb) (hlo n) (hmin n) (by positivity)).some
  let t : Tool E := fun n => (z n).tool
  let w : Web E := fun n => (z n).w
  refine ⟨t.map c, ?_, ?_, ?_⟩
  · funext n; exact congrArg (Pair.map c) (z n).low
  · intro l hl n
    have h : l n ∈ insert (hi n) (slice L n) := by
      rcases Finset.mem_insert.mp hl with rfl | h
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
    obtain ⟨m,hm,h⟩ := (z n).covers _ h
    change ∃ m ∈ (((t n).upper).map c).pairs, _
    rw [pairs_map]
    exact ⟨_,Finset.mem_image_of_mem _ hm, congrArg c h.1, h.2⟩
  · intro p A _ _ x r hx
    have h : Free (bank p (w.map c) x) r :=
      free_down (d:=fun n => (z n).d) (fun n => (z n).old) hx
    apply h.weaken
    rw [← add_zero (bank ..), ← map_zero cash]
    refine mask_bill hc w x t (.of_forall fun n => (z n).fits)
      (.of_forall fun n => (z n).low_lt) (.of_forall fun n => (z n).strict)
      ⟨.of_forall fun n => (z n).bounded, fun a ha => ?_⟩
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ha).mono
      fun n hn => (z n).small.trans_lt hn
