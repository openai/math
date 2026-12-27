module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Sight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Lottery

@[expose] public noncomputable section

/-!
# Limit estimates

Assembling a common restriction. A run at any one fixed slope vector gives
sharpness of mass. All eligible tests of fixed shapes run with fixed
slopes, so their cube estimates give the family weak reach.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move

open Real Filter SharedCat P2 Primary Cascade
open scoped Topology

variable {ι : Type} {W : ℝ} {r : ℕ → Round ι}

structure Pace (r : ℕ → Round ι) (W : ℝ) : Prop where
  w (n) : (r n).W = W
  N (n) : (r n).N = n
  k : Tendsto (fun n => (r n).k) atTop atTop

namespace Pace

variable (hr : Pace r W)
include hr

lemma const_ε (a : ℝ) : Tendsto (fun n => a * (r n).ε) atTop (𝓝 0) := by
  rw [← mul_zero a]
  exact (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr.k)).const_mul _

omit hr in
lemma fee_eq (s : Round ι) :
    s.fee = 1 / (1000 * s.L ^ (32 * (s.D + 1) + 1)) := by
  rw [Round.fee,Round.δ,Round.overhead,pow_succ,div_div]
  ring

lemma Lpos : ∀ᶠ n in atTop, 0 < (r n).L := by
  simp only [Round.L,hr.N]
  exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)

lemma log_bound {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ n in atTop, c * (r n).L^k ≤ (n:ℝ)^d := by
  have h := (isLittleO_log_rpow_rpow_atTop k hd).bound (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Round.L,hr.N]
  rw [rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^d)] at hn
  exact (le_inv_mul_iff₀ hc).mp ((le_abs_self _).trans hn)

lemma rel {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, Showcase.rel (r n).N δ ≤ (r n).fee / 4 := by
  filter_upwards [hr.Lpos,hr.log_bound (by norm_num : (0:ℝ) < 4 * 1000) hd
    (32 * ((r 0).D+1)+1)] with n hl hn
  rw [Showcase.rel,hr.N,rpow_neg (by positivity),← one_div,fee_eq,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm _ 4, ← mul_assoc]
  exact hn

lemma ready [Fintype ι] : ∀ᶠ n in atTop, (r n).Ok → (r n).Ready := by
  filter_upwards [hr.Lpos,(hr.const_ε (1000 * (r 0).D)).eventually (ge_mem_nhds zero_lt_one),
    hr.log_bound (by norm_num : (0:ℝ) < 1000 ^ 2) (by norm_num : (0:ℝ)<1/2)
      ((32 * ((r 0).D+1)+1)*2)] with n hl hd hn
  intro hok
  refine ⟨hok,hd,?_⟩
  rw [hr.N,sqrt_eq_rpow,fee_eq,div_pow,one_pow,mul_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) hn

end Pace

variable [Fintype ι]
variable {I : ℕ → Ink ι} {s : ∀ n, Showcase (I n)}

lemma visits (hr : Pace r W)
    {a : ∀ n, Blob (I n)} {B : FreqBox} {k : ι → ℝ} {m : ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (ha : ∀ᶠ n in atTop, (s n).Test (a n) ∧ (a n).OK W ∧ (a n).B = B ∧
      (a n).k = k ∧ (I n).frac (a n).tint = m) :
    ∀ᶠ n in atTop, Visit (r n) (s n) (a n) := by
  have small (x : ℝ) (h : 0 < x) : ∀ᶠ n in atTop, 1/((r n).N:ℝ) ≤ x := by
    simp_rw [hr.N]
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds h)
  have big (x : ℝ) : ∀ᶠ n in atTop, x ≤ (r n).L := by
    simp_rw [Round.L,hr.N]
    exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop x)
  have band : Tendsto (fun n => Showcase.range ι (r n).N) atTop atTop := by
    simp_rw [hr.N,Showcase.range]
    exact (tendsto_pow_atTop (by unfold dimAxes; positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ha,small B.h B.pos,small B.len B.len_pos,band.eventually (eventually_ge_atTop |B.x|),
    eventually_all.mpr (fun i => small _ (hk i)),eventually_all.mpr (fun i => big (k i))]
    with n ha hh hl hb lo hi
  obtain ⟨ht,h,rfl,rfl,rfl⟩ := ha
  exact ⟨⟨(hr.w n).symm ▸ h,ht,hb,hh,hl⟩,hm,lo,hi⟩

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {g : ∀ n, Layout (I n) (X n)}
variable {G : ∀ n, Score (X n) → Score (Y n)} {h : ∀ n, Y n → WithTop ℝ}
variable {u : Ultrafilter ℕ}

variable [LinearOrder ι]

section
variable (r W g s G h u)

/-- Focus inputs at all sufficiently large rounds together with
ultrafilters on those rounds and the stage lottery. -/
structure Scope where
  pace : Pace r W
  early : ℕ
  C (n : Set.Ici early) : Stage (r n) → ℝ → Y n
  path (n : Set.Ici early) : Stage (r n) → Blob (I n) → Finset (Axis ι) → Profile
  good (n : Set.Ici early) : Focus (r n) (g n) (s n) (G n) (h n) (C n) (path n)
  cofinal : ↑u ≤ (atTop : Filter ℕ)
  base : Ultrafilter (Set.Ici early)
  down : Tendsto (fun n : Set.Ici early => n.val) base u
  deck : Deck base (fun n => Stage (r n))
  raw (n : Set.Ici early) x : 0 ≤ h n x

end
namespace Scope

theorem make (hr : Pace r W) (hu : ↑u ≤ (atTop : Filter ℕ))
    (rows : ∀ᶠ n in atTop, ∃ C path, Focus (r n) (g n) (s n) (G n) (h n) C path)
    (nn : ∀ n x, 0 ≤ h n x) :
    Nonempty (Scope W r s g G h u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp rows
  choose C path good using (fun i : Set.Ici N => hN _ i.2)
  let b := u.comap (Subtype.val_injective (p := (· ∈ Set.Ici N)))
    (by rw [Subtype.range_val]; exact hu (eventually_ge_atTop _))
  obtain ⟨d⟩ := Deck.exists_lift b (fun n => Stage (r n))
  exact ⟨hr,N,C,path,good,hu,b,tendsto_comap,d,fun n => nn n⟩

variable (p : Scope W r s g G h u)

abbrev Pair := Σ n : Set.Ici p.early, Stage (r n)
abbrev n (i : p.Pair) := i.1.val
abbrev v := p.deck.v
abbrev cut (i : p.Pair) := p.C i.1 i.2

abbrev plate : Plate u where
  I := p.Pair
  n := p.n
  v := p.v
  tendsto := p.down.comp p.deck.base

lemma index : Tendsto p.n p.v atTop :=
  p.plate.tendsto.mono_right p.cofinal

def scope (z : ℝ) : Microscope Y p.plate where
  row i := (p.good i.1).lens i.2 z

include p in
lemma W_pos : 0 < W := by
  rw [← p.pace.w p.early]
  exact (p.good ⟨_,Set.self_mem_Ici⟩).W_pos

lemma big : Tendsto (fun i => ((r (p.n i)).N:ℝ)) p.v atTop := by
  simp_rw [p.pace.N]
  exact tendsto_natCast_atTop_atTop.comp p.index

lemma log_big : Tendsto (fun i => (r (p.n i)).L) p.v atTop :=
  tendsto_log_atTop.comp p.big

lemma range : Profile.RangeOK p.v (fun i => (r (p.n i)).ε)
    (fun i => log (r (p.n i)).L) := by
  have h := (p.pace.const_ε 1).comp p.index
  exact ⟨by simpa [Function.comp_def] using h, tendsto_log_atTop.comp p.log_big⟩

lemma window (z) : ∀ᶠ i in p.v, |z| ≤ log (r (p.n i)).L :=
  p.range.large.eventually (eventually_ge_atTop _)

section
variable (a : ∀ n : Set.Ici p.early, Blob (I n))

def initial (i : p.Pair) :=
  start (G (p.n i)) (p.C i.1) i.2 ((g (p.n i)).simplex (a i.1))

def along (S) (i : p.Pair) := p.path i.1 i.2 (a i.1) S

lemma along_initial : p.along a Finset.univ = p.initial a :=
  funext fun i => (p.good i.1).first i.2 _

variable (d : Axis ι → ℝ)
  (ha : ∀ᶠ n : Set.Ici p.early in p.base, Visit (r n) (s n) (a n) ∧ slope (r n) (a n) = d)
include ha

theorem matches_path {S} (up : Profile.Upper S) :
    Profile.Matched p.v d S (p.along a S) := by
  refine Profile.matching p.range ?_ ?_ up
  · filter_upwards [p.deck.base.eventually ha] with i hi
    rw [← hi.2]
    exact (p.good i.1).move i.2 _ hi.1
  · rw [p.along_initial]
    intro z c hc
    have e := (((Round.tendsto_searchErr p.pace.k).comp p.index).const_sub 1).mul_const (decay z)
    rw [sub_zero,one_mul] at e
    filter_upwards [p.window z, e.eventually (le_mem_nhds hc)] with i hi lo
    exact lo.trans ((p.good i.1).lower i.2 z hi)

theorem matched : Profile.Matched p.v d Finset.univ (p.initial a) := by
  rw [← p.along_initial]
  exact p.matches_path a d ha (fun _ _ _ _ => Finset.mem_univ _)

end

/-- Rank match on every starting cut. -/
theorem rank (z : ℝ) :
    Tendsto (fun i => size (p.cut i z) / i.2.advance) p.v (𝓝 (decay z)) := by
  choose a v using (fun n => (p.good n).basic)
  exact (p.matched a (basicSlope ι) (.of_forall v)).rank z

theorem ratio (z : ℝ) :
    Tendsto (fun i => size (p.cut i z) / size (p.cut i 0)) p.v (𝓝 (decay z)) := by
  have lim := (p.rank z).div (p.rank 0) (decay_pos _).ne'
  rw [show decay 0 = 1 by simp [decay],div_one] at lim
  refine lim.congr (fun i => ?_)
  rw [Pi.div_apply,div_div_div_cancel_right₀ ((p.good i.1).advance_pos i.2).ne']

theorem rank_log (z : ℝ) :
    ∃ c, ∀ᶠ i : p.Pair in p.v, 0 < size (p.cut i z) ∧
      |log (size (p.cut i z)) + i.2.T^2/2| ≤ c * log (p.n i) := by
  let a  : ℝ := ((4+3*(r 0).D) * (100*(r 0).D))
  refine ⟨a+1, ?_⟩
  have t := ((p.rank z).log (decay_pos _).ne').abs
  filter_upwards [(p.rank z).eventually (lt_mem_nhds (decay_pos z)),
    t.eventually (ge_mem_nhds (lt_add_one _)),
    p.log_big.eventually (eventually_ge_atTop (|log (decay z)|+1))]
    with i hi l b
  have adv := (p.good i.1).advance_pos i.2
  have sz := (div_pos_iff_of_pos_right adv).mp hi
  rw [log_div sz.ne' adv.ne'] at l
  refine ⟨sz,?_⟩
  rw [show log (p.n i) = (r (p.n i)).L by rw [Round.L,p.pace.N],add_mul,one_mul]
  apply le_trans _ (add_le_add ((p.good i.1).advance_log i.2) (l.trans b))
  rw [add_comm _ (i.2.T^2/2),add_comm _ (i.2.T^2/2)]
  exact le_trans (by rw [add_assoc,add_sub_cancel]) (abs_add_le ..)

def rawCost (z : ℝ) (i : p.Pair) := (h _ (p.cut i z)).untopD 0

lemma raw_eq (z) (i) : h _ (p.cut i z) = ↑(p.rawCost z i) := by
  have l := ((p.good i.1).cost i.2 z).trans_lt (WithTop.coe_lt_top _)
  unfold rawCost
  cases e : h _ (p.cut i z)
  · exact (l.ne e).elim
  · rfl

lemma raw_nonneg (z i) : 0 ≤ p.rawCost z i := by
  rw [← WithTop.coe_le_coe, ← p.raw_eq,WithTop.coe_zero]
  exact p.raw _ _

lemma raw_small (z i) : p.rawCost z i ≤ i.2.advance / (r i.1).N := by
  apply le_trans _ ((p.good i.1).midnight_small i.2)
  rw [← WithTop.coe_le_coe, ← p.raw_eq]
  exact (p.good i.1).cost _ _

lemma cost_lim (z) : Tendsto (fun i => p.rawCost z i / i.2.advance) p.v (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop p.big)
    (fun i => div_nonneg (p.raw_nonneg ..) ((p.good i.1).advance_pos i.2).le) (fun i => ?_)
  rw [div_le_iff₀ ((p.good i.1).advance_pos i.2),div_mul_eq_mul_div,one_mul]
  exact p.raw_small ..

theorem cost_ratio (z) : Tendsto (fun i => p.rawCost z i / size (p.cut i z)) p.v (𝓝 0) := by
  have lim := (p.cost_lim z).div (p.rank z) (decay_pos _).ne'
  rw [zero_div] at lim
  exact lim.congr (fun i => div_div_div_cancel_right₀ ((p.good i.1).advance_pos i.2).ne' _ _)

lemma rank_lens (z) :
    Tendsto (fun i => ((p.scope z).row i).rank) p.v (𝓝 W) := by
  have lim := (p.rank z).const_mul (W/decay z)
  rw [div_mul_cancel₀ _ (decay_pos _).ne'] at lim
  refine lim.congr (fun i => ?_)
  simpa only [scope,p.pace.w] using ((p.good i.1).rank_factored i.2 z).symm

theorem sharp (z) : (p.scope z).Sharp W G h := by
  refine ⟨p.rank_lens z, ?_, ?_, ?_⟩
  · refine ⟨p.rawCost z, fun i => ?_, fun d hd => ?_⟩
    · change h _ (p.cut i z) ≤ _
      rw [p.raw_eq,WithTop.coe_le_coe]
      exact le_mul_of_one_le_right (p.raw_nonneg ..) ((p.good i.1).zoom_one i.2)
    · have lim := (p.cost_lim z).const_mul (W/decay z)
      rw [mul_zero] at lim
      apply (lim.eventually (gt_mem_nhds hd)).mono
      intro i hi
      apply lt_of_eq_of_lt _ hi
      change (r _).W / _ * _ = _
      rw [p.pace.w, ← div_div, ← mul_div_assoc, mul_div_right_comm]
  · intro f a b _ box
    have lim := p.range.small.const_mul (W/decay z)
    rw [mul_zero] at lim
    have bound : ∀ᶠ i in p.v, ((p.scope z).row i).loss (G _ (f _)) a ∈ Set.Icc 0
        (W/decay z * (r (p.n i)).ε) := by
      filter_upwards [p.window z,p.big.eventually (eventually_ge_atTop (-a)),
        p.big.eventually (eventually_ge_atTop b)] with i k lo hi
      simpa only [scope,p.pace.w] using (p.good i.1).loss i.2 (neg_le.mp lo) (box _).1
        ((box _).2.trans (Score.const_mono hi)) k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  · intro f g a t b ha hb boxf boxg d hd
    choose fee nn mean est using fun n => (p.good n).cross ha hb (boxf n) (boxg n)
    have van := p.deck.vanish (fun i => fee i.1 i.2) (fun i => nn _ _) (by
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((Round.tendsto_searchErr p.pace.k).comp (p.down.mono_right p.cofinal))
        (fun _ => Finset.expect_nonneg (fun _ _ => nn _ _)) mean)
    have lim := (((p.rank_lens z).sub_const W).const_mul b).add
      ((van.const_mul (1+|a|+|b|)).const_mul W)
    simp only [sub_self,mul_zero,add_zero] at lim
    filter_upwards [p.window z,lim.eventually (ge_mem_nhds hd)] with i hz hi
    apply (est i.1 i.2 z hz).trans
    rw [p.pace.w]
    exact add_le_add le_rfl hi

open Finset

omit [LinearOrder ι] in
private lemma integrate {d : Axis ι → ℝ} (hd : 1 ≤ d ⊥) {t} (ht : t ≤ 1) :
    (∫ u in t..1, simplexVol (fun i : ι => d i) u) / d ⊥ ≤
      ∫ u in t..1, Box.vol univ d u := by
  let e : Axis ι → ℝ := WithBot.recBotCoe 1 (fun i => d i)
  have a : Antitone (simplexVol (fun i : ι => e i)) := by
    rw [← funext (Box.simplex (d:=e) rfl)]
    exact Box.anti _ _
  rw [← intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on ht (a.intervalIntegrable.div_const _)
    (Box.anti _ _).intervalIntegrable (fun _ _ => Box.simplex_le hd _)

theorem weak (R : ℝ → Relay X u)
    (seen : ∀ z, (R z).Sees (p.scope z) G) :
    WeakReaches (fun z => (R z).tr) g s W := by
  intro a B k hk m hm ha t ht ht'
  let d : Axis ι → ℝ := WithBot.recBotCoe (bandRate B.len * (B.μ/W*m))⁻¹ k
  have vis : ∀ᶠ n : Set.Ici p.early in p.base,
      Visit (r n) (s n) (a n) ∧ slope (r n) (a n) = d := by
    have D := p.down.mono_right p.cofinal
    filter_upwards [D.eventually ha,D.eventually (visits p.pace hk hm ha)] with n hn v
    exact ⟨v, by unfold slope; rw [yieldBand, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2,p.pace.w]⟩
  have match' := p.matched _ _ vis
  have hd : 1 ≤ d ⊥ := by
    obtain ⟨n,v,e⟩ := vis.exists
    rw [← e]
    exact v.band_one (p.good n).toReady
  let f n := (g n).simplex (a n)
  let c z := decay z * ((R z).tr.send (fun n => (f n).op)).op.call t
  obtain ⟨fd,low⟩ := match'.coverage p.W_pos.le ht' (c := c) (by
    intro z
    have h := (seen z f 0 1 zero_le_one (fun n => ⟨(g n).simplex_nonneg _,
      (g n).simplex_le_one _⟩) t).const_mul (decay z)
    refine h.congr (fun i => ?_)
    have b := (p.good i.1).budget i.2 (f i.1) ht ht' z
    rw [p.pace.w] at b
    exact b.symm)
  refine ⟨fd,fun z => ?_⟩
  have card : dimAxes ι = (univ : Finset (Axis ι)).card := by
    rw [card_univ]
    change _ = Fintype.card (Option ι)
    simp [dimAxes,Nat.card_eq_fintype_card]
  rw [card]
  apply le_trans _ (low z)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (integrate hd ht'.le) (decay_nn z)) p.W_pos.le)
  change _ ≤ W * (decay z * ((∫ u in t..1, simplexVol k u) /
    (bandRate B.len * (B.μ/W*m))⁻¹))
  apply le_of_eq
  have := p.W_pos
  rw [div_inv_eq_mul]
  field_simp

private lemma ll_unique {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
    (a b : LengthLattice L) : a = b := by
  obtain ⟨x,h,d⟩ := a; obtain ⟨y,i,e⟩ := b
  have : x = y := funext fun z => by simpa [h.bot,i.bot] using (d z ⊥).symm.trans (e z ⊥)
  cases this; rfl

theorem reach (hm : ∀ n, size (⊤:X n) = W) (hg : ∀ᶠ n in atTop, (g n).Good W)
    (R : ℝ → Relay X u) (seen : ∀ z, (R z).Sees (p.scope z) G) :
    ∀ z, Reaches (R z).tr g s W := by
  apply (p.weak R seen).reaches p.cofinal
  · intro n
    rw [size_dual]; simp [hm]
  · filter_upwards [hg] with n hn
    exact (congrArg (fun len => @Layout.Good _ _ _ (g n) _ _ _ len W)
      (ll_unique _ _)).mp hn

end Scope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move
