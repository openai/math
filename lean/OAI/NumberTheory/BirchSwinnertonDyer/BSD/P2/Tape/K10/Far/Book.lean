module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far

open MeasureTheory
variable {A : Arith} {X : A.C}

abbrev Book (X : A.C) := List (ℝ → Cut X)

namespace Book

def finish : Book X → ℝ → Cut X
  | [] => ⊤
  | u :: l => u ⊓ finish l

lemma finish_append (l l' : Book X) :
    finish (l ++ l') = finish l ⊓ finish l' := by
  induction l with
  | nil => simp [finish]
  | cons u l ih => simp [finish, ih, inf_assoc]

def Valid (l : Book X) := ∀ u ∈ l, Free u

variable {l l' : Book X} {u : ℝ → Cut X}

lemma valid_cons : Valid (u :: l) ↔ Free u ∧ Valid l := by simp [Valid]

lemma Valid.rat (h : Valid l) (n) : Rational (finish l n) := by
  induction l with
  | nil => exact rational_top X
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp h
    exact (hu.rat n).inf (ih hl)

/-- Summation along successive intersections. -/
def tally (e : (ℝ → Cut X) → (ℝ → Cut X) → ℝ) : Book X → (ℝ → Cut X) → ℝ
  | [], _ => 0
  | u :: l, y => e y u + tally e l (y ⊓ u)

lemma tally_append (e) (l l' : Book X) (y) :
    tally e (l ++ l') y = tally e l y + tally e l' (y ⊓ finish l) := by
  induction l generalizing y with
  | nil => simp [tally, finish]
  | cons u l ih => simp [tally, finish, ih, inf_assoc, add_assoc]

def rankLoss (ω : Ultrafilter ℝ) (l : Book X) (y : ℝ → Cut X) :=
  meanRank ω y - meanRank ω (y ⊓ finish l)

lemma rankLoss_nonneg (ω) (l : Book X) (y) : 0 ≤ rankLoss ω l y :=
  sub_nonneg.mpr (le_of_tendsto_of_tendsto' (lim_rank ..) (lim_rank ..)
    fun _ => size_mono inf_le_left)

lemma rankLoss_le (ω) (l : Book X) (y) : rankLoss ω l y ≤ mass X :=
  (sub_le_self _ (meanRank_nonneg ..)).trans (meanRank_le ..)

variable [Shifts A] [Bundle X]

def Earn (cap : Cut X) (r a : ℝ) (l : Book X) :=
  ∀ y : ℝ → Cut X, (∀ n, Rational (y n)) → (∀ n, y n ≤ cap) →
    ∀ ω : Ultrafilter ℝ, ω.toFilter ≤ atTop →
      ∃ z : TimeAxis → ℝ, Integrable z ∧ HasCompactSupport z ∧
        r * rankLoss ω l y - a ≤ (∫ x, z x) ∧
        ∀ᶠ B in atTop, ∀ G : Germ, G.ω = ω → z G.θ ≤ tally (G.excess B) l y

structure Ticket (cap : Cut X) (r a : ℝ) (l : Book X) : Prop where
  valid : Valid l
  earn : Earn cap r a l

variable {cap : Cut X} {r a a' : ℝ}

lemma Ticket.nil (ha : 0 ≤ a) : Ticket cap r a [] := by
  refine ⟨by simp [Valid], fun y _ _ _ _ =>
    ⟨0,integrable_zero ..,HasCompactSupport.zero, ?_, ?_⟩⟩
  · simpa [rankLoss, finish] using ha
  · simp [tally]

lemma Ticket.append (h : Ticket cap r a l) (k : Ticket cap r a' l') :
    Ticket cap r (a + a') (l ++ l') := by
  constructor
  · exact fun _ m => (List.mem_append.mp m).elim (h.valid _) (k.valid _)
  · intro y ry le ω hω
    obtain ⟨z,iz,cz,hz,bz⟩ := h.earn y ry le ω hω
    obtain ⟨z',iz',cz',hz',bz'⟩ := k.earn (y ⊓ finish l)
      (fun n => (ry n).inf (h.valid.rat n)) (fun n => inf_le_left.trans (le n)) ω hω
    refine ⟨z+z',iz.add iz',cz.add cz',?_,?_⟩
    · rw [integral_add' iz iz']
      refine le_trans ?_ (add_le_add hz hz')
      unfold rankLoss
      rw [finish_append, inf_assoc]
      linarith
    · filter_upwards [bz,bz'] with B b b' G e
      rw [tally_append]
      exact add_le_add (b G e) (b' G e)

lemma Ticket.weaken {r' : ℝ} {c : Cut X} (h : Ticket cap r a l) (hc : c ≤ cap)
    (hr : r' ≤ r) (ha : a ≤ a') : Ticket c r' a' l := by
  refine ⟨h.valid, fun y ry le ω hω => ?_⟩
  obtain ⟨z,i,k,hz,b⟩ := h.earn y ry (fun n => (le n).trans hc) ω hω
  exact ⟨z,i,k,(sub_le_sub (mul_le_mul_of_nonneg_right hr (rankLoss_nonneg ..)) ha).trans hz,b⟩

end Book
open Book

section
variable [Shifts A] [Bundle X]

/-- Ability to impose a test p at price a and threshold r (up to
approximation), with the price certificate `Ticket`. -/
def Pay (cap : Cut X) (r : ℝ) (p : ℝ → Cut X) (a : ℝ) : Prop :=
  ∀ r' < r, ∀ b > a, ∀ ε > (0 : ℝ),
    ∃ l : Book X, Ticket cap r' b l ∧ ∀ᶠ n in atTop, dist (finish l n) (p n) ≤ ε

namespace Pay

variable {cap cap' : Cut X} {r a b : ℝ} {p q : ℝ → Cut X}

lemma top : Pay cap r (fun _ => ⊤) 0 :=
  fun _ _ _ h _ he => ⟨[],Ticket.nil h.le,Eventually.of_forall fun _ => by simpa [finish] using he.le⟩

lemma raise (h : Pay cap r p a) (ha : a ≤ b) : Pay cap r p b :=
  fun _ hr _ hb => h _ hr _ (ha.trans_lt hb)

lemma lower {s} (h : Pay cap r p a) (hr : s ≤ r) : Pay cap s p a :=
  fun _ hs => h _ (hs.trans_le hr)

lemma shrink (h : Pay cap r p a) (hc : cap' ≤ cap) : Pay cap' r p a := by
  intro _ hr _ ha _ he
  obtain ⟨l,t,d⟩ := h _ hr _ ha _ he
  exact ⟨l,t.weaken hc le_rfl le_rfl,d⟩

lemma inf (h : Pay cap r p a) (k : Pay cap r q b) : Pay cap r (fun n => p n ⊓ q n) (a+b) := by
  intro _ hr c hc ε hε
  obtain ⟨x,hx,xl⟩ := exists_between (show a < c - b by linarith)
  obtain ⟨l,t,d⟩ := h _ hr _ hx _ (half_pos hε)
  obtain ⟨l',t',d'⟩ := k _ hr (c-x) (by linarith) _ (half_pos hε)
  have ht := t.append t'
  rw [add_sub_cancel] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [d,d'] with n e e'
  rw [finish_append]
  exact (dist_inf_le_add ..).trans ((add_le_add e e').trans_eq (add_halves _))

lemma fin {ι : Type*} {s : Finset ι} {p : ι → ℝ → Cut X} {a : ι → ℝ}
    (h : ∀ i ∈ s, Pay cap r (p i) (a i)) :
    Pay cap r (fun n => s.inf (fun i => p i n)) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using top
  | insert i s hi ih =>
    simp only [Finset.inf_insert, Finset.sum_insert hi]
    exact (h i (by simp)).inf (ih (fun j hj => h j (by simp [hj])))

lemma endpoint (h : ∀ r' < r, Pay cap r' p a) : Pay cap r p a := by
  intro _ hr
  obtain ⟨r',h₁,h₂⟩ := exists_between hr
  exact h _ h₂ _ h₁

lemma close (h : ∀ δ > (0 : ℝ), ∃ q, Pay cap (r - δ) q (a + δ) ∧
    ∀ᶠ n in atTop, dist (q n) (p n) ≤ δ) : Pay cap r p a := by
  intro r' hr b hb ε hε
  obtain ⟨δ,hδ,hlt⟩ := exists_between (lt_min (lt_min (sub_pos.mpr hr) (sub_pos.mpr hb)) (half_pos hε))
  rw [lt_min_iff,lt_min_iff] at hlt
  obtain ⟨q,hq,d⟩ := h δ hδ
  obtain ⟨l,t,d'⟩ := hq r' (by linarith) b (by linarith) δ hδ
  refine ⟨l,t,?_⟩
  filter_upwards [d,d'] with n e e'
  exact (dist_triangle ..).trans ((add_le_add e' e).trans (by linarith))

lemma of_ticket {l : Book X} (t : Ticket cap r a l)
    (h : Tendsto (fun n => dist (finish l n) (p n)) atTop (𝓝 0)) :
    Pay cap r p a :=
  fun _ hr _ ha _ he => ⟨l, t.weaken le_rfl hr.le ha.le, h.eventually_le_const he⟩

end Pay

/-! ## Turning in the ticket -/

private lemma common_window (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop)
    (f : ℝ × Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K * i.2.σ)
    (z : TimeAxis → ℝ) (hz : Integrable z) (hc : HasCompactSupport z)
    (h : ∀ G : Germ, G.ω = ω →
      ∃ x, Tendsto (fun i => f i / i.2.σ) G.ultra.toFilter (𝓝 x) ∧ z G.θ ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ω.toFilter, ∃ S : Finset Chair, (∫ x, z x) ≤ (∑ s ∈ S, f (n,s)) + ε := by
  classical
  obtain ⟨a,ha⟩ := hc.isCompact.bddBelow_image TimeType.continuous_t.continuousOn
  obtain ⟨b,hb⟩ := hc.isCompact.bddAbove_image TimeType.continuous_t.continuousOn
  let F := Classical.ofNonempty (α := Level)
  let C (g : F.G) : TimeCell := ⟨F,g,a,max a b + 1,by linarith [le_max_left a b]⟩
  have cov : (∫ x, z x) = ∑ g, ∫ x in (C g).set, z x := by
    rw [← integral_biUnion_finset _ (fun _ _ => TimeCell.measurableSet_set _) _
      (fun _ _ => hz.integrableOn)]
    · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
      by_contra hn
      have hx' : x ∈ tsupport z := subset_tsupport _ hn
      apply hx
      refine mem_iUnion₂.mpr ⟨F.res x.g,Finset.mem_univ _,⟨ha ⟨x,hx',rfl⟩,?_⟩,rfl⟩
      exact (hb ⟨x,hx',rfl⟩).trans_lt
        ((le_max_right a b).trans_lt (lt_add_one _))
    · exact fun _ _ _ _ hne => Set.disjoint_left.mpr
        (fun _ hx hy => hne (hx.2.symm.trans hy.2))
  let N := (Fintype.card F.G : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have E := eventually_all.mpr fun g => mean_net (C g) ω hω f hf z hz.integrableOn
    (fun G hG _ => h G hG) (div_pos hε hN)
  filter_upwards [E] with n e
  refine ⟨Finset.univ.biUnion (fun g => (C g).sectors n), ?_⟩
  rw [Finset.sum_biUnion,cov]
  · refine (Finset.sum_le_sum (fun g _ => e g)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      mul_div_cancel₀ ε hN.ne']
  · intro g _ g' _ hne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hne ((((C g).mem_sectors _ _).mp hx).2.symm.trans (((C g').mem_sectors _ _).mp hy).2)

end

variable [Shifts A] [H.Good A] [Neutral X]
namespace Book

variable {y : ℝ → Cut X} {l : Book X}

def excessAt (b : ℝ) (l : Book X) (y : ℝ → Cut X) (i : ℝ × Chair) :=
  tally (fun v u => (i.2.slice A b).excess (v i.1) (u i.1)) l y

omit [H.Good A] in
lemma excessAt_lim (G : Germ) {b} (hb : 0 ≤ b) (l : Book X) (y : ℝ → Cut X) :
    Tendsto (fun i => excessAt b l y i / i.2.σ) G.ultra.toFilter
      (𝓝 (tally (G.excess b) l y)) := by
  induction l generalizing y with
  | nil => simp [excessAt,tally]
  | cons u l ih =>
    exact ((G.lim_excess hb y u).add (ih (y ⊓ u))).congr'
      (Eventually.of_forall fun _ => (add_div ..).symm)

lemma excessAt_bound (hl : Valid l) (hy : ∀ n, Rational (y n)) (b) (i) :
    0 ≤ excessAt b l y i ∧
    excessAt b l y i ≤ size (y i.1) * (i.2.slice A b).cost := by
  let d := i.2.slice A b
  induction l generalizing y with
  | nil => exact ⟨le_rfl,mul_nonneg (size_nonneg _) d.cost_nonneg⟩
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp hl
    obtain ⟨p,e⟩ := ih hl (y := y ⊓ u) (fun n => (hy n).inf (hu.rat n))
    refine ⟨add_nonneg (d.excess_nonneg (hy _).visible (hu.rat _).visible) p, ?_⟩
    have t : d.excess (y i.1) (u i.1) ≤ dirDist (y i.1) (u i.1) * d.cost :=
      sub_le_self _ (dirDist_nonneg ..)
    refine (add_le_add t e).trans_eq ?_
    rw [dirDist, Pi.inf_apply, ← add_mul, sub_add_cancel]

lemma sum_excessAt (hl : Valid l) (hy : ∀ n, Rational (y n)) (b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Finset Chair, (∑ s ∈ S, excessAt b l y (n,s)) ≤
      cutDeg (y n ⊓ finish l n) - cutDeg (y n) + ε := by
  induction l generalizing y ε with
  | nil => simp [excessAt,tally,finish,hε.le]
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp hl
    filter_upwards [ih hl (y := y ⊓ u) (fun n => (hy n).inf (hu.rat n)) (half_pos hε),
      hu.cheap.eventually_const_le (neg_lt_zero.mpr (half_pos hε))] with n e h S
    change ∑ s ∈ S, ((s.slice A b).excess (y n) (u n) + excessAt b l (y ⊓ u) (n,s)) ≤ _
    rw [Finset.sum_add_distrib, ← Depth.excess_sum (hy _).visible (hu.rat _).visible
      (fun _ _ _ _ ne => Chair.slice_coprm A ne b b), finish, Pi.inf_apply, ← inf_assoc]
    refine (add_le_add (Depth.excess_le _ (hy n) (hu.rat n)) (e S)).trans ?_
    rw [Pi.inf_apply]
    linarith only [cutDeg_nonpos (y n ⊔ u n), h]

variable {cap : Cut X} {r a : ℝ}

/-- Integration, after all tests combined. -/
lemma Ticket.bound (t : Ticket cap r a l) (hy : ∀ n, Rational (y n)) (hc : ∀ n, y n ≤ cap)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, cutChi (y n) r ≤ cutChi (y n ⊓ finish l n) r + a + ε := by
  apply mem_iff_ultrafilter.mpr
  intro ω hω
  obtain ⟨z,hiz,hcz,hz,ez⟩ := t.earn y hy hc ω hω
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop 0).and ez).exists
  have bound (i) : |excessAt b l y i| ≤ size (⊤ : Cut X) * b * i.2.σ := by
    obtain ⟨p,e⟩ := excessAt_bound t.valid hy b i
    rw [abs_of_nonneg p, mul_assoc, ← Chair.slice_cost _ A hb]
    exact e.trans (mul_le_mul_of_nonneg_right (size_mono le_top) (Depth.cost_nonneg _))
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  have win := common_window ω hω _ ⟨_,bound⟩ z hiz hcz (fun G hg =>
    ⟨_,excessAt_lim G hb l y,h G hg⟩) hd
  have c := (((lim_rank ω y).sub (lim_rank ω (y ⊓ finish l))).const_mul r).eventually_le_const
    (lt_add_of_pos_right _ hd)
  refine ((win.and ((sum_excessAt t.valid hy b hd).filter_mono hω)).and c).mono ?_
  rintro n ⟨⟨⟨S,hs⟩,e⟩,cn⟩
  specialize e S
  simp only [Pi.inf_apply] at cn
  unfold rankLoss at hz
  unfold δ at hs e cn
  unfold cutChi
  linarith only [hs,e,cn,hz]

lemma Ticket.uniform (t : Ticket cap r a l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Y, Rational Y → Y ≤ cap →
      cutChi Y r ≤ cutChi (Y ⊓ finish l n) r + a + ε := by
  let P (n : ℝ) (Y : Cut X) := cutChi Y r ≤ cutChi (Y ⊓ finish l n) r + a + ε
  have H n : ∃ S, Rational S ∧ S ≤ cap ∧
      (P n S → ∀ Y, Rational Y → Y ≤ cap → P n Y) := by
    by_cases h : ∀ Y, Rational Y → Y ≤ cap → P n Y
    · exact ⟨⊥,rational_bot X,bot_le,fun _ => h⟩
    · push Not at h
      obtain ⟨Y,r,c,h⟩ := h
      exact ⟨Y,r,c,fun p => False.elim (h p)⟩
  choose y hy hc hp using H
  exact (t.bound hy hc hε).mono hp

end Book

lemma Pay.use {cap : Cut X} {r a : ℝ} {p : ℝ → Cut X}
    (h : Pay cap r p a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ S, Rational S ∧ dist S (p n) ≤ ε ∧
      ∀ Y, Rational Y → Y ≤ cap →
        cutChi Y r ≤ cutChi (Y ⊓ S) r + a + ε := by
  let m := size (⊤ : Cut X)
  have hm : 0 ≤ m := size_nonneg _
  let d := (ε / 3) / (m + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨l,t,dl⟩ := h _ (sub_lt_self r hd) (a + ε/3) (by linarith) ε hε
  filter_upwards [dl,t.uniform (show 0 < ε/3 by positivity)] with n dn e
  refine ⟨_, t.valid.rat n,dn,fun Y hY hc => ?_⟩
  have y : d * size Y ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left
      ((show size Y ≤ m from size_mono le_top).trans (le_add_of_nonneg_right zero_le_one)) hd.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by linarith)
  specialize e Y hY hc
  unfold cutChi at *
  linarith only [y,e,mul_nonneg hd.le (size_nonneg (Y ⊓ finish l n))]

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
