module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Double


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp

open SharedCat

variable {O : H.Arith} {U V : Glass O} {ι κ : Type*}

/-- In every frequent subfamily a finite subset spans the whole ambient. -/
def Spans (F : Filter ι) (A : ι → Cut U) : Prop :=
  ∀ p : ι → Prop, (∃ᶠ i in F, p i) → ∃ s : Finset ι, (∀ i ∈ s, p i) ∧ s.sup A = ⊤

variable {F : Filter ι}

theorem Spans.pair {A : ι → Cut U} {B : κ → Cut V} {G : Filter κ}
    (ha : Spans F A) (hb : Spans G B) :
    Spans (F.curry G) (fun x => A x.1 ⊠ B x.2) := by
  classical
  intro p hp
  rw [frequently_curry_iff] at hp
  obtain ⟨s,hs,hs'⟩ := ha _ hp
  choose! t ht ht' using fun i hi => hb _ (hs i hi)
  refine ⟨s.biUnion (fun i => (t i).image (Prod.mk i)), ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ht i hi j hj
  · rw [Finset.sup_biUnion]
    conv_rhs => rw [← lc_top, ← rect_top, ← hs', fin_sup_rect_left]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [Finset.sup_image, ← ht' i hi, fin_sup_rect_right]
    rfl

/-- Rectangle estimate. -/
theorem dirDist_rect_span {s : Finset ι} {A : ι → Cut U} {B : ι → Cut V}
    {D : Cut (U ⧓ V)} {b : ℝ} {H : Cut V}
    (hs : s.sup A = ⊤) (hb : ∀ i ∈ s, b ≤ dirDist (B i) H)
    (hr : ∀ i ∈ s, A i ⊠ B i ≤ D) (K : Cut U) :
    cod K * b ≤ dirDist D (K ⊞ₑ H) := by
  rw [← top_dirDist, ← hs]
  clear hs
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => simpa using dirDist_nonneg D _
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at hb hr
    rw [Finset.sup_insert, dirDist_chain_left le_sup_left K, add_mul, sup_comm (A i) (s.sup A),
      dirDist_sup_of_le _ le_sup_left,
      dirDist_chain_right D (plus_mono (le_sup_right (a := A i)) le_rfl)]
    refine add_le_add (ih hb.2 hr.2 _) ?_
    apply (mul_le_mul_of_nonneg_left hb.1 (dirDist_nonneg (A i) K)).trans
    rw [← dirDist_rect_plus]
    exact dirDist_mono_left (le_inf hr.1 (rect_le_plus_of_left le_sup_left)) _

/-- On some finite grid of each eventual set, choose fillers for a direct
sum decomposition; each must pair with its test inside D. -/
def BasisGrid (F : Filter ι) (Q : ι → Cut V) (D : Cut (U ⧓ V)) :=
  ∀ p : ι → Prop, (∀ᶠ i in F, p i) →
  ∃ s : Finset ι, (∀ i ∈ s, p i) ∧ ∃ A : ι → Cut U, s.sup A = ⊤ ∧
    (∑ i ∈ s, size (A i)) = dim U ∧ ∀ i ∈ s, A i ⊠ Q i ≤ D

theorem rank_grid {s : Finset ι} {A : ι → Cut U} {B : ι → Cut V}
    {D : Cut (U ⧓ V)}
    (hs : s.sup A = ⊤) (ha : (∑ i ∈ s, size (A i)) = dim U)
    (hr : ∀ i ∈ s, A i ⊠ B i ≤ D) (H : Cut V) :
    ∑ i ∈ s, size (A i) * dirDist (B i) H ≤ dirDist D (⊥ ⊞ₑ H) := by
  let f i := A i ⊠ (⊤ : Cut V)
  have sup : s.sup f = ⊤ := by rw [← fin_sup_rect_left,hs,rect_top,lc_top]
  have e := dirDist_shrink_eq s f (fun i => A i ⊠ B i) (⊥ ⊞ₑ H)
    (fun _ _ => rect_mono le_rfl le_top) (by
      rw [sup,top_dirDist,cod_plus,cod_bot]
      simp only [f,dirDist_rect_plus,dirDist_bot,top_dirDist,← Finset.sum_mul,ha,le_refl])
  simpa only [e, dirDist_rect_plus,dirDist_bot] using
    dirDist_mono_left (Finset.sup_le hr) (⊥ ⊞ₑ H)

variable [Gigs O]

/-- Test hypotheses for a fixed twin seam S. -/
structure Tests {M : Scale} (S : Seam M U U) (r : Series U)
    (F : Filter ι) (t : Scale) (Q : ℕ → ι → Cut U) : Prop where
  twin : S.Twin r
  small : Tendsto t ultra (𝓝 0)
  enough : ∃ a : ℝ, 0 < a ∧ M.Goes t a
  spans : ∀ n, Spans F (Q n)
  compat : ∀ n i, S.Compatible r (Q n i)
  valid : ∀ᶠ n in ultra, ∀ i, size (Q n i) = t n ∧
    Q n i ⊓ r n = ⊥ ∧ Q n i ⊠ Q n i ≤ S.d n

namespace Tests

variable {M : Scale} {S : Seam M U U} {r : Series U} {t : Scale}
variable {Q : ℕ → ι → Cut U} (h : Tests S r F t Q)
include h

theorem transverse {x : Cut U} (hx : S.Compatible r x) (hp : 0 < cod x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in ultra, ∀ᶠ i in F, (1-δ) * t n ≤ dirDist (Q n i) x := by
  by_contra hh
  obtain ⟨a,ha,l⟩ := h.enough
  have low : cod x * (δ*a) ≤ dirDist (S.Rc r x) (S.Lc r x) := by
    refine ((l.const_mul δ).const_mul _).le (S.cap_dr _ _ _ _) ?_
    filter_upwards [Ultrafilter.eventually_not.mpr hh, h.valid] with n hn hv
    obtain ⟨s,hs,hs'⟩ := h.spans n _ (not_eventually.mp hn)
    refine dirDist_rect_span (B := fun i => Q n i ⊓ x) hs' ?_ ?_ _
    · intro i hi
      have hb := not_le.mp (hs i hi)
      rw [dirDist, (hv i).1] at hb
      rw [dirDist, inf_right_comm, (hv i).2.1, bot_inf_eq, size_bot]
      linarith only [hb]
    · exact fun i _ => le_inf ((rect_mono le_rfl inf_le_left).trans (hv i).2.2)
        (rect_le_plus_of_right inf_le_right)
  rw [← hx,dirDist_self] at low
  exact (mul_pos hp (mul_pos hδ ha)).not_ge low

end Tests

def FlexStep (P : Cut U → Prop) (q : Cut U) :=
  ∀ x, P x → size q / 2 ≤ dirDist q x → P (q ⊔ x)

structure Flexible (F : Filter ι) (Q : ℕ → ι → Cut U) (P : Cut U → Prop) : Prop where
  step : ∀ᶠ n in ultra, ∀ᶠ i in F, FlexStep P (Q n i)

namespace Tests
variable {M : Scale} {S : Seam M U U} {r : Series U} {t : Scale}
variable {Q : ℕ → ι → Cut U} (h : Tests S r F t Q)
variable [F.NeBot] {P : Cut U → Prop}

include h

/-- Greedy enlargement with finitely many gain requirements. -/
theorem enlarge {H : Cut U} {c : ℝ} {P : Cut U → Prop}
    (hc : 0 ≤ c) (hc' : c ≤ cod H) (hH : S.Compatible r H)
    (fl : Flexible F Q P) (hP : P H)
    [Finite κ] (A : κ → Cut U) (hA : ∀ i, S.Compatible r (A i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, H ≤ k ∧ k ∈ closure {x | P x ∧ c ≤ cod x} ∧ S.Compatible r k ∧ cod k = c ∧
      ∀ i, min c (dirDist (A i) H) ≤ dirDist (A i) k + ε := by
  have vd : 0 < dim U + 1 := add_pos_of_nonneg_of_pos (dim_nonneg _) one_pos
  let δ := min 1 (ε / (dim U + 1))
  have pd : 0 < δ := lt_min one_pos (div_pos hε vd)
  have bd : δ ≤ 1 := min_le_left ..
  let Meets q x := (1-δ/2) * size q ≤ dirDist (X := Cut U) q x
  let eligible x q :=
    (q = ⊥ ∨ ∃ n i, q = Q n i) ∧ FlexStep P q ∧
    size q ≤ cod x - c ∧ Meets q x ∧
    ∀ i, δ ≤ cod (A i ⊔ x) → Meets q (A i ⊔ x)
  have greedy (x : Cut U) (hc : c ≤ cod x) :
      ∃ q, eligible x q ∧ ∀ y, eligible x y → size y / 2 ≤ size q := by
    have z : eligible x ⊥ :=
      ⟨.inl rfl,fun x hx _ => by simpa,
       by simpa, by simp [Meets], by simp [Meets]⟩
    let s := size '' {q | eligible x q}
    have b : BddAbove s := ⟨dim U, Set.forall_mem_image.mpr fun y _ => size_le y⟩
    rcases le_or_gt (sSup s) 0 with g | g
    · exact ⟨⊥,z,fun y hy => (half_le_self (size_nonneg y)).trans
        ((le_csSup b ⟨y,hy,rfl⟩).trans (g.trans (size_nonneg _)))⟩
    obtain ⟨_,⟨q,hq,rfl⟩,l⟩ := exists_lt_of_lt_csSup (s := s) ⟨_,⊥,z,rfl⟩ (half_lt_self g)
    exact ⟨q,hq,fun y hy => (div_le_div_of_nonneg_right (le_csSup b ⟨y,hy,rfl⟩) (by norm_num)).trans l.le⟩
  choose! f e half using greedy
  let u : ℕ → Cut U := Nat.rec H fun _ x => f x ⊔ x
  have budget (n) : c ≤ cod (u n) := by
    induction n with
    | zero => exact hc'
    | succ n ih =>
      have a := (dirDist_le_size _ (u n)).trans (e _ ih).2.2.1
      rw [dirDist_cod, sub_le_sub_iff_left] at a
      exact a
  have gain (n) : size (f (u n))/2 ≤ dirDist (f (u n)) (u n) := by
    refine le_trans ?_ (e _ (budget n)).2.2.2.1
    linarith only [mul_le_mul_of_nonneg_right bd (size_nonneg (f (u n)))]
  have ok (n) : P (u n) ∧ S.Compatible r (u n) := by
    induction n with
    | zero => exact ⟨hP,hH⟩
    | succ n ih =>
      have hn := e _ (budget n)
      refine ⟨hn.2.1 _ ih.1 (gain n), h.twin.sup ?_ ih.2⟩
      rcases hn.1 with z | ⟨m,i,z⟩
      · rw [z]; exact h.twin.bot
      · rw [z]; exact h.compat m i
  let k := ⨆ n, u n
  have tu : Tendsto u atTop (𝓝 k) :=
    tendsto_atTop_iSup (monotone_nat_of_le_succ fun _ => le_sup_right)
  have ts := continuous_size.continuousAt.tendsto.comp tu
  have ck := h.twin.closed.mem_of_tendsto tu (Eventually.of_forall fun n => (ok n).2)
  refine ⟨k, le_iSup u 0,
    mem_closure_of_tendsto tu (Eventually.of_forall fun n => ⟨(ok n).1,budget n⟩),ck,?_,?_⟩
  · refine le_antisymm ?_ (ge_of_tendsto' (tendsto_const_nhds.sub ts) budget)
    by_contra! bp
    have seek (i) : ∀ᶠ z in ultra.curry F, δ ≤ cod (A i ⊔ k) →
        Meets (Q z.1 z.2) (A i ⊔ k) := by
      by_cases hi : δ ≤ cod (A i ⊔ k)
      · rw [eventually_curry_iff]
        filter_upwards [h.transverse (h.twin.sup (hA i) ck)
          (pd.trans_le hi) (half_pos pd), h.valid] with m hm hv
        exact hm.mono fun j hj _ => by unfold Meets; rwa [(hv j).1]
      · exact Eventually.of_forall fun _ g => (hi g).elim
    obtain ⟨m,ti,xm,v,b,k'⟩ := ((eventually_curry_iff.mp (eventually_all.mpr seek)).and
      ((h.transverse ck (hc.trans_lt bp) (half_pos pd)).and
      (h.valid.and ((h.small.eventually (gt_mem_nhds (sub_pos.mpr bp))).and fl.step)))).exists
    obtain ⟨j,tj,xj,j'⟩ := (ti.and (xm.and k')).exists
    let q := Q m j
    have bq : size q = t m := (v j).1
    have mq : Meets q k := by unfold Meets; rwa [bq]
    have late (i) : ∀ᶠ n in atTop, δ ≤ cod (A i ⊔ u n) → Meets q (A i ⊔ u n) := by
      rcases lt_or_ge (cod (A i ⊔ k)) δ with lt | ge
      · have tu' : Tendsto (fun n => cod (A i ⊔ u n)) atTop (𝓝 (cod (A i ⊔ k))) :=
          tendsto_const_nhds.sub (continuous_size.continuousAt.tendsto.comp
            (tendsto_const_nhds.sup_nhds tu))
        exact (tu'.eventually (gt_mem_nhds lt)).mono fun _ g i => (g.not_ge i).elim
      · exact Eventually.of_forall fun n _ => le_trans (tj i ge)
          (dirDist_anti_right _ (sup_le_sup le_rfl (le_iSup u n)))
    have ts' := (ts.comp (tendsto_add_atTop_nat 1)).sub ts
    rw [sub_self] at ts'
    apply (by rw [bq]; exact div_pos (t.pos _) (by norm_num) : 0 < size q / 4).not_ge
    apply ge_of_tendsto ts'
    filter_upwards [eventually_all.mpr late] with n l
    have un : u n ≤ k := le_iSup u n
    have a := half _ (budget n) q
      ⟨.inr ⟨m,j,rfl⟩,j',bq.le.trans (b.le.trans (sub_le_sub_right (cod_anti un) _)),
        le_trans mq (dirDist_anti_right _ un),l⟩
    have g := gain n
    rw [dirDist_eq_size_sup_sub] at g
    exact le_trans (by linarith only [a]) g
  · intro i
    let a := min c (dirDist (A i) H)
    have inv (n) : a ≤ dirDist (A i) (u n) + δ + δ * size (u n) := by
      induction n with
      | zero =>
        change a ≤ dirDist (A i) H + δ + δ * size H
        linarith only [show a ≤ dirDist (A i) H from min_le_right ..,
          pd,mul_nonneg pd.le (size_nonneg H)]
      | succ n ih =>
        rcases lt_or_ge (cod (A i ⊔ u n)) δ with lt | ge
        · rw [dirDist_cod]
          have g : A i ⊔ u n ≤ A i ⊔ u (n+1) := sup_le_sup le_rfl le_sup_right
          linarith only [show a ≤ c from min_le_left .., lt, budget (n+1),
            cod_anti g,mul_nonneg pd.le (size_nonneg (u (n+1)))]
        · have g := gain n
          have h := (e _ (budget n)).2.2.2.2 i ge
          unfold Meets at h
          change a ≤ dirDist _ (_ ⊔ _) + _ + _ * size (_ ⊔ _)
          rw [dirDist_eq_size_sup_sub] at ih g h ⊢
          rw [sup_left_comm] at h
          linarith only [ih,mul_le_mul_of_nonneg_left g pd.le,h,
            size_sup_le (f (u n)) (u n)]
    have l : a ≤ dirDist (A i) k + δ + δ * size k :=
      ge_of_tendsto' (((continuous_dirDist.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds tu)).add tendsto_const_nhds).add (ts.const_mul _)) inv
    refine l.trans ?_
    have d := (le_div_iff₀ vd).mp (show δ ≤ ε / _ from min_le_right ..)
    linarith only [d,mul_le_mul_of_nonneg_left (size_le k) pd.le]

variable {m : Scale}

def Fillers (F : Filter ι) (Q : ℕ → ι → Cut U) (D : Seam m V U) : Prop :=
  ∀ᶠ n in ultra, BasisGrid F (Q n) (D.d n)

theorem interpolate {D : Seam m V U} (hD : Fillers F Q D) (tm : Tendsto m ultra (𝓝 0))
    (rate : m.Goes t 1)
    {H : Cut U} (hH : S.Compatible r H) (hp : 0 < cod H)
    {P : ℕ → Cut U → Prop} (fl : ∀ n, Flexible F Q (P n))
    (cl : ∀ n, IsClosed {x | P n x}) (hP : ∀ n, P n H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ultra, ∃ k, H ≤ k ∧ P n k ∧ cod k = m n ∧
      cod (D.d n ⊔ rc V k) ≤ ε * m n := by
  have hv : 0 < dim V + 1 := add_pos_of_nonneg_of_pos (dim_nonneg _) one_pos
  let δ := ε / (dim V + 1)
  have hδ : 0 < δ := div_pos hε hv
  have pd : 0 < δ / 4 := by positivity
  filter_upwards [hD,h.transverse hH hp pd,tm.eventually (gt_mem_nhds hp),
    ((rate.const_mul (1-δ/4)).lim.eventually
      (lt_mem_nhds (show 1 - δ/2 < _ by linarith only [hδ]))) ] with n hd he hn rr
  obtain ⟨s,hs,A,hA,a,rect⟩ := hd _ he
  obtain ⟨k,hk,pk,-,hc,hq⟩ := h.enlarge (m.pos n).le hn.le hH (fl n) (hP n)
    (fun i : s => Q n i) (fun i => h.compat n i) (mul_pos (half_pos hδ) (m.pos n))
  refine ⟨k,hk,closure_minimal (fun _ hx => hx.1) (cl n) pk,hc,?_⟩
  have hd : dim V * ((1-δ) * m n) ≤ dirDist (D.d n) (⊥ ⊞ₑ k) := by
    refine le_trans ?_ (rank_grid hA a rect k)
    rw [← a,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (size_nonneg _)
    have l : (1 - δ / 2) * m n ≤ _ := le_trans (le_min
      (by linarith only [mul_pos hδ (m.pos n)])
      (((lt_div_iff₀ (m.pos n)).mp rr).le.trans (hs i hi))) (hq ⟨i,hi⟩)
    linarith only [l]
  rw [dirDist_cod, cod_plus, hc, cod_bot] at hd
  rw [← div_mul_cancel₀ ε hv.ne']
  change cod (_ ⊔ _ ⊞ₑ _) ≤ δ * _ * _
  linarith only [hd,mul_pos hδ (m.pos n)]

/-- Diagonal filling certificate. The larger seams fill over the
chosen kernel to vanishing normalized corank. -/
structure Reach {W : ℕ → Glass O} (D : ∀ n, Seam m (W n) U) (j : ℕ → ℕ) (k : Series U) : Prop where
  calibrate : ∀ n, cod (k n) = m (j n)
  vanish : Tendsto (fun n => cod ((D n).d (j n) ⊔ rc (W n) (k n)) / m (j n)) atTop (𝓝 0)

variable {W : ℕ → Glass O} {D : ∀ n, Seam m (W n) U}

theorem diagonal (tm : Tendsto m ultra (𝓝 0)) (rate : m.Goes t 1)
    (hD : ∀ n, Fillers F Q (D n)) {H : Cut U}
    (hH : S.Compatible r H) (hp : 0 < cod H)
    {P : ℕ → Cut U → Prop} (fl : ∀ j, Flexible F Q (P j))
    (cl : ∀ j, IsClosed {x | P j x}) (hP : ∀ j, P j H) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ k : Series U, (∀ n, H ≤ k n) ∧
      (∀ n, P (j n) (k n)) ∧ Reach D j k := by
  have hall (n : ℕ) :=
    (((eventually_ge_atTop n).filter_mono ultra_le).and
      (h.interpolate (hD n) tm rate hH hp fl cl hP
        (show 0 < 1 / (n + 1 : ℝ) by positivity))).exists
  choose j hj hex using hall
  choose k hk hp hc hd using hex
  have tj := tendsto_atTop_mono hj tendsto_id
  exact ⟨j,tj,k,hk,hp,hc,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => div_nonneg (cod_nonneg _) (m.pos _).le)
      (fun n => (div_le_iff₀ (m.pos _)).mpr (hd n))⟩
omit h [F.NeBot] in
theorem Reach.fill {j : ℕ → ℕ} {k : Series U} (R : Reach D j k)
    {m' : Scale} {S : Seam m' V U} (e : ∀ n, m' n = m (j n))
    (h : ∀ᶠ n in ultra, ∃ f : Drop (W n) V,
      (D n).d (j n) ≤ pre (f ⧓ₑ reflDrop U) (S.d n)) :
    S.LFill k := by
  refine S.fill_of (m'.goes_self.congr (Eventually.of_forall fun n =>
    (e n).trans (R.calibrate n).symm)) ?_
  have hi : m'.Goes (fun n => cod ((D n).d (j n) ⊔ rc (W n) (k n))) 0 := by
    simpa only [Scale.Goes,e] using R.vanish.mono_left ultra_le
  refine m'.goes_zero.squeeze hi ?_
  filter_upwards [h] with n hn
  obtain ⟨f,hf⟩ := hn
  refine ⟨cod_nonneg _,?_⟩
  rw [← cod_pre (f ⧓ₑ reflDrop U), pre_sup, pre_pair_plus, pre_refl]
  exact cod_anti (sup_le_sup hf (plus_mono bot_le le_rfl))

end Tests

omit [Gigs O]
namespace Flexible

variable {Q : ℕ → ι → Cut U} {P P' : Cut U → Prop}

theorem trivial : Flexible F Q (fun _ => True) :=
  ⟨Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => True.intro⟩

end Flexible
/-- Cost bounded by rank times a given constant. -/
def Light (c : ℝ) (x : Cut U) : Prop := Ratl x ∧ cost x ≤ c * size x

variable {c : ℝ}

theorem Free.light {x : Cut U} (hx : Free x) (hc : 0 ≤ c) : Light c x :=
  ⟨hx.rat, hx.cost_zero.le.trans (mul_nonneg hc (size_nonneg _))⟩

namespace Light

theorem rect {x : Cut U} {y : Cut V}
    (hx : Light (c/2) x) (hy : Light (c/2) y) : Light c (x ⊠ y) := by
  refine ⟨hx.1.rect hy.1, (cost_rect hx.1 hy.1).le.trans ?_⟩
  rw [size_rect]
  linarith only [mul_le_mul_of_nonneg_right hx.2 (size_nonneg y),
    mul_le_mul_of_nonneg_left hy.2 (size_nonneg x)]

theorem closed : IsClosed {x : Cut U | Light c x} :=
  cost_closed_epigraph.preimage (continuous_id.prodMk (continuous_const.mul continuous_size))

theorem flexible {Q : ℕ → ι → Cut U} (hc : 0 ≤ c)
    (hq : ∀ᶠ n in ultra, ∀ᶠ i in F, Light (c/2) (Q n i)) :
    Flexible F Q (Light c) := by
  constructor
  filter_upwards [hq] with n hn
  filter_upwards [hn] with i hi x hx hd
  refine ⟨hi.1.sup hx.1,(cost_sup_le hi.1 hx.1).trans ?_⟩
  rw [dirDist_eq_size_sup_sub] at hd
  linarith only [mul_le_mul_of_nonneg_left hd hc,hi.2,hx.2]

theorem negligible {m : Scale} {k : Series U} (hm : Tendsto m ultra (𝓝 0))
    (hk : ∀ n, Light ((m n)^2) (k n)) :
    Cheap m k := by
  refine ⟨fun n => (hk n).1,?_⟩
  have hb := hm.mul_const (dim U)
  rw [zero_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => div_nonneg (hk n).1.nonneg (m.pos n).le) ?_
  intro n
  apply (div_le_iff₀ (m.pos n)).mpr
  apply (hk n).2.trans
  linarith only [mul_le_mul_of_nonneg_left (show size (k n) ≤ dim U from size_le _) (sq_nonneg (m n))]

end Light


namespace Tests

lemma Fillers.pair {W X : Glass O} {m s} {S : Seam m U V} {T : Seam s W X}
    {G : Filter κ} {Q R}
    (h : Fillers F Q S) (g : Fillers G R T) :
    Fillers (F.curry G) (fun n x => Q n x.1 ⊠ R n x.2) (S.pair T) := by
  filter_upwards [h,g] with n h g p hp
  obtain ⟨s,hs,A,eA,aA,rA⟩ := h _ (eventually_curry_iff.mp hp)
  obtain ⟨t,ht,B,eB,aB,rB⟩ := g _ ((eventually_all_finset s).mpr hs)
  refine ⟨s ×ˢ t, ?_, fun x => A x.1 ⊠ B x.2,?_,?_,?_⟩
  · simp only [Prod.forall, Finset.mem_product]
    exact fun _ j hij => ht j hij.2 _ hij.1
  · apply top_unique
    conv_lhs => rw [← lc_top,← rect_top,← eA,← eB,fin_sup_rect_left]
    refine Finset.sup_le fun i hi => ?_
    rw [fin_sup_rect_right]
    exact Finset.sup_le fun j hj => Finset.le_sup
      (f := fun x : ι × κ => A x.1 ⊠ B x.2) (b := (i,j)) (Finset.mem_product.mpr ⟨hi,hj⟩)
  · simp only [Finset.sum_product,size_rect,← Finset.mul_sum,← Finset.sum_mul,aA,aB,dim_pair]
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact Frame.pair_rect (rA i hi) (rB j hj)

end Tests

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
