module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.IceLimits
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bids

/-!
# Extracting thermal skies

* First use the local bid construction at cold flavor to
  extend a cold price over ℂ.
* Then use the list inequality to prove feasibility of the product
  formula for each individual target tensor.
* Finally pass to means, satisfying all targets simultaneously.

See also HW.T.Cloud and RC.PF.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {K S X Y : Type} [Field K] [MetricSpace S] [Finite X] [Finite Y]
    {H : Ice S K} {σ₀ : Arch K} {v : Flavor K} {t : ℕ+}

namespace Bid

def gap (q : Bid H σ₀ v t) (L : Layout S X) (T : X → K) :=
  q.price.real L (v.emb σ₀ ∘ T) - H.real L T

lemma gap_zero (q : Bid H σ₀ v t) (L : Layout S X) : q.gap L 0 = 0 := by simp [gap]

lemma gap_tmul (q : Bid H σ₀ v t) (L : Layout S X) (M : Layout S Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    q.gap (L.prod M) (tmul T U) = q.gap L T + q.gap M U := by
  simp only [gap]
  rw [show v.emb σ₀ ∘ tmul T U = tmul (v.emb σ₀ ∘ T) (v.emb σ₀ ∘ U) from
    funext fun _ => map_mul .., q.price.real_tmul L M (lift_ne _ hT) (lift_ne _ hU),
    H.real_tmul L M hT hU]
  abel

lemma cold_nonpos (q : Bid H σ₀ .cold t) (L : Layout S X) (T) :
    q.gap L T ≤ 0 := by
  apply sub_nonpos.mpr
  exact (q.dom L T).trans (by rw [Flavor.cold_k, zero_div, zero_mul, add_zero])

lemma fin_nonpos {p : FinPlace K} (q : Bid H σ₀ (.fin p) t) (L : Layout S X)
    {T} (hi : ∀ x, IsIntegral ℤ (T x)) : q.gap L T ≤ 0 :=
  sub_nonpos.mpr ((q.dom L T).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Flavor.k_nonneg _) (by positivity))
      (Flavor.fin_mass_nonpos _ hi))))

end Bid

omit [MetricSpace S] in
lemma Hpow (H : Ice S K) (L : Layout S X) {T : X → K} (hT : T ≠ 0) (n : ℕ) :
    H.val (L.pow n) (tpow T n) = ↑(n * H.real L T) := by
  rw [H.val_tpow, H.val_eq_real L hT, ← WithBot.coe_nsmul, nsmul_eq_mul]

section Cold

variable [Zero S] [NumberField K] [NumberField.IsTotallyComplex K] (σ₀)

lemma cold_contact (hd : ∀ x y, H.dist x y = dist x y)
    (L : Layout S X) {T} (hT : T ≠ 0) :
    ∃ q : Bid H σ₀ .cold 1, 0 ≤ q.gap L T := by
  obtain ⟨q,hq⟩ := bid_for H σ₀ .cold 1 hd L T
  refine ⟨q, ?_⟩
  unfold Bid.gap
  rw [sub_nonneg]
  by_contra! bad
  obtain ⟨a,ha,ha'⟩ := exists_between bad
  obtain ⟨b,hb,hb'⟩ := exists_between (sub_neg.mpr ha)
  obtain ⟨n,hn,Z,hZ,hm⟩ := ((eventually_gt_atTop 0).and
    (hq a b ((q.price.val_le_real ..).trans_lt
      (WithBot.coe_lt_coe.mpr (sub_lt_iff_lt_add'.mp hb))))).exists
  have e : tpow T n = Z := by
    by_contra h
    rw [Flavor.tariff_mass _ _ (lift_ne _ (sub_ne_zero.mpr h)), Flavor.cold_k,
      zero_div, zero_mul, WithBot.coe_le_coe] at hm
    exact hm.not_gt (mul_neg_of_pos_of_neg (by positivity) hb')
  rw [← e, Hpow H L hT, WithBot.coe_le_coe] at hZ
  exact hZ.not_gt (mul_lt_mul_of_pos_left ha' (by positivity))

lemma cold_extend (hd : ∀ x y, H.dist x y = dist x y) :
    ∃ p : Ice S ℂ, ∀ {X : Type} [Finite X] (L : Layout S X) (T),
      p.real L (σ₀ ∘ T) = H.real L T := by
  let P (s : Set (Bid H σ₀ .cold 1)) :=
    ∃ (X : Type) (_ : Finite X) (L : Layout S X) (T : X → K), T ≠ 0 ∧ s = {q | 0 ≤ q.gap L T}
  have ne : ∃ s, P s := ⟨_, Unit, inferInstance, Layout.atom 0 Unit, 1, one_ne_zero, rfl⟩
  have dir : ∀ s t, P s → P t → ∃ u, P u ∧ u ⊆ s ∩ t := by
    rintro _ _ ⟨X,_,L,T,hT,rfl⟩ ⟨Y,_,M,U,hU,rfl⟩
    refine ⟨_, ⟨_,inferInstance,L.prod M,_,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero hT hU,rfl⟩, fun q h => ?_⟩
    have g : 0 ≤ q.gap L T + q.gap M U := by rw [← q.gap_tmul L M hT hU]; exact h
    exact ⟨g.trans (add_le_of_nonpos_right (q.cold_nonpos ..)),
      g.trans (add_le_of_nonpos_left (q.cold_nonpos ..))⟩
  obtain ⟨u,hu⟩ := ultrafilter_directed P ne dir (by
    rintro _ ⟨X,_,L,T,hT,rfl⟩
    exact cold_contact σ₀ hd L hT)
  obtain ⟨q,hq⟩ := Quote.limit u Bid.toQuote
  refine ⟨q.ice, ?_⟩
  intro X _ L T
  by_cases hT : T = 0
  · simp [hT]
  rw [q.ice_real]
  exact tendsto_nhds_unique_of_eventuallyEq (hq ..) tendsto_const_nhds
    (Eventually.mono (hu _ ⟨_,inferInstance,L,T,hT,rfl⟩) (fun b g =>
      le_antisymm (sub_nonpos.mp (b.cold_nonpos ..)) (sub_nonneg.mp g)))

lemma frost_extend [SMul ℝ S] (G : Frost S K) (h : Charts S) :
    ∃ F : Frost S ℂ, ∀ {X : Type} [Finite X] (L : Layout S X) (T),
      F.ice.real L (σ₀ ∘ T) = G.ice.real L T := by
  obtain ⟨p,hp⟩ := cold_extend σ₀ G.exact_dist
  have hd (x y : S) : p.dist x y = dist x y := by
    rw [← G.exact_dist, QPrice.dist_eq, QPrice.dist_eq, QPrice.width, QPrice.width, ← hp]
    congr 2
    funext; simp [shared, apply_ite σ₀]
  obtain ⟨F,hF⟩ := p.homogenize h hd
  refine ⟨F, fun L T => tendsto_nhds_unique_of_eventuallyEq (hF ..) tendsto_const_nhds ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hp, G.hom _ _ hr, mul_div_cancel_left₀ _ hr.ne']

end Cold

omit [MetricSpace S] in
lemma sub_bound {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k)
    (L : Layout S X) {s : Finset S} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T U : X → K} {a : ℝ}
    (hT : p.val L T ≤ ↑a) (hU : p.val L U ≤ ↑a) :
    p.val L (T - U) ≤ ↑(a + p.width s * Real.log 2) := by
  rw [sub_eq_add_neg, WithBot.coe_add]
  refine (p.val_add_le hs hL ..).trans (add_le_add (max_le hT ?_) le_rfl)
  rw [← neg_one_smul K U, p.val_smul, v.map_neg, map_one]
  simpa using hU

variable [Zero S]

lemma Bid.mass_pow (q : Bid H σ₀ v t) {T : X → K} (hT : T ≠ 0) (n : ℕ) :
    (v.tariff t).mass (v.emb σ₀ ∘ tpow T n) =
      ↑(n * (v.k / (t : ℝ) * v.mass (v.emb σ₀ ∘ T))) := by
  have eq : (Layout.atom (0:S) X).pow n = Layout.atom (0:S) _ := by
    ext; simp [Layout.pow, funext_iff]; exact forall_comm
  rw [← q.price.flavor_atom 0, ← eq,
    show v.emb σ₀ ∘ tpow T n = tpow (v.emb σ₀ ∘ T) n by ext; simp [tpow],
    q.price.val_tpow, q.price.flavor_atom, v.tariff_mass t (lift_ne _ hT),
    ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma Bid.mass_other (q : Bid H σ₀ v t) {T Z : X → K} {a : ℝ}
    (hT : (v.tariff t).mass (v.emb σ₀ ∘ T) ≤ ↑a)
    (hU : (v.tariff t).mass (v.emb σ₀ ∘ (T-Z)) ≤ ↑a) :
    (v.tariff t).mass (v.emb σ₀ ∘ Z) ≤ ↑(a + q.price.width {0} * Real.log 2) := by
  rw [← q.price.flavor_atom 0] at hT hU ⊢
  rw [show v.emb σ₀ ∘ Z = v.emb σ₀ ∘ T - v.emb σ₀ ∘ (T-Z) by ext; simp]
  exact sub_bound q.price _ (Finset.singleton_nonempty _)
    (by rw [Finset.coe_singleton]; exact Layout.supp_atom ..) hT hU

lemma eventually_scale {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, n * a + c < n * b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (c / (b-a)))] with n hn
  rwa [div_lt_iff₀ (sub_pos.mpr h), mul_sub, lt_sub_iff_add_lt'] at hn

variable [NumberField K] [NumberField.IsTotallyComplex K]
    (hd : ∀ x y, H.dist x y = dist x y)

include hd

lemma cash_out (σ₀ : Arch K) (v : Flavor K) (t : ℕ+) (L : Layout S X)
    {s : Finset S} (hs : s.Nonempty) (hL : L.supp ⊆ s) {T} (hT : T ≠ 0) :
    ∃ q : Bid H σ₀ v t, v ≠ .cold → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
        Offer (tpow T n)
          (fun U => H.real (L.pow n) U - H.real (L.pow n) (tpow T n))
          (δ / t) (postage (dist 0) s (δ / t)) σ₀ v
          (n * (δ * (q.gap L T + 3*ε))) := by
  obtain ⟨q,hq⟩ := bid_for H σ₀ v t hd L T
  refine ⟨q, fun hv ε hε => ?_⟩
  let h := H.real L T
  let b := q.gap L T + 2*ε
  let c := q.gap L T + 3*ε
  have approx := hq (h-ε) b ((q.price.val_le_real ..).trans_lt
    (WithBot.coe_lt_coe.mpr (by dsimp [h,b,Bid.gap]; linarith only [hε])))
  have bc : b < c := by dsimp [b,c]; linarith only [hε]
  let m := max (v.k / (t : ℝ) * v.mass (v.emb σ₀ ∘ T)) b
  have small : ∀ᶠ δ in 𝓝 (0:ℝ), -ε + δ * m < δ * c :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds]
    with δ (hδ : 0 < δ) ds
  let P := postage (dist 0) s (δ / t) * Real.log 2
  let CZ := q.price.width {0} * Real.log 2
  let CU := H.width s * Real.log 2
  filter_upwards [approx, eventually_scale ds (δ * CZ + P),
    eventually_scale (mul_lt_mul_of_pos_left bc hδ) (CU + P)]
    with n hn eZ eU
  obtain ⟨Z,zh,um⟩ := hn
  let U := tpow T n - Z
  have pow : H.val (L.pow n) (tpow T n) = ↑(n * h) := Hpow H L hT n
  have uh : H.val (L.pow n) U ≤ ↑(n * h + CU) :=
    sub_bound H _ hs ((L.supp_pow n).trans hL) pow.le
      (zh.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self h hε.le) (by positivity))))
  have zm : (v.tariff t).mass (v.emb σ₀ ∘ Z) ≤ ↑(n * m + CZ) := by
    apply q.mass_other (T := tpow T n)
    · rw [q.mass_pow hT, WithBot.coe_le_coe]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
    · exact um.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
        (le_max_right ..) (by positivity)))
  let l : Split (tpow T n) := {
    I := Bool
    piece := fun i => cond i Z U
    total := by simp [U] }
  refine ⟨l, fun i hi => ?_⟩
  have eq : (Nat.card l.I : ℝ) = 2 := by simp [l]
  rw [eq]
  have k : v.k = 1 := by cases v; exact (hv rfl).elim; rfl; rfl
  have claim {R} {a d : ℝ} (hr : R ≠ 0) (ra : H.val (L.pow n) R ≤ ↑a)
      (rd : (v.tariff t).mass (v.emb σ₀ ∘ R) ≤ ↑d)
      (cost : a - n * h + δ * d + P < n * (δ * c)) :
      H.real (L.pow n) R - H.real (L.pow n) (tpow T n) +
        δ / t * v.mass (v.emb σ₀ ∘ R) + P < n * (δ * c) := by
    rw [H.val_eq_real _ hr, WithBot.coe_le_coe] at ra
    rw [v.tariff_mass t (lift_ne _ hr), k, WithBot.coe_le_coe] at rd
    have f : H.real (L.pow n) (tpow T n) = n * h := by rw [QPrice.real, pow]; rfl
    rw [f, div_eq_mul_one_div, mul_assoc]
    exact lt_of_le_of_lt (add_le_add (add_le_add (sub_le_sub ra le_rfl)
      (mul_le_mul_of_nonneg_left rd hδ.le)) le_rfl) cost
  cases i
  · exact claim hi uh um (lt_of_eq_of_lt (by ring) eU)
  · exact claim hi zh zm (lt_of_eq_of_lt (by ring) eZ)

abbrev Joint (H : Ice S K) (σ₀ : Arch K) (t : ℕ+) := ∀ v, Bid H σ₀ v t

def payoff (s : Finset (Flavor K)) (L : Layout S X) (T : X → K) (q : Joint H σ₀ t) :=
  ∑ v ∈ s, (q v).gap L T

variable (h : Lists (dist 0) H) (σ₀ t)
include h

lemma feasible (s : Finset (Flavor K)) (hs : Team s) (L : Layout S X)
    {T} (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∃ q : Joint H σ₀ t, 0 ≤ payoff s L T q := by
  let m := insert 0 L.finite_supp.toFinset
  have hm : m.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ m := by simp [m]
  choose q hq using fun v => cash_out hd σ₀ v t L hm hL hT
  refine ⟨q, ?_⟩
  have lim : Tendsto (fun ε => ∑ v ∈ s, ((q v).gap L T + 3*ε))
      (𝓝[>] 0) (𝓝 (payoff s L T q)) := by
    apply tendsto_finsetSum s
    intro v _
    have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (e.const_mul 3).const_add ((q v).gap L T)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hn, hδ⟩ := (((eventually_all_finset s).mpr
    (fun v hv => hq v (ne_of_mem_of_not_mem hv hs.2) ε hε)).and eventually_mem_nhdsWithin).exists
  obtain ⟨n, hp, ho⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finset s).mpr hn)).exists
  change 0 < δ at hδ
  have g := h m hm (L.pow n) ((L.supp_pow n).trans hL)
    (tpow T n) (OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero fun _ => hT)
    (fun x => IsIntegral.prod _ (fun _ _ => hi _))
    (δ / t) (by positivity) σ₀ s hs (fun v => n * (δ * ((q v).gap L T + 3*ε))) ho
  rwa [← Finset.mul_sum, ← Finset.mul_sum,
    mul_nonneg_iff_of_pos_left (by positivity), mul_nonneg_iff_of_pos_left hδ] at g

omit hd h [Zero S] [NumberField K] [NumberField.IsTotallyComplex K] in
lemma payoff_enlarge {s s' : Finset (Flavor K)} (hs : Team s) (le : s ⊆ s')
    (L : Layout S X) {T} (hi : ∀ x, IsIntegral ℤ (T x))
    (q : Joint H σ₀ t) :
    payoff s' L T q ≤ payoff s L T q := by
  unfold payoff
  rw [← Finset.sum_sdiff le]
  refine add_le_of_nonpos_left (Finset.sum_nonpos fun v hv' => ?_)
  have hv := (Finset.mem_sdiff.mp hv').2
  cases v with
  | cold => exact (q _).cold_nonpos ..
  | fin => exact (q _).fin_nonpos _ hi
  | arch => exact (hv (hs.1 _)).elim

lemma clearing_mean : ∃ μ : Mean (Joint H σ₀ t),
    ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K) (_ : ∀ x, IsIntegral ℤ (T x))
      (s : Finset (Flavor K)), Team s → 0 ≤ μ.avg (payoff s L T) := by
  let test (g : Joint H σ₀ t → ℝ) :=
    ∃ (s : Finset (Flavor K)) (_ : Team s) (X : Type) (_ : Finite X)
      (L : Layout S X) (T : X → K),
      T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ ∀ q, payoff s L T q ≤ g q
  have h0 : test 0 := by
    obtain ⟨s,hs,-⟩ := team_sum (K := K) ∅
    let L := Layout.atom (0:S) Unit
    refine ⟨s,hs,Unit,inferInstance,L,1,one_ne_zero,fun _ => isIntegral_one,fun q => ?_⟩
    change payoff s L 1 q ≤ 0
    refine Finset.sum_nonpos fun v _ => ?_
    unfold Bid.gap QPrice.real
    rw [show v.emb σ₀ ∘ (1 : Unit → K) = 1 by ext; simp,
      show H.val L 1 = 0 from H.val_one L,
      show (q v).price.val L 1 = 0 from (q v).price.val_one L, sub_self]
  have ha : ∀ f g, test f → test g → test (f + g) := by
    rintro f g ⟨s,hs,X,_,L,T,nt,it,hf⟩ ⟨r,hr,Y,_,M,U,nu,iu,hg⟩
    refine ⟨s ∪ r,⟨fun σ => Finset.mem_union_left r (hs.1 σ),
      by simp [hs.2, hr.2]⟩, X × Y,inferInstance,L.prod M,tmul T U,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero nt nu,
      fun x => (it x.1).mul (iu x.2),fun q => ?_⟩
    have e : payoff (s ∪ r) (L.prod M) (tmul T U) q =
        payoff (s ∪ r) L T q + payoff (s ∪ r) M U q := by
      unfold payoff
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (q v).gap_tmul _ _ nt nu
    rw [e]
    exact add_le_add
      ((payoff_enlarge _ _ hs Finset.subset_union_left L it q).trans (hf q))
      ((payoff_enlarge _ _ hr Finset.subset_union_right M iu q).trans (hg q))
  obtain ⟨μ,hμ⟩ := Mean.exists_by_tests test h0 ha (by
    rintro _ ⟨s,hs,X,_,L,T,ht,it,hf⟩ _ hb
    obtain ⟨q,hq⟩ := feasible σ₀ t hd h s hs L ht it
    exact hq.trans ((hf q).trans (hb q)))
  refine ⟨μ, ?_⟩
  intro X _ L T it s hs
  by_cases ht : T = 0
  · subst T
    have e : payoff s L 0 = fun _ : Joint H σ₀ t => 0 := by
      ext; simp [payoff,Bid.gap_zero]
    rw [e, μ.const]
  refine hμ _ ⟨s,hs,X,inferInstance,L,T,ht,it,fun _ => le_rfl⟩ ?_
  refine Mean.Bounded.sum (F := fun v (q : Joint H σ₀ t) => (q v).gap L T) fun v _ =>
    ((Quote.bounded L (v.emb σ₀ ∘ T)).comp
      (fun q : Joint H σ₀ t => (q v).toQuote)).sub (.const _)

omit hd h

public theorem warmup : Warmup := by
  intro K _ _ _ S _ _ _ hc hr σ₀
  obtain ⟨G,hG⟩ := hr
  obtain ⟨F,hF⟩ := frost_extend σ₀ G hc
  choose μ hμ using fun t => clearing_mean σ₀ t G.exact_dist hG
  let quoteAt (v : Flavor K) (t) (q : Joint G.ice σ₀ t) : Quote S v t :=
    if e : v = .cold then e.symm ▸ (F.quote (K := K) t)
    else (q v).toQuote
  let law (v : Flavor K) (t) : Law σ₀ F v t := {
    Ω := Joint G.ice σ₀ t
    μ := μ t
    q := quoteAt v t
    dom := by
      intro q X _ L T
      by_cases hv : v = .cold
      · subst v
        rw [show quoteAt .cold t q = F.quote t from dite_eq_left rfl, F.quote_real,
          Flavor.cold_k, zero_div, zero_mul, add_zero]
        exact le_rfl
      · unfold quoteAt
        rw [dite_eq_right hv, hF]
        exact (q v).dom L T }
  refine ⟨⟨F, law, ?_, ?_⟩⟩
  · intro t q X _ L T
    change (quoteAt .cold t q).price.real L T = _
    rw [show quoteAt .cold t q = F.quote t from dite_eq_left rfl, F.quote_real]
  · intro t X _ L T it s hs
    refine (hμ t L T it s hs).trans_eq ?_
    change (μ t).avg (fun q => ∑ v ∈ s, (q v).gap L T) = _
    rw [(μ t).sum s (fun v q => (q v).gap L T)]
    refine Finset.sum_congr rfl fun v hv => ?_
    change _ = (μ t).avg (fun q => (quoteAt v t q).price.real L _) - _
    simp only [quoteAt, dite_eq_right (ne_of_mem_of_not_mem hv hs.2), hF,
      Bid.gap, Mean.sub, Mean.const]

end OAI.NumberTheory.BSD.RADCOM.TPM
