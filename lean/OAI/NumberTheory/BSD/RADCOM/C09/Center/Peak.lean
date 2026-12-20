module

public import OAI.NumberTheory.BSD.RADCOM.ALE
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.LinearCombination

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.C09

public section

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangent data for testing small increments. States `S`, coefficient
`d`, error `e`, volume `v`. -/
structure UpperTest (d : S → E) (e v : S → ℝ) where
  x : ℕ → S
  step : ℕ → ℝ
  step_pos : ∀ n, 0 < step n
  step_lim : Tendsto step atTop (𝓝 0)
  point : E
  err : ℝ
  coeff_lim : Tendsto (fun n => d (x n)) atTop (𝓝 point)
  err_lim : Tendsto (fun n => e (x n)) atTop (𝓝 err)
  lin : E →L[ℝ] ℝ
  N : ℝ
  nonneg : 0 ≤ N
  tangent (u : E) (c : ℝ) (y : ℕ → S)
      (hd : ∀ n, d (y n) = d (x n) + step n • u)
      (he : ∀ n, e (y n) = e (x n) + step n * c) :
    (fun n => (v (y n) - v (x n)) / step n) ≤ᵃ[atTop] (fun _ => lin u + N * c)

end

private theorem penalize {X : Type*} [TopologicalSpace X] {K U : Set X}
    {f p : X → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hp : Continuous p) (hn : ∀ x ∈ K, 0 ≤ p x)
    {x₀ : X} (hx : x₀ ∈ K) (hz : p x₀ = 0)
    (h : ∀ x ∈ K, p x = 0 → f x₀ ≤ f x → x ∈ U) :
    ∃ N : ℝ, 0 ≤ N ∧ ∃ x ∈ K, x ∈ U ∧ IsMaxOn (fun x => f x - N * p x) K x := by
  let L := K \ U ∩ {x | f x₀ ≤ f x}
  have hL : IsCompact L := (hK.diff hU).inter_right (isClosed_le continuous_const hf)
  have hpos (x) (hx : x ∈ L) : 0 < p x :=
    (hn x hx.1.1).lt_of_ne' (fun he => hx.1.2 (h x hx.1.1 he hx.2))
  obtain ⟨B,hB⟩ := hL.bddAbove_image
    ((hf.sub (continuous_const (y := f x₀))).continuousOn.div hp.continuousOn fun x hx => (hpos x hx).ne')
  obtain ⟨N,hN⟩ := exists_gt (max B 0)
  obtain ⟨hBN,hN⟩ := max_lt_iff.mp hN
  obtain ⟨x,hxK,hmax⟩ := hK.exists_isMaxOn ⟨_,hx⟩ ((hf.sub (hp.const_mul N)).continuousOn)
  refine ⟨N, hN.le, x, hxK, ?_, hmax⟩
  by_contra hxU
  have hi : f x₀ ≤ f x - N * p x := by simpa [hz] using hmax hx
  have hxL : x ∈ L := ⟨⟨hxK,hxU⟩,
    hi.trans (sub_le_self _ (mul_nonneg hN.le (hn x hxK)))⟩
  have : (f x - f x₀) / p x ≤ B := hB ⟨x, hxL,rfl⟩
  exact ((div_lt_iff₀ (hpos x hxL)).mp (this.trans_lt hBN)).not_ge
    (le_sub_comm.mp hi)

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : S → E} {e v : S → ℝ} {O D H : E} {r h c : ℝ}

private def snap (d : S → E) (e v : S → ℝ) (x : S) :=
  (d x, e x, v x)

private def states (d : S → E) (e v : S → ℝ) (O : E) (r : ℝ) :=
  closure (snap d e v '' {x | dist (d x) O < r ∧ e x < r})

private noncomputable def score (D H : E) (c N : ℝ) (t : ℝ) (p : E × ℝ × ℝ) :=
  p.2.2 - t * c - N * (p.2.1 + ‖p.1 - (D + t • H)‖ ^ 2)

private structure IsPeak (K : Set (E × ℝ × ℝ)) (O D H : E) (r h c N t : ℝ)
    (p : E × ℝ × ℝ) : Prop where
  nonneg : 0 ≤ N
  mem : p ∈ K
  seg : t ∈ Ico 0 h
  point : dist p.1 O < r
  err : p.2.1 < r
  upper {t' q} : t' ∈ Icc 0 h → q ∈ K → score D H c N t' q ≤ score D H c N t p


private theorem find_peak {K : Set (E × ℝ × ℝ)} (hh : 0 ≤ h)
    (hK : IsCompact K) (he : ∀ p ∈ K, 0 ≤ p.2.1)
    (hseg : ∀ t ∈ Icc 0 h, dist (D + t • H) O < r)
    {b : ℝ} (hb : (D,0,b) ∈ K)
    (hdrop : ∀ z : ℝ, (D + h • H, 0, z) ∈ K → z - h*c < b) :
    ∃ N t p, IsPeak K O D H r h c N t p := by
  let U : Set (ℝ × E × ℝ × ℝ) :=
    {x | x.1 < h ∧ dist x.2.1 O < r ∧ x.2.2.1 < r}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_snd.fst.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_snd.snd.fst continuous_const))
  let f (x : ℝ × E × ℝ × ℝ) := x.2.2.2 - x.1 * c
  let p (x : ℝ × E × ℝ × ℝ) := x.2.2.1 + ‖x.2.1 - (D + x.1 • H)‖ ^ 2
  have hx : ((0:ℝ), D, (0:ℝ), b) ∈ Icc 0 h ×ˢ K := ⟨left_mem_Icc.mpr hh,hb⟩
  obtain ⟨N,hN,⟨t,q⟩,htq,hu,hm⟩ := penalize (isCompact_Icc.prod hK) hU
    (f := f) (p := p) (by unfold f; fun_prop) (by unfold p; fun_prop)
    (fun x hx => add_nonneg (he _ hx.2) (sq_nonneg _)) hx (by simp [p]) (by
      rintro ⟨t,d,e,z⟩ ⟨ht,hk⟩ hp hf
      obtain ⟨he',hd⟩ :=
        (add_eq_zero_iff_of_nonneg (he _ hk) (sq_nonneg _)).mp hp
      change e = 0 at he'
      subst e
      have hd' : d = D + t • H := by simpa [sub_eq_zero] using hd
      subst d
      refine ⟨lt_of_le_of_ne ht.2 ?_, hseg t ht, dist_nonneg.trans_lt (hseg t ht)⟩
      change t ≠ h
      rintro rfl
      exact (hdrop z hk).not_ge (by simpa [f] using hf))
  exact ⟨N,t,q,hN,htq.2,⟨htq.1.1,hu.1⟩,hu.2.1,hu.2.2,
    fun {s y} hs hy => hm (show (s,y) ∈ _ from ⟨hs,hy⟩)⟩

variable {N t : ℝ} {p : E × ℝ × ℝ}

private theorem IsPeak.lin_le {K : Set (E × ℝ × ℝ)} (pk : IsPeak K O D H r h c N t p) :
    2 * N * ⟪p.1 - (D + t • H), H⟫ ≤ c := by
  let l := 𝓝[>] (0 : ℝ)
  have clim : Tendsto (fun s => c + N * ‖H‖ ^ 2 * s) l (𝓝 c) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_const_nhds (x := c) |>.add
        ((show Tendsto (fun x => x) (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul (N * ‖H‖ ^ 2))))
  apply ge_of_tendsto clim
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr pk.seg.2)] with s hs
  have hi := pk.upper (show t + s ∈ Icc 0 h from
    ⟨add_nonneg pk.seg.1 hs.1.le, le_sub_iff_add_le'.mp hs.2⟩) pk.mem
  unfold score at hi
  rw [add_smul, ← add_assoc, ← sub_sub, norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg hs.1.le, real_inner_smul_right] at hi
  apply le_of_mul_le_mul_left _ hs.1
  linear_combination hi

private theorem approx {X : Type*} [MetricSpace X] {A : Set S} {F : S → X}
    {z : X} (hz : z ∈ closure (F '' A)) {g : X → ℝ} (hg : Continuous g)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop (𝓝 0)) :
    ∃ x : ℕ → S, Tendsto (fun n => F (x n)) atTop (𝓝 z) ∧
      ∀ n, g z ≤ g (F (x n)) + s n ^ 2 := by
  have ex (n) : ∃ x, dist (F x) z < s n ∧ g z ≤ g (F x) + s n ^ 2 := by
    obtain ⟨p,⟨x,hx,rfl⟩,hb,hg⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      ((eventually_mem_set.mpr (ball_mem_nhds z (hs n))).and
        ((hg.tendsto z).eventually (le_mem_nhds
          (sub_lt_self (g z) (pow_pos (hs n) 2)))))).exists
    exact ⟨x, hb, sub_le_iff_le_add.mp hg⟩
  choose x hb hg using ex
  exact ⟨x, Metric.tendsto_nhds.mpr (fun _ hε =>
    (hlim.eventually (gt_mem_nhds hε)).mono fun n hn => (hb n).trans hn), hg⟩


private theorem IsPeak.test
    (pk : IsPeak (states d e v O r) O D H r h c N t p) :
    ∃ T : UpperTest d e v,
      dist T.point O < r ∧ T.err < r ∧ T.lin H ≤ c := by
  obtain ⟨s,_,hs,hsl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨x,hx,hscore⟩ := approx pk.mem
    (show Continuous (score D H c N t) by unfold score; fun_prop) hs hsl
  have hd : Tendsto (fun n => d (x n)) atTop (𝓝 p.1) := by
    exact (continuous_fst.tendsto _).comp hx
  have he : Tendsto (fun n => e (x n)) atTop (𝓝 p.2.1) := by
    exact (continuous_snd.fst.tendsto _).comp hx
  let L := (2*N) • (innerSL ℝ (p.1 - (D + t • H)))
  refine ⟨⟨x,s,hs,hsl,p.1,p.2.1,hd,he,L,N,pk.nonneg,?_⟩, pk.point, pk.err, pk.lin_le⟩
  intro u b y hyd hye
  have hd' : Tendsto (fun n => d (y n)) atTop (𝓝 p.1) := by
    simp_rw [hyd]
    simpa using hd.add (hsl.smul (tendsto_const_nhds (x := u)))
  have he' : Tendsto (fun n => e (y n)) atTop (𝓝 p.2.1) := by
    simp_rw [hye]
    simpa using he.add (hsl.mul_const b)
  have hmem : ∀ᶠ n in atTop, snap d e v (y n) ∈ states d e v O r := by
    filter_upwards [(hd'.dist tendsto_const_nhds).eventually (gt_mem_nhds pk.point),
      he'.eventually (gt_mem_nhds pk.err)] with n h1 h2
    exact subset_closure ⟨y n, ⟨h1,h2⟩,rfl⟩
  have hlim : Tendsto (fun n =>
      2*N*⟪d (x n) - (D + t • H), u⟫ + N*b + (1+N*‖u‖^2)*s n)
      atTop (𝓝 (L u + N*b)) := by
    change Tendsto _ _ (𝓝 (2*N*⟪p.1-(D+t • H),u⟫ + N*b))
    simpa using (((hd.sub_const (D+t • H)).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := u))).const_mul (2*N) |>.add_const (N*b)).add
        (hsl.const_mul (1+N*‖u‖^2))
  refine (ALE.of_eventually ?_).trans hlim.ale
  filter_upwards [hmem] with n hn
  have hi := (pk.upper (Ico_subset_Icc_self pk.seg) hn).trans (hscore n)
  simp only [score, snap, hyd, hye] at hi
  rw [add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hs n).le,
    real_inner_smul_right] at hi
  apply (div_le_iff₀ (hs n)).mpr
  linear_combination hi

public structure IsCentered (d : S → E) (e v : S → ℝ) (F : E → ℝ) : Prop where
  nonneg (x : S) : 0 ≤ e x
  bounded (O : E) (r : ℝ) :
    ∃ l u, ∀ x, dist (d x) O < r → v x ∈ Icc l u
  exists_seq (D : E) :
    ∃ x : ℕ → S, Tendsto (fun n => d (x n)) atTop (𝓝 D) ∧
      Tendsto (fun n => e (x n)) atTop (𝓝 0)
  limit (D : E) (x : ℕ → S)
      (hd : Tendsto (fun n => d (x n)) atTop (𝓝 D))
      (he : Tendsto (fun n => e (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => v (x n)) atTop (𝓝 (F D))

variable [ProperSpace E] {F : E → ℝ}

private theorem IsCentered.segment (hF : IsCentered d e v F)
    (hT : ∀ T : UpperTest d e v, dist T.point O < r → T.err < r → c < T.lin H)
    (hh : 0 ≤ h) (hseg : ∀ t ∈ Icc 0 h, dist (D + t • H) O < r) :
    h*c ≤ F (D + h • H) - F D := by
  obtain ⟨l,u,hb⟩ := hF.bounded O r
  let K := states d e v O r
  have hbox : IsCompact (closedBall O r ×ˢ Icc (0:ℝ) r ×ˢ Icc l u) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K ⊆ closedBall O r ×ˢ Icc (0:ℝ) r ×ˢ Icc l u := by
    refine closure_minimal ?_ hbox.isClosed
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨hx.le, ⟨hF.nonneg x,he.le⟩, hb x hx⟩
  have hk : IsCompact K := hbox.of_isClosed_subset isClosed_closure hsub
  have start : (D,0,F D) ∈ K := by
    obtain ⟨x,hd,he⟩ := hF.exists_seq D
    have hd0 : dist D O < r := by simpa using hseg 0 ⟨le_rfl,hh⟩
    refine hk.isClosed.mem_of_tendsto
      (hd.prodMk_nhds (he.prodMk_nhds (hF.limit D x hd he))) ?_
    filter_upwards [(hd.dist tendsto_const_nhds).eventually (gt_mem_nhds hd0),
      he.eventually (gt_mem_nhds (dist_nonneg.trans_lt hd0))] with n hn hn'
    exact subset_closure ⟨x n,⟨hn,hn'⟩,rfl⟩
  by_contra! hdrop
  obtain ⟨N,t,p,hpk⟩ := find_peak hh hk (fun _ hp => (hsub hp).2.1.1) hseg start (c := c) (by
    intro z hz
    obtain ⟨y,hy,hlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose x _ hx using hy
    replace hlim : Tendsto (fun n => snap d e v (x n)) atTop (𝓝 _) :=
      hlim.congr (fun n => (hx n).symm)
    have heq : z = F (D + h • H) := tendsto_nhds_unique
      ((continuous_snd.snd.tendsto _).comp hlim)
      (hF.limit _ x ((continuous_fst.tendsto _).comp hlim)
        ((continuous_snd.fst.tendsto _).comp hlim))
    rw [heq]
    exact sub_lt_comm.mp hdrop)
  obtain ⟨T,hpt,he,hlin⟩ := hpk.test
  exact (hT T hpt he).not_ge hlin

/-- Peak inequality. To control short secants along `H` from below, it
suffices to bound **all local tangent tests** on `H` from below. Note the
punctured neighbourhood includes both signs. -/
public theorem IsCentered.ale_secant (hF : IsCentered d e v F)
    (hT : ∀ b : ℝ, b < c → ∃ r > 0, ∀ T : UpperTest d e v,
      dist T.point D < r → T.err < r → b < T.lin H) :
    (fun _ => c) ≤ᵃ[𝓝[≠] (0:ℝ)] (fun t => (F (D + t • H) - F D) / t) := by
  intro ε hε
  obtain ⟨r,hr,hrT⟩ := hT (c-ε) (sub_lt_self _ hε)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (D + t • H) D < r :=
    ((show Continuous (fun t : ℝ => dist (D + t • H) D) by fun_prop).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  have hd {t : ℝ} (ht : t ∈ Ioo (-δ) δ) := hδ' (y := t) (by
    simpa [Real.dist_eq] using abs_lt.mpr ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)] with t ht hsmall
  apply sub_le_iff_le_add.mp
  rcases (show t ≠ 0 from ht).lt_or_gt with hneg | hpos
  · have hi := hF.segment (D := D + t • H) hrT (neg_nonneg.mpr hneg.le) (by
      intro s hs
      rw [add_assoc, ← add_smul]
      exact hd ⟨hsmall.1.trans_le (le_add_of_nonneg_right hs.1),
        ((add_le_add (le_refl t) hs.2).trans (add_neg_cancel t).le).trans_lt hδ⟩)
    rw [neg_smul, add_neg_cancel_right, neg_mul] at hi
    rw [le_div_iff_of_neg hneg, mul_comm]
    exact neg_le_neg_iff.mp (by simpa using hi)
  · rw [le_div_iff₀ hpos, mul_comm]
    exact hF.segment hrT hpos.le fun s hs =>
      hd ⟨(neg_lt_zero.mpr hδ).trans_le hs.1, hs.2.trans_lt hsmall.2⟩

end OAI.NumberTheory.BSD.RADCOM.C09
