module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Motion

/-! # Echo: reading spray residues -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


variable {a : ℂ}

lemma bi_deriv {F : X × ℂ → ℂ}
    (h : ∀ᶠ v in 𝓝 (x,a), Bi F v.1 v.2) :
    HolAt (fun y => deriv (fun b => F (y,b)) a) x ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (x,a), ‖deriv (fun b => F (v.1,b)) v.2‖ ≤ C := by
  obtain ⟨C,t,ht,hC⟩ := h.self_of_nhds.lip
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (inter_mem ht h)
  obtain ⟨V,hv',ho,ha⟩ := _root_.mem_nhds_iff.mp hv
  have ht y (hy : y ∈ u) b (hb : b ∈ V) := h (show (y,b) ∈ _ from ⟨hy,hv' hb⟩)
  let D (a b : ℂ) := if b ∈ V ∧ b ≠ a then fun y => (F (y,b)-F (y,a))/(b-a) else (0 : X → ℂ)
  have bound a (ha : a ∈ V) b y (hy : y ∈ u) : ‖D a b y‖ ≤ C := by
    unfold D
    split
    · next hb =>
        rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hb.2)),← dist_eq_norm_sub]
        simpa [Prod.dist_eq,dist_eq_norm_sub] using
          hC.dist_le_mul _ (ht y hy b hb.1).1 _ (ht y hy a ha).1
    · simp
  have lim a (ha : a ∈ V) y (hy : y ∈ u) :
      Tendsto (fun b => D a b y) (𝓝[≠] a) (𝓝 (deriv (fun b => F (y,b)) a)) := by
    refine (holAt_complex.mp (ht y hy a ha).2.right).differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha),self_mem_nhdsWithin]
      with b hb (hn : b ≠ a)
    simp [D,hb,hn,slope_def_field]
  refine ⟨(montel hu ?_ (bound a ha) (lim a ha)).1,C,C.coe_nonneg,?_⟩
  · intro b y hy
    unfold D
    split
    · next hb =>
        exact ((ht y hy b hb.1).2.left.sub (ht y hy a ha).2.left).div
          holAt_const (sub_ne_zero.mpr hb.2)
    · exact holAt_const
  · filter_upwards [prod_mem_nhds hu (ho.mem_nhds ha)] with v hv
    exact le_of_tendsto' (lim _ hv.2 _ hv.1).norm (fun _ => bound _ hv.2 _ _ hv.1)

variable [GoodMetric X]

lemma bi_deriv_post {m : X × ℂ → X} (h : ∀ᶠ v in 𝓝 (x,a), Bi m v.1 v.2)
    (hf : HolAt f (m (x,a))) :
    HolAt (fun y => deriv (fun b => f (m (y,b))) a) x ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (x,a), ‖deriv (fun b => f (m (v.1,b))) v.2‖ ≤ C := by
  refine bi_deriv (F:=f ∘ m) ?_
  filter_upwards [h,h.self_of_nhds.lip.continuousAt.eventually hf.eventually]
    with v hv hf using hv.post hf

variable [CompactSpace X]

lemma Vessel.echo_local {S : ℝ} (u : Vessel p S) (hS : 0 < S)
    {m : X × ℂ → X} (h : ∀ᶠ v in 𝓝 (x,a), Bi m v.1 v.2)
    (hd : p.d (m (x,a)) = 0) (hu : m (x,a) ∉ u.disk) :
    let E (v : X × ℂ) (n : ℕ) := u.tap 0 n (p.beacon (fun b => m (v.1,b)) v.2)
    (∀ n, HolAt (fun y => E (y,a) n) x) ∧
      ∃ C : ℝ, ∀ᶠ v in 𝓝 (x,a), ∀ n, ‖E v n‖ ≤ S⁻¹^n * C := by
  intro E
  obtain ⟨c,hc,e⟩ := exists_chart_zero (m (x,a))
  have near : ∀ᶠ y in 𝓝 (c 0), p.d y = 0 ∧ y ∉ u.disk := by
    rw [e]
    refine Eventually.and ?_ (u.compact.isClosed.isOpen_compl.mem_nhds hu)
    rw [← pure_sup_nhdsNE]
    exact ⟨hd,p.a.punct⟩
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.source_mem_nhds hc) ((c.continuousAt hc).eventually near))
  have hr' z (hz : ‖z‖ ≤ R) : z ∈ c.source ∧ p.d (c z)=0 ∧ c z ∉ u.disk :=
    hr (mem_closedBall_zero_iff.mpr hz)
  let q : Vessel p R := ⟨c,1,fun hz => (hr' _ hz).1,fun hz => one_frame (hr' _ hz).2.1⟩
  have hdis : Disjoint u.disk q.disk := Set.disjoint_right.mpr fun y hy => by
    obtain ⟨_,hz,rfl⟩ := q.disk_iff.mp hy
    exact (hr' _ hz).2.2
  obtain ⟨hol,A,hA⟩ := q.simple_kernel u hdis hS (half_pos hR) (half_lt_self hR)
  let z (v : X × ℂ) := c.symm (m v)
  let d (v : X × ℂ) := deriv (fun b => z (v.1,b)) v.2
  have ht : m (x,a) ∈ c.target := e ▸ c.map_source hc
  have hz : z (x,a) = 0 := by dsimp [z]; rw [← e, c.left_inv hc]
  obtain ⟨hd,B,hB,hBd⟩ := bi_deriv_post h (c.symm.holAt ht)
  have hb := h.self_of_nhds
  have ht0 : Tendsto z (𝓝 (x,a)) (𝓝 0) :=
    hz ▸ (hb.post (c.symm.holAt ht)).lip.continuousAt.tendsto
  have eq : ∀ᶠ v in 𝓝 (x,a), ‖z v‖ ≤ R/2 ∧ ∀ n,
      E v n = d v * u.tap 0 n (q.mode (z v) (-1)) := by
    filter_upwards [h,hb.lip.continuousAt.eventually (c.target_mem_nhds ht),
      ht0.eventually (closedBall_mem_nhds _ (half_pos hR))] with v hv hy hz
    have hz := mem_closedBall_zero_iff.mp hz
    refine ⟨hz,fun n => ?_⟩
    have hr := hz.trans (half_lt_self hR).le
    have hy' : p.d (m v)=0 := by rw [← c.right_inv hy]; exact (hr' _ hr).2.1
    dsimp [E]
    have hf : fill q.r (m v) = 1 := holAt_const.fill_eq
    rw [q.beacon hr (c.right_inv hy) hy' hv.right,hf,div_one,map_smul]
    rfl
  refine ⟨fun n => (hd.mul ((hol n).comp_of_eq (hb.post (c.symm.holAt ht)).left hz)).congr ?_,B*A,?_⟩
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq]
      with y hy using (hy.2 n).symm
  · filter_upwards [eq,hBd] with v hv hd n
    rw [hv.2 n,norm_mul,mul_left_comm _ B]
    exact mul_le_mul hd (hA _ hv.1 n) (norm_nonneg _) hB

/-- Upgrade local bounds to constants C and range 1/C. -/
lemma ample_near {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {P : ℝ → Y → ℂ → Prop}
    (h : ∀ y ∈ K, ∃ U ∈ 𝓝 (y,(0:ℂ)), ∀ᶠ C in atTop, ∀ v ∈ U, P C v.1 v.2) :
    ∀ᶠ C in atTop, ∀ y ∈ K, ∀ a, ‖a‖ ≤ C⁻¹ → P C y a := by
  apply ample_compact hK
  intro y hy
  obtain ⟨U,hU,h⟩ := h y hy
  obtain ⟨u,hu,v,hv,he⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨r,hr,hv⟩ := nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨u, mem_nhdsWithin_of_mem_nhds hu,?_⟩
  filter_upwards [h,tendsto_inv_atTop_zero.eventually (ge_mem_nhds hr)]
    with C h hc y hy a ha
  exact h (y,a) (he ⟨hy,hv (mem_closedBall_zero_iff.mpr (ha.trans hc))⟩)

namespace Rig
variable (g : Rig p H) {c : X} (s : Spray c H.outside)

def echo (x : X) (a : ℂ) (i : ι) (n : ℕ) :=
  (g.v i).tap 0 n (p.beacon (fun b => s.m (x,b)) a)

variable {α ε : ℝ} [Finite ι]

omit [Finite ι] in
private lemma echo_near (i : ι) (hx : x ∈ H.outside) (ha : ‖a‖ < s.r)
    (hy : s.m (x,a) ∈ coast H) :
    (∀ n, HolAt (fun y => g.echo s y a i n) x) ∧
      ∃ B : ℝ, ∀ᶠ v in 𝓝 (x,a), ∀ n, ‖g.echo s v.1 v.2 i n‖ ≤ (1/4:ℝ)⁻¹ ^ n * B := by
  have h : 1/4 ≤ g.R := (by norm_num : (1:ℝ)/4 ≤ 1).trans g.gt.le
  let u := (g.v i).shrink h
  refine u.echo_local (by norm_num) (s.around hx ha) (g.free _ hy) ?_
  exact fun hd => g.sea.mp hy i (image_mono (closedBall_subset_ball (by norm_num)) hd)

private lemma echo_bound :
    ∀ᶠ C in atTop, ∀ i x, x ∈ H.outside → ∀ a, ‖a‖ ≤ C⁻¹ →
      ∀ n, ‖g.echo s x a i n‖ ≤ C * exp (C*n) := by
  refine eventually_all.mpr fun i => ample_near H.compact_outside fun x hx => ?_
  have hr : ‖(0:ℂ)‖ < s.r := by simpa using s.pos
  obtain ⟨-,B,hB⟩ := g.echo_near s i hx hr
    (by rw [s.center hx]; exact interior_subset (g.exterior hx))
  refine ⟨_, hB,?_⟩
  filter_upwards [crude B (1/4)⁻¹ (by norm_num)] with C h v hv n
  exact (hv n).trans (by rw [mul_comm]; exact h n)

def Edge (g : Rig p H) (α ε C : ℝ) (j : ι) (E : ι → ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ a : Fin N → ℂ, ∃ b : Fin (2*N) → ℂ,
    (∀ m, ‖a m‖ ≤ C * exp (ε * (2*N))) ∧ (∀ n, ‖b n‖ ≤ C * exp (ε * (2*N))) ∧
    ∀ i, ∀ n : Fin (2*N), ‖E i n - ((∑ m : Fin N, g.graph i n j m * a m) +
        if i = j then b n else 0)‖ ≤ C * exp (-α * N)

omit [GoodMetric X] in
private lemma edge_algebra (ha : 0 < α) (hr : exp (2*α) < g.R) (he : 0 < ε)
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ C in atTop, ∀ j z (d : ℂ), ‖z‖ ∈ Icc (exp (-ε)) (min (exp ε) (exp α)) → ‖d‖ ≤ D →
      g.Edge α ε C j (fun i n => d * (g.v i).tap 0 n ((g.v j).mode z (-1))) := by
  obtain ⟨A,hA,h⟩ := g.edge_simple ha hr
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (D*A)]
    with C hC hC' j z d hz hd N
  have hp := (Real.exp_pos _).trans_le hz.1
  have hin : ‖z⁻¹‖ ≤ exp ε := by
    rw [norm_inv, inv_le_comm₀ hp (Real.exp_pos _), ← Real.exp_neg]
    exact hz.1
  have pow {w : ℂ} (hw : ‖w‖ ≤ exp ε) {k : ℕ} (hk : k ≤ 2*N) :
      ‖d‖ * ‖w ^ k‖ ≤ C * exp (ε * (2*N)) := by
    rw [norm_pow]
    refine mul_le_mul (hd.trans hC) ((pow_le_pow_left₀ (norm_nonneg _) hw k).trans ?_)
      (by positivity) (hD.trans hC)
    rw [pow_exp]; gcongr; exact_mod_cast hk
  refine ⟨fun m => d * z^m.val, fun n => d * -(z⁻¹^(n.val+1)),
    fun m => by rw [norm_mul]; exact pow (le_min_iff.mp hz.2).1 (by omega),
    fun n => by rw [norm_mul,norm_neg]; exact pow hin (by omega),
    fun i n => ?_⟩
  have h := h i j z (norm_pos_iff.mp hp) (le_min_iff.mp hz.2).2 n N
  have hh := mul_le_mul hd h (norm_nonneg _) hD
  rw [← norm_mul,mul_sub,mul_add,mul_ite,mul_zero,Finset.mul_sum,← mul_assoc D A] at hh
  simp only [mul_left_comm d (g.graph _ _ _ _)] at hh
  exact hh.trans (by gcongr)

private lemma echo_edge (ha : 0 < α) (hr : exp (2*α) < g.R) (he : 0 < ε) :
    ∀ᶠ C in atTop, ∀ j, ∀ x ∈ (H.hole j).edge, ∀ a, ‖a‖ ≤ C⁻¹ →
      g.Edge α ε C j (g.echo s x a) := by
  refine eventually_all.mpr fun j => ample_near (H.hole j).compact_edge fun x hx => ?_
  let q := g.v j
  have hx' := H.edge_subset j hx
  have ht : s.m (x,0) ∈ q.c.target ∧ ‖q.c.symm (s.m (x,0))‖ = 1 := by
    rw [s.center hx']
    obtain ⟨w,hw,e⟩ := hx
    rw [mem_sphere,dist_zero_right] at hw
    have e : q.c w = x := e
    rw [← e,q.left (hw.trans_le g.gt.le)]
    exact ⟨q.c.map_source (q.src (hw.trans_le g.gt.le)),hw⟩
  let z v := q.c.symm (s.m v)
  let μ (v : X × ℂ) := deriv (fun b => z (v.1,b)) v.2
  let d v := μ v / fill q.r (s.m v)
  have har := s.around hx' (a:=0) (by simpa using s.pos)
  obtain ⟨-,B,hB,hμ⟩ := bi_deriv_post har (q.c.symm.holAt ht.1)
  obtain ⟨K,hK,hb⟩ := (ample_pos.and g.seam_bound).exists
  let L := max (1/2) (exp (-ε))
  let U := min (exp ε) (exp α)
  have hl : L < 1 := max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith))
  have hu : 1 < U := lt_min (Real.one_lt_exp_iff.mpr he) (Real.one_lt_exp_iff.mpr ha)
  have hm := har.self_of_nhds.lip.continuousAt
  have hz : Tendsto (fun v => ‖z v‖) (𝓝 (x,0)) (𝓝 1) :=
    ht.2 ▸ ((q.c.symm.continuousAt ht.1).comp hm).norm
  refine ⟨_,har.and ((hm.eventually (q.c.target_mem_nhds ht.1)).and
    (hμ.and (hz.eventually (Icc_mem_nhds hl hu)))),?_⟩
  filter_upwards [g.edge_algebra ha hr he (mul_nonneg hB hK.le)] with C h v hv
  obtain ⟨hbi,hv,hμ,hz⟩ := hv
  have e : q.c (z v) = s.m v := q.c.right_inv hv
  have hz' : ‖z v‖ ∈ Icc (1/2) g.R := by
    have hul : U < g.R :=
      (min_le_right ..).trans_lt ((Real.exp_lt_exp.mpr (by linarith)).trans hr)
    exact ⟨(le_max_left ..).trans hz.1,hz.2.trans hul.le⟩
  have hd := g.free _ (g.annulus j hz')
  have hq := hb j _ hz'
  change UnitBound K (fill q.r (q.c (z v))) at hq
  change p.d (q.c (z v)) = 0 at hd
  rw [e] at hd hq
  have heq : g.echo s v.1 v.2 = _ := funext fun i => funext fun n =>
    show g.echo s v.1 v.2 i n = d v * (g.v i).tap 0 n (q.mode (z v) (-1)) by
      rw [echo,q.beacon hz'.2 e hd hbi.right,map_smul]; rfl
  rw [heq]
  refine h j _ _ ⟨(le_max_right ..).trans hz.1,hz.2⟩ ?_
  unfold d
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_mul hμ hq.inv.hi (norm_nonneg _) hB

include g in
omit [GoodMetric X] in
private lemma near (he : 0 < ε) :
    ∀ᶠ C in atTop, ∀ x ∈ H.outside, ∀ a, ‖a‖ ≤ C⁻¹ →
      s.m (x,a) ∈ coast H ∧ dist x (s.m (x,a)) ≤ ε := by
  refine ample_near H.compact_outside fun x hx => ?_
  have hm := (s.bi hx (a:=0) (by simpa using s.pos)).lip.continuousAt
  have h₀ : coast H ∈ 𝓝 (s.m (x,0)) := by
    rw [s.center hx]; exact mem_interior_iff_mem_nhds.mp (g.exterior hx)
  exact ⟨_, (hm.eventually h₀).and ((continuousAt_fst.dist hm).eventually
    (ge_mem_nhds (by simpa [s.center hx]))), .of_forall fun _ _ h => h⟩

lemma launch (ha : 0 < α) (hr : exp (2*α) < g.R) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < s.r ∧
      ∀ t : (k : ℕ) → Fin k → ℂ, (∀ k u, ‖t k u‖ ≤ r) →
      ∃ I : Instrument g.pane α ε,
        (∀ k x u, I.ask k x u = s.m (x,t k u)) ∧
        ∀ k x u, I.echo k x u = g.echo s x (t k u) := by
  obtain ⟨C,hC,hsmall,hb,he,hn⟩ := (ample_pos.and
    ((tendsto_inv_atTop_zero.eventually (gt_mem_nhds s.pos)).and
      ((g.echo_bound s).and ((g.echo_edge s ha hr he).and (g.near s he))))).exists
  refine ⟨C⁻¹,by positivity,hsmall,fun t ht => ?_⟩
  have ht' k u := (ht k u).trans_lt hsmall
  exact ⟨{
    ask k x u := s.m (x,t k u)
    echo k x u := g.echo s x (t k u)
    hol k u _ hx := (s.bi hx (ht' k u)).left
    hol_echo k u i n x hx :=
      (g.echo_near s i hx (ht' k u) (hn x hx _ (ht k u)).1).1 n
    near k x hx u := hn x hx _ (ht k u)
    crude := ⟨C,fun k x hx u i => hb i x hx _ (ht k u)⟩
    edge := ⟨C,fun k u j x hx => he j x hx _ (ht k u)⟩
  }, fun _ _ _ => rfl,fun _ _ _ => rfl⟩

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
