module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Acyclic

/-! # Regular branch function and critical zeros -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

lemma ét_pow {w : ℂ} (hw : w ≠ 0) {n : ℕ} (hn : 0 < n) : ÉtAt (fun z => z ^ n) w := by
  rw [étAt_complex, (hasDerivAt_pow n w).deriv]
  exact ⟨analyticAt_id.pow n, mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hw)⟩

lemma root_one {n : ℕ} (hn : 0 < n) : ∃ s : ℂ → ℂ,
    HolAt s 1 ∧ s 1 = 1 ∧ ∀ᶠ w in 𝓝 (1:ℂ), s w ^ n = w := by
  obtain ⟨p,hp,e⟩ := ét_pow one_ne_zero hn
  have he : p 1 = 1 := by simp [e]
  rw [← he]
  exact ⟨p.symm, p.symm.holAt (p.map_source hp), (p.left_inv hp).trans he.symm,
    (p.right_eventually (p.map_source hp)).mono (fun w hw => (congrFun e _).symm.trans hw)⟩

lemma branch_coord {x : X} {f : X → ℂ} (hf : HolAt f x) (h0 : f x = 0)
    (hn : ¬f =ᶠ[𝓝[≠] x] 0) :
    ∃ (n : ℕ) (a : ℂ) (t : X → ℂ), 0 < n ∧ a ≠ 0 ∧ ÉtAt t x ∧ t x = 0 ∧
      ∀ᶠ y in 𝓝 x, f y = a * (t y) ^ n := by
  obtain ⟨m,hm⟩ := hf.mer.sharp hn
  have := hm.le_of_depth (hf.depth_one_iff.mpr h0)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
  have hp : 0 < n := by omega
  let u := (germChart x).symm
  have hx : x ∈ u.source := by simpa [u] using (germChart x).map_source (germChart_src x)
  have hu : u x = 0 := by simpa [u] using (germChart x).left_inv (germChart_src x)
  have hs := (u.étAt hx).sharp hu
  let v := fill (f / ((u : X → ℂ)^n))
  have hv : Sharp x 0 (f / ((u : X → ℂ)^n)) := by simpa using hm.div (hs.pow n)
  have hv0 : v x ≠ 0 := fun h => hv.fails (hv.depth.depth_one_iff.mpr h)
  let r y := v y / v x
  have hr : HolAt r x := hv.depth.fill_hol.fun_div holAt_const hv0
  have hr0 : r x = 1 := div_self hv0
  obtain ⟨s,hss,hs0,e⟩ := root_one hp
  let t y := u y * s (r y)
  have hc := hss.comp_of_eq hr hr0
  have ht : HolAt t x := (u.holAt hx).fun_mul hc
  have ht0 : t x = 0 := by simp [t,hu]
  refine ⟨n,v x,t,hp,hv0,(ht.ét_iff ht0).mpr (hs.mul (hc.sharp (by simp [hr0,hs0]))),ht0,?_⟩
  rw [← pure_sup_nhdsNE]
  refine ⟨show f x = _ by simp [h0,ht0,hp.ne'],?_⟩
  rw [← hr0] at e
  filter_upwards [hs.eventually_ne, hv.depth.mer.fill_eq,
    (hr.continuousAt.eventually e).filter_mono nhdsWithin_le_nhds] with y hy ey hey
  change v y = f y / u y ^ n at ey
  unfold t
  rw [mul_pow,hey]
  unfold r
  rw [ey]
  field_simp

/-- Nonconstant function, meromorphic at c and holomorphic elsewhere. -/
structure Branch (c : X) (f : X → ℂ) : Prop where
  mer : ∀ x, Mer x f
  hol : ∀ x, x ≠ c → HolAt f x
  varies : ∀ x a, ¬ ((fun y => f y - a) =ᶠ[𝓝[≠] x] 0)

variable {c x : X} {f : X → ℂ}

lemma Branch.coord (hf : Branch c f) (hx : x ≠ c) :
    ∃ (n : ℕ) (a : ℂ) (t : X → ℂ), 0 < n ∧ a ≠ 0 ∧ ÉtAt t x ∧ t x = 0 ∧
      ∀ᶠ y in 𝓝 x, f y - f x = a * (t y)^n :=
  branch_coord ((hf.hol _ hx).fun_sub holAt_const) (sub_self _) (hf.varies _ _)

lemma Branch.isolated (hf : Branch c f) (x : X) : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := by
  obtain ⟨n,h⟩ := ((hf.mer x).sub (mer_const (f x))).sharp (hf.varies x _)
  exact h.eventually_ne.mono fun _ hy => sub_ne_zero.mp hy

lemma Branch.eventually_ét (hf : Branch c f) (hx : x ≠ c) : ∀ᶠ y in 𝓝[≠] x, ÉtAt f y := by
  obtain ⟨n,a,t,hn,ha,ht,ht0,e⟩ := hf.coord hx
  filter_upwards [ht.eventually.filter_mono nhdsWithin_le_nhds, (ht.sharp ht0).eventually_ne,
    e.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y hy hne he
  refine (((Patch.affine (f x) a ha).étAt (by simp)).comp ((ét_pow hne hn).comp hy)).congr ?_
  filter_upwards [he] with z hz
  simp [←hz]

section
variable [ConnectedSpace X]

lemma branch_of_simple (hm : ∀ y, Mer y f) (hh : ∀ y, y ≠ c → HolAt f y)
    (hx : Sharp x 1 f) : Branch c f := by
  refine ⟨hm,hh, fun y a he => ?_⟩
  have e := mer_identity (fun z => (hm z).sub (mer_const a)) he x
  have e' : f =ᶠ[𝓝[≠] x] fun _ => a := e.mono fun _ => sub_eq_zero.mp
  by_cases ha : a = 0
  · subst a; exact hx.not_punct_zero e'
  exact one_ne_zero ((hx.congr e').unique (sharp_const ha))

variable [CompactSpace X] [GoodMetric X]

lemma branch_exists (hx : x ≠ c) :
    ∃ f, Branch c f ∧ f x = 0 ∧ ÉtAt f x := by
  obtain ⟨f,⟨n,hn,hc⟩,hf⟩ := exists_lone_pole c
  obtain ⟨h,hpx,hpc,hp⟩ := exists_simple_pole hx
  let v y := f y - f x
  have hv : Sharp c n v := hc.of_diff (m:=0)
    (by rw [show v-f = (fun _ => -f x) by ext; simp [v]]; exact depth_const _) hn
  have hvh y (hy : y ≠ c) : HolAt v y := (hf y hy).fun_sub holAt_const
  have hvm y : Mer y v := by
    by_cases hy : y=c
    · exact hy ▸ hv.depth.mer
    exact (hvh y hy).mer
  obtain ⟨k,hk⟩ := (hvm x).sharp (fun e => hv.not_punct_zero (mer_identity hvm e c))
  have hk1 := hk.le_of_depth ((hvh x hx).depth_one_iff.mpr (sub_self _))
  let u := v * h ^ (k-1).toNat
  have hu : Sharp x 1 u := by
    rw [show (1:ℤ) = k + ↑(k-1).toNat * -1 by omega]
    exact hk.mul (hpx.pow _)
  have hud y (hy : y ≠ c) : Depth y 0 u := by
    by_cases he : y=x
    · subst y; exact hu.depth.weaken zero_le_one
    exact ((hvh y hy).mul ((hp y hy he).pow _)).depth
  have hfill : Sharp x 1 (fill u) := hu.congr hu.depth.mer.fill_eq.symm
  have hol y (hy : y ≠ c) := (hud y hy).fill_hol
  have he0 := (hol x hx).depth_one_iff.mp hfill.depth
  refine ⟨fill u, branch_of_simple ?_ hol hfill, he0, ((hol x hx).ét_iff he0).mpr hfill⟩
  intro y
  by_cases hy : y=c
  · subst y
    have h : Mer c u := (hvm c).mul (hpc.pow _)
    exact h.congr h.fill_eq.symm
  exact (hol y hy).mer

/-- g is divisible by the centered branch function, locally. -/
def Safe (f g : X → ℂ) (x : X) : Prop :=
  ∃ u, HolAt u x ∧ ∀ᶠ y in 𝓝 x, g y = (f y - f x) * u y

omit [ConnectedSpace X] [CompactSpace X] [GoodMetric X] in
lemma Safe.mul {g v : X → ℂ} (h : Safe f g x) (hv : HolAt v x) : Safe f (g*v) x := by
  obtain ⟨u,hu,e⟩ := h
  refine ⟨u*v,hu.mul hv,?_⟩
  filter_upwards [e] with y hy
  simp [hy,mul_assoc]

lemma safe_one (hx : x ≠ c) (hf : Branch c f) (h0 : f x = 0) (he : ÉtAt f x)
    {y : X} (hy : y ≠ c) (hyx : y ≠ x) :
    ∃ g, (∀ z, z ≠ c → HolAt g z) ∧ g x ≠ 0 ∧ Safe f g y := by
  by_cases hy' : f y = 0
  · obtain ⟨h,hx',-,hh⟩ := exists_simple_pole hx
    have hs : Sharp x 0 (f*h) := (he.sharp h0).mul hx'
    refine ⟨fill (f*h), ?_, fun h => hs.fails (hs.depth.depth_one_iff.mpr h),
      h, hh y hy hyx, ?_⟩
    · intro z hz
      by_cases hz' : z=x
      · exact hz' ▸ hs.depth.fill_hol
      exact ((hf.hol z hz).mul (hh z hz hz')).depth.fill_hol
    · filter_upwards [((hf.hol y hy).mul (hh y hy hyx)).eventually] with z hz
      simp [hz.fill_eq, hy']
  · exact ⟨fun z => f z - f y, fun z hz => (hf.hol z hz).fun_sub holAt_const, by simp [h0,hy'],
      fun _ => 1, holAt_const, by simp⟩

lemma safe_exists (hx : x ≠ c) (hf : Branch c f) (h0 : f x = 0) (he : ÉtAt f x)
    {K : Set X} (hK : IsCompact K) (hc : c ∉ K) :
    ∃ g, (∀ z, z ≠ c → HolAt g z) ∧ g x ≠ 0 ∧
      ∀ z ∈ K, ¬ÉtAt f z → Safe f g z := by
  let S := {z ∈ K | ¬ ÉtAt f z}
  have hfin : S.Finite := finite_bad hK (fun z hz => hf.eventually_ét (ne_of_mem_of_not_mem hz hc))
  suffices h : ∀ t ⊆ S, ∃ g, (∀ z, z ≠ c → HolAt g z) ∧ g x ≠ 0 ∧
      ∀ z ∈ t, Safe f g z by
    obtain ⟨g,hg,hx,h⟩ := h S Subset.rfl
    exact ⟨g,hg,hx,fun z hz he => h z ⟨hz,he⟩⟩
  intro t ht
  induction t, hfin.subset ht using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ _ => holAt_const, one_ne_zero, by simp⟩
  | @insert y t _ _ ih =>
    obtain ⟨v,hv,hx',hs⟩ := ih ((subset_insert ..).trans ht)
    obtain ⟨hy,hye⟩ := ht (mem_insert y t)
    have hyc := ne_of_mem_of_not_mem hy hc
    obtain ⟨g,hg,hx'',hy'⟩ := safe_one hx hf h0 he hyc (fun h => hye (h ▸ he))
    refine ⟨g*v,fun z hz => (hg z hz).mul (hv z hz), mul_ne_zero hx'' hx', ?_⟩
    rintro z (rfl|hz)
    · exact hy'.mul (hv _ hyc)
    · rw [mul_comm]; exact (hs z hz).mul (hg z (ne_of_mem_of_not_mem (ht (Or.inr hz)).1 hc))

end

lemma ét_intermediate {p : ℂ → X} {z : ℂ} (hp : HolAt p z) (hf : HolAt f (p z))
    (h : ÉtAt (f ∘ p) z) : ÉtAt f (p z) := by
  obtain ⟨c,hc⟩ := exists_chart (p z)
  let q := c.symm ∘ p
  have hq0 : c (q z) = p z := c.right_inv hc
  have hq := holAt_complex.mp ((c.symm.holAt hc).comp hp)
  have he : ÉtAt ((f ∘ c) ∘ q) z := h.congr (by
    filter_upwards [hp.continuousAt.eventually (c.target_mem_nhds hc)] with w hw
    exact congrArg f (c.right_inv hw).symm)
  have hf' : AnalyticAt ℂ (f ∘ c) (q z) :=
    (holAt_chart c (c.map_target hc)).mp (by rw [c.right_inv hc]; exact hf)
  have hd := (étAt_complex.mp he).2
  rw [deriv_comp _ hf'.differentiableAt hq.differentiableAt] at hd
  rw [← hq0, ← (c.étAt (show q z ∈ _ from c.map_target hc)).étAt_comp_iff, étAt_complex]
  exact ⟨hf',left_ne_zero_of_mul hd⟩

/-- Germ-lifting condition along an affine disk. -/
structure Trail (c : X) (f : X → ℂ) (x : X) (b : ℂ)
    (r : ℝ) (p : ℂ → X) : Prop where
  center : p 0 = x
  hol : HolOn p (ball 0 r)
  avoids : ∀ z ∈ ball 0 r, p z ≠ c
  lift : ∀ z ∈ ball 0 r, f (p z) = f x + b*z

namespace Trail
variable {p q : ℂ → X} {r : ℝ} {b z : ℂ}

lemma mono (h : Trail c f x b r p) {r' : ℝ} (hr : r' ≤ r) :
    Trail c f x b r' p :=
  let hs := ball_subset_ball (x:=0) hr
  ⟨h.center,h.hol.mono hs,fun z hz => h.avoids z (hs hz), fun z hz => h.lift z (hs hz)⟩

lemma ét (h : Trail c f x b r p) (hf : Branch c f) (hb : b ≠ 0) (hz : z ∈ ball 0 r) :
    ÉtAt f (p z) :=
  ét_intermediate (h.hol z hz) (hf.hol _ (h.avoids z hz))
    (((Patch.affine (f x) b hb).étAt (by simp)).congr (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (h.lift w hw).symm))

lemma still (h : Trail c f x 0 r p) (hf : Branch c f) (hz : z ∈ ball 0 r) :
    ∀ᶠ w in 𝓝 z, p w = p z := by
  filter_upwards [isOpen_ball.mem_nhds hz,
    (h.hol z hz).continuousAt.eventually (eventually_nhdsWithin_iff.mp (hf.isolated (p z)))]
    with w hw hc
  by_contra he
  exact (hc he) (by rw [h.lift w hw, h.lift z hz]; simp)

lemma unique (hf : Branch c f) (h : Trail c f x b r p) (h' : Trail c f x b r q) :
    EqOn p q (ball 0 r) := by
  intro z hz
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  refine ((convex_ball (0:ℂ) r).isPreconnected.induction₂
    (fun u v => p u = q u ↔ p v = q v) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (mem_ball_self hr) hz).mp (h.center.trans h'.center.symm)
  intro w hw
  have hp := (h.hol w hw).continuousAt
  have hq := (h'.hol w hw).continuousAt
  rw [isOpen_ball.nhdsWithin_eq hw]
  by_cases he : p w = q w
  · by_cases hb : b = 0
    · subst b
      filter_upwards [h.still hf hw,h'.still hf hw] with v hv hv'
      rw [hv,hv']
    obtain ⟨d,hd,rfl⟩ := h.ét hf hb hw
    filter_upwards [hp.eventually (d.source_mem_nhds hd),
      hq.eventually (d.source_mem_nhds (he ▸ hd)),
      isOpen_ball.mem_nhds hw] with v h1 h2 hv
    exact iff_of_true he (d.injOn h1 h2 ((h.lift _ hv).trans (h'.lift _ hv).symm))
  filter_upwards [(hp.dist hq).eventually_ne (dist_ne_zero.mpr he)] with v hv
  exact iff_of_false he (dist_ne_zero.mp hv)

end Trail

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
