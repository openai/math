module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Basic

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}

namespace Form
variable {I : Type*}

lemma tendsto_iff {f : I → Form V} {l : Filter I} {a : Form V} :
    Tendsto f l (𝓝 a) ↔ ∀ X Y, Tendsto (fun i => f i X Y) l (𝓝 (a X Y)) := by
  simpa only [tendsto_pi_nhds, eval] using
    (tendsto_subtype_rng (f := f) (l := l) (x := a))

def lin (f : Form V) (y : V) : V →ₗ[ℝ] ℝ where
  toFun x := f x y
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma sum1 (f : Form V) {s : Finset I} (x : I → V) (y : V) :
    f (∑ i ∈ s, x i) y = ∑ i ∈ s, f (x i) y := map_sum (lin f y) x s

lemma sum2 (f : Form V) {s : Finset I} (x : V) (y : I → V) :
    f x (∑ i ∈ s, y i) = ∑ i ∈ s, f x (y i) := by rw [f.sym, f.sum1]; simp_rw [f.sym x]

lemma tendsto [FiniteDimensional ℝ V]
    {f : I → Form V} {l : Filter I} {a : Form V} (hf : Tendsto f l (𝓝 a))
    {X Y : I → V} (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => f i (X i) (Y i)) l (𝓝 (a x y)) := by
  let b := Module.finBasis ℝ V
  have hb (p : Form V) (u v : V) : p u v =
      ∑ i, ∑ j, b.coord i u * (b.coord j v * p (b i) (b j)) := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    rw [p.sum1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [p.sum2]
    exact Finset.sum_congr rfl fun j _ => by rw [p.smul1,p.smul2]; rfl
  rw [hb a x,show (fun i => f i (X i) (Y i)) = _ from funext fun i => hb (f i) (X i) (Y i)]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((b.coord i).continuous_of_finiteDimensional.tendsto _).comp hx).mul
      ((((b.coord j).continuous_of_finiteDimensional.tendsto _).comp hy).mul
        (tendsto_iff.mp hf _ _))
end Form

lemma Cone.big (c : Cone K) (hx : x ∈ interior K) (y : V) :
    ∃ a : ℝ, 0 ≤ a ∧ a • x - y ∈ interior K := by
  have ht : Tendsto (fun a : ℝ => x - a • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : ℝ => x - a • y) by fun_prop).continuousAt
      (x := 0) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨a,ha,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (isOpen_interior.eventually_mem hx))).exists
  change 0 < a at ha
  refine ⟨a⁻¹,(inv_pos.mpr ha).le,?_⟩
  simpa [smul_sub,ha.ne'] using c.smul_int (inv_pos.mpr ha) h


variable {I : Type*}

lemma Form.exists_limit (c : Cone K) {f : I → Form V} {l : Filter I} [l.NeBot]
    (h : ∀ x ∈ K, ∃ a, Tendsto (fun i => f i x x) l (𝓝 a)) :
    ∃ a, Tendsto f l (𝓝 a) := by
  have hc {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
      ∃ a, Tendsto (fun i => f i x y) l (𝓝 a) := by
    obtain ⟨a,ha⟩ := h _ (c.add hx hy)
    obtain ⟨b,hb⟩ := h _ hx
    obtain ⟨d,hd⟩ := h _ hy
    refine ⟨_,(((ha.sub hb).sub hd).div_const 2).congr (fun i => ?_)⟩
    simp [Form.sym _ y x]
    ring
  have split (x : V) : ∃ p ∈ K, ∃ n ∈ K, x = p-n := by
    obtain ⟨u,hu⟩ := c.thick
    obtain ⟨a,ha,hx⟩ := c.big hu x
    exact ⟨_, c.smul ha (interior_subset hu), _, interior_subset hx, by abel⟩
  have all (x y : V) : ∃ a, Tendsto (fun i => f i x y) l (𝓝 a) := by
    obtain ⟨p,hp,q,hq,rfl⟩ := split x
    obtain ⟨r,hr,s,hs,rfl⟩ := split y
    obtain ⟨_,ha⟩ := hc hp hr
    obtain ⟨_,hb⟩ := hc hp hs
    obtain ⟨_,hc'⟩ := hc hq hr
    obtain ⟨_,hd⟩ := hc hq hs
    exact ⟨_, ((ha.sub hb).sub (hc'.sub hd)).congr
      (fun i => by rw [Form.sub1,Form.sub2,Form.sub2])⟩
  choose a ha using all
  have hfa : IsForm a := by
    constructor
    · exact fun x y => tendsto_nhds_unique (ha x y)
        ((ha y x).congr (fun i => (f i).sym y x))
    · exact fun x y z => tendsto_nhds_unique (ha (x+y) z)
        (((ha x z).add (ha y z)).congr (fun i => ((f i).add1 ..).symm))
    · exact fun b x y => tendsto_nhds_unique (ha (b • x) y)
        ((tendsto_const_nhds.mul (ha x y)).congr
          (fun i => ((f i).smul1 ..).symm))
  exact ⟨⟨a,hfa⟩, Form.tendsto_iff.mpr ha⟩

lemma ul_bounded_limit {X : Type*} [TopologicalSpace X]
    {l : Ultrafilter I} {A : Set X} {f : I → X}
    (c : IsCompact A) (h : ∀ᶠ i in (l : Filter I), f i ∈ A) :
    ∃ a ∈ A, Tendsto f (l : Filter I) (𝓝 a) :=
  isCompact_iff_ultrafilter_le_nhds.mp c (l.map f) (le_principal_iff.mpr h)


lemma Legal.net_add (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K) :
    s.w x - s.e x x ≤ s.w (x+y) - s.e (x+y) (x+y) := by
  have ht := h.d_add c hx hy
  rw [State.d_eq,State.d_eq,s.h.add1,s.h.add2,s.h.add2] at ht
  linarith [h.h_pos hx hy,h.h_pos hy hx,h.h_pos hy hy]

variable [FiniteDimensional ℝ V]

lemma state_ul_limit (c : Cone K) {u : Ultrafilter I} {f : I → State V}
    (hf : ∀ᶠ i in (u : Filter I), Legal K (f i))
    {e : Form V} (he : Tendsto (fun i => (f i).e) (u : Filter I) (𝓝 e))
    {X : I → V} (hx : Tendsto X (u : Filter I) (𝓝 x)) (xi : x ∈ interior K)
    {b : ℝ} (hb : ∀ᶠ i in (u : Filter I), (f i).w (X i) ≤ b) :
    ∃ t, Tendsto f (u : Filter I) (𝓝 t) := by
  let l : Filter I := u
  have bw (y) (hy : y ∈ K) : ∃ d, ∀ᶠ i in l, (f i).w y ≤ d := by
    obtain ⟨a,ha,hya⟩ := c.big xi y
    have ht : Tendsto (fun i => a • X i - y) l (𝓝 (a • x - y)) :=
      (hx.const_smul a).sub tendsto_const_nhds
    have ex := (Form.tendsto he hx hx).eventually_const_lt (show e x x - 1 < e x x by linarith)
    have ey := (Form.tendsto_iff.mp he y y).eventually_lt_const
      (show e y y < e y y + 1 by linarith)
    refine ⟨a^2*(b-(e x x-1)) + (e y y+1), ?_⟩
    filter_upwards [hf,hb,ex,ey,ht.eventually (mem_interior_iff_mem_nhds.mp hya),
      hx.eventually (mem_interior_iff_mem_nhds.mp xi)] with i fi bi exi eyi ki xi
    have h := fi.net_add c hy ki
    rw [add_sub_cancel _ _,fi.w_smul xi ha,Form.smul1,Form.smul2] at h
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub bi exi.le) (sq_nonneg a)]
  have get (p : I → ℝ) (d : ℝ) (h : ∀ᶠ i in l, 0 ≤ p i ∧ p i ≤ d) :
      ∃ s, Tendsto p l (𝓝 s) := by
    obtain ⟨s,_,hs⟩ := ul_bounded_limit (isCompact_Icc (a := 0) (b := d)) (f := p) h
    exact ⟨s,hs⟩
  have lw (y) : ∃ s, Tendsto (fun i => (f i).w y) l (𝓝 s) := by
    by_cases hy : y ∈ K
    · obtain ⟨d,hd⟩ := bw y hy
      exact get _ d ((hf.mono fun i hi => hi.w_pos y).and hd)
    · exact ⟨0,tendsto_const_nhds.congr' (hf.mono fun i hi => (hi.off hy).symm)⟩
  choose w hw using lw
  have lg : ∃ g, Tendsto (fun i => (f i).g) l (𝓝 g) := Form.exists_limit c (by
    intro y hy
    obtain ⟨d,hd⟩ := bw y hy
    apply get _ d
    filter_upwards [hf,hd] with i fi di using ⟨fi.g_pos y,(fi.w_ge hy).trans di⟩)
  have lh : ∃ h, Tendsto (fun i => (f i).h) l (𝓝 h) := Form.exists_limit c (by
    intro y hy
    apply get _ (w y - e y y + 1)
    have hi := ((hw y).sub (Form.tendsto_iff.mp he y y)).eventually_lt_const
      (show w y - e y y < w y - e y y + 1 by linarith)
    filter_upwards [hf,hi] with i fi di
    have hp := fi.d_pos c hy
    rw [State.d_eq] at hp
    exact ⟨fi.h_pos hy hy,(sub_nonneg.mp hp).trans di.le⟩)
  obtain ⟨g,hg⟩ := lg
  obtain ⟨h,hh⟩ := lh
  exact ⟨.mk w e g h, (tendsto_pi_nhds.mpr hw).prodMk_nhds
    (he.prodMk_nhds (hg.prodMk_nhds hh))⟩

omit [FiniteDimensional ℝ V] in
lemma Legal.r_add_smul (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    {a : ℝ} (al : 0 ≤ a) (au : a < 1) :
    s.r (x + a • y) ≤ s.r x/(1-a) + a * s.r y := by
  have ht := h.convex (c.smul (inv_nonneg.mpr (sub_nonneg.mpr au.le)) hx)
    hy (sub_nonneg.mpr au.le) al (sub_add_cancel ..)
  rw [smul_inv_smul₀ (by linarith), h.r_smul hx (by exact inv_nonneg.mpr (by linarith))] at ht
  have hne : 1-a ≠ 0 := by linarith
  rwa [show (1-a)*((1-a)⁻¹^2*s.r x)=s.r x/(1-a) by field_simp] at ht

omit [FiniteDimensional ℝ V] in
lemma Legal.r_compare (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    {z : V} (hz : z ∈ K) {a : ℝ} (al : 0 ≤ a) (au : a < 1) (hl : y + a • z - x ∈ K) :
    s.r x ≤ s.r y/(1-a) + a*s.r z - 2*s.b x (y+a • z-x) := by
  have ht := h.euler hx hl
  rw [add_sub_cancel _ _] at ht
  linarith [h.r_add_smul c hy hz al au]

lemma state_r_limit (c : Cone K) {l : Filter I} {f : I → State V}
    (hf : ∀ᶠ i in l, Legal K (f i)) (hs : Tendsto f l (𝓝 s))
    {X : I → V} (hx : Tendsto X l (𝓝 x)) (xi : x ∈ K) (xi' : ∀ᶠ i in l, X i ∈ K) :
    Tendsto (fun i => (f i).r (X i)) l (𝓝 (s.r x)) := by
  obtain ⟨z,hz⟩ := c.thick
  have hr y : Tendsto (fun i => (f i).r y) l (𝓝 (s.r y)) :=
    ((State.r_cont y).tendsto _).comp hs
  have hb : Tendsto (fun i => (f i).b) l (𝓝 s.b) := (State.b_cont.tendsto _).comp hs
  rw [tendsto_order]
  constructor
  · intro d hd
    have he : ∀ᶠ a in 𝓝[>] (0:ℝ),
        d/(1-a) + a*s.r z - 2*(a*s.b x z) < s.r x := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      have hc : ContinuousAt (fun a => d/(1-a) + a*s.r z - 2*(a*s.b x z)) 0 := by
        fun_prop (disch := norm_num)
      exact hc.eventually (gt_mem_nhds (by simpa))
    obtain ⟨a,⟨al,au⟩,hd'⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and he).exists
    have hk : Tendsto (fun i => X i + a • z - x) l (𝓝 (a • z)) := by
      simpa using (hx.add_const (a • z)).sub_const x
    rw [← s.b.smul2] at hd'
    have he' := ((((hr z).const_mul a).const_add (d/(1-a))).sub
      ((Form.tendsto hb tendsto_const_nhds hk).const_mul 2)).eventually_lt (hr x) hd'
    filter_upwards [hf,xi',hk.eventually (mem_interior_iff_mem_nhds.mp (c.smul_int al hz)),he']
      with i fi xit hki hi
    have ht := fi.r_compare c xi xit (interior_subset hz) al.le au hki
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr au)).mp (by linarith)
  · intro d hd
    have he : ∀ᶠ a in 𝓝[>] (0:ℝ),
        s.r x/(1-a) + a*s.r z - 2*(a*s.b x z) < d := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      have hc : ContinuousAt (fun a => s.r x/(1-a) + a*s.r z - 2*(a*s.b x z)) 0 := by
        fun_prop (disch := norm_num)
      exact hc.eventually (gt_mem_nhds (by simpa))
    obtain ⟨a,⟨al,au⟩,hd'⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and he).exists
    have hk : Tendsto (fun i => x + a • z - X i) l (𝓝 (a • z)) := by
      simpa using hx.const_sub (x + a • z)
    rw [← s.b.smul2] at hd'
    have he' := ((((hr x).div_const (1-a)).add ((hr z).const_mul a)).sub
      ((Form.tendsto hb hx hk).const_mul 2)).eventually_lt_const hd'
    filter_upwards [hf,xi',hk.eventually (mem_interior_iff_mem_nhds.mp (c.smul_int al hz)),he']
      with i fi xit hki hi
    exact lt_of_le_of_lt (fi.r_compare c xit xi (interior_subset hz) al.le au hki) hi

lemma state_w_limit (c : Cone K) {l : Filter I} {f : I → State V}
    (hf : ∀ᶠ i in l, Legal K (f i)) (hs : Tendsto f l (𝓝 s))
    {X : I → V} (hx : Tendsto X l (𝓝 x)) (xi : x ∈ K) (xi' : ∀ᶠ i in l, X i ∈ K) :
    Tendsto (fun i => (f i).w (X i)) l (𝓝 (s.w x)) := by
  simpa [State.r] using (state_r_limit c hf hs hx xi xi').add
    (Form.tendsto ((State.g_cont.tendsto _).comp hs) hx hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
