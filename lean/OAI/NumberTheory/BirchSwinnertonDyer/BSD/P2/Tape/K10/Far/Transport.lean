module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Repeat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C}

variable [Shifts A] [H.Good A]

namespace Game

lemma smooth [Bundle X] (g : Game X) :
    {w | ¬ DifferentiableAt ℝ (g.value ⊤) w}.Countable := by
  let r w := size (g.great ⊤ w)
  have m : Monotone r := fun _ _ h => size_mono (g.great_mono ⊤ h)
  have support w u : g.value ⊤ w + (u-w) * r w ≤ g.value ⊤ u := by
    rw [← (g.wins_great ⊤ w).eq]
    unfold r
    rw [← score_add, add_sub_cancel]
    exact g.score_le (g.wins_great ⊤ w).toAllows _
  apply m.countable_not_continuousAt.mono
  intro w bad c
  apply bad
  suffices HasDerivAt (g.value ⊤) (r w) w from this.differentiableAt
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr (fun ε he => ?_))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp c _ he)] with u (ne : u ≠ w) h
  rw [slope_def_field, Real.dist_eq, div_sub' (sub_ne_zero.mpr ne), abs_div,
    abs_of_nonneg (by linarith only [support w u] : 0 ≤ g.value ⊤ u - _ - _),
    div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
  rw [Real.dist_eq] at h
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h
    (abs_pos.mpr (sub_ne_zero.mpr ne)))
  rw [← abs_mul]
  refine le_trans ?_ (le_abs_self _)
  linarith only [support u w]

lemma secant {c : ℝ → ℝ} {w r} (diff : HasDerivAt c r w) {ε} (he : 0 < ε) :
    ∃ h δ : ℝ, 0 < δ ∧
      ∀ {Y : A.C} [Bundle Y] (g : Game Y) (v m : ℝ), 0 < m →
        (∀ s ∈ ({h,-h} : Set ℝ), g.value ⊤ (v+s) ≤ m * (c (w+s) + δ)) →
        ∀ x y, Rational x → Rational y →
          m * (c w - δ) ≤ g.score v x → m * (c w - δ) ≤ g.score v y →
          |size x - m*r| < m*ε ∧ dist x y < m*ε := by
  have e : 0 < ε/8 := by positivity
  have a := diff.tendsto_slope_zero_right
  have b := diff.tendsto_slope_zero_left.comp
    (show Tendsto Neg.neg (𝓝[>] 0) (𝓝[<] (0:ℝ)) by simpa using tendsto_neg_nhdsGT (a := (0:ℝ)))
  obtain ⟨h,hh,p,q⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_lt_const (lt_add_of_pos_right _ e)).and
      (b.eventually_const_lt (sub_lt_self _ e)))).exists
  change 0 < h at hh
  simp only [Function.comp_apply,smul_eq_mul, inv_neg] at p q
  field_simp at p q
  refine ⟨h,_,mul_pos hh e,fun g v m hm up x y hx hy sx sy => ?_⟩
  have s := up h (by simp)
  have t := up (-h) (by simp)
  have P := mul_lt_mul_of_pos_left p hm
  have Q := mul_lt_mul_of_pos_left q hm
  have nn := mul_pos hm (mul_pos hh he)
  constructor
  · have u := g.score_le (Arena.allows_top hx) (v+h)
    have l := g.score_le (Arena.allows_top hx) (v+ -h)
    rw [score_add] at u l
    rw [abs_lt]
    constructor
    · rw [← mul_lt_mul_iff_right₀ hh]
      linarith only [nn,l,t,sx,Q]
    · rw [← mul_lt_mul_iff_right₀ hh]
      linarith only [nn,u,s,sx,P]
  · have d := g.dist_le (Arena.allows_top hx) (Arena.allows_top hy) v h
    rw [sub_eq_add_neg v] at d
    rw [← mul_lt_mul_iff_right₀ hh]
    linarith only [nn,d,s,t,sx,sy,P,Q]

/-- Fixed game: near winner. -/
lemma Wins.near [Bundle X] {g : Game X} {w r x} (hx : g.Wins ⊤ w x)
    (diff : HasDerivAt (g.value ⊤) r w) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ y, Rational y → g.value ⊤ w - δ ≤ g.score w y →
      |size x - r| < ε ∧ dist x y < ε := by
  obtain ⟨_,δ,pos,k⟩ := secant (A := A) diff he
  refine ⟨δ,pos,fun y hy sy => ?_⟩
  simpa only [one_mul] using k g w 1 one_pos (fun _ _ => by simp [pos.le]) x y hx.rat hy
    (by rw [hx.eq]; simp [pos.le]) (by rwa [one_mul])

lemma Wins.unique [Bundle X] {g : Game X} {w r x y} (hx : g.Wins ⊤ w x)
    (diff : HasDerivAt (g.value ⊤) r w) (hy : g.Wins ⊤ w y) :
    size x = r ∧ x = y := by
  have e : max |size x - r| (dist x y) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨_,p,k⟩ := hx.near diff he
    rw [zero_add]
    exact (max_lt_iff.mpr (k y hy.rat (by rw [hy.eq]; exact sub_le_self _ p.le))).le
  simpa [sub_eq_zero] using e

end Game

lemma low_rate (z : TimeAxis) :
    Tendsto (fun n => (z * low n).R) atTop (𝓝 0) := by
  simpa [TimeType.R, Real.exp_add] using tendsto_low.const_mul z.R

variable [Neutral X]

namespace Demand

variable (d : Demand X) {w : ℝ}

open scoped NNReal

private lemma variation (f : Target X) {z x}
    (diff : DifferentiableAt ℝ ((d.bid z).value ⊤) w)
    (hx : (d.bid z).Wins ⊤ w x) :
    Tendsto (fun b : ℝ≥0 => ((d.bid z).value ⊤ w -
      ((d.add f b).bid z).value ⊤ w) / b)
      (𝓝[>] 0) (𝓝 (dirDist x (f.f z))) := by
  let e b := (d.add f b).bid z
  let y b := (e b).great ⊤ w
  have hy b : (e b).Wins ⊤ w (y b) := (e b).wins_great ..
  have pc b v : (e b).score w v = (d.bid z).score w v - b * dirDist v (f.f z) :=
    charge_score z (d.atZ z) (f.f z, b) w v
  have hi b : (d.bid z).value ⊤ w - (e b).value ⊤ w ≤ b * dirDist x (f.f z) := by
    have h := (e b).score_le hx.toAllows w
    rw [pc,hx.eq] at h
    exact sub_le_comm.mp h
  have lim : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have t : Tendsto (fun b : ℝ≥0 => b * dirDist x (f.f z)) (𝓝[>] 0) (𝓝 0) := by
      rw [← zero_mul (dirDist x (f.f z))]
      exact (NNReal.continuous_coe.continuousWithinAt).mul_const _
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ,pos,k⟩ := hx.near diff.hasDerivAt he
    filter_upwards [t.eventually (ge_mem_nhds pos)] with b small
    rw [dist_comm]
    refine (k _ (hy b).rat ?_).2
    refine (sub_le_comm.mp ((hi b).trans small)).trans ?_
    rw [← (hy b).eq,pc]
    exact sub_le_self _ (mul_nonneg b.2 (dirDist_nonneg ..))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_dirDist.tendsto (x,f.f z)).comp (lim.prodMk_nhds tendsto_const_nhds))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b (pos : 0 < b)
    rw [le_div_iff₀ (show 0 < (b:ℝ) from pos), ← (hy b).eq,pc]
    rw [Function.comp_apply]
    linarith only [(d.bid z).score_le (hy b).toAllows w]
  · filter_upwards [self_mem_nhdsWithin] with b (pos : 0 < b)
    rw [div_le_iff₀ (show 0 < (b:ℝ) from pos), mul_comm]
    exact hi b

variable (T : Tape A) [T.Good]
include T

lemma separation (f : Target X) {z u x y}
    (sw : DifferentiableAt ℝ ((d.bid 1).value ⊤) w)
    (hx : (d.bid z).Wins ⊤ w x) (hy : (d.bid u).Wins ⊤ w y) :
    dirDist x (f.f z) = dirDist y (f.f u) := by
  apply tendsto_nhds_unique (variation d f (by rwa [d.same T z 1]) hx)
  simp_rw [same T _ z u]
  exact variation d f (by rwa [d.same T u 1]) hy

variable (x : TimeAxis → Cut X) (hx : ∀ z, (d.bid z).Wins ⊤ w (x z))
  (sw : DifferentiableAt ℝ ((d.bid 1).value ⊤) w)
include hx sw

private lemma rank (z) : size (x z) = size (x 1) := by
  have der := sw.hasDerivAt
  let r := deriv ((d.bid 1).value ⊤) w
  change HasDerivAt _ r w at der
  rw [((hx 1).unique der (hx 1)).1]
  rw [d.same T 1 z] at der
  exact ((hx z).unique der (hx z)).1

/-- Separation against orbits on a product by a neutral spectator,
since cylinder bids have value and score scaled by spectator mass. -/
private lemma cyl (Y : A.C) [Neutral Y] {f} (hf : Act f) (z) :
    dirDist (cylR Y (x z)) (f z) = dirDist (cylR Y (x 1)) (f 1) := by
  let e : Demand (Y ⊗ X) := Tilt.via d
    (fun t => ⟨fun u => cylR Y (t.f u), Act.top.tensor t.act⟩)
  have shape u : e.atZ u = (d.atZ u).via (cylR Y) := by simp [atZ,e,Tilt.via,Function.comp_def]
  have value u : (e.bid u).value ⊤ = fun a => mass Y * (d.bid u).value ⊤ a := by
    funext a
    rw [bid,bid,shape,value_cyl]
  have winner u : (e.bid u).Wins ⊤ w (cylR Y (x u)) := by
    refine ⟨Arena.allows_top ((rational_top Y).tensor (hx u).rat),?_⟩
    simp only [value]
    rw [← (hx u).eq,bid,bid,shape,score_cyl _ _ _ (hx u).rat]
  exact e.separation T ⟨_,hf⟩ (by rw [value]; exact sw.const_mul _)
    (winner z) (winner 1)

private lemma unvarying (Y : A.C) [Neutral Y] {k f} (hk : Act k)
    (hf : Act f) (inc : ∀ u, cylL (k u) X ≤ f u) (z) :
    dist (box (k z : Cut Y) (x z)) (f z) = dist (box (k 1) (x 1)) (f 1) := by
  have formula u :
      dist (box (k u) (x u)) (f u) =
        2 * dirDist (cylR Y (x u)) (f u) + size (f u) - size (box (k u) (x u)) := by
    let a := box (k u) (x u)
    have e : a ⊔ f u = cylR Y (x u) ⊔ f u := by
      change cylL _ _ ⊔ cylR _ _ ⊔ _ = _
      rw [sup_comm (cylL ..), sup_assoc, sup_eq_right.mpr (inc u)]
    change dist a _ = _ - size a
    rw [LengthLattice.dist_eq, dirDist_eq_size_sup_sub, ← e]
    linarith only [size_inf_add_size_sup a (f u)]
  rw [formula,formula,d.cyl T x hx sw Y hf z,hf.rank z,
    box_size,box_size,hk.rank z,d.rank T x hx sw z]

omit T sw in
private lemma cheap_winner (hw : 0 < w) (u) : Cheap (lo x u) := by
  have b z : -(w * mass X) * z.R ≤ cutDeg (x z) := by
    have k := (d.bid z).score_le (Arena.allows_top (rational_bot _)) w
    rw [← (hx z).eq,bid,offer_score,offer_score] at k
    simp only [cutDeg_bot,zero_div,size_bot,mul_zero,toll_bot] at k
    rw [← le_div_iff₀ z.R_pos]
    linarith only [k,toll_nonneg (d.atZ z) (x z),
      mul_le_mul_of_nonneg_left (size_cut_le (x z)) hw.le]
  have l := (low_rate u).const_mul (-(w * mass X))
  rw [mul_zero] at l
  exact Free.toCheap ⟨fun _ => (hx _).rat,
    tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun _ => b _) (fun _ => cutDeg_nonpos _)⟩

open Lens in
private lemma unbox (hw : 0 < w) : Act x := by
  refine Act.unwrap (d.cheap_winner x hx hw) (fun ε he => ?_)
  obtain ⟨_,δ,pos,k⟩ := Game.secant (A := A) sw.hasDerivAt (half_pos he)
  let η := min (δ/4) (ε/2)
  have hη : 0 < η := by unfold η; positivity
  have small : η ≤ δ/4 := min_le_left ..
  obtain ⟨ts,err,lsc,eq⟩ := d.repeats hη
  have l := (error_lower ts).trans err
  have v : mass X * √(variance ts) ≤ η :=
    (le_add_of_nonneg_left (loss_nn ts)).trans err

  have := deep_ne T 1 hw
  obtain ⟨q,f,U,Y,sol,rat,dy,val,mx,cyl⟩ :=
    (upper T w 1 ts lsc (hx 1).rat hη).exists
  have low := sol.lower 1
  rw [value_congr 1 (eq 1), ← bid] at low mx
  rw [score_congr 1 (eq 1), ← bid,(hx 1).eq] at cyl

  have eqI : dist (cylR _ (x 1)) (q.proj Y) < q.m * (ε / 2) := by
    refine (k f 0 _ q.pos (fun s _ => ?_) _ _
      ((rational_top _).tensor (hx 1).rat) (rat.push _) ?_ ?_).2
    · rw [zero_add,mul_add]
      exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (mx s))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [small,v,hη]) q.pos.le))
    · rw [← cylR]
      linarith only [(abs_le.mp cyl).1, mul_le_mul_of_nonneg_left
        (show η ≤ δ by linarith only [small,hη]) q.pos.le]
    · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [small,hη,l,low]) q.pos.le) val

  have hk := Act.kernel T w q.lsc.nonneg
  obtain ⟨g,hg,hg1,_⟩ := sol.orbit
  have hu := (hk.tensor Act.top).sup hg
  have r : q.p.right 1 = q.p := by ext; simp
  refine ⟨T.obj w,inferInstance,_,q.m,_,hk,q.pos,(fun z => ?_),hu,fun z => ?_⟩
  · rw [hk.rank z,r]; exact q.codim
  · rw [d.unvarying T x hx sw _ hk hu (fun _ => le_sup_left) z,hg1,r]
    have close := dist_sup_le_add (q.shield X) (q.shield X) Y U
    rw [dist_self,zero_add,dist_comm Y] at close
    refine (dist_triangle ..).trans ((add_le_add
      ((q.dist_box ..).trans eqI.le) (close.trans (dy.trans
        (mul_le_mul_of_nonneg_left (show η ≤ ε/2 from min_le_right ..) q.pos.le)))).trans_eq ?_)
    ring

end Demand

private lemma both {P : ℝ → Prop} (h : {x | ¬P x}.Countable) (w : ℝ) :
    (∃ᶠ x in 𝓝[>] w, P x) ∧ ∃ᶠ x in 𝓝[<] w, P x := by
  have bad {a b : ℝ} (lt : a < b) (s : Set.Ioo a b ⊆ {x | ¬P x}) : False := by
    have m := (h.mono s).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at m
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne' m
  constructor
  · intro k; obtain ⟨_,lt,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp k
    exact bad lt s
  · intro k; obtain ⟨_,lt,s⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp k
    exact bad lt s

structure Transport (d : Demand X) (a : TimeAxis → Arena X) : Prop where
  eq z : (d.bid z).value (a z) = (d.bid 1).value (a 1)
  great w : Act (fun z => (d.bid z).great (a z) w)
  least w : Act (fun z => (d.bid z).least (a z) w)

namespace Transport

open Arena

/-- Recover both extremal optimizers by one-sided limits. -/
private lemma recover {d : Demand X} {a}
    (he : ∀ z, (d.bid z).value (a z) = (d.bid 1).value (a 1))
    {P : ℝ → Prop} (c : {w | ¬ P w}.Countable)
    (h : ∀ w, P w → ∃ f, Act f ∧ ∀ z, (d.bid z).Wins (a z) w (f z)) :
    Transport d a := by
  have s w : ∃ f, (P w → Act f) ∧ ∀ z, (d.bid z).Wins (a z) w (f z) := by
    by_cases p : P w
    · simpa [p] using h w p
    · exact ⟨_,fun e => (p e).elim, fun z => Game.wins_great ..⟩
  choose f hf win using s
  exact ⟨he,fun w => Act.closed.mem_of_frequently_of_tendsto ((both c w).1.mono hf)
    (tendsto_pi_nhds.mpr fun z => Game.tendsto_great _ (fun v => win v z) _),
    fun w => Act.closed.mem_of_frequently_of_tendsto ((both c w).2.mono hf)
    (tendsto_pi_nhds.mpr fun z => Game.tendsto_least _ (fun v => win v z) _)⟩

variable (T : Tape A) [T.Good] (d : Demand X)
include T

lemma unconstrained : Transport d (fun _ => ⊤) := by
  refine recover (fun z => d.same T z 1) ((d.bid 1).smooth) fun w sw => ?_
  rcases le_or_gt w 0 with hw|hw
  · refine ⟨_,Act.bot, fun z => ⟨allows_top (rational_bot _), ?_⟩⟩
    exact Eq.trans (by simp [Demand.bid,offer_score])
      (value_zero z (d.atZ z) ⊤ hw).symm
  · have win z := (d.bid z).wins_great ⊤ w
    exact ⟨_,d.unbox T _ win sw hw,win⟩

private lemma capped (f : Target X) : Transport d (fun z => cap (f.f z)) := by
  let e := d.add f
  have force z w :
      Tendsto (fun u => ((e u).bid z).value ⊤ w) atTop
        (𝓝 ((d.bid z).value (cap (f.f z)) w)) ∧
        Tendsto (fun u => ((e u).bid z).great ⊤ w) atTop
          (𝓝 ((d.bid z).great (cap (f.f z)) w)) :=
    force_cap z (d.atZ z) w (f.f z)
  refine recover (fun z => ?_) (P := fun _ => True) (by simp) fun w _ => ?_
  · exact funext fun w => tendsto_nhds_unique
      ((force z w).1.congr (fun u => congrFun ((unconstrained T (e u)).eq z) w))
      (force 1 w).1
  · exact ⟨_, Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (fun z => (force z w).2))
      (.of_forall fun u => (unconstrained T (e u)).great w), fun z => Game.wins_great ..⟩

lemma interval (a : TimeAxis → Arena X) (lo : Act fun z => (a z).lo)
    (hi : Act fun z => (a z).hi) : Transport d a := by
  let e := d.add ⟨_,lo⟩
  let b z := cap (a z).hi
  have t u : Transport (e u) b := capped T _ ⟨_,hi⟩
  have force z w :
      Tendsto (fun u => ((e u).bid z).value (b z) (w+u) - u * size (a z).lo)
        atTop (𝓝 ((d.bid z).value (a z) w)) ∧
        Tendsto (fun u => ((e u).bid z).least (b z) (w+u)) atTop
          (𝓝 ((d.bid z).least (a z) w)) :=
    force_lo z (d.atZ z) w (a z)
  refine recover (fun z => ?_) (P := fun _ => True) (by simp) fun w _ => ?_
  · have sz : size (a z).lo = size (a 1).lo := lo.rank z
    exact funext fun w => tendsto_nhds_unique
      ((force z w).1.congr (fun u => by rw [(t u).eq z, sz]))
      (force 1 w).1
  · exact ⟨_, Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (fun z => (force z w).2))
      (.of_forall fun u => (t u).least _), fun z => Game.wins_least ..⟩

end Transport

namespace Act

variable (T : Tape A) [T.Good]
include T

lemma optimize (a : TimeAxis → Arena X) (lo : Act fun z => (a z).lo)
    (hi : Act fun z => (a z).hi) (r : ℝ) :
    (∀ z, betweenH (a z).lo (a z).hi (z.R * r) =
      z.R * betweenH (a 1).lo (a 1).hi r) ∧
    Act (fun z => betweenGE (a z).lo (a z).hi (z.R * r)) ∧
    Act (fun z => betweenGT (a z).lo (a z).hi (z.R * r)) := by
  have tr := Transport.interval T Demand.empty a lo hi
  simp_rw [← plain_great, ← plain_least]
  refine ⟨fun z => ?_,tr.great _,tr.least _⟩
  have e : (offer 1 []).value (a 1) r = betweenH (a 1).lo (a 1).hi r := by
    simpa [TimeType.R] using plain_value 1 (a 1) r
  rw [← plain_value, ← e, mul_comm z.R]
  exact congrArg (· * z.R) (congrFun (tr.eq z) r)

end Act

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
