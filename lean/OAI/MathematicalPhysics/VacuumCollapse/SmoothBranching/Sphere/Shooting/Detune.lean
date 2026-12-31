module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Cooperation

/-!
# Positive critical amplitude; detuning by the minimum

V C5 to SB Xb1. With t fixed, a positive secondary amplitude
leading to a critical shot separates simple shots from stops. Such
an amplitude exists for t sufficiently along the track. Use
cooperativity and the implicit function theorem to detune by the
depth of the minimum valley.

Also here: geometry and widths for a whole detuned family,
including the smooth choice of detuning radius and collar width.
Explicit chart matching and creation of the final shot comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

/-! ## Helpers -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

-- Select the nearest root to an anchor (only used near a simple root).

def nearRoot (f : X × ℝ → ℝ) (a : X → ℝ) (p : X) : ℝ :=
  Classical.epsilon fun x => f (p,x) = 0 ∧ ∀ y, f (p,y) = 0 → |x-a p| ≤ |y-a p|

lemma nearRoot_spec {f : X × ℝ → ℝ} {a : X → ℝ} {p : X} {n : ℕ} (hn : 0 < n)
    {x v : ℝ} (ha : ContinuousAt a p) (he : a p = x)
    (hf : ContDiffAt ℝ n f (p,x)) (hz : f (p,x) = 0)
    (hd : HasDerivAt (fun y => f (p,y)) v x) (hv : v ≠ 0) :
    nearRoot f a p = x ∧ ContDiffAt ℝ n (nearRoot f a) p ∧
      ∀ᶠ u in 𝓝 p, f (u, nearRoot f a u) = 0 := by
  obtain ⟨g,hg,cg,z,eq⟩ := implicit_scalar hn hf hd hv
  rw [hz] at z eq
  suffices e : nearRoot f a =ᶠ[𝓝 p] g from
    ⟨e.self_of_nhds.trans hg,cg.congr_of_eventuallyEq e,
      (z.and e).mono fun u h => h.2.symm ▸ h.1⟩

  have t : Tendsto (fun r : X × ℝ => (r.1,a r.1+r.2)) (𝓝 (p,0)) (𝓝 (p,x)) :=
    continuousAt_fst.prodMk_nhds (show Tendsto (fun r : X × ℝ => a r.1+r.2) _ _ from
      (add_zero (a p) |>.trans he) ▸ (ha.comp continuousAt_fst).tendsto.add continuousAt_snd)
  obtain ⟨d,pos,h⟩ := local_small (P := fun u w => f (u,a u+w) = 0 → g u = a u+w)
    ((t.eventually eq).mono fun _ i => i.mp)
  filter_upwards [h,z, (cg.continuousAt.sub ha).abs.eventually
    (gt_mem_nhds (show |g p - a p| < d by rw [hg,he,sub_self,abs_zero]; exact pos))]
    with u k zero small
  change |g u - a u| < d at small
  have uniq (y : ℝ) (hy : f (u,y) = 0) (hl : |y-a u| ≤ |g u-a u|) : y = g u := by
    have j := k (y-a u) (hl.trans small.le)
    rw [add_sub_cancel] at j
    exact (j hy).symm
  have spec := Classical.epsilon_spec (p := fun x =>
      f (u,x) = 0 ∧ ∀ y, f (u,y) = 0 → |x-a u| ≤ |y-a u|)
    ⟨g u,zero,fun y hy => le_of_not_gt fun hl => hl.ne (by rw [uniq y hy hl.le])⟩
  exact uniq _ spec.1 (spec.2 _ zero)

end

namespace Track
open scoped RealArith

variable {T : Track} {p : Plane} {x y : ℝ}

/-- Where the returning chart can be used for a (positive-geometry) shot. -/
structure GoodE (T : Track) (p : Plane) (x : ℝ) : Prop where
  here : T.HereE p x
  l : 0 < T.lE p x
  z : -1 < T.Z p x
  q : -1 < T.Q p x

lemma GoodE.positive (h : T.GoodE p x) : (T.echo p x).o.Positive := by
  refine ⟨h.l, ?_⟩
  rw [Point.p, ← h.here.q_eq]
  change 0 < 1 - _ * T.lE p x
  rarith [h.here.z_l,h.z]

lemma GoodE.ev (h : T.GoodE p x) : ∀ᶠ r in 𝓝 (p,x), T.GoodE r.1 r.2 := by
  filter_upwards [h.here.ev,h.here.l_cont.eventually (lt_mem_nhds h.l),
    h.here.cz.eventually (lt_mem_nhds h.z),h.here.cq.eventually (lt_mem_nhds h.q)] with _ a b c d
  exact ⟨a,b,c,d⟩

lemma Free.goodE (h : T.Free p x) : T.GoodE p x :=
  ⟨h.e,h.l_pos,h.box.z_lower, by rarith [h.q]⟩

lemma last_good (T : Track) (p : Plane) : T.GoodE p (T.last p) := by
  refine ⟨T.hit p, by rarith [T.floor_impact p,rim.pos (T.valid p).zone],
    ?_, by rarith [T.impact_nn p]⟩
  rcases T.split p with s|r
  · exact s.box.z_lower
  · rarith [r.z]

/-! ## The convex region -/

structure Bowl (T : Track) (p : Plane) (x : ℝ) : Prop extends T.GoodE p x where
  high : State.High T.n (Function.uncurry T.echo) (p,x)
  right : 0 < T.Z p x
  curvature : -(T.phase p x).dk ∈ Ioo 0.49 0.51
  jerk : |T.jerk p x| < 1000

lemma Critical.bowl (h : T.Critical p) : T.Bowl p (T.last p) :=
  ⟨T.last_good p,h.high, by rarith [h.root.z],
   (T.hit p).curvature h.1 h.2, (T.hit p).jerk_bound h.high h.1 h.2⟩

namespace Bowl

lemma ev (h : T.Bowl p x) : ∀ᶠ r in 𝓝 (p,x), T.Bowl r.1 r.2 := by
  filter_upwards [h.toGoodE.ev,h.high.eventually,h.here.cz.eventually (lt_mem_nhds h.right),
    (h.here.dk_cd h.high).continuousAt.neg.eventually (isOpen_Ioo.mem_nhds h.curvature),
    (h.here.jerk_cont h.high).abs.eventually (gt_mem_nhds h.jerk)]
    with _ a b c d e using ⟨a,b,c,d,e⟩

lemma dk (h : T.Bowl p x) : (T.phase p x).dk < -(2/5) := by
  have i := h.curvature.1; norm_num at i; rarith [i]

lemma drop (hl : x ≤ y) (h : ∀ z ∈ Icc x y, T.Bowl p z) :
    T.K p y ≤ T.K p x - 2/5*(y-x) := by
  have := upper_slope (T.K p) (-(2/5)) hl
    (fun z hz => ⟨_,(h z hz).here.dk,(h z hz).dk.le⟩)
  rarith [this]

lemma support (h : ∀ z ∈ uIcc x y, T.Bowl p z) :
    T.Q p x - T.K p x * (y-x) + (y-x)^2/5 ≤ T.Q p y := by
  let f (z) := T.Q p z - T.K p z*(y-z) + (y-z)^2/5
  have d (z) (hz : z ∈ uIcc x y) :
      HasDerivAt f ((-(T.phase p z).dk - 2/5)*(y-z)) z := by
    have e := (h z hz).here
    have l := (hasDerivAt_id' z).const_sub y
    exact ((e.dq.sub (e.dk.mul l)).add ((l.pow 2).div_const 5)).congr_deriv
      (by norm_num; rarith)
  rcases le_total x y with hl|hl
  · rw [uIcc_of_le hl] at h d
    have := lower_slope f 0 hl
      (fun z hz => ⟨_,d z hz,by rarith [(h z hz).dk*hz.2]⟩)
    unfold f at this
    rarith [this]
  · rw [uIcc_of_ge hl] at h d
    have := upper_slope f 0 hl
      (fun z hz => ⟨_,d z hz,by rarith [(h z hz).dk*hz.1]⟩)
    unfold f at this
    rarith [this]

end Bowl

/-! ## Center and depth -/

def center (T : Track) := nearRoot (Function.uncurry T.K) T.last

def depth (T : Track) (p : Plane) := T.Q p (T.center p)

open Classical in
def height (T : Track) (p : Plane) :=
  if T.Root p then T.center p - T.last p else 0

lemma Root.height (h : T.Root p) : T.height p = T.center p - T.last p := ite_eq_left h

lemma Stopped.height (h : T.Stopped p) : T.height p = 0 := ite_eq_right fun r => r.not_stop h

structure Valley (T : Track) (p : Plane) : Prop where
  bowl : ∀ z ∈ uIcc (T.last p) (T.center p), T.Bowl p z
  zero : T.K p (T.center p) = 0
  close : |T.center p - T.last p| < 1
  cd : ContDiffAt ℝ T.n T.center p

namespace Critical

variable (h : T.Critical p)
include h

lemma info :
    T.center p = T.last p ∧ ContDiffAt ℝ T.n T.center p ∧
    ∀ᶠ u in 𝓝 p, T.K u (T.center u) = 0 :=
  nearRoot_spec (f := Function.uncurry T.K) (by have := T.order; omega)
    (T.last_cont p) rfl (Face.k_cd.comp _ h.nice.cd) h.k
    (T.hit p).dk (by rarith [h.bowl.dk])

lemma center : T.center p = T.last p := h.info.1

lemma depth : T.depth p = 0 := by rw [Track.depth,h.center]; exact h.1

lemma height : T.height p = 0 := by rw [h.root.height,h.center,sub_self]

lemma ev_valley : ∀ᶠ u in 𝓝 p, T.Valley u := by
  have c := h.info.2.1
  have b := ev_seg (P := T.Bowl) (T.last_cont p) c.continuousAt (by
    rw [h.center, uIcc_self]
    rintro z (rfl : z = T.last p)
    exact h.bowl.ev)
  have e : ∀ᶠ u in 𝓝 p, |T.center u - T.last u| < 1 :=
    (c.continuousAt.sub (T.last_cont p)).abs.eventually
      (gt_mem_nhds (show |T.center p - T.last p| < 1 by simp [h.center]))
  filter_upwards [b,h.info.2.2,e,c.eventually (by simp)] with u g i a d using ⟨g,i,a,d⟩

lemma valley : T.Valley p := h.ev_valley.self_of_nhds

end Critical

namespace Valley

lemma at_center (h : T.Valley p) : T.Bowl p (T.center p) := h.bowl _ right_mem_uIcc

lemma depth_cd (h : T.Valley p) : ContDiffAt ℝ T.n T.depth p :=
  Face.q_cd.comp p ((h.at_center.here.phase_cd h.at_center.high).comp p (g := Function.uncurry T.phase)
    (contDiffAt_id.prodMk h.cd))

lemma minimum (h : T.Valley p) (hb : ∀ z ∈ uIcc (T.center p) x, T.Bowl p z) :
    T.depth p + (x - T.center p)^2/5 ≤ T.Q p x := by
  simpa [depth,h.zero] using Bowl.support hb

lemma positive (h : T.Valley p) (s : T.Stopped p) : 0 < T.depth p := by
  have l := (h.bowl _ left_mem_uIcc).right
  have vel := s.velocity l.le
  have mv : |T.K p (T.last p) * (T.center p - T.last p)| < T.Q p (T.last p) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right vel (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left h.close s).trans_eq (mul_one _))
  unfold depth
  rarith [Bowl.support h.bowl,(abs_lt.mp mv).2,sq_nonneg (T.center p - T.last p)]

lemma split_high (h : T.Valley p) (s : T.Simple p) : T.last p < T.center p := by
  by_contra! hn
  have := Bowl.drop hn (by simpa [uIcc_of_ge hn] using h.bowl)
  rarith [this,s.k.1,h.zero,hn]

lemma negative (h : T.Valley p) (s : T.Simple p) : T.depth p < 0 := by
  have := h.minimum (x := T.last p) (by rw [uIcc_comm]; exact h.bowl)
  rw [show T.Q p (T.last p) = 0 from s.1] at this
  rarith [this,h.split_high s*h.split_high s]

lemma stop (h : T.Valley p) (hv : 0 < T.depth p) : T.Stopped p := by
  rcases T.split p with g|g
  · exact g
  rcases g.split with s|c
  · exact False.elim ((h.negative s).not_ge hv.le)
  · exact False.elim (hv.ne' c.depth)

lemma simple (h : T.Valley p) (hv : T.depth p < 0) : T.Simple p := by
  rcases T.split p with g|g
  · exact False.elim (hv.not_ge (h.positive g).le)
  rcases g.split with s|c
  · exact s
  · exact False.elim (hv.ne c.depth)

lemma height_zero (h : T.Valley p) (hv : 0 ≤ T.depth p) : T.height p = 0 := by
  rcases T.split p with g|g
  · exact g.height
  rcases g.split with s|c
  · exact False.elim ((h.negative s).not_ge hv)
  · exact c.height

lemma height_split (h : T.Valley p) (s : T.Simple p) : 0 < T.height p := by
  rw [s.root.height]; exact sub_pos.mpr (h.split_high s)

lemma height_nn (h : T.Valley p) : 0 ≤ T.height p := by
  rcases lt_or_ge (T.depth p) 0 with n|n
  · exact (h.height_split (h.simple n)).le
  · exact (h.height_zero n).ge

lemma height_cont (h : T.Valley p) : ContinuousAt T.height p := by
  have d := h.cd.continuousAt.sub (T.last_cont p)
  rcases T.split p with g|g
  · exact continuousAt_const.congr (g.ev.mono fun _ a => a.height.symm)
  rcases g.split with s|c
  · exact d.congr (s.ev.mono fun _ a => a.root.height.symm)
  · rw [ContinuousAt,c.height]
    have l : Tendsto (fun u => |T.center u - T.last u|) (𝓝 p) (𝓝 0) := by
      simpa [c.center] using d.abs.tendsto
    refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) l
    rcases T.split u with a|a
    · rw [a.height,norm_zero]; exact abs_nonneg _
    · rw [a.height,Real.norm_eq_abs]

end Valley

/-! ## Threshold at fixed t -/

variable {t η : ℝ}

namespace Critical

lemma active (h : T.Critical p) : volumeFactor p ≠ 0 :=
  fun hs => h.not_simple (T.empty_simple hs)

lemma derivative (h : T.Critical (t,η)) (hp : 0 < η) :
    ∃ v, HasDerivAt (fun b => T.depth (t,b)) v η ∧ 0 < v := by
  have pair := (hasDerivAt_const η t).prodMk (hasDerivAt_id' η)
  obtain ⟨c,dc⟩ : ∃ c, HasDerivAt (fun b => T.center (t,b)) c η :=
    ⟨_, (h.valley.cd.differentiableAt T.n_ne).hasFDerivAt.comp_hasDerivAt η pair⟩
  have d := (h.nice.sQ.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    η (pair.prodMk dc) (by simp [h.center])
  refine ⟨_,d,pos_of_mul_pos_right ?_ hp.le⟩
  rw [← smul_eq_mul, ← map_smul,
    show η • (((0,1),c):Space) = dir (t,η) (η*c) by simp [dir]]
  rw [← D,h.DQ]
  exact h.transverse

lemma right (h : T.Critical (t,η)) (hp : 0 < η) :
    ∀ᶠ b in 𝓝[>] η, T.Stopped (t,b) := by
  obtain ⟨v,d,p⟩ := h.derivative hp
  filter_upwards [((continuousAt_const.prodMk_nhds continuousAt_id).eventually h.ev_valley).filter_mono
    nhdsWithin_le_nhds,rise_right d p] with b w bw
  exact w.stop (h.depth ▸ bw)

lemma left (h : T.Critical (t,η)) (hp : 0 < η) :
    ∀ᶠ b in 𝓝[<] η, T.Simple (t,b) := by
  obtain ⟨v,d,p⟩ := h.derivative hp
  filter_upwards [((continuousAt_const.prodMk_nhds continuousAt_id).eventually h.ev_valley).filter_mono
    nhdsWithin_le_nhds,rise_left d p] with b w bw
  exact w.simple (h.depth ▸ bw)

end Critical

lemma base_simple (T : Track) (t : ℝ) : T.Simple (t,0) := T.empty_simple (volume_zero t)

lemma Stopped.up (h : T.Stopped (t,x)) (hn : 0 ≤ x) (hl : x ≤ y) :
    T.Stopped (t,y) := by
  by_contra hy
  obtain ⟨z,hz,bad,pre⟩ := first_failure (P := fun u => T.Stopped (t,u)) hl h hy
    fun u _ a => ((continuousAt_const.prodMk_nhds continuousAt_id).eventually a.ev).mono
      fun _ b _ => b
  have root := (T.split (t,z)).resolve_left bad
  have ev : ∀ᶠ a in 𝓝[<] z, T.Simple (t,a) := root.split.elim
    (fun s => ((continuousAt_const.prodMk_nhds continuousAt_id).eventually s.ev).filter_mono
      nhdsWithin_le_nhds)
    (fun c => c.left (hn.trans_lt hz.1))
  obtain ⟨u,s,p⟩ := (ev.and (Ico_mem_nhdsLT hz.1)).exists
  exact s.root.not_stop (pre _ p)

lemma Critical.up (h : T.Critical (t,x)) (hn : 0 ≤ x) (hl : x < y) :
    T.Stopped (t,y) := by
  have hp : 0 < x := hn.lt_of_ne (by rintro rfl; exact h.not_simple (T.base_simple t))
  obtain ⟨u,s,p⟩ := ((h.right hp).and (Ioo_mem_nhdsGT hl)).exists
  exact s.up (hn.trans p.1.le) p.2.le

lemma Root.down (h : T.Root (t,y)) (hn : 0 ≤ x) (hl : x < y) :
    T.Simple (t,x) := by
  rcases T.split (t,x) with g|g
  · exact False.elim (h.not_stop (g.up hn hl.le))
  rcases g.split with s|c
  · exact s
  · exact False.elim (h.not_stop (c.up hn hl))

lemma Simple.down (h : T.Simple (t,y)) (hn : 0 ≤ x) (hl : x ≤ y) :
    T.Simple (t,x) :=
  hl.eq_or_lt.elim (fun e => e.symm ▸ h) (h.root.down hn)

lemma Stopped.threshold (h : T.Stopped (t,y)) (hy : 0 ≤ y) :
    ∃ x, 0 < x ∧ T.Critical (t,x) := by
  obtain ⟨x,hx,bad,pre⟩ := first_failure (P := fun u => T.Simple (t,u)) hy
    (T.base_simple t) (fun s => s.root.not_stop h)
    (fun u _ a => ((continuousAt_const.prodMk_nhds continuousAt_id).eventually a.ev).mono
      fun _ b _ => b)
  refine ⟨x,hx.1,?_⟩
  rcases T.split (t,x) with s|r
  · have ev : ∀ᶠ u in 𝓝[<] x, T.Stopped (t,u) :=
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually s.ev).filter_mono nhdsWithin_le_nhds
    obtain ⟨u,g,p⟩ := (ev.and (Ico_mem_nhdsLT hx.1)).exists
    exact False.elim ((pre u p).root.not_stop g)
  · exact r.split.resolve_left bad

def Active (T : Track) (t : ℝ) : Prop := ∃ x, 0 < x ∧ T.Critical (t,x)

def threshold (T : Track) (t : ℝ) := Classical.epsilon fun x => 0 < x ∧ T.Critical (t,x)

lemma late (T : Track) (ht : 2 ≤ t) : T.Active t := by
  obtain ⟨_,hp,s⟩ := T.large_stop ht
  exact s.threshold hp.le

namespace Active

lemma pos (h : T.Active t) : 0 < T.threshold t := (Classical.epsilon_spec h).1

lemma critical (h : T.Active t) : T.Critical (t,T.threshold t) := (Classical.epsilon_spec h).2

lemma ev (h : T.Active t) : ∀ᶠ u in 𝓝 t, T.Active u := by
  obtain ⟨b,hb⟩ := exists_gt (T.threshold t)
  have s := h.critical.up h.pos.le hb
  exact ((continuousAt_id.prodMk_nhds continuousAt_const).eventually s.ev).mono
    fun _ a => a.threshold (h.pos.trans hb).le

lemma cont (h : T.Active t) : ContinuousAt T.threshold t := by
  apply tendsto_order.2
  constructor
  · intro a ha
    rcases le_total a 0 with n|n
    · exact h.ev.mono fun _ g => n.trans_lt g.pos
    have s := h.critical.root.down n ha
    filter_upwards [h.ev,(continuousAt_id.prodMk_nhds continuousAt_const).eventually s.ev] with u g k
    exact lt_of_not_ge fun hn => g.critical.not_simple (k.down g.pos.le hn)
  · intro a ha
    have s := h.critical.up h.pos.le ha
    filter_upwards [h.ev,(continuousAt_id.prodMk_nhds continuousAt_const).eventually s.ev] with u g k
    exact lt_of_not_ge fun hn => g.critical.root.not_stop (k.up (h.pos.trans ha).le hn)

end Active

/-! ## Tuning -/

def nearLevel (f : Plane → ℝ) (a : ℝ → ℝ) :=
  nearRoot (fun z : Space => f (z.1.1,z.2) - z.1.2) (fun p => a p.1)

lemma nearLevel_spec {f : Plane → ℝ} {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {v : ℝ}
    (ha : ContinuousAt a t) (hc : ContDiffAt ℝ n f (t,a t)) (hz : f (t,a t) = 0)
    (hd : HasDerivAt (fun y => f (t,y)) v (a t)) (hv : v ≠ 0) :
    nearLevel f a (t,0) = a t ∧ ContDiffAt ℝ n (nearLevel f a) (t,0) ∧
      ∀ᶠ u in 𝓝 (t,(0:ℝ)), f (u.1,nearLevel f a u) = u.2 := by
  have cd := hc.comp ((t,(0:ℝ)), a t) (f := fun z : Space => (z.1.1,z.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  obtain ⟨g,c,z⟩ := nearRoot_spec (f := fun z => f (z.1.1,z.2) - z.1.2)
    (a := fun p => a p.1) (p := (t,(0:ℝ))) hn
    (ha.comp_of_eq (f := Prod.fst) continuousAt_fst rfl) rfl
    (cd.sub contDiffAt_fst.snd) (by simp [hz]) (hd.sub_const 0) hv
  exact ⟨g,c,z.mono fun _ hz => sub_eq_zero.mp hz⟩

def tune (T : Track) := nearLevel T.depth T.threshold

lemma Active.tune_spec (h : T.Active t) :
    T.tune (t,0) = T.threshold t ∧ ContDiffAt ℝ T.n T.tune (t,0) ∧
      ∀ᶠ u in 𝓝 (t,(0:ℝ)), T.depth (u.1,T.tune u) = u.2 := by
  obtain ⟨_,d,p⟩ := h.critical.derivative h.pos
  exact nearLevel_spec (by have := T.order; omega) h.cont h.critical.valley.depth_cd h.critical.depth d p.ne'

/-! ## Widths and lengths for the working family -/

def proportion : ℝ := 1/10000

lemma proportion_pos : 0 < proportion := by norm_num [proportion]

/-- Parameter p at which both detuning geometry and length
estimates are available; b is the collar setting. -/
structure Node (T : Track) (ε : ℝ) (p : Plane) (b : ℝ) : Prop extends T.Valley p where
  late : 2 ≤ p.1
  pos : 0 < p.2
  width : b ∈ Ioo 0 1
  wide : |T.center p - T.last p| < b
  collar : ∀ z, |z - T.center p| ≤ 2*b → T.Bowl p z
  floor : - (b^2/5) < T.depth p
  prim : (T.first p.1).Nonempty
  c_large : ε⁻¹ < T.c p.1
  κ_small : T.κ p.1 < ε
  long : ε⁻¹ + 10 < T.center p
  ratio : proportion * (T.c p.1 + T.center p) < T.center p

variable {ε b : ℝ}

lemma Node.sec (h : T.Node ε p b) : (sec p).Nonempty := by
  rw [sec_eq (by rw [volume_late h.late]; exact (pow_pos h.pos _).ne')]
  exact shore_nonempty

lemma Node.tiny (h : T.Node ε p b) : T.κ p.1 < Wave.tiny T.n :=
  T.narrow p.1 (by rarith [h.late])

def lateDay (s : ℝ) := 2 + Real.exp s

lemma day_ge (s : ℝ) : 2 ≤ lateDay s := by
  unfold lateDay; rarith [Real.exp_pos s]

lemma days {t : ℝ} (ht : 3 ≤ t) : ∃ s : ℝ, 0 ≤ s ∧ lateDay s = t :=
  ⟨Real.log (t-2),Real.log_nonneg (by rarith [ht]), by
    rw [lateDay, Real.exp_log (by rarith [ht])]; rarith⟩

def runAt (T : Track) (u : Plane) : Plane :=
  (lateDay u.1,T.tune (lateDay u.1,u.2))

lemma critical_run (T : Track) (s : ℝ) : T.Critical (T.runAt (s,0)) := by
  have h := T.late (day_ge s)
  simpa [runAt,h.tune_spec.1] using h.critical

lemma pos_run (T : Track) (s : ℝ) : 0 < (T.runAt (s,0)).2 := by
  have h := T.late (day_ge s)
  simpa [runAt,h.tune_spec.1] using h.pos

lemma tune_run (T : Track) (s : ℝ) :
    ContDiffAt ℝ T.n T.runAt (s,0) ∧
      ∀ᶠ u in 𝓝 (s,(0:ℝ)), T.depth (T.runAt u) = u.2 := by
  have d : ContDiffAt ℝ T.n (fun u : Plane => lateDay u.1) (s,0) :=
    contDiffAt_const.add contDiffAt_fst.exp
  have c := d.prodMk contDiffAt_snd
  obtain ⟨_,cd,ev⟩ := (T.late (day_ge s)).tune_spec
  exact ⟨d.prodMk (cd.comp (f := fun u => (lateDay u.1,u.2)) (s,0) c), c.continuousAt.eventually ev⟩

lemma far_run (T : Track) {a : ℝ} (ha : 0 < a) :
    ∃ s ≥ 0, T.κ (T.runAt (s,0)).1 < a := by
  obtain ⟨t,h,g⟩ := T.far _ ha
  obtain ⟨s,p,rfl⟩ := days h
  exact ⟨s,p,g⟩

lemma widths (T : Track) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ ∀ s, b s ∈ Ioo 0 1 ∧
    ∀ z, |z - T.center (T.runAt (s,0))| ≤ 2*b s → T.Bowl (T.runAt (s,0)) z := by
  let P (s d : ℝ) := d < 1 ∧ ∀ x, |x| ≤ d →
    T.Bowl (T.runAt (s,0)) (T.center (T.runAt (s,0)) + 2*x)
  have h (s) : ∃ d, 0 < d ∧ ∀ᶠ v in 𝓝 s, ∀ e ∈ Ioc 0 d, P v e := by
    have k := (T.critical_run s).valley
    have cp : ContinuousAt (fun u : Plane => T.runAt (u.1,0)) (s,0) :=
      (T.tune_run s).1.continuousAt.comp (x := (s,(0:ℝ))) (f := fun u : Plane => (u.1,0))
        (continuousAt_fst.prodMk continuousAt_const)
    have cc := k.cd.continuousAt.comp (x := (s,(0:ℝ))) (f := fun u : Plane => T.runAt (u.1,0)) cp
    have ev := k.at_center.ev
    have a := cp.prodMk (cc.add ((continuousAt_const (y := (2:ℝ))).mul continuousAt_snd))
    obtain ⟨d,hp,e⟩ := local_small (P := fun v x =>
      T.Bowl (T.runAt (v,0)) (T.center (T.runAt (v,0)) + 2*x))
      (a.eventually (by simpa using ev))
    refine ⟨min d (1/2), by positivity,e.mono fun v g w hw => ?_⟩
    obtain ⟨l,m⟩ := le_min_iff.mp hw.2
    exact ⟨by rarith [m],fun x hx => g x (hx.trans l)⟩
  obtain ⟨b,c,p⟩ := pick_small (P := P) h
  refine ⟨b,c,fun s => ⟨⟨(p s).1,(p s).2.1⟩,fun z hz => ?_⟩⟩
  let x := (z - T.center (T.runAt (s,0)))/2
  have hx : |x| ≤ b s := by
    unfold x
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rarith [hz]
  rw [show z = T.center (T.runAt (s,0)) + 2*x by unfold x; rarith]
  exact (p s).2.2 _ hx

private def cap (ε : ℝ) := min ε (Real.exp (-10000*(1 + ε⁻¹)))

private lemma cap_pos (h : 0 < ε) : 0 < cap ε := lt_min h (Real.exp_pos _)

private lemma length_est (h : 0 < ε) {l : ℝ} (hk : T.κ t < cap ε)
    (hl : -Real.log (T.κ t) < 16*l) :
    (T.first t).Nonempty ∧ ε⁻¹ < T.c t ∧ T.κ t < ε ∧
      ε⁻¹ + 10 < l ∧ proportion * (T.c t + l) < l := by
  obtain ⟨a,b⟩ := lt_min_iff.mp hk
  obtain ⟨c,d⟩ := (T.good t).length (T.size t)
  change -Real.log (T.κ t) ≤ 100*(T.c t + 5) at c
  change T.c t ≤ 50*(10 - Real.log (T.κ t)) at d
  have i := inv_pos.mpr h
  have g := (Real.log_lt_iff_lt_exp (T.κ_pos _)).mpr b
  have k : T.κ t < 1 := b.trans (Real.exp_lt_one_iff.mpr (by rarith [i]))
  refine ⟨(T.good t).active.mpr k, by rarith [g,c,i],a, by rarith [hl,g,i], ?_⟩
  unfold proportion
  rarith [hl,g,i,d]

def Settings (T : Track) (ε : ℝ) (b : ℝ → ℝ) (s m : ℝ) :=
  ContDiffAt ℝ T.n T.runAt (s,m) ∧ T.depth (T.runAt (s,m)) = m ∧
    T.Node ε (T.runAt (s,m)) (b s)

private lemma settings (h : 0 < ε) (hk : ∀ t, 1 ≤ t → T.κ t < cap ε) :
    ∃ b, ContDiff ℝ ∞ b ∧ ∀ s : ℝ, ∀ᶠ u in 𝓝 (s,(0:ℝ)), T.Settings ε b u.1 u.2 := by
  obtain ⟨b,cd,w⟩ := T.widths
  refine ⟨b,cd,?_⟩
  intro s
  have k := T.critical_run s
  obtain ⟨d,ev⟩ := T.tune_run s
  have a := d.continuousAt
  have c := k.valley.cd.continuousAt.comp a
  have κ := ((T.κ_cd _).continuousAt.comp a.fst).log (T.κ_pos _).ne'
  have len0 : -Real.log (T.κ (T.runAt (s,0)).1) < 16*T.center (T.runAt (s,0)) := by
    rw [k.center]; exact k.root.length
  have cb : ContinuousAt (fun u : Plane => b u.1) (s,0) := cd.continuous.continuousAt.comp continuousAt_fst
  have wide0 : |T.center (T.runAt (s,0)) - T.last (T.runAt (s,0))| < b s := by
    simpa [k.center] using (w s).1.1
  have fl : -(b s^2/5) < (0:ℝ) := by rarith [pow_pos (w s).1.1 2]
  have cw := (continuousAt_const (y := (2:ℝ))).mul cb
  have bowl := ev_Icc (P := fun u z => T.Bowl (T.runAt u) z)
    (c.sub cw) (c.add cw) (by simp; rarith [(w s).1.1])
    (fun z hz => by
      simp at hz
      have g := (w s).2 z (abs_le.mpr ⟨by rarith [hz.1], by rarith [hz.2]⟩)
      exact ((a.comp (f := Prod.fst) (x := ((s,0),z)) continuousAt_fst).prodMk continuousAt_snd).eventually g.ev)
  filter_upwards [d.eventually (by simp),ev,a.eventually k.ev_valley,bowl,
    a.snd.eventually (lt_mem_nhds (T.pos_run s)),
    κ.neg.eventually_lt (continuousAt_const.mul c) len0,
    (c.sub ((T.last_cont _).comp a)).abs.eventually_lt cb wide0,
    ((cb.pow 2).div_const 5).neg.eventually_lt continuousAt_snd fl]
    with u cd' eq v bw pos l wide floor
  have ge : 2 ≤ (T.runAt u).1 := day_ge u.1
  obtain ⟨r,cl,ks,len,ratio⟩ := length_est h (hk _ (le_trans (by norm_num) ge)) l
  refine ⟨cd',eq, v,ge,pos,(w u.1).1,wide,?_,floor.trans_eq eq.symm,r,cl,ks,len,ratio⟩
  intro z hz
  apply bw
  simp
  change |z - T.center (T.runAt u)| ≤ _ at hz
  exact ⟨by rarith [(abs_le.mp hz).1],by rarith [(abs_le.mp hz).2]⟩

lemma exists_settings (L : Launch) (h : 0 < ε) :
    ∃ T : Track, T.n = L.n ∧ ∃ b r : ℝ → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ r ∧
      (∀ s, 0 < r s) ∧ ∀ s m, |m| < r s → T.Settings ε b s m := by
  obtain ⟨T,rfl,hk⟩ := L.track (cap_pos h)
  obtain ⟨b,cd,g⟩ := settings (T := T) h hk
  obtain ⟨r,c,p⟩ := pick_small (P := fun s d => ∀ m, |m| < d → T.Settings ε b s m)
    (fun s => by
      obtain ⟨d,c,w⟩ := local_small (P := T.Settings ε b) (g s)
      exact ⟨d,c,w.mono fun _ k _ u m v => k m (v.le.trans u.2)⟩)
  exact ⟨T,rfl,b,r,cd,c,fun s => (p s).1,fun s => (p s).2⟩

/-! ## Covered span for a shot

Length l, height a, lower bound lo. If x is flight, then l - x
is E radius; E domain is x ∈ (0,l-lo). The overlap runs until
x = l-a; either Q vanishes there for the first time, or there is
no E root at all. We will be able to realize a low-regularity Shot
on a Span and a high one on a HighSpan (next file).
-/

structure Span (T : Track) (p : Plane) (l a lo : ℝ) : Prop where
  lower : lo < a
  length : a < l
  good : ∀ x ∈ Ioo 0 (l-lo), T.GoodE p x
  q : ∀ x ∈ Ioo 0 (l-lo), x < l-a ∨ T.Q p (l-a) ≠ 0 → 0 < T.Q p x

structure HighSpan (T : Track) (p : Plane) (l a lo : ℝ) : Prop extends T.Span p l a lo where
  narrow : T.κ p.1 < Wave.tiny T.n
  high : ∀ x ∈ Ioo 0 (l-lo), State.High T.n (Function.uncurry T.echo) (p,x)

variable {l a lo : ℝ}

lemma HighSpan.mono {u : ℝ} (h : T.HighSpan p l a lo) (hle : lo ≤ u) (hlt : u < a) :
    T.HighSpan p l a u :=
  have sub : Ioo 0 (l-u) ⊆ Ioo 0 (l-lo) := Ioo_subset_Ioo_right (sub_le_sub_left hle l)
  ⟨⟨hlt,h.length,fun _ hx => h.good _ (sub hx),fun _ hx => h.q _ (sub hx)⟩,h.narrow,
    fun _ hx => h.high _ (sub hx)⟩

lemma Root.shift_span (r : T.Root p) (he : l-a = T.last p) (hl : lo < a)
    (hg : ∀ x ∈ Ico (T.last p) (l-lo), T.GoodE p x) :
    T.Span p l a lo where
  lower := hl
  length := by rarith [he,T.last_pos p]
  good x hx := (lt_or_ge x (T.last p)).elim (fun h => (free ⟨hx.1,h⟩).goodE)
    (fun h => hg x ⟨h,hx.2⟩)
  q x hx n := by
    rw [he] at n
    exact (free ⟨hx.1,n.resolve_right (not_not_intro r)⟩).q

lemma Root.center_height (r : T.Root p) : T.center p - T.height p = T.last p := by
  rw [r.height]; rarith

lemma Free.highE (h : T.Free p x) : State.High T.n (Function.uncurry T.echo) (p,x) :=
  h.e.low.high (by rw [Function.uncurry,← h.e.q_eq]; exact h.q.ne')

namespace Node

lemma height (h : T.Node ε p b) : T.height p ∈ Ico 0 b := by
  refine ⟨h.toValley.height_nn,?_⟩
  rcases T.split p with g|g
  · rw [g.height]; exact h.width.1
  · rw [g.height]; exact (abs_lt.mp h.wide).2

lemma after (h : T.Node ε p b)
    (hx : x ∈ Ico (T.last p) (T.center p - -(2*b))) : |x - T.center p| ≤ 2*b :=
  abs_le.mpr ⟨by rarith [hx.1,(abs_lt.mp h.wide).2,h.width.1], by rarith [hx.2]⟩

lemma support (h : T.Node ε p b) (hx : |x - T.center p| ≤ 2*b) :
    T.depth p + (x - T.center p)^2/5 ≤ T.Q p x :=
  h.toValley.minimum fun z hz => h.collar z (by
    rcases abs_le.mp hx with ⟨xl,xu⟩
    rcases mem_uIcc.mp hz with g|g <;>
      exact abs_le.mpr ⟨by rarith [xl,g.1,h.width.1],by rarith [xu,g.2,h.width.1]⟩)

lemma outer (h : T.Node ε p b) (hx : |x - T.center p| ∈ Icc b (2*b)) : 0 < T.Q p x := by
  have := pow_le_pow_left₀ h.width.1.le hx.1 2
  rw [sq_abs] at this
  rarith [this,h.floor,h.support hx.2]

lemma span (h : T.Node ε p b) :
    T.HighSpan p (T.center p) (T.height p) (-(2*b)) := by
  have hl : -(2*b) < T.height p := by rarith [h.height.1,h.width.1]
  refine ⟨?_,h.tiny,fun x hx => ?high⟩
  · rcases T.split p with s|r
    · refine ⟨hl,by rw [s.height]; exact h.toValley.at_center.here.pos, ?_, ?_⟩
      · intro x hx
        rcases lt_or_ge x (T.last p) with g|g
        · exact (free ⟨hx.1,g⟩).goodE
        · exact (h.collar x (h.after ⟨g,hx.2⟩)).toGoodE
      · intro x hx _
        rcases lt_or_ge x (T.last p) with g|g
        · exact (free ⟨hx.1,g⟩).q
        · rarith [h.support (h.after ⟨g,hx.2⟩),h.toValley.positive s,sq_nonneg (x - T.center p)]
    · exact r.shift_span r.center_height hl fun x hx => (h.collar x (h.after hx)).toGoodE
  case high =>
    rcases lt_or_ge x (T.last p) with g|g
    · exact (free ⟨hx.1,g⟩).highE
    · exact (h.collar x (h.after ⟨g,hx.2⟩)).high

end Node

/-! ## Approach along simple shots -/

def ramp (p : Plane) (s : ℝ) : Plane :=
  (Real.smoothTransition (2*s)*p.1, Real.smoothTransition (2*s-1)*p.2)

namespace ramp

lemma start (p : Plane) {s : ℝ} (hs : s ≤ 0) : ramp p s = (0,0) := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (by rarith [hs]),
    Real.smoothTransition.zero_of_nonpos (by rarith [hs]),zero_mul,zero_mul]

lemma finish (p : Plane) {s : ℝ} (hs : 1 ≤ s) : ramp p s = p := by
  rw [ramp, Real.smoothTransition.one_of_one_le (by rarith [hs]),
    Real.smoothTransition.one_of_one_le (by rarith [hs]),one_mul,one_mul]

lemma cd (p : Plane) (n : ℕ) : ContDiff ℝ n (ramp p) := by
  have a : ContDiff ℝ n (fun s : ℝ => 2*s) := contDiff_const.mul contDiff_id
  have b : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((b.comp a).mul contDiff_const).prodMk
    ((b.comp (a.sub contDiff_const)).mul contDiff_const)

lemma range (p : Plane) (s : ℝ) : ∃ t ∈ Icc 0 1, ramp p s = ramp p t := by
  rcases le_total s 0 with hn|hn
  · exact ⟨0, left_mem_Icc.mpr zero_le_one,by rw [start p hn,start p le_rfl]⟩
  rcases le_total 1 s with h|h
  · exact ⟨1, right_mem_Icc.mpr zero_le_one,by rw [finish p h,finish p le_rfl]⟩
  exact ⟨s, ⟨hn,h⟩, rfl⟩

end ramp

lemma Simple.ramp_simple (h : T.Simple p) (hp : 0 ≤ p.2) (s : ℝ) :
    T.Simple (ramp p s) := by
  rcases le_total (2*s) 1 with l|l
  · rw [ramp, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr l),zero_mul]
    exact T.base_simple _
  rw [ramp,Real.smoothTransition.one_of_one_le l,one_mul]
  exact h.down (mul_nonneg (Real.smoothTransition.nonneg _) hp)
    (mul_le_of_le_one_left hp (Real.smoothTransition.le_one _))

structure Cross (T : Track) (p : Plane) (a lo : ℝ) : Prop extends T.Span p (T.last p + a) a lo where
  simple : T.Simple p
  neg : ∀ x ∈ Ioo (T.last p) (T.last p + a - lo), T.Q p x < 0

lemma crossing (h : T.Simple p) (hl : lo < a)
    (g : ∀ x ∈ Ico (T.last p) (T.last p + a - lo), T.GoodE p x ∧ 0 < T.K p x) :
    T.Cross p a lo := by
  refine ⟨h.root.shift_span (by rarith) hl (fun x hx => (g x hx).1), h, fun x hx => ?_⟩
  have d := grow_pos (fun y => -T.Q p y) hx.1 (fun y hy =>
    let e := g _ ⟨hy.1,hy.2.trans_lt hx.2⟩
    ⟨_,e.1.here.dq.neg,by rw [neg_neg]; exact e.2⟩)
  exact (neg_lt_neg_iff.mp d).trans_eq h.root

lemma Simple.ramp (h : T.Simple p) (hp : 0 ≤ p.2) (hl : lo < a) :
    ∃ d, lo ≤ d ∧ d < a ∧ ∀ s, T.Cross (Track.ramp p s) a d := by
  let P (d s : ℝ) := ∀ x ∈ uIcc (T.last (Track.ramp p s)) (T.last (Track.ramp p s)+a-d),
    T.GoodE (Track.ramp p s) x ∧ 0 < T.K (Track.ramp p s) x
  have ev (s : ℝ) : ∀ᶠ r in 𝓝 (a,s), P r.1 r.2 := by
    have c := ((Track.ramp.cd p T.n).continuous.continuousAt (x := s)).comp
      (f := Prod.snd) (x := (a,s)) continuousAt_snd
    have l := (T.last_cont _).comp c
    refine ev_seg (P := fun r x => T.GoodE (Track.ramp p r.2) x ∧ 0 < T.K (Track.ramp p r.2) x)
      l ((l.add continuousAt_const).sub continuousAt_fst) ?_
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,add_sub_cancel_right,uIcc_self,
      mem_singleton_iff,forall_eq]
    have g := T.last_good (Track.ramp p s)
    exact ((c.comp (f := Prod.fst) (x := ((a,s),_)) continuousAt_fst).prodMk continuousAt_snd).eventually
      (g.ev.and (g.here.ck.eventually (lt_mem_nhds (h.ramp_simple hp s).k.1)))
  have H := ev_Icc (P := P) (x := a) continuousAt_const continuousAt_const zero_le_one (fun s _ => ev s)
  obtain ⟨d,c,i⟩ := ((H.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hl)).exists
  refine ⟨d,i.1.le,i.2,fun s => ?_⟩
  obtain ⟨t,ht,e⟩ := Track.ramp.range p s
  rw [e]
  exact crossing (h.ramp_simple hp t) i.2 fun x hx => c t ht x (mem_uIcc_of_le hx.1 hx.2.le)

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
