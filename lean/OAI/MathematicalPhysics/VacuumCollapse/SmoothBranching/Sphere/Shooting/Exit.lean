module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Exterior

/-!
# Exterior shooting to a terminal point

From the first horizon outwards stop on hitting a barrier or reaching
B = 1, unless a horizon is encountered (q = 0; include the simultaneous
case B = 1). Key results:

* A finite terminal point is always reached. Its location `last` is
  continuous (smooth at simple roots).
* The possibilities: stopping with q still positive (`Stopped`),
  reaching a simple horizon (`Simple`) or a double horizon (`Critical`).
  The first two cases are open.
* The zero-secondary run always has a simple horizon; with large
  secondary we always stop.
* In the horizon cases a lower bound on flight length.

V C5 and SB Xb1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma cx {f : X → ℝ → Y} {x : X} {y : ℝ}
    (h : ContinuousAt (Function.uncurry f) (x,y)) : ContinuousAt (f x) y :=
  h.comp (f := fun t => (x,t)) (continuousAt_const.prodMk continuousAt_id)

variable {f g : ℝ → ℝ} {x v : ℝ}

lemma fall_left (h : HasDerivAt f v x) (hv : v < 0) : ∀ᶠ y in 𝓝[<] x, f x < f y := by
  filter_upwards [self_mem_nhdsWithin,
    (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually (eventually_lt_nhds hv)] with y hy hv
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr hy)] at hv; rarith [hv]

lemma fall_right (h : HasDerivAt f v x) (hv : v < 0) : ∀ᶠ y in 𝓝[>] x, f y < f x := by
  filter_upwards [self_mem_nhdsWithin,
    (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (eventually_lt_nhds hv)] with y hy hv
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hy)] at hv; rarith [hv]

lemma rise_left (h : HasDerivAt f v x) (hv : 0 < v) : ∀ᶠ y in 𝓝[<] x, f y < f x := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using fall_left h.neg (neg_lt_zero.mpr hv)

lemma rise_right (h : HasDerivAt f v x) (hv : 0 < v) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using fall_right h.neg (neg_lt_zero.mpr hv)

lemma le_left (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝[<] x, f y ≤ g y) : f x ≤ g x :=
  le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt h

end

namespace Track

structure Flying (T : Track) (p : Plane) (x : ℝ) : Prop where
  e : T.HereE p x
  q : 0 < (T.phase p x).q
  bot : -rim (T.phase p x).q < (T.phase p x).z
  top : (T.phase p x).z < rim (T.phase p x).q
  mass : (T.phase p x).B < 1

def Clear (T : Track) (p : Plane) (x : ℝ) := 0 < x → T.Flying p x

variable {T : Track} {p : Plane} {x y : ℝ}

namespace HereE
lemma cq (h : T.HereE p x) :
    ContinuousAt (fun r : Space => (T.phase r.1 r.2).q) (p,x) :=
  Face.q_cont.comp h.phase_cont
lemma ck (h : T.HereE p x) :
    ContinuousAt (fun r : Space => (T.phase r.1 r.2).k) (p,x) :=
  Face.k_cont.comp h.phase_cont
lemma cz (h : T.HereE p x) :
    ContinuousAt (fun r : Space => (T.phase r.1 r.2).z) (p,x) :=
  Face.z_cont.comp h.phase_cont
lemma cA (h : T.HereE p x) :
    ContinuousAt (fun r : Space => (T.phase r.1 r.2).A) (p,x) :=
  Face.A_cont.comp h.phase_cont
lemma cB (h : T.HereE p x) :
    ContinuousAt (fun r : Space => (T.phase r.1 r.2).B) (p,x) :=
  Face.B_cont.comp h.phase_cont

lemma cr (h : T.HereE p x) :
    ContinuousAt (fun r : Space => rim (T.phase r.1 r.2).q) (p,x) :=
  (rim.cont h.valid.zone).comp_of_eq h.cq rfl

lemma dr (h : T.HereE p x) :
    HasDerivAt (fun y => rim (T.phase p y).q)
      (rim (T.phase p x).q^2/3*(T.phase p x).k) x :=
  ((rim.deriv h.valid.zone).comp_of_eq x h.dq rfl).congr_deriv (by rarith)

end HereE

lemma lI_zero (T : Track) (p : Plane) : 1/6 < T.lI p 0 := by
  rw [lI,T.crest_zero]; exact (T.good _).peak_l

lemma clear_start (T : Track) (p : Plane) :
    ∀ᶠ r in 𝓝 (p,(0:ℝ)), T.Clear r.1 r.2 := by
  have h := T.reach_zero p
  have c := h.phase_cd.continuousAt
  have r0 : rim (T.phase p 0).q = 1 := by rw [T.q_zero,rim.zero]
  have r : ContinuousAt (fun r : Space => rim (T.phase r.1 r.2).q) (p,0) :=
    (rim.cont h.valid.zone).comp_of_eq (Face.q_cont.comp c) rfl
  filter_upwards [continuousAt_snd.eventually_lt
      (T.cut_cd.continuous.continuousAt.comp continuousAt_fst) (T.cut_pos p),
    (r.div_const 6).eventually_lt h.l_cont (r0.symm ▸ T.lI_zero p),
    (Face.z_cont.comp c).eventually_lt r (show (T.phase p 0).z < _ by rw [z_zero,r0]; rarith),
    (Face.B_cont.comp c).eventually (eventually_lt_nhds
      (show (T.phase p 0).B < 1 by rw [B_zero]; rarith))]
    with ⟨u,y⟩ hc hl ht hb hy
  have hr := reach_before hy hc.le
  exact ⟨before_cut hy hc.le,hr.phase_pos hy,(hr.bot_iff (hr.phase_pos hy)).2.mpr hl,ht,hb⟩

lemma Clear.ev (h : T.Clear p x) (hx : 0 ≤ x) :
    ∀ᶠ r in 𝓝 (p,x), T.Clear r.1 r.2 := by
  rcases hx.eq_or_lt with (rfl|hx)
  · exact T.clear_start p
  have e := (h hx).e
  filter_upwards [e.ev,e.cq.eventually (eventually_gt_nhds (h hx).q),
    e.cr.neg.eventually_lt e.cz (h hx).bot, e.cz.eventually_lt e.cr (h hx).top,
    e.cB.eventually (eventually_lt_nhds (h hx).mass)] with r a b c d f _
  exact ⟨a,b,c,d,f⟩

/-- A clear positive prefix, including x itself. -/
structure Free (T : Track) (p : Plane) (x : ℝ) : Prop where
  pos : 0 < x
  thru : ∀ y ∈ Ioc 0 x, T.Flying p y

namespace Free

lemma le (h : T.Free p x) (hy : 0 < y) (hl : y ≤ x) : T.Free p y :=
  ⟨hy,fun z hz => h.thru z ⟨hz.1,hz.2.trans hl⟩⟩

lemma lt (h : T.Free p x) (hy : y ∈ Ioo 0 x) : T.Free p y := h.le hy.1 hy.2.le

lemma fly (h : T.Free p x) : T.Flying p x := h.thru x ⟨h.pos,le_rfl⟩

lemma q (h : T.Free p x) : 0 < (T.phase p x).q := h.fly.q

lemma e (h : T.Free p x) : T.HereE p x := h.fly.e

lemma reach (h : T.Free p x) : T.Reach p x := h.e.reach_phase fun y hy => (h.thru y hy).q

lemma A (h : T.Free p x) : (T.phase p x).A ≤ 1 - T.κ p.1 := by
  have c y (hy : y ∈ Icc 0 x) :=
    cx (Reach.phase_cd (h.reach.seg (mem_uIcc_of_le hy.1 hy.2))).continuousAt
  have a := upper_bound (fun y => (T.phase p y).A) 0 h.pos.le
    (fun y hy => (Face.A_cont.comp (c y hy)).continuousWithinAt)
    (fun _ hy =>
      have b := h.lt hy; ⟨_,b.reach.dA,b.reach.decrease b.q b.fly.bot.le⟩)
  rw [T.A_zero] at a; rarith [a]

lemma box (h : T.Free p x) : (T.phase p x).Boxed :=
  ⟨h.e.valid,h.q,h.fly.bot.le,h.fly.top.le,by rarith [h.A,T.κ_pos p.1],h.fly.mass.le⟩

lemma floor (h : T.Free p x) : rim (T.phase p x).q / 6 < T.lE p x :=
  (h.e.top_iff h.q).2.mp h.fly.top

lemma l_pos (h : T.Free p x) : 0 < T.lE p x := by rarith [h.floor, rim.pos h.box.zone]

lemma increase (h : T.Free p x) :
    1/100*(T.phase p x).B ≤ band.int (T.flowE p x) :=
  h.e.increase h.q.le h.floor.le

/-! ### Zero secondary -/

private lemma accel (h : T.Free p x) (hs : volumeFactor p = 0) :
    ∃ v, HasDerivAt (T.lI p) v x ∧ T.lI p x^2-(1 - T.κ p.1)/36 ≤ v := by
  let s := T.crest p x
  refine ⟨_,h.reach.run.point.dl_off (h.reach.qpos h.pos).ne',?_⟩
  have hb := h.e.B_zero hs
  have d := h.box.toValid.dd h.q.le
  have hd : s.D0 ≤ (1-T.κ p.1)/36 := by
    have u : (T.phase p x).sum dd ≤ (1-T.κ p.1)/36 := by rarith [d,hb,h.A]
    rw [h.reach.phase] at u; exact u
  rw [h.reach.phase] at hb
  change s.B = 0 at hb
  rw [Point.dl,h.reach.run.ok.D,hb,zero_div,add_zero,lI]
  rarith [hd]

lemma rise (h : T.Free p x) (hs : volumeFactor p = 0) :
    1/6 < T.lI p x := by
  have c y (hy : y ∈ Icc 0 x) :=
    cx (Reach.l_cont (h.reach.seg (mem_uIcc_of_le hy.1 hy.2)))
  by_contra hn
  obtain ⟨y,hy,hf,H⟩ := first_failure h.pos.le (T.lI_zero p) hn
    fun y hy ha => ((c y hy).eventually (eventually_gt_nhds ha)).mono fun _ hu _ => hu
  have a := lower_bound (T.lI p) 0 hy.1.le
    (fun u hu => (c u ⟨hu.1,hu.2.trans hy.2⟩).continuousWithinAt) fun u hu => by
      obtain ⟨v,d,g⟩ := (h.le hu.1 (hu.2.le.trans hy.2)).accel hs
      have l := H u ⟨hu.1.le,hu.2⟩
      exact ⟨v,d,by rarith [g,T.κ_pos p.1,l*l,l]⟩
  exact hf (by rarith [a,T.lI_zero p])

private lemma inv (h : T.Free p x) (hs : volumeFactor p = 0) :
    ∃ v, HasDerivAt (fun y => (T.lI p y)⁻¹) v x ∧ v ≤ -T.κ p.1 := by
  have l := h.rise hs
  obtain ⟨v,d,a⟩ := h.accel hs
  have hl : 1/36 ≤ T.lI p x^2 := by rarith [l*l,l]
  have hp : 0 < T.lI p x := by rarith [l]
  refine ⟨_,d.inv hp.ne',?_⟩
  rw [div_le_iff₀ (pow_pos hp 2)]
  rarith [a,hl*T.κ_le p.1]

end Free

/-! ## First failure -/

private lemma failure (T : Track) (p : Plane) : ∃ x, 0 < x ∧ ¬ T.Clear p x := by
  by_contra! hn
  have h x (hx : 0 < x) : T.Free p x := ⟨hx,fun y hy => hn y hy.1 hy.1⟩
  by_cases hs : volumeFactor p = 0
  · let a := (T.lI p 1)⁻¹
    obtain ⟨x,hx⟩ := exists_gt (max 1 (1+a / T.κ p.1))
    obtain ⟨hx,hxa⟩ := max_lt_iff.mp hx
    have u := upper_slope (fun y => (T.lI p y)⁻¹) (-T.κ p.1) hx.le
      (fun y hy => (h y (zero_lt_one.trans_le hy.1)).inv hs)
    have l := (h x (zero_lt_one.trans hx)).rise hs
    have g : a < (x-1)*T.κ p.1 :=
      (div_lt_iff₀ (T.κ_pos p.1)).mp (by rarith [hxa])
    unfold a at g
    rarith [g,u,inv_pos.mpr (show 0 < T.lI p x by rarith [l])]
  · let a := (T.phase p 1).B
    have ha : 0 < a := (h 1 zero_lt_one).e.B_pos.mpr hs
    have g x (hx : 1 ≤ x) : a ≤ (T.phase p x).B := by
      have u := lower_slope (fun y => (T.phase p y).B) 0 hx fun y hy =>
        have b := h y (zero_lt_one.trans_le hy.1)
        ⟨_,b.e.dB,by rarith [b.increase,b.e.valid.B]⟩
      rarith [u]
    obtain ⟨x,hx⟩ := exists_gt (max 1 (1+100/a))
    obtain ⟨hx,hxa⟩ := max_lt_iff.mp hx
    have u := lower_slope (fun y => (T.phase p y).B) (a/100) hx.le fun y hy =>
      have b := h y (zero_lt_one.trans_le hy.1)
      ⟨_,b.e.dB, by rarith [b.increase,g y hy.1]⟩
    have z : 100 < (x-1)*a := (div_lt_iff₀ ha).mp (by rarith [hxa])
    rarith [u,z,(h x (zero_lt_one.trans hx)).fly.mass,ha]

lemma terminal (T : Track) (p : Plane) :
    ∃ x, 0 < x ∧ ¬ T.Clear p x ∧ ∀ y ∈ Ioo 0 x, T.Free p y := by
  obtain ⟨x,hx,hf⟩ := T.failure p
  obtain ⟨y,hy,n,H⟩ := first_failure hx.le ((T.clear_start p).self_of_nhds) hf
    fun y hy a =>
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
        (Clear.ev a hy.1)).mono fun _ hu _ => hu
  exact ⟨y,hy.1,n,fun _ hz => ⟨hz.1,fun u hu => H u
    ⟨hu.1.le,hu.2.trans_lt hz.2⟩ hu.1⟩⟩

def last (T : Track) (p : Plane) := (T.terminal p).choose

lemma last_pos (T : Track) (p : Plane) : 0 < T.last p := (T.terminal p).choose_spec.1

lemma failed (T : Track) (p : Plane) : ¬ T.Clear p (T.last p) := (T.terminal p).choose_spec.2.1

lemma free (hx : x ∈ Ioo 0 (T.last p)) : T.Free p x := (T.terminal p).choose_spec.2.2 x hx

lemma not_clear (hx : 0 < x) (hn : ¬ T.Clear p x) : T.last p ≤ x :=
  le_of_not_gt fun a => hn fun _ => (free ⟨hx,a⟩).fly

lemma Free.before (h : T.Free p x) : x < T.last p := by
  by_contra! a
  exact T.failed p fun hp => (h.le hp a).fly

lemma before (T : Track) (p : Plane) : ∀ᶠ y in 𝓝[<] (T.last p), T.Free p y :=
  eventually_of_mem (Ioo_mem_nhdsLT (T.last_pos p)) fun _ => free

/-! ### Reaching the terminal point

We still need the l bound for E continuation. At positive z we have
l ≤ 1. At negative z, q cannot tend to zero (would have increasing q).
-/

lemma Free.right (h : T.Free p x) (hz : 0 ≤ (T.phase p x).z) :
    T.lE p x ≤ 1 := by
  have P := h.box.P
  rw [Face.P] at P
  apply le_of_mul_le_mul_left _ h.q
  rarith [h.e.z_l,P,hz*h.box.z_upper]

private lemma floor_last (T : Track) (p : Plane) :
    ∃ d, 0 < d ∧ ∀ᶠ x in 𝓝[<] (T.last p), d < (T.phase p x).q ∨ 0 < (T.phase p x).z := by
  obtain ⟨a,ha,ha'⟩ := exists_between (T.last_pos p)
  obtain ⟨d,hd,g⟩ := exists_between (lt_min (free ⟨ha,ha'⟩).q
    (show 0 < T.κ p.1 / 2 by rarith [T.κ_pos p.1]))
  obtain ⟨g,gl⟩ := lt_min_iff.mp g
  refine ⟨d, hd, eventually_of_mem (Ioo_mem_nhdsLT ha') fun x hx => ?_⟩
  by_contra hn
  have r y (hy : y ∈ Icc a x) := free ⟨ha.trans_le hy.1,hy.2.trans_lt hx.2⟩
  obtain ⟨y,hy,hf,H⟩ := first_failure (P := fun t =>
      d < (T.phase p t).q ∨ 0 < (T.phase p t).z)
    hx.1.le (Or.inl g) hn fun z hz h => by
      have e := (r z hz).e
      rcases h with (hq|hv)
      · exact (e.dq.continuousAt.eventually (eventually_gt_nhds hq)).mono
          fun _ hu _ => Or.inl hu
      · exact (e.dz.continuousAt.eventually (eventually_gt_nhds hv)).mono
          fun _ hu _ => Or.inr hu
  have b := r y ⟨hy.1.le,hy.2⟩
  push Not at hf
  have l : (T.phase p y).z < 0 := by
    have a := b.box.P; rw [Face.P] at a
    by_contra! hl; rarith [hf.1,hf.2*hl,a,gl,T.κ_le p.1]
  obtain ⟨u,hu,hq,hz⟩ := ((show ∀ᶠ u in 𝓝[<] y, u ∈ Ioo a y from Ioo_mem_nhdsLT hy.1).and
    ((rise_left b.e.dq (by rarith [b.box.left hf.2,b.A,gl,hf.1])).and
      (b.e.dz.continuousAt.continuousWithinAt.eventually (eventually_lt_nhds l)))).exists
  exact (hq.trans_le hf.1).not_gt ((H u ⟨hu.1.le,hu.2⟩).resolve_right hz.not_gt)

lemma hit (T : Track) (p : Plane) : T.HereE p (T.last p) := by
  obtain ⟨d,hd,H⟩ := T.floor_last p
  have hp := one_div_pos.mpr hd
  apply HereE.advance (T.last_pos p) (fun _ hx => (free hx).e)
    (fun _ hx => (free hx).q.trans_eq (free hx).e.q_eq)
    (C := 2+1/d) (by rarith [hp])
  filter_upwards [T.before p,H] with x b g
  rw [← b.e.q_eq,show (T.echo p x).o.k = -(T.phase p x).k by rw [b.e.k_eq,neg_neg],abs_neg]
  refine ⟨⟨by rarith [b.q],by rarith [b.box.q]⟩,by rarith [b.box.k,hp],?_⟩
  change |T.lE p x| ≤ _
  rw [abs_of_pos b.l_pos]
  rcases g with (hq|hz)
  · have u : T.lE p x < 1/d :=
      (lt_div_iff₀ hd).mpr (by rarith [b.e.z_l,b.box.z_lower,hq*b.l_pos])
    rarith [u]
  · rarith [b.right hz.le,hp]

/-! ## Outcomes -/

variable (T) (p)

abbrev impact := T.phase p (T.last p)

def Stopped := 0 < (T.impact p).q
def Root := (T.impact p).q = 0
def Simple := T.Root p ∧ (T.impact p).B < 1
def Critical := T.Root p ∧ (T.impact p).B = 1

lemma valid : (T.impact p).Valid := (T.hit p).valid

lemma impact_nn : 0 ≤ (T.impact p).q :=
  le_left continuousAt_const (T.hit p).dq.continuousAt ((T.before p).mono fun _ b => b.q.le)

lemma impact_bot : -rim (T.impact p).q ≤ (T.impact p).z :=
  le_left (T.hit p).dr.continuousAt.neg (T.hit p).dz.continuousAt
    ((T.before p).mono fun _ b => b.fly.bot.le)

lemma impact_top : (T.impact p).z ≤ rim (T.impact p).q :=
  le_left (T.hit p).dz.continuousAt (T.hit p).dr.continuousAt
    ((T.before p).mono fun _ b => b.fly.top.le)

lemma impact_small : (T.impact p).A < 1 := by
  have h := le_left (Face.A_cont.comp (cx (T.hit p).phase_cont)) continuousAt_const
    ((T.before p).mono fun _ b => b.A)
  exact h.trans_lt (by rarith [T.κ_pos p.1])

lemma impact_mass : (T.impact p).B ≤ 1 :=
  le_left (T.hit p).dB.continuousAt continuousAt_const ((T.before p).mono fun _ b => b.fly.mass.le)
lemma split : T.Stopped p ∨ T.Root p := lt_or_eq_of_le' (T.impact_nn p)

variable {T p}

namespace Root

lemma z (h : T.Root p) : (T.impact p).z = 1 := ((T.hit p).horizon h).1
lemma A (h : T.Root p) : (T.impact p).A = 0 := ((T.hit p).horizon h).2.1
lemma k (h : T.Root p) : (T.impact p).k = 1 - (T.impact p).B := ((T.hit p).horizon h).2.2

lemma bot (h : T.Root p) : -rim (T.impact p).q < (T.impact p).z := by
  rw [h.z, show (T.impact p).q = 0 from h,rim.zero]; norm_num

lemma floor (h : T.Root p) : rim (T.impact p).q/6 < T.lE p (T.last p) := by
  rw [show (T.impact p).q = 0 from h,rim.zero]
  rarith [(T.hit p).l_lower h (T.impact_mass p)]

lemma echo (h : T.Root p) : (T.echo p (T.last p)).o.q = 0 := (T.hit p).q_eq.symm.trans h

lemma high (h : T.Root p) (hk : (T.impact p).k < Wave.tiny T.n) :
    State.High T.n (Function.uncurry T.echo) (p,T.last p) :=
  (T.hit p).high_root h.echo (fun _ hx => (free hx).q.trans_eq (free hx).e.q_eq)
    (by rarith [hk,(T.hit p).k_eq])

lemma split (h : T.Root p) : T.Simple p ∨ T.Critical p :=
  (T.impact_mass p).lt_or_eq.imp (fun hs => ⟨h,hs⟩) (fun hc => ⟨h,hc⟩)

lemma not_stop (h : T.Root p) : ¬ T.Stopped p := fun hs => ne_of_gt hs h

end Root

lemma Simple.root (h : T.Simple p) : T.Root p := h.1

lemma Simple.k (h : T.Simple p) : (T.impact p).k ∈ Ioc 0 1 := by
  rw [h.root.k]; exact ⟨by rarith [h.2],by rarith [(T.valid p).B]⟩

lemma Critical.root (h : T.Critical p) : T.Root p := h.1

lemma Critical.k (h : T.Critical p) : (T.impact p).k = 0 := by rw [h.root.k,h.2,sub_self]

lemma Critical.high (h : T.Critical p) :
    State.High T.n (Function.uncurry T.echo) (p,T.last p) :=
  h.root.high (by rw [h.k]; exact Wave.tiny_pos _)

lemma Critical.not_simple (h : T.Critical p) : ¬ T.Simple p := fun s => s.2.ne h.2

namespace Stopped

lemma box (h : T.Stopped p) : (T.impact p).Boxed :=
  ⟨T.valid p,h,T.impact_bot p,T.impact_top p,T.impact_small p,T.impact_mass p⟩

lemma top (h : T.Stopped p) : (T.impact p).z < rim (T.impact p).q := by
  rcases h.box.top.lt_or_eq with (hl|he)
  · exact hl
  obtain ⟨_,g,b⟩ := ((fall_left ((T.hit p).dz.sub (T.hit p).dr)
    (h.box.top_exit he)).and (T.before p)).exists
  simp only [Pi.sub_apply] at g
  rarith [he,g,b.fly.top]

lemma exit (h : T.Stopped p) :
    (T.impact p).z = -rim (T.impact p).q ∨ (T.impact p).B = 1 := by
  by_contra! g
  exact T.failed p fun _ => ⟨T.hit p,h,h.box.bot.lt_of_ne (Ne.symm g.1),h.top,
    h.box.bound.lt_of_ne g.2⟩
lemma reach (h : T.Stopped p) : T.Reach p (T.last p) :=
  (T.hit p).reach_phase fun _ hx =>
    hx.2.lt_or_eq.elim (fun hl => (free ⟨hx.1,hl⟩).q) (fun he => he.symm ▸ h)

/-- A stop to the right must have small velocity in proportion to q. -/
lemma velocity (h : T.Stopped p) (hz : 0 ≤ (T.impact p).z) :
    |(T.impact p).k| ≤ (T.impact p).q := by
  have b := h.box
  have m := h.exit.resolve_left (by intro e; rarith [hz,e,rim.pos b.zone])
  have s := b.lower stretch_coeff (fun e _ => stretch_one b.zone b.pos.le e.property)
    (fun e _ => stretch_one b.zone b.pos.le e.property)
  have g := b.balance
  rw [m, Face.P] at g
  rw [m] at s
  rw [b.stride,m,abs_le]
  constructor <;> rarith [g,s,b.A*hz,b.A,b.z_upper*hz,b.z_upper]

end Stopped

lemma floor_impact (T : Track) (p : Plane) : rim (T.impact p).q/6 < T.lE p (T.last p) :=
  (T.split p).elim (fun h => ((T.hit p).top_iff h).2.mp h.top) Root.floor

theorem simple_iff :
    T.Simple p ↔ -rim (T.impact p).q < (T.impact p).z ∧ (T.impact p).B < 1 :=
  ⟨fun s => ⟨s.root.bot,s.2⟩,
   fun h => ⟨(T.split p).resolve_left (fun a => a.exit.elim h.1.ne' h.2.ne),h.2⟩⟩

/-- With no secondary only the simple outcome is possible. -/
theorem empty_simple (T : Track) (hs : volumeFactor p = 0) : T.Simple p := by
  apply simple_iff.mpr
  refine ⟨?_,by rw [(T.hit p).B_zero hs]; rarith⟩
  rcases T.split p with h|h
  · have a : 1/6 ≤ T.lI p (T.last p) :=
      le_left continuousAt_const (cx h.reach.l_cont)
        ((T.before p).mono fun _ b => (b.rise hs).le)
    exact (h.reach.bot_iff h).2.mpr (by rarith [a,rim.lt h.box.zone h])
  · exact h.bot

/-! ## Continuity of terminal time -/

private lemma exit_right (T : Track) (p : Plane) :
    ∀ᶠ x in 𝓝[>] (T.last p), (T.phase p x).q < 0 ∨
      (T.phase p x).z < -rim (T.phase p x).q ∨ 1 < (T.phase p x).B := by
  have e := T.hit p
  rcases (T.impact_mass p).eq_or_lt with hm|hm
  · have b := e.increase (T.impact_nn p) (T.floor_impact p).le
    exact (rise_right e.dB (by rarith [b,hm])).mono fun _ a =>
      Or.inr (Or.inr (hm.symm.trans_lt a))
  rcases T.split p with h|h
  · have z := h.exit.resolve_right hm.ne
    filter_upwards [fall_right (e.dz.add e.dr) (h.box.bot_exit z)] with x a
    simp only [Pi.add_apply] at a
    exact Or.inr (Or.inl (by rarith [z,a]))
  · have s : T.Simple p := ⟨h,hm⟩
    exact (fall_right e.dq (neg_lt_zero.mpr s.k.1)).mono fun _ a => Or.inl (a.trans_eq h)
private lemma Free.ev (h : T.Free p x) : ∀ᶠ u in 𝓝 p, T.Free u x := by
  have e := ev_Icc (P := T.Clear) (x := p) (continuousAt_const (y := 0))
    (continuousAt_const (y := x)) h.pos.le
    (fun y hy => Clear.ev (fun hp => h.thru y ⟨hp,hy.2⟩) hy.1)
  exact e.mono fun u a => ⟨h.pos,fun y hy => a y ⟨hy.1.le,hy.2⟩ hy.1⟩

theorem last_cont (T : Track) (p : Plane) : ContinuousAt T.last p := by
  apply tendsto_order.2
  constructor
  · intro a ha
    rcases le_or_gt a 0 with (hl|hl)
    · exact .of_forall fun u => hl.trans_lt (T.last_pos u)
    · exact (free ⟨hl,ha⟩).ev.mono fun _ h => h.before
  · intro b hb
    have ev := (continuousAt_const.prodMk_nhds continuousAt_id).eventually (T.hit p).ev
    obtain ⟨x,hx,e,g⟩ := ((show ∀ᶠ x in 𝓝[>] (T.last p), x ∈ Ioo (T.last p) b
      from Ioo_mem_nhdsGT hb).and
        ((ev.filter_mono nhdsWithin_le_nhds).and (T.exit_right p))).exists
    have hn : ∀ᶠ r in 𝓝 (p,x), ¬ T.Flying r.1 r.2 := by
      rcases g with h|h|h
      · exact (e.cq.eventually (eventually_lt_nhds h)).mono fun _ a f => a.not_gt f.q
      · exact (e.cz.eventually_lt e.cr.neg h).mono fun _ a f => a.not_gt f.bot
      · exact (e.cB.eventually (eventually_gt_nhds h)).mono fun _ a f => a.not_gt f.mass
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually hn] with u hu
    exact (not_clear e.pos (fun a => hu (a e.pos))).trans_lt hx.2

theorem impact_cont (T : Track) (p : Plane) : ContinuousAt T.impact p :=
  (T.hit p).phase_cont.comp (f := fun u => (u,T.last u))
    (continuousAt_id.prodMk_nhds (T.last_cont p))

lemma Stopped.ev (h : T.Stopped p) : ∀ᶠ u in 𝓝 p, T.Stopped u :=
  (Face.q_cont.comp (T.impact_cont p)).eventually (eventually_gt_nhds h)

lemma Simple.ev (h : T.Simple p) : ∀ᶠ u in 𝓝 p, T.Simple u := by
  have e := T.impact_cont p
  filter_upwards [((rim.cont (T.valid p).zone).comp_of_eq (Face.q_cont.comp e) rfl).neg.eventually_lt
    (Face.z_cont.comp e) h.root.bot, (Face.B_cont.comp e).eventually (eventually_lt_nhds h.2)]
    with u a b
  exact simple_iff.mpr ⟨a,b⟩

lemma Simple.cd (h : T.Simple p) : ContDiffAt ℝ T.n T.last p := by
  have e := T.hit p
  obtain ⟨g,eq,cd,H⟩ := e.root h.root.echo (by rarith [h.k.1,e.k_eq])
  apply cd.congr_of_eventuallyEq
  have ev := ev_seg (P := fun u y => T.HereE u y ∧ 0 < (T.phase u y).k)
    (T.last_cont p) cd.continuousAt fun y hy => by
      rw [eq,uIcc_self] at hy
      obtain rfl := mem_singleton_iff.mp hy
      exact e.ev.and (e.ck.eventually (eventually_gt_nhds h.k.1))
  filter_upwards [ev,H,h.ev] with u hu hz s
  have q0 := (hu _ right_mem_uIcc).1.q_eq.trans hz
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · have a := grow_pos (fun y => -(T.phase u y).q) hl fun y hy =>
      let b := hu y (mem_uIcc_of_le hy.1 hy.2)
      ⟨_,b.1.dq.neg, by rw [neg_neg]; exact b.2⟩
    rw [q0, show (T.phase u (T.last u)).q = 0 from s.root] at a
    exact (lt_irrefl _ a)
  · exact (free ⟨(hu _ right_mem_uIcc).1.pos,hl⟩).q.ne' q0

/-! ## Length and large secondary -/

namespace Root

private lemma length_step (h : T.Free p x)
    (hz : ∀ y ∈ Ioo 0 x, (T.phase p y).z ≤ 0) :
    (4*(T.phase p x).q - (T.phase p x).k) * Real.exp (-16*x) ≤ T.κ p.1 := by
  have u := upper_bound (fun y => (4*(T.phase p y).q - (T.phase p y).k) * Real.exp (-16*y))
    0 h.pos.le
    (fun y hy =>
      have c := cx (Reach.phase_cd (h.reach.seg (mem_uIcc_of_le hy.1 hy.2))).continuousAt
      (((continuousAt_const.mul (Face.q_cont.comp c)).sub (Face.k_cont.comp c)).mul
        (continuousAt_const.mul continuousAt_id).rexp).continuousWithinAt)
    fun y hy => by
      have f := h.lt hy
      refine ⟨_, ((f.e.dq.const_mul 4).sub f.e.dk).mul
        ((hasDerivAt_id' y).const_mul (-16)).exp,?_⟩
      simp only [Pi.sub_apply]
      rarith [(f.reach.slow f.box f.A (hz y hy))*Real.exp_pos (-16*y)]
  rw [T.k_zero,T.q_zero,mul_zero,mul_zero, Real.exp_zero] at u
  rarith [u]

end Root

lemma through_cont (hx : x ∈ Icc 0 (T.last p)) : ContinuousAt (T.phase p) x := by
  rcases hx.1.eq_or_lt with rfl|hp
  · exact cx (T.reach_zero p).phase_cd.continuousAt
  · exact cx ((T.hit p).le hp hx.2).phase_cont

namespace Root
/-- The first z-zero. -/
private lemma half (h : T.Root p) :
    ∃ y, T.Free p y ∧ (T.phase p y).z = 0 ∧
      ∀ x ∈ Ioo 0 y, (T.phase p x).z ≤ 0 := by
  have c y (hy : y ∈ Icc 0 (T.last p)) := Face.z_cont.comp (through_cont hy)
  obtain ⟨y,hy,hf,H⟩ := first_failure (P := fun y => (T.phase p y).z < 0)
    (T.last_pos p).le (by rw [z_zero]; rarith) (by rw [h.z]; rarith)
    (fun y hy ha => ((c y hy).eventually (eventually_lt_nhds ha)).mono fun _ a _ => a)
  have z : (T.phase p y).z = 0 := le_antisymm
    (le_left (c y ⟨hy.1.le,hy.2⟩) continuousAt_const
      (eventually_of_mem (Ioo_mem_nhdsLT hy.1) fun x hx => (H x ⟨hx.1.le,hx.2⟩).le))
    (not_lt.mp hf)
  have hl := hy.2.lt_of_ne (by rintro rfl; rarith [h.z,z])
  exact ⟨y,free ⟨hy.1,hl⟩,z,fun x hx => (H x ⟨hx.1.le,hx.2⟩).le⟩

lemma length (h : T.Root p) : -Real.log (T.κ p.1) < 16*T.last p := by
  obtain ⟨y,b,z,c⟩ := h.half
  have v := b.box.P
  rw [Face.P,z] at v
  have s : 1 ≤ 4*(T.phase p y).q - (T.phase p y).k := by
    rarith [b.box.left z.le,v,b.box.small]
  have e := Real.exp_pos (-16*y)
  have u : Real.exp (-16*y) ≤ T.κ p.1 := by rarith [length_step b c,s*e]
  have a := Real.log_le_log e u
  rw [Real.log_exp] at a
  rarith [a,b.before]

lemma long (h : T.Root p) : 1 ≤ T.last p := by
  have u := upper_bound (fun y => (T.phase p y).z) 2 (T.last_pos p).le
    (fun y hy => (Face.z_cont.comp (through_cont hy)).continuousWithinAt)
    (fun _ hy => ⟨_,(free hy).e.dz,(abs_le.mp (free hy).box.dz).2⟩)
  rw [h.z,T.z_zero] at u
  rarith [u]

end Root

/-! ### Density factors in the outgoing chart -/

def alpha (T : Track) (e : band.S) (p : Plane) (x : ℝ) :=
  2*((T.crest p x).o.r + T.logM p x e)

def beta (T : Track) (e : band.S) (p : Plane) (x : ℝ) :=
  2*((T.crest p x).o.r - T.logM p x e)

lemma alpha_zero (T : Track) (p : Plane) (e : band.S) :
    T.alpha e p 0 = 2*(T.peak p.1).o.r := by simp [alpha,T.crest_zero,T.logM_zero]

lemma beta_zero (T : Track) (p : Plane) (e : band.S) :
    T.beta e p 0 = 2*(T.peak p.1).o.r := by simp [beta,T.crest_zero,T.logM_zero]

namespace Reach

variable (e : band.S)

lemma ρ_eq (h : T.Reach p x) :
    (T.phase p x).ρ e = dens 0 (T.peak p.1).a e * Real.exp (T.alpha e p x) := by
  rw [h.phase]
  change (T.crest p x).ρ e = _
  rw [State.ρ_eval,T.a_crest, ContinuousMap.mul_apply, expPacket_eval,Point.R,
    alpha,dens_eval,two_mul, Real.exp_add,Real.exp_add,Real.exp_zero]; rarith

lemma τ_eq (h : T.Reach p x) (hx : 0 < x) :
    (T.phase p x).τ e = dens 0 sea e * volumeFactor p^2 *
      Real.exp (T.beta e p x + 2*T.w p x) := by
  rw [h.phase]
  change (T.crest p x).τ e = _
  rw [State.τ_eval,T.b_right p x (h.qpos hx)]
  simp only [secondary, ContinuousMap.mul_apply,ContinuousMap.smul_apply, smul_eq_mul,
    expPacket_eval,ContinuousMap.neg_apply,Point.R,beta,dens_eval,sub_eq_add_neg,
    two_mul,Real.exp_add,Real.exp_zero]
  rarith

lemma alpha_cd (h : T.Reach p x) :
    ContDiffAt ℝ T.n (Function.uncurry (T.alpha e)) (p,x) :=
  contDiffAt_const.mul ((State.cdR h.high.cd).add
    ((ContinuousMap.evalCLM ℝ (M := ℝ) e).contDiff.comp_contDiffAt _ h.logM_cd))

lemma alpha_deriv (h : T.Reach p x) :
    HasDerivAt (T.alpha e p)
      (2*(-T.lI p x + mult (T.phase p x).q e)) x := by
  rw [h.q_eq, ← μ_eval h.run.ok.zone e]
  exact (h.dr.add (band.eval_deriv h.d_logM e)).const_mul 2

lemma alpha_flow (h : T.Reach p x) :
    (T.phase p x).q * deriv (T.alpha e p) x =
      -(T.phase p x).z - (stretch (T.phase p x).q e)⁻¹ := by
  rw [(h.alpha_deriv e).deriv,h.z_l,stretch_mult h.valid.zone e.property]
  rarith

lemma beta_cd (h : T.Reach p x) :
    ContDiffAt ℝ T.n (Function.uncurry (T.beta e)) (p,x) :=
  contDiffAt_const.mul ((State.cdR h.high.cd).sub
    ((ContinuousMap.evalCLM ℝ (M := ℝ) e).contDiff.comp_contDiffAt _ h.logM_cd))

lemma beta_deriv (h : T.Reach p x) :
    HasDerivAt (T.beta e p)
      (2*(-T.lI p x - mult (T.phase p x).q e)) x := by
  rw [h.q_eq, ← μ_eval h.run.ok.zone e]
  exact (h.dr.sub (band.eval_deriv h.d_logM e)).const_mul 2

lemma beta_flow (h : T.Reach p x) :
    (T.phase p x).q * deriv (T.beta e p) x =
      -(T.phase p x).z + (stretch (T.phase p x).q e)⁻¹ - 2 := by
  rw [(h.beta_deriv e).deriv,h.z_l,stretch_mult h.valid.zone e.property]
  rarith

end Reach

/-! ### A short window and the secondary amplitude bound -/

namespace Free

private lemma cont (h : T.Free p x) (y : ℝ) (hy : y ∈ Icc 0 x) :
    ContinuousAt (T.phase p) y := through_cont ⟨hy.1,hy.2.trans h.before.le⟩

private lemma k (h : T.Free p x) :
    -3*x ≤ (T.phase p x).k + T.κ p.1 ∧ (T.phase p x).k + T.κ p.1 ≤ 3*x := by
  obtain ⟨v,d,hv⟩ := mean_value (fun y => (T.phase p y).k) (fun v => |v| ≤ 3) h.pos
    (fun y hy => (Face.k_cont.comp (h.cont y hy)).continuousWithinAt)
    (fun _ hy => ⟨_,(h.lt hy).e.dk,(h.lt hy).box.dk⟩)
  rw [T.k_zero] at d
  obtain ⟨a,b⟩ := abs_le.mp hv
  constructor <;> rarith [a*h.pos,b*h.pos,d]

private lemma q_short (h : T.Free p x) (hs : x ≤ T.κ p.1/8) :
    T.κ p.1/2*x ≤ (T.phase p x).q := by
  have u := lower_bound (fun y => (T.phase p y).q) (T.κ p.1/2) h.pos.le
    (fun y hy => (Face.q_cont.comp (h.cont y hy)).continuousWithinAt)
    (fun _ hy => ⟨_,(h.lt hy).e.dq, by rarith [(h.lt hy).k.2,hy.2,hs,h.pos]⟩)
  rw [T.q_zero] at u; rarith [u]

private lemma l_short (h : T.Free p x) (hs : x ≤ T.κ p.1/8) : T.lI p x ≤ 1 := by
  have a := upper_bound (fun y => (T.phase p y).z) 2 h.pos.le
    (fun y hy => (Face.z_cont.comp (h.cont y hy)).continuousWithinAt)
    (fun _ hy => ⟨_,(h.lt hy).e.dz,(abs_le.mp (h.lt hy).box.dz).2⟩)
  rw [T.z_zero] at a
  have z : (T.phase p x).z ≤ 0 := by rarith [hs,a,T.κ_le p.1]
  have g := h.box.P; rw [Face.P] at g
  apply le_of_mul_le_mul_left _ h.q
  rarith [h.reach.z_l,z*h.box.z_lower,g]

private lemma beta_short (h : T.Free p x) (hs : x ≤ T.κ p.1/8) (e : band.S)
    (he : e.1 ∈ shore) :
    2*(T.peak p.1).o.r - 1 ≤ T.beta e p x := by
  have a := lower_bound (T.beta e p) (-4) h.pos.le
    (fun y hy => ((Reach.beta_deriv e (h.reach.seg (mem_uIcc_of_le hy.1 hy.2))).continuousAt).continuousWithinAt)
    (fun y hy =>
      have b := h.lt hy
      have l := b.l_short (hy.2.le.trans hs)
      have m := mult_shore b.box.zone b.q.le e.property he
      ⟨_,b.reach.beta_deriv e,by rarith [l,m]⟩)
  rw [T.beta_zero] at a; rarith [a,hs,T.κ_le p.1]

private lemma omega_short (h : T.Free p x) (hs : x ≤ T.κ p.1/8) :
    (-6/(T.κ p.1)^2)*x ≤ T.omega p x := by
  have a := lower_bound (T.omega p) (-6/(T.κ p.1)^2) h.pos.le
    (fun y hy => (cx (Reach.omega_cd
      (h.reach.seg (mem_uIcc_of_le hy.1 hy.2))).continuousAt).continuousWithinAt)
    fun y hy => by
      have b := h.lt hy
      refine ⟨_,b.reach.d_omega hy.1,?_⟩
      rw [← b.reach.q_eq,← b.reach.k_eq]
      have qp := b.q
      have kp := T.κ_pos p.1
      field_simp
      rarith [b.k.1*kp,b.q_short (hy.2.le.trans hs)]
  rw [T.omega_zero] at a; simpa only [sub_zero] using a

end Free

namespace Root

private def shortLevel (T : Track) (t : ℝ) :=
  let k := T.κ t
  2*(T.peak t).o.r - 1 + 2*(Real.log (k/2*(k/8))/k + (-6/k^2)*(k/8))

private lemma intensity (h : T.Root p) :
    volumeFactor p ^ 2 * (Real.exp (shortLevel T p.1) * mass 0 sea) < 1 := by
  let x := T.κ p.1/8
  have kp := T.κ_pos p.1
  have hp : 0 < x := by unfold x; positivity
  have f := free ⟨hp, show x < T.last p by unfold x; rarith [T.κ_le p.1,h.long]⟩
  refine lt_of_le_of_lt ?_ f.fly.mass
  rw [mass,← band.int_smul,← band.int_smul,Face.B]
  apply band.int_mono
  intro e
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    f.reach.τ_eq e hp]
  rcases (dens_nn 0 sea e).eq_or_lt with he|he
  · rw [←he]; simp

  rw [mul_comm (Real.exp _) (dens 0 sea e),← mul_assoc,mul_comm (volumeFactor p ^ 2)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg he.le (sq_nonneg _))
  have hs : e.1 ∈ shore := by
    rw [← sea_occ,occ_eval,← dens_pos 0]; exact he
  rw [w,← f.reach.q_eq]
  apply add_le_add (f.beta_short le_rfl e hs)
  apply mul_le_mul_of_nonneg_left _ (by rarith)
  exact add_le_add (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (f.q_short le_rfl)) kp.le) (f.omega_short le_rfl)

end Root

/-- With amplitudes active, some shot follows the stopping branch. -/
lemma large_stop (T : Track) {t : ℝ} (ht : 2 ≤ t) :
    ∃ η : ℝ, 0 < η ∧ T.Stopped (t,η) := by
  let c := Real.exp (Root.shortLevel T t)*mass 0 sea
  have hc : 0 < c := mul_pos (Real.exp_pos _) ((mass_pos ..).mpr sea_ne)
  obtain ⟨η,hη⟩ := exists_gt (max 1 (1/c))
  obtain ⟨a,b⟩ := max_lt_iff.mp hη
  refine ⟨η,by rarith [a],(T.split _).resolve_right fun h => ?_⟩
  have g := h.intensity
  rw [volume_late (p := (t,η)) ht] at g
  change (η^2)^2*c < 1 at g
  have l : η < η^2 := by rarith [a*a,a]
  have u : η ≤ (η^2)^2 := by rarith [sq_nonneg (η^2-1),l,a]
  rarith [u*hc,g,(div_lt_iff₀ hc).mp b]

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
