module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticTrails
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Time costs on rays

Some charge rules, in particular to localize an estimate onto a short time
interval. Applications:
* integral of inverse distance;
* integrated doses;
* detecting spikes of the corrective remainder, with a buffer in spacetime,
  by a time tax with very small integral.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching

open Filter Set Topology MeasureTheory

namespace Billing
open SmoothBranching.Billing
open Branching.Ultra SmoothBranching.Ultra

section

variable {ι : Type*}

lemma charge_sum {a b : ℝ} {I : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, Rate a b (f i)) :
    Rate a b (fun t => ∑ i ∈ I, f i t) ∧
    charge a b (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, charge a b (f i) :=
  ⟨⟨continuousOn_finsetSum _ fun i hi => (h i hi).cont,
    fun _ ht => Finset.sum_nonneg fun i hi => (h i hi).nn _ ht⟩,
    integral_finsetSum _ fun i hi => (h i hi).cont.integrableOn_Icc⟩

variable {β : Budget} {a b A : Hy ℝ} {I : Hy (Finset ι)} {f : Hy (ι → ℝ → ℝ)}

lemma rate_all (h : ∀ i : Hy ι, Ev (i ∈ I) → Ev (Rate a b (f i))) :
    Ev (∀ i ∈ I, Rate a b (f i)) :=
  ev_forall.mpr fun i => ev_imp.mpr (h i)

lemma sum_rate (h : ∀ i : Hy ι, Ev (i ∈ I) → Ev (Rate a b (f i))) :
    Ev (Rate a b (fun t => ∑ i ∈ I, f i t)) :=
  (rate_all h).mono fun h => (charge_sum h).1

lemma sum_single (h : ∀ i : Hy ι, Ev (i ∈ I) → Ev (Rate a b (f i)))
    {t : Hy ℝ} (ht : Stop a b t) {i : Hy ι} (hi : Ev (i ∈ I)) :
    f i t ≲ ∑ j ∈ I, f j t := by
  have u : Ev (0 ≤ f i t ∧ f i t ≤ ∑ j ∈ I, f j t) := by
    filter_upwards [rate_all h,ht,hi] with _ h ht hi using
      ⟨(h _ hi).nn _ ht, Finset.single_le_sum (fun _ hi => (h _ hi).nn _ ht) hi⟩
  ugrow [u]

lemma sum_total (h : ∀ i : Hy ι, Ev (i ∈ I) → Ev (Rate a b (f i))) :
    Ev (charge a b (fun t => ∑ i ∈ I, f i t) = 0) ∨
      ∃ i : Hy ι, Ev (i ∈ I) ∧
        charge a b (fun t => ∑ i ∈ I, f i t) ≲ I.card * charge a b (f i) := by
  have h' := rate_all h
  rcases ev_or.mp (show Ev (I = ∅ ∨ I.Nonempty) from .of_forall I.eq_empty_or_nonempty)
    with he|he
  · left; exact filter_all _ => by rw [(charge_sum ¡h').2, ¡he, Finset.sum_empty]
  obtain ⟨i,hi⟩ := ev_exists.mp (he.mono fun h => I.exists_max_image (fun i => charge a b (f i)) h)
  right
  refine ⟨i, hi.left, ?_⟩
  have e : Ev (0 ≤ charge a b (fun t => ∑ i ∈ I, f i t) ∧
      charge a b (fun t => ∑ i ∈ I, f i t) ≤ I.card * charge a b (f i)) := by
    filter_upwards [hi,h'] with _ hi h'
    refine ⟨(charge_sum h').1.nonneg, ?_⟩
    rw [(charge_sum h').2, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hi.2
  ugrow [e]

lemma Bill.sum (h : ∀ i : Hy ι, Ev (i ∈ I) → Bill β A a b (f i)) :
    Bill β (I.card * A) a b (fun t => ∑ i ∈ I, f i t) := by
  have h' := fun i hi => (h i hi).rate
  refine ⟨sum_rate h', ?_⟩
  rcases sum_total h' with z | ⟨i, hi, e⟩
  · ugrow [z]
  · ugrow [e,(h i hi).bound]

end

private lemma localMass {a b d : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : Rate a b f) (hd : 0 ≤ d) :
    ∃ s t, s ∈ uIcc a b ∧ t ∈ uIcc a b ∧ |t-s| ≤ d ∧
      d * charge a b f ≤ (|b-a| + d) * charge s t f := by
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  obtain ⟨t,ht,hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := a) (b := b))
    ((continuousOn_const (c := b-a+d) |>.mul (continuousOn_charge hf.cont)).sub
      ((continuousOn_id.sub (continuousOn_const (c := a))).mul
        (continuousOn_const (c := charge a b f))))
  have ht' : a ≤ t := (uIcc_of_le hab ▸ ht : t ∈ Icc a b).1
  replace hmax {x} (hx : x ∈ uIcc a b) :
      (b-a+d)*charge a x f - (x-a)*charge a b f ≤ (b-a+d)*charge a t f - (t-a)*charge a b f :=
    hmax hx
  rcases le_total (t-a) d with l|l
  · refine ⟨a,t,left_mem_uIcc,ht, by rwa [abs_of_nonneg (sub_nonneg.mpr ht')],?_⟩
    linarith only [hmax right_mem_uIcc, mul_nonneg (sub_nonneg.mpr ht') hf.nonneg]
  · have hs : t-d ∈ uIcc a t := mem_uIcc_of_le (by linarith) (by linarith)
    refine ⟨t-d,t,uIcc_subset_uIcc_left ht hs,ht,by rw [sub_sub_cancel,abs_of_nonneg hd],?_⟩
    specialize hmax (uIcc_subset_uIcc_left ht hs)
    rw [← charge_split (hf.part left_mem_uIcc ht).cont hs] at hmax
    linarith only [hmax]

lemma localize {β : Budget} {a b d : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (hf : Ev (Rate a b f)) (hl : b - a ≲[β] 1)
    (hd : Ev (0 ≤ d)) (hu : d ≲[β] 1) :
    ∃ s t : Hy ℝ, Stop a b s ∧ Stop a b t ∧ t-s ≲ d ∧
      d * charge a b f ≲[β] charge s t f := by
  have h : Ev (∃ s t, s ∈ uIcc a b ∧ t ∈ uIcc a b ∧ |t-s| ≤ d ∧
      d * charge a b f ≤ (|b-a| + d) * charge s t f) := by
    filter_upwards [hf,hd] with i hf hd
    rcases le_total a b with le|le
    · exact localMass le hf hd
    · rw [uIcc_comm, charge_comm a b, abs_sub_comm b]
      exact localMass le hf.flip hd
  obtain ⟨s,h⟩ := ev_exists.mp h
  obtain ⟨t,h⟩ := ev_exists.mp h
  exact ⟨s,t,h.left,h.right.left,by ugrow [h.right.right,hl,hu,hd,hf.mono Rate.nonneg]⟩

/-! ## The inverse-distance kernel -/
section

def knot (r c : ℝ) : ℝ → ℝ := fun t => (r + |t-c|)⁻¹

variable {a b r c : ℝ}

lemma rate_knot (hr : 0 < r) : Rate a b (knot r c) :=
  ⟨(continuousOn_const.add ((continuousOn_id.sub continuousOn_const).abs)).inv₀
    (fun _ _ => ne_of_gt (add_pos_of_pos_of_nonneg hr (abs_nonneg _))),
    fun t _ => by unfold knot; positivity⟩

open Real (log)

lemma knot_exact (hr : 0 < r) : charge c a (knot r c) = log (r + |a-c|) - log r := by
  let s := sign c a
  have e (t) (h : t ∈ uIcc c a) : s * (t-c) = |t-c| := by
    unfold s sign
    split
    · rename_i l
      rw [uIcc_of_le l] at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.1), one_mul]
    · rename_i l
      rw [uIcc_of_ge (le_of_not_ge l)] at h
      rw [abs_of_nonpos (sub_nonpos.mpr h.2), neg_one_mul]
  rw [charge_ftc (F := fun t => log (r + s * (t-c))) (rate_knot hr).cont,
      e a right_mem_uIcc, sub_self, mul_zero, add_zero]
  intro t ht
  unfold knot
  rw [← e t ht, ← div_eq_mul_inv]
  apply HasDerivAt.log _ (by rw [e t ht]; positivity)
  simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const c).const_mul s).const_add r)

lemma knot_bound (hr : 0 < r) :
    charge a b (knot r c) ≤ 2 * (r + |b-a| + log r⁻¹) := by
  have h : ∃ x ∈ uIcc a b, ∀ t ∈ uIcc a b, |t-x| ≤ |t-c| := by
    rcases le_total c (a ⊓ b) with l|l
    · refine ⟨_,left_mem_Icc.mpr inf_le_sup,fun t ht => ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub_left l t).trans (le_abs_self _)
    rcases le_total c (a ⊔ b) with u|u
    · exact ⟨_,⟨l,u⟩,fun _ _ => le_rfl⟩
    · refine ⟨_,right_mem_Icc.mpr inf_le_sup,fun t ht => ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      exact (neg_le_neg (sub_le_sub_left u t)).trans (neg_le_abs _)
  obtain ⟨x,hx,h⟩ := h
  apply ((rate_knot hr).mono (rate_knot (c := x) hr) (fun t ht =>
    inv_anti₀ (by positivity) (add_le_add_right (h t ht) _))).trans
  rw [← charge_split (rate_knot hr).cont hx, charge_comm a x,
      knot_exact hr, knot_exact hr, Real.log_inv]
  have m t := Real.log_le_sub_one_of_pos (by positivity : 0 < r + |t-x|)
  linarith only [abs_sub_left_of_mem_uIcc hx, abs_sub_comm a x,
    abs_sub_right_of_mem_uIcc hx, m a, m b]

end

/-! ## Sliding integrals -/

section

def slide (d : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := charge (t-d) (t+d) f

variable {a b d : ℝ} {f : ℝ → ℝ}

open intervalIntegral

lemma slide_bound (hab : a ≤ b) (hd : 0 ≤ d) (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) :
    Rate a b (slide d f) ∧
    charge a b (slide d f) ≤ 2*d * charge (a-d) (b+d) f := by
  let F t := ∫ u in (a-d)..t, f u
  have hc : Continuous F := continuous_primitive hf.intervalIntegrable _
  have rate s t : Rate s t f := ⟨hf.continuousOn, fun t _ => hn t⟩
  have dit t : t-d ≤ t+d := by linarith
  have e : slide d f = fun t => F (t+d) - F (t-d) := by
    funext t; unfold F slide
    rw [charge_of_le (dit t)]
    exact (sub_eq_of_eq_add' (integral_add_adjacent_intervals
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm).symm
  have cp : Continuous (fun x => F (x+d)) := by fun_prop
  have cm : Continuous (fun x => F (x-d)) := by fun_prop
  refine ⟨⟨e.symm ▸ (cp.sub cm).continuousOn, fun t _ => (rate _ _).nonneg⟩,?_⟩
  rw [charge_of_le hab, e,
      intervalIntegral.integral_sub (cp.intervalIntegrable ..) (cm.intervalIntegrable ..),
      integral_comp_add_right, integral_comp_sub_right,
      integral_interval_sub_interval_comm (hc.intervalIntegrable ..)
        (hc.intervalIntegrable ..) (hc.intervalIntegrable ..),
      intervalIntegral.integral_symm (a-d), intervalIntegral.integral_symm (b-d),
      neg_sub_neg]
  refine (sub_le_self _ (intervalIntegral.integral_nonneg (dit a) fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun u _ => hn u)).trans ?_
  rw [show 2*d = b+d-(b-d) by ring, ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on (dit b) (hc.intervalIntegrable ..) intervalIntegrable_const
  intro t ht
  have l := (sub_le_sub_right hab d).trans ht.1
  unfold F
  rw [← charge_of_le l]
  exact (rate _ _).part_le left_mem_uIcc (mem_uIcc_of_le l ht.2)

end

lemma Bill.sliding {β : Budget} {a b d A : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (hab : Ev (a ≤ b)) (hd : Ev (0 ≤ d)) (hc : Ev (Continuous f)) (hn : Ev (∀ t, 0 ≤ f t))
    (h : Bill β A (a-d) (b+d) f) :
    Bill β (d*A) a b (slide d f) := by
  have he : Ev (Rate a b (slide d f) ∧
      charge a b (slide d f) ≤ 2*d * charge (a-d) (b+d) f) :=
    filter_all _ => slide_bound ¡hab ¡hd ¡hc ¡hn
  exact ⟨he.left, by ugrow [he.left.mono Rate.nonneg,he.right,h.bound]⟩

lemma stop_bound {a b s : Hy ℝ} (h : Stop a b s) : s-a ≲ b-a := by
  ugrow [h.mono abs_sub_left_of_mem_uIcc]

lemma span_bound {a b s t : Hy ℝ} (hs : Stop a b s) (ht : Stop a b t) : t-s ≲ b-a := by
  have e : Ev (t-s = (t-a) - (s-a)) := .of_forall (by intro; ring)
  ugrow [e,stop_bound hs,stop_bound ht]

lemma rate_sub {a b s t : Hy ℝ} {f : Hy (ℝ → ℝ)} (h : Ev (Rate a b f))
    (hs : Stop a b s) (ht : Stop a b t) : Ev (Rate s t f) :=
  filter_all _ => (¡h).part ¡hs ¡ht

section

variable {β : Budget} {a b A C : Hy ℝ} {f g h : Hy (ℝ → ℝ)}

lemma Bill.charging (hg : Bill β A a b g) (hh : Bill β A a b h)
    (hf : Ev (Rate a b f)) (hp : ∀ t : Hy ℝ, Stop a b t → f t ≲[β] g t ∨ f t ≲[β] h t) :
    Bill β A a b f :=
  (hg.add hh).of_bound hf fun t ht => by
    rcases hp t ht with p|p <;> ugrow [p,hg.nn ht, hh.nn ht]

lemma Bill.of_const (hf : Ev (Rate a b f)) (hc : (b-a)*C ≲[β] A)
    (hp : ∀ t : Hy ℝ, Stop a b t → f t ≲[β] C) :
    Bill β A a b f :=
  (Bill.const (.of_forall (abs_nonneg C)) (by ugrow [hc])).of_bound hf fun t ht => by
    ugrow [hp t ht]

lemma Bill.scale (hf : Bill β C a b f) (D : Hy ℝ) (hb : D*C ≲[β] A) :
    Bill β A a b (fun t => |D| * f t) :=
  (hf.mul (.of_forall (abs_nonneg D))).mono (by ugrow [hb])

lemma Bill.slack {γ : Budget} (hf : Bill β C a b f) (h : C ≺[β] A) :
    Bill γ A a b f :=
  ⟨hf.rate, by ugrow [hf.bound,h]⟩

end
end Billing

namespace Rig.Optic
open SmoothBranching.Rig SmoothBranching.Rig.Optic
open Branching.Billing SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Cyl SmoothBranching.Bichar
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

-- Throughout these internal proofs we work at one deep zoom; keep
-- these parameters uniform (not every growth bound actually uses depth).

set_option linter.unusedSectionVars false

variable [Zoom] [Depth] [Early] [Slow] [Deep]

section
variable {s t u v : Hy ℝ}

lemma knot_energy (l : t-s ≲[mac] 1) (c : Hy ℝ) :
    Bill mac (Real.log r⁻¹) s t (knot r c) := by
  have hr := r_pos.mono (rate_knot (a := s) (b := t) (c := c))
  refine ⟨hr, ?_⟩
  tempo [r_pos.mono (knot_bound (a := s) (b := t) (c := c)),
    l,log_r_tick,hr.mono Rate.nonneg]

lemma knot_bill (l : t-s ≲[mac] 1) (c : Hy ℝ) :
    Bill subp 1 s t (knot r c) :=
  ((knot_energy l c).mono_budget mac_subp).mono log_r_tick.2.2.1

lemma knot_value (c t : Hy ℝ) :
    Ev (0 < r + |t-c| ∧ knot r c t = (r+|t-c|)⁻¹) :=
  r_pos.mono fun h => ⟨add_pos_of_pos_of_nonneg h (abs_nonneg _), rfl⟩

lemma pay_locally {β : Budget} {A : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (hb : subp ≤ β) (l : t-s ≲[mac] 1) (hf : Ev (Rate s t f))
    (hp : ∀ u v : Hy ℝ, Stop s t u → Stop s t v → v-u ≺[mac] 1 → Bill β A u v f) :
    Bill β A s t f := by
  obtain ⟨u,v,hu,hv,hl,h⟩ := Billing.localize (d := (Real.log r⁻¹)⁻¹) hf l
    (by ugrow [log_r_tick]) (by ugrow [log_r_tick])
  have hp := hp u v hu hv (by ugrow [hl,log_r_tick])
  exact ⟨hf, by ugrow [hb,mac_subp,h,hp.bound,log_r_tick]⟩

lemma time_sub (x y : Hy (V 4)) : x 0 - y 0 ≲ ‖x-y‖ := by
  have h : Ev (|x 0 - y 0| ≤ ‖x-y‖) := .of_forall (norm_le_pi_norm (x-y) 0)
  ugrow [h]

/-- Macroscopic curve parametrized by q. -/
structure Voyage (s t : Hy ℝ) (z : Hy (ℝ → V 4)) : Prop where
  cont {u : Hy ℝ} : Stop s t u → Ev (ContinuousAt z u)
  solid {u : Hy ℝ} : Stop s t u → Solid (z u)
  time {u : Hy ℝ} : Stop s t u → Ev ((z u) 0 = u)
  lip {u v : Hy ℝ} : Stop s t u → Stop s t v → ‖z v - z u‖ ≲[mac] v-u

lemma Trail.voyage {cap : Hy ℝ} {g : Hy Met} {e : Hy Phase}
    (h : Trail cap g s e t) (hg : Arena cap g) :
    Voyage s t (event g s e) := by
  refine ⟨fun hu => ?_, fun hu => (h.stage hu).solid, fun _ => .of_forall (by simp [event]),
    fun hu hv => h.lip hg hu hv⟩
  filter_upwards [(h.sub hu).deriv] with i hd
  exact scene.continuous.continuousAt.comp (continuousAt_id.prodMk hd.continuousAt)

namespace Voyage

variable {z : Hy (ℝ → V 4)} (w : Voyage s t z)
include w

lemma part (hu : Stop s t u) (hv : Stop s t v) : Voyage u v z where
  cont h := w.cont (stop_part hu hv h)
  solid h := w.solid (stop_part hu hv h)
  time h := w.time (stop_part hu hv h)
  lip h k := w.lip (stop_part hu hv h) (stop_part hu hv k)

lemma clock (hu : Stop s t u) : Ev (|u| ≤ rad (z u)) :=
  filter_all _ => by
    exact (congrArg _ (¡(w.time hu)).symm).le.trans
      ((norm_le_pi_norm (z u) 0).trans (norm_le_rad _))

lemma length : t-s ≲[mac] 1 := by
  ugrow [w.clock stop_left,w.clock stop_right,(w.solid stop_left).radius,(w.solid stop_right).radius]

lemma temporal (hu : Stop s t u) (x : Hy (V 4)) :
    u - x 0 ≲ ‖z u - x‖ := by
  have e : Ev (u - x 0 = (z u) 0 - x 0) := (w.time hu).mono fun h => by rw [h]
  ugrow [e,time_sub (z u) x]

lemma inv_rel_rate (d : Hy Kit) : Ev (Rate s t (fun q => (d.rel r (z q))⁻¹)) := by
  refine filter_all _ => ⟨¡(on_route ?_), ¡(around ?_)⟩
  · intro u _
    ugrow [rel_tick d (z u)]
  · intro u hu
    exact filter_all _ => ((rel_cont d r ¡((w.solid hu).nz)).comp ¡(w.cont hu)).inv₀
      (¡((rel_tick d (z u)).1)).1.ne'

end Voyage
end

/-! ## Site proximity -/

section
variable {d : Hy Kit} {x y : Hy (V 4)} {s t u : Hy ℝ}

lemma site_near (hx : Solid x) (hr : d.rel r x ≺[mac] 1) :
    ∃ i : Hy Lift, Ev (d.big i) ∧ ‖x - (d.vertex i).x‖ ≲[mac] d.rel r x := by
  obtain ⟨i,hi,h⟩ := (rel_witness d hx).resolve_left hr
  exact ⟨i,hi, by ugrow [h,r_pos]⟩

lemma Foundation.deck (hd : Foundation d) (hx : Solid x) :
    ∃ I : Hy (Finset Lift), Nat.cast I.card ≲ Nat.cast d.slots.card ∧
      ∀ i : Hy Lift, Ev (d.big i) → ‖(d.vertex i).x - x‖ ≺[mac] 1 → Ev (i ∈ I) := by
  refine ⟨d.onDeck (ell x - 1) (ell x + 1),?_,fun i hi h => ?_⟩
  · have h : Ev (((d.onDeck (ell x - 1) (ell x + 1)).card : ℝ) ≤ 5 * d.slots.card) :=
      hd.positive.mono fun hp =>
        (Kit.card_onDeck hp (by linarith)).trans_eq (by ring)
    have hp := h.mono fun _ => Nat.cast_nonneg (α := ℝ) (d.onDeck (ell x-1) (ell x+1)).card
    ugrow [h,hp]
  · obtain ⟨_,hx,m⟩ := hx.halo.extract_st
    have hc := m.mono fun h => (contDiffAt_ell (m := 0) h).continuousAt
    have hy := hx.of_close (y := (d.vertex i).x) (by simpa [dist_eq_norm])
    have he : Ev (dist (ell (d.vertex i).x) (ell x) < 1) :=
      (((hy.at_st ell hc).prod (hx.at_st ell hc)).map_const
        (continuous_fst.dist continuous_snd)).lt_st (.const 1) (.of_forall (by simp))
    filter_upwards [hi,he,hd.positive,hd.vertex] with _ hi he hp hv
    rw [Kit.mem_onDeck hp]
    · rw [Real.dist_eq, abs_sub_lt_iff] at he
      exact ⟨hi.1,by linarith [he.2],by linarith [he.1]⟩
    · intro n hn
      have h := (hv (n,0) hn).mem
      simpa [Kit.vertex, Vertex.scale] using h

variable {z : Hy (ℝ → V 4)}

lemma Foundation.inv_rel (hd : Foundation d) (w : Voyage s t z)
    {M : Hy ℝ} (hm : 1 ≲[subp] M) (hn : Nat.cast d.slots.card ≲[subp] M) :
    Bill subp M s t (fun q => (d.rel r (z q))⁻¹) := by
  refine pay_locally le_rfl w.length (w.inv_rel_rate d) ?_
  intro u v hu hv hl
  replace w := w.part hu hv
  obtain ⟨I,hI,hdeck⟩ := hd.deck (w.solid stop_left)
  let f : Hy (Lift → ℝ → ℝ) := fun i => knot r ((d.vertex i).x 0)
  have each (i : Hy Lift) (_ : Ev (i ∈ I)) := knot_bill w.length ((d.vertex i).x 0)
  refine Bill.charging (.const (.of_forall zero_le_one) (by tempo [hl,hm]))
    ((Bill.sum (f := f) each).mono (by ugrow [hn,hI])) (w.inv_rel_rate d) ?_
  intro q hq
  by_cases hr : d.rel r (z q) ≺[mac] 1
  swap
  · left; tempo [hr]
  right
  obtain ⟨i,hi,hi'⟩ := site_near (w.solid hq) hr
  have near : ‖(d.vertex i).x - z q‖ ≺[mac] 1 := by ugrow [hi'.vsymm,hr]
  have hI := hdeck i hi (near.vtrans (by ugrow [w.lip stop_left hq,hl,stop_bound hq]))
  have hs := sum_single (f := f) (fun i hi => (each i hi).rate) hq hI
  tempo [w.temporal hq (d.vertex i).x,knot_value ((d.vertex i).x 0) q,
    rel_tick d (z q),hi',hs]

lemma StrongBase.inv_rel (hd : StrongBase d) (w : Voyage s t z) :
    Bill subp b⁻¹ s t (fun q => (d.rel r (z q))⁻¹) :=
  hd.toFoundation.inv_rel w (by tempo []) hd.count

lemma WeakBase.inv_rel (hd : WeakBase d) (w : Voyage s t z) :
    Bill subp 1 s t (fun q => (d.rel r (z q))⁻¹) :=
  hd.toFoundation.inv_rel w .rfl (hd.count.mono mac_subp)

lemma StrongBase.nearest (hd : StrongBase d) (hx : Solid x) {i : Hy Lift} (hi : Ev (d.big i))
    (h : ‖x - (d.vertex i).x‖ ≺[poly] 1) :
    d.rel r x ≐[mac] r + ‖x - (d.vertex i).x‖ := by
  refine ⟨rel_at hx hi,?_⟩
  have hr : d.rel r x ≺[poly] 1 := by tempo [rel_at hx hi,h]
  obtain ⟨j,hj,hj'⟩ := site_near (d := d) hx (by tempo [hr])
  by_cases e : Ev (i = j)
  · tempo [hj'.vright (z := (d.vertex i).x) (e.mono fun e => by rw [e]),rel_tick d x]
  have near : ‖(d.vertex j).x - (d.vertex i).x‖ ≺[poly] 1 :=
    Budget.StrictBound.vtrans (by tempo [hj'.vsymm,hr]) h
  have vi := hx.perturb (y := (d.vertex i).x) (by tempo [h.vsymm])
  have low : Ev (Kit.clearance b * rad (d.vertex i).x ≤ ‖(d.vertex j).x - (d.vertex i).x‖) :=
    filter_all _ => (¡(hd.spaced)) _ (¡hi).1 _ (¡hj).1 ¡(ev_not.mpr e)
  change Ev (b ^ 1000000 * rad (d.vertex i).x ≤ ‖(d.vertex j).x - (d.vertex i).x‖) at low
  tempo [low,near,vi.radius,vi.rpos]

lemma StrongBase.inv_rel_short (hd : StrongBase d) (w : Voyage s t z) (l : t-s ≺[poly] 1) :
    Bill subp 1 s t (fun q => (d.rel r (z q))⁻¹) := by
  by_cases h : d.rel r (z s) ≺[poly] 1
  · obtain ⟨i,hi,h'⟩ := site_near (d := d) (w.solid stop_left) (by tempo [h])
    refine (knot_bill w.length ((d.vertex i).x 0)).of_bound (w.inv_rel_rate d) fun q hq => ?_
    have near : ‖z q - z s‖ ≺[poly] 1 := by tempo [l,w.lip stop_left hq,stop_bound hq]
    have m := hd.nearest (w.solid hq) hi (near.vtrans (by tempo [h',h]))
    tempo [m,knot_value ((d.vertex i).x 0) q,w.temporal hq (d.vertex i).x]
  refine Bill.of_const (C := (d.rel r (z s))⁻¹) (w.inv_rel_rate d) (by tempo [l,h]) ?_
  intro q hq
  have m := rel_near (d := d) (y := z q) (w.solid stop_left)
    (by tempo [l,h,w.lip stop_left hq,stop_bound hq])
  tempo [m]

end

/-! ## Dose on a patch -/

section

variable {s t u : Hy ℝ} {z : Hy (ℝ → V 4)}

/-- A single dyadic slot suffices on a short interval. -/
structure Band (s t : Hy ℝ) (z : Hy (ℝ → V 4)) (R : Hy ℝ) (j : Hy ℤ) : Prop where
  pos : Ev (0 < R)
  size : R ≐[mac] 1
  power : Ev (R = 2^j)
  clock {u : Hy ℝ} : Stop s t u → Ev (|u| ≤ R/5)
  near {u : Hy ℝ} {y : Hy (V 4)} : Stop s t u → ‖y - z u‖ ≺[mac] 1 →
    Ev (rad (dy (-j) y) ∈ Icc (1/128) (1/5))

lemma Voyage.band (w : Voyage s t z) (l : t-s ≺[mac] 1) :
    ∃ (R : Hy ℝ) (j : Hy ℤ), Band s t z R j := by
  obtain ⟨j,hj⟩ := ev_exists.mp ((w.solid stop_left).rpos.mono fun h =>
    exists_mem_Ico_zpow (show 0 < 16 * rad (z s) by positivity) (show (1:ℝ) < 2 by norm_num))
  let R : Hy ℝ := 2^j
  have h : Ev (0 < R ∧ R ≤ 16 * rad (z s) ∧ 16 * rad (z s) < R * 2) :=
    hj.mono fun hj => ⟨by unfold R; positivity, hj.1, by simpa [zpow_add₀] using hj.2⟩
  have hs : R ≐[mac] 1 := by ugrow [h,(w.solid stop_left).radius]
  have near {u : Hy ℝ} {y : Hy (V 4)} (hu : Stop s t u) (hy : ‖y - z u‖ ≺[mac] 1) :
      Ev (rad y ∈ Icc (R/128) (R/5)) := by
    have m : ‖y - z s‖ ≺[mac] 1 := hy.vtrans (by ugrow [l,w.lip stop_left hu,stop_bound hu])
    have n : Ev (rad (y - z s) ≤ R/128) := by ugrow [hs,h.left,m,rad_norm (y-z s)]
    filter_upwards [h,n] with _ h n
    have hh := abs_le.mp ((abs_rad_sub_rad_le y (z s)).trans n)
    constructor <;> linarith only [hh.1,hh.2,h.1,h.2.1,h.2.2]
  refine ⟨R,j,h.left,hs,.of_forall rfl,fun {u} hu => ?_,fun hu hy => ?_⟩
  · exact filter_all _ => (¡(w.clock hu)).trans
      (¡(near (y := z u) hu (by simp only [sub_self,norm_zero]; ugrow []))).2
  · filter_upwards [near hu hy,h.left] with _ near hp
    rw [rad_dy,zpow_neg,mem_Icc,inv_mul_le_iff₀ hp,le_inv_mul_iff₀ hp]
    simpa only [mem_Icc,mul_one_div] using near

open SmoothBranching.Gauge SmoothBranching.Gauge.OneTwo

variable {R : Hy ℝ} {j : Hy ℤ} {β : Budget} {A : Hy ℝ} {p : OneTwo}

lemma Band.stop (h : Band s t z R j) (hu : Stop s t u) :
    Stop (-R) R u :=
  (h.clock hu).mono fun hx => let ⟨a,b⟩ := abs_le.mp hx; mem_uIcc_of_le (by linarith) (by linarith)

lemma charge_rescale {R : ℝ} (hp : 0 < R) (f : ℝ → ℝ) :
    charge (-R) R (fun x => f (R⁻¹*x)) = R * ∫ x in Icc (-1) 1, f x := by
  rw [charge_of_le (by linarith),intervalIntegral.integral_comp_mul_left f (by positivity),
    mul_neg, inv_mul_cancel₀ hp.ne', inv_inv, smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

lemma Dose.band {U : Hy (ℤ → V 4 → ℝ)} (hd : Dose β p A U) (hb : mac ≤ β)
    (h : Band s t z R j) :
    ∃ f : Hy (ℝ → ℝ), Ev (Continuous f ∧ ∀ q, 0 ≤ f q) ∧
      Bill β (p.pow A) (-R) R (fun q => p.pow (f q)) ∧
      ∀ (u : Hy ℝ) (y : Hy (V 4)), Stop s t u → ‖y - z u‖ ≺[mac] 1 →
        Ev (U j (dy (-j) y) ≤ f (y 0)) := by
  obtain ⟨g,hg,hp⟩ := hd j
  let f : Hy (ℝ → ℝ) := fun q => ‖g (R⁻¹*q)‖
  have hc : Ev (Continuous f ∧ ∀ q, 0 ≤ f q) := by
    filter_upwards [hg.left] with _ hc
    unfold f; exact ⟨by fun_prop, fun _ => norm_nonneg _⟩
  refine ⟨f,hc,⟨?_,?_⟩,fun _ _ hu hy => ?_⟩
  · exact hc.mono fun hc => ⟨(p.pow_continuous.comp hc.1).continuousOn,
      fun _ _ => p.pow_nonneg (hc.2 _)⟩
  · have m := hp.lpow.lintegral
    simp only [Real.norm_eq_abs] at m
    simp only [f, Real.norm_eq_abs]
    ugrow [h.pos.mono (fun hp => charge_rescale hp (fun x => p.pow |g x|)),m,h.size,hb]
  · filter_upwards [hg.right,h.near hu hy,h.power] with _ hg hy he
    apply (hg _ hy).trans
    simp only [f,he,dy,Pi.smul_apply,zpow_neg,Real.norm_eq_abs]
    exact le_abs_self _

lemma bill_of_square {f : Hy (ℝ → ℝ)}
    (hc : Ev (Rate s t f)) (h : Bill β (A^2) s t (fun q => f q ^ 2)) :
    Bill β (Real.sqrt |t-s| * A) s t f := by
  have g : f ≲g[β,L2 (volume.restrict (uIcc s t))] A := by
    refine .lof_integral_sq (hc.mono fun hc => (hc.cont.norm.pow _).integrableOn_Icc) ?_
    simpa only [Real.norm_eq_abs,sq_abs,charge] using h.bound
  have l := (g.lto1 (.of_forall (by intro; unfold uIcc; infer_instance))).lintegral
  simp [Measure.real] at l
  refine ⟨hc,?_⟩
  unfold charge; ugrow [l]

lemma Sharp.time {d : Hy Kit} {g : Hy Fabric} (h : Sharp d g) (w : Voyage s t z) :
    Bill subp (r / b ^ (1.1:ℝ)) s t (fun q => ‖(g - d.g) (z q)‖) := by
  have hc : Ev (ContinuousOn (fun q => (g-d.g) (z q)) (uIcc s t)) :=
    on_route fun _ hu => by
      have hz := (w.solid hu).nz
      exact filter_all _ => (¡((h.jet _ hz).cd hz (.of_forall one_ne_zero) 0)).continuousAt.comp ¡(w.cont hu)
  refine pay_locally le_rfl w.length (hc.mono Rate.norm) ?_
  intro u v hu hv l
  have w := w.part hu hv
  obtain ⟨_,_,hb⟩ := w.band l
  obtain ⟨f,hf,hm,hd⟩ := h.dose.band mac_subp hb
  simp only [pow_one] at hm
  refine (hm.part (hb.stop stop_left) (hb.stop stop_right)).of_bound
    (rate_sub (hc.mono Rate.norm) hu hv) fun q hq => ?_
  have e : Ev (‖(g-d.g) (z q)‖ ≤ f q) := by
    filter_upwards [hd q (z q) hq (by simp only [sub_self,norm_zero]; ugrow []),w.time hq] with _ h t
    simpa only [dy_dy_neg,t] using h
  ugrow [e]

variable {f : Hy Fabric} {B : Hy ℝ}

lemma Remainder.cost (h : Remainder β A B f) {y : Hy (V 4)} (hy : Solid y) (hb : mac ≤ β) :
    BJet β A r f y :=
  (h.jet _ hy.nz).boost hb hy (r_pos.mono (·.ne'))

lemma Remainder.band (h : Remainder β A B f) (hb : mac ≤ β)
    (w : Voyage s t z) (hw : Band s t z R j) (k : ℕ) :
    ∃ q : Hy (ℝ → ℝ), Ev (Continuous q ∧ ∀ u, 0 ≤ q u) ∧
      Bill β (B^2) (-R) R (fun u => (q u)^2) ∧
      ∀ (u : Hy ℝ) (y : Hy (V 4)), Stop s t u → ‖y - z u‖ ≺[mac] 1 →
        PJet mac k (q (y 0)) r f y := by
  obtain ⟨q,hq,hm,hd⟩ := (h.load k).band hb hw
  refine ⟨_,hq,hm,fun u y hu hy => ?_⟩
  have hs := (w.solid hu).perturb hy
  have p : PJet mac k (q (y 0)) (R*r) f y := by
    constructor
    · filter_upwards [h.cd k,hs.nz] with _ hc hs
      exact ContDiffAt.comp 0 (f := fun v => y + (R*r) • v)
        (by rw [smul_zero,add_zero]; exact hc y hs) (by fun_prop)
    have e : Ev (0 ≤ jnorm k (probe (R*r) f y) 0 ∧ jnorm k (probe (R*r) f y) 0 ≤ q (y 0)) := by
      filter_upwards [hd u y hu hy,hw.power] with _ hd he
      refine ⟨jnorm_nonneg ..,?_⟩
      unfold probe
      simpa only [he,dy,smul_add,zpow_neg,smul_smul,
        mul_inv_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity),one_smul] using hd
    ugrow [e]
  exact p.restrict (by ugrow [hw.pos,r_pos]) (by ugrow [hw.size])

lemma Remainder.quick (h : Remainder β A B f) (hb : mac ≤ β)
    (w : Voyage s t z) (l : t-s ≺[mac] 1) (k : ℕ) :
    ∃ q : Hy (ℝ → ℝ), Bill β (Real.sqrt |t-s| * B) s t q ∧
      ∀ (u : Hy ℝ) (y : Hy (V 4)), Stop s t u → ‖y - z u‖ ≺[mac] 1 → Ev (y 0 = u) →
        PJet mac k (q u) r f y := by
  obtain ⟨_,_,hw⟩ := w.band l
  obtain ⟨q,hq,hm,hd⟩ := h.band hb w hw k
  exact ⟨q,bill_of_square (hq.mono fun h => ⟨h.1.continuousOn, fun _ _ => h.2 _⟩)
    (hm.part (hw.stop stop_left) (hw.stop stop_right)),
    fun u y hu hy e => (hd u y hu hy).mono (.of_ev_eq (e.mono fun e => by rw [e]))⟩

lemma Remainder.time (h : Remainder β A B f) (hb : subp ≤ β)
    (w : Voyage s t z) : Bill β B s t (fun u => ‖f (z u)‖) := by
  have hc : Ev (ContinuousOn (fun u => f (z u)) (uIcc s t)) :=
    on_route fun _ hu =>
      filter_all _ => ((¡(h.cd 0)) _ ¡((w.solid hu).nz)).continuousAt.comp ¡(w.cont hu)
  refine pay_locally hb w.length (hc.mono Rate.norm) ?_
  intro u v hu hv l
  have w := w.part hu hv
  have bm := mac_subp.trans hb
  obtain ⟨q,hq,hd⟩ := h.quick bm w l 0
  refine (hq.mono (by ugrow [l,bm])).of_bound (rate_sub (hc.mono Rate.norm) hu hv) fun t ht => ?_
  exact (hd t _ ht (by simp only [sub_self,norm_zero]; ugrow []) (w.time ht)).value.mono bm

end

/-! ## Spikes, for the strong case -/

section

/-- No room for a significant spike nearby. -/
def Calm (f : Hy Fabric) (x : Hy (V 4)) : Prop :=
  ∀ y : Hy (V 4), ‖y-x‖ ≺[mac] r ^ (0.05:ℝ) → ‖f y‖ ≺[far] r

variable {f : Hy Fabric} {x y : Hy (V 4)}

lemma Calm.shift (h : Calm f x) (hy : ‖y-x‖ ≺[mac] r ^ (0.05:ℝ)) : Calm f y :=
  fun _ hm => h _ (hm.vtrans hy)

lemma Calm.self (h : Calm f x) : ‖f x‖ ≺[far] r :=
  h _ (by simp only [sub_self,norm_zero]; tempo [])

omit [Zoom] [Depth] [Early] [Slow] [Deep] in
lemma lip_seg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x y : Hy E} {f : Hy (E → F)}
    {β : Budget} {A : Hy ℝ}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[β] A) :
    ‖f x - f y‖ ≲[β] A * ‖x-y‖ := by
  obtain ⟨C,c,-,b⟩ := β.uniform (· ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z‖)
    (fun _ => A) fun _ hz => (h _ hz).2
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  have e : Ev (‖f x - f y‖ ≤ (C * |A|) * ‖x-y‖) :=
    filter_all _ => (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le ¡hd
      (fun z hz => (le_abs_self _).trans ((¡b) z hz))
      (right_mem_segment ..) (left_mem_segment ..)
  ugrow [e,c]

omit [Zoom] [Depth] [Early] [Slow] [Deep] in
lemma cheap {a b s t : Hy ℝ} {p : Hy (ℝ → ℝ)}
    (h : Ev (Rate a b p)) (hs : Stop a b s) (ht : Stop a b t) :
    ∃ u : Hy ℝ, Stop s t u ∧ (t-s)*p u ≲ charge a b p := by
  have e : Ev (∃ u ∈ uIcc s t, 0 ≤ p u ∧ |t-s| * p u ≤ charge a b p) := by
    filter_upwards [h,hs,ht] with _ h hs ht
    obtain ⟨u,hu,hm⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc (h.part hs ht).cont
    have nn := (h.part hs ht).nn _ hu
    refine ⟨u,hu,nn,?_⟩
    rw [← charge_const]
    exact ((Rate.const _ _ nn).mono (h.part hs ht) (fun _ hx => hm hx)).trans (h.part_le hs ht)
  obtain ⟨u,hu⟩ := ev_exists.mp e
  exact ⟨u,hu.left,by ugrow [hu.right]⟩

abbrev Heavy (f : Hy Fabric) := Remainder far r (r ^ (1.5:ℝ)) f

lemma Heavy.lip (h : Heavy f) (hy : Solid y) (hxy : ‖x-y‖ ≺[mac] 1) :
    ‖f x - f y‖ ≲[far] ‖x-y‖ := by
  refine (lip_seg (A := 1) ?_).trans (by ugrow [])
  intro z hz
  have hs := hy.perturb (on_segment hz hxy)
  refine ⟨filter_all _ => ((¡(h.cd 1)) _ ¡(hs.nz)).differentiableAt (by simp),?_⟩
  exact ((h.cost hs (mac_subp.trans (subp_poly.trans poly_far))).fder
    (r_pos.mono (·.ne'))).value.trans (by ugrow [])

private lemma symmetric_stop {u v d : Hy ℝ} (hd : Ev (0 < d)) (h : v-u ≺ d) :
    Stop (u-d) (u+d) v :=
  (show Ev (|v-u| ≤ d) by ugrow [hd,h]).mono fun h =>
    let ⟨l,r⟩ := abs_le.mp h; mem_uIcc_of_le (by linarith) (by linarith)

private lemma slide_calm (h : Heavy f) (hx : Solid x)
    {q : Hy (ℝ → ℝ)} {u : Hy ℝ} (hx0 : Ev (x 0 = u))
    (hc : Ev (Continuous q))
    (hq : ∀ y : Hy (V 4), ‖y-x‖ ≺[mac] 1 → ‖f y‖ ≲[mac] q (y 0))
    (ht : slide (r ^ (0.05:ℝ)) (fun v => (q v)^2) u ≺[far] r^3) :
    Calm f x := by
  intro y hy
  let d : Hy ℝ := r ^ (0.05:ℝ)
  let a : Hy ℝ := u-d
  let b' : Hy ℝ := u+d
  let c : Hy ℝ := charge a b' (fun v => (q v)^2)
  change c ≺[far] r^3 at ht
  let l : Hy ℝ := Real.sqrt (|c| / r) + r^2
  have hl : l ≺[far] r ∧ c ≺[far] l*r^2 := by unfold l; tempo [ht]
  have h0 : y 0 - u ≺[mac] d := by
    have e : Ev (y 0 - u = y 0 - x 0) := hx0.mono fun e => by rw [e]
    unfold d; ugrow [hy,e,time_sub y x]
  have d0 : Ev (0 < d) ∧ r ≲ d := by unfold d; tempo []
  have e1 : Ev (y 0 + l - u = y 0 - u + l) := .of_forall (by intro; ring)
  have rate : Ev (Rate a b' (fun v => (q v)^2)) :=
    hc.mono fun hc => ⟨(hc.pow _).continuousOn,fun _ _ => sq_nonneg _⟩
  obtain ⟨v,hv,hqv⟩ := cheap (s := y 0) (t := y 0 + l) rate
    (symmetric_stop d0.1 (by ugrow [h0])) (symmetric_stop d0.1 (by ugrow [h0,e1,hl,d0]))
  have hl' := stop_bound hv
  simp only [add_sub_cancel_left] at hl' hqv
  change l * (q v)^2 ≲ c at hqv
  let z : Hy (V 4) := y + (v - y 0) • Pi.single 0 1
  have bz : ‖z-y‖ ≺[far] r := by
    simp only [z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    ugrow [hl',hl]
  have b0 : ‖z-y‖ ≺[mac] 1 := by tempo [bz]
  have y0 : ‖y-x‖ ≺[mac] 1 := by tempo [hy]
  have hz := hq z (b0.vtrans y0)
  have e : Ev (q (z 0) = q v) := .of_forall (by simp [z])
  have tri : Ev (‖f y‖ ≤ ‖f y - f z‖ + ‖f z‖) := .of_forall (norm_le_norm_sub_add ..)
  tempo [tri,(h.lip (hx.perturb y0) b0).vsymm,bz,hz,e,hqv,hl]

variable {s t : Hy ℝ} {z : Hy (ℝ → V 4)}

/-- Time payment for bad points (where a spike of the corrective
remainder is possible). We allow buffers of negative powers of r in
costs attached to such points. -/
lemma Heavy.tax (h : Heavy f) (w : Voyage s t z) (l : t-s ≺[mac] 1) :
    ∃ m : Hy (ℝ → ℝ), Bill far (r ^ (0.04:ℝ)) s t m ∧
      ∀ u : Hy ℝ, Stop s t u → ¬ Calm f (z u) → r ^ (-0.01:ℝ) ≲[far] m u := by
  obtain ⟨R,_,hw⟩ := w.band l
  obtain ⟨q,hq,hm,hd⟩ := h.band (mac_subp.trans (subp_poly.trans poly_far)) w hw 0
  let d : Hy ℝ := r ^ (0.05:ℝ)
  have hl : Ev (-(R/2) ≤ R/2) := by ugrow [hw.pos]
  have hs : Stop (-R) R (-(R/2) - d) ∧ Stop (-R) R (R/2 + d) := by
    have e : Ev (0 ≤ d ∧ d ≤ R/2) := by unfold d; tempo [hw.size,hw.pos]
    constructor <;>
      exact e.mono fun h => mem_uIcc_of_le (by linarith [h.1,h.2]) (by linarith [h.1,h.2])
  have hu {u} (hu : Stop s t u) : Stop (-(R/2)) (R/2) u :=
    (hw.clock hu).mono fun h =>
      let ⟨l,r⟩ := abs_le.mp h; mem_uIcc_of_le (by linarith) (by linarith)
  have g := ((hm.part hs.1 hs.2).sliding hl (by unfold d; tempo [])
    (hq.left.mono fun h => h.pow _) (.of_forall fun _ => sq_nonneg _)).part
      (hu stop_left) (hu stop_right)
  refine ⟨_,g.scale (r ^ (-3.01:ℝ)) (by unfold d; tempo []),fun _ hu bad => ?_⟩
  by_contra low
  refine bad (slide_calm h (w.solid hu) (w.time hu) hq.left
    (fun y hy => (hd _ y hu hy).value) ?_)
  unfold d at low
  tempo [low]

lemma Heavy.exceptional {A : Hy ℝ} {p q : Hy (ℝ → ℝ)}
    (h : Heavy f) (w : Voyage s t z) (hq : Bill subp A s t q)
    (hp : ∀ u : Hy ℝ, Stop s t u →
      p u ≲[subp] q u ∨ (¬ Calm f (z u) ∧ p u ≲[far] r ^ (-0.005:ℝ) * A)) :
    Settles subp A s t p := by
  intro hc
  refine pay_locally le_rfl w.length hc ?_
  intro u v hu hv l
  obtain ⟨m,hm,low⟩ := h.tax (w.part hu hv) l
  have hm : Bill subp 1 u v m := hm.slack (by tempo [])
  refine (hq.part hu hv).charging (hm.scale A (by ugrow [])) (rate_sub hc hu hv) ?_
  intro t ht
  rcases hp t (stop_part hu hv ht) with p|⟨bad,p⟩
  · exact Or.inl p
  · right; tempo [low t ht bad,p]

end
end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
