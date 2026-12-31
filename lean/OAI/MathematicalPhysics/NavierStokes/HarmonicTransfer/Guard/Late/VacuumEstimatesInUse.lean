module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.VacuumEstimatesForMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Exposure
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Guard.Late

open Analysis.AsymptoticField Set Slot
open scoped FastPack

open Zoom

section

variable [Scale] [Params]

/-- Region assumptions along a path drawn through the shell. Here `v` may be
the whole exterior model including incident and singular fields. Only crude
bounds on the change from `b` are required. After the ramp we also ask
that we are not inside the small issued pocket core (we allow starting
with open time endpoint). -/
structure SafeAt (v b : Body) (film : 𝓡 → Set AsymptoticVector3) (m : ℕ)
    (s : 𝓡) (x : AsymptoticVector3) : Prop where
  times : s ∈ Icc (1 - t0) Slot.last
  vacuum : x ∉ film s
  issued : phi (-1) < s → ‖Bore.rb m‖ ≤ ‖rStar⁻¹ • (x - center s)‖
  pre : s ≤ 1 → VGap v b (scalePowerNorm 0.9) s x
  vel : ‖v s x - b s x‖ ≤ scalePowerNorm 0.9
  der : VGap v b (scalePowerNorm 1.9) s x

end

/-! ## Differentiating the frame laws -/

section Grad

open Metric

variable [Scale]

private theorem cap_eq : cap = closedBall 0 (Real.exp (-0.21)) :=
  Set.ext fun _ => mem_closedBall_zero_iff.symm

variable [Params]

theorem grad_localLab (b t x d) :
    dirDerivWithin univ d (localLab b t) x =
      hStar • dirDerivWithin univ d (b (slot t)) (rStar • x) := by
  have eq := dirDerivWithin_on_affine (b (slot t)) 0 rStar x d
  simp only [zero_add] at eq
  unfold localLab
  rw [dirDerivWithin_smul_post, eq, ← mul_smul, vStar, inv_div, div_mul_cancel₀ _ rStar_pos.ne']

theorem grad_wind (b s x d) :
    dirDerivWithin univ d (wind b s) x =
      rate • dirDerivWithin univ d (b (phi s)) (put s x) := by
  unfold wind put
  rw [dirDerivWithin_smul_post, dirDerivWithin_add_const,
    dirDerivWithin_on_affine, ← mul_smul, div_rate]

end Grad

/-! ## Pre-emission: advancement with a logarithmic clock -/

section Advance

variable [Scale] [Params] [FarApart]
  {v b : Body} {F : 𝓡 → Set AsymptoticVector3} {dry : Bore.Flow} {m : ℕ}

private abbrev slack := Real.exp (-0.01)

private theorem slow (h : Sound b F dry)
    {s x} (hs : SafeAt v b F m s x) (hlt : s ≤ cut) :
    let M := slack * ‖(s - 1)⁻¹‖
    1 ≤ M ∧ ‖v s x‖ ≤ M ∧ ∀ d, ‖dirDerivWithin univ d (v s) x‖ ≤ M * ‖d‖ := by
  intro M
  have ha := hlt.trans_lt cut_lt
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr ha.ne)
  have he : scalePowerNorm 0.9 ≤ M := by
    have hw : ‖s - 1‖ ≤ ‖t0‖ := by
      rw [norm_sub_rev]
      exact norm_mono (sub_nonneg.mpr ha.le) (sub_le_comm.mp hs.times.1)
    unfold M
    trop [hn, hw]
  refine ⟨(show 1 ≤ scalePowerNorm 0.9 by trop []).trans he, ?_⟩
  have hgap := (hs.pre ha.le).weaken he
  have eq := smul_inv_smul₀ rStar_pos.ne' x
  have hj := h.long (x := rStar⁻¹ • x) (term_old ⟨hs.times.1, hlt⟩)
    (by rw [eq, slot_term]; exact hs.vacuum)
  rw [cap_eq] at hj
  refine ⟨um_pass hgap.1 ?_, fun d => um_pass (hgap.2 d) ?_⟩ <;> unfold M
  · have hv := hj.norm
    rw [localLab, eq, slot_term, term, norm_smul] at hv
    trop [hn, hv]
  · have hd := (hj.dirDerivWithin_ball (Real.exp_pos _) d).norm
    rw [grad_localLab, eq, slot_term, term, norm_smul] at hd
    trop [hn, hd]

/-- Calm and slow drift through any interval before the pulse. -/
theorem Sound.advance (h : Sound b F dry)
    {I : Set 𝓡} [hc : OrdConnected I] {x : CCurve AsymptoticVector3}
    (track : x.Tracks I 1 v)
    (through : ∀ s ∈ I, SafeAt v b F m s (x s))
    (old : ∀ s ∈ I, s ≤ cut) :
    x.Calm I 1 v 1 ∧
    ∀ s ∈ I, ∀ t ∈ I, ‖x t - x s‖ < 1 := by
  have bounds := fun s hs => slow h (through s hs) (old s hs)
  -- The logarithmic clock absorbs the velocity and gradient costs.
  let g (s : 𝓡) := clog (s - 1)
  have hn s (hs : s ∈ I) : s - 1 ≠ 0 := sub_ne_zero.mpr ((old s hs).trans_lt cut_lt).ne
  have hg : NearlyInternalOn g I := (NearlyInternalOn.id.sub (.const _)).clog hn
  have span s t : ‖g t - g s‖ ≤ 1 := um_sub (norm_clog_le _) (norm_clog_le _)
  have pos s (hs : s ∈ I) := norm_pos_iff.mpr (inv_ne_zero (hn s hs))
  have d s (hs : s ∈ I) : HasDerivAt g (s - 1)⁻¹ s := by
    simpa only [mul_one] using!
      (hasDerivAt_clog (hn s hs)).comp s ((hasDerivAt_id' s).sub_const 1)
  constructor
  · intro s hs t ht y hy
    rw [one_mul]
    have sub := hc.uIcc_subset hs ht
    refine (hy.ni.small_gronwall_rate (R := slack) (hg.mono sub) hy.deriv
      (fun _ hu => (d _ (sub hu)).hasDerivWithinAt)
      ?_ (fun _ _ => span ..) (by trop) (by trop)).1
    intro u hu
    obtain ⟨lo, -, bound⟩ := bounds u (sub hu)
    refine ⟨pos _ (sub hu), um_pass
      ((hy.err u hu).trans (mul_le_mul_of_nonneg_right lo (norm_nonneg _))) ?_⟩
    simpa only [dirDerivWithin_univ, clin] using bound (y u)
  · intro s hs t ht
    refine (track.ni.compare_rate hc hg track.deriv
      (fun _ hu => (d _ hu).hasDerivWithinAt) (B := slack) ?_ hs ht).trans_lt
      (by trop [span s t])
    intro u hu
    obtain ⟨lo, vel, -⟩ := bounds u hu
    exact ⟨pos _ hu, um_pass ((track.err u hu).trans lo) vel⟩

end Advance

/-! ## Moving to the receiving clock and aperture lengths -/

section Ride

variable [Scale] [Params] {I J : Set 𝓡} {x : CCurve AsymptoticVector3}

/-- Change both time and position (for variation we only change time). -/
def ride (x : CCurve AsymptoticVector3) := shift (boosted rStar⁻¹ x)

theorem put_ride (x s) : put s (ride x s) = x (phi s) := by
  simp only [add_sub_cancel, put, ride, shift, boosted, smul_inv_smul₀ rStar_pos.ne']

theorem ride_d (x s) : (ride x).d s = (emissionTimescale / vStar) • (x.d (phi s) + boost) := by
  simp only [ride, shift, boosted]
  rw [← mul_smul, rate, ← div_rate, mul_inv_cancel_right₀ rStar_pos.ne']

variable {v : Body}

/-- Disturbances still fit after frame change. -/
theorem ride_track [FarApart] (track : x.Tracks I 1 v) (hw : MapsTo phi J I) :
    (ride x).Tracks J Bore.tolerance (wind v) := by
  refine ⟨reg_shift (reg_boosted _ track.toReg) hw, fun s hs => ?_⟩
  rw [ride_d, wind, put_ride, ← smul_sub, add_sub_add_right_eq_sub, norm_smul]
  trop [track.err _ (hw hs)]

theorem shift_linearizes {y : CCurve AsymptoticVector3} (lin : y.Linearizes I 1 (clin v x))
    (hw : MapsTo phi J I) :
    (shift y).Linearizes J Bore.tolerance (clin (wind v) (ride x)) := by
  refine ⟨reg_shift lin.toReg hw, fun s hs => ?_⟩
  rw [clin, ← dirDerivWithin_univ, grad_wind, put_ride, dirDerivWithin_univ]
  change ‖rate • y.d _ - rate • clin v x (phi s) (y (phi s))‖ ≤
    Bore.tolerance * ‖y (phi s)‖
  rw [← smul_sub, norm_smul]
  trop [lin.err _ (hw hs)]

/-- Variation growth factor on returning to slot units. -/
theorem calm_of_ride {M} (h : (ride x).Calm J Bore.tolerance (wind v) M)
    (hw : MapsTo psi I J) : x.Calm I 1 v M := by
  intro s hs t ht y lin
  have sub : MapsTo phi (uIcc (psi s) (psi t)) (uIcc s t) := by
    intro u hu
    simpa only [phi_psi] using phi_mono.mapsTo_uIcc hu
  simpa only [shift, phi_psi] using
    h _ (hw hs) _ (hw ht) (shift y) (shift_linearizes lin sub)

end Ride

/-! ## Hearing the vacuum branch along a path -/

section Echo

variable [Scale]

/-- The boosted-frame reference on the exterior. -/
def uniform : Body := fun _ _ => emissionTimescale • U • asymptoticUnitVec 2

private theorem gap_jet {v w : Body} {s x} (hd : DifferentiableAt 𝓡 (w s) x)
    (hj : JetBound cap (v s - w s) x (Real.exp (-9))) : VGap v w Bore.tolerance s x := by
  rw [cap_eq] at hj
  exact VGap.of_jetNorm_sub hj hd (Real.exp_pos _) (by trop []) (by trop [])

variable [Params]

/-- A ride through emission. -/
structure Passage (v b : Body) (F : 𝓡 → Set AsymptoticVector3) (dry : Bore.Flow)
    (m : ℕ) (x : CCurve AsymptoticVector3) (I : Set 𝓡) : Prop where
  sound : Sound b F dry
  transit : Bore.Transit m dry
  reg : RegularOn dry Bore.region
  size {p} : p ∈ Bore.region → ‖dry p‖ ≤ ‖emissionTimescale‖ ^ 3
  times : I ⊆ now
  track : x.Tracks I Bore.tolerance (wind v)
  through : ∀ s ∈ I, SafeAt v b F m (phi s) (put s (x s))

namespace Passage

variable [FarApart]
  {v b : Body} {F : 𝓡 → Set AsymptoticVector3} {dry : Bore.Flow} {m : ℕ}
  {x : CCurve AsymptoticVector3} {I : Set 𝓡} (p : Passage v b F dry m x I) {s : 𝓡}

include p

private theorem wind_gap (hs : s ∈ I) : VGap (wind v) (wind b) Bore.tolerance s (x s) := by
  constructor
  · rw [wind, wind, ← smul_sub, add_sub_add_right_eq_sub, norm_smul]
    trop [(p.through s hs).vel]
  · intro d
    rw [grad_wind, grad_wind, ← smul_sub, norm_smul]
    trop [(p.through s hs).der.2 d]

private theorem inner_gap (hs : s ∈ I) (hb : x s ∈ Bore.bore)
    (hj : JetBound cap (fun y => wind b s y - dry (s, y)) (x s) (Real.exp (-9))) :
    (s, x s) ∈ Bore.region ∧
    VGap (wind v) (Function.curry dry) Bore.tolerance s (x s) := by
  have hin : (s, x s) ∈ Bore.region := ⟨now_slow (p.times hs), hb⟩
  refine ⟨hin, (p.wind_gap hs).trans (gap_jet ?_ hj)⟩
  exact (p.reg.diff.differentiableAt (Bore.op_region.mem_nhds hin)).comp _
    (differentiableAt_const _ |>.prodMk differentiableAt_id)

private theorem outer_gap (hs : s ∈ I)
    (hj : JetBound cap (payload b s) (x s) (Real.exp (-9))) :
    VGap (wind v) uniform Bore.tolerance s (x s) := by
  refine (p.wind_gap hs).trans (gap_jet (differentiableAt_const _) ?_)
  simpa only [show wind b s - uniform s = payload b s by
    funext y; simp [uniform, boost_wind]]

/-- Uniform velocity bound, whichever branch applies. -/
private theorem speed (hs : s ∈ I) : ‖x.d s‖ ≤ Real.exp 4 := by
  refine um_pass ((p.track.err _ hs).trans (by trop [])) ?_
  obtain ⟨f, -, test⟩ := p.sound.echo
  have h := test s (p.times hs) _ (p.through _ hs).vacuum
  rcases lt_or_ge (f (s, x s)) 0 with l | l
  · obtain ⟨-, hb, hj⟩ := h.2.1 l
    obtain ⟨hin, hgap⟩ := p.inner_gap hs hb hj
    refine um_pass (hgap.1.trans (by trop [])) ?_
    exact (p.size hin).trans (by trop [])
  · refine um_pass ((p.outer_gap hs (h.2.2 l)).1.trans (by trop [])) ?_
    rw [uniform, norm_smul, norm_smul, norm_asymptoticUnitVec]
    trop []

variable [hc : OrdConnected I]

/-- Drift in aperture lengths. -/
theorem drift {t} (hs : s ∈ I) (ht : t ∈ I) : ‖x t - x s‖ ≤ Real.exp 4 := by
  have sub := hc.uIcc_subset hs ht
  have g := p.track.toReg.mono sub
  exact (g.ni.norm_sub_le' g.deriv (fun _ hu => p.speed (sub hu))).trans
    (by trop [now_norm (p.times hs), now_norm (p.times ht)])

/-- The audible branch can be fixed through the whole passage. -/
theorem classify :
    (∀ s ∈ I, (s, x s) ∈ Bore.region ∧
      VGap (wind v) (Function.curry dry) Bore.tolerance s (x s)) ∨
    (∀ s ∈ I, VGap (wind v) uniform Bore.tolerance s (x s)) := by
  obtain ⟨f, hf, test⟩ := p.sound.echo
  have echo := fun s hs => test s (p.times hs) _ (p.through _ hs).vacuum
  by_cases h : ∀ s ∈ I, 0 ≤ f (s, x s)
  · exact .inr fun s hs => p.outer_gap hs ((echo s hs).2.2 (h s hs))
  push Not at h
  obtain ⟨t, ht, ht'⟩ := h
  -- The passage stays central, so we have an NI test throughout.
  have hx := ((echo t ht).2.1 ht').1
  have nf : NearlyInternalOn (fun s => f (s, x s)) I :=
    hf.comp (NearlyInternalOn.id.prod p.track.ni) (fun _ hs =>
      ⟨p.times hs, um_pass ((p.drift ht hs).trans (by trop [])) hx, (p.through _ hs).vacuum⟩)
  refine .inl fun s hs => ?_
  have l : f (s, x s) < 0 := by
    refine lt_of_not_ge fun hp => ?_
    have sub := hc.uIcc_subset ht hs
    obtain ⟨u, hu, e⟩ := (nf.mono sub).ivt (mem_uIcc_of_le ht'.le hp)
    exact (echo _ (sub hu)).1 e
  obtain ⟨-, hb, hj⟩ := (echo s hs).2.1 l
  exact p.inner_gap hs hb hj

end Passage

end Echo

/-! ## Transit through the late vacuum -/

section Motion

private theorem calm_local [Scale] {x : CCurve AsymptoticVector3} {v : Body}
    {I : Set 𝓡} [hc : OrdConnected I] {ε M} (hM : 1 ≤ M)
    (h : ∀ a b : 𝓡, a < b → Icc a b ⊆ I → x.Calm (Icc a b) ε v M) :
    x.Calm I ε v M := by
  intro s hs t ht y hy
  rcases eq_or_ne s t with rfl | hne
  · exact le_mul_of_one_le_left (norm_nonneg _) hM
  have hi : x.Calm (uIcc s t) ε v M := h _ _ (min_lt_max.mpr hne) (hc.uIcc_subset hs ht)
  exact hi _ left_mem_uIcc _ right_mem_uIcc y hy

section

variable [Scale] [Params]
  {v b : Body} {F : 𝓡 → Set AsymptoticVector3} {dry : Bore.Flow} {m : ℕ}
  {x : CCurve AsymptoticVector3} {I : Set 𝓡}

/-- Through a genuine post-ramp segment, clearance extends to the switch. -/
private theorem Passage.away (p : Passage v b F dry m x I)
    {a c} (hlt : a < c) (h : Icc a c ⊆ I ∩ Ici (-1)) :
    ∀ s ∈ Icc a c, ‖Bore.rb m‖ ≤ ‖x s‖ := by
  have ha := h (left_mem_Icc.mpr hlt.le)
  have aux (s) (hs : s ∈ Ioc a c) : ‖Bore.rb m‖ ≤ ‖x s‖ := by
    have hi := (h (Ioc_subset_Icc_self hs)).1
    have hp : -1 < s := lt_of_le_of_lt ha.2 hs.1
    have hm := (p.through s hi).issued (phi_strictMono hp)
    rwa [put, add_sub_cancel_left, inv_smul_smul₀ rStar_pos.ne'] at hm
  have sub : closure (Ioc a c) ⊆ I := by
    rw [closure_Ioc hlt.ne]
    exact h.trans inter_subset_left
  rw [← closure_Ioc hlt.ne]
  exact fun _ hs => le_on_closure aux continuousOn_const (p.track.ni.continuousOn.norm.mono sub) hs

variable [hc : OrdConnected I]

variable [FarApart]

/-- Through an emission-time passage, in receiving coordinates.
Transfer stability of the dry model on the inner side (separately
through ramp and post-ramp); on the other side compare to
constant velocity. -/
private theorem Passage.calm (p : Passage v b F dry m x I) :
    x.Calm I Bore.tolerance (wind v) (Real.exp 200) := by
  rcases p.classify with h | h
  · have gap := fun s hs => (h s hs).2
    have track := p.track.vgap gap
    suffices calm : x.Calm I Bore.tolerance (Function.curry dry) (Bore.growth * Bore.growth) by
      exact (calm.vgap fun s hs => (gap s hs).symm).weaken le_rfl (by trop [])
    have hm : 1 ≤ Bore.growth := by trop []
    refine CCurve.Calm.split (b := -1) (calm_local hm ?_) (calm_local hm ?_) hm hm
    · intro a c hlt sub
      exact p.transit.pre (fun s hs => (h s (sub hs).1).1)
        (sub (right_mem_Icc.mpr hlt.le)).2 (track.mono (sub.trans inter_subset_left))
    · intro a c hlt sub
      have track' := track.mono (sub.trans inter_subset_left)
      exact p.transit.post {
        inside := fun s hs => (h s (sub hs).1).1
        late := fun _ hs => (sub hs).2
        smooth := track'.toReg
        err := fun s hs _ => track'.err s hs
      } (p.away hlt sub)
  · suffices calm : x.Calm I Bore.tolerance uniform 1 by
      exact (calm.vgap fun s hs => (h s hs).symm).weaken le_rfl (by trop [])
    intro s hs t ht y hy
    have gap : Bore.tolerance * ‖s - t‖ < 1 := by
      trop [now_norm (p.times hs), now_norm (p.times ht)]
    have e : clin uniform x = clin 0 x := by unfold uniform; funext u d; simp [clin]
    rw [e] at hy
    exact x.calm_zero (by trop) gap _ left_mem_uIcc _ right_mem_uIcc y hy

/-- Same in slot units. -/
private theorem Sound.receive (h : Sound b F dry)
    {Cap averaged slide quiet} (hd : Bore.Sheltered m dry Cap averaged slide quiet)
    (track : x.Tracks I 1 v)
    (through : ∀ s ∈ I, SafeAt v b F m s (x s))
    (late : ∀ s ∈ I, cut ≤ s) :
    x.Calm I 1 v (Real.exp 200) ∧
    ∀ s ∈ I, ∀ t ∈ I, ‖x t - x s‖ < 1 := by
  let J := phi ⁻¹' I
  have : OrdConnected J :=
    ⟨fun _ ha _ hb _ hs => hc.out ha hb ⟨phi_mono hs.1, phi_mono hs.2⟩⟩
  have hw : MapsTo psi I J := fun s hs => show phi (psi s) ∈ I by simpa
  have p : Passage v b F dry m (ride x) J := {
    sound := h
    transit := hd.toTransit
    reg := hd.reg
    size := hd.size
    times := by
      intro s hs
      rw [← psi_phi s]
      exact psi_now ⟨late _ hs, (through _ hs).times.2⟩
    track := ride_track track fun _ h => h
    through := fun s hs => by rw [put_ride]; exact through _ hs
  }
  refine ⟨calm_of_ride p.calm hw, fun s hs t ht => ?_⟩
  rw [← phi_psi s, ← phi_psi t, ← put_ride, ← put_ride,
    put, put, add_sub_add_comm, center_sub_center, phi_sub_phi, ← smul_sub]
  refine um_add_lt ?_ ?_
  · rw [norm_smul, norm_boost]
    trop [now_norm (p.times (hw hs)), now_norm (p.times (hw ht))]
  · rw [norm_smul]
    trop [p.drift (hw hs) (hw ht)]

/-- Combined with pre-pulse: transit through late vacuum. -/
private theorem Sound.motion (h : Sound b F dry)
    {Cap averaged slide quiet} (hd : Bore.Sheltered m dry Cap averaged slide quiet)
    (track : x.Tracks I 1 v)
    (through : ∀ s ∈ I, SafeAt v b F m s (x s)) :
    x.Calm I 1 v (Real.exp 1000) ∧
    ∀ s ∈ I, ∀ t ∈ I, ‖x t - x s‖ < 1 := by
  obtain ⟨ac, ax⟩ := h.advance (I := I ∩ Iic cut) (track.mono inter_subset_left)
    (fun s hs => through s hs.1) (fun _ hs => hs.2)
  obtain ⟨rc, rx⟩ := h.receive hd (I := I ∩ Ici cut) (track.mono inter_subset_left)
    (fun s hs => through s hs.1) (fun _ hs => hs.2)
  refine ⟨(ac.split rc le_rfl (by trop [])).weaken le_rfl (by trop []), ?_⟩
  have mix {s t} (hs : s ∈ I) (ht : t ∈ I) (a : s ≤ cut) (b : cut ≤ t) :
      ‖x t - x s‖ < 1 := by
    have hc' := hc.out hs ht ⟨a, b⟩
    exact um_trans_lt (rx _ ⟨hc', le_rfl⟩ t ⟨ht, b⟩) (ax s ⟨hs, a⟩ _ ⟨hc', le_rfl⟩)
  intro s hs t ht
  rcases le_total s cut with a | a <;> rcases le_total t cut with b | b
  · exact ax _ ⟨hs, a⟩ _ ⟨ht, b⟩
  · exact mix hs ht a b
  · rw [norm_sub_rev]; exact mix ht hs b a
  · exact rx _ ⟨hs, a⟩ _ ⟨ht, b⟩

end

end Motion

/-! ## From speeds to guards -/

open JoinedLayer ChamberSolution

open Slot Transfer

section Drift

private theorem in_view [Scale] [Params] [FarApart] {s x}
    (h : switchTime < s → SeePole s x) : Unoccluded s x := by
  rcases le_or_gt s 1 with hs | hs
  · exact .inl hs
  exact .inr (lt_trans (by trop []) (h (switchTime_lt_one.trans hs)))

private theorem issued [Scale] [Params] [FarApart] {s x} (h : SeePole s x) :
    ‖Bore.rb (2 * Ex.cap)‖ ≤ ‖rStar⁻¹ • (x - center s)‖ := by
  unfold SeePole at h
  rw [norm_smul]
  apply le_trans (b := ‖rf‖)
  · rw [Bore.rb, Bore.jp, rf, norm_cpowN, norm_cpowN, Real.exp_le_exp]
    unfold Ex.cap
    push_cast
    separate
  · trop [h]

public theorem drift :
    WStep (FarApart Exposure PromptSet Recorded FromArchive Parking Guard.Shell
      Bore.DryLaw Speeds) (: Drift) := by
  filter_upwards
  intros
  constructor
  intro a c x hac sub track path
  have lo : toll ≤ 1 := by trop []
  have safe : ∀ s ∈ Icc a c, SafeAt Keel.v
      (fun s => (Annals.layer Final.prompt).b (s, 0)) (wall Final.prompt 0)
      (2 * Ex.cap) s (x s) := by
    intro s hs
    obtain ⟨arena, vac, see⟩ := path s hs
    have when := sub hs
    rw [Exposure.late s when] at vac
    obtain ⟨vel, der, pre⟩ := Shell.tail
      ⟨Parking.time.2.trans (entry_seam.le.trans when.1), when.2⟩ arena (in_view see)
    have eq : baseBody s = (Annals.layer Final.prompt).b (s, 0) := by
      rw [baseBody, Recorded.body, (FromArchive.shows.agrees
        (second_hours (joint_second when))).base]
      rfl
    refine ⟨when, vac, fun h => issued (see h), fun h => ?_, ?_, ?_⟩ <;>
      simp only [VGap, ← eq]
    · exact (pre h).weaken (by trop [])
    · exact vel.trans (by trop [])
    · exact der.weaken (by trop [])
  obtain ⟨calm, step⟩ := Sound.motion (Speeds.sound PromptSet.ok)
    Bore.DryLaw.sheltered (track.weaken lo) safe
  exact ⟨step _ (left_mem_Icc.mpr hac), calm.weaken lo (by trop [])⟩

end Drift

/-! ## The plate -/

section

open Metric Bore.DryFlow

public theorem light :
    WStep (FarApart PlateApprox Bore.DryLocal) (: Light) := by
  filter_upwards
  intros
  constructor
  intro s hs x hx
  let P := closedBall (0 : AsymptoticVector3) (Real.exp (-1))
  have hm : MapsTo (Rc⁻¹ • ContinuousLinearMap.id 𝓡 AsymptoticVector3) P
    {v | ‖v‖ ≤ PhysicalExtension.depth} := by
    intro v hv
    change ‖Rc⁻¹ • v‖ ≤ _
    rw [norm_smul, Bore.depth_eq]
    trop [mem_closedBall_zero_iff.mp hv]
  rw [← sub_add_cancel (plate s) (column s)]
  have col := (JetBound.const Rc).smul
    ((Bore.DryLocal.jet (arena_region hs hx)).comp_linear (x := x) _ hm)
  exact ((PlateApprox.jet s hs x hx).add col).mono (by trop [])

variable [Scale]

private theorem life_now : life ⊆ now := Icc_subset_Icc begin_le le_rfl

private theorem zero_heart : (0 : AsymptoticVector3) ∈ heart := by
  have tiny : ‖kd⁻¹ ^ 2 / 1000‖ < ‖(1 / 2 : 𝓡)‖ := by trop []
  refine ⟨?_, by rw [norm_zero]; trop []⟩
  rw [area_eq_zero.mpr ⟨rfl, rfl⟩, sub_pos]
  exact col_lt (by norm_num) tiny

variable [Params]

private theorem arena_heart {s x} (hs : s ∈ life) (hx : x ∈ arena) :
    Rc⁻¹ • x ∈ heart := by
  have htr := Bore.bore_tradius (arena_region hs hx).2
  refine ⟨hx.1.trans_lt (sub_lt_sub_left ?_ _), ?_⟩
  · exact div_lt_div_of_pos_left (pow_pos (inv_pos.mpr (cpowN_pos _)) _)
      (by norm_num) (by norm_num)
  · rw [Bore.norm3]
    exact max_le (htr.trans (by trop [])) (hx.2.trans (by trop []))

variable [FarApart]

private theorem put_small {s X} (hs : s ∈ now) (hx : X ∈ heart) :
    JetBound (width X) (fun Y => Rc⁻¹ • put s Y) X 1 := by
  have j : JetBound (width X) (fun y => y) X edge := JetBound.id hx.2 fun v hv => by
    rcases hv with h | h
    · exact (show ‖v‖ ≤ Real.exp _ from h).trans (by trop [])
    · exact h.1.trans (by trop [])
  refine ((JetBound.const Rc⁻¹).smul ((JetBound.const (center (phi s))).add
    ((JetBound.const rStar).smul j))).mono ?_
  rw [norm_center, phi, add_sub_cancel_left]
  trop [now_norm hs]

variable [Capacity] [Stress] [Event] [Bore.DryFlow]

omit [FarApart] in
private theorem reading (s X) :
    plate s (Rc • X) - column s (Rc • X) =
      Rc • (wind combo s X - dry (s, X)) +
        Nscl⁻¹ • regular (phi s) (put s X) := by
  have ep : center (phi s) + Nscl⁻¹ • Rc • X = put s X := by
    rw [← mul_smul, mul_comm _ Rc, ← div_eq_mul_inv]
    rfl
  simp only [plate, column, inv_smul_smul₀ Rc_pos.ne', ep, wind]
  rw [smul_sub, ← mul_smul, velocity_factor]
  simp only [smul_add]
  abel

/-- For the plate, test on arena and at zero. In either case
we are using a combined reading on the core. Re-coordinate
the emission estimate, adding in the regular polynomial. -/
private theorem plate_of_clear [HarmCol] {b : Body} (hb : Clear b dry)
    (matchAt : ∀ s ∈ now, combo (phi s) = b (phi s))
    (cost : ∀ s ∈ now, ‖Event.H (phi s)‖ ≤ Program.cost) :
    PlateApprox := by
  have aux (s x) (P : Set AsymptoticVector3) (hs : s ∈ now) (hx : Rc⁻¹ • x ∈ heart)
      (sub : MapsTo (fun v => Rc⁻¹ • v) P (width (Rc⁻¹ • x))) :
      JetBound P (plate s - column s) x (Real.exp (-7)) := by
    let X := Rc⁻¹ • x
    have jet : JetBound (width X) (fun Y => plate s (Rc • Y) - column s (Rc • Y))
        X (Real.exp (-7)) := by
      have hput := put_small hs hx
      have hreg : JetBound (width X) (fun Y => regular (phi s) (put s Y)) X Program.cost := by
        unfold regular regField
        have ev := VJet.cjet_ceval_unit (Event.H (phi s)) hput.norm
        have pull := ev.comp_ball (f := fun Y => Rc⁻¹ • put s Y) hput
        exact pull.mono (cost s hs)
      have eq : wind combo s = wind b s := by funext Y; rw [wind, matchAt s hs]; rfl
      simp_rw [reading, eq]
      exact (((JetBound.const Rc).smul (hb.emission hs hx)).add
        ((JetBound.const Nscl⁻¹).smul hreg)).mono
        (by trop [])
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ Rc_pos.ne'] using!
      jet.comp_linear (x := x) (Rc⁻¹ • ContinuousLinearMap.id 𝓡 AsymptoticVector3) sub
  constructor
  · intro s hs x hx
    refine aux _ _ _ (life_now hs) (arena_heart hs hx)
      (fun v hv => .inl ?_)
    change ‖Rc⁻¹ • v‖ ≤ _
    rw [norm_smul]
    trop [mem_closedBall_zero_iff.mp hv]
  · intro s hs
    refine aux _ _ _ (life_now hs) (by rw [smul_zero]; exact zero_heart)
      (fun v hv => .inr ⟨?_, ?_⟩)
    · rw [norm_smul]
      trop [mem_closedBall_zero_iff.mp hv]
    · rw [smul_zero, area_eq_zero.mpr ⟨rfl, rfl⟩]
      norm_num

end

public theorem plate [HarmCol] :
    WStep (FarApart Recorded PromptSet FromArchive Transfer.Echo Speeds)
      (: PlateApprox) := by
  filter_upwards
  intros
  refine plate_of_clear (Speeds.clear PromptSet.ok) (fun s hs => ?_) (fun s hs => ?_)
  · rw [Recorded.combo]
    exact (FromArchive.shows.agrees (second_hours (now_second hs))).combined
  · exact (Echo.jet _ (now_second hs).2).norm

end HarmonicTransfer.Guard.Late

end

end OAI.MathematicalPhysics.NavierStokes
