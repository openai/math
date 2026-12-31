module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Channel
public import OAI.Analysis.AsymptoticField.Trajectory.Mapper

/-!
# Bore transit theorem for an admitted velocity

An input path first reaches the averaged dynamics as a `Ride`
(the case wholly far away is easy).
`Hot` covered variation along a Ride while the charge ramps up,
or when plate heat is high. Here we handle the remaining case of
interest (`Return`): after startup, outside microscopic radius,
when the plate heat is low. This uses both the second averaging
and the meridian dynamics from `Channel`.

After startup this also leads to passage constraints: if entering
at a room scale, one stays clear of the wall and of a small core;
between visits to the microscopic ball, one stays inside. This
applies even when motion in that ball is not controlled.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

open Function (curry uncurry)

/-! ## Paths through averaging coordinate changes -/

section
variable {p : Trip} {t : 𝓡} {U V : Flow} {q : BX}
variable {r M ε : ℝ}

theorem clin_pd {x : Bike} (hf : RegularAt U (t, x t)) (v) :
    clin (curry U) x t v = pd U (t, x t) v :=
  (clin_eq_dirDerivWithin ..).trans (hf.dirDerivWithin_right _)

theorem Trip.Follows.swap (h : p.Follows U t ε)
    (hv : RegularAt V (p.pt t))
    (he : JetBound (space r) (fun q => U q - V q) (p.pt t) M)
    {ε'} (hr : 1 ≤ r) (hε : ε ≤ ε') (hm : M * r ≤ ε') :
    p.Follows V t ε' := by
  have hu : RegularAt U (p.pt t) := by
    simpa only [sub_add_cancel] using he.reg.add hv
  have g : VGap (curry U) (curry V) ε' t (p.x t) :=
    .of_jetNorm_sub (r := r⁻¹) (A := M) (by rw [← um_box_eq]; exact Asymptotic.CJet.b_slice he)
      (Material.slice (f := curry V) hv).diff (by trop [hr])
      (by trop [he.norm, hr, hm]) (by rwa [div_inv_eq_mul])
  refine ⟨um_trans (h.1.trans hε) g.1,
    um_trans (h.2.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))) ?_⟩
  rw [← clin_pd hu, ← clin_pd hv]
  exact g.lin _

private theorem perturb {f : AsymptoticVector3 → AsymptoticVector3} {x}
    (hf : JetBound {v | ‖v‖ ≤ r⁻¹} f x M) (hr : 0 < r)
    (h₁ : M * r < 1) (h₂ : M * r ^ 2 ≤ 1) :
    (∀ v, ‖dirDerivWithin univ v (fun x => x + f x) x‖ = ‖v‖) ∧
    (∀ v w, ‖dirDerivWithin univ v (dirDerivWithin univ w (fun x => x + f x)) x‖ ≤ ‖v‖ * ‖w‖) := by
  have d (v) : dirDerivWithin univ v (fun x => x + f x) =ᶠ[𝓝 x]
    (fun y => v + dirDerivWithin univ v f y) := by
    filter_upwards [hf.reg.eventually] with y hy
    exact (HasRegularDerivAlongAt.id.add (hy.cdat v)).eqn
  constructor
  · intro v
    rw [(d v).self_of_nhds]
    trop [hr, h₁, hf.norm, (hf.map.dirDerivWithin_ball (inv_pos.mpr hr) v).norm]
  intro v w
  have hd := hf.map.dirDerivWithin_ball (inv_pos.mpr hr) w
  have he := ((HasRegularDerivAlongAt.const w).add (hd.reg.cdat v)).eqn
  rw [zero_add] at he
  rw [dirDerivWithin_congr_near (d w), he]
  trop [hr, h₂, hf.norm, (hd.map.dirDerivWithin_ball (inv_pos.mpr hr) v).norm]

namespace Studio

variable {ι : Type} {s : Studio ι} {S : Set BX}
variable {a b : ℝ}

/-- The trip in averaged coordinates. -/
def shift (s : Studio ι) (p : Trip) : Trip :=
  ⟨p.x.map (curry s.lift), p.x.push (curry s.lift) p.y⟩

theorem Sound.smooth (hs : s.Sound S) {I} (hp : Smooth p I)
    (h : ∀ t ∈ I, p.pt t ∈ S) : Smooth (s.shift p) I := by
  have r : Push.Regular (curry s.lift) I p.x := ⟨S, hs.isOpen, hs.reg_lift, h⟩
  exact ⟨hp.span, hp.rx.map r, hp.rx.push r hp.ry⟩

theorem Price.jacobian (hp : s.Price q r a b) (hs : s.Sound S)
    (h : b * r ^ 2 < 1) :
    Push.Jacobian (curry s.lift) q.1 q.2 1 := by
  obtain ⟨e, e'⟩ := perturb (Asymptotic.CJet.b_slice (hp.small_δ hs)) hp.pos
    (by trop [h, hp.facts]) h.le
  exact ⟨le_rfl,
    fun v => by rw [one_mul]; exact (e v).le,
    fun v => by rw [one_mul]; exact (e v).ge,
    fun v w => by rw [one_mul]; exact e' v w⟩

theorem Price.shift_close (hp : s.Price (p.pt t) r a b) (hs : s.Sound S)
    (h : b * r ^ 2 < 1) (hb : b ≤ je (-0.5)) :
    ‖(s.shift p).x t - p.x t‖ ≤ je (-0.5) ∧ ‖(s.shift p).y t‖ = ‖p.y t‖ := by
  constructor
  · change ‖p.x t + s.δ (p.pt t) - p.x t‖ ≤ _
    rw [add_sub_cancel_left]
    exact (hp.small_δ hs).norm.trans hb
  · have j := hp.jacobian hs h
    exact le_antisymm ((j.forward _).trans_eq (one_mul _)) ((j.backward _).trans_eq (one_mul _))

theorem Price.transfer (hp : s.Price (p.pt t) r a b) (hs : s.Sound S)
    (h : b * r ^ 2 < 1) (hq : p.pt t ∈ S) (hq' : (s.shift p).pt t ∈ S)
    (hd : JetBound (space r) (discrepancy s.old s.new s.lift) (p.pt t) M)
    (hm : M * r ≤ ε) (hf : p.Follows s.old t ε) :
    (s.shift p).Follows s.new t ε := by
  have u := hs.reg_old.regAt (hs.isOpen.mem_nhds hq)
  have v := hs.reg_new.regAt (hs.isOpen.mem_nhds hq')
  have g : RegularAt (uncurry (curry s.lift)) (t, p.x t) :=
    hs.reg_lift.regAt (hs.isOpen.mem_nhds hq)
  have e : Push.Error (curry s.lift) (curry s.old) (curry s.new) t (p.x t) ε :=
    ⟨Material.slice u, Material.slice v,
     hd.norm.trans (by trop [hd.norm, hm, hp.facts]),
     fun w => ((Asymptotic.CJet.b_slice hd).map.dirDerivWithin_ball
       (by trop [hp.facts]) w).norm.trans (by
       rw [div_inv_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩
  have j := hp.jacobian hs h
  constructor
  · change ‖(p.x.map (curry s.lift)).d t - curry s.new t (p.x.map (curry s.lift) t)‖ ≤ ε
    rw [Push.map_err_eq (u := curry s.old) g]
    exact um_add e.value ((j.forward _).trans (by rw [one_mul]; exact hf.1))
  · have e' := Push.push_err_le (y := p.y) (l := 0) g j e hf.1 (by
      rw [zero_smul, add_zero, clin_pd u]; exact hf.2)
    rw [zero_smul, add_zero, clin_pd (x := p.x.map (curry s.lift)) v, Push.cost,
      one_mul, max_self, mul_one] at e'
    exact e'

end Studio

/-- Two trips (in different coordinates). -/
def Close (p q : Trip) (I : Set 𝓡) :=
  ∀ ⦃t⦄, t ∈ I → ‖p.x t - q.x t‖ ≤ je (-0.5) ∧ ‖p.y t‖ = ‖q.y t‖

namespace Close

variable {q : Trip} {I : Set 𝓡} (c : Close p q I)
include c

theorem symm : Close q p I :=
  fun _ ht => ⟨by rw [norm_sub_rev]; exact (c ht).1, (c ht).2.symm⟩

theorem z (ht : t ∈ I) : ‖p.z t - q.z t‖ ≤ je (-0.5) :=
  (norm_le_pi_norm _ 2).trans (c ht).1

theorem a (ht : t ∈ I) (hx : q.x t ∈ bore) : ‖p.a t - q.a t‖ ≤ je (-0.5) := by
  have hh : tradius (p.x t - q.x t) ≤ je (-0.5) := by
    trop [(c ht).1, norm3 (p.x t - q.x t)]
  exact (area_lip hx (hh.trans (by trop))).trans hh

theorem cost {n} (h : Cost q.y I n) : Cost p.y I n :=
  fun _ hs _ ht => ⟨by rw [(c hs).2, (c ht).2]; exact (h hs ht).cost, by simp⟩

end Close
end

/-! ## First averaging along the path -/
section
variable {p : Trip} {V : Flow} {I : Set 𝓡} {s t : 𝓡}

structure Start (V : Flow) (p : Trip) (I : Set 𝓡) : Prop extends Smooth p I where
  place ⦃t : 𝓡⦄ : t ∈ I → p.pt t ∈ region
  follow ⦃t : 𝓡⦄ : t ∈ I → p.Follows V t tolerance

theorem Start.on (h : Start V p I) {J} (j : Span J) (ji : J ⊆ I) : Start V p J :=
  ⟨h.toSmooth.on j ji, fun _ ht => h.place (ji ht), fun _ ht => h.follow (ji ht)⟩

variable [Cap.Modulation]

namespace Scene

open Design

variable {quiet : Set 𝓡} {d : Design} (c : Scene quiet d.back d.film V)

abbrev first (p : Trip) := c.studio.shift p

variable {q : BX}

private theorem small (hq : q ∈ near) : ‖c.studio.δ q‖ ≤ PhysicalExtension.depth :=
  ((c.price hq).small_δ c.sound).norm.trans (by trop)

private theorem placed (hp : p.pt t ∈ near) : (c.first p).pt t ∈ near :=
  near_shift hp (c.small hp)

private theorem step (hp : p.pt t ∈ near) (hf : p.Follows V t tolerance) :
    (c.first p).Follows c.studio.new t (mist ((c.first p).pt t)) := by
  have hw : wall ((c.first p).pt t).2 ↔ wall (p.pt t).2 :=
    wall_shift hp.1.2 (c.small hp)
  have proj : JetBound (space ‖emissionTimescale‖)
    (fun q => V q - c.studio.old q) (p.pt t) (Real.exp (-100)) := by
    rw [c.studio_old]
    exact c.projected hp
  refine (c.price hp).transfer c.sound (by trop) hp (c.placed hp) (c.average_error hp) ?_
    (hf.swap (c.sound.reg_old.regAt (op_near.mem_nhds hp)) proj (by trop) (by trop) (by trop))
  unfold mist firstR
  by_cases k : wall (p.pt t).2
  · rw [ite_eq_left k, ite_eq_left (hw.mpr k)]
    trop
  · rw [ite_eq_right k, ite_eq_right (mt hw.mp k)]
    trop

private theorem enter (h : Start V p I) (hp : ∀ t ∈ I, p.pt t ∈ near) :
    Ride d c.studio.new (c.first p) I ∧ Close p (c.first p) I := by
  refine ⟨⟨c.sound.smooth h.toSmooth hp,
    fun _ ht => c.placed (hp _ ht), fun _ ht => c.step (hp _ ht) (h.follow ht),
    c.canvas⟩, ?_⟩
  exact Close.symm fun _ ht => (c.price (hp _ ht)).shift_close c.sound (by trop) (by trop)

/-- Trips reaching z-window #1 stay in window #2 (via a speed bound
in the new coordinates). This is why it suffices to have a scene only
in the near region, with derivative control far away. -/
theorem enter_of (h : Start V p I) (hs : s ∈ I) (hz : ‖p.z s‖ ≤ Real.exp 0.16) :
    Ride d c.studio.new (c.first p) I ∧ Close p (c.first p) I := by
  suffices e : ∀ t ∈ I, ‖p.z t‖ < Real.exp 0.17 from
    c.enter h fun _ ht => ⟨h.place ht, (e _ ht).le⟩
  refine h.span.bootstrap hs h.toSmooth.ni_z (by trop [hz]) ?_
  intro t ht hz'
  have ji := h.span.sub hs ht
  obtain ⟨r, k⟩ := c.enter (h.on (span_uIcc s t) ji)
    (fun _ hu => ⟨h.place (ji hu), hz' _ hu⟩)
  have moved : ‖(c.first p).z t - (c.first p).z s‖ ≤ 1 * peak :=
    r.span.step_z r.lasts left_mem_uIcc right_mem_uIcc r.rx fun _ hu =>
      (r.speed hu).trans (max_le (d.axle_bounds (r.place hu).1.2).2.2 (by trop))
  trop [hz, moved, k.z left_mem_uIcc, k.z right_mem_uIcc]

include c

private theorem far_var (h : Start V p I) (ht : t ∈ I) (hz : Real.exp 0.16 < ‖p.z t‖) :
    ‖p.y.d t‖ ≤ Real.exp (-0.001) * ‖p.y t‖ := by
  have f := c.far (h.place ht) hz
  have hd : ‖pd V (p.pt t) (p.y t)‖ ≤ Real.exp (-0.001) * ‖p.y t‖ := by
    rw [pd_eq, Fin.sum_univ_three]
    trop [f 0, f 1, f 2, norm3 (p.y t)]
  trop [hd, (h.follow ht).2]

theorem cases (h : Start V p I) :
    (Ride d c.studio.new (c.first p) I ∧ Close p (c.first p) I) ∨ Cost p.y I 0 := by
  by_cases e : ∃ t ∈ I, ‖p.z t‖ ≤ Real.exp 0.16
  · obtain ⟨t, ht, hz⟩ := e
    exact .inl (c.enter_of h ht hz)
  right
  push Not at e
  refine fun s hs t ht => ⟨?_, by simp⟩
  have l : Lasts I 1 := lasts_slow fun _ ht => (h.place ht).1
  have sub := h.span.sub hs ht
  have r := h.ry.mono sub
  rw [pow_zero, one_mul]
  exact (r.ni.small_gronwall r.deriv
    (fun _ hv => c.far_var h (sub hv) (e _ (sub hv))) (by trop) (by trop [l hs ht])).1

end Scene
end

/-! ## Cold passage in second coordinates

The z-coordinate after *both* averaging corrections gives an increasing
clock. Inside the second averaging window use the meridian dynamics;
outside, the second coordinate change is actually trivial. Area is
nearly stationary outside; inside we use radial transfer.
-/

section
variable [Cap.Modulation]

open Design

/-- The remaining regime after the hot passes: post-startup,
outside the central radius, with cold plate. -/
structure Return (d : Design) (U : Flow) (p : Trip) (I : Set 𝓡) : Prop extends Ride d U p I where
  late ⦃t : 𝓡⦄ : t ∈ I → -1 ≤ t
  rim ⦃t : 𝓡⦄ : t ∈ I → d.bar ≤ ‖p.x t‖
  cold ⦃t : 𝓡⦄ : t ∈ I → d.cold (p.x t)

namespace Return

variable {d : Design} {U : Flow} {p : Trip} {I : Set 𝓡} {s t : 𝓡}
variable (h : Return d U p I)
include h

theorem on {J} (j : Span J) (ji : J ⊆ I) : Return d U p J :=
  ⟨h.toRide.on j ji, fun _ ht => h.late (ji ht), fun _ ht => h.rim (ji ht),
    fun _ ht => h.cold (ji ht)⟩

local notation "Q" => d.second.shift p

private theorem price (ht : t ∈ I) :
    d.second.Price (p.pt t) dRate secondA secondB :=
  d.price (h.place ht).1 (h.cold ht)

private theorem move : Close (Q) p I :=
  fun _ ht => (h.price ht).shift_close d.second_sound (by trop) (by trop)

private theorem shift_smooth : Smooth Q I :=
  d.second_sound.smooth h.toSmooth fun _ ht => (h.place ht).1

private theorem shifted (ht : t ∈ I) :
    (Q).pt t ∈ region ∧ d.cold ((Q).x t) :=
  d.second_shift (h.place ht).1 (h.cold ht)

private theorem size (ht : t ∈ I) : ‖(Q).x t‖ = ‖p.x t‖ := by
  trop [(h.move ht).1, h.rim ht]

private theorem follow_second (ht : t ∈ I) (hz : ‖(Q).z t‖ ≤ arc) :
    (Q).Follows d.second.new t spray :=
  (h.price ht).transfer d.second_sound (by trop) (h.place ht).1 (h.shifted ht).1
    (d.second_error (h.place ht).1 (h.cold ht)) (by trop)
    ((h.follow ht).swap
      (d.second_sound.reg_old.regAt (op_region.mem_nhds (h.place ht).1))
      (Asymptotic.CJet.b_space (h.canvas.some.second_compare (h.place ht) (h.late ht)
        (by trop [h.move.z ht, hz]) (h.cold ht)))
      (by trop) (by trop) (by trop))

private theorem channel (hz : ∀ t ∈ I, ‖(Q).z t‖ ≤ arc) : Channel d Q I :=
  ⟨h.shift_smooth, fun _ ht => (h.shifted ht).1,
    fun _ ht => (h.rim ht).trans_eq (h.size ht).symm, fun _ ht => (h.shifted ht).2,
    fun _ ht => h.follow_second ht (hz _ ht), fun _ ht => hz _ ht⟩

private theorem exterior (ht : t ∈ I) (hz : arc ≤ ‖(Q).z t‖) : ‖W‖ < ‖p.z t‖ := by
  trop [hz, h.move.z ht]

private theorem clear (hz : ∀ t ∈ I, arc ≤ ‖(Q).z t‖) : p.bill I 1 :=
  h.toRide.cold_clear (fun _ ht => h.cold ht)
    (fun _ ht => .inl (h.exterior ht (hz _ ht)))

private theorem level : Level I (Q).z := by
  refine (h.shift_smooth.pace ?_).level h.span
  intro t ht
  rcases le_total ‖(Q).z t‖ arc with hz | hz
  · have c := (h.on (span_uIcc t t) (h.span.sub ht ht)).channel (by simpa)
    exact c.pace.pos t left_mem_uIcc
  have ex := h.exterior ht hz
  have op : IsOpen {q : BX | ‖W‖ < ‖q.2 2‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have e : d.second.lift =ᶠ[𝓝 (p.pt t)] Prod.snd := by
    filter_upwards [op.mem_nhds ex, op_region.mem_nhds (h.place ht).1] with q hq hq'
    exact Spinner.identity d.crown _ hq' hq
  change 0 < dirDerivWithin univ (1, p.x.d t) d.second.lift (p.pt t) 2
  rw [dirDerivWithin_congr_near e, HasRegularDerivAlongAt.id.snd.eqn]
  exact (h.toRide.forward ht (.inl (.inl ex))).1

theorem cost : Cost p.y I 4 :=
  Bill.split h.span h.level arc 2 1
    (fun j ji hz => (h.on j ji).move.symm.cost ((h.on j ji).channel hz).cost)
    (fun j ji hz => ((h.on j ji).clear hz).toCost)

/-- The axial coordinate cannot turn back, modulo tiny shifts. -/
theorem z_between (hs : s ∈ I) (ht : t ∈ I) {v} (hv : v ∈ uIcc s t) :
    ‖p.z v‖ ≤ max d.bar (max ‖p.z s‖ ‖p.z t‖) := by
  have e := col_between_max (h.level.maps h.span hs ht hv)
  trop [e, h.move.z hs, h.move.z ht, h.move.z (h.span.sub hs ht hv)]

/-- A small-radius encounter controls transverse area throughout. -/
theorem radial (hs : s ∈ I) (ht : t ∈ I) {r}
    (hb : d.bar ≤ r) (hr : r < 1) (hx : ‖p.x t‖ ≤ r) :
    ‖p.a s‖ ≤ r ^ 2 := by
  have hx' := (h.size ht).trans_le hx
  have hz : ‖(Q).z t‖ ≤ arc := by trop [hx', hr, norm3 ((Q).x t)]
  have small (v) (hv : v ∈ I) (hzv : ‖(Q).z v‖ ≤ arc) : ‖p.a v‖ ≤ r ^ 2 := by
    have c := (h.on (span_uIcc v t) (h.span.sub hv ht)).channel
      (fun _ hu => (col_between_max (h.level.maps h.span hv ht hu)).trans (max_le hzv hz))
    trop [c.radial left_mem_uIcc right_mem_uIcc hb hr hx', hb, h.move.a hv (h.place hv).1.2]
  rcases le_or_gt ‖(Q).z s‖ arc with k | k
  · exact small s hs k
  obtain ⟨v, hv, e, m⟩ := descent (h.level.ni.mono (h.span.sub hs ht)) k hz
  have vi := h.span.sub hs ht hv
  have c := (h.on (span_uIcc s v) (h.span.sub hs vi)).clear m
  trop [small v vi e.le, hb, (c right_mem_uIcc left_mem_uIcc).move]

private theorem center_speed (ht : t ∈ I) (hz : ‖p.z t‖ ≤ je 3) :
    ‖p.x.d t‖ ≤ je 1.1 := by
  refine (h.toRide.speed ht).trans ?_
  rw [d.axle_norm (h.place ht).1.2]
  trop [show d.heat (p.x t) < boiling from h.cold ht,
    d.headway_post (p := p.pt t) (h.late ht) (by trop [hz])]

private theorem center_all (hs : s ∈ I) (hz : ‖p.z s‖ ≤ je 2) :
    ∀ t ∈ I, ‖p.z t‖ < je 3 := by
  refine h.span.bootstrap hs h.toSmooth.ni_z (by trop [hz]) ?_
  intro t ht m
  have r := (h.on (span_uIcc s t) (h.span.sub hs ht))
  have e := r.span.step_z r.toRide.lasts left_mem_uIcc right_mem_uIcc r.rx
    (fun _ hu => r.center_speed hu (m _ hu))
  trop [hz, e]

theorem center (hs : s ∈ I) (hz : ‖p.z s‖ ≤ je 2) (ht : t ∈ I) :
    ‖p.z t - p.z s‖ ≤ je 1.1 :=
  (h.span.step_z h.toRide.lasts hs ht h.rx
    (fun _ hu => h.center_speed hu (h.center_all hs hz _ hu).le)).trans
    (one_mul _).le

end Return
end

/-! ## Confinement, clearance and variation bounds -/

variable {V : Flow} {I : Set 𝓡} {m : ℕ} {x : Bike}

private def rest : Bike := ⟨fun _ => 0, fun _ => 0⟩

private theorem rest_linear (I : Set 𝓡) (V : Flow) (x : Bike) :
    rest.Linearizes I tolerance (clin (curry V) x) :=
  ⟨⟨.const _, .const _, fun t _ => hasDerivWithinAt_const ..⟩,
    fun t _ => by simp [rest, clin]⟩

private theorem launch_trip (hv : RegularOn V region) (i : Span I) (hx : Inside x I)
    (ht : x.Tracks I tolerance (curry V)) {y : Bike}
    (hy : y.Linearizes I tolerance (clin (curry V) x)) :
    Start V ⟨x, y⟩ I :=
  ⟨⟨i, ht.toReg, hy.toReg⟩, fun _ hs => hx _ hs,
    fun t hs => ⟨ht.err t hs, by
      have e := hy.err t hs
      rw [clin_pd (hv.regAt (op_region.mem_nhds (hx t hs)))] at e
      exact e⟩⟩

theorem Passage.on (h : Passage m V x I) {J} (ji : J ⊆ I) : Passage m V x J :=
  ⟨fun t ht => h.inside t (ji ht), fun t ht => h.late t (ji ht),
    h.smooth.mono ji, fun t ht => h.err t (ji ht)⟩

theorem Passage.track (h : Passage m V x I) (rim : ∀ t ∈ I, ‖rb m‖ ≤ ‖x t‖) :
    x.Tracks I tolerance (curry V) :=
  ⟨h.smooth, fun t ht => h.err t ht (rim t ht)⟩

variable [Cap.Modulation]

namespace Scene

open Design

variable {quiet : Set 𝓡} {d : Design} (c : Scene quiet d.back d.film V)
variable {p : Trip} {s t : 𝓡}
include c

private theorem cost (h : Start V p I)
    (phase : (∀ t ∈ I, t ≤ -1) ∨ (∀ t ∈ I, -1 ≤ t ∧ d.bar ≤ ‖p.x t‖)) :
    Cost p.y I 5 := by
  rcases c.cases h with ⟨r, k⟩ | e
  · apply k.cost
    rcases phase with a | b
    · exact r.pre a
    rcases r.cases with e | cold
    · exact e
    exact (Return.cost ⟨r, fun _ ht => (b _ ht).1,
      fun _ ht => by trop [(k ht).1, (b _ ht).2], fun _ ht => cold _ ht⟩).weaken (by decide)
  · exact e.weaken (by decide)

private theorem calm (hx : Inside x (Icc s t))
    (ht : x.Tracks (Icc s t) tolerance (curry V))
    (phase : t ≤ -1 ∨ (∀ u ∈ Icc s t, -1 ≤ u ∧ d.bar ≤ ‖x u‖)) :
    x.Calm (Icc s t) tolerance (curry V) growth := by
  intro a ha b hb y hy
  have sub := uIcc_subset_Icc ha hb
  have h := launch_trip c.reg (span_uIcc a b) (fun _ hu => hx _ (sub hu)) (ht.mono sub) hy
  refine (c.cost h (phase.imp (fun e _ hu => (sub hu).2.trans e)
    (fun e _ hu => e _ (sub hu))) left_mem_uIcc right_mem_uIcc).cost.trans ?_
  exact mul_le_mul_of_nonneg_right (by trop) (norm_nonneg _)

private theorem center (h : Passage d.m V x I) (i : Span I)
    (rim : ∀ t ∈ I, d.bar ≤ ‖x t‖)
    (hs : s ∈ I) (ha : area (x s) ≤ 1 / 4) (hz : ‖x s 2‖ ≤ je 2) :
    ∃ q : Trip, Return d c.studio.new q I ∧
      ∀ t ∈ I, ‖x t‖ = ‖q.x t‖ ∧ ‖x t 2 - q.z t‖ ≤ je (-0.5) ∧
        ‖area (x t) - q.a t‖ ≤ je (-0.5) ∧ d.cold (x t) := by
  let p : Trip := ⟨x, rest⟩
  let q := c.first p
  have l : Start V p I :=
    launch_trip c.reg i h.inside (h.track rim) (rest_linear ..)
  obtain ⟨r, k⟩ := c.enter_of l hs (hz.trans (by trop))
  have da (t) (ht : t ∈ I) : ‖area (x t) - q.a t‖ ≤ je (-0.5) :=
    k.a ht (r.bore_pt ht)
  have heat (t) (ht : t ∈ I) : d.heat (x t) = d.heat (q.x t) :=
    d.same_heat (h.inside t ht).2 (r.bore_pt ht) ((da t ht).trans_lt (by trop))
  have eq (t) (ht : t ∈ I) : ‖x t‖ = ‖q.x t‖ := by
    have e : ‖x t - q.x t‖ ≤ je (-0.5) := (k ht).1
    trop [e, rim t ht]
  have cold : ∀ t ∈ I, d.cold (q.x t) :=
    r.cold_all hs ((heat s hs).symm.trans_lt (d.cold_center ha))
  exact ⟨q, ⟨r, fun _ ht => h.late _ ht,
    fun _ ht => (rim _ ht).trans_eq (eq _ ht), fun _ ht => cold _ ht⟩,
    fun t ht => ⟨eq t ht, k.z ht, da t ht, (heat t ht).trans_lt (cold t ht)⟩⟩

private theorem fence (h : Passage d.m V x I) (i : Span I)
    (rim : ∀ t ∈ I, d.bar ≤ ‖x t‖) (hs : s ∈ I) (ht : t ∈ I)
    (hs' : ‖x s‖ ≤ d.bar) (ht' : ‖x t‖ ≤ d.bar) {v} (hv : v ∈ uIcc s t) :
    ‖x v‖ ≤ d.bar := by
  have ha : area (x s) ≤ 1 / 4 :=
    (col_lt (by norm_num) (by trop [hs', norm3 (x s)])).le
  obtain ⟨q, r, k⟩ := c.center h i rim hs ha (by trop [hs', norm3 (x s)])
  have vi := i.sub hs ht hv
  have qs := (k s hs).1.symm.trans_le hs'
  have qt := (k t ht).1.symm.trans_le ht'
  trop [(k v vi).1, qs, qt, r.radial vi hs le_rfl (by trop) qs, r.z_between hs ht hv,
    norm3 (q.x s), norm3 (q.x t), norm3 (q.x v)]

private theorem confinement (h : Passage d.m V x (Icc s t))
    (hs : ‖x s‖ ≤ d.bar) (ht : ‖x t‖ ≤ d.bar) (v) (hv : v ∈ Icc s t) :
    ‖x v‖ ≤ d.bar := by
  by_contra! e
  have le := hv.1.trans hv.2
  have l := uIcc_subset_Icc hv (left_mem_Icc.mpr le)
  have r := uIcc_subset_Icc hv (right_mem_Icc.mpr le)
  obtain ⟨a, ha, ea, ma⟩ := descent (h.smooth.ni.mono l) e hs
  obtain ⟨b, hb, eb, mb⟩ := descent (h.smooth.ni.mono r) e ht
  have hv' : v ∈ uIcc a b :=
    mem_uIcc.mpr (.inl ⟨ha.2.trans (max_le le_rfl hv.1),
      (le_min le_rfl hv.2).trans hb.1⟩)
  refine e.not_ge (c.fence (h.on (uIcc_subset_Icc (l ha) (r hb))) (span_uIcc a b) ?_
    left_mem_uIcc right_mem_uIcc ea.le eb.le hv')
  rw [uIcc_comm] at ma
  exact fun _ hu => (show _ ∨ _ from uIcc_subset_uIcc_union_uIcc hu).elim (ma _) (mb _)

private theorem room_safe (h : Passage d.m V x I) (i : Span I)
    (rim : ∀ t ∈ I, d.bar ≤ ‖x t‖)
    {r} (hs : s ∈ I) (entry : Entry d.m r (x s)) (ht : t ∈ I) :
    Cleared r (x t) := by
  obtain ⟨q, pass, k⟩ := c.center h i rim hs (entry.inner.trans (by norm_num)) entry.width
  obtain ⟨_, zs, ea, _⟩ := k s hs
  obtain ⟨eqt, zt, _, cold⟩ := k t ht
  have qs : ‖q.z s‖ ≤ je 2 := by trop [entry.width, zs]
  have move := pass.center hs qs ht
  refine ⟨?_, d.collar (h.inside t ht).2 cold, by trop [qs, move, zt]⟩
  by_contra! small
  have eb : d.bar < ‖r‖ := entry.norm
  have qt := eqt.symm.trans_le small
  rcases entry.rim with a | z
  · trop [pass.radial hs ht eb.le entry.tiny qt, ea, eb, a]
  · trop [qt, z, zs, move, entry.tiny, norm3 (q.x t)]

private theorem room (h : Passage d.m V x (Icc s t)) {r}
    (entry : Entry d.m r (x s)) (v) (hv : v ∈ Icc s t) :
    Cleared r (x v) := by
  have eb : d.bar < ‖r‖ := entry.norm
  have hs' : d.bar < ‖x s‖ := by
    rcases entry.rim with a | z
    · trop [a, eb, norm3 (x s)]
    · trop [z, norm3 (x s)]
  have i := span_Icc (hv.1.trans hv.2)
  have hs := left_mem_Icc.mpr (hv.1.trans hv.2)
  refine c.room_safe h i ?_ hs entry hv
  intro u hu
  by_contra! e
  obtain ⟨w, hw, ew, m⟩ := descent (h.smooth.ni.mono (i.sub hs hu)) hs' e.le
  exact (c.room_safe (h.on (i.sub hs (i.sub hs hu hw))) (span_uIcc s w)
    m left_mem_uIcc entry right_mem_uIcc).away.not_ge (ew.trans_le eb.le)

/-- The estimates needed for bore transit follow from the design
and scene bounds. -/
theorem sheltered :
    Sheltered d.m V (cap d.crown) (averaged d.crown) (slide d.pedestal) quiet where
  reg := c.reg
  size := c.size
  pre inside early track := c.calm inside track (.inl early)
  post h rim := c.calm h.inside (h.track rim) (.inr fun t ht => ⟨h.late t ht, rim t ht⟩)
  confines := c.confinement
  room h e := c.room h e
  toNearAxis := c.nearAxis
  umbrella := ⟨Spinner.umbrella _⟩

end HarmonicTransfer.Bore.Scene

end

end OAI.MathematicalPhysics.NavierStokes
